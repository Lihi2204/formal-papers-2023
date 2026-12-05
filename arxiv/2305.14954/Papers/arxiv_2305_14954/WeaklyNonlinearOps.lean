module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Valeria Giunta, Thomas Hillen, Mark A. Lewis, and Jonathan R. Potts,
"Weakly nonlinear analysis of a two-species non-local advection-diffusion system",
arXiv:2305.14954 (2023-05-24), https://arxiv.org/abs/2305.14954.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2305_14954.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases

/-!
# Weakly Nonlinear Analysis: Operators, Critical Symbol, and Mode Orthogonality

Formalizes the foundational operator decomposition, critical linear/adjoint eigenvectors,
order-`ε` mode selection, and `L²([-L/2, L/2])` Fourier orthogonality results from
Section 3 (`\label{sec:wnl_analysis}`) of `arXiv:2305.14954`:

1. **Exact PDE operator decomposition** (`\eqref{eq:weq}`--`\eqref{eq:LQexp}`):
   `linearAdvectionOp`, `quadraticAdvectionOp`, `pde_eq_perturbation_form`,
   `isNDAdvectionDiffusionSol_perturbation_form`, and `ε²`-splitting.
2. **Critical symbol matrix, kernel vector, and adjoint** (`\eqref{rhos}`, `\eqref{eq:rhokern}`,
   `\eqref{eq:a}`, `\eqref{eq:aest}`): `linearSymbolAt`, `modeVectorRho`, `adjointVectorA`,
   biorthogonality `ρ ⬝ᵥ a = 2`, and kernel characterization.
3. **Order `ε` mode selection and convolution action** (`\eqref{eq:sol1}`--`\eqref{eq:solm}`):
   `periodicKernelConvC_exp_mode_deriv2`, `order_one_mode_kernel`,
   `order_one_mode_kernel_complex`, and `order_one_mode_selection`.
4. **`L²([-L/2, L/2])` Fourier orthogonality**: `l2InnerProdC` and harmonic orthogonality
   identities (`integral_exp_mul_exp_neg_eq`, `l2InnerProdC_conj_pair_adjointMode`,
   `l2InnerProdC_conj_pair_adjoint_pair`).

All results are proved under standard Lean axioms.

## Source correspondence

* `main.tex` (`\label{sec:wnl_analysis}`, lines 457--680).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Complex Matrix
open scoped Interval

namespace Papers.arxiv_2305_14954

/-! ### 1. Exact PDE Operator Decomposition -/

/-- Linear nonlocal advection-diffusion operator `ℒ^γ[r]` evaluated at `x` (`\eqref{eq:LQ}`). -/
def linearAdvectionOp (γ u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (r₁ r₂ : ℝ → ℝ) (x : ℝ) : ℝ × ℝ :=
  (r₁ x + γ * u₁bar * periodicKernelConv 1 K r₂ x,
    r₂ x + γ * u₂bar * periodicKernelConv 1 K r₁ x)

theorem linearAdvectionOp_def (γ u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (r₁ r₂ : ℝ → ℝ) :
    linearAdvectionOp γ u₁bar u₂bar K r₁ r₂ = fun x ↦
      (r₁ x + γ * u₁bar * periodicKernelConv 1 K r₂ x,
        r₂ x + γ * u₂bar * periodicKernelConv 1 K r₁ x) := rfl

@[simp]
theorem linearAdvectionOp_fst (γ u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (r₁ r₂ : ℝ → ℝ) (x : ℝ) :
    (linearAdvectionOp γ u₁bar u₂bar K r₁ r₂ x).1 =
      r₁ x + γ * u₁bar * periodicKernelConv 1 K r₂ x := rfl

@[simp]
theorem linearAdvectionOp_snd (γ u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (r₁ r₂ : ℝ → ℝ) (x : ℝ) :
    (linearAdvectionOp γ u₁bar u₂bar K r₁ r₂ x).2 =
      r₂ x + γ * u₂bar * periodicKernelConv 1 K r₁ x := rfl

/-- Quadratic nonlocal advection operator `𝒬^γ[r, s]` (Equation `\eqref{eq:LQ}`). -/
def quadraticAdvectionOp (γ r₁ r₂ s₁ s₂ : ℝ) : ℝ × ℝ := (γ * r₁ * s₂, γ * r₂ * s₁)

theorem quadraticAdvectionOp_def (γ r₁ r₂ s₁ s₂ : ℝ) :
    quadraticAdvectionOp γ r₁ r₂ s₁ s₂ = (γ * r₁ * s₂, γ * r₂ * s₁) := rfl

@[simp]
theorem quadraticAdvectionOp_fst (γ r₁ r₂ s₁ s₂ : ℝ) :
    (quadraticAdvectionOp γ r₁ r₂ s₁ s₂).1 = γ * r₁ * s₂ := rfl

@[simp]
theorem quadraticAdvectionOp_snd (γ r₁ r₂ s₁ s₂ : ℝ) :
    (quadraticAdvectionOp γ r₁ r₂ s₁ s₂).2 = γ * r₂ * s₁ := rfl

private theorem iteratedDeriv_two_add_const_smul {f g : ℝ → ℝ} (c : ℝ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : ℝ) :
    iteratedDeriv 2 (fun y ↦ f y + c * g y) x =
      iteratedDeriv 2 f x + c * iteratedDeriv 2 g x := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by decide)
  have hg1 : Differentiable ℝ g := hg.differentiable (by decide)
  have hdf : Differentiable ℝ (deriv f) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2.differentiable (by decide)
  have hdg : Differentiable ℝ (deriv g) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hg).2.2.differentiable (by decide)
  have h1 : deriv (fun y ↦ f y + c * g y) = fun y ↦ deriv f y + c * deriv g y := funext fun y ↦
    ((hf1 y).hasDerivAt.add ((hg1 y).hasDerivAt.const_mul c)).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, iteratedDeriv_succ,
    iteratedDeriv_succ, iteratedDeriv_zero, iteratedDeriv_succ, iteratedDeriv_succ,
    iteratedDeriv_zero, h1]
  exact ((hdf x).hasDerivAt.add ((hdg x).hasDerivAt.const_mul c)).deriv

private theorem pde_perturbation_component {γ u₁bar u₂bar : ℝ} {K u₁ u₂ : ℝ → ℝ}
    (hK : IsSymmetricCompactKernel 1 K) (hu₁ : ContDiff ℝ 2 u₁) (hu₂ : ContDiff ℝ 2 u₂)
    (x : ℝ) :
    1 * iteratedDeriv 2 u₁ x +
        γ * deriv (fun y ↦ u₁ y * deriv (periodicKernelConv 1 K u₂) y) x =
      iteratedDeriv 2 (fun y ↦ u₁ y - u₁bar +
          γ * u₁bar * periodicKernelConv 1 K (fun z ↦ u₂ z - u₂bar) y) x +
        deriv (fun y ↦ γ * (u₁ y - u₁bar) *
          deriv (periodicKernelConv 1 K (fun z ↦ u₂ z - u₂bar)) y) x := by
  let w₁ : ℝ → ℝ := fun y ↦ u₁ y - u₁bar
  let w₂ : ℝ → ℝ := fun y ↦ u₂ y - u₂bar
  have hw₁ : ContDiff ℝ 2 w₁ := hu₁.sub contDiff_const
  have hw₂ : ContDiff ℝ 2 w₂ := hu₂.sub contDiff_const
  have hKw₂ : ContDiff ℝ 2 (periodicKernelConv 1 K w₂) :=
    contDiff_periodicKernelConv zero_le_one hK.integrable hw₂
  have hconv : periodicKernelConv 1 K u₂ = fun y ↦ u₂bar + periodicKernelConv 1 K w₂ y := by
    have hu₂_eq : u₂ = (fun _ ↦ u₂bar) + w₂ := funext fun y ↦ by simp [w₂]
    rw [hu₂_eq, periodicKernelConv_add_right hK.integrable continuous_const hw₂.continuous]
    ext y; dsimp only [Pi.add_apply]; rw [periodicKernelConv_const hK u₂bar y]
  have hdconv : deriv (periodicKernelConv 1 K u₂) = deriv (periodicKernelConv 1 K w₂) := by
    ext y; rw [hconv, deriv_const_add']
  have hdu₁ : iteratedDeriv 2 u₁ x = iteratedDeriv 2 w₁ x := by
    have hd1 : deriv u₁ = deriv w₁ := by
      ext y; rw [show u₁ = fun z ↦ u₁bar + w₁ z from funext fun z ↦ by simp [w₁], deriv_const_add']
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, iteratedDeriv_succ,
      iteratedDeriv_succ, iteratedDeriv_zero, hd1]
  have hdKw₂ : Differentiable ℝ (deriv (periodicKernelConv 1 K w₂)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hKw₂).2.2.differentiable (by decide)
  have h1 : DifferentiableAt ℝ (fun y ↦ u₁bar * deriv (periodicKernelConv 1 K w₂) y) x :=
    (hdKw₂ x).const_mul u₁bar
  have h2 : DifferentiableAt ℝ (fun y ↦ w₁ y * deriv (periodicKernelConv 1 K w₂) y) x :=
    (hw₁.differentiable (by decide) x).mul (hdKw₂ x)
  have hprod : (fun y ↦ u₁ y * deriv (periodicKernelConv 1 K u₂) y) = fun y ↦
      u₁bar * deriv (periodicKernelConv 1 K w₂) y + w₁ y * deriv (periodicKernelConv 1 K w₂) y :=
    funext fun y ↦ by rw [hdconv]; simp only [w₁]; ring
  have hd_prod : deriv (fun y ↦ u₁ y * deriv (periodicKernelConv 1 K u₂) y) x =
      u₁bar * deriv (deriv (periodicKernelConv 1 K w₂)) x +
        deriv (fun y ↦ w₁ y * deriv (periodicKernelConv 1 K w₂) y) x := by
    have hd1 : HasDerivAt (fun y ↦ u₁bar * deriv (periodicKernelConv 1 K w₂) y)
        (u₁bar * deriv (deriv (periodicKernelConv 1 K w₂)) x) x :=
      (hdKw₂ x).hasDerivAt.const_mul u₁bar
    have hd2 : HasDerivAt (fun y ↦ w₁ y * deriv (periodicKernelConv 1 K w₂) y)
        (deriv (fun y ↦ w₁ y * deriv (periodicKernelConv 1 K w₂) y) x) x := h2.hasDerivAt
    rw [hprod]; exact (hd1.add hd2).deriv
  have hlin := iteratedDeriv_two_add_const_smul (γ * u₁bar) hw₁ hKw₂ x
  have hd_sc : deriv (fun y ↦ γ * w₁ y * deriv (periodicKernelConv 1 K w₂) y) x =
      γ * deriv (fun y ↦ w₁ y * deriv (periodicKernelConv 1 K w₂) y) x := by
    rw [show (fun y ↦ γ * w₁ y * deriv (periodicKernelConv 1 K w₂) y) =
        fun y ↦ γ * (w₁ y * deriv (periodicKernelConv 1 K w₂) y) from funext fun y ↦ by ring,
      deriv_const_mul _ h2]
  have hKw₂_2 : iteratedDeriv 2 (periodicKernelConv 1 K w₂) x =
      deriv (deriv (periodicKernelConv 1 K w₂)) x := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
  rw [one_mul, hdu₁, hd_prod, hlin, hd_sc, hKw₂_2]
  ring

/-- Exact perturbation rewrite of the nondimensional PDE operators (Equation `\eqref{eq:weq}`). -/
theorem pde_eq_perturbation_form {γ u₁bar u₂bar : ℝ} {K u₁ u₂ : ℝ → ℝ}
    (hK : IsSymmetricCompactKernel 1 K) (hu₁ : ContDiff ℝ 2 u₁) (hu₂ : ContDiff ℝ 2 u₂)
    (x : ℝ) :
    let w₁ : ℝ → ℝ := fun y ↦ u₁ y - u₁bar
    let w₂ : ℝ → ℝ := fun y ↦ u₂ y - u₂bar
    (1 * iteratedDeriv 2 u₁ x +
        γ * deriv (fun y ↦ u₁ y * deriv (periodicKernelConv 1 K u₂) y) x =
      iteratedDeriv 2 (fun y ↦ (linearAdvectionOp γ u₁bar u₂bar K w₁ w₂ y).1) x +
        deriv (fun y ↦ (quadraticAdvectionOp γ (w₁ y) (w₂ y)
          (deriv (periodicKernelConv 1 K w₁) y) (deriv (periodicKernelConv 1 K w₂) y)).1) x) ∧
    (1 * iteratedDeriv 2 u₂ x +
        γ * deriv (fun y ↦ u₂ y * deriv (periodicKernelConv 1 K u₁) y) x =
      iteratedDeriv 2 (fun y ↦ (linearAdvectionOp γ u₁bar u₂bar K w₁ w₂ y).2) x +
        deriv (fun y ↦ (quadraticAdvectionOp γ (w₁ y) (w₂ y)
          (deriv (periodicKernelConv 1 K w₁) y) (deriv (periodicKernelConv 1 K w₂) y)).2) x) :=
  ⟨pde_perturbation_component hK hu₁ hu₂ x, pde_perturbation_component hK hu₂ hu₁ x⟩

/-- Any classical solution of `IsNDAdvectionDiffusionSol` satisfies `\eqref{eq:weq}`. -/
theorem isNDAdvectionDiffusionSol_perturbation_form {L γ u₁bar u₂bar : ℝ} {K : ℝ → ℝ}
    {u₁ u₂ : ℝ → ℝ → ℝ} (hsol : IsNDAdvectionDiffusionSol L γ K u₁ u₂) (x t : ℝ) :
    let w₁ : ℝ → ℝ → ℝ := fun y s ↦ u₁ y s - u₁bar
    let w₂ : ℝ → ℝ → ℝ := fun y s ↦ u₂ y s - u₂bar
    (deriv (fun s ↦ w₁ x s) t =
      iteratedDeriv 2 (fun y ↦ (linearAdvectionOp γ u₁bar u₂bar K
          (fun z ↦ w₁ z t) (fun z ↦ w₂ z t) y).1) x +
        deriv (fun y ↦ (quadraticAdvectionOp γ (w₁ y t) (w₂ y t)
          (deriv (periodicKernelConv 1 K (fun z ↦ w₁ z t)) y)
          (deriv (periodicKernelConv 1 K (fun z ↦ w₂ z t)) y)).1) x) ∧
    (deriv (fun s ↦ w₂ x s) t =
      iteratedDeriv 2 (fun y ↦ (linearAdvectionOp γ u₁bar u₂bar K
          (fun z ↦ w₁ z t) (fun z ↦ w₂ z t) y).2) x +
        deriv (fun y ↦ (quadraticAdvectionOp γ (w₁ y t) (w₂ y t)
          (deriv (periodicKernelConv 1 K (fun z ↦ w₁ z t)) y)
          (deriv (periodicKernelConv 1 K (fun z ↦ w₂ z t)) y)).2) x) := by
  rw [isNDAdvectionDiffusionSol_iff, isAdvectionDiffusionSol_iff] at hsol
  rcases hsol with ⟨_, _, _, _, hK, _, _, hu₁, hu₂, _, _, _, _, _, _, heq₁, heq₂⟩
  have hd := pde_eq_perturbation_form (γ := γ) (u₁bar := u₁bar) (u₂bar := u₂bar)
    hK (hu₁ t) (hu₂ t) x
  exact ⟨by simpa [deriv_sub_const] using (heq₁ x t).trans hd.1,
    by simpa [deriv_sub_const] using (heq₂ x t).trans hd.2⟩

/-- Exact `ε²`-splitting of `linearAdvectionOp` at `γ = γc + ε² γ₂` (`\eqref{eq:LQexp}`). -/
theorem linearAdvectionOp_eps_split (γc γ₂ ε u₁bar u₂bar : ℝ) (K r₁ r₂ : ℝ → ℝ) (x : ℝ) :
    linearAdvectionOp (γc + ε ^ 2 * γ₂) u₁bar u₂bar K r₁ r₂ x =
      ((linearAdvectionOp γc u₁bar u₂bar K r₁ r₂ x).1 +
          ε ^ 2 * (γ₂ * u₁bar * periodicKernelConv 1 K r₂ x),
        (linearAdvectionOp γc u₁bar u₂bar K r₁ r₂ x).2 +
          ε ^ 2 * (γ₂ * u₂bar * periodicKernelConv 1 K r₁ x)) := by
  ext <;> simp only [linearAdvectionOp_fst, linearAdvectionOp_snd] <;> ring

/-- Exact `ε²`-splitting of `quadraticAdvectionOp` at `γ = γc + ε² γ₂` (`\eqref{eq:LQexp}`). -/
theorem quadraticAdvectionOp_eps_split (γc γ₂ ε r₁ r₂ s₁ s₂ : ℝ) :
    quadraticAdvectionOp (γc + ε ^ 2 * γ₂) r₁ r₂ s₁ s₂ =
      ((quadraticAdvectionOp γc r₁ r₂ s₁ s₂).1 +
          ε ^ 2 * (quadraticAdvectionOp γ₂ r₁ r₂ s₁ s₂).1,
        (quadraticAdvectionOp γc r₁ r₂ s₁ s₂).2 +
          ε ^ 2 * (quadraticAdvectionOp γ₂ r₁ r₂ s₁ s₂).2) := by
  ext <;> simp only [quadraticAdvectionOp_fst, quadraticAdvectionOp_snd] <;> ring

/-! ### 2. Critical Symbol Matrix, Kernel Vector, and Adjoint -/

/-- Fourier symbol matrix `L_sym(q)` without `-q²` (`\eqref{eq:L}`, `\eqref{eq:rhokern}`). -/
def linearSymbolAt (γ u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => γ * u₁bar * kernelFourierCos K q
    | 1, 0 => γ * u₂bar * kernelFourierCos K q | 1, 1 => 1

theorem linearSymbolAt_def (γ u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (q : ℝ) :
    linearSymbolAt γ u₁bar u₂bar K q = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => γ * u₁bar * kernelFourierCos K q
      | 1, 0 => γ * u₂bar * kernelFourierCos K q | 1, 1 => 1 := rfl

@[simp] theorem linearSymbolAt_00 (γ u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (q : ℝ) :
    linearSymbolAt γ u₁bar u₂bar K q 0 0 = 1 := rfl
@[simp] theorem linearSymbolAt_01 (γ u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (q : ℝ) :
    linearSymbolAt γ u₁bar u₂bar K q 0 1 = γ * u₁bar * kernelFourierCos K q := rfl
@[simp] theorem linearSymbolAt_10 (γ u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (q : ℝ) :
    linearSymbolAt γ u₁bar u₂bar K q 1 0 = γ * u₂bar * kernelFourierCos K q := rfl
@[simp] theorem linearSymbolAt_11 (γ u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (q : ℝ) :
    linearSymbolAt γ u₁bar u₂bar K q 1 1 = 1 := rfl

theorem linearStabilityMatrix_eq_neg_sq_smul_linearSymbolAt (γ u₁bar u₂bar : ℝ) (K : ℝ → ℝ)
    (q : ℝ) :
    linearStabilityMatrix γ u₁bar u₂bar K q = -(q ^ 2) • linearSymbolAt γ u₁bar u₂bar K q := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [linearStabilityMatrix_apply_00, linearStabilityMatrix_apply_01,
      linearStabilityMatrix_apply_10, linearStabilityMatrix_apply_11]

/-- Critical kernel vector `ρ = ![1, ρ₂]` (Equation `\eqref{eq:rho}`). -/
def modeVectorRho (γc u₁bar : ℝ) (K : ℝ → ℝ) (qc : ℝ) : Fin 2 → ℝ :=
  ![1, modeVectorRho₂ γc u₁bar K qc]

theorem modeVectorRho_def (γc u₁bar : ℝ) (K : ℝ → ℝ) (qc : ℝ) :
    modeVectorRho γc u₁bar K qc = ![1, modeVectorRho₂ γc u₁bar K qc] := rfl
@[simp] theorem modeVectorRho_0 (γc u₁bar : ℝ) (K : ℝ → ℝ) (qc : ℝ) :
    modeVectorRho γc u₁bar K qc 0 = 1 := rfl
@[simp] theorem modeVectorRho_1 (γc u₁bar : ℝ) (K : ℝ → ℝ) (qc : ℝ) :
    modeVectorRho γc u₁bar K qc 1 = modeVectorRho₂ γc u₁bar K qc := rfl

/-- Critical adjoint kernel vector `a = ![1, a₂]` (Equation `\eqref{eq:aest}`). -/
def adjointVectorA (γc u₂bar : ℝ) (K : ℝ → ℝ) (qc : ℝ) : Fin 2 → ℝ :=
  ![1, adjointVectorA₂ γc u₂bar K qc]

theorem adjointVectorA_def (γc u₂bar : ℝ) (K : ℝ → ℝ) (qc : ℝ) :
    adjointVectorA γc u₂bar K qc = ![1, adjointVectorA₂ γc u₂bar K qc] := rfl
@[simp] theorem adjointVectorA_0 (γc u₂bar : ℝ) (K : ℝ → ℝ) (qc : ℝ) :
    adjointVectorA γc u₂bar K qc 0 = 1 := rfl
@[simp] theorem adjointVectorA_1 (γc u₂bar : ℝ) (K : ℝ → ℝ) (qc : ℝ) :
    adjointVectorA γc u₂bar K qc 1 = adjointVectorA₂ γc u₂bar K qc := rfl

/-- Nonvanishing of `γ_c`, `ū₁`, `ū₂`, and `K̂(q_c)` at the critical threshold. -/
theorem critical_ne_zero {γc u₁bar u₂bar : ℝ} {K : ℝ → ℝ} {qc : ℝ}
    (hc : γc ^ 2 * u₁bar * u₂bar * kernelFourierCos K qc ^ 2 = 1) :
    γc ≠ 0 ∧ u₁bar ≠ 0 ∧ u₂bar ≠ 0 ∧ kernelFourierCos K qc ≠ 0 := by
  have hnz : γc ^ 2 * u₁bar * u₂bar * kernelFourierCos K qc ^ 2 ≠ 0 := by
    rw [hc]; exact one_ne_zero
  refine ⟨fun h ↦ by simp [h] at hnz, fun h ↦ by simp [h] at hnz,
    fun h ↦ by simp [h] at hnz, fun h ↦ by simp [h] at hnz⟩

/-- Nonvanishing of `γ_c ū₁ K̂(q_c)` and `γ_c ū₂ K̂(q_c)` at the critical threshold. -/
theorem critical_mul_ne_zero {γc u₁bar u₂bar : ℝ} {K : ℝ → ℝ} {qc : ℝ}
    (hc : γc ^ 2 * u₁bar * u₂bar * kernelFourierCos K qc ^ 2 = 1) :
    γc * u₁bar * kernelFourierCos K qc ≠ 0 ∧ γc * u₂bar * kernelFourierCos K qc ≠ 0 := by
  obtain ⟨hγ, hu₁, hu₂, hK⟩ := critical_ne_zero hc
  exact ⟨mul_ne_zero (mul_ne_zero hγ hu₁) hK, mul_ne_zero (mul_ne_zero hγ hu₂) hK⟩

/-- Identity `ρ₂ a₂ = 1` at the bifurcation threshold. -/
theorem modeVectorRho₂_mul_adjointVectorA₂ {γc u₁bar u₂bar : ℝ} {K : ℝ → ℝ} {qc : ℝ}
    (hc : γc ^ 2 * u₁bar * u₂bar * kernelFourierCos K qc ^ 2 = 1) :
    modeVectorRho₂ γc u₁bar K qc * adjointVectorA₂ γc u₂bar K qc = 1 := by
  obtain ⟨hγ, hu₁, hu₂, hK⟩ := critical_ne_zero hc
  rw [modeVectorRho₂_def, adjointVectorA₂_def]
  field_simp [hγ, hu₁, hu₂, hK]
  linarith [hc]

/-- Biorthogonality normalization `ρ ⬝ᵥ a = 2` at the bifurcation threshold. -/
theorem dotProduct_modeVectorRho_adjointVectorA {γc u₁bar u₂bar : ℝ} {K : ℝ → ℝ} {qc : ℝ}
    (hc : γc ^ 2 * u₁bar * u₂bar * kernelFourierCos K qc ^ 2 = 1) :
    dotProduct (modeVectorRho γc u₁bar K qc) (adjointVectorA γc u₂bar K qc) = 2 := by
  simp only [dotProduct, Fin.sum_univ_two, modeVectorRho_0, modeVectorRho_1,
    adjointVectorA_0, adjointVectorA_1, one_mul]
  linarith [modeVectorRho₂_mul_adjointVectorA₂ hc]

/-- `modeVectorRho` lies in `Ker(linearSymbolAt)` (`\eqref{eq:rhokern}`). -/
theorem linearSymbolAt_mulVec_modeVectorRho {γc u₁bar u₂bar : ℝ} {K : ℝ → ℝ} {qc : ℝ}
    (hc : γc ^ 2 * u₁bar * u₂bar * kernelFourierCos K qc ^ 2 = 1) :
    linearSymbolAt γc u₁bar u₂bar K qc *ᵥ modeVectorRho γc u₁bar K qc = 0 := by
  obtain ⟨hγ, hu₁, _, hK⟩ := critical_ne_zero hc
  have hr0 : (linearSymbolAt γc u₁bar u₂bar K qc *ᵥ modeVectorRho γc u₁bar K qc) 0 = 0 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, linearSymbolAt_00, linearSymbolAt_01,
      modeVectorRho_0, modeVectorRho_1, modeVectorRho₂_def]
    field_simp [hγ, hu₁, hK]; ring
  have hr1 : (linearSymbolAt γc u₁bar u₂bar K qc *ᵥ modeVectorRho γc u₁bar K qc) 1 = 0 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, linearSymbolAt_10, linearSymbolAt_11,
      modeVectorRho_0, modeVectorRho_1, modeVectorRho₂_def]
    field_simp [hγ, hu₁, hK]; linarith [hc]
  ext i; fin_cases i
  · exact hr0
  · exact hr1

theorem linearStabilityMatrix_mulVec_modeVectorRho {γc u₁bar u₂bar : ℝ} {K : ℝ → ℝ} {qc : ℝ}
    (hc : γc ^ 2 * u₁bar * u₂bar * kernelFourierCos K qc ^ 2 = 1) :
    linearStabilityMatrix γc u₁bar u₂bar K qc *ᵥ modeVectorRho γc u₁bar K qc = 0 := by
  rw [linearStabilityMatrix_eq_neg_sq_smul_linearSymbolAt, Matrix.smul_mulVec,
    linearSymbolAt_mulVec_modeVectorRho hc, smul_zero]

/-- `adjointVectorA` lies in `Ker((linearSymbolAt)ᵀ)` (`\eqref{eq:a}`). -/
theorem linearSymbolAt_transpose_mulVec_adjointVectorA {γc u₁bar u₂bar : ℝ} {K : ℝ → ℝ}
    {qc : ℝ} (hc : γc ^ 2 * u₁bar * u₂bar * kernelFourierCos K qc ^ 2 = 1) :
    (linearSymbolAt γc u₁bar u₂bar K qc)ᵀ *ᵥ adjointVectorA γc u₂bar K qc = 0 := by
  obtain ⟨hγ, _, hu₂, hK⟩ := critical_ne_zero hc
  have hr0 : ((linearSymbolAt γc u₁bar u₂bar K qc)ᵀ *ᵥ adjointVectorA γc u₂bar K qc) 0 = 0 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      linearSymbolAt_00, linearSymbolAt_10, adjointVectorA_0, adjointVectorA_1,
      adjointVectorA₂_def]
    field_simp [hγ, hu₂, hK]; ring
  have hr1 : ((linearSymbolAt γc u₁bar u₂bar K qc)ᵀ *ᵥ adjointVectorA γc u₂bar K qc) 1 = 0 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      linearSymbolAt_01, linearSymbolAt_11, adjointVectorA_0, adjointVectorA_1,
      adjointVectorA₂_def]
    field_simp [hγ, hu₂, hK]; linarith [hc]
  ext i; fin_cases i
  · exact hr0
  · exact hr1

theorem linearStabilityMatrix_transpose_mulVec_adjointVectorA {γc u₁bar u₂bar : ℝ} {K : ℝ → ℝ}
    {qc : ℝ} (hc : γc ^ 2 * u₁bar * u₂bar * kernelFourierCos K qc ^ 2 = 1) :
    (linearStabilityMatrix γc u₁bar u₂bar K qc)ᵀ *ᵥ adjointVectorA γc u₂bar K qc = 0 := by
  rw [linearStabilityMatrix_eq_neg_sq_smul_linearSymbolAt, Matrix.transpose_smul,
    Matrix.smul_mulVec, linearSymbolAt_transpose_mulVec_adjointVectorA hc, smul_zero]

theorem linearSymbolAt_mulVec_eq_zero_iff {γc u₁bar u₂bar : ℝ} {K : ℝ → ℝ} {qc : ℝ}
    (hc : γc ^ 2 * u₁bar * u₂bar * kernelFourierCos K qc ^ 2 = 1) (v : Fin 2 → ℝ) :
    linearSymbolAt γc u₁bar u₂bar K qc *ᵥ v = 0 ↔
      v = v 0 • modeVectorRho γc u₁bar K qc := by
  obtain ⟨hγ, hu₁, _, hK⟩ := critical_ne_zero hc
  refine ⟨fun hv ↦ ?_, fun hv ↦ by
    rw [hv, Matrix.mulVec_smul, linearSymbolAt_mulVec_modeVectorRho hc, smul_zero]⟩
  have hr0 := congr_fun hv 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, linearSymbolAt_00, linearSymbolAt_01,
    Pi.zero_apply] at hr0
  have hc1 : v 1 = (v 0 • modeVectorRho γc u₁bar K qc) 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, modeVectorRho_1, modeVectorRho₂_def]
    field_simp [hγ, hu₁, hK]; linarith
  ext i; fin_cases i
  · simp
  · exact hc1

theorem linearSymbolAt_transpose_mulVec_eq_zero_iff {γc u₁bar u₂bar : ℝ} {K : ℝ → ℝ} {qc : ℝ}
    (hc : γc ^ 2 * u₁bar * u₂bar * kernelFourierCos K qc ^ 2 = 1) (v : Fin 2 → ℝ) :
    (linearSymbolAt γc u₁bar u₂bar K qc)ᵀ *ᵥ v = 0 ↔
      v = v 0 • adjointVectorA γc u₂bar K qc := by
  obtain ⟨hγ, _, hu₂, hK⟩ := critical_ne_zero hc
  refine ⟨fun hv ↦ ?_, fun hv ↦ by
    rw [hv, Matrix.mulVec_smul, linearSymbolAt_transpose_mulVec_adjointVectorA hc, smul_zero]⟩
  have hr0 := congr_fun hv 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
    linearSymbolAt_00, linearSymbolAt_10, Pi.zero_apply] at hr0
  have hc1 : v 1 = (v 0 • adjointVectorA γc u₂bar K qc) 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, adjointVectorA_1, adjointVectorA₂_def]
    field_simp [hγ, hu₂, hK]; linarith
  ext i; fin_cases i
  · simp
  · exact hc1

/-! ### 3. Order `ε` Mode Selection & Integral Operator Action -/

private theorem hasDerivAt_cexp_mul (c : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (c * (y : ℂ))) (c * Complex.exp (c * (x : ℂ))) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ c * (y : ℂ)) c x := by
    simpa using Complex.ofRealCLM.hasDerivAt.const_mul c
  simpa [mul_comm] using hlin.cexp

/-- `HasDerivAt` for a conjugate Fourier pair `z₁ e^{i q x} + z₂ e^{-i q x}`. -/
theorem hasDerivAt_conj_pair (z₁ z₂ : ℂ) (q x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ z₁ * Complex.exp (Complex.I * (q : ℂ) * (y : ℂ)) +
        z₂ * Complex.exp (-Complex.I * (q : ℂ) * (y : ℂ)))
      (Complex.I * (q : ℂ) * (z₁ * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) -
        z₂ * Complex.exp (-Complex.I * (q : ℂ) * (x : ℂ)))) x := by
  have h1 := (hasDerivAt_cexp_mul (Complex.I * (q : ℂ)) x).const_mul z₁
  have h2 := (hasDerivAt_cexp_mul (-Complex.I * (q : ℂ)) x).const_mul z₂
  convert h1.add h2 using 1
  ring

/-- Derivative of a conjugate Fourier pair `z₁ e^{i q x} + z₂ e^{-i q x}`. -/
theorem deriv_conj_pair (z₁ z₂ : ℂ) (q x : ℝ) :
    deriv (fun y : ℝ ↦ z₁ * Complex.exp (Complex.I * (q : ℂ) * (y : ℂ)) +
        z₂ * Complex.exp (-Complex.I * (q : ℂ) * (y : ℂ))) x =
      Complex.I * (q : ℂ) * (z₁ * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) -
        z₂ * Complex.exp (-Complex.I * (q : ℂ) * (x : ℂ))) :=
  (hasDerivAt_conj_pair z₁ z₂ q x).deriv

/-- Action of `periodicKernelConvC 1 K` on a constant function `c`. -/
theorem periodicKernelConvC_const {K : ℝ → ℝ} (hK : IsSymmetricCompactKernel 1 K)
    (c : ℂ) (x : ℝ) : periodicKernelConvC 1 K (fun _ ↦ c) x = c := by
  rw [periodicKernelConvC_apply, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, hK.integral_eq_one, Complex.ofReal_one, one_mul]

/-- Action of `periodicKernelConvC 1 K` on `c * e^{i q x}`. -/
theorem periodicKernelConvC_const_mul_exp {K : ℝ → ℝ}
    (hK : IsSymmetricCompactKernel 1 K) (c : ℂ) (q x : ℝ) :
    periodicKernelConvC 1 K (fun z ↦ c * Complex.exp (Complex.I * (q : ℂ) * (z : ℂ))) x =
      c * (kernelFourierCos K q : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) := by
  rw [periodicKernelConvC_apply]
  have hmul : (fun y : ℝ ↦ (K y : ℂ) * (c * Complex.exp (Complex.I * (q : ℂ) *
      ((x - y : ℝ) : ℂ)))) =
      fun y ↦ c * ((K y : ℂ) * Complex.exp (Complex.I * (q : ℂ) * ((x - y : ℝ) : ℂ))) :=
    funext fun y ↦ by ring
  rw [hmul, intervalIntegral.integral_const_mul]
  change c * periodicKernelConvC 1 K (fun w ↦ Complex.exp (Complex.I * (q : ℂ) * (w : ℂ))) x = _
  rw [periodicKernelConvC_exp hK q x]
  ring

/-- Action of `periodicKernelConvC 1 K` on `z₁ e^{i q x} + z₂ e^{-i q x}`. -/
theorem periodicKernelConvC_conj_pair {K : ℝ → ℝ} (hK : IsSymmetricCompactKernel 1 K)
    (z₁ z₂ : ℂ) (q x : ℝ) :
    periodicKernelConvC 1 K (fun y : ℝ ↦ z₁ * Complex.exp (Complex.I * (q : ℂ) * (y : ℂ)) +
        z₂ * Complex.exp (-Complex.I * (q : ℂ) * (y : ℂ))) x =
      (kernelFourierCos K q : ℂ) * (z₁ * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) +
        z₂ * Complex.exp (-Complex.I * (q : ℂ) * (x : ℂ))) := by
  have hc1 : Continuous (fun y : ℝ ↦ z₁ * Complex.exp (Complex.I * (q : ℂ) * (y : ℂ))) :=
    continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))
  have hc2 : Continuous (fun y : ℝ ↦ z₂ * Complex.exp (-Complex.I * (q : ℂ) * (y : ℂ))) :=
    continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))
  have hsum : (fun y : ℝ ↦ z₁ * Complex.exp (Complex.I * (q : ℂ) * (y : ℂ)) +
      z₂ * Complex.exp (-Complex.I * (q : ℂ) * (y : ℂ))) =
      (fun y : ℝ ↦ z₁ * Complex.exp (Complex.I * (q : ℂ) * (y : ℂ))) +
        (fun y : ℝ ↦ z₂ * Complex.exp (-Complex.I * (q : ℂ) * (y : ℂ))) := rfl
  rw [hsum, periodicKernelConvC_add_right hK.integrable hc1 hc2, Pi.add_apply,
    periodicKernelConvC_const_mul_exp hK z₁ q x]
  have heq : (fun y : ℝ ↦ z₂ * Complex.exp (-Complex.I * (q : ℂ) * (y : ℂ))) =
      fun y : ℝ ↦ z₂ * Complex.exp (Complex.I * ((-q : ℝ) : ℂ) * (y : ℂ)) := by
    ext y; push_cast; ring_nf
  rw [heq, periodicKernelConvC_const_mul_exp hK z₂ (-q) x, kernelFourierCos_neg]
  rw [show Complex.I * ((-q : ℝ) : ℂ) * (x : ℂ) = -Complex.I * (q : ℂ) * (x : ℂ) by
    push_cast; ring]
  ring

/-- Action of `∂ₓₓ ℒ^{γc}` on a plane-wave mode `v e^{i q x}` via `periodicKernelConvC`
(Equations `\eqref{eq:sol1}`--`\eqref{eq:hat_K}`). -/
theorem periodicKernelConvC_exp_mode_deriv2 {γc u₁bar u₂bar : ℝ} {K : ℝ → ℝ}
    (hK : IsSymmetricCompactKernel 1 K) (v : Fin 2 → ℂ) (q x : ℝ) :
    let mode₀ : ℝ → ℂ := fun z ↦ v 0 * Complex.exp (Complex.I * (q : ℂ) * (z : ℂ))
    let mode₁ : ℝ → ℂ := fun z ↦ v 1 * Complex.exp (Complex.I * (q : ℂ) * (z : ℂ))
    (iteratedDeriv 2 (fun y ↦ mode₀ y + (γc * u₁bar : ℂ) * periodicKernelConvC 1 K mode₁ y) x =
      -((q : ℂ) ^ 2) * (((linearSymbolAt γc u₁bar u₂bar K q).map Complex.ofReal) *ᵥ v) 0 *
        Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) ∧
    (iteratedDeriv 2 (fun y ↦ mode₁ y + (γc * u₂bar : ℂ) * periodicKernelConvC 1 K mode₀ y) x =
      -((q : ℂ) ^ 2) * (((linearSymbolAt γc u₁bar u₂bar K q).map Complex.ofReal) *ᵥ v) 1 *
        Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) := by
  intro mode₀ mode₁
  have hd2 : ∀ (C : ℂ),
      iteratedDeriv 2 (fun y : ℝ ↦ C * Complex.exp (Complex.I * (q : ℂ) * (y : ℂ))) x =
        -((q : ℂ) ^ 2) * C * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) := by
    intro C
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
    have hd1 : deriv (fun y : ℝ ↦ C * Complex.exp (Complex.I * (q : ℂ) * (y : ℂ))) =
        fun y : ℝ ↦ (C * (Complex.I * (q : ℂ))) * Complex.exp (Complex.I * (q : ℂ) * (y : ℂ)) :=
      funext fun y ↦ ((hasDerivAt_cexp_mul (Complex.I * (q : ℂ)) y).const_mul C).deriv.trans
        (by ring)
    rw [hd1, ((hasDerivAt_cexp_mul (Complex.I * (q : ℂ)) x).const_mul _).deriv]
    have hI2 : (Complex.I : ℂ) * Complex.I = -1 := Complex.I_mul_I
    calc C * (Complex.I * (q : ℂ)) *
          (Complex.I * (q : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)))
        = (Complex.I * Complex.I) * (q : ℂ) ^ 2 * C * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) :=
            by ring
      _ = _ := by rw [hI2]; ring
  constructor
  · rw [show (fun y ↦ mode₀ y + (γc * u₁bar : ℂ) * periodicKernelConvC 1 K mode₁ y) =
        fun y : ℝ ↦ (v 0 + (γc * u₁bar : ℂ) * v 1 * (kernelFourierCos K q : ℂ)) *
          Complex.exp (Complex.I * (q : ℂ) * (y : ℂ)) from funext fun y ↦ by
        simp only [mode₀, mode₁, periodicKernelConvC_const_mul_exp hK]; ring, hd2]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      linearSymbolAt_00, linearSymbolAt_01, Complex.ofReal_one, Complex.ofReal_mul]; ring
  · rw [show (fun y ↦ mode₁ y + (γc * u₂bar : ℂ) * periodicKernelConvC 1 K mode₀ y) =
        fun y : ℝ ↦ (v 1 + (γc * u₂bar : ℂ) * v 0 * (kernelFourierCos K q : ℂ)) *
          Complex.exp (Complex.I * (q : ℂ) * (y : ℂ)) from funext fun y ↦ by
        simp only [mode₀, mode₁, periodicKernelConvC_const_mul_exp hK]; ring, hd2]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      linearSymbolAt_10, linearSymbolAt_11, Complex.ofReal_one, Complex.ofReal_mul]; ring

/-- Order-`ε` kernel triviality (`\eqref{eq:solm}`). -/
theorem order_one_mode_kernel {γc u₁bar u₂bar : ℝ} {K : ℝ → ℝ} {q : ℝ}
    (hq : q ≠ 0) (hdet : γc ^ 2 * u₁bar * u₂bar * kernelFourierCos K q ^ 2 ≠ 1)
    {v : Fin 2 → ℝ} (hv : -(q ^ 2) • (linearSymbolAt γc u₁bar u₂bar K q *ᵥ v) = 0) :
    v = 0 := by
  have hmul : linearSymbolAt γc u₁bar u₂bar K q *ᵥ v = 0 :=
    (smul_eq_zero.mp hv).resolve_left (neg_ne_zero.mpr (pow_ne_zero 2 hq))
  have hr0 := congr_fun hmul 0
  have hr1 := congr_fun hmul 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, linearSymbolAt_00, linearSymbolAt_01,
    linearSymbolAt_10, linearSymbolAt_11, Pi.zero_apply, one_mul] at hr0 hr1
  have hdet' : 1 - γc ^ 2 * u₁bar * u₂bar * kernelFourierCos K q ^ 2 ≠ 0 :=
    sub_ne_zero.mpr hdet.symm
  have hv0 : v 0 = 0 := by
    apply (mul_eq_zero.mp _).resolve_left hdet'
    linear_combination hr0 - (γc * u₁bar * kernelFourierCos K q) * hr1
  have hv1 : v 1 = 0 := by linear_combination hr1 - (γc * u₂bar * kernelFourierCos K q) * hv0
  ext i; fin_cases i
  · exact hv0
  · exact hv1

/-- Complex-coefficient version of `order_one_mode_kernel` for `linearStabilityMatrix`. -/
theorem order_one_mode_kernel_complex {γc u₁bar u₂bar : ℝ} {K : ℝ → ℝ} {q : ℝ}
    (hq : q ≠ 0) (hdet : γc ^ 2 * u₁bar * u₂bar * kernelFourierCos K q ^ 2 ≠ 1)
    {v : Fin 2 → ℂ}
    (hv : (linearStabilityMatrix γc u₁bar u₂bar K q).map Complex.ofReal *ᵥ v = 0) :
    v = 0 := by
  have hq2 : (-(q ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast neg_ne_zero.mpr (pow_ne_zero 2 hq)
  have hr0 := congr_fun hv 0
  have hr1 := congr_fun hv 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
    linearStabilityMatrix_apply_00, linearStabilityMatrix_apply_01,
    linearStabilityMatrix_apply_10, linearStabilityMatrix_apply_11, Pi.zero_apply] at hr0 hr1
  have hr0' : v 0 + (γc * u₁bar * kernelFourierCos K q : ℂ) * v 1 = 0 := by
    apply (mul_eq_zero.mp _).resolve_left hq2; push_cast at hr0 ⊢; linear_combination hr0
  have hr1' : (γc * u₂bar * kernelFourierCos K q : ℂ) * v 0 + v 1 = 0 := by
    apply (mul_eq_zero.mp _).resolve_left hq2; push_cast at hr1 ⊢; linear_combination hr1
  have hdet' : (1 - γc ^ 2 * u₁bar * u₂bar * kernelFourierCos K q ^ 2 : ℂ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr hdet.symm
  have hv0 : v 0 = 0 := by
    apply (mul_eq_zero.mp _).resolve_left hdet'
    linear_combination hr0' - (γc * u₁bar * kernelFourierCos K q : ℂ) * hr1'
  have hv1 : v 1 = 0 := by rw [hv0, mul_zero, zero_add] at hr1'; exact hr1'
  ext i; fin_cases i
  · exact hv0
  · exact hv1

/-- Only `m = 0` and `m = ±k` survive in `\eqref{eq:w1}`. -/
theorem order_one_mode_selection {γc u₁bar u₂bar : ℝ} {K : ℝ → ℝ} {q : ℤ → ℝ} {k : ℕ}
    (hqnz : ∀ m : ℤ, m ≠ 0 → q m ≠ 0)
    (huniq : ∀ m : ℤ, m ≠ 0 → m ≠ k → m ≠ -(k : ℤ) →
      γc ^ 2 * u₁bar * u₂bar * kernelFourierCos K (q m) ^ 2 ≠ 1)
    {v : ℤ → Fin 2 → ℂ}
    (hsol : ∀ m : ℤ,
      (linearStabilityMatrix γc u₁bar u₂bar K (q m)).map Complex.ofReal *ᵥ v m = 0)
    {m : ℤ} (hm0 : m ≠ 0) (hmk : m ≠ k) (hmnk : m ≠ -(k : ℤ)) : v m = 0 :=
  order_one_mode_kernel_complex (hqnz m hm0) (huniq m hm0 hmk hmnk) (hsol m)

/-! ### 4. `L²([-L/2, L/2])` Fourier Orthogonality -/

/-- `L²(-L/2, L/2; ℂ²)` inner product `⟨f, g⟩ = ∫_{-L/2}^{L/2} ∑ᵢ fᵢ(x) gᵢ(x)* dx`. -/
def l2InnerProdC (L : ℝ) (f g : ℝ → Fin 2 → ℂ) : ℂ :=
  ∫ x in (-L / 2)..(L / 2), ∑ i : Fin 2, f x i * star (g x i)

theorem l2InnerProdC_def (L : ℝ) (f g : ℝ → Fin 2 → ℂ) :
    l2InnerProdC L f g =
      ∫ x in (-L / 2)..(L / 2), ∑ i : Fin 2, f x i * star (g x i) := rfl

private theorem continuous_cexp_mode (c : ℂ) :
    Continuous (fun x : ℝ ↦ Complex.exp (c * (x : ℂ))) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

/-- Continuity of a conjugate Fourier pair `z₁ e^{i q x} + z₂ e^{-i q x}`. -/
theorem continuous_conjPair (z₁ z₂ : ℂ) (q : ℝ) :
    Continuous (fun x : ℝ ↦ z₁ * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) +
      z₂ * Complex.exp (-Complex.I * (q : ℂ) * (x : ℂ))) :=
  (continuous_const.mul (continuous_cexp_mode _)).add
    (continuous_const.mul (continuous_cexp_mode _))

/-- Left-additivity of `l2InnerProdC` for continuous functions. -/
theorem l2InnerProdC_add_left (L : ℝ) {f₁ f₂ g : ℝ → Fin 2 → ℂ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hg : Continuous g) :
    l2InnerProdC L (f₁ + f₂) g = l2InnerProdC L f₁ g + l2InnerProdC L f₂ g := by
  rw [l2InnerProdC_def, l2InnerProdC_def, l2InnerProdC_def]
  have hint : ∀ f : ℝ → Fin 2 → ℂ, Continuous f →
      IntervalIntegrable (fun x ↦ ∑ i : Fin 2, f x i * star (g x i)) volume (-L / 2) (L / 2) := by
    intro f hf
    have hterm : ∀ i : Fin 2, Continuous (fun x ↦ f x i * star (g x i)) := fun i ↦
      ((continuous_apply i).comp hf).mul (continuous_star.comp ((continuous_apply i).comp hg))
    have hcont : Continuous (fun x ↦ ∑ i : Fin 2, f x i * star (g x i)) := by
      simp only [Fin.sum_univ_two]; exact (hterm 0).add (hterm 1)
    exact hcont.continuousOn.intervalIntegrable
  rw [show (fun x ↦ ∑ i : Fin 2, (f₁ + f₂) x i * star (g x i)) = fun x ↦
      (∑ i : Fin 2, f₁ x i * star (g x i)) + (∑ i : Fin 2, f₂ x i * star (g x i)) from
      funext fun x ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib],
    intervalIntegral.integral_add (hint f₁ hf₁) (hint f₂ hf₂)]

/-- Complex exponential orthogonality on `[-L/2, L/2]` for harmonics of `q = 2π k / L`. -/
theorem integral_exp_mul_exp_neg_eq {L : ℝ} (hL : L ≠ 0) {k : ℤ} (hk : k ≠ 0) (m n : ℤ) :
    let q : ℝ := 2 * Real.pi * (k : ℝ) / L
    ∫ x in (-L / 2)..(L / 2),
      Complex.exp (Complex.I * (m : ℂ) * (q : ℂ) * (x : ℂ)) *
        Complex.exp (-Complex.I * (n : ℂ) * (q : ℂ) * (x : ℂ)) =
      if m = n then (L : ℂ) else 0 := by
  intro q
  by_cases hmn : m = n
  · subst hmn; simp only [↓reduceIte]
    rw [show (fun x : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (q : ℂ) * (x : ℂ)) *
        Complex.exp (-Complex.I * (m : ℂ) * (q : ℂ) * (x : ℂ))) = fun _ ↦ (1 : ℂ) from
        funext fun x ↦ by rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul, mul_one]
    exact_mod_cast (by ring : L / 2 - -L / 2 = L)
  · simp only [hmn, ↓reduceIte]
    let N : ℤ := (m - n) * k
    have hN : N ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hmn) hk
    let c : ℂ := Complex.I * ((2 * Real.pi * (N : ℝ) / L : ℝ) : ℂ)
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr
      (div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
        (Int.cast_ne_zero.mpr hN)) hL))
    have hderiv : ∀ x ∈ uIcc (-L / 2) (L / 2),
        HasDerivAt (fun y : ℝ ↦ Complex.exp (c * (y : ℂ)) / c) (Complex.exp (c * (x : ℂ))) x :=
      fun x _ ↦ by simpa [mul_div_cancel_left₀ _ hc] using (hasDerivAt_cexp_mul c x).div_const c
    rw [show (fun x : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (q : ℂ) * (x : ℂ)) *
        Complex.exp (-Complex.I * (n : ℂ) * (q : ℂ) * (x : ℂ))) =
        fun x : ℝ ↦ Complex.exp (c * (x : ℂ)) from funext fun x ↦ by
        rw [← Complex.exp_add]; congr 1; simp only [c, N, q]; push_cast; field_simp [hL]; ring,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (continuous_cexp_mode c).continuousOn.intervalIntegrable]
    have hplus : c * ((L / 2 : ℝ) : ℂ) = ((N : ℝ) * Real.pi : ℂ) * Complex.I := by
      simp only [c]; push_cast; field_simp [hL]
    have hminus : c * ((-L / 2 : ℝ) : ℂ) = -(((N : ℝ) * Real.pi : ℂ) * Complex.I) := by
      simp only [c]; push_cast; field_simp [hL]
    have hsin : Complex.sin (((N : ℝ) * Real.pi : ℝ) : ℂ) = 0 := by
      rw [← Complex.ofReal_sin]; exact_mod_cast Real.sin_int_mul_pi N
    have hexp_neg : Complex.exp (-(((N : ℝ) * Real.pi : ℂ) * Complex.I)) =
        Complex.cos (((N : ℝ) * Real.pi : ℝ) : ℂ) -
          Complex.sin (((N : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
      rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; push_cast; ring
    rw [hplus, hminus, Complex.exp_mul_I, hexp_neg]
    push_cast at hsin ⊢; rw [hsin]; ring

/-- Complex conjugate of `exp (I * r)`. -/
theorem star_cexp_I_mul (r : ℝ) :
    star (Complex.exp (Complex.I * (r : ℂ))) = Complex.exp (-Complex.I * (r : ℂ)) := by
  change (starRingEnd ℂ) (Complex.exp (Complex.I * (r : ℂ))) = _
  rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_I]

/-- Complex conjugate of `exp (-I * r)`. -/
theorem star_cexp_neg_I_mul (r : ℝ) :
    star (Complex.exp (-Complex.I * (r : ℂ))) = Complex.exp (Complex.I * (r : ℂ)) := by
  change (starRingEnd ℂ) (Complex.exp (-Complex.I * (r : ℂ))) = _
  rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_I]

/-- Integral of a conjugate Fourier pair against `exp (-I * n * q * x)`. -/
theorem integral_conj_pair_exp {L : ℝ} (hL : L ≠ 0) {k : ℤ} (hk : k ≠ 0)
    (m n : ℤ) (z₁ z₂ : ℂ) :
    let q : ℝ := 2 * Real.pi * (k : ℝ) / L
    ∫ x in (-L / 2)..(L / 2),
      (z₁ * Complex.exp (Complex.I * (m : ℂ) * (q : ℂ) * (x : ℂ)) +
        z₂ * Complex.exp (-Complex.I * (m : ℂ) * (q : ℂ) * (x : ℂ))) *
        Complex.exp (-Complex.I * (n : ℂ) * (q : ℂ) * (x : ℂ)) =
      (if m = n then (L : ℂ) * z₁ else 0) + (if -m = n then (L : ℂ) * z₂ else 0) := by
  intro q
  let f1 : ℝ → ℂ := fun x ↦ z₁ * (Complex.exp (Complex.I * (m : ℂ) * (q : ℂ) * (x : ℂ)) *
    Complex.exp (-Complex.I * (n : ℂ) * (q : ℂ) * (x : ℂ)))
  let f2 : ℝ → ℂ := fun x ↦ z₂ * (Complex.exp (Complex.I * ((-m : ℤ) : ℂ) * (q : ℂ) * (x : ℂ)) *
    Complex.exp (-Complex.I * (n : ℂ) * (q : ℂ) * (x : ℂ)))
  have hf1 : IntervalIntegrable f1 volume (-L / 2) (L / 2) := (continuous_const.mul
    ((continuous_cexp_mode _).mul (continuous_cexp_mode _))).continuousOn.intervalIntegrable
  have hf2 : IntervalIntegrable f2 volume (-L / 2) (L / 2) := (continuous_const.mul
    ((continuous_cexp_mode _).mul (continuous_cexp_mode _))).continuousOn.intervalIntegrable
  have h1 : ∫ x in (-L / 2)..(L / 2), f1 x = if m = n then (L : ℂ) * z₁ else 0 := by
    simp only [f1, intervalIntegral.integral_const_mul]
    rw [integral_exp_mul_exp_neg_eq hL hk m n]; split_ifs <;> ring
  have h2 : ∫ x in (-L / 2)..(L / 2), f2 x = if -m = n then (L : ℂ) * z₂ else 0 := by
    simp only [f2, intervalIntegral.integral_const_mul]
    rw [integral_exp_mul_exp_neg_eq hL hk (-m) n]; split_ifs <;> ring
  rw [show (fun x : ℝ ↦ (z₁ * Complex.exp (Complex.I * (m : ℂ) * (q : ℂ) * (x : ℂ)) +
      z₂ * Complex.exp (-Complex.I * (m : ℂ) * (q : ℂ) * (x : ℂ))) *
      Complex.exp (-Complex.I * (n : ℂ) * (q : ℂ) * (x : ℂ))) = fun x ↦ f1 x + f2 x from
      funext fun x ↦ by
        simp only [f1, f2, Int.cast_neg]
        rw [show Complex.I * (-(m : ℂ)) * (q : ℂ) * (x : ℂ) =
          -Complex.I * (m : ℂ) * (q : ℂ) * (x : ℂ) by ring]
        ring,
    intervalIntegral.integral_add hf1 hf2, h1, h2]

/-- Inner product of a scalar-valued mode times a vector `v` against a constant vector `w`. -/
theorem l2InnerProdC_mode_mul_const {L : ℝ} (s : ℝ → ℂ) (v w : Fin 2 → ℂ) :
    l2InnerProdC L (fun x ↦ s x • v) (fun _ ↦ w) =
      (∫ x in (-L / 2)..(L / 2), s x) * (∑ i : Fin 2, v i * star (w i)) := by
  rw [l2InnerProdC_def, show (fun x ↦ ∑ i : Fin 2, (s x • v) i * star (w i)) = fun x ↦
      s x * (∑ i : Fin 2, v i * star (w i)) from funext fun x ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]; ring,
    intervalIntegral.integral_mul_const]

/-- Inner product of an `m`-th conjugate Fourier pair vector against `e^{i q x} w` (`m ≥ 0`). -/
theorem l2InnerProdC_conj_pair_adjointMode {L : ℝ} (hL : L ≠ 0) {k : ℤ} (hk : k ≠ 0)
    (m : ℤ) (hm : 0 ≤ m) (z₁ z₂ : ℂ) (v w : Fin 2 → ℂ) :
    let q : ℝ := 2 * Real.pi * (k : ℝ) / L
    l2InnerProdC L (fun x ↦ (z₁ * Complex.exp (Complex.I * (m : ℂ) * (q : ℂ) * (x : ℂ)) +
        z₂ * Complex.exp (-Complex.I * (m : ℂ) * (q : ℂ) * (x : ℂ))) • v)
        (fun x ↦ Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) • w) =
      if m = 1 then (L : ℂ) * z₁ * (∑ i : Fin 2, v i * star (w i)) else 0 := by
  intro q; rw [l2InnerProdC_def]
  have hfn : (fun x : ℝ ↦ ∑ i : Fin 2,
      ((z₁ * Complex.exp (Complex.I * (m : ℂ) * (q : ℂ) * (x : ℂ)) +
        z₂ * Complex.exp (-Complex.I * (m : ℂ) * (q : ℂ) * (x : ℂ))) • v) i *
      star ((Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) • w) i)) = fun x : ℝ ↦
      ((z₁ * Complex.exp (Complex.I * (m : ℂ) * (q : ℂ) * (x : ℂ)) +
        z₂ * Complex.exp (-Complex.I * (m : ℂ) * (q : ℂ) * (x : ℂ))) *
        Complex.exp (-Complex.I * ((1 : ℤ) : ℂ) * (q : ℂ) * (x : ℂ))) *
        (∑ i : Fin 2, v i * star (w i)) := by
    ext x
    have hst : star (Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) =
        Complex.exp (-Complex.I * ((1 : ℤ) : ℂ) * (q : ℂ) * (x : ℂ)) := by
      rw [show Complex.I * (q : ℂ) * (x : ℂ) = Complex.I * ((q * x : ℝ) : ℂ) by push_cast; ring,
        star_cexp_I_mul]; push_cast; ring_nf
    simp only [Pi.smul_apply, smul_eq_mul, star_mul', hst, Fin.sum_univ_two]; ring
  rw [hfn, intervalIntegral.integral_mul_const, integral_conj_pair_exp hL hk m 1 z₁ z₂]
  have hne : -m ≠ 1 := by omega
  simp only [hne, ↓reduceIte, add_zero]; split_ifs <;> ring

/-- Inner product of an `m`-th conjugate Fourier pair vector against a fundamental adjoint pair
(`m ≥ 0`). -/
theorem l2InnerProdC_conj_pair_adjoint_pair {L : ℝ} (hL : L ≠ 0) {k : ℤ} (hk : k ≠ 0)
    (m : ℤ) (hm : 0 ≤ m) (z₁ z₂ a₁ a₂ : ℂ) (v w : Fin 2 → ℂ) :
    let q : ℝ := 2 * Real.pi * (k : ℝ) / L
    l2InnerProdC L (fun x ↦ (z₁ * Complex.exp (Complex.I * (m : ℂ) * (q : ℂ) * (x : ℂ)) +
        z₂ * Complex.exp (-Complex.I * (m : ℂ) * (q : ℂ) * (x : ℂ))) • v)
        (fun x ↦ (a₁ * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) +
          a₂ * Complex.exp (-Complex.I * (q : ℂ) * (x : ℂ))) • w) =
      if m = 1 then (L : ℂ) * (z₁ * star a₁ + z₂ * star a₂) * (∑ i : Fin 2, v i * star (w i))
      else 0 := by
  intro q; rw [l2InnerProdC_def]
  let f1 : ℝ → ℂ := fun x ↦ star a₁ *
    ((z₁ * Complex.exp (Complex.I * (m : ℂ) * (q : ℂ) * (x : ℂ)) +
      z₂ * Complex.exp (-Complex.I * (m : ℂ) * (q : ℂ) * (x : ℂ))) *
      Complex.exp (-Complex.I * ((1 : ℤ) : ℂ) * (q : ℂ) * (x : ℂ)))
  let f2 : ℝ → ℂ := fun x ↦ star a₂ *
    ((z₁ * Complex.exp (Complex.I * (m : ℂ) * (q : ℂ) * (x : ℂ)) +
      z₂ * Complex.exp (-Complex.I * (m : ℂ) * (q : ℂ) * (x : ℂ))) *
      Complex.exp (-Complex.I * ((-1 : ℤ) : ℂ) * (q : ℂ) * (x : ℂ)))
  have hst : ∀ x : ℝ, star (a₁ * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) +
      a₂ * Complex.exp (-Complex.I * (q : ℂ) * (x : ℂ))) =
      star a₁ * Complex.exp (-Complex.I * ((1 : ℤ) : ℂ) * (q : ℂ) * (x : ℂ)) +
        star a₂ * Complex.exp (-Complex.I * ((-1 : ℤ) : ℂ) * (q : ℂ) * (x : ℂ)) := fun x ↦ by
    rw [star_add, star_mul', star_mul',
      show Complex.I * (q : ℂ) * (x : ℂ) = Complex.I * ((q * x : ℝ) : ℂ) by push_cast; ring,
      show -Complex.I * (q : ℂ) * (x : ℂ) = -Complex.I * ((q * x : ℝ) : ℂ) by push_cast; ring,
      star_cexp_I_mul, star_cexp_neg_I_mul]; push_cast; ring_nf
  have hf1' : Continuous (fun x : ℝ ↦ (z₁ * Complex.exp (Complex.I * (m : ℂ) * (q : ℂ) * (x : ℂ)) +
      z₂ * Complex.exp (-Complex.I * (m : ℂ) * (q : ℂ) * (x : ℂ))) *
      Complex.exp (-Complex.I * ((1 : ℤ) : ℂ) * (q : ℂ) * (x : ℂ))) :=
    ((continuous_const.mul (continuous_cexp_mode _)).add
      (continuous_const.mul (continuous_cexp_mode _))).mul (continuous_cexp_mode _)
  have hf2' : Continuous (fun x : ℝ ↦ (z₁ * Complex.exp (Complex.I * (m : ℂ) * (q : ℂ) * (x : ℂ)) +
      z₂ * Complex.exp (-Complex.I * (m : ℂ) * (q : ℂ) * (x : ℂ))) *
      Complex.exp (-Complex.I * ((-1 : ℤ) : ℂ) * (q : ℂ) * (x : ℂ))) :=
    ((continuous_const.mul (continuous_cexp_mode _)).add
      (continuous_const.mul (continuous_cexp_mode _))).mul (continuous_cexp_mode _)
  have heq : (fun x : ℝ ↦ ∑ i : Fin 2, ((z₁ * Complex.exp (Complex.I * (m : ℂ) * (q : ℂ) *
      (x : ℂ)) + z₂ * Complex.exp (-Complex.I * (m : ℂ) * (q : ℂ) * (x : ℂ))) • v) i *
      star (((a₁ * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) +
        a₂ * Complex.exp (-Complex.I * (q : ℂ) * (x : ℂ))) • w) i)) =
      fun x ↦ (f1 x + f2 x) * (∑ i : Fin 2, v i * star (w i)) := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, star_mul', hst, f1, f2, Fin.sum_univ_two]; ring
  have hi1 : ∫ x in (-L / 2)..(L / 2), f1 x =
      if m = 1 then (L : ℂ) * (z₁ * star a₁) else 0 := by
    simp only [f1, intervalIntegral.integral_const_mul]
    rw [integral_conj_pair_exp hL hk m 1 z₁ z₂]
    have h1 : -m ≠ 1 := by omega
    simp only [h1, ↓reduceIte, add_zero]; split_ifs <;> ring
  have hi2 : ∫ x in (-L / 2)..(L / 2), f2 x =
      if m = 1 then (L : ℂ) * (z₂ * star a₂) else 0 := by
    simp only [f2, intervalIntegral.integral_const_mul]
    rw [integral_conj_pair_exp hL hk m (-1) z₁ z₂]
    have h2 : m ≠ -1 := by omega
    have hmeq : (-m = -1) ↔ m = 1 := by omega
    simp only [h2, ↓reduceIte, zero_add, hmeq]; split_ifs <;> ring
  have hi_add : ∫ x in (-L / 2)..(L / 2), f1 x + f2 x =
      (∫ x in (-L / 2)..(L / 2), f1 x) + ∫ x in (-L / 2)..(L / 2), f2 x :=
    intervalIntegral.integral_add
      ((continuous_const.mul hf1').continuousOn.intervalIntegrable)
      ((continuous_const.mul hf2').continuousOn.intervalIntegrable)
  rw [heq, intervalIntegral.integral_mul_const, hi_add, hi1, hi2]
  split_ifs <;> ring

end Papers.arxiv_2305_14954
