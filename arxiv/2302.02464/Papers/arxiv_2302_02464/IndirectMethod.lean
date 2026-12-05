module

/- Source paper attribution (adapted work):
   Adapted from: Ashutosh Bijalwan and José J Muñoz,
   "On the numerical stability of discretised Optimal Control Problems",
   arXiv:2302.02464 (v1), https://arxiv.org/abs/2302.02464v1,
   DOI: 10.1007/978-3-031-50000-8_13. Copyright (c) 2023 Ashutosh Bijalwan
   and José J Muñoz, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original authors is implied.
-/

public import PaperLib.Analysis.Calculus.AdjointSensitivity.FirstOrder
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Indirect Method for Continuous and Time-Discretised Optimal Control Problems

Lean 4 formalization (under standard Lean axioms) of Section 2 ("Optimal Control Problem:
Indirect Method") of Ashutosh Bijalwan and José J Muñoz, *On the numerical stability of
discretised Optimal Control Problems* (`arXiv:2302.02464v1`).

Working on finite-dimensional coordinate spaces `Fin d → ℝ` (state and costate) and `Fin m → ℝ`
(control input), this module develops:

1. **Continuous quadratic-cost optimal control formulation**: the quadratic state-tracking and
   control-effort running cost (`Papers.arxiv_2302_02464.quadraticRunningCost`), Bolza/Lagrange
   integral objective (`Papers.arxiv_2302_02464.quadraticObjective`), and first-order state
   initial-value problem (`Papers.arxiv_2302_02464.IsStateIVP`).
2. **Control Hamiltonian, augmented Lagrangian, and integration by parts**: the Pontryagin/Bryson–Ho
   control Hamiltonian (`Papers.arxiv_2302_02464.controlHamiltonian`), the multiplier-augmented
   Lagrangian functional (`Papers.arxiv_2302_02464.augmentedLagrangian`), reduction to the
   objective on feasible state trajectories
   (`Papers.arxiv_2302_02464.augmentedLagrangian_eq_quadraticObjective_of_isStateIVP`), and the
   integration-by-parts identity (`Papers.arxiv_2302_02464.augmentedLagrangian_eq_ibp`).
3. **Coordinate gradients, Jacobians, and Euler–Lagrange HBVP**: coordinate gradients
   (`Papers.arxiv_2302_02464.coordGrad`, delegating to `AdjointSensitivity.coordGrad` from
   `PaperLib.Analysis.Calculus.AdjointSensitivity.FirstOrder`) and Jacobian matrices
   (`Papers.arxiv_2302_02464.coordJacobian`, delegating to `AdjointSensitivity.coordJacobian` via
   `Papers.arxiv_2302_02464.coordJacobian_eq_adjointSensitivity`), explicit state, adjoint, and
   control gradients of the control Hamiltonian
   (`Papers.arxiv_2302_02464.coordGrad_controlHamiltonian_state`,
   `Papers.arxiv_2302_02464.coordGrad_controlHamiltonian_adjoint`,
   `Papers.arxiv_2302_02464.coordGrad_controlHamiltonian_control`), and the continuous
   Hamiltonian boundary-value problem (`Papers.arxiv_2302_02464.IsContinuousHBVP`).
   First-variation stationarity and autonomous Hamiltonian conservation are established in
   `Papers.arxiv_2302_02464.VariationalStationarity`.
4. **General `τ`-family time discretisation**: convex/affine two-level time interpolation
   (`Papers.arxiv_2302_02464.tauInterp`, recovering implicit Euler at `τ = 0` and the midpoint
   rule at `τ = 1 / 2`) and the discrete Hamiltonian boundary-value problem
   (`Papers.arxiv_2302_02464.IsTauDiscreteHBVP`).

## Main declarations

* `Papers.arxiv_2302_02464.quadraticRunningCost`,
  `Papers.arxiv_2302_02464.quadraticObjective`,
  `Papers.arxiv_2302_02464.IsStateIVP`
* `Papers.arxiv_2302_02464.controlHamiltonian`,
  `Papers.arxiv_2302_02464.augmentedLagrangian`,
  `Papers.arxiv_2302_02464.augmentedLagrangian_eq_quadraticObjective_of_isStateIVP`,
  `Papers.arxiv_2302_02464.augmentedLagrangian_eq_ibp`
* `Papers.arxiv_2302_02464.coordGrad`,
  `Papers.arxiv_2302_02464.coordGrad_eq_adjointSensitivity`,
  `Papers.arxiv_2302_02464.dotProduct_coordGrad`,
  `Papers.arxiv_2302_02464.coordJacobian`,
  `Papers.arxiv_2302_02464.coordJacobian_eq_adjointSensitivity`,
  `Papers.arxiv_2302_02464.coordJacobian_apply_eq_fderiv`,
  `Papers.arxiv_2302_02464.mulVec_coordJacobian`,
  `Papers.arxiv_2302_02464.dotProduct_transpose_mulVec_coordJacobian`
* `Papers.arxiv_2302_02464.coordGrad_controlHamiltonian_state`,
  `Papers.arxiv_2302_02464.coordGrad_controlHamiltonian_adjoint`,
  `Papers.arxiv_2302_02464.coordGrad_controlHamiltonian_control`
* `Papers.arxiv_2302_02464.IsContinuousHBVP`,
  `Papers.arxiv_2302_02464.IsContinuousHBVP.isStateIVP`,
  `Papers.arxiv_2302_02464.isContinuousHBVP_iff_explicit`
* `Papers.arxiv_2302_02464.tauInterp`,
  `Papers.arxiv_2302_02464.IsTauDiscreteHBVP`,
  `Papers.arxiv_2302_02464.isTauDiscreteHBVP_zero_iff`,
  `Papers.arxiv_2302_02464.isTauDiscreteHBVP_one_half_iff`,
  `Papers.arxiv_2302_02464.exists_isStateIVP_and_isTauDiscreteHBVP_witness`

## Source correspondence

* Continuous state-constrained OCP (`\label{e:1}`, lines 95–101) and quadratic objective functional
  (`\label{e:2}`, lines 103–109): `Papers.arxiv_2302_02464.quadraticRunningCost`,
  `Papers.arxiv_2302_02464.quadraticObjective`, `Papers.arxiv_2302_02464.IsStateIVP`.
* Augmented Lagrangian (`\label{e:3}`, lines 111–115), integration-by-parts rearrangement (line
  120), and control Hamiltonian definition (line 123):
  `Papers.arxiv_2302_02464.controlHamiltonian`,
  `Papers.arxiv_2302_02464.augmentedLagrangian`,
  `Papers.arxiv_2302_02464.augmentedLagrangian_eq_quadraticObjective_of_isStateIVP`,
  `Papers.arxiv_2302_02464.augmentedLagrangian_eq_ibp`.
* Euler–Lagrange HBVP with two-point boundary conditions (`\label{e:5}`, lines
  123–135): `Papers.arxiv_2302_02464.coordGrad`, `Papers.arxiv_2302_02464.coordJacobian`,
  `Papers.arxiv_2302_02464.coordGrad_controlHamiltonian_state`,
  `Papers.arxiv_2302_02464.coordGrad_controlHamiltonian_adjoint`,
  `Papers.arxiv_2302_02464.coordGrad_controlHamiltonian_control`,
  `Papers.arxiv_2302_02464.IsContinuousHBVP`,
  `Papers.arxiv_2302_02464.isContinuousHBVP_iff_explicit`.
* Uniform-step `τ`-family time discretisation of the HBVP (`\label{e:6}`, lines 136–148):
  `Papers.arxiv_2302_02464.tauInterp`, `Papers.arxiv_2302_02464.IsTauDiscreteHBVP`,
  `Papers.arxiv_2302_02464.isTauDiscreteHBVP_zero_iff`,
  `Papers.arxiv_2302_02464.isTauDiscreteHBVP_one_half_iff`.

## Formalization notes

* Display `\label{e:1}` (line 98 of `arXiv:2302.02464v1`) typesets `\max` over `(x(t), u(t))`,
  whereas the immediately preceding prose (line 95) and the linear and nonlinear problem statements
  in Sections 3 and 4 (lines 165 and 386) specify minimization of `J(x, u)`. All functional
  identities, first-order stationarity conditions, conservation laws, and discrete HBVP equations
  in Section 2 are formalized faithfully as stated.
-/

public section

namespace Papers.arxiv_2302_02464

/-! ### Continuous Optimal Control Problem -/

section ContinuousOCP

/-- Quadratic state-tracking and control-effort running cost
`(1 / 2) (x - x_t)ᵀ R (x - x_t) + (α / 2) uᵀ Q u` on state space `Fin d → ℝ` and control space
`Fin m → ℝ`. -/
noncomputable def quadraticRunningCost {d m : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ) (x_t : Fin d → ℝ) (α : ℝ) (x : Fin d → ℝ) (u : Fin m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct (x - x_t) (R.mulVec (x - x_t)) + (α / 2) * dotProduct u (Q.mulVec u)

lemma quadraticRunningCost_def {d m : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ) (x_t : Fin d → ℝ) (α : ℝ) (x : Fin d → ℝ) (u : Fin m → ℝ) :
    quadraticRunningCost R Q x_t α x u =
      (1 / 2 : ℝ) * dotProduct (x - x_t) (R.mulVec (x - x_t)) +
        (α / 2) * dotProduct u (Q.mulVec u) := by
  rfl

@[simp, grind =]
lemma quadraticRunningCost_apply {d m : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ) (x_t : Fin d → ℝ) (α : ℝ) (x : Fin d → ℝ) (u : Fin m → ℝ) :
    quadraticRunningCost R Q x_t α x u =
      (1 / 2 : ℝ) * dotProduct (x - x_t) (R.mulVec (x - x_t)) +
        (α / 2) * dotProduct u (Q.mulVec u) := by
  rw [quadraticRunningCost]

/-- If `R` and `Q` define nonnegative quadratic forms and `0 ≤ α`, the quadratic running cost is
nonnegative for every state `x` and control `u`. -/
theorem quadraticRunningCost_nonneg {d m : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    {Q : Matrix (Fin m) (Fin m) ℝ} (hR : ∀ v, 0 ≤ dotProduct v (R.mulVec v))
    (hQ : ∀ w, 0 ≤ dotProduct w (Q.mulVec w)) (x_t : Fin d → ℝ) {α : ℝ} (hα : 0 ≤ α)
    (x : Fin d → ℝ) (u : Fin m → ℝ) :
    0 ≤ quadraticRunningCost R Q x_t α x u := by
  rw [quadraticRunningCost_def]
  have h1 := hR (x - x_t); have h2 := hQ u; positivity

/-- Quadratic trajectory-optimisation objective functional
`J(x, u) = ∫ t in 0..T, quadraticRunningCost R Q x_t α (x t) (u t)` over `[0, T]`. -/
noncomputable def quadraticObjective {d m : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ) (x_t : Fin d → ℝ) (α T : ℝ)
    (x : ℝ → Fin d → ℝ) (u : ℝ → Fin m → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, quadraticRunningCost R Q x_t α (x t) (u t)

lemma quadraticObjective_def {d m : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ) (x_t : Fin d → ℝ) (α T : ℝ)
    (x : ℝ → Fin d → ℝ) (u : ℝ → Fin m → ℝ) :
    quadraticObjective R Q x_t α T x u =
      ∫ t in (0 : ℝ)..T, quadraticRunningCost R Q x_t α (x t) (u t) := by rfl

@[simp, grind =]
lemma quadraticObjective_apply {d m : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ) (x_t : Fin d → ℝ) (α T : ℝ)
    (x : ℝ → Fin d → ℝ) (u : ℝ → Fin m → ℝ) :
    quadraticObjective R Q x_t α T x u =
      ∫ t in (0 : ℝ)..T, quadraticRunningCost R Q x_t α (x t) (u t) := by rfl

/-- First-order controlled state initial-value problem on `[0, T]`: `x(0) = x_0` and
`x'(t) = f(x(t), u(t))` (two-sided derivative `HasDerivAt`) for every `t ∈ [0, T]`. -/
def IsStateIVP {d m : ℕ} (f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ))
    (x_0 : Fin d → ℝ) (T : ℝ) (x : ℝ → Fin d → ℝ) (u : ℝ → Fin m → ℝ) : Prop :=
  x 0 = x_0 ∧ ∀ t ∈ Set.Icc 0 T, HasDerivAt x (f (x t) (u t)) t

lemma isStateIVP_def {d m : ℕ} (f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ))
    (x_0 : Fin d → ℝ) (T : ℝ) (x : ℝ → Fin d → ℝ) (u : ℝ → Fin m → ℝ) :
    IsStateIVP f x_0 T x u =
      (x 0 = x_0 ∧ ∀ t ∈ Set.Icc 0 T, HasDerivAt x (f (x t) (u t)) t) := by rfl

@[simp, grind =]
lemma isStateIVP_iff {d m : ℕ} {f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ)}
    {x_0 : Fin d → ℝ} {T : ℝ} {x : ℝ → Fin d → ℝ} {u : ℝ → Fin m → ℝ} :
    IsStateIVP f x_0 T x u ↔ x 0 = x_0 ∧ ∀ t ∈ Set.Icc 0 T, HasDerivAt x (f (x t) (u t)) t :=
  Iff.rfl

/-- Initial state condition extracted from `Papers.arxiv_2302_02464.IsStateIVP`. -/
lemma IsStateIVP.init_eq {d m : ℕ} {f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ)}
    {x_0 : Fin d → ℝ} {T : ℝ} {x : ℝ → Fin d → ℝ} {u : ℝ → Fin m → ℝ}
    (h : IsStateIVP f x_0 T x u) : x 0 = x_0 := h.1

/-- Pointwise state ODE derivative extracted from `Papers.arxiv_2302_02464.IsStateIVP`. -/
lemma IsStateIVP.hasDerivAt {d m : ℕ} {f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ)}
    {x_0 : Fin d → ℝ} {T : ℝ} {x : ℝ → Fin d → ℝ} {u : ℝ → Fin m → ℝ}
    (h : IsStateIVP f x_0 T x u) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivAt x (f (x t) (u t)) t := h.2 t ht

end ContinuousOCP

/-! ### Control Hamiltonian, Augmented Lagrangian, and Integration by Parts -/

section AugmentedLagrangian

/-- The control Hamiltonian
`H(x, u; λ) = (1 / 2) (x - x_t)ᵀ R (x - x_t) + (α / 2) uᵀ Q u + λᵀ f(x, u)`. -/
noncomputable def controlHamiltonian {d m : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ) (x_t : Fin d → ℝ) (α : ℝ)
    (f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ))
    (x : Fin d → ℝ) (u : Fin m → ℝ) (lam : Fin d → ℝ) : ℝ :=
  quadraticRunningCost R Q x_t α x u + dotProduct lam (f x u)

lemma controlHamiltonian_def {d m : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ) (x_t : Fin d → ℝ) (α : ℝ)
    (f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ))
    (x : Fin d → ℝ) (u : Fin m → ℝ) (lam : Fin d → ℝ) :
    controlHamiltonian R Q x_t α f x u lam =
      quadraticRunningCost R Q x_t α x u + dotProduct lam (f x u) := by
  rfl

@[simp, grind =]
lemma controlHamiltonian_apply {d m : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ) (x_t : Fin d → ℝ) (α : ℝ)
    (f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ))
    (x : Fin d → ℝ) (u : Fin m → ℝ) (lam : Fin d → ℝ) :
    controlHamiltonian R Q x_t α f x u lam =
      quadraticRunningCost R Q x_t α x u + dotProduct lam (f x u) := by
  rfl

/-- Augmented Lagrangian functional
`L(x, u; λ, ξ) = J(x, u) + ∫ t in 0..T, λ(t)ᵀ (f(x(t), u(t)) - x'(t)) dt + ξᵀ (x(0) - x_0)`
associated with the state-constrained optimal control problem on `[0, T]`. -/
noncomputable def augmentedLagrangian {d m : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ) (x_t : Fin d → ℝ) (α : ℝ)
    (f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ)) (x_0 : Fin d → ℝ) (T : ℝ)
    (x : ℝ → Fin d → ℝ) (u : ℝ → Fin m → ℝ) (lam : ℝ → Fin d → ℝ)
    (xi : Fin d → ℝ) : ℝ :=
  quadraticObjective R Q x_t α T x u +
    (∫ t in (0 : ℝ)..T, dotProduct (lam t) (f (x t) (u t) - deriv x t)) +
    dotProduct xi (x 0 - x_0)

lemma augmentedLagrangian_def {d m : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ) (x_t : Fin d → ℝ) (α : ℝ)
    (f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ)) (x_0 : Fin d → ℝ) (T : ℝ)
    (x : ℝ → Fin d → ℝ) (u : ℝ → Fin m → ℝ) (lam : ℝ → Fin d → ℝ)
    (xi : Fin d → ℝ) :
    augmentedLagrangian R Q x_t α f x_0 T x u lam xi =
      quadraticObjective R Q x_t α T x u +
        (∫ t in (0 : ℝ)..T, dotProduct (lam t) (f (x t) (u t) - deriv x t)) +
        dotProduct xi (x 0 - x_0) := by
  rfl

@[simp, grind =]
lemma augmentedLagrangian_apply {d m : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ) (x_t : Fin d → ℝ) (α : ℝ)
    (f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ)) (x_0 : Fin d → ℝ) (T : ℝ)
    (x : ℝ → Fin d → ℝ) (u : ℝ → Fin m → ℝ) (lam : ℝ → Fin d → ℝ)
    (xi : Fin d → ℝ) :
    augmentedLagrangian R Q x_t α f x_0 T x u lam xi =
      quadraticObjective R Q x_t α T x u +
        (∫ t in (0 : ℝ)..T, dotProduct (lam t) (f (x t) (u t) - deriv x t)) +
        dotProduct xi (x 0 - x_0) := by
  rfl

/-- On any feasible trajectory `(x, u)` satisfying `Papers.arxiv_2302_02464.IsStateIVP` over
`[0, T]` with `0 ≤ T`, the augmented Lagrangian coincides with the quadratic objective functional
for every multiplier pair `(lam, xi)`. -/
theorem augmentedLagrangian_eq_quadraticObjective_of_isStateIVP {d m : ℕ}
    (R : Matrix (Fin d) (Fin d) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ) (x_t : Fin d → ℝ) (α : ℝ)
    {f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ)} {x_0 : Fin d → ℝ} {T : ℝ} (hT : 0 ≤ T)
    {x : ℝ → Fin d → ℝ} {u : ℝ → Fin m → ℝ} (hx : IsStateIVP f x_0 T x u)
    (lam : ℝ → Fin d → ℝ) (xi : Fin d → ℝ) :
    augmentedLagrangian R Q x_t α f x_0 T x u lam xi = quadraticObjective R Q x_t α T x u := by
  rw [augmentedLagrangian_def, hx.init_eq, sub_self, dotProduct_zero, add_zero]
  have hint : (∫ t in (0 : ℝ)..T, dotProduct (lam t) (f (x t) (u t) - deriv x t)) =
      ∫ _ in (0 : ℝ)..T, (0 : ℝ) := by
    refine intervalIntegral.integral_congr ?_
    rw [Set.uIcc_of_le hT]; intro t ht; dsimp only
    rw [(hx.hasDerivAt ht).deriv, sub_self, dotProduct_zero]
  rw [hint, intervalIntegral.integral_zero, add_zero]

private lemma continuousOn_dotProduct {k : ℕ} {X : Type*} [TopologicalSpace X]
    {s : Set X} {g h : X → Fin k → ℝ}
    (hg : ContinuousOn g s) (hh : ContinuousOn h s) :
    ContinuousOn (fun z ↦ dotProduct (g z) (h z)) s := by
  classical
  suffices ∀ u : Finset (Fin k), ContinuousOn (fun z ↦ ∑ i ∈ u, g z i * h z i) s by
    simpa only [dotProduct] using this Finset.univ
  intro u
  induction u using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuousOn_const (c := (0 : ℝ))
  | @insert a u ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (((continuous_apply a).comp_continuousOn hg).fun_mul
      ((continuous_apply a).comp_continuousOn hh)).fun_add ih

private lemma continuousOn_mulVec {k l : ℕ} {X : Type*} [TopologicalSpace X]
    {s : Set X} (M : Matrix (Fin l) (Fin k) ℝ) {g : X → Fin k → ℝ}
    (hg : ContinuousOn g s) :
    ContinuousOn (fun z ↦ M.mulVec (g z)) s := by
  rw [continuousOn_pi]
  intro i
  simp only [Matrix.mulVec]
  exact continuousOn_dotProduct (continuousOn_const (c := M i)) hg

private lemma continuousOn_quadraticRunningCost {d m : ℕ} {X : Type*} [TopologicalSpace X]
    {s : Set X} (R : Matrix (Fin d) (Fin d) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ)
    (x_t : Fin d → ℝ) (α : ℝ) {g : X → Fin d → ℝ} {h : X → Fin m → ℝ}
    (hg : ContinuousOn g s) (hh : ContinuousOn h s) :
    ContinuousOn (fun z ↦ quadraticRunningCost R Q x_t α (g z) (h z)) s := by
  have hsub : ContinuousOn (fun z ↦ g z - x_t) s :=
    hg.fun_sub (continuousOn_const (c := x_t))
  exact ((continuousOn_const (c := (1 / 2 : ℝ))).fun_mul
    (continuousOn_dotProduct hsub (continuousOn_mulVec R hsub))).fun_add
    ((continuousOn_const (c := α / 2)).fun_mul
      (continuousOn_dotProduct hh (continuousOn_mulVec Q hh)))

private lemma hasDerivAt_dotProduct {k : ℕ} {g h : ℝ → Fin k → ℝ}
    {g' h' : Fin k → ℝ} {t : ℝ}
    (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun s ↦ dotProduct (g s) (h s))
      (dotProduct g' (h t) + dotProduct (g t) h') t := by
  have hg_i := hasDerivAt_pi.mp hg
  have hh_i := hasDerivAt_pi.mp hh
  simp only [dotProduct, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ ↦ (hg_i i).fun_mul (hh_i i)

private lemma integral_dotProduct_deriv_add_eq_sub {k : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {g g' h h' : ℝ → Fin k → ℝ}
    (hg' : ContinuousOn g' (Set.Icc 0 T)) (hh' : ContinuousOn h' (Set.Icc 0 T))
    (hg : ∀ t ∈ Set.Icc 0 T, HasDerivAt g (g' t) t)
    (hh : ∀ t ∈ Set.Icc 0 T, HasDerivAt h (h' t) t) :
    (∫ t in (0 : ℝ)..T, (dotProduct (g' t) (h t) + dotProduct (g t) (h' t))) =
      dotProduct (g T) (h T) - dotProduct (g 0) (h 0) := by
  have hg_cont : ContinuousOn g (Set.Icc 0 T) := fun t ht ↦
    (hg t ht).continuousAt.continuousWithinAt
  have hh_cont : ContinuousOn h (Set.Icc 0 T) := fun t ht ↦
    (hh t ht).continuousAt.continuousWithinAt
  have hderiv : ∀ t ∈ Set.uIcc 0 T,
      HasDerivAt (fun s ↦ dotProduct (g s) (h s))
        (dotProduct (g' t) (h t) + dotProduct (g t) (h' t)) t := by
    rw [Set.uIcc_of_le hT]
    exact fun t ht ↦ hasDerivAt_dotProduct (hg t ht) (hh t ht)
  have hint : IntervalIntegrable
      (fun t ↦ dotProduct (g' t) (h t) + dotProduct (g t) (h' t))
      MeasureTheory.volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hT]
    exact (continuousOn_dotProduct hg' hh_cont).fun_add (continuousOn_dotProduct hg_cont hh')
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- Integration-by-parts rearrangement of the augmented Lagrangian on `[0, T]` (`0 ≤ T`):
`L(x, u; λ, ξ) = (∫ t in 0..T, (H(x(t), u(t); λ(t)) + λ'(t)ᵀ x(t))) - λ(T)ᵀ x(T) + λ(0)ᵀ x(0)`
`+ ξᵀ (x(0) - x_0)`. -/
theorem augmentedLagrangian_eq_ibp {d m : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ) (x_t : Fin d → ℝ) (α : ℝ)
    (f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ)) (x_0 : Fin d → ℝ)
    {T : ℝ} (hT : 0 ≤ T) {x x' lam lam' : ℝ → Fin d → ℝ} {u : ℝ → Fin m → ℝ}
    (hx' : ContinuousOn x' (Set.Icc 0 T))
    (hlam' : ContinuousOn lam' (Set.Icc 0 T))
    (hu : ContinuousOn u (Set.Icc 0 T))
    (hf : ContinuousOn (fun t ↦ f (x t) (u t)) (Set.Icc 0 T))
    (hx : ∀ t ∈ Set.Icc 0 T, HasDerivAt x (x' t) t)
    (hlam : ∀ t ∈ Set.Icc 0 T, HasDerivAt lam (lam' t) t)
    (xi : Fin d → ℝ) :
    augmentedLagrangian R Q x_t α f x_0 T x u lam xi =
      (∫ t in (0 : ℝ)..T,
          (controlHamiltonian R Q x_t α f (x t) (u t) (lam t) + dotProduct (lam' t) (x t))) -
        dotProduct (lam T) (x T) + dotProduct (lam 0) (x 0) + dotProduct xi (x 0 - x_0) := by
  have hx_cont : ContinuousOn x (Set.Icc 0 T) := fun t ht ↦
    (hx t ht).continuousAt.continuousWithinAt
  have hlam_cont : ContinuousOn lam (Set.Icc 0 T) := fun t ht ↦
    (hlam t ht).continuousAt.continuousWithinAt
  have hq_int : IntervalIntegrable (fun t ↦ quadraticRunningCost R Q x_t α (x t) (u t))
      MeasureTheory.volume 0 T := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hT]
    exact continuousOn_quadraticRunningCost R Q x_t α hx_cont hu
  have hlamf_int : IntervalIntegrable (fun t ↦ dotProduct (lam t) (f (x t) (u t)))
      MeasureTheory.volume 0 T := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hT]
    exact continuousOn_dotProduct hlam_cont hf
  have hlamx'_int : IntervalIntegrable (fun t ↦ dotProduct (lam t) (x' t))
      MeasureTheory.volume 0 T := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hT]
    exact continuousOn_dotProduct hlam_cont hx'
  have hlam'x_int : IntervalIntegrable (fun t ↦ dotProduct (lam' t) (x t))
      MeasureTheory.volume 0 T := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hT]
    exact continuousOn_dotProduct hlam' hx_cont
  have hderiv_congr :
      (∫ t in (0 : ℝ)..T, dotProduct (lam t) (f (x t) (u t) - deriv x t)) =
        ∫ t in (0 : ℝ)..T, (dotProduct (lam t) (f (x t) (u t)) - dotProduct (lam t) (x' t)) := by
    refine intervalIntegral.integral_congr ?_
    rw [Set.uIcc_of_le hT]
    intro t ht
    dsimp only
    rw [(hx t ht).deriv, dotProduct_sub]
  have hibp := integral_dotProduct_deriv_add_eq_sub hT hlam' hx' hlam hx
  rw [intervalIntegral.integral_add hlam'x_int hlamx'_int] at hibp
  rw [augmentedLagrangian_def, quadraticObjective_def, hderiv_congr,
    intervalIntegral.integral_sub hlamf_int hlamx'_int]
  have hH_int :
      (∫ t in (0 : ℝ)..T,
          (controlHamiltonian R Q x_t α f (x t) (u t) (lam t) + dotProduct (lam' t) (x t))) =
        (∫ t in (0 : ℝ)..T, quadraticRunningCost R Q x_t α (x t) (u t)) +
          (∫ t in (0 : ℝ)..T, dotProduct (lam t) (f (x t) (u t))) +
          (∫ t in (0 : ℝ)..T, dotProduct (lam' t) (x t)) := by
    have hH_only : IntervalIntegrable
        (fun t ↦ controlHamiltonian R Q x_t α f (x t) (u t) (lam t))
        MeasureTheory.volume 0 T := hq_int.add hlamf_int
    rw [intervalIntegral.integral_add hH_only hlam'x_int]
    simp only [controlHamiltonian_def]
    rw [intervalIntegral.integral_add hq_int hlamf_int]
  linarith

end AugmentedLagrangian

/-! ### Coordinate Gradient, Coordinate Jacobian, and Control Hamiltonian Gradients -/

section CoordinateCalculus

/-- Coordinate gradient `∇g(z) : Fin k → ℝ` of a scalar map `g : (Fin k → ℝ) → ℝ`, delegating
to `AdjointSensitivity.coordGrad`. -/
noncomputable def coordGrad {k : ℕ} (g : (Fin k → ℝ) → ℝ) (z : Fin k → ℝ) : Fin k → ℝ :=
  AdjointSensitivity.coordGrad g z

lemma coordGrad_def {k : ℕ} (g : (Fin k → ℝ) → ℝ) (z : Fin k → ℝ) :
    coordGrad g z = fun i ↦ fderiv ℝ g z (Pi.single i 1) := by
  rfl

@[simp, grind =]
lemma coordGrad_apply {k : ℕ} (g : (Fin k → ℝ) → ℝ) (z : Fin k → ℝ) (i : Fin k) :
    coordGrad g z i = fderiv ℝ g z (Pi.single i 1) := by
  rfl

/-- `Papers.arxiv_2302_02464.coordGrad` agrees definitionally with
`AdjointSensitivity.coordGrad`. -/
theorem coordGrad_eq_adjointSensitivity {k : ℕ} (g : (Fin k → ℝ) → ℝ) (z : Fin k → ℝ) :
    coordGrad g z = AdjointSensitivity.coordGrad g z := by
  rfl

/-- Pairing `Papers.arxiv_2302_02464.coordGrad g z` with any direction `v : Fin k → ℝ` recovers
the Fréchet directional derivative `fderiv ℝ g z v`. -/
theorem dotProduct_coordGrad {k : ℕ} (g : (Fin k → ℝ) → ℝ) (z v : Fin k → ℝ) :
    dotProduct (coordGrad g z) v = fderiv ℝ g z v := by
  have hv : v = ∑ i : Fin k, v i • Pi.single i (1 : ℝ) := pi_eq_sum_univ' v
  conv_rhs => rw [hv]
  rw [map_sum]
  simp only [dotProduct, coordGrad_apply, map_smul, smul_eq_mul, mul_comm]

/-- If `HasFDerivAt g g' z`, pairing `Papers.arxiv_2302_02464.coordGrad g z` with `v` yields
`g' v`. -/
theorem dotProduct_coordGrad_of_hasFDerivAt {k : ℕ} {g : (Fin k → ℝ) → ℝ}
    {g' : (Fin k → ℝ) →L[ℝ] ℝ} {z : Fin k → ℝ} (hg : HasFDerivAt g g' z) (v : Fin k → ℝ) :
    dotProduct (coordGrad g z) v = g' v := by
  rw [dotProduct_coordGrad, hg.fderiv]

/-- Coordinate Jacobian matrix `∇φ(z) : Matrix (Fin l) (Fin k) ℝ` of a vector map
`φ : (Fin k → ℝ) → (Fin l → ℝ)`, delegating to `AdjointSensitivity.coordJacobian`. -/
noncomputable def coordJacobian {k l : ℕ} (φ : (Fin k → ℝ) → (Fin l → ℝ)) (z : Fin k → ℝ) :
    Matrix (Fin l) (Fin k) ℝ :=
  AdjointSensitivity.coordJacobian φ z

lemma coordJacobian_def {k l : ℕ} (φ : (Fin k → ℝ) → (Fin l → ℝ)) (z : Fin k → ℝ) :
    coordJacobian φ z = Matrix.of fun i j ↦ fderiv ℝ (fun z' ↦ φ z' i) z (Pi.single j 1) := by
  rfl

@[simp, grind =]
lemma coordJacobian_apply {k l : ℕ} (φ : (Fin k → ℝ) → (Fin l → ℝ)) (z : Fin k → ℝ)
    (i : Fin l) (j : Fin k) :
    coordJacobian φ z i j = fderiv ℝ (fun z' ↦ φ z' i) z (Pi.single j 1) := by
  rfl

/-- `Papers.arxiv_2302_02464.coordJacobian` agrees definitionally with
`AdjointSensitivity.coordJacobian`. -/
theorem coordJacobian_eq_adjointSensitivity {k l : ℕ} (φ : (Fin k → ℝ) → (Fin l → ℝ))
    (z : Fin k → ℝ) :
    coordJacobian φ z = AdjointSensitivity.coordJacobian φ z := by
  rfl

/-- Entrywise identification of `Papers.arxiv_2302_02464.coordJacobian φ z` with
`fderiv ℝ φ z` on standard basis vectors at any point where `φ` is differentiable. -/
theorem coordJacobian_apply_eq_fderiv {k l : ℕ} {φ : (Fin k → ℝ) → (Fin l → ℝ)}
    {z : Fin k → ℝ} (hφ : DifferentiableAt ℝ φ z) (i : Fin l) (j : Fin k) :
    coordJacobian φ z i j = fderiv ℝ φ z (Pi.single j 1) i :=
  AdjointSensitivity.coordJacobian_apply_eq_fderiv hφ i j

/-- Multiplying `Papers.arxiv_2302_02464.coordJacobian φ z` by a vector `v : Fin k → ℝ` recovers
the Fréchet directional derivative `fderiv ℝ φ z v` when `φ` is differentiable at `z`. -/
theorem mulVec_coordJacobian {k l : ℕ} {φ : (Fin k → ℝ) → (Fin l → ℝ)}
    {z : Fin k → ℝ} (hφ : DifferentiableAt ℝ φ z) (v : Fin k → ℝ) :
    (coordJacobian φ z).mulVec v = fderiv ℝ φ z v :=
  AdjointSensitivity.coordJacobian_mulVec hφ v

private lemma dotProduct_transpose_mulVec_eq {k l : ℕ} (A : Matrix (Fin l) (Fin k) ℝ)
    (p : Fin l → ℝ) (v : Fin k → ℝ) :
    dotProduct (A.transpose.mulVec p) v = dotProduct p (A.mulVec v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Adjoint identity for `Papers.arxiv_2302_02464.coordJacobian`: pairing `(∇φ(z))ᵀ p` with `v`
equals pairing `p` with `fderiv ℝ φ z v` when `φ` is differentiable at `z`. -/
theorem dotProduct_transpose_mulVec_coordJacobian {k l : ℕ}
    {φ : (Fin k → ℝ) → (Fin l → ℝ)} {z : Fin k → ℝ} (hφ : DifferentiableAt ℝ φ z)
    (p : Fin l → ℝ) (v : Fin k → ℝ) :
    dotProduct ((coordJacobian φ z).transpose.mulVec p) v =
      dotProduct p (fderiv ℝ φ z v) := by
  rw [dotProduct_transpose_mulVec_eq, mulVec_coordJacobian hφ]

private noncomputable abbrev coordProj {k : ℕ} (i : Fin k) : (Fin k → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) i

private noncomputable def dotProductLeftCLM {k : ℕ} (p : Fin k → ℝ) : (Fin k → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin k, p i • coordProj i

private lemma dotProductLeftCLM_apply {k : ℕ} (p v : Fin k → ℝ) :
    dotProductLeftCLM p v = dotProduct p v := by
  simp only [dotProductLeftCLM, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, dotProduct]

private noncomputable def mulVecCLM {k l : ℕ} (M : Matrix (Fin l) (Fin k) ℝ) :
    (Fin k → ℝ) →L[ℝ] (Fin l → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ dotProductLeftCLM (M i)

private lemma mulVecCLM_apply {k l : ℕ} (M : Matrix (Fin l) (Fin k) ℝ) (v : Fin k → ℝ) :
    mulVecCLM M v = M.mulVec v := by
  ext i
  simp only [mulVecCLM, ContinuousLinearMap.pi_apply, dotProductLeftCLM_apply, Matrix.mulVec]

private lemma hasFDerivAt_dotProduct_fun {k : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g h : E → Fin k → ℝ} {g' h' : E →L[ℝ] Fin k → ℝ} {z : E}
    (hg : HasFDerivAt g g' z) (hh : HasFDerivAt h h' z) :
    HasFDerivAt (fun y ↦ dotProduct (g y) (h y))
      ((dotProductLeftCLM (g z)).comp h' + (dotProductLeftCLM (h z)).comp g') z := by
  simp only [dotProduct]
  have hsum : HasFDerivAt (fun y ↦ ∑ i : Fin k, g y i * h y i)
      (∑ i : Fin k, ((g z i) • (coordProj i).comp h' + (h z i) • (coordProj i).comp g')) z := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hgi : HasFDerivAt (fun y ↦ g y i) ((coordProj i).comp g') z :=
      (coordProj i).hasFDerivAt.comp (𝕜 := ℝ) z hg
    have hhi : HasFDerivAt (fun y ↦ h y i) ((coordProj i).comp h') z :=
      (coordProj i).hasFDerivAt.comp (𝕜 := ℝ) z hh
    simpa only [add_comm] using hgi.fun_mul hhi
  convert hsum using 1
  ext v
  simp only [add_apply, ContinuousLinearMap.comp_apply, dotProductLeftCLM_apply, sum_apply,
    smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.sum_add_distrib, dotProduct]

private noncomputable def halfQuadFormDerivCLM {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ)
    (c : ℝ) (x₀ x : Fin k → ℝ) : (Fin k → ℝ) →L[ℝ] ℝ :=
  (c / 2) • ((dotProductLeftCLM (x - x₀)).comp (mulVecCLM M) +
    dotProductLeftCLM (M.mulVec (x - x₀)))

private lemma halfQuadFormDerivCLM_apply {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ)
    (c : ℝ) (x₀ x v : Fin k → ℝ) :
    halfQuadFormDerivCLM M c x₀ x v =
      (c / 2) * (dotProduct (x - x₀) (M.mulVec v) + dotProduct (M.mulVec (x - x₀)) v) := by
  simp only [halfQuadFormDerivCLM, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    dotProductLeftCLM_apply, mulVecCLM_apply, smul_eq_mul]

private lemma halfQuadFormDerivCLM_apply_of_isSymm {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : M.IsSymm) (c : ℝ) (x₀ x v : Fin k → ℝ) :
    halfQuadFormDerivCLM M c x₀ x v = c * dotProduct (M.mulVec (x - x₀)) v := by
  rw [halfQuadFormDerivCLM_apply, ← dotProduct_transpose_mulVec_eq, hM.eq]
  ring

private lemma hasFDerivAt_half_quadForm_sub {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ)
    (c : ℝ) (x₀ x : Fin k → ℝ) :
    HasFDerivAt (fun y ↦ (c / 2) * dotProduct (y - x₀) (M.mulVec (y - x₀)))
      (halfQuadFormDerivCLM M c x₀ x) x := by
  have hsub : HasFDerivAt (fun y : Fin k → ℝ ↦ y - x₀)
      (ContinuousLinearMap.id ℝ (Fin k → ℝ)) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).sub_const x₀
  have hmul : HasFDerivAt (fun y : Fin k → ℝ ↦ M.mulVec (y - x₀)) (mulVecCLM M) x := by
    have h1 := ((mulVecCLM M).hasFDerivAt).comp (𝕜 := ℝ) x hsub
    simpa only [Function.comp_def, mulVecCLM_apply, ContinuousLinearMap.comp_id] using h1
  have hdot := hasFDerivAt_dotProduct_fun hsub hmul
  simpa only [halfQuadFormDerivCLM, ContinuousLinearMap.comp_id] using hdot.const_mul (c / 2)

private lemma hasFDerivAt_quadraticRunningCost_state {d m : ℕ}
    (R : Matrix (Fin d) (Fin d) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ)
    (x_t : Fin d → ℝ) (α : ℝ) (x : Fin d → ℝ) (u : Fin m → ℝ) :
    HasFDerivAt (fun y ↦ quadraticRunningCost R Q x_t α y u)
      (halfQuadFormDerivCLM R 1 x_t x) x :=
  (hasFDerivAt_half_quadForm_sub R 1 x_t x).add_const ((α / 2) * dotProduct u (Q.mulVec u))

private lemma hasFDerivAt_quadraticRunningCost_control {d m : ℕ}
    (R : Matrix (Fin d) (Fin d) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ)
    (x_t : Fin d → ℝ) (α : ℝ) (x : Fin d → ℝ) (u : Fin m → ℝ) :
    HasFDerivAt (fun w ↦ quadraticRunningCost R Q x_t α x w)
      (halfQuadFormDerivCLM Q α 0 u) u := by
  have hq0 := hasFDerivAt_half_quadForm_sub Q α 0 u
  simp only [sub_zero] at hq0
  exact hq0.const_add ((1 / 2 : ℝ) * dotProduct (x - x_t) (R.mulVec (x - x_t)))

/-- Explicit state gradient of `Papers.arxiv_2302_02464.controlHamiltonian`: when `R` is
symmetric and `y ↦ f y u` is differentiable at `x`,
`∇_x H(x, u; λ) = R (x - x_t) + (∇_x f(x, u))ᵀ λ`. -/
theorem coordGrad_controlHamiltonian_state {d m : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R.IsSymm) {Q : Matrix (Fin m) (Fin m) ℝ} {x_t : Fin d → ℝ} {α : ℝ}
    {f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ)} {x : Fin d → ℝ} {u : Fin m → ℝ}
    {lam : Fin d → ℝ} (hf : DifferentiableAt ℝ (fun y ↦ f y u) x) :
    coordGrad (fun y ↦ controlHamiltonian R Q x_t α f y u lam) x =
      R.mulVec (x - x_t) + (coordJacobian (fun y ↦ f y u) x).transpose.mulVec lam := by
  have hq := hasFDerivAt_quadraticRunningCost_state R Q x_t α x u
  have hlf : HasFDerivAt (fun y ↦ dotProduct lam (f y u))
      ((dotProductLeftCLM lam).comp (fderiv ℝ (fun y ↦ f y u) x)) x := by
    simpa only [Function.comp_def, dotProductLeftCLM_apply] using
      ((dotProductLeftCLM lam).hasFDerivAt).comp (𝕜 := ℝ) x hf.hasFDerivAt
  have hH : HasFDerivAt (fun y ↦ controlHamiltonian R Q x_t α f y u lam)
      (halfQuadFormDerivCLM R 1 x_t x +
        (dotProductLeftCLM lam).comp (fderiv ℝ (fun y ↦ f y u) x)) x := hq.fun_add hlf
  ext i
  rw [coordGrad_apply, hH.fderiv, add_apply,
    halfQuadFormDerivCLM_apply_of_isSymm hR 1 x_t x (Pi.single i 1), one_mul,
    ContinuousLinearMap.comp_apply, dotProductLeftCLM_apply,
    ← dotProduct_transpose_mulVec_coordJacobian hf, dotProduct_single, mul_one,
    dotProduct_single, mul_one, Pi.add_apply]

/-- Explicit adjoint (costate) gradient of `Papers.arxiv_2302_02464.controlHamiltonian`:
`∇_λ H(x, u; λ) = f(x, u)` unconditionally. -/
theorem coordGrad_controlHamiltonian_adjoint {d m : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ) (x_t : Fin d → ℝ) (α : ℝ)
    (f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ))
    (x : Fin d → ℝ) (u : Fin m → ℝ) (lam : Fin d → ℝ) :
    coordGrad (fun p ↦ controlHamiltonian R Q x_t α f x u p) lam = f x u := by
  have hlin : HasFDerivAt (fun p : Fin d → ℝ ↦ dotProduct p (f x u))
      (dotProductLeftCLM (f x u)) lam := by
    refine ((dotProductLeftCLM (f x u)).hasFDerivAt (x := lam)).congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun p ↦ by
      simp only [dotProductLeftCLM_apply, dotProduct_comm]
  have hH : HasFDerivAt (fun p ↦ controlHamiltonian R Q x_t α f x u p)
      (dotProductLeftCLM (f x u)) lam := hlin.const_add (quadraticRunningCost R Q x_t α x u)
  ext i
  rw [coordGrad_apply, hH.fderiv, dotProductLeftCLM_apply, dotProduct_single, mul_one]

/-- Explicit control gradient of `Papers.arxiv_2302_02464.controlHamiltonian`: when `Q` is
symmetric and `w ↦ f x w` is differentiable at `u`,
`∇_u H(x, u; λ) = α • (Q u) + (∇_u f(x, u))ᵀ λ`. -/
theorem coordGrad_controlHamiltonian_control {d m : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.IsSymm) {x_t : Fin d → ℝ} {α : ℝ}
    {f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ)} {x : Fin d → ℝ} {u : Fin m → ℝ}
    {lam : Fin d → ℝ} (hf : DifferentiableAt ℝ (fun w ↦ f x w) u) :
    coordGrad (fun w ↦ controlHamiltonian R Q x_t α f x w lam) u =
      α • Q.mulVec u + (coordJacobian (fun w ↦ f x w) u).transpose.mulVec lam := by
  have hq := hasFDerivAt_quadraticRunningCost_control R Q x_t α x u
  have hlf : HasFDerivAt (fun w ↦ dotProduct lam (f x w))
      ((dotProductLeftCLM lam).comp (fderiv ℝ (fun w ↦ f x w) u)) u := by
    simpa only [Function.comp_def, dotProductLeftCLM_apply] using
      ((dotProductLeftCLM lam).hasFDerivAt).comp (𝕜 := ℝ) u hf.hasFDerivAt
  have hH : HasFDerivAt (fun w ↦ controlHamiltonian R Q x_t α f x w lam)
      (halfQuadFormDerivCLM Q α 0 u +
        (dotProductLeftCLM lam).comp (fderiv ℝ (fun w ↦ f x w) u)) u := hq.fun_add hlf
  ext i
  have hquad_eval := halfQuadFormDerivCLM_apply_of_isSymm hQ α 0 u (Pi.single i 1)
  simp only [sub_zero] at hquad_eval
  rw [coordGrad_apply, hH.fderiv, add_apply, hquad_eval,
    ContinuousLinearMap.comp_apply, dotProductLeftCLM_apply,
    ← dotProduct_transpose_mulVec_coordJacobian hf, dotProduct_single, mul_one,
    dotProduct_single, mul_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

end CoordinateCalculus

/-! ### Continuous Euler–Lagrange HBVP -/

section ContinuousHBVP

/-- Continuous Euler–Lagrange Hamiltonian boundary-value problem (HBVP) on `[0, T]`:
`x(0) = x_0`, `λ(T) = 0`, and for all `t ∈ [0, T]`,
`λ'(t) = -∇_x H(x(t), u(t); λ(t))`, `x'(t) = ∇_λ H(x(t), u(t); λ(t))`, and
`∇_u H(x(t), u(t); λ(t)) = 0`. -/
def IsContinuousHBVP {d m : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ) (x_t : Fin d → ℝ) (α : ℝ)
    (f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ)) (x_0 : Fin d → ℝ) (T : ℝ)
    (x : ℝ → Fin d → ℝ) (u : ℝ → Fin m → ℝ) (lam : ℝ → Fin d → ℝ) : Prop :=
  x 0 = x_0 ∧
    lam T = 0 ∧
    ∀ t ∈ Set.Icc 0 T,
      HasDerivAt lam (-coordGrad (fun y ↦ controlHamiltonian R Q x_t α f y (u t) (lam t)) (x t)) t ∧
        HasDerivAt x (coordGrad (fun p ↦ controlHamiltonian R Q x_t α f (x t) (u t) p) (lam t)) t ∧
        coordGrad (fun w ↦ controlHamiltonian R Q x_t α f (x t) w (lam t)) (u t) = 0

lemma isContinuousHBVP_def {d m : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ) (x_t : Fin d → ℝ) (α : ℝ)
    (f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ)) (x_0 : Fin d → ℝ) (T : ℝ)
    (x : ℝ → Fin d → ℝ) (u : ℝ → Fin m → ℝ) (lam : ℝ → Fin d → ℝ) :
    IsContinuousHBVP R Q x_t α f x_0 T x u lam =
      (x 0 = x_0 ∧
        lam T = 0 ∧
        ∀ t ∈ Set.Icc 0 T,
          HasDerivAt lam
              (-coordGrad (fun y ↦ controlHamiltonian R Q x_t α f y (u t) (lam t)) (x t)) t ∧
            HasDerivAt x
              (coordGrad (fun p ↦ controlHamiltonian R Q x_t α f (x t) (u t) p) (lam t)) t ∧
            coordGrad (fun w ↦ controlHamiltonian R Q x_t α f (x t) w (lam t)) (u t) = 0) := by
  rfl

@[simp, grind =]
lemma isContinuousHBVP_iff {d m : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    {Q : Matrix (Fin m) (Fin m) ℝ} {x_t : Fin d → ℝ} {α : ℝ}
    {f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ)} {x_0 : Fin d → ℝ} {T : ℝ}
    {x : ℝ → Fin d → ℝ} {u : ℝ → Fin m → ℝ} {lam : ℝ → Fin d → ℝ} :
    IsContinuousHBVP R Q x_t α f x_0 T x u lam ↔
      x 0 = x_0 ∧
        lam T = 0 ∧
        ∀ t ∈ Set.Icc 0 T,
          HasDerivAt lam
              (-coordGrad (fun y ↦ controlHamiltonian R Q x_t α f y (u t) (lam t)) (x t)) t ∧
            HasDerivAt x
              (coordGrad (fun p ↦ controlHamiltonian R Q x_t α f (x t) (u t) p) (lam t)) t ∧
            coordGrad (fun w ↦ controlHamiltonian R Q x_t α f (x t) w (lam t)) (u t) = 0 :=
  Iff.rfl

/-- Initial condition `x(0) = x_0` extracted from `Papers.arxiv_2302_02464.IsContinuousHBVP`. -/
lemma IsContinuousHBVP.init_eq {d m : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    {Q : Matrix (Fin m) (Fin m) ℝ} {x_t : Fin d → ℝ} {α : ℝ}
    {f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ)} {x_0 : Fin d → ℝ} {T : ℝ}
    {x : ℝ → Fin d → ℝ} {u : ℝ → Fin m → ℝ} {lam : ℝ → Fin d → ℝ}
    (h : IsContinuousHBVP R Q x_t α f x_0 T x u lam) : x 0 = x_0 :=
  h.1

/-- Terminal transversality condition `λ(T) = 0` extracted from
`Papers.arxiv_2302_02464.IsContinuousHBVP`. -/
lemma IsContinuousHBVP.terminal_adjoint_eq_zero {d m : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    {Q : Matrix (Fin m) (Fin m) ℝ} {x_t : Fin d → ℝ} {α : ℝ}
    {f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ)} {x_0 : Fin d → ℝ} {T : ℝ}
    {x : ℝ → Fin d → ℝ} {u : ℝ → Fin m → ℝ} {lam : ℝ → Fin d → ℝ}
    (h : IsContinuousHBVP R Q x_t α f x_0 T x u lam) : lam T = 0 :=
  h.2.1

/-- Adjoint ODE `λ'(t) = -∇_x H(x(t), u(t); λ(t))` extracted from
`Papers.arxiv_2302_02464.IsContinuousHBVP`. -/
lemma IsContinuousHBVP.hasDerivAt_adjoint {d m : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    {Q : Matrix (Fin m) (Fin m) ℝ} {x_t : Fin d → ℝ} {α : ℝ}
    {f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ)} {x_0 : Fin d → ℝ} {T : ℝ}
    {x : ℝ → Fin d → ℝ} {u : ℝ → Fin m → ℝ} {lam : ℝ → Fin d → ℝ}
    (h : IsContinuousHBVP R Q x_t α f x_0 T x u lam) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivAt lam
      (-coordGrad (fun y ↦ controlHamiltonian R Q x_t α f y (u t) (lam t)) (x t)) t :=
  (h.2.2 t ht).1

/-- State ODE `x'(t) = ∇_λ H(x(t), u(t); λ(t))` extracted from
`Papers.arxiv_2302_02464.IsContinuousHBVP`. -/
lemma IsContinuousHBVP.hasDerivAt_state {d m : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    {Q : Matrix (Fin m) (Fin m) ℝ} {x_t : Fin d → ℝ} {α : ℝ}
    {f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ)} {x_0 : Fin d → ℝ} {T : ℝ}
    {x : ℝ → Fin d → ℝ} {u : ℝ → Fin m → ℝ} {lam : ℝ → Fin d → ℝ}
    (h : IsContinuousHBVP R Q x_t α f x_0 T x u lam) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivAt x
      (coordGrad (fun p ↦ controlHamiltonian R Q x_t α f (x t) (u t) p) (lam t)) t :=
  (h.2.2 t ht).2.1

/-- Control stationarity `∇_u H(x(t), u(t); λ(t)) = 0` extracted from
`Papers.arxiv_2302_02464.IsContinuousHBVP`. -/
lemma IsContinuousHBVP.control_stationary {d m : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    {Q : Matrix (Fin m) (Fin m) ℝ} {x_t : Fin d → ℝ} {α : ℝ}
    {f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ)} {x_0 : Fin d → ℝ} {T : ℝ}
    {x : ℝ → Fin d → ℝ} {u : ℝ → Fin m → ℝ} {lam : ℝ → Fin d → ℝ}
    (h : IsContinuousHBVP R Q x_t α f x_0 T x u lam) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    coordGrad (fun w ↦ controlHamiltonian R Q x_t α f (x t) w (lam t)) (u t) = 0 :=
  (h.2.2 t ht).2.2

/-- Every solution `(x, u, lam)` of `Papers.arxiv_2302_02464.IsContinuousHBVP` solves the
controlled state initial-value problem `Papers.arxiv_2302_02464.IsStateIVP f x_0 T x u`. -/
theorem IsContinuousHBVP.isStateIVP {d m : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    {Q : Matrix (Fin m) (Fin m) ℝ} {x_t : Fin d → ℝ} {α : ℝ}
    {f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ)} {x_0 : Fin d → ℝ} {T : ℝ}
    {x : ℝ → Fin d → ℝ} {u : ℝ → Fin m → ℝ} {lam : ℝ → Fin d → ℝ}
    (h : IsContinuousHBVP R Q x_t α f x_0 T x u lam) :
    IsStateIVP f x_0 T x u := by
  refine ⟨h.init_eq, fun t ht ↦ ?_⟩
  have hx := h.hasDerivAt_state ht
  rwa [coordGrad_controlHamiltonian_adjoint] at hx

/-- Under symmetric weight matrices `R` and `Q` and partial differentiability of `f` along
`(x t, u t)`, `Papers.arxiv_2302_02464.IsContinuousHBVP` is equivalent to the explicit
matrix-Jacobian two-point boundary-value system. -/
theorem isContinuousHBVP_iff_explicit {d m : ℕ} {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.IsSymm)
    {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.IsSymm) {x_t : Fin d → ℝ} {α : ℝ}
    {f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ)} {x_0 : Fin d → ℝ} {T : ℝ}
    {x : ℝ → Fin d → ℝ} {u : ℝ → Fin m → ℝ} {lam : ℝ → Fin d → ℝ}
    (hfx : ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ (fun y ↦ f y (u t)) (x t))
    (hfu : ∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ (fun w ↦ f (x t) w) (u t)) :
    IsContinuousHBVP R Q x_t α f x_0 T x u lam ↔
      x 0 = x_0 ∧
        lam T = 0 ∧
        ∀ t ∈ Set.Icc 0 T,
          HasDerivAt lam
              (-(R.mulVec (x t - x_t) +
                (coordJacobian (fun y ↦ f y (u t)) (x t)).transpose.mulVec (lam t))) t ∧
            HasDerivAt x (f (x t) (u t)) t ∧
            α • Q.mulVec (u t) +
              (coordJacobian (fun w ↦ f (x t) w) (u t)).transpose.mulVec (lam t) = 0 := by
  rw [isContinuousHBVP_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ ?_
  rw [coordGrad_controlHamiltonian_state hR (hfx t ht),
    coordGrad_controlHamiltonian_adjoint,
    coordGrad_controlHamiltonian_control hQ (hfu t ht)]

end ContinuousHBVP

/-! ### General `τ`-Family Time Discretisation -/

section TauDiscretisation

/-- Two-level `τ`-family time interpolation `y_{n - τ} = τ • y_{n - 1} + (1 - τ) • y_n` in an
`ℝ`-module `E`, recovering implicit Euler at `τ = 0` and the midpoint rule at `τ = 1 / 2`. -/
noncomputable def tauInterp {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (τ : ℝ) (y_prev y_curr : E) : E :=
  τ • y_prev + (1 - τ) • y_curr

lemma tauInterp_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (τ : ℝ) (y_prev y_curr : E) :
    tauInterp τ y_prev y_curr = τ • y_prev + (1 - τ) • y_curr := by
  rfl

@[simp, grind =]
lemma tauInterp_zero {E : Type*} [AddCommMonoid E] [Module ℝ E] (y_prev y_curr : E) :
    tauInterp 0 y_prev y_curr = y_curr := by
  simp [tauInterp_def]

/-- Midpoint evaluation `τ = 1 / 2` averages the previous and current grid values:
`tauInterp (1 / 2) y_prev y_curr = (1 / 2 : ℝ) • (y_prev + y_curr)`. -/
lemma tauInterp_one_half {E : Type*} [AddCommMonoid E] [Module ℝ E] (y_prev y_curr : E) :
    tauInterp (1 / 2 : ℝ) y_prev y_curr = (1 / 2 : ℝ) • (y_prev + y_curr) := by
  rw [tauInterp_def, smul_add]
  congr 2
  norm_num

@[simp, grind =]
lemma tauInterp_one {E : Type*} [AddCommMonoid E] [Module ℝ E] (y_prev y_curr : E) :
    tauInterp 1 y_prev y_curr = y_prev := by
  simp [tauInterp_def]

@[simp, grind =]
lemma tauInterp_self {E : Type*} [AddCommMonoid E] [Module ℝ E] (τ : ℝ) (y : E) :
    tauInterp τ y y = y := by
  rw [tauInterp_def, ← add_smul, add_sub_cancel, one_smul]

/-- Additivity of `Papers.arxiv_2302_02464.tauInterp` in the pair `(y_prev, y_curr)`. -/
lemma tauInterp_add {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (τ : ℝ) (x_prev x_curr y_prev y_curr : E) :
    tauInterp τ (x_prev + y_prev) (x_curr + y_curr) =
      tauInterp τ x_prev x_curr + tauInterp τ y_prev y_curr := by
  simp only [tauInterp_def, smul_add]
  abel

/-- Real scalar homogeneity of `Papers.arxiv_2302_02464.tauInterp`. -/
lemma tauInterp_smul {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (τ c : ℝ) (y_prev y_curr : E) :
    tauInterp τ (c • y_prev) (c • y_curr) = c • tauInterp τ y_prev y_curr := by
  simp only [tauInterp_def, smul_add, smul_smul, mul_comm]

/-- Coordinatewise evaluation of `Papers.arxiv_2302_02464.tauInterp` on dependent function
spaces. -/
@[simp, grind =]
lemma tauInterp_apply {ι : Type*} {E : ι → Type*}
    [∀ i, AddCommMonoid (E i)] [∀ i, Module ℝ (E i)]
    (τ : ℝ) (y_prev y_curr : ∀ i, E i) (i : ι) :
    tauInterp τ y_prev y_curr i = tauInterp τ (y_prev i) (y_curr i) := by
  rfl

/-- General uniform-step `τ`-family time discretisation of the Hamiltonian boundary-value problem
on an `N`-step grid (`Fin (N + 1)`):
`x_0 = x_o`, `λ_N = 0`, and for each step `k : Fin N`, with
`x_k = τ x_k + (1 - τ) x_{k+1}` (and likewise `u_k`, `lam_k`),
`(λ_{n-1} - λ_n) / dt = R (x_{n-τ} - x_t) + (∇_x f(x_{n-τ}, u_{n-τ}))ᵀ λ_{n-τ}`,
`(x_n - x_{n-1}) / dt = f(x_{n-τ}, u_{n-τ})`, and
`0 = α Q u_{n-τ} + (∇_u f(x_{n-τ}, u_{n-τ}))ᵀ λ_{n-τ}`. -/
def IsTauDiscreteHBVP {d m : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ) (x_t : Fin d → ℝ) (α : ℝ)
    (f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ)) (x_0 : Fin d → ℝ)
    (dt τ : ℝ) (N : ℕ) (x lam : Fin (N + 1) → Fin d → ℝ)
    (u : Fin (N + 1) → Fin m → ℝ) : Prop :=
  x 0 = x_0 ∧
    lam (Fin.last N) = 0 ∧
    ∀ k : Fin N,
      let x_k := tauInterp τ (x k.castSucc) (x k.succ)
      let u_k := tauInterp τ (u k.castSucc) (u k.succ)
      let lam_k := tauInterp τ (lam k.castSucc) (lam k.succ)
      dt⁻¹ • (lam k.castSucc - lam k.succ) =
          R.mulVec (x_k - x_t) + (coordJacobian (fun y ↦ f y u_k) x_k).transpose.mulVec lam_k ∧
        dt⁻¹ • (x k.succ - x k.castSucc) = f x_k u_k ∧
        (0 : Fin m → ℝ) =
          α • Q.mulVec u_k + (coordJacobian (fun w ↦ f x_k w) u_k).transpose.mulVec lam_k

lemma isTauDiscreteHBVP_def {d m : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ) (x_t : Fin d → ℝ) (α : ℝ)
    (f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ)) (x_0 : Fin d → ℝ)
    (dt τ : ℝ) (N : ℕ) (x lam : Fin (N + 1) → Fin d → ℝ)
    (u : Fin (N + 1) → Fin m → ℝ) :
    IsTauDiscreteHBVP R Q x_t α f x_0 dt τ N x lam u =
      (x 0 = x_0 ∧
        lam (Fin.last N) = 0 ∧
        ∀ k : Fin N,
          let x_k := tauInterp τ (x k.castSucc) (x k.succ)
          let u_k := tauInterp τ (u k.castSucc) (u k.succ)
          let lam_k := tauInterp τ (lam k.castSucc) (lam k.succ)
          dt⁻¹ • (lam k.castSucc - lam k.succ) =
              R.mulVec (x_k - x_t) +
                (coordJacobian (fun y ↦ f y u_k) x_k).transpose.mulVec lam_k ∧
            dt⁻¹ • (x k.succ - x k.castSucc) = f x_k u_k ∧
            (0 : Fin m → ℝ) =
              α • Q.mulVec u_k + (coordJacobian (fun w ↦ f x_k w) u_k).transpose.mulVec lam_k) := by
  rfl

@[simp, grind =]
lemma isTauDiscreteHBVP_iff {d m : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    {Q : Matrix (Fin m) (Fin m) ℝ} {x_t : Fin d → ℝ} {α : ℝ}
    {f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ)} {x_0 : Fin d → ℝ}
    {dt τ : ℝ} {N : ℕ} {x lam : Fin (N + 1) → Fin d → ℝ}
    {u : Fin (N + 1) → Fin m → ℝ} :
    IsTauDiscreteHBVP R Q x_t α f x_0 dt τ N x lam u ↔
      x 0 = x_0 ∧
        lam (Fin.last N) = 0 ∧
        ∀ k : Fin N,
          let x_k := tauInterp τ (x k.castSucc) (x k.succ)
          let u_k := tauInterp τ (u k.castSucc) (u k.succ)
          let lam_k := tauInterp τ (lam k.castSucc) (lam k.succ)
          dt⁻¹ • (lam k.castSucc - lam k.succ) =
              R.mulVec (x_k - x_t) +
                (coordJacobian (fun y ↦ f y u_k) x_k).transpose.mulVec lam_k ∧
            dt⁻¹ • (x k.succ - x k.castSucc) = f x_k u_k ∧
            (0 : Fin m → ℝ) =
              α • Q.mulVec u_k + (coordJacobian (fun w ↦ f x_k w) u_k).transpose.mulVec lam_k :=
  Iff.rfl

/-- Initial condition `x 0 = x_0` extracted from `Papers.arxiv_2302_02464.IsTauDiscreteHBVP`. -/
lemma IsTauDiscreteHBVP.init_eq {d m : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    {Q : Matrix (Fin m) (Fin m) ℝ} {x_t : Fin d → ℝ} {α : ℝ}
    {f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ)} {x_0 : Fin d → ℝ}
    {dt τ : ℝ} {N : ℕ} {x lam : Fin (N + 1) → Fin d → ℝ}
    {u : Fin (N + 1) → Fin m → ℝ}
    (h : IsTauDiscreteHBVP R Q x_t α f x_0 dt τ N x lam u) : x 0 = x_0 :=
  h.1

/-- Terminal costate condition `lam (Fin.last N) = 0` extracted from
`Papers.arxiv_2302_02464.IsTauDiscreteHBVP`. -/
lemma IsTauDiscreteHBVP.terminal_adjoint_eq_zero {d m : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    {Q : Matrix (Fin m) (Fin m) ℝ} {x_t : Fin d → ℝ} {α : ℝ}
    {f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ)} {x_0 : Fin d → ℝ}
    {dt τ : ℝ} {N : ℕ} {x lam : Fin (N + 1) → Fin d → ℝ}
    {u : Fin (N + 1) → Fin m → ℝ}
    (h : IsTauDiscreteHBVP R Q x_t α f x_0 dt τ N x lam u) : lam (Fin.last N) = 0 :=
  h.2.1

/-- Implicit Euler (`τ = 0`) specialisation of `Papers.arxiv_2302_02464.IsTauDiscreteHBVP`,
evaluating all right-hand sides at the forward grid node `k.succ`. -/
theorem isTauDiscreteHBVP_zero_iff {d m : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    {Q : Matrix (Fin m) (Fin m) ℝ} {x_t : Fin d → ℝ} {α : ℝ}
    {f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ)} {x_0 : Fin d → ℝ}
    {dt : ℝ} {N : ℕ} {x lam : Fin (N + 1) → Fin d → ℝ}
    {u : Fin (N + 1) → Fin m → ℝ} :
    IsTauDiscreteHBVP R Q x_t α f x_0 dt 0 N x lam u ↔
      x 0 = x_0 ∧
        lam (Fin.last N) = 0 ∧
        ∀ k : Fin N,
          dt⁻¹ • (lam k.castSucc - lam k.succ) =
              R.mulVec (x k.succ - x_t) +
                (coordJacobian (fun y ↦ f y (u k.succ)) (x k.succ)).transpose.mulVec
                  (lam k.succ) ∧
            dt⁻¹ • (x k.succ - x k.castSucc) = f (x k.succ) (u k.succ) ∧
            (0 : Fin m → ℝ) =
              α • Q.mulVec (u k.succ) +
                (coordJacobian (fun w ↦ f (x k.succ) w) (u k.succ)).transpose.mulVec
                  (lam k.succ) := by
  simp [isTauDiscreteHBVP_iff]

/-- Midpoint (`τ = 1 / 2`) specialisation of `Papers.arxiv_2302_02464.IsTauDiscreteHBVP`,
evaluating all right-hand sides at the arithmetic midpoint
`(1 / 2 : ℝ) • (y k.castSucc + y k.succ)`. -/
theorem isTauDiscreteHBVP_one_half_iff {d m : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    {Q : Matrix (Fin m) (Fin m) ℝ} {x_t : Fin d → ℝ} {α : ℝ}
    {f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ)} {x_0 : Fin d → ℝ}
    {dt : ℝ} {N : ℕ} {x lam : Fin (N + 1) → Fin d → ℝ}
    {u : Fin (N + 1) → Fin m → ℝ} :
    IsTauDiscreteHBVP R Q x_t α f x_0 dt (1 / 2 : ℝ) N x lam u ↔
      x 0 = x_0 ∧
        lam (Fin.last N) = 0 ∧
        ∀ k : Fin N,
          let x_k := (1 / 2 : ℝ) • (x k.castSucc + x k.succ)
          let u_k := (1 / 2 : ℝ) • (u k.castSucc + u k.succ)
          let lam_k := (1 / 2 : ℝ) • (lam k.castSucc + lam k.succ)
          dt⁻¹ • (lam k.castSucc - lam k.succ) =
              R.mulVec (x_k - x_t) +
                (coordJacobian (fun y ↦ f y u_k) x_k).transpose.mulVec lam_k ∧
            dt⁻¹ • (x k.succ - x k.castSucc) = f x_k u_k ∧
            (0 : Fin m → ℝ) =
              α • Q.mulVec u_k + (coordJacobian (fun w ↦ f x_k w) u_k).transpose.mulVec lam_k := by
  simp only [isTauDiscreteHBVP_iff, tauInterp_one_half]

/-- Equilibrium consistency of the continuous and `τ`-discrete HBVP: if `f x_t 0 = 0`, `R` and
`Q` are symmetric, and `f` is differentiable at `(x_t, 0)`, then the constant target state
`x ≡ x_t` with zero control `u ≡ 0` and zero costate `lam ≡ 0` solves both
`Papers.arxiv_2302_02464.IsContinuousHBVP` on `[0, T]` and
`Papers.arxiv_2302_02464.IsTauDiscreteHBVP` for every step size `dt`, interpolation parameter
`τ`, and grid size `N`. -/
theorem isContinuousHBVP_and_isTauDiscreteHBVP_const_target {d m : ℕ}
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.IsSymm)
    {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.IsSymm)
    (x_t : Fin d → ℝ) (α T dt τ : ℝ) (N : ℕ)
    {f : (Fin d → ℝ) → (Fin m → ℝ) → (Fin d → ℝ)}
    (hf0 : f x_t 0 = 0)
    (hfx : DifferentiableAt ℝ (fun y ↦ f y 0) x_t)
    (hfu : DifferentiableAt ℝ (fun w ↦ f x_t w) 0) :
    IsContinuousHBVP R Q x_t α f x_t T (fun _ ↦ x_t) (fun _ ↦ 0) (fun _ ↦ 0) ∧
      IsTauDiscreteHBVP R Q x_t α f x_t dt τ N (fun _ ↦ x_t) (fun _ ↦ 0) (fun _ ↦ 0) := by
  constructor
  · rw [isContinuousHBVP_iff_explicit hR hQ (fun _ _ ↦ hfx) (fun _ _ ↦ hfu)]
    refine ⟨rfl, rfl, fun t _ ↦ ?_⟩
    have hlam0 : HasDerivAt (fun _ : ℝ ↦ (0 : Fin d → ℝ)) 0 t :=
      hasDerivAt_const t (0 : Fin d → ℝ)
    have hx0 : HasDerivAt (fun _ : ℝ ↦ x_t) 0 t := hasDerivAt_const t x_t
    simp only [sub_self, Matrix.mulVec_zero, add_zero, neg_zero, hf0, smul_zero]
    exact ⟨hlam0, hx0, trivial⟩
  · rw [isTauDiscreteHBVP_iff]
    refine ⟨rfl, rfl, fun k ↦ ?_⟩
    simp [tauInterp_self, hf0]

private lemma coordJacobian_add_const_fin1 (c x₀ : Fin 1 → ℝ) :
    coordJacobian (fun y : Fin 1 → ℝ ↦ y + c) x₀ = 1 := by
  have hfd : HasFDerivAt (fun y : Fin 1 → ℝ ↦ y + c)
      (ContinuousLinearMap.id ℝ (Fin 1 → ℝ)) x₀ :=
    (hasFDerivAt_id x₀).add_const c
  ext i j
  rw [coordJacobian_apply_eq_fderiv hfd.differentiableAt, hfd.fderiv,
    ContinuousLinearMap.id_apply]
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  have hi0 : i = 0 := Nat.lt_one_iff.mp hi
  have hj0 : j = 0 := Nat.lt_one_iff.mp hj
  subst hi0; subst hj0
  rfl

private lemma coordJacobian_const_add_fin1 (c u₀ : Fin 1 → ℝ) :
    coordJacobian (fun w : Fin 1 → ℝ ↦ c + w) u₀ = 1 := by
  have hfd : HasFDerivAt (fun w : Fin 1 → ℝ ↦ c + w)
      (ContinuousLinearMap.id ℝ (Fin 1 → ℝ)) u₀ :=
    (hasFDerivAt_id u₀).const_add c
  ext i j
  rw [coordJacobian_apply_eq_fderiv hfd.differentiableAt, hfd.fderiv,
    ContinuousLinearMap.id_apply]
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  have hi0 : i = 0 := Nat.lt_one_iff.mp hi
  have hj0 : j = 0 := Nat.lt_one_iff.mp hj
  subst hi0; subst hj0
  rfl

/-- Non-vacuity witness for `Papers.arxiv_2302_02464.IsStateIVP` and
`Papers.arxiv_2302_02464.IsTauDiscreteHBVP` with `d = 1`, `m = 1`, `x_0 = 0`, `x_t = fun _ ↦ 1`,
`N = 1`, `dt = 1`, `τ = 1 / 2`, and linear drift `f x u = x + u`, exhibiting non-constant
continuous and discrete trajectories (`x 0 ≠ x 1` and `x_d 0 ≠ x_d (Fin.last 1)`). -/
theorem exists_isStateIVP_and_isTauDiscreteHBVP_witness :
    ∃ (x : ℝ → Fin 1 → ℝ) (u : ℝ → Fin 1 → ℝ) (x_d lam_d u_d : Fin 2 → Fin 1 → ℝ),
      IsStateIVP (fun (y w : Fin 1 → ℝ) ↦ y + w) 0 1 x u ∧
        x 0 ≠ x 1 ∧
        IsTauDiscreteHBVP (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (fun _ ↦ 1) 1 (fun (y w : Fin 1 → ℝ) ↦ y + w) 0 1 (1 / 2 : ℝ) 1 x_d lam_d u_d ∧
        x_d 0 ≠ x_d (Fin.last 1) ∧ lam_d 0 ≠ 0 := by
  refine ⟨fun t _ ↦ t, fun t _ ↦ 1 - t, ![0, fun _ ↦ 1], ![fun _ ↦ -1, 0],
    fun _ _ ↦ 1 / 2, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨rfl, fun t _ ↦ ?_⟩
    have hderiv : HasDerivAt (fun s : ℝ ↦ fun _ : Fin 1 ↦ s) (fun _ : Fin 1 ↦ 1) t :=
      hasDerivAt_pi.mpr fun _ ↦ hasDerivAt_id t
    refine hderiv.congr_deriv ?_
    ext i
    simp only [Pi.add_apply, add_sub_cancel]
  · intro h
    have h0 := congr_fun h 0
    norm_num at h0
  · rw [isTauDiscreteHBVP_one_half_iff]
    refine ⟨rfl, rfl, Fin.forall_fin_one.mpr ?_⟩
    dsimp only [Fin.last, Fin.castSucc_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [coordJacobian_add_const_fin1, coordJacobian_const_add_fin1]
    simp only [Matrix.transpose_one, Matrix.one_mulVec, inv_one, one_smul]
    refine ⟨?_, ?_, ?_⟩ <;>
      · ext i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
        norm_num
  · intro h
    have h0 := congr_fun h 0
    norm_num at h0
  · intro h
    have h0 := congr_fun h 0
    norm_num at h0

end TauDiscretisation

end Papers.arxiv_2302_02464

end
