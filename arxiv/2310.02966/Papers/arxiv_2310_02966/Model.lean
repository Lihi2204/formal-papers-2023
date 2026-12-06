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

public import PaperLib.Analysis.Viscosity.Semijet
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Weakly Coupled Eikonal System: Optimal Path-Planning Model and Viscosity Solutions

This module formalizes the optimal path-planning model with random partial and total breakdowns
and the viscosity solution framework for the resulting weakly coupled system of eikonal equations:
1. The degenerate $2 \times 2$ coupling matrix `couplingMatrix` with zero row sums and zero
   determinant, and the interior Aubry set `aubrySet`.
2. Admissible vehicle trajectories, expected Mode 1 / Mode 2 cost functionals (`mode1ExpectedCost`,
   `mode2ExpectedCost`), and target/depot boundary conditions (`SatisfiesEikonalBC`).
3. Viscosity subsolutions (`IsViscositySubsolution`), supersolutions (`IsViscositySupersolution`),
   and solutions (`IsViscositySolution`) on inner product spaces, together with bridges to
   `TauCeti.PDE.TouchesFromAboveOn` / `TauCeti.PDE.TouchesFromBelowOn` and classical $C^1$
   solutions.

## Main declarations

* `Papers.arxiv_2310_02966.couplingMatrix`, `Papers.arxiv_2310_02966.couplingMatrix_row_sum`,
  `Papers.arxiv_2310_02966.couplingMatrix_det`, `Papers.arxiv_2310_02966.couplingMatrix_mulVec`.
* `Papers.arxiv_2310_02966.aubrySet`, `Papers.arxiv_2310_02966.mem_aubrySet_iff`,
  `Papers.arxiv_2310_02966.aubrySet_eq_empty_of_ne_zero`.
* `Papers.arxiv_2310_02966.SatisfiesEikonalBC`,
  `Papers.arxiv_2310_02966.IsAdmissibleTrajectory`,
  `Papers.arxiv_2310_02966.mode1ExpectedCost`, `Papers.arxiv_2310_02966.mode2ExpectedCost`.
* `Papers.arxiv_2310_02966.IsViscositySubsolution`,
  `Papers.arxiv_2310_02966.IsViscositySupersolution`,
  `Papers.arxiv_2310_02966.IsViscositySolution`,
  `Papers.arxiv_2310_02966.isViscositySubsolution_iff_touchesFromAboveOn`,
  `Papers.arxiv_2310_02966.isViscositySupersolution_iff_touchesFromBelowOn`,
  `Papers.arxiv_2310_02966.isViscositySolution_of_classical`.

## Source correspondence

Corresponds to Sections II and III of `arXiv:2310.02966v2`:
* Eqs. (1)–(2): `mode1ExpectedCost`, `mode2ExpectedCost`.
* Eq. (3): `SatisfiesEikonalBC`, `IsViscositySubsolution`, `IsViscositySupersolution`,
  `IsViscositySolution`.
* Definition 1 and Eq. (4): `IsViscositySubsolution`, `IsViscositySupersolution`,
  `IsViscositySolution`.
* Eq. (5) and Aubry set $\mathcal{A}$: `couplingMatrix`, `aubrySet`.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_02966

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped Gradient Matrix

/-! ### 1. Degenerate Coupling Matrix and Aubry Set -/

section CouplingAndAubry

variable {E : Type*}

/-- The spatially dependent $2 \times 2$ coupling matrix
$D(x) = \begin{pmatrix} \phi_1(x) & -\phi_1(x) \\ -\phi_2(x) & \phi_2(x) \end{pmatrix}$
associated with partial breakdown rate `φ₁` and total breakdown rate `φ₂`. -/
@[expose, nolint defsWithUnderscore]
def couplingMatrix (φ₁ φ₂ : E → ℝ) (x : E) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => φ₁ x
    | 0, 1 => -φ₁ x
    | 1, 0 => -φ₂ x
    | 1, 1 => φ₂ x

/-- Definitional formula for `couplingMatrix`. -/
theorem couplingMatrix_def (φ₁ φ₂ : E → ℝ) (x : E) :
    couplingMatrix φ₁ φ₂ x = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => φ₁ x
      | 0, 1 => -φ₁ x
      | 1, 0 => -φ₂ x
      | 1, 1 => φ₂ x := rfl

@[simp, grind =]
theorem couplingMatrix_zero_zero (φ₁ φ₂ : E → ℝ) (x : E) :
    couplingMatrix φ₁ φ₂ x 0 0 = φ₁ x := rfl

@[simp, grind =]
theorem couplingMatrix_zero_one (φ₁ φ₂ : E → ℝ) (x : E) :
    couplingMatrix φ₁ φ₂ x 0 1 = -φ₁ x := rfl

@[simp, grind =]
theorem couplingMatrix_one_zero (φ₁ φ₂ : E → ℝ) (x : E) :
    couplingMatrix φ₁ φ₂ x 1 0 = -φ₂ x := rfl

@[simp, grind =]
theorem couplingMatrix_one_one (φ₁ φ₂ : E → ℝ) (x : E) :
    couplingMatrix φ₁ φ₂ x 1 1 = φ₂ x := rfl

/-- Each row of `couplingMatrix φ₁ φ₂ x` sums to zero, expressing row-sum degeneracy. -/
theorem couplingMatrix_row_sum (φ₁ φ₂ : E → ℝ) (x : E) (i : Fin 2) :
    ∑ j : Fin 2, couplingMatrix φ₁ φ₂ x i j = 0 := by
  fin_cases i <;> simp [Fin.sum_univ_two]

/-- The determinant of `couplingMatrix φ₁ φ₂ x` vanishes identically. -/
@[simp, grind =]
theorem couplingMatrix_det (φ₁ φ₂ : E → ℝ) (x : E) :
    (couplingMatrix φ₁ φ₂ x).det = 0 := by
  rw [Matrix.det_fin_two]
  simp only [couplingMatrix_zero_zero, couplingMatrix_one_one, couplingMatrix_zero_one,
    couplingMatrix_one_zero]
  ring

/-- Action of `couplingMatrix φ₁ φ₂ x` on a pair `v : Fin 2 → ℝ`, yielding the coupling terms
`φ₁ x * (v 0 - v 1)` and `φ₂ x * (v 1 - v 0)`. -/
theorem couplingMatrix_mulVec (φ₁ φ₂ : E → ℝ) (x : E) (v : Fin 2 → ℝ) :
    (couplingMatrix φ₁ φ₂ x).mulVec v 0 = φ₁ x * (v 0 - v 1) ∧
      (couplingMatrix φ₁ φ₂ x).mulVec v 1 = φ₂ x * (v 1 - v 0) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, couplingMatrix_zero_zero,
    couplingMatrix_zero_one, couplingMatrix_one_zero, couplingMatrix_one_one]
  constructor <;> ring

/-- Off-diagonal entries of `couplingMatrix φ₁ φ₂ x` are nonpositive when `φ₁ x ≥ 0` and
`φ₂ x ≥ 0` (cooperative / quasimonotone coupling). -/
theorem couplingMatrix_offDiag_nonpos {φ₁ φ₂ : E → ℝ} {x : E}
    (h₁ : 0 ≤ φ₁ x) (h₂ : 0 ≤ φ₂ x) :
    couplingMatrix φ₁ φ₂ x 0 1 ≤ 0 ∧ couplingMatrix φ₁ φ₂ x 1 0 ≤ 0 := by
  simp [h₁, h₂]

/-- The Aubry set $\mathcal{A} \subseteq \Omega$ of the weakly coupled eikonal system, where both
effective running-plus-breakdown cost densities vanish simultaneously:
$\mathcal{A} = \{x \in \Omega \mid K_1(x) + \lambda(x) R(x) = 0 \text{ and }
K_2(x) + \phi_2(x) R(x) = 0\}$. -/
@[expose, nolint defsWithUnderscore]
def aubrySet (Ω : Set E) (K₁ K₂ lam R φ₂ : E → ℝ) : Set E :=
  {x ∈ Ω | K₁ x + lam x * R x = 0 ∧ K₂ x + φ₂ x * R x = 0}

/-- Definitional formula for `aubrySet`. -/
theorem aubrySet_def (Ω : Set E) (K₁ K₂ lam R φ₂ : E → ℝ) :
    aubrySet Ω K₁ K₂ lam R φ₂ =
      {x ∈ Ω | K₁ x + lam x * R x = 0 ∧ K₂ x + φ₂ x * R x = 0} := rfl

@[simp, grind =]
theorem mem_aubrySet_iff {Ω : Set E} {K₁ K₂ lam R φ₂ : E → ℝ} {x : E} :
    x ∈ aubrySet Ω K₁ K₂ lam R φ₂ ↔
      x ∈ Ω ∧ K₁ x + lam x * R x = 0 ∧ K₂ x + φ₂ x * R x = 0 :=
  Iff.rfl

/-- The Aubry set `aubrySet Ω K₁ K₂ lam R φ₂` is a subset of `Ω`. -/
theorem aubrySet_subset (Ω : Set E) (K₁ K₂ lam R φ₂ : E → ℝ) :
    aubrySet Ω K₁ K₂ lam R φ₂ ⊆ Ω :=
  fun _ hx ↦ hx.1

/-- If at every point of `Ω` at least one of `K₁ x + lam x * R x` or `K₂ x + φ₂ x * R x` is
nonzero, then `aubrySet Ω K₁ K₂ lam R φ₂` is empty. -/
theorem aubrySet_eq_empty_of_ne_zero {Ω : Set E} {K₁ K₂ lam R φ₂ : E → ℝ}
    (h : ∀ x ∈ Ω, K₁ x + lam x * R x ≠ 0 ∨ K₂ x + φ₂ x * R x ≠ 0) :
    aubrySet Ω K₁ K₂ lam R φ₂ = ∅ := by
  ext x
  simp only [mem_aubrySet_iff, mem_empty_iff_false, iff_false, not_and]
  intro hx h₁ h₂
  exact (h x hx).elim (fun hn ↦ hn h₁) (fun hn ↦ hn h₂)

end CouplingAndAubry

/-! ### 2. Path-Planning Trajectories, Cost Functionals, and Boundary Conditions -/

section OptimalControlModel

/-- Target and repair-depot boundary conditions for the coupled value pair `u = (u₁, u₂)`:
`u₁ = 0` on the goal set `G`, and `u₂ = R + u₁` on the repair-depot set `D`. -/
@[expose, nolint defsWithUnderscore]
def SatisfiesEikonalBC {E : Type*} (G D : Set E) (R : E → ℝ) (u : E → ℝ × ℝ) : Prop :=
  (∀ x ∈ G, (u x).1 = 0) ∧ (∀ x ∈ D, (u x).2 = R x + (u x).1)

/-- Definitional unfolding of `SatisfiesEikonalBC`. -/
theorem satisfiesEikonalBC_def {E : Type*} (G D : Set E) (R : E → ℝ) (u : E → ℝ × ℝ) :
    SatisfiesEikonalBC G D R u =
      ((∀ x ∈ G, (u x).1 = 0) ∧ (∀ x ∈ D, (u x).2 = R x + (u x).1)) := rfl

@[simp, grind =]
theorem satisfiesEikonalBC_iff {E : Type*} {G D : Set E} {R : E → ℝ} {u : E → ℝ × ℝ} :
    SatisfiesEikonalBC G D R u ↔
      (∀ x ∈ G, (u x).1 = 0) ∧ (∀ x ∈ D, (u x).2 = R x + (u x).1) :=
  Iff.rfl

/-- An admissible controlled vehicle trajectory `y : ℝ → E` on `[0, T]` starting at `x₀` with
unit-norm steering direction `d : ℝ → E` and scalar speed `f : E → ℝ`, satisfying
$\dot{y}(t) = f(y(t)) d(t)$. -/
@[expose, nolint defsWithUnderscore]
def IsAdmissibleTrajectory {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (d : ℝ → E) (x₀ : E) (T : ℝ) (y : ℝ → E) : Prop :=
  y 0 = x₀ ∧ ∀ t ∈ Set.Icc 0 T, HasDerivAt y (f (y t) • d t) t ∧ ‖d t‖ = 1

/-- Definitional unfolding of `IsAdmissibleTrajectory`. -/
theorem isAdmissibleTrajectory_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (d : ℝ → E) (x₀ : E) (T : ℝ) (y : ℝ → E) :
    IsAdmissibleTrajectory f d x₀ T y =
      (y 0 = x₀ ∧ ∀ t ∈ Set.Icc 0 T, HasDerivAt y (f (y t) • d t) t ∧ ‖d t‖ = 1) := rfl

/-- Expected cost functional $J_1$ in Mode 1 (normal operation subject to partial breakdown at
time $T_b$ before reaching the goal at time $T_G$, with $T_1 = \min(T_b, T_G)$):
$\mathbb{E}\big[\int_0^{T_1} (K_1(y(s)) + \lambda(y(s)) R(y(s)))\,ds +
\chi_{[T_b < T_G]} u_2(y(T_b))\big]$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mode1ExpectedCost {ΩP E : Type*} [MeasureSpace ΩP]
    (K₁ lam R u₂ : E → ℝ) (y : ΩP → ℝ → E) (T_b T_G : ΩP → ℝ) : ℝ :=
  ∫ ω, (∫ s in (0 : ℝ)..min (T_b ω) (T_G ω), K₁ (y ω s) + lam (y ω s) * R (y ω s)) +
    if T_b ω < T_G ω then u₂ (y ω (T_b ω)) else 0

/-- Definitional formula for `mode1ExpectedCost`. -/
theorem mode1ExpectedCost_def {ΩP E : Type*} [MeasureSpace ΩP]
    (K₁ lam R u₂ : E → ℝ) (y : ΩP → ℝ → E) (T_b T_G : ΩP → ℝ) :
    mode1ExpectedCost K₁ lam R u₂ y T_b T_G =
      ∫ ω, (∫ s in (0 : ℝ)..min (T_b ω) (T_G ω), K₁ (y ω s) + lam (y ω s) * R (y ω s)) +
        if T_b ω < T_G ω then u₂ (y ω (T_b ω)) else 0 := rfl

/-- Expected cost functional $J_2$ in Mode 2 (partial-breakdown operation subject to total
breakdown at time $T_B$ before reaching the repair depot at time $T_D$, with
$T_2 = \min(T_B, T_D)$):
$\mathbb{E}\big[\int_0^{T_2} K_2(y(s))\,ds + \chi_{[T_B < T_D]}(R(y(T_B)) + u_1(y(T_B))) +
\chi_{[T_B \ge T_D]} R(y(T_D)) + u_1(y(T_D))\big]$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mode2ExpectedCost {ΩP E : Type*} [MeasureSpace ΩP]
    (K₂ R u₁ : E → ℝ) (y : ΩP → ℝ → E) (T_B T_D : ΩP → ℝ) : ℝ :=
  ∫ ω, (∫ s in (0 : ℝ)..min (T_B ω) (T_D ω), K₂ (y ω s)) +
    (if T_B ω < T_D ω then R (y ω (T_B ω)) + u₁ (y ω (T_B ω)) else 0) +
    (if T_D ω ≤ T_B ω then R (y ω (T_D ω)) else 0) + u₁ (y ω (T_D ω))

/-- Definitional formula for `mode2ExpectedCost`. -/
theorem mode2ExpectedCost_def {ΩP E : Type*} [MeasureSpace ΩP]
    (K₂ R u₁ : E → ℝ) (y : ΩP → ℝ → E) (T_B T_D : ΩP → ℝ) :
    mode2ExpectedCost K₂ R u₁ y T_B T_D =
      ∫ ω, (∫ s in (0 : ℝ)..min (T_B ω) (T_D ω), K₂ (y ω s)) +
        (if T_B ω < T_D ω then R (y ω (T_B ω)) + u₁ (y ω (T_B ω)) else 0) +
        (if T_D ω ≤ T_B ω then R (y ω (T_D ω)) else 0) + u₁ (y ω (T_D ω)) := rfl

/-- Nonnegativity of `mode1ExpectedCost` under nonnegative running costs, repair cost, Mode 2
continuation value, and non-negative stopping times. -/
theorem mode1ExpectedCost_nonneg {ΩP E : Type*} [MeasureSpace ΩP]
    {K₁ lam R u₂ : E → ℝ} {y : ΩP → ℝ → E} {T_b T_G : ΩP → ℝ}
    (hK₁ : ∀ x, 0 ≤ K₁ x) (hlam : ∀ x, 0 ≤ lam x) (hR : ∀ x, 0 ≤ R x)
    (hu₂ : ∀ x, 0 ≤ u₂ x) (hTb : ∀ ω, 0 ≤ T_b ω) (hTG : ∀ ω, 0 ≤ T_G ω) :
    0 ≤ mode1ExpectedCost K₁ lam R u₂ y T_b T_G := by
  refine integral_nonneg fun ω ↦ add_nonneg ?_ ?_
  · refine intervalIntegral.integral_nonneg (le_min (hTb ω) (hTG ω)) fun s _ ↦ ?_
    exact add_nonneg (hK₁ _) (mul_nonneg (hlam _) (hR _))
  · split_ifs
    · exact hu₂ _
    · exact le_rfl

/-- Nonnegativity of `mode2ExpectedCost` under nonnegative running cost, repair cost, Mode 1
continuation value, and non-negative stopping times. -/
theorem mode2ExpectedCost_nonneg {ΩP E : Type*} [MeasureSpace ΩP]
    {K₂ R u₁ : E → ℝ} {y : ΩP → ℝ → E} {T_B T_D : ΩP → ℝ}
    (hK₂ : ∀ x, 0 ≤ K₂ x) (hR : ∀ x, 0 ≤ R x) (hu₁ : ∀ x, 0 ≤ u₁ x)
    (hTB : ∀ ω, 0 ≤ T_B ω) (hTD : ∀ ω, 0 ≤ T_D ω) :
    0 ≤ mode2ExpectedCost K₂ R u₁ y T_B T_D := by
  refine integral_nonneg fun ω ↦ add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) (hu₁ _)
  · exact intervalIntegral.integral_nonneg (le_min (hTB ω) (hTD ω)) fun s _ ↦ hK₂ _
  · split_ifs
    · exact add_nonneg (hR _) (hu₁ _)
    · exact le_rfl
  · split_ifs
    · exact hR _
    · exact le_rfl

/-- Pointwise differential Hamilton–Jacobi–Bellman verification inequality along an admissible
Mode 1 trajectory `y` (Eq. (1) → Eq. (3)): if `u₁` is differentiable
on `Ω` and satisfies the Mode 1 eikonal subsolution inequality
`‖∇ u₁ x‖ * f₁ x + φ₁ x * (u₁ x - u₂ x) ≤ K₁ x + lam x * R x`, then the discounted value
`s ↦ exp (-∫_0^s φ₁(y(τ)) dτ) u₁(y(s))` has derivative bounded below by
`-exp (-∫_0^t φ₁(y(τ)) dτ) (K₁(y(t)) + lam(y(t)) R(y(t)) + φ₁(y(t)) u₂(y(t)))`. -/
theorem mode1_classicalSubsolution_trajectory_ineq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω : Set E} {f₁ φ₁ K₁ lam R u₁ u₂ : E → ℝ} {d : ℝ → E} {x₀ : E} {T : ℝ}
    {y : ℝ → E} (htraj : IsAdmissibleTrajectory f₁ d x₀ T y)
    (hΩ : ∀ t ∈ Set.Icc 0 T, y t ∈ Ω)
    (hu₁ : ∀ x ∈ Ω, DifferentiableAt ℝ u₁ x)
    (hsub₁ : ∀ x ∈ Ω, ‖gradient u₁ x‖ * f₁ x + φ₁ x * (u₁ x - u₂ x) ≤ K₁ x + lam x * R x)
    (hf₁_nn : ∀ x ∈ Ω, 0 ≤ f₁ x)
    (hφ₁_cont : Continuous (fun s ↦ φ₁ (y s))) :
    ∀ t ∈ Set.Icc 0 T,
      ∃ D_t : ℝ,
        HasDerivAt (fun s ↦ Real.exp (-∫ τ in (0 : ℝ)..s, φ₁ (y τ)) * u₁ (y s)) D_t t ∧
        -D_t ≤ Real.exp (-∫ τ in (0 : ℝ)..t, φ₁ (y τ)) *
          (K₁ (y t) + lam (y t) * R (y t) + φ₁ (y t) * u₂ (y t)) := by
  intro t ht
  have hint_deriv : HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..s, φ₁ (y τ)) (φ₁ (y t)) t :=
    intervalIntegral.integral_hasDerivAt_right (hφ₁_cont.intervalIntegrable _ _)
      (hφ₁_cont.stronglyMeasurableAtFilter _ _) hφ₁_cont.continuousAt
  have hexp_deriv : HasDerivAt (fun s ↦ Real.exp (-∫ τ in (0 : ℝ)..s, φ₁ (y τ)))
      (Real.exp (-∫ τ in (0 : ℝ)..t, φ₁ (y τ)) * (-φ₁ (y t))) t :=
    (Real.hasDerivAt_exp _).comp t hint_deriv.neg
  have hu_comp : HasDerivAt (fun s ↦ u₁ (y s))
      (⟪gradient u₁ (y t), f₁ (y t) • d t⟫_ℝ) t := by
    have hfd := (hu₁ (y t) (hΩ t ht)).hasFDerivAt.comp t (htraj.2 t ht).1.hasFDerivAt
    have h1 := hfd.hasDerivAt
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h1
    have hgrad_eq : (fderiv ℝ u₁ (y t)) (f₁ (y t) • d t) =
        ⟪gradient u₁ (y t), f₁ (y t) • d t⟫_ℝ := by
      rw [gradient, InnerProductSpace.toDual_symm_apply]
    rwa [hgrad_eq] at h1
  refine ⟨Real.exp (-∫ τ in (0 : ℝ)..t, φ₁ (y τ)) * (-φ₁ (y t)) * u₁ (y t) +
    Real.exp (-∫ τ in (0 : ℝ)..t, φ₁ (y τ)) * ⟪gradient u₁ (y t), f₁ (y t) • d t⟫_ℝ,
    hexp_deriv.mul hu_comp, ?_⟩
  have hcs : -⟪gradient u₁ (y t), f₁ (y t) • d t⟫_ℝ ≤ ‖gradient u₁ (y t)‖ * f₁ (y t) := by
    calc -⟪gradient u₁ (y t), f₁ (y t) • d t⟫_ℝ
        ≤ |⟪gradient u₁ (y t), f₁ (y t) • d t⟫_ℝ| := neg_le_abs _
      _ ≤ ‖gradient u₁ (y t)‖ * ‖f₁ (y t) • d t‖ := abs_real_inner_le_norm _ _
      _ = ‖gradient u₁ (y t)‖ * f₁ (y t) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf₁_nn (y t) (hΩ t ht)),
            (htraj.2 t ht).2, mul_one]
  have hsub := hsub₁ (y t) (hΩ t ht)
  have hexp_pos : 0 < Real.exp (-∫ τ in (0 : ℝ)..t, φ₁ (y τ)) := Real.exp_pos _
  have hlin : -((-φ₁ (y t)) * u₁ (y t) + ⟪gradient u₁ (y t), f₁ (y t) • d t⟫_ℝ) ≤
      K₁ (y t) + lam (y t) * R (y t) + φ₁ (y t) * u₂ (y t) := by linarith
  calc -(Real.exp (-∫ τ in (0 : ℝ)..t, φ₁ (y τ)) * (-φ₁ (y t)) * u₁ (y t) +
        Real.exp (-∫ τ in (0 : ℝ)..t, φ₁ (y τ)) * ⟪gradient u₁ (y t), f₁ (y t) • d t⟫_ℝ)
      = Real.exp (-∫ τ in (0 : ℝ)..t, φ₁ (y τ)) *
          (-((-φ₁ (y t)) * u₁ (y t) + ⟪gradient u₁ (y t), f₁ (y t) • d t⟫_ℝ)) := by ring
    _ ≤ Real.exp (-∫ τ in (0 : ℝ)..t, φ₁ (y τ)) *
          (K₁ (y t) + lam (y t) * R (y t) + φ₁ (y t) * u₂ (y t)) :=
        mul_le_mul_of_nonneg_left hlin (le_of_lt hexp_pos)

/-- **Mode 1 Dynamic Programming Verification Theorem** (Eq. (1) → Eq. (3)): along any
admissible trajectory `y` on `[0, T]` (`0 ≤ T`)
starting at `x₀` and reaching the goal set `G` at time `T` (`y T ∈ G`), any $C^1$ classical
subsolution `(u₁, u₂)` satisfying `SatisfiesEikonalBC G D R (fun x ↦ (u₁ x, u₂ x))` obeys the
discounted dynamic programming lower bound on the expected trajectory cost. -/
theorem mode1_classicalSubsolution_verification {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω G D : Set E} {f₁ φ₁ K₁ lam R u₁ u₂ : E → ℝ} {d : ℝ → E} {x₀ : E} {T : ℝ}
    {y : ℝ → E} (hT : 0 ≤ T) (htraj : IsAdmissibleTrajectory f₁ d x₀ T y)
    (hΩ : ∀ t ∈ Set.Icc 0 T, y t ∈ Ω) (hyT : y T ∈ G)
    (hbc : SatisfiesEikonalBC G D R (fun x ↦ (u₁ x, u₂ x)))
    (hu₁ : ∀ x ∈ Ω, DifferentiableAt ℝ u₁ x)
    (hsub₁ : ∀ x ∈ Ω, ‖gradient u₁ x‖ * f₁ x + φ₁ x * (u₁ x - u₂ x) ≤ K₁ x + lam x * R x)
    (hf₁_nn : ∀ x ∈ Ω, 0 ≤ f₁ x)
    (hφ₁_cont : Continuous (fun s ↦ φ₁ (y s)))
    (hderiv_cont : ContinuousOn
      (fun t ↦ Real.exp (-∫ τ in (0 : ℝ)..t, φ₁ (y τ)) * (-φ₁ (y t)) * u₁ (y t) +
        Real.exp (-∫ τ in (0 : ℝ)..t, φ₁ (y τ)) * ⟪gradient u₁ (y t), f₁ (y t) • d t⟫_ℝ)
      (Set.Icc 0 T))
    (hrhs_cont : ContinuousOn
      (fun t ↦ Real.exp (-∫ τ in (0 : ℝ)..t, φ₁ (y τ)) *
        (K₁ (y t) + lam (y t) * R (y t) + φ₁ (y t) * u₂ (y t)))
      (Set.Icc 0 T)) :
    u₁ x₀ ≤ ∫ t in (0 : ℝ)..T, Real.exp (-∫ τ in (0 : ℝ)..t, φ₁ (y τ)) *
      (K₁ (y t) + lam (y t) * R (y t) + φ₁ (y t) * u₂ (y t)) := by
  let F : ℝ → ℝ := fun s ↦ Real.exp (-∫ τ in (0 : ℝ)..s, φ₁ (y τ)) * u₁ (y s)
  let F' : ℝ → ℝ := fun t ↦
    Real.exp (-∫ τ in (0 : ℝ)..t, φ₁ (y τ)) * (-φ₁ (y t)) * u₁ (y t) +
      Real.exp (-∫ τ in (0 : ℝ)..t, φ₁ (y τ)) * ⟪gradient u₁ (y t), f₁ (y t) • d t⟫_ℝ
  have hF_deriv : ∀ t ∈ Set.uIcc 0 T, HasDerivAt F (F' t) t := by
    intro t ht
    rw [Set.uIcc_of_le hT] at ht
    have hint_deriv : HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..s, φ₁ (y τ)) (φ₁ (y t)) t :=
      intervalIntegral.integral_hasDerivAt_right (hφ₁_cont.intervalIntegrable _ _)
        (hφ₁_cont.stronglyMeasurableAtFilter _ _) hφ₁_cont.continuousAt
    have hexp_deriv : HasDerivAt (fun s ↦ Real.exp (-∫ τ in (0 : ℝ)..s, φ₁ (y τ)))
        (Real.exp (-∫ τ in (0 : ℝ)..t, φ₁ (y τ)) * (-φ₁ (y t))) t :=
      (Real.hasDerivAt_exp _).comp t hint_deriv.neg
    have hu_comp : HasDerivAt (fun s ↦ u₁ (y s))
        (⟪gradient u₁ (y t), f₁ (y t) • d t⟫_ℝ) t := by
      have hfd := (hu₁ (y t) (hΩ t ht)).hasFDerivAt.comp t (htraj.2 t ht).1.hasFDerivAt
      have h1 := hfd.hasDerivAt
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h1
      have hgrad_eq : (fderiv ℝ u₁ (y t)) (f₁ (y t) • d t) =
          ⟪gradient u₁ (y t), f₁ (y t) • d t⟫_ℝ := by
        rw [gradient, InnerProductSpace.toDual_symm_apply]
      rwa [hgrad_eq] at h1
    exact hexp_deriv.mul hu_comp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (hderiv_cont.intervalIntegrable_of_Icc hT)
  have hF0 : F 0 = u₁ x₀ := by simp [F, htraj.1]
  have hFT : F T = 0 := by simp [F, show u₁ (y T) = 0 from hbc.1 (y T) hyT]
  have hneg_int : (∫ t in (0 : ℝ)..T, -F' t) = u₁ x₀ := by
    rw [intervalIntegral.integral_neg, hftc, hFT, hF0]; ring
  rw [← hneg_int]
  refine intervalIntegral.integral_mono_on hT
    (hderiv_cont.neg.intervalIntegrable_of_Icc hT)
    (hrhs_cont.intervalIntegrable_of_Icc hT) fun t ht ↦ ?_
  have hcs : -⟪gradient u₁ (y t), f₁ (y t) • d t⟫_ℝ ≤ ‖gradient u₁ (y t)‖ * f₁ (y t) := by
    calc -⟪gradient u₁ (y t), f₁ (y t) • d t⟫_ℝ
        ≤ |⟪gradient u₁ (y t), f₁ (y t) • d t⟫_ℝ| := neg_le_abs _
      _ ≤ ‖gradient u₁ (y t)‖ * ‖f₁ (y t) • d t‖ := abs_real_inner_le_norm _ _
      _ = ‖gradient u₁ (y t)‖ * f₁ (y t) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf₁_nn (y t) (hΩ t ht)),
            (htraj.2 t ht).2, mul_one]
  have hsub := hsub₁ (y t) (hΩ t ht)
  have hexp_pos : 0 < Real.exp (-∫ τ in (0 : ℝ)..t, φ₁ (y τ)) := Real.exp_pos _
  have hlin : -((-φ₁ (y t)) * u₁ (y t) + ⟪gradient u₁ (y t), f₁ (y t) • d t⟫_ℝ) ≤
      K₁ (y t) + lam (y t) * R (y t) + φ₁ (y t) * u₂ (y t) := by linarith
  calc -F' t
      = Real.exp (-∫ τ in (0 : ℝ)..t, φ₁ (y τ)) *
          (-((-φ₁ (y t)) * u₁ (y t) + ⟪gradient u₁ (y t), f₁ (y t) • d t⟫_ℝ)) := by
          dsimp only [F']; ring
    _ ≤ Real.exp (-∫ τ in (0 : ℝ)..t, φ₁ (y τ)) *
          (K₁ (y t) + lam (y t) * R (y t) + φ₁ (y t) * u₂ (y t)) :=
        mul_le_mul_of_nonneg_left hlin (le_of_lt hexp_pos)

/-- **Mode 2 Dynamic Programming Verification Theorem** (Eq. (2) → Eq. (3)): along any
admissible trajectory `y` on `[0, T]` (`0 ≤ T`)
starting at `x₀` and reaching the repair depot set `D` at time `T` (`y T ∈ D`), any $C^1$
classical subsolution `(u₁, u₂)` satisfying `SatisfiesEikonalBC G D R (fun x ↦ (u₁ x, u₂ x))`
obeys the discounted Mode 2 dynamic programming lower bound with terminal depot cost
`R(y(T)) + u₁(y(T))`. -/
theorem mode2_classicalSubsolution_verification {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Ω G D : Set E} {f₂ φ₂ K₂ R u₁ u₂ : E → ℝ} {d : ℝ → E} {x₀ : E} {T : ℝ}
    {y : ℝ → E} (hT : 0 ≤ T) (htraj : IsAdmissibleTrajectory f₂ d x₀ T y)
    (hΩ : ∀ t ∈ Set.Icc 0 T, y t ∈ Ω) (hyT : y T ∈ D)
    (hbc : SatisfiesEikonalBC G D R (fun x ↦ (u₁ x, u₂ x)))
    (hu₂ : ∀ x ∈ Ω, DifferentiableAt ℝ u₂ x)
    (hsub₂ : ∀ x ∈ Ω, ‖gradient u₂ x‖ * f₂ x + φ₂ x * (u₂ x - u₁ x) ≤ K₂ x + φ₂ x * R x)
    (hf₂_nn : ∀ x ∈ Ω, 0 ≤ f₂ x)
    (hφ₂_cont : Continuous (fun s ↦ φ₂ (y s)))
    (hderiv_cont : ContinuousOn
      (fun t ↦ Real.exp (-∫ τ in (0 : ℝ)..t, φ₂ (y τ)) * (-φ₂ (y t)) * u₂ (y t) +
        Real.exp (-∫ τ in (0 : ℝ)..t, φ₂ (y τ)) * ⟪gradient u₂ (y t), f₂ (y t) • d t⟫_ℝ)
      (Set.Icc 0 T))
    (hrhs_cont : ContinuousOn
      (fun t ↦ Real.exp (-∫ τ in (0 : ℝ)..t, φ₂ (y τ)) *
        (K₂ (y t) + φ₂ (y t) * (R (y t) + u₁ (y t))))
      (Set.Icc 0 T)) :
    u₂ x₀ ≤ Real.exp (-∫ τ in (0 : ℝ)..T, φ₂ (y τ)) * (R (y T) + u₁ (y T)) +
      ∫ t in (0 : ℝ)..T, Real.exp (-∫ τ in (0 : ℝ)..t, φ₂ (y τ)) *
        (K₂ (y t) + φ₂ (y t) * (R (y t) + u₁ (y t))) := by
  let F : ℝ → ℝ := fun s ↦ Real.exp (-∫ τ in (0 : ℝ)..s, φ₂ (y τ)) * u₂ (y s)
  let F' : ℝ → ℝ := fun t ↦
    Real.exp (-∫ τ in (0 : ℝ)..t, φ₂ (y τ)) * (-φ₂ (y t)) * u₂ (y t) +
      Real.exp (-∫ τ in (0 : ℝ)..t, φ₂ (y τ)) * ⟪gradient u₂ (y t), f₂ (y t) • d t⟫_ℝ
  have hF_deriv : ∀ t ∈ Set.uIcc 0 T, HasDerivAt F (F' t) t := by
    intro t ht
    rw [Set.uIcc_of_le hT] at ht
    have hint_deriv : HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..s, φ₂ (y τ)) (φ₂ (y t)) t :=
      intervalIntegral.integral_hasDerivAt_right (hφ₂_cont.intervalIntegrable _ _)
        (hφ₂_cont.stronglyMeasurableAtFilter _ _) hφ₂_cont.continuousAt
    have hexp_deriv : HasDerivAt (fun s ↦ Real.exp (-∫ τ in (0 : ℝ)..s, φ₂ (y τ)))
        (Real.exp (-∫ τ in (0 : ℝ)..t, φ₂ (y τ)) * (-φ₂ (y t))) t :=
      (Real.hasDerivAt_exp _).comp t hint_deriv.neg
    have hu_comp : HasDerivAt (fun s ↦ u₂ (y s))
        (⟪gradient u₂ (y t), f₂ (y t) • d t⟫_ℝ) t := by
      have hfd := (hu₂ (y t) (hΩ t ht)).hasFDerivAt.comp t (htraj.2 t ht).1.hasFDerivAt
      have h1 := hfd.hasDerivAt
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h1
      have hgrad_eq : (fderiv ℝ u₂ (y t)) (f₂ (y t) • d t) =
          ⟪gradient u₂ (y t), f₂ (y t) • d t⟫_ℝ := by
        rw [gradient, InnerProductSpace.toDual_symm_apply]
      rwa [hgrad_eq] at h1
    exact hexp_deriv.mul hu_comp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (hderiv_cont.intervalIntegrable_of_Icc hT)
  have hF0 : F 0 = u₂ x₀ := by simp [F, htraj.1]
  have hFT : F T = Real.exp (-∫ τ in (0 : ℝ)..T, φ₂ (y τ)) * (R (y T) + u₁ (y T)) := by
    simp [F, show u₂ (y T) = R (y T) + u₁ (y T) from hbc.2 (y T) hyT]
  have hneg_int : (∫ t in (0 : ℝ)..T, -F' t) =
      u₂ x₀ - Real.exp (-∫ τ in (0 : ℝ)..T, φ₂ (y τ)) * (R (y T) + u₁ (y T)) := by
    rw [intervalIntegral.integral_neg, hftc, hFT, hF0]; ring
  have hint_le : (∫ t in (0 : ℝ)..T, -F' t) ≤
      ∫ t in (0 : ℝ)..T, Real.exp (-∫ τ in (0 : ℝ)..t, φ₂ (y τ)) *
        (K₂ (y t) + φ₂ (y t) * (R (y t) + u₁ (y t))) := by
    refine intervalIntegral.integral_mono_on hT
      (hderiv_cont.neg.intervalIntegrable_of_Icc hT)
      (hrhs_cont.intervalIntegrable_of_Icc hT) fun t ht ↦ ?_
    have hcs : -⟪gradient u₂ (y t), f₂ (y t) • d t⟫_ℝ ≤ ‖gradient u₂ (y t)‖ * f₂ (y t) := by
      calc -⟪gradient u₂ (y t), f₂ (y t) • d t⟫_ℝ
          ≤ |⟪gradient u₂ (y t), f₂ (y t) • d t⟫_ℝ| := neg_le_abs _
        _ ≤ ‖gradient u₂ (y t)‖ * ‖f₂ (y t) • d t‖ := abs_real_inner_le_norm _ _
        _ = ‖gradient u₂ (y t)‖ * f₂ (y t) := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf₂_nn (y t) (hΩ t ht)),
              (htraj.2 t ht).2, mul_one]
    have hsub := hsub₂ (y t) (hΩ t ht)
    have hexp_pos : 0 < Real.exp (-∫ τ in (0 : ℝ)..t, φ₂ (y τ)) := Real.exp_pos _
    have hlin : -((-φ₂ (y t)) * u₂ (y t) + ⟪gradient u₂ (y t), f₂ (y t) • d t⟫_ℝ) ≤
        K₂ (y t) + φ₂ (y t) * (R (y t) + u₁ (y t)) := by linarith
    calc -F' t
        = Real.exp (-∫ τ in (0 : ℝ)..t, φ₂ (y τ)) *
            (-((-φ₂ (y t)) * u₂ (y t) + ⟪gradient u₂ (y t), f₂ (y t) • d t⟫_ℝ)) := by
            dsimp only [F']; ring
      _ ≤ Real.exp (-∫ τ in (0 : ℝ)..t, φ₂ (y τ)) *
            (K₂ (y t) + φ₂ (y t) * (R (y t) + u₁ (y t))) :=
          mul_le_mul_of_nonneg_left hlin (le_of_lt hexp_pos)
  linarith

end OptimalControlModel

/-! ### 3. Viscosity Subsolutions, Supersolutions, and Solutions -/

section ViscositySolutions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Viscosity subsolution of the weakly coupled eikonal system on `Ω`: for each component `i = 1, 2`
and every $C^1$ test function `φ`, whenever `u_i - φ` attains a local maximum relative to `Ω` at
`x ∈ Ω`, the subsolution inequality
$\|\nabla \varphi(x)\| f_i(x) + \phi_i(x) u_i(x) \le K_i(x) + r_i(x) R(x) + \phi_i(x) u_j(x)$
holds (with $r_1 = \lambda$ and $r_2 = \phi_2$). -/
@[expose, nolint defsWithUnderscore]
def IsViscositySubsolution (Ω : Set E) (φ₁ φ₂ lam R K₁ K₂ f₁ f₂ : E → ℝ)
    (u : E → ℝ × ℝ) : Prop :=
  (∀ φ : E → ℝ, ContDiff ℝ 1 φ → ∀ x ∈ Ω, IsLocalMaxOn (fun y ↦ (u y).1 - φ y) Ω x →
    ‖gradient φ x‖ * f₁ x + φ₁ x * (u x).1 ≤ K₁ x + lam x * R x + φ₁ x * (u x).2) ∧
  (∀ φ : E → ℝ, ContDiff ℝ 1 φ → ∀ x ∈ Ω, IsLocalMaxOn (fun y ↦ (u y).2 - φ y) Ω x →
    ‖gradient φ x‖ * f₂ x + φ₂ x * (u x).2 ≤ K₂ x + φ₂ x * R x + φ₂ x * (u x).1)

/-- Viscosity supersolution of the weakly coupled eikonal system on `Ω`: for each component
`i = 1, 2` and every $C^1$ test function `φ`, whenever `v_i - φ` attains a local minimum relative to
`Ω` at `x ∈ Ω`, the supersolution inequality
$K_i(x) + r_i(x) R(x) + \phi_i(x) v_j(x) \le \|\nabla \varphi(x)\| f_i(x) + \phi_i(x) v_i(x)$
holds (with $r_1 = \lambda$ and $r_2 = \phi_2$). -/
@[expose, nolint defsWithUnderscore]
def IsViscositySupersolution (Ω : Set E) (φ₁ φ₂ lam R K₁ K₂ f₁ f₂ : E → ℝ)
    (v : E → ℝ × ℝ) : Prop :=
  (∀ φ : E → ℝ, ContDiff ℝ 1 φ → ∀ x ∈ Ω, IsLocalMinOn (fun y ↦ (v y).1 - φ y) Ω x →
    K₁ x + lam x * R x + φ₁ x * (v x).2 ≤ ‖gradient φ x‖ * f₁ x + φ₁ x * (v x).1) ∧
  (∀ φ : E → ℝ, ContDiff ℝ 1 φ → ∀ x ∈ Ω, IsLocalMinOn (fun y ↦ (v y).2 - φ y) Ω x →
    K₂ x + φ₂ x * R x + φ₂ x * (v x).1 ≤ ‖gradient φ x‖ * f₂ x + φ₂ x * (v x).2)

/-- Viscosity solution of the weakly coupled eikonal system on `Ω`: a function `u : E → ℝ × ℝ`
that is both a viscosity subsolution and a viscosity supersolution on `Ω`. -/
@[expose, nolint defsWithUnderscore]
def IsViscositySolution (Ω : Set E) (φ₁ φ₂ lam R K₁ K₂ f₁ f₂ : E → ℝ)
    (u : E → ℝ × ℝ) : Prop :=
  IsViscositySubsolution Ω φ₁ φ₂ lam R K₁ K₂ f₁ f₂ u ∧
    IsViscositySupersolution Ω φ₁ φ₂ lam R K₁ K₂ f₁ f₂ u

/-- Definitional unfolding of `IsViscositySubsolution`. -/
theorem isViscositySubsolution_def (Ω : Set E) (φ₁ φ₂ lam R K₁ K₂ f₁ f₂ : E → ℝ)
    (u : E → ℝ × ℝ) :
    IsViscositySubsolution Ω φ₁ φ₂ lam R K₁ K₂ f₁ f₂ u =
      ((∀ φ : E → ℝ, ContDiff ℝ 1 φ → ∀ x ∈ Ω, IsLocalMaxOn (fun y ↦ (u y).1 - φ y) Ω x →
        ‖gradient φ x‖ * f₁ x + φ₁ x * (u x).1 ≤ K₁ x + lam x * R x + φ₁ x * (u x).2) ∧
      (∀ φ : E → ℝ, ContDiff ℝ 1 φ → ∀ x ∈ Ω, IsLocalMaxOn (fun y ↦ (u y).2 - φ y) Ω x →
        ‖gradient φ x‖ * f₂ x + φ₂ x * (u x).2 ≤ K₂ x + φ₂ x * R x + φ₂ x * (u x).1)) := rfl

/-- Definitional unfolding of `IsViscositySupersolution`. -/
theorem isViscositySupersolution_def (Ω : Set E) (φ₁ φ₂ lam R K₁ K₂ f₁ f₂ : E → ℝ)
    (v : E → ℝ × ℝ) :
    IsViscositySupersolution Ω φ₁ φ₂ lam R K₁ K₂ f₁ f₂ v =
      ((∀ φ : E → ℝ, ContDiff ℝ 1 φ → ∀ x ∈ Ω, IsLocalMinOn (fun y ↦ (v y).1 - φ y) Ω x →
        K₁ x + lam x * R x + φ₁ x * (v x).2 ≤ ‖gradient φ x‖ * f₁ x + φ₁ x * (v x).1) ∧
      (∀ φ : E → ℝ, ContDiff ℝ 1 φ → ∀ x ∈ Ω, IsLocalMinOn (fun y ↦ (v y).2 - φ y) Ω x →
        K₂ x + φ₂ x * R x + φ₂ x * (v x).1 ≤ ‖gradient φ x‖ * f₂ x + φ₂ x * (v x).2)) := rfl

/-- Definitional unfolding of `IsViscositySolution`. -/
theorem isViscositySolution_def (Ω : Set E) (φ₁ φ₂ lam R K₁ K₂ f₁ f₂ : E → ℝ)
    (u : E → ℝ × ℝ) :
    IsViscositySolution Ω φ₁ φ₂ lam R K₁ K₂ f₁ f₂ u =
      (IsViscositySubsolution Ω φ₁ φ₂ lam R K₁ K₂ f₁ f₂ u ∧
        IsViscositySupersolution Ω φ₁ φ₂ lam R K₁ K₂ f₁ f₂ u) := rfl

@[simp, grind =]
theorem isViscositySolution_iff {Ω : Set E} {φ₁ φ₂ lam R K₁ K₂ f₁ f₂ : E → ℝ}
    {u : E → ℝ × ℝ} :
    IsViscositySolution Ω φ₁ φ₂ lam R K₁ K₂ f₁ f₂ u ↔
      IsViscositySubsolution Ω φ₁ φ₂ lam R K₁ K₂ f₁ f₂ u ∧
        IsViscositySupersolution Ω φ₁ φ₂ lam R K₁ K₂ f₁ f₂ u :=
  Iff.rfl

private lemma gradient_add_const_of_diff {φ : E → ℝ} {x : E} (hφ : DifferentiableAt ℝ φ x)
    (c : ℝ) :
    gradient (fun y ↦ φ y + c) x = gradient φ x := by
  have h1 : HasFDerivAt (fun y ↦ φ y + c) (fderiv ℝ φ x) x :=
    hφ.hasFDerivAt.add_const c
  rw [gradient, gradient, h1.fderiv]

/-- Equivalence between `IsViscositySubsolution` (via `IsLocalMaxOn`) and touching from above via
`TauCeti.PDE.TouchesFromAboveOn` for $C^1$ test functions. -/
theorem isViscositySubsolution_iff_touchesFromAboveOn {Ω : Set E}
    {φ₁ φ₂ lam R K₁ K₂ f₁ f₂ : E → ℝ} {u : E → ℝ × ℝ} :
    IsViscositySubsolution Ω φ₁ φ₂ lam R K₁ K₂ f₁ f₂ u ↔
      (∀ φ : E → ℝ, ContDiff ℝ 1 φ →
        ∀ x, TauCeti.PDE.TouchesFromAboveOn Ω (fun y ↦ (u y).1) φ x →
          ‖gradient φ x‖ * f₁ x + φ₁ x * (u x).1 ≤ K₁ x + lam x * R x + φ₁ x * (u x).2) ∧
      (∀ φ : E → ℝ, ContDiff ℝ 1 φ →
        ∀ x, TauCeti.PDE.TouchesFromAboveOn Ω (fun y ↦ (u y).2) φ x →
          ‖gradient φ x‖ * f₂ x + φ₂ x * (u x).2 ≤ K₂ x + φ₂ x * R x + φ₂ x * (u x).1) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun φ hφ x hx ↦ ?_, fun φ hφ x hx ↦ ?_⟩
    · rw [TauCeti.PDE.touchesFromAboveOn_iff] at hx
      refine h₁ φ hφ x hx.1 (hx.2.2.mono fun y hy ↦ ?_)
      dsimp only
      linarith [hx.2.1]
    · rw [TauCeti.PDE.touchesFromAboveOn_iff] at hx
      refine h₂ φ hφ x hx.1 (hx.2.2.mono fun y hy ↦ ?_)
      dsimp only
      linarith [hx.2.1]
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun φ hφ x hxΩ hmax ↦ ?_, fun φ hφ x hxΩ hmax ↦ ?_⟩
    · set ψ : E → ℝ := fun y ↦ φ y + ((u x).1 - φ x)
      have hψ : ContDiff ℝ 1 ψ := hφ.add contDiff_const
      have ht : TauCeti.PDE.TouchesFromAboveOn Ω (fun y ↦ (u y).1) ψ x := by
        rw [TauCeti.PDE.touchesFromAboveOn_iff]
        refine ⟨hxΩ, by simp [ψ], Filter.Eventually.mono hmax fun y hy ↦ ?_⟩
        dsimp only at hy
        dsimp only [ψ]
        linarith
      have hres := h₁ ψ hψ x ht
      rwa [gradient_add_const_of_diff (hφ.differentiable one_ne_zero x)] at hres
    · set ψ : E → ℝ := fun y ↦ φ y + ((u x).2 - φ x)
      have hψ : ContDiff ℝ 1 ψ := hφ.add contDiff_const
      have ht : TauCeti.PDE.TouchesFromAboveOn Ω (fun y ↦ (u y).2) ψ x := by
        rw [TauCeti.PDE.touchesFromAboveOn_iff]
        refine ⟨hxΩ, by simp [ψ], Filter.Eventually.mono hmax fun y hy ↦ ?_⟩
        dsimp only at hy
        dsimp only [ψ]
        linarith
      have hres := h₂ ψ hψ x ht
      rwa [gradient_add_const_of_diff (hφ.differentiable one_ne_zero x)] at hres

/-- Equivalence between `IsViscositySupersolution` (via `IsLocalMinOn`) and touching from below via
`TauCeti.PDE.TouchesFromBelowOn` for $C^1$ test functions. -/
theorem isViscositySupersolution_iff_touchesFromBelowOn {Ω : Set E}
    {φ₁ φ₂ lam R K₁ K₂ f₁ f₂ : E → ℝ} {v : E → ℝ × ℝ} :
    IsViscositySupersolution Ω φ₁ φ₂ lam R K₁ K₂ f₁ f₂ v ↔
      (∀ φ : E → ℝ, ContDiff ℝ 1 φ →
        ∀ x, TauCeti.PDE.TouchesFromBelowOn Ω (fun y ↦ (v y).1) φ x →
          K₁ x + lam x * R x + φ₁ x * (v x).2 ≤ ‖gradient φ x‖ * f₁ x + φ₁ x * (v x).1) ∧
      (∀ φ : E → ℝ, ContDiff ℝ 1 φ →
        ∀ x, TauCeti.PDE.TouchesFromBelowOn Ω (fun y ↦ (v y).2) φ x →
          K₂ x + φ₂ x * R x + φ₂ x * (v x).1 ≤ ‖gradient φ x‖ * f₂ x + φ₂ x * (v x).2) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun φ hφ x hx ↦ ?_, fun φ hφ x hx ↦ ?_⟩
    · rw [TauCeti.PDE.touchesFromBelowOn_iff] at hx
      refine h₁ φ hφ x hx.1 (hx.2.2.mono fun y hy ↦ ?_)
      dsimp only
      linarith [hx.2.1]
    · rw [TauCeti.PDE.touchesFromBelowOn_iff] at hx
      refine h₂ φ hφ x hx.1 (hx.2.2.mono fun y hy ↦ ?_)
      dsimp only
      linarith [hx.2.1]
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun φ hφ x hxΩ hmin ↦ ?_, fun φ hφ x hxΩ hmin ↦ ?_⟩
    · set ψ : E → ℝ := fun y ↦ φ y + ((v x).1 - φ x)
      have hψ : ContDiff ℝ 1 ψ := hφ.add contDiff_const
      have ht : TauCeti.PDE.TouchesFromBelowOn Ω (fun y ↦ (v y).1) ψ x := by
        rw [TauCeti.PDE.touchesFromBelowOn_iff]
        refine ⟨hxΩ, by simp [ψ], Filter.Eventually.mono hmin fun y hy ↦ ?_⟩
        dsimp only at hy
        dsimp only [ψ]
        linarith
      have hres := h₁ ψ hψ x ht
      rwa [gradient_add_const_of_diff (hφ.differentiable one_ne_zero x)] at hres
    · set ψ : E → ℝ := fun y ↦ φ y + ((v x).2 - φ x)
      have hψ : ContDiff ℝ 1 ψ := hφ.add contDiff_const
      have ht : TauCeti.PDE.TouchesFromBelowOn Ω (fun y ↦ (v y).2) ψ x := by
        rw [TauCeti.PDE.touchesFromBelowOn_iff]
        refine ⟨hxΩ, by simp [ψ], Filter.Eventually.mono hmin fun y hy ↦ ?_⟩
        dsimp only at hy
        dsimp only [ψ]
        linarith
      have hres := h₂ ψ hψ x ht
      rwa [gradient_add_const_of_diff (hφ.differentiable one_ne_zero x)] at hres

private lemma gradient_eq_of_isLocalMaxOn {Ω : Set E} (hΩ : IsOpen Ω)
    {w φ : E → ℝ} {x : E} (hx : x ∈ Ω) (hw : DifferentiableAt ℝ w x) (hφ : DifferentiableAt ℝ φ x)
    (hmax : IsLocalMaxOn (fun y ↦ w y - φ y) Ω x) :
    gradient φ x = gradient w x := by
  have hloc : IsLocalMax (fun y ↦ w y - φ y) x := hmax.isLocalMax (hΩ.mem_nhds hx)
  have hf0 : fderiv ℝ (fun y ↦ w y - φ y) x = 0 := hloc.fderiv_eq_zero
  have hfsub : fderiv ℝ (fun y ↦ w y - φ y) x = fderiv ℝ w x - fderiv ℝ φ x :=
    (hw.hasFDerivAt.sub hφ.hasFDerivAt).fderiv
  have hfeq : fderiv ℝ φ x = fderiv ℝ w x := (sub_eq_zero.mp (hfsub.symm.trans hf0)).symm
  rw [gradient, gradient, hfeq]

private lemma gradient_eq_of_isLocalMinOn {Ω : Set E} (hΩ : IsOpen Ω)
    {w φ : E → ℝ} {x : E} (hx : x ∈ Ω) (hw : DifferentiableAt ℝ w x) (hφ : DifferentiableAt ℝ φ x)
    (hmin : IsLocalMinOn (fun y ↦ w y - φ y) Ω x) :
    gradient φ x = gradient w x := by
  have hloc : IsLocalMin (fun y ↦ w y - φ y) x := hmin.isLocalMin (hΩ.mem_nhds hx)
  have hf0 : fderiv ℝ (fun y ↦ w y - φ y) x = 0 := hloc.fderiv_eq_zero
  have hfsub : fderiv ℝ (fun y ↦ w y - φ y) x = fderiv ℝ w x - fderiv ℝ φ x :=
    (hw.hasFDerivAt.sub hφ.hasFDerivAt).fderiv
  have hfeq : fderiv ℝ φ x = fderiv ℝ w x := (sub_eq_zero.mp (hfsub.symm.trans hf0)).symm
  rw [gradient, gradient, hfeq]

/-- Any differentiable function on an open set `Ω` satisfying the subsolution differential
inequalities pointwise is a viscosity subsolution on `Ω`. -/
theorem isViscositySubsolution_of_classical {Ω : Set E} (hΩ : IsOpen Ω)
    {φ₁ φ₂ lam R K₁ K₂ f₁ f₂ : E → ℝ} {u : E → ℝ × ℝ}
    (hd₁ : DifferentiableOn ℝ (fun x ↦ (u x).1) Ω)
    (hd₂ : DifferentiableOn ℝ (fun x ↦ (u x).2) Ω)
    (hsub₁ : ∀ x ∈ Ω, ‖gradient (fun y ↦ (u y).1) x‖ * f₁ x + φ₁ x * (u x).1 ≤
      K₁ x + lam x * R x + φ₁ x * (u x).2)
    (hsub₂ : ∀ x ∈ Ω, ‖gradient (fun y ↦ (u y).2) x‖ * f₂ x + φ₂ x * (u x).2 ≤
      K₂ x + φ₂ x * R x + φ₂ x * (u x).1) :
    IsViscositySubsolution Ω φ₁ φ₂ lam R K₁ K₂ f₁ f₂ u := by
  refine ⟨fun φ hφ x hx hmax ↦ ?_, fun φ hφ x hx hmax ↦ ?_⟩
  · have hgrad := gradient_eq_of_isLocalMaxOn hΩ hx (hd₁.differentiableAt (hΩ.mem_nhds hx))
      (hφ.differentiable one_ne_zero x) hmax
    rw [hgrad]
    exact hsub₁ x hx
  · have hgrad := gradient_eq_of_isLocalMaxOn hΩ hx (hd₂.differentiableAt (hΩ.mem_nhds hx))
      (hφ.differentiable one_ne_zero x) hmax
    rw [hgrad]
    exact hsub₂ x hx

/-- Any differentiable function on an open set `Ω` satisfying the supersolution differential
inequalities pointwise is a viscosity supersolution on `Ω`. -/
theorem isViscositySupersolution_of_classical {Ω : Set E} (hΩ : IsOpen Ω)
    {φ₁ φ₂ lam R K₁ K₂ f₁ f₂ : E → ℝ} {v : E → ℝ × ℝ}
    (hd₁ : DifferentiableOn ℝ (fun x ↦ (v x).1) Ω)
    (hd₂ : DifferentiableOn ℝ (fun x ↦ (v x).2) Ω)
    (hsup₁ : ∀ x ∈ Ω, K₁ x + lam x * R x + φ₁ x * (v x).2 ≤
      ‖gradient (fun y ↦ (v y).1) x‖ * f₁ x + φ₁ x * (v x).1)
    (hsup₂ : ∀ x ∈ Ω, K₂ x + φ₂ x * R x + φ₂ x * (v x).1 ≤
      ‖gradient (fun y ↦ (v y).2) x‖ * f₂ x + φ₂ x * (v x).2) :
    IsViscositySupersolution Ω φ₁ φ₂ lam R K₁ K₂ f₁ f₂ v := by
  refine ⟨fun φ hφ x hx hmin ↦ ?_, fun φ hφ x hx hmin ↦ ?_⟩
  · have hgrad := gradient_eq_of_isLocalMinOn hΩ hx (hd₁.differentiableAt (hΩ.mem_nhds hx))
      (hφ.differentiable one_ne_zero x) hmin
    rw [hgrad]
    exact hsup₁ x hx
  · have hgrad := gradient_eq_of_isLocalMinOn hΩ hx (hd₂.differentiableAt (hΩ.mem_nhds hx))
      (hφ.differentiable one_ne_zero x) hmin
    rw [hgrad]
    exact hsup₂ x hx

/-- Any differentiable function on an open set `Ω` satisfying the coupled eikonal equations
pointwise is a viscosity solution on `Ω`. -/
theorem isViscositySolution_of_classical {Ω : Set E} (hΩ : IsOpen Ω)
    {φ₁ φ₂ lam R K₁ K₂ f₁ f₂ : E → ℝ} {u : E → ℝ × ℝ}
    (hd₁ : DifferentiableOn ℝ (fun x ↦ (u x).1) Ω)
    (hd₂ : DifferentiableOn ℝ (fun x ↦ (u x).2) Ω)
    (heq₁ : ∀ x ∈ Ω, ‖gradient (fun y ↦ (u y).1) x‖ * f₁ x + φ₁ x * ((u x).1 - (u x).2) =
      K₁ x + lam x * R x)
    (heq₂ : ∀ x ∈ Ω, ‖gradient (fun y ↦ (u y).2) x‖ * f₂ x + φ₂ x * ((u x).2 - (u x).1) =
      K₂ x + φ₂ x * R x) :
    IsViscositySolution Ω φ₁ φ₂ lam R K₁ K₂ f₁ f₂ u := by
  refine ⟨isViscositySubsolution_of_classical hΩ hd₁ hd₂ (fun x hx ↦ ?_) (fun x hx ↦ ?_),
    isViscositySupersolution_of_classical hΩ hd₁ hd₂ (fun x hx ↦ ?_) (fun x hx ↦ ?_)⟩
  · have h := heq₁ x hx; linarith
  · have h := heq₂ x hx; linarith
  · have h := heq₁ x hx; linarith
  · have h := heq₂ x hx; linarith

end ViscositySolutions

end Papers.arxiv_2310_02966
