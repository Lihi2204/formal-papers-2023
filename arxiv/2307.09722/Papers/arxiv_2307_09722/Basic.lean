/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William W. Hager, "Extension of Switch
   Point Algorithm to Boundary-Value Problems", arXiv:2307.09722 (v1),
   https://arxiv.org/abs/2307.09722, DOI: https://doi.org/10.1007/s10589-023-00530-y. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2307_09722.CoordBlock

import PaperLib.Analysis.Calculus.ContractionRoot
import PaperLib.Analysis.ODE.Caratheodory
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Foundations for the Switch Point Algorithm on Boundary-Value Problems

Analytical and variational foundations for William W. Hager,
*Extension of Switch Point Algorithm to Boundary-Value Problems* (`arXiv:2307.09722v1`),
formalizing Section 2 and the switched BVP, fundamental operator,
primal–dual invertibility, and costate framework of Sections 3–5 on an arbitrary
finite-dimensional real normed space `(V, ‖·‖)` equipped with a basis `b` indexed by `Fin n`:

1. **Existence and error bound (Proposition 1)**: `proposition_one_contraction_root`,
   specializing closed-ball contraction root existence, uniqueness, and a priori bounds to
   `(V, b)` with arbitrary norm.
2. **Switched BVP, `DynamicsSmoothness`, fundamental operators, costate, and Hamiltonian**:
   `switchedDynamics`, `IsSwitchedBVPSol` (with interior differentiability `hasDerivAt_left` /
   `hasDerivAt_right`), `DynamicsSmoothness`, `modeJacobian`, `stateFundamentalOp`,
   `stateFundamentalInvOp`, `costateFundamentalOp`, `toMatrix_dualBasis_dualCompCLM`,
   `modeHamiltonian`, `IsCostateSol`, `existsUnique_isCostateSol`, and
   `isInvertible_coordBlock_state_iff_dualCoordBlock_costate`.

## Main declarations

* `Papers.arxiv_2307_09722.proposition_one_contraction_root`.
* `Papers.arxiv_2307_09722.switchedDynamics`, `Papers.arxiv_2307_09722.IsSwitchedBVPSol`,
  `Papers.arxiv_2307_09722.DynamicsSmoothness`,
  `Papers.arxiv_2307_09722.IsSwitchedBVPSol.hasDerivAt_left`,
  `Papers.arxiv_2307_09722.IsSwitchedBVPSol.hasDerivAt_right`.
* `Papers.arxiv_2307_09722.modeJacobian`, `Papers.arxiv_2307_09722.stateFundamentalOp`,
  `Papers.arxiv_2307_09722.stateFundamentalOp_def`,
  `Papers.arxiv_2307_09722.stateFundamentalOp_of_le`,
  `Papers.arxiv_2307_09722.stateFundamentalOp_of_gt`,
  `Papers.arxiv_2307_09722.stateFundamentalInvOp`,
  `Papers.arxiv_2307_09722.stateFundamentalInvOp_def`,
  `Papers.arxiv_2307_09722.stateFundamentalInvOp_of_le`,
  `Papers.arxiv_2307_09722.stateFundamentalInvOp_of_gt`,
  `Papers.arxiv_2307_09722.costateFundamentalOp`,
  `Papers.arxiv_2307_09722.toMatrix_dualBasis_dualCompCLM`,
  `Papers.arxiv_2307_09722.modeHamiltonian`, `Papers.arxiv_2307_09722.IsCostateSol`,
  `Papers.arxiv_2307_09722.existsUnique_isCostateSol`,
  `Papers.arxiv_2307_09722.isInvertible_coordBlock_state_iff_dualCoordBlock_costate`.

## Source correspondence

* `main.tex`:
  * Section `\label{existence}`, Proposition 1:
    `Papers.arxiv_2307_09722.proposition_one_contraction_root`.
  * Section `\label{SBC}` (`\label{s}`, `Dynamics Smoothness`):
    `Papers.arxiv_2307_09722.switchedDynamics`, `Papers.arxiv_2307_09722.IsSwitchedBVPSol`,
    `Papers.arxiv_2307_09722.DynamicsSmoothness`, `Papers.arxiv_2307_09722.stateFundamentalOp`,
    `Papers.arxiv_2307_09722.stateFundamentalInvOp`.
  * Section `\label{DSP}` (`\label{pd}`, line 892):
    `Papers.arxiv_2307_09722.costateFundamentalOp`,
    `Papers.arxiv_2307_09722.toMatrix_dualBasis_dualCompCLM`,
    `Papers.arxiv_2307_09722.modeHamiltonian`, `Papers.arxiv_2307_09722.IsCostateSol`,
    `Papers.arxiv_2307_09722.existsUnique_isCostateSol`,
    `Papers.arxiv_2307_09722.isInvertible_coordBlock_state_iff_dualCoordBlock_costate`.

  Note: `DynamicsSmoothness` clamps the tube time intervals to `[0, min T (s + ρ)]` and
  `[max 0 (s - ρ), T]` (with `DynamicsSmoothness.of_full_tubes` bridging from the unclamped
  intervals), and `existsUnique_isCostateSol` proves uniqueness on `[0, T]` (`EqOn q p (Icc 0 T)`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2307_09722

/-! ### 2. Quantitative Closed-Ball Contraction Root Theorem -/

section ContractionRootSection

/-- On an arbitrary finite-dimensional real normed space `(V, ‖·‖)` with basis
`b : Module.Basis (Fin n) ℝ V`, if `g` is `C¹` on `closedBall 0 r` (`r > 0`),
`L := (Matrix.toLin b b A).toContinuousLinearMap` for an invertible matrix `A` (`IsUnit A`) with
`γ := ‖L.inverse‖`, `‖fderivWithin ℝ g (closedBall 0 r) θ - L‖ ≤ ε` on `closedBall 0 r` for some
`ε > 0` satisfying `ε * γ < 1`, and `‖g 0‖ ≤ r * (1 - γ * ε) / γ`, then `g` admits a unique zero
`θ ∈ closedBall 0 r`, and it satisfies `‖θ‖ ≤ ‖g 0‖ * γ / (1 - ε * γ)`. -/
theorem proposition_one_contraction_root
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (b : Module.Basis (Fin n) ℝ V)
    {g : V → V} {A : Matrix (Fin n) (Fin n) ℝ} {r ε : ℝ}
    (hr : 0 < r) (hε : 0 < ε)
    (hg : ContDiffOn ℝ 1 g (closedBall (0 : V) r))
    (hA : IsUnit A)
    (hbound : ∀ θ ∈ closedBall (0 : V) r,
      ‖fderivWithin ℝ g (closedBall (0 : V) r) θ -
        (Matrix.toLin b b A).toContinuousLinearMap‖ ≤ ε)
    (hcontr : ε * ‖(Matrix.toLin b b A).toContinuousLinearMap.inverse‖ < 1)
    (hres : ‖g 0‖ ≤
      r * (1 - ‖(Matrix.toLin b b A).toContinuousLinearMap.inverse‖ * ε) /
        ‖(Matrix.toLin b b A).toContinuousLinearMap.inverse‖) :
    (∃! θ, θ ∈ closedBall (0 : V) r ∧ g θ = 0) ∧
      ∀ θ ∈ closedBall (0 : V) r, g θ = 0 →
        ‖θ‖ ≤ ‖g 0‖ * ‖(Matrix.toLin b b A).toContinuousLinearMap.inverse‖ /
          (1 - ε * ‖(Matrix.toLin b b A).toContinuousLinearMap.inverse‖) := by
  have hdiff : DifferentiableOn ℝ g (closedBall (0 : V) r) := hg.differentiableOn one_ne_zero
  have hderiv : ∀ θ ∈ closedBall (0 : V) r,
      HasFDerivWithinAt g (fderivWithin ℝ g (closedBall (0 : V) r) θ) (closedBall (0 : V) r) θ :=
    fun θ hθ ↦ (hdiff θ hθ).hasFDerivWithinAt
  have hex : ∃! θ, θ ∈ closedBall (0 : V) r ∧ g θ = 0 :=
    ContractionRoot.existsUnique_eq_zero_of_matrix_isUnit_closedBall
      b hr hε.le hA hderiv hbound hcontr hres
  refine ⟨hex, fun θ hθ hgθ ↦ ?_⟩
  let L : V →L[ℝ] V := (Matrix.toLin b b A).toContinuousLinearMap
  let L_inv : V →L[ℝ] V :=
    (Matrix.toLin b b (↑hA.unit⁻¹ : Matrix (Fin n) (Fin n) ℝ)).toContinuousLinearMap
  have hmul_r : A * (↑hA.unit⁻¹ : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    calc A * (↑hA.unit⁻¹ : Matrix (Fin n) (Fin n) ℝ)
        = (↑hA.unit : Matrix (Fin n) (Fin n) ℝ) * ↑hA.unit⁻¹ := by rw [hA.unit_spec]
      _ = ↑(hA.unit * hA.unit⁻¹) := rfl
      _ = 1 := by simp
  have hmul_l : (↑hA.unit⁻¹ : Matrix (Fin n) (Fin n) ℝ) * A = 1 := by
    calc (↑hA.unit⁻¹ : Matrix (Fin n) (Fin n) ℝ) * A
        = (↑hA.unit⁻¹ : Matrix (Fin n) (Fin n) ℝ) * ↑hA.unit := by rw [hA.unit_spec]
      _ = ↑(hA.unit⁻¹ * hA.unit) := rfl
      _ = 1 := by simp
  have hL_inv : L.IsInvertible := by
    refine ContinuousLinearMap.IsInvertible.of_inverse (g := L_inv) ?_ ?_
    · ext x
      change (Matrix.toLin b b A ∘ₗ
        Matrix.toLin b b (↑hA.unit⁻¹ : Matrix (Fin n) (Fin n) ℝ)) x = x
      rw [← Matrix.toLin_mul b b b, hmul_r, Matrix.toLin_one, LinearMap.id_apply]
    · ext x
      change (Matrix.toLin b b (↑hA.unit⁻¹ : Matrix (Fin n) (Fin n) ℝ) ∘ₗ
        Matrix.toLin b b A) x = x
      rw [← Matrix.toLin_mul b b b, hmul_l, Matrix.toLin_one, LinearMap.id_apply]
  rcases hL_inv with ⟨e, he⟩
  have he' : (e : V →L[ℝ] V) = (Matrix.toLin b b A).toContinuousLinearMap := he
  have happrox : ApproximatesLinearOn g (e : V →L[ℝ] V) (closedBall (0 : V) r) ε.toNNReal := by
    rw [he']
    exact ContractionRoot.approximatesLinearOn_of_hasFDerivWithinAt_closedBall hε.le hderiv hbound
  have hcontr' : ε * ‖(e.symm : V →L[ℝ] V)‖ < 1 := by
    rw [← ContinuousLinearMap.inverse_equiv e, he']
    exact hcontr
  have hbound_norm :=
    ContractionRoot.norm_sub_le_of_approximatesLinearOn_eq hε.le happrox hcontr' hθ hgθ
  rw [sub_zero, sub_zero, ← ContinuousLinearMap.inverse_equiv e, he'] at hbound_norm
  exact hbound_norm

end ContractionRootSection

/-! ### 3. Switched Dynamics, BVP Predicate, `DynamicsSmoothness`, Fundamental Ops, and Costate -/

section SwitchedBVP

/-- Two-mode switched vector field switching from `F₀` on `[0, s)` to `F₁` on `[s, T]`. -/
noncomputable def switchedDynamics {V : Type*} (F₀ F₁ : V → ℝ → V) (s : ℝ) (χ : V) (t : ℝ) : V :=
  if t < s then F₀ χ t else F₁ χ t

/-- Defining conditional formula for `Papers.arxiv_2307_09722.switchedDynamics`. -/
theorem switchedDynamics_def {V : Type*} (F₀ F₁ : V → ℝ → V) (s : ℝ) (χ : V) (t : ℝ) :
    switchedDynamics F₀ F₁ s χ t = if t < s then F₀ χ t else F₁ χ t := rfl

/-- Evaluation of `Papers.arxiv_2307_09722.switchedDynamics` strictly before the switch point
`s`. -/
@[simp]
theorem switchedDynamics_of_lt {V : Type*} (F₀ F₁ : V → ℝ → V) {s t : ℝ} (ht : t < s)
    (χ : V) :
    switchedDynamics F₀ F₁ s χ t = F₀ χ t :=
  ite_eq_left ht

/-- Evaluation of `Papers.arxiv_2307_09722.switchedDynamics` strictly after the switch point
`s`. -/
@[simp]
theorem switchedDynamics_of_gt {V : Type*} (F₀ F₁ : V → ℝ → V) {s t : ℝ} (ht : s < t)
    (χ : V) :
    switchedDynamics F₀ F₁ s χ t = F₁ χ t :=
  ite_eq_right (not_lt_of_gt ht)

/-- Evaluation of `Papers.arxiv_2307_09722.switchedDynamics` at or after the switch point `s`. -/
theorem switchedDynamics_of_le {V : Type*} (F₀ F₁ : V → ℝ → V) {s t : ℝ} (ht : s ≤ t)
    (χ : V) :
    switchedDynamics F₀ F₁ s χ t = F₁ χ t :=
  ite_eq_right (not_lt_of_ge ht)

section NormedSwitchedBVP

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Solution predicate for the two-mode switched boundary-value problem: `x` is absolutely
continuous on `[0, T]`, solves `x'(t) = switchedDynamics F₀ F₁ s (x t) t` almost everywhere on
`[0, T]`, and satisfies `x_I(0) = b_I`, `x_E(T) = b_E`. -/
def IsSwitchedBVPSol {n : ℕ} (b : Module.Basis (Fin n) ℝ V) (F₀ F₁ : V → ℝ → V) (s T : ℝ)
    (I E : Finset (Fin n)) (b_I : coordSubspace b I) (b_E : coordSubspace b E)
    (x : ℝ → V) : Prop :=
  AbsolutelyContinuousOnInterval x 0 T ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt x (switchedDynamics F₀ F₁ s (x t) t) t) ∧
    coordProj b I (x 0) = b_I ∧
    coordProj b E (x T) = b_E

/-- Defining conjunction for `Papers.arxiv_2307_09722.IsSwitchedBVPSol`. -/
theorem isSwitchedBVPSol_def {n : ℕ} (b : Module.Basis (Fin n) ℝ V) (F₀ F₁ : V → ℝ → V)
    (s T : ℝ) (I E : Finset (Fin n)) (b_I : coordSubspace b I) (b_E : coordSubspace b E)
    (x : ℝ → V) :
    IsSwitchedBVPSol b F₀ F₁ s T I E b_I b_E x =
      (AbsolutelyContinuousOnInterval x 0 T ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T),
          HasDerivAt x (switchedDynamics F₀ F₁ s (x t) t) t) ∧
        coordProj b I (x 0) = b_I ∧
        coordProj b E (x T) = b_E) := rfl

/-- Equivalence characterization for `Papers.arxiv_2307_09722.IsSwitchedBVPSol`. -/
@[simp, grind =]
theorem isSwitchedBVPSol_iff {n : ℕ} (b : Module.Basis (Fin n) ℝ V) (F₀ F₁ : V → ℝ → V)
    (s T : ℝ) (I E : Finset (Fin n)) (b_I : coordSubspace b I) (b_E : coordSubspace b E)
    (x : ℝ → V) :
    IsSwitchedBVPSol b F₀ F₁ s T I E b_I b_E x ↔
      AbsolutelyContinuousOnInterval x 0 T ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T),
          HasDerivAt x (switchedDynamics F₀ F₁ s (x t) t) t) ∧
        coordProj b I (x 0) = b_I ∧
        coordProj b E (x T) = b_E :=
  Iff.rfl

section SwitchedBVPAccessors

variable {n : ℕ} {b : Module.Basis (Fin n) ℝ V} {F₀ F₁ : V → ℝ → V} {s T : ℝ}
  {I E : Finset (Fin n)} {b_I : coordSubspace b I} {b_E : coordSubspace b E} {x : ℝ → V}

/-- Absolute continuity of a switched BVP solution on `[0, T]`. -/
theorem IsSwitchedBVPSol.ac (h : IsSwitchedBVPSol b F₀ F₁ s T I E b_I b_E x) :
    AbsolutelyContinuousOnInterval x 0 T := h.1

/-- Almost-everywhere differential equation satisfied by a switched BVP solution on `[0, T]`. -/
theorem IsSwitchedBVPSol.ae_hasDerivAt (h : IsSwitchedBVPSol b F₀ F₁ s T I E b_I b_E x) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (switchedDynamics F₀ F₁ s (x t) t) t := h.2.1

/-- Initial boundary condition `coordProj b I (x 0) = b_I` of a switched BVP solution. -/
theorem IsSwitchedBVPSol.init_eq (h : IsSwitchedBVPSol b F₀ F₁ s T I E b_I b_E x) :
    coordProj b I (x 0) = b_I := h.2.2.1

/-- Terminal boundary condition `coordProj b E (x T) = b_E` of a switched BVP solution. -/
theorem IsSwitchedBVPSol.term_eq (h : IsSwitchedBVPSol b F₀ F₁ s T I E b_I b_E x) :
    coordProj b E (x T) = b_E := h.2.2.2

end SwitchedBVPAccessors

/-- Tube smoothness assumption for two-mode switched dynamics: `0 < ρ`, `s ∈ (0, T)`, `F₀` is
tube-smooth around `x` on `[0, min T (s + ρ)]` with radius `ρ` and spatial derivative Lipschitz
constant `L`, and `F₁` is tube-smooth around `x` on `[max 0 (s - ρ), T]` with radius `ρ` and
Lipschitz constant `L`. -/
def DynamicsSmoothness (F₀ F₁ : V → ℝ → V) (x : ℝ → V) (s T ρ : ℝ) (L : ℝ≥0) : Prop :=
  0 < ρ ∧ s ∈ Ioo 0 T ∧
    ODE.IsTubeSmooth (fun t χ ↦ F₀ χ t) x 0 (min T (s + ρ)) ρ L ∧
    ODE.IsTubeSmooth (fun t χ ↦ F₁ χ t) x (max 0 (s - ρ)) T ρ L

/-- Defining conjunction for `Papers.arxiv_2307_09722.DynamicsSmoothness`. -/
theorem dynamicsSmoothness_def (F₀ F₁ : V → ℝ → V) (x : ℝ → V) (s T ρ : ℝ) (L : ℝ≥0) :
    DynamicsSmoothness F₀ F₁ x s T ρ L =
      (0 < ρ ∧ s ∈ Ioo 0 T ∧
        ODE.IsTubeSmooth (fun t χ ↦ F₀ χ t) x 0 (min T (s + ρ)) ρ L ∧
        ODE.IsTubeSmooth (fun t χ ↦ F₁ χ t) x (max 0 (s - ρ)) T ρ L) := rfl

/-- Equivalence characterization for `Papers.arxiv_2307_09722.DynamicsSmoothness`. -/
@[simp, grind =]
theorem dynamicsSmoothness_iff (F₀ F₁ : V → ℝ → V) (x : ℝ → V) (s T ρ : ℝ) (L : ℝ≥0) :
    DynamicsSmoothness F₀ F₁ x s T ρ L ↔
      0 < ρ ∧ s ∈ Ioo 0 T ∧
        ODE.IsTubeSmooth (fun t χ ↦ F₀ χ t) x 0 (min T (s + ρ)) ρ L ∧
        ODE.IsTubeSmooth (fun t χ ↦ F₁ χ t) x (max 0 (s - ρ)) T ρ L :=
  Iff.rfl

section DynamicsSmoothnessAccessors

variable {F₀ F₁ : V → ℝ → V} {x : ℝ → V} {s T ρ : ℝ} {L : ℝ≥0}

/-- Positivity of the tube radius `0 < ρ` from `Papers.arxiv_2307_09722.DynamicsSmoothness`. -/
theorem DynamicsSmoothness.radius_pos (h : DynamicsSmoothness F₀ F₁ x s T ρ L) : 0 < ρ := h.1

/-- Interior switch point `s ∈ (0, T)` from `Papers.arxiv_2307_09722.DynamicsSmoothness`. -/
theorem DynamicsSmoothness.hs_mem (h : DynamicsSmoothness F₀ F₁ x s T ρ L) : s ∈ Ioo 0 T := h.2.1

/-- Tube smoothness of mode `0` on `[0, min T (s + ρ)]`. -/
theorem DynamicsSmoothness.tubeSmooth₀ (h : DynamicsSmoothness F₀ F₁ x s T ρ L) :
    ODE.IsTubeSmooth (fun t χ ↦ F₀ χ t) x 0 (min T (s + ρ)) ρ L := h.2.2.1

/-- Tube smoothness of mode `1` on `[max 0 (s - ρ), T]`. -/
theorem DynamicsSmoothness.tubeSmooth₁ (h : DynamicsSmoothness F₀ F₁ x s T ρ L) :
    ODE.IsTubeSmooth (fun t χ ↦ F₁ χ t) x (max 0 (s - ρ)) T ρ L := h.2.2.2

/-- Constructing `Papers.arxiv_2307_09722.DynamicsSmoothness` from tube smoothness on the
unclamped
intervals `[0, s + ρ]` and `[s - ρ, T]`. -/
theorem DynamicsSmoothness.of_full_tubes (hρ : 0 < ρ) (hs : s ∈ Ioo 0 T)
    (h₀ : ODE.IsTubeSmooth (fun t χ ↦ F₀ χ t) x 0 (s + ρ) ρ L)
    (h₁ : ODE.IsTubeSmooth (fun t χ ↦ F₁ χ t) x (s - ρ) T ρ L) :
    DynamicsSmoothness F₀ F₁ x s T ρ L :=
  ⟨hρ, hs,
    h₀.mono_time (lt_min (hs.1.trans hs.2) (by linarith [hs.1])) le_rfl (min_le_right _ _),
    h₁.mono_time (max_lt (hs.1.trans hs.2) (by linarith [hs.2])) (le_max_right _ _) le_rfl⟩

/-- Tube smoothness of mode `0` restricted to `[0, s]`. -/
theorem DynamicsSmoothness.tubeSmooth₀_left (h : DynamicsSmoothness F₀ F₁ x s T ρ L) :
    ODE.IsTubeSmooth (fun t χ ↦ F₀ χ t) x 0 s ρ L :=
  h.tubeSmooth₀.mono_time h.hs_mem.1 le_rfl (le_min h.hs_mem.2.le (by linarith [h.radius_pos]))

/-- Tube smoothness of mode `1` restricted to `[s, T]`. -/
theorem DynamicsSmoothness.tubeSmooth₁_right (h : DynamicsSmoothness F₀ F₁ x s T ρ L) :
    ODE.IsTubeSmooth (fun t χ ↦ F₁ χ t) x s T ρ L :=
  h.tubeSmooth₁.mono_time h.hs_mem.2 (max_le h.hs_mem.1.le (by linarith [h.radius_pos])) le_rfl

/-- Continuity of the nominal state trajectory `x` on `[0, T]` under `DynamicsSmoothness`. -/
theorem DynamicsSmoothness.continuousOn_x (h : DynamicsSmoothness F₀ F₁ x s T ρ L) :
    ContinuousOn x (Icc 0 T) := by
  have h0 : ContinuousOn x (Icc 0 s) := h.tubeSmooth₀_left.continuousOn_center
  have h1 : ContinuousOn x (Icc s T) := h.tubeSmooth₁_right.continuousOn_center
  rw [← Icc_union_Icc_eq_Icc h.hs_mem.1.le h.hs_mem.2.le]
  exact h0.union_of_isClosed h1 isClosed_Icc isClosed_Icc

end DynamicsSmoothnessAccessors

/-- Spatial Fr\'echet Jacobian $\nabla_x F(\chi, t)$ of `F : V → ℝ → V` at `(χ, t)`. -/
noncomputable def modeJacobian (F : V → ℝ → V) (χ : V) (t : ℝ) : V →L[ℝ] V :=
  fderiv ℝ (fun y ↦ F y t) χ

/-- Defining Fr\'echet derivative formula for `Papers.arxiv_2307_09722.modeJacobian`. -/
theorem modeJacobian_def (F : V → ℝ → V) (χ : V) (t : ℝ) :
    modeJacobian F χ t = fderiv ℝ (fun y ↦ F y t) χ := rfl

section ModeContinuityAndDeriv

variable {F₀ F₁ : V → ℝ → V} {x : ℝ → V} {s T ρ : ℝ} {L : ℝ≥0}

private lemma continuousOn_mode_eval₀ (h : DynamicsSmoothness F₀ F₁ x s T ρ L) :
    ContinuousOn (fun t ↦ F₀ (x t) t) (Icc 0 s) :=
  h.tubeSmooth₀_left.continuousOn_uncurry.comp
    (continuousOn_id.prodMk h.tubeSmooth₀_left.continuousOn_center)
    fun t ht ↦ by
      rw [ODE.mem_tubeSet_iff]
      exact ⟨ht, mem_closedBall_self h.radius_pos.le⟩

private lemma continuousOn_mode_eval₁ (h : DynamicsSmoothness F₀ F₁ x s T ρ L) :
    ContinuousOn (fun t ↦ F₁ (x t) t) (Icc s T) :=
  h.tubeSmooth₁_right.continuousOn_uncurry.comp
    (continuousOn_id.prodMk h.tubeSmooth₁_right.continuousOn_center)
    fun t ht ↦ by
      rw [ODE.mem_tubeSet_iff]
      exact ⟨ht, mem_closedBall_self h.radius_pos.le⟩

private lemma continuousOn_modeJacobian₀ (h : DynamicsSmoothness F₀ F₁ x s T ρ L) :
    ContinuousOn (fun t ↦ modeJacobian F₀ (x t) t) (Icc 0 s) := by
  have hreg := (h.tubeSmooth₀_left.continuousOn_tubeSpatialDeriv_of_lt
    (half_lt_self h.radius_pos)).1
  exact hreg.comp (continuousOn_id.prodMk h.tubeSmooth₀_left.continuousOn_center) fun t ht ↦ by
    rw [ODE.mem_tubeSet_iff]
    exact ⟨ht, mem_closedBall_self (half_pos h.radius_pos).le⟩

private lemma continuousOn_modeJacobian₁ (h : DynamicsSmoothness F₀ F₁ x s T ρ L) :
    ContinuousOn (fun t ↦ modeJacobian F₁ (x t) t) (Icc s T) := by
  have hreg := (h.tubeSmooth₁_right.continuousOn_tubeSpatialDeriv_of_lt
    (half_lt_self h.radius_pos)).1
  exact hreg.comp (continuousOn_id.prodMk h.tubeSmooth₁_right.continuousOn_center) fun t ht ↦ by
    rw [ODE.mem_tubeSet_iff]
    exact ⟨ht, mem_closedBall_self (half_pos h.radius_pos).le⟩

private lemma switchedDynamics_eq_add_integral {n : ℕ}
    {b : Module.Basis (Fin n) ℝ V} {I E : Finset (Fin n)}
    {b_I : coordSubspace b I} {b_E : coordSubspace b E}
    (hx : IsSwitchedBVPSol b F₀ F₁ s T I E b_I b_E x)
    (hds : DynamicsSmoothness F₀ F₁ x s T ρ L) :
    ∀ t ∈ Icc 0 T, x t = x 0 + ∫ τ in 0..t, switchedDynamics F₀ F₁ s (x τ) τ := by
  let _ : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let g : ℝ → V := fun τ ↦ switchedDynamics F₀ F₁ s (x τ) τ
  have hg₀ : IntegrableOn g (Icc 0 s) :=
    (((continuousOn_mode_eval₀ hds).integrableOn_Icc.mono_set Ico_subset_Icc_self).congr_fun
      (fun τ hτ ↦ (switchedDynamics_of_lt F₀ F₁ hτ.2 (x τ)).symm)
      measurableSet_Ico).congr_set_ae Ico_ae_eq_Icc.symm
  have hg₁ : IntegrableOn g (Icc s T) :=
    ((continuousOn_mode_eval₁ hds).integrableOn_Icc.congr_fun
      (fun τ hτ ↦ (switchedDynamics_of_le F₀ F₁ hτ.1 (x τ)).symm)
      measurableSet_Icc)
  have hg_int : IntegrableOn g (Icc 0 T) :=
    (Icc_union_Icc_eq_Icc hds.hs_mem.1.le hds.hs_mem.2.le) ▸ hg₀.union hg₁
  exact (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (hds.hs_mem.1.le.trans hds.hs_mem.2.le) hg_int).1 ⟨hx.ac, hx.ae_hasDerivAt⟩

/-- Classical differentiability of a switched BVP solution on the left mode interval `(0, s)`
under `DynamicsSmoothness`. -/
theorem IsSwitchedBVPSol.hasDerivAt_left {n : ℕ}
    {b : Module.Basis (Fin n) ℝ V} {I E : Finset (Fin n)}
    {b_I : coordSubspace b I} {b_E : coordSubspace b E}
    (hx : IsSwitchedBVPSol b F₀ F₁ s T I E b_I b_E x)
    (hds : DynamicsSmoothness F₀ F₁ x s T ρ L) {t : ℝ} (ht : t ∈ Ioo 0 s) :
    HasDerivAt x (F₀ (x t) t) t := by
  let _ : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have hint_eq := switchedDynamics_eq_add_integral hx hds
  have h0s : 0 ≤ s := hds.hs_mem.1.le
  let f₀ : ℝ → V := TauCeti.extendIcc 0 s h0s (fun τ ↦ F₀ (x τ) τ)
  have hf₀_cont : Continuous f₀ :=
    TauCeti.continuous_extendIcc_of_continuousOn h0s (continuousOn_mode_eval₀ hds)
  have hd : HasDerivAt (fun r ↦ x 0 + ∫ τ in 0..r, f₀ τ) (F₀ (x t) t) t := by
    have hp := (hf₀_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (x 0)
    simpa only [f₀, TauCeti.extendIcc_of_mem h0s _ (Ioo_subset_Icc_self ht)] using hp
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
  have hr_Icc : r ∈ Icc 0 T := ⟨hr.1.le, hr.2.le.trans hds.hs_mem.2.le⟩
  rw [hint_eq r hr_Icc]
  congr 1
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le hr.1.le] at hτ
  rw [switchedDynamics_of_lt F₀ F₁ (hτ.2.trans_lt hr.2)]
  simp only [f₀, TauCeti.extendIcc_of_mem h0s _ ⟨hτ.1, hτ.2.trans hr.2.le⟩]

/-- Classical differentiability of a switched BVP solution on the right mode interval `(s, T)`
under `DynamicsSmoothness`. -/
theorem IsSwitchedBVPSol.hasDerivAt_right {n : ℕ}
    {b : Module.Basis (Fin n) ℝ V} {I E : Finset (Fin n)}
    {b_I : coordSubspace b I} {b_E : coordSubspace b E}
    (hx : IsSwitchedBVPSol b F₀ F₁ s T I E b_I b_E x)
    (hds : DynamicsSmoothness F₀ F₁ x s T ρ L) {t : ℝ} (ht : t ∈ Ioo s T) :
    HasDerivAt x (F₁ (x t) t) t := by
  let _ : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have hint_eq := switchedDynamics_eq_add_integral hx hds
  have hsT : s ≤ T := hds.hs_mem.2.le
  let f₁ : ℝ → V := TauCeti.extendIcc s T hsT (fun τ ↦ F₁ (x τ) τ)
  have hf₁_cont : Continuous f₁ :=
    TauCeti.continuous_extendIcc_of_continuousOn hsT (continuousOn_mode_eval₁ hds)
  have hd : HasDerivAt (fun r ↦ x s + ∫ τ in s..r, f₁ τ) (F₁ (x t) t) t := by
    have hp := (hf₁_cont.integral_hasStrictDerivAt s t).hasDerivAt.const_add (x s)
    simpa only [f₁, TauCeti.extendIcc_of_mem hsT _ (Ioo_subset_Icc_self ht)] using hp
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
  have hs_Icc : s ∈ Icc 0 T := Ioo_subset_Icc_self hds.hs_mem
  have hr_Icc : r ∈ Icc 0 T := ⟨hds.hs_mem.1.le.trans hr.1.le, hr.2.le⟩
  have hg₀_icc : IntegrableOn (fun τ ↦ switchedDynamics F₀ F₁ s (x τ) τ) (Icc 0 s) :=
    (((continuousOn_mode_eval₀ hds).integrableOn_Icc.mono_set Ico_subset_Icc_self).congr_fun
      (fun τ hτ ↦ (switchedDynamics_of_lt F₀ F₁ hτ.2 (x τ)).symm)
      measurableSet_Ico).congr_set_ae Ico_ae_eq_Icc.symm
  have hg₀ : IntervalIntegrable (fun τ ↦ switchedDynamics F₀ F₁ s (x τ) τ) volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hds.hs_mem.1.le).mpr hg₀_icc
  have hg₁_icc : IntegrableOn (fun τ ↦ switchedDynamics F₀ F₁ s (x τ) τ) (Icc s r) :=
    ((continuousOn_mode_eval₁ hds).integrableOn_Icc.mono_set (Icc_subset_Icc_right hr.2.le)
      |>.congr_fun (fun τ hτ ↦ (switchedDynamics_of_le F₀ F₁ hτ.1 (x τ)).symm)
      measurableSet_Icc)
  have hg₁ : IntervalIntegrable (fun τ ↦ switchedDynamics F₀ F₁ s (x τ) τ) volume s r :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1.le).mpr hg₁_icc
  rw [hint_eq r hr_Icc, hint_eq s hs_Icc, add_assoc,
    ← intervalIntegral.integral_add_adjacent_intervals hg₀ hg₁]
  congr 2
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le hr.1.le] at hτ
  rw [switchedDynamics_of_le F₀ F₁ hτ.1]
  simp only [f₁, TauCeti.extendIcc_of_mem hsT _ ⟨hτ.1, hτ.2.trans hr.2.le⟩]

end ModeContinuityAndDeriv

section FundamentalOps

/-- State fundamental operator $\Phi(t) : V \to_L V$ solving
$\dot{\Phi}(t) = \nabla_x F(x(t), t) \Phi(t)$ on $[0, s)$ and $(s, T]$ with $\Phi(0) = I$, glued
at $t = s$ from the two mode variational propagators. -/
noncomputable def stateFundamentalOp (F₀ F₁ : V → ℝ → V) (x : ℝ → V) (s T : ℝ)
    (hs : s ∈ Icc 0 T) (t : ℝ) : V →L[ℝ] V :=
  if t ≤ s then
    ODE.variationalPropagator (fun τ χ ↦ F₀ χ τ) x 0 s hs.1 t 0
  else
    (ODE.variationalPropagator (fun τ χ ↦ F₁ χ τ) x s T hs.2 t s).comp
      (ODE.variationalPropagator (fun τ χ ↦ F₀ χ τ) x 0 s hs.1 s 0)

/-- Inverse state fundamental operator $\Phi(t)^{-1} : V \to_L V$. -/
noncomputable def stateFundamentalInvOp (F₀ F₁ : V → ℝ → V) (x : ℝ → V) (s T : ℝ)
    (hs : s ∈ Icc 0 T) (t : ℝ) : V →L[ℝ] V :=
  if t ≤ s then
    ODE.variationalPropagator (fun τ χ ↦ F₀ χ τ) x 0 s hs.1 0 t
  else
    (ODE.variationalPropagator (fun τ χ ↦ F₀ χ τ) x 0 s hs.1 0 s).comp
      (ODE.variationalPropagator (fun τ χ ↦ F₁ χ τ) x s T hs.2 s t)

/-- Defining formula for `Papers.arxiv_2307_09722.stateFundamentalOp`. -/
theorem stateFundamentalOp_def (F₀ F₁ : V → ℝ → V) (x : ℝ → V) (s T : ℝ)
    (hs : s ∈ Icc 0 T) (t : ℝ) :
    stateFundamentalOp F₀ F₁ x s T hs t =
      if t ≤ s then
        ODE.variationalPropagator (fun τ χ ↦ F₀ χ τ) x 0 s hs.1 t 0
      else
        (ODE.variationalPropagator (fun τ χ ↦ F₁ χ τ) x s T hs.2 t s).comp
          (ODE.variationalPropagator (fun τ χ ↦ F₀ χ τ) x 0 s hs.1 s 0) := rfl

/-- Evaluation of `Papers.arxiv_2307_09722.stateFundamentalOp` for `t ≤ s`. -/
@[simp]
theorem stateFundamentalOp_of_le (F₀ F₁ : V → ℝ → V) (x : ℝ → V) (s T : ℝ)
    (hs : s ∈ Icc 0 T) {t : ℝ} (ht : t ≤ s) :
    stateFundamentalOp F₀ F₁ x s T hs t =
      ODE.variationalPropagator (fun τ χ ↦ F₀ χ τ) x 0 s hs.1 t 0 :=
  ite_eq_left ht

/-- Evaluation of `Papers.arxiv_2307_09722.stateFundamentalOp` for `s < t`. -/
@[simp]
theorem stateFundamentalOp_of_gt (F₀ F₁ : V → ℝ → V) (x : ℝ → V) (s T : ℝ)
    (hs : s ∈ Icc 0 T) {t : ℝ} (ht : s < t) :
    stateFundamentalOp F₀ F₁ x s T hs t =
      (ODE.variationalPropagator (fun τ χ ↦ F₁ χ τ) x s T hs.2 t s).comp
        (ODE.variationalPropagator (fun τ χ ↦ F₀ χ τ) x 0 s hs.1 s 0) :=
  ite_eq_right (not_le_of_gt ht)

/-- Defining formula for `Papers.arxiv_2307_09722.stateFundamentalInvOp`. -/
theorem stateFundamentalInvOp_def (F₀ F₁ : V → ℝ → V) (x : ℝ → V) (s T : ℝ)
    (hs : s ∈ Icc 0 T) (t : ℝ) :
    stateFundamentalInvOp F₀ F₁ x s T hs t =
      if t ≤ s then
        ODE.variationalPropagator (fun τ χ ↦ F₀ χ τ) x 0 s hs.1 0 t
      else
        (ODE.variationalPropagator (fun τ χ ↦ F₀ χ τ) x 0 s hs.1 0 s).comp
          (ODE.variationalPropagator (fun τ χ ↦ F₁ χ τ) x s T hs.2 s t) := rfl

/-- Evaluation of `Papers.arxiv_2307_09722.stateFundamentalInvOp` for `t ≤ s`. -/
@[simp]
theorem stateFundamentalInvOp_of_le (F₀ F₁ : V → ℝ → V) (x : ℝ → V) (s T : ℝ)
    (hs : s ∈ Icc 0 T) {t : ℝ} (ht : t ≤ s) :
    stateFundamentalInvOp F₀ F₁ x s T hs t =
      ODE.variationalPropagator (fun τ χ ↦ F₀ χ τ) x 0 s hs.1 0 t :=
  ite_eq_left ht

/-- Evaluation of `Papers.arxiv_2307_09722.stateFundamentalInvOp` for `s < t`. -/
@[simp]
theorem stateFundamentalInvOp_of_gt (F₀ F₁ : V → ℝ → V) (x : ℝ → V) (s T : ℝ)
    (hs : s ∈ Icc 0 T) {t : ℝ} (ht : s < t) :
    stateFundamentalInvOp F₀ F₁ x s T hs t =
      (ODE.variationalPropagator (fun τ χ ↦ F₀ χ τ) x 0 s hs.1 0 s).comp
        (ODE.variationalPropagator (fun τ χ ↦ F₁ χ τ) x s T hs.2 s t) :=
  ite_eq_right (not_le_of_gt ht)

/-- Costate fundamental operator $\Psi(t) : V^* \to_L V^*$ acting by right-composition with
$\Phi(t)^{-1}$. -/
noncomputable def costateFundamentalOp (F₀ F₁ : V → ℝ → V) (x : ℝ → V) (s T : ℝ)
    (hs : s ∈ Icc 0 T) (t : ℝ) : StrongDual ℝ V →L[ℝ] StrongDual ℝ V :=
  ODE.dualCompCLM (stateFundamentalInvOp F₀ F₁ x s T hs t)

/-- Defining formula for `Papers.arxiv_2307_09722.costateFundamentalOp`. -/
theorem costateFundamentalOp_def (F₀ F₁ : V → ℝ → V) (x : ℝ → V) (s T : ℝ) (hs : s ∈ Icc 0 T)
    (t : ℝ) :
    costateFundamentalOp F₀ F₁ x s T hs t =
      ODE.dualCompCLM (stateFundamentalInvOp F₀ F₁ x s T hs t) := rfl

/-- Pointwise action of `Papers.arxiv_2307_09722.costateFundamentalOp` on
`p₀ : StrongDual ℝ V`. -/
@[simp, grind =]
theorem costateFundamentalOp_apply (F₀ F₁ : V → ℝ → V) (x : ℝ → V) (s T : ℝ) (hs : s ∈ Icc 0 T)
    (t : ℝ) (p₀ : StrongDual ℝ V) :
    costateFundamentalOp F₀ F₁ x s T hs t p₀ = p₀.comp (stateFundamentalInvOp F₀ F₁ x s T hs t) :=
  rfl

section FundamentalOpProps

variable [CompleteSpace V] {F₀ F₁ : V → ℝ → V} {x : ℝ → V} {s T ρ : ℝ} {L : ℝ≥0}

private lemma continuous_variationalPropagator_left {F : V → ℝ → V} {x : ℝ → V}
    {a b : ℝ} (hab : a ≤ b) (hM : ContinuousOn (fun t ↦ modeJacobian F (x t) t) (Icc a b))
    (t₀ : ℝ) :
    Continuous (fun t ↦ ODE.variationalPropagator (fun τ χ ↦ F χ τ) x a b hab t t₀) := by
  have hM' : Continuous (TauCeti.extendIcc a b hab fun t ↦ modeJacobian F (x t) t) := by
    convert TauCeti.continuous_extendIcc_of_continuousOn hab hM
  have hc : Continuous (fun t ↦ TauCeti.linearPropagator
      (TauCeti.extendIcc a b hab fun t ↦ modeJacobian F (x t) t) t t₀) := by
    convert (TauCeti.continuous_linearPropagator (B := V →L[ℝ] V) hM').comp
      (continuous_id.prodMk (continuous_const (y := t₀)))
    rfl
  simpa only [ODE.variationalPropagator_def, ODE.variationalGenerator_def,
    modeJacobian_def] using hc

private lemma continuous_variationalPropagator_right {F : V → ℝ → V} {x : ℝ → V}
    {a b : ℝ} (hab : a ≤ b) (hM : ContinuousOn (fun t ↦ modeJacobian F (x t) t) (Icc a b))
    (t₀ : ℝ) :
    Continuous (fun t ↦ ODE.variationalPropagator (fun τ χ ↦ F χ τ) x a b hab t₀ t) := by
  have hM' : Continuous (TauCeti.extendIcc a b hab fun t ↦ modeJacobian F (x t) t) := by
    convert TauCeti.continuous_extendIcc_of_continuousOn hab hM
  have hc : Continuous (fun t ↦ TauCeti.linearPropagator
      (TauCeti.extendIcc a b hab fun t ↦ modeJacobian F (x t) t) t₀ t) := by
    convert (TauCeti.continuous_linearPropagator (B := V →L[ℝ] V) hM').comp
      ((continuous_const (y := t₀)).prodMk continuous_id)
    rfl
  simpa only [ODE.variationalPropagator_def, ODE.variationalGenerator_def,
    modeJacobian_def] using hc

/-- Initial condition `stateFundamentalOp F₀ F₁ x s T hs 0 = 1`. -/
theorem stateFundamentalOp_zero (hs : s ∈ Icc 0 T) (hds : DynamicsSmoothness F₀ F₁ x s T ρ L) :
    stateFundamentalOp F₀ F₁ x s T hs 0 = 1 := by
  rw [stateFundamentalOp, ite_eq_left hs.1]
  exact ODE.variationalPropagator_self hs.1 (continuousOn_modeJacobian₀ hds) 0

/-- Initial condition `stateFundamentalInvOp F₀ F₁ x s T hs 0 = 1`. -/
theorem stateFundamentalInvOp_zero (hs : s ∈ Icc 0 T) (hds : DynamicsSmoothness F₀ F₁ x s T ρ L) :
    stateFundamentalInvOp F₀ F₁ x s T hs 0 = 1 := by
  rw [stateFundamentalInvOp, ite_eq_left hs.1]
  exact ODE.variationalPropagator_self hs.1 (continuousOn_modeJacobian₀ hds) 0

/-- Continuity of `stateFundamentalOp` on `[0, T]`. -/
theorem continuousOn_stateFundamentalOp (hs : s ∈ Icc 0 T)
    (hds : DynamicsSmoothness F₀ F₁ x s T ρ L) :
    ContinuousOn (stateFundamentalOp F₀ F₁ x s T hs) (Icc 0 T) := by
  have h0 := continuous_variationalPropagator_left hs.1 (continuousOn_modeJacobian₀ hds) 0
  have h1 : Continuous
      (fun t ↦ (ODE.variationalPropagator (fun τ χ ↦ F₁ χ τ) x s T hs.2 t s).comp
        (ODE.variationalPropagator (fun τ χ ↦ F₀ χ τ) x 0 s hs.1 s 0)) := by
    have hc₁ := continuous_variationalPropagator_left hs.2 (continuousOn_modeJacobian₁ hds) s
    exact ((ContinuousLinearMap.compL ℝ V V V).continuous.comp hc₁).clm_apply continuous_const
  refine (Continuous.if_le h0 h1 continuous_id continuous_const fun t hts ↦ ?_).continuousOn
  have hts' : t = s := hts
  rw [hts', ODE.variationalPropagator_self hs.2 (continuousOn_modeJacobian₁ hds) s,
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]

/-- Continuity of `stateFundamentalInvOp` on `[0, T]`. -/
theorem continuousOn_stateFundamentalInvOp (hs : s ∈ Icc 0 T)
    (hds : DynamicsSmoothness F₀ F₁ x s T ρ L) :
    ContinuousOn (stateFundamentalInvOp F₀ F₁ x s T hs) (Icc 0 T) := by
  have h0 := continuous_variationalPropagator_right hs.1 (continuousOn_modeJacobian₀ hds) 0
  have h1 : Continuous
      (fun t ↦ (ODE.variationalPropagator (fun τ χ ↦ F₀ χ τ) x 0 s hs.1 0 s).comp
        (ODE.variationalPropagator (fun τ χ ↦ F₁ χ τ) x s T hs.2 s t)) := by
    have hc₁ := continuous_variationalPropagator_right hs.2 (continuousOn_modeJacobian₁ hds) s
    exact (ContinuousLinearMap.compL ℝ V V V
      (ODE.variationalPropagator (fun τ χ ↦ F₀ χ τ) x 0 s hs.1 0 s)).continuous.comp hc₁
  refine (Continuous.if_le h0 h1 continuous_id continuous_const fun t hts ↦ ?_).continuousOn
  have hts' : t = s := hts
  rw [hts', ODE.variationalPropagator_self hs.2 (continuousOn_modeJacobian₁ hds) s,
    ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]

/-- Right inverse identity `(stateFundamentalOp ... t).comp (stateFundamentalInvOp ... t) = id`. -/
theorem stateFundamentalOp_comp_inv (hs : s ∈ Icc 0 T)
    (hds : DynamicsSmoothness F₀ F₁ x s T ρ L) (t : ℝ) :
    (stateFundamentalOp F₀ F₁ x s T hs t).comp (stateFundamentalInvOp F₀ F₁ x s T hs t) =
      ContinuousLinearMap.id ℝ V := by
  have hc₀ := continuousOn_modeJacobian₀ hds
  have hc₁ := continuousOn_modeJacobian₁ hds
  by_cases hts : t ≤ s
  · rw [stateFundamentalOp, stateFundamentalInvOp, ite_eq_left hts, ite_eq_left hts,
      ← ContinuousLinearMap.mul_def, ODE.variationalPropagator_comp hs.1 hc₀ t 0 t,
      ODE.variationalPropagator_self hs.1 hc₀ t, ContinuousLinearMap.one_def]
  · rw [stateFundamentalOp, stateFundamentalInvOp, ite_eq_right hts, ite_eq_right hts]
    change (ODE.variationalPropagator (fun τ χ ↦ F₁ χ τ) x s T hs.2 t s *
        ODE.variationalPropagator (fun τ χ ↦ F₀ χ τ) x 0 s hs.1 s 0) *
      (ODE.variationalPropagator (fun τ χ ↦ F₀ χ τ) x 0 s hs.1 0 s *
        ODE.variationalPropagator (fun τ χ ↦ F₁ χ τ) x s T hs.2 s t) = 1
    rw [mul_assoc (ODE.variationalPropagator (fun τ χ ↦ F₁ χ τ) x s T hs.2 t s),
      ← mul_assoc (ODE.variationalPropagator (fun τ χ ↦ F₀ χ τ) x 0 s hs.1 s 0),
      ODE.variationalPropagator_comp hs.1 hc₀ s 0 s,
      ODE.variationalPropagator_self hs.1 hc₀ s, one_mul,
      ODE.variationalPropagator_comp hs.2 hc₁ t s t,
      ODE.variationalPropagator_self hs.2 hc₁ t]

/-- Left inverse identity `(stateFundamentalInvOp ... t).comp (stateFundamentalOp ... t) = id`. -/
theorem stateFundamentalInv_comp_op (hs : s ∈ Icc 0 T)
    (hds : DynamicsSmoothness F₀ F₁ x s T ρ L) (t : ℝ) :
    (stateFundamentalInvOp F₀ F₁ x s T hs t).comp (stateFundamentalOp F₀ F₁ x s T hs t) =
      ContinuousLinearMap.id ℝ V := by
  have hc₀ := continuousOn_modeJacobian₀ hds
  have hc₁ := continuousOn_modeJacobian₁ hds
  by_cases hts : t ≤ s
  · rw [stateFundamentalOp, stateFundamentalInvOp, ite_eq_left hts, ite_eq_left hts,
      ← ContinuousLinearMap.mul_def, ODE.variationalPropagator_comp hs.1 hc₀ 0 t 0,
      ODE.variationalPropagator_self hs.1 hc₀ 0, ContinuousLinearMap.one_def]
  · rw [stateFundamentalOp, stateFundamentalInvOp, ite_eq_right hts, ite_eq_right hts]
    change (ODE.variationalPropagator (fun τ χ ↦ F₀ χ τ) x 0 s hs.1 0 s *
        ODE.variationalPropagator (fun τ χ ↦ F₁ χ τ) x s T hs.2 s t) *
      (ODE.variationalPropagator (fun τ χ ↦ F₁ χ τ) x s T hs.2 t s *
        ODE.variationalPropagator (fun τ χ ↦ F₀ χ τ) x 0 s hs.1 s 0) = 1
    rw [mul_assoc (ODE.variationalPropagator (fun τ χ ↦ F₀ χ τ) x 0 s hs.1 0 s),
      ← mul_assoc (ODE.variationalPropagator (fun τ χ ↦ F₁ χ τ) x s T hs.2 s t),
      ODE.variationalPropagator_comp hs.2 hc₁ s t s,
      ODE.variationalPropagator_self hs.2 hc₁ s, one_mul,
      ODE.variationalPropagator_comp hs.1 hc₀ 0 s 0,
      ODE.variationalPropagator_self hs.1 hc₀ 0]

/-- Invertibility (`IsUnit`) of `stateFundamentalOp F₀ F₁ x s T hs t`. -/
theorem stateFundamentalOp_isUnit (hs : s ∈ Icc 0 T) (hds : DynamicsSmoothness F₀ F₁ x s T ρ L)
    (t : ℝ) :
    IsUnit (stateFundamentalOp F₀ F₁ x s T hs t) :=
  ⟨⟨stateFundamentalOp F₀ F₁ x s T hs t, stateFundamentalInvOp F₀ F₁ x s T hs t,
      stateFundamentalOp_comp_inv hs hds t, stateFundamentalInv_comp_op hs hds t⟩, rfl⟩

/-- Left-interval derivative of `stateFundamentalOp` on `(0, s)`. -/
theorem stateFundamentalOp_hasDerivAt_left (hs : s ∈ Icc 0 T)
    (hds : DynamicsSmoothness F₀ F₁ x s T ρ L) {t : ℝ} (ht : t ∈ Ioo 0 s) :
    HasDerivAt (stateFundamentalOp F₀ F₁ x s T hs)
      ((modeJacobian F₀ (x t) t).comp (stateFundamentalOp F₀ F₁ x s T hs t)) t := by
  have hd := TauCeti.hasDerivAt_linearPropagator_extendIcc_left hs.1
    (continuousOn_modeJacobian₀ hds) (Ioo_subset_Icc_self ht) 0
  have hgen : TauCeti.extendIcc 0 s hs.1 (fun τ ↦ modeJacobian F₀ (x τ) τ) =
      ODE.variationalGenerator (fun τ χ ↦ F₀ χ τ) x 0 s hs.1 := rfl
  rw [hgen] at hd
  simp only [← ODE.variationalPropagator_def] at hd
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Iio_mem_nhds ht.2] with τ hτ
    rw [stateFundamentalOp, ite_eq_left hτ.le]
  · rw [stateFundamentalOp, ite_eq_left ht.2.le, ContinuousLinearMap.mul_def]

/-- Right-interval derivative of `stateFundamentalOp` on `(s, T)`. -/
theorem stateFundamentalOp_hasDerivAt_right (hs : s ∈ Icc 0 T)
    (hds : DynamicsSmoothness F₀ F₁ x s T ρ L) {t : ℝ} (ht : t ∈ Ioo s T) :
    HasDerivAt (stateFundamentalOp F₀ F₁ x s T hs)
      ((modeJacobian F₁ (x t) t).comp (stateFundamentalOp F₀ F₁ x s T hs t)) t := by
  have hd := (TauCeti.hasDerivAt_linearPropagator_extendIcc_left hs.2
    (continuousOn_modeJacobian₁ hds) (Ioo_subset_Icc_self ht) s).mul_const
    (ODE.variationalPropagator (fun τ χ ↦ F₀ χ τ) x 0 s hs.1 s 0)
  have hgen : TauCeti.extendIcc s T hs.2 (fun τ ↦ modeJacobian F₁ (x τ) τ) =
      ODE.variationalGenerator (fun τ χ ↦ F₁ χ τ) x s T hs.2 := rfl
  rw [hgen] at hd
  simp only [← ODE.variationalPropagator_def] at hd
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds ht.1] with τ hτ
    rw [stateFundamentalOp, ite_eq_right (not_le_of_gt hτ), ContinuousLinearMap.mul_def]
  · rw [stateFundamentalOp, ite_eq_right (not_le_of_gt ht.1), mul_assoc,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]

/-- Initial condition `costateFundamentalOp F₀ F₁ x s T hs 0 = 1`. -/
theorem costateFundamentalOp_zero (hs : s ∈ Icc 0 T) (hds : DynamicsSmoothness F₀ F₁ x s T ρ L) :
    costateFundamentalOp F₀ F₁ x s T hs 0 = 1 := by
  ext p v
  simp [costateFundamentalOp_apply, stateFundamentalInvOp_zero hs hds]

/-- Continuity of `costateFundamentalOp` on `[0, T]`. -/
theorem continuousOn_costateFundamentalOp (hs : s ∈ Icc 0 T)
    (hds : DynamicsSmoothness F₀ F₁ x s T ρ L) :
    ContinuousOn (costateFundamentalOp F₀ F₁ x s T hs) (Icc 0 T) :=
  (ODE.dualCompCLM : (V →L[ℝ] V) →L[ℝ] (StrongDual ℝ V →L[ℝ] StrongDual ℝ V)).continuous
    |>.comp_continuousOn (continuousOn_stateFundamentalInvOp hs hds)

/-- Left-interval adjoint derivative of `costateFundamentalOp` on `(0, s)`. -/
theorem costateFundamentalOp_hasDerivAt_left (hs : s ∈ Icc 0 T)
    (hds : DynamicsSmoothness F₀ F₁ x s T ρ L) (p₀ : StrongDual ℝ V) {t : ℝ}
    (ht : t ∈ Ioo 0 s) :
    HasDerivAt (fun τ ↦ costateFundamentalOp F₀ F₁ x s T hs τ p₀)
      (-ODE.dualCompCLM (modeJacobian F₀ (x t) t) (costateFundamentalOp F₀ F₁ x s T hs t p₀))
      t := by
  have hd := ODE.hasDerivAt_comp_linearPropagator_right (t₀ := 0) hs.1
    (continuousOn_modeJacobian₀ hds) p₀ (Ioo_subset_Icc_self ht)
  have hgen : TauCeti.extendIcc 0 s hs.1 (fun τ ↦ modeJacobian F₀ (x τ) τ) =
      ODE.variationalGenerator (fun τ χ ↦ F₀ χ τ) x 0 s hs.1 := rfl
  rw [hgen] at hd
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Iio_mem_nhds ht.2] with τ hτ
    rw [costateFundamentalOp_apply, stateFundamentalInvOp, ite_eq_left hτ.le,
      ODE.variationalPropagator_def]
  · rw [costateFundamentalOp_apply, stateFundamentalInvOp, ite_eq_left ht.2.le,
      ODE.variationalPropagator_def]

/-- Right-interval adjoint derivative of `costateFundamentalOp` on `(s, T)`. -/
theorem costateFundamentalOp_hasDerivAt_right (hs : s ∈ Icc 0 T)
    (hds : DynamicsSmoothness F₀ F₁ x s T ρ L) (p₀ : StrongDual ℝ V) {t : ℝ}
    (ht : t ∈ Ioo s T) :
    HasDerivAt (fun τ ↦ costateFundamentalOp F₀ F₁ x s T hs τ p₀)
      (-ODE.dualCompCLM (modeJacobian F₁ (x t) t) (costateFundamentalOp F₀ F₁ x s T hs t p₀))
      t := by
  have hd := ODE.hasDerivAt_comp_linearPropagator_right (t₀ := s) hs.2
    (continuousOn_modeJacobian₁ hds)
    (p₀.comp (ODE.variationalPropagator (fun τ χ ↦ F₀ χ τ) x 0 s hs.1 0 s))
    (Ioo_subset_Icc_self ht)
  have hgen : TauCeti.extendIcc s T hs.2 (fun τ ↦ modeJacobian F₁ (x τ) τ) =
      ODE.variationalGenerator (fun τ χ ↦ F₁ χ τ) x s T hs.2 := rfl
  rw [hgen] at hd
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds ht.1] with τ hτ
    rw [costateFundamentalOp_apply, stateFundamentalInvOp, ite_eq_right (not_le_of_gt hτ),
      ContinuousLinearMap.comp_assoc, ODE.variationalPropagator_def]
    rfl
  · rw [costateFundamentalOp_apply, stateFundamentalInvOp, ite_eq_right (not_le_of_gt ht.1),
      ContinuousLinearMap.comp_assoc, ODE.variationalPropagator_def]
    rfl

end FundamentalOpProps

end FundamentalOps

/-- Matrix representation of the negative dual generator `-(ODE.dualCompCLM A)` in
`Papers.arxiv_2307_09722.dualBasis b` is `-(LinearMap.toMatrix b b (A : V →ₗ[ℝ] V))ᵀ`. -/
theorem toMatrix_dualBasis_dualCompCLM {n : ℕ} (b : Module.Basis (Fin n) ℝ V)
    (A : V →L[ℝ] V) :
    LinearMap.toMatrix (dualBasis b) (dualBasis b)
        ((-(ODE.dualCompCLM A) : StrongDual ℝ V →L[ℝ] StrongDual ℝ V) :
          StrongDual ℝ V →ₗ[ℝ] StrongDual ℝ V) =
      -(LinearMap.toMatrix b b (A : V →ₗ[ℝ] V)).transpose := by
  let _ : FiniteDimensional ℝ V := Module.Finite.of_basis b
  ext i j
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, neg_apply,
    Matrix.neg_apply, Matrix.transpose_apply]
  rw [map_neg, Finsupp.coe_neg, Pi.neg_apply, dualBasis_repr, dualBasis_def]
  simp

/-- Mode Hamiltonian $H_j(x, p, t) = p(F_j(x, t))$. -/
def modeHamiltonian (F : V → ℝ → V) (x : V) (p : StrongDual ℝ V) (t : ℝ) : ℝ :=
  p (F x t)

/-- Defining evaluation formula for `Papers.arxiv_2307_09722.modeHamiltonian`. -/
theorem modeHamiltonian_def (F : V → ℝ → V) (x : V) (p : StrongDual ℝ V) (t : ℝ) :
    modeHamiltonian F x p t = p (F x t) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_09722.modeHamiltonian`. -/
@[simp, grind =]
theorem modeHamiltonian_apply (F : V → ℝ → V) (x : V) (p : StrongDual ℝ V) (t : ℝ) :
    modeHamiltonian F x p t = p (F x t) := rfl

/-- Costate solution predicate: `p : ℝ → StrongDual ℝ V` is absolutely continuous on `[0, T]`,
solves `p'(t) = -ODE.dualCompCLM (modeJacobian F_j (x t) t) (p t)` almost everywhere on `[0, T]`,
and satisfies `p_{Eᶜ}(T) = (∇C(x(T)))_{Eᶜ}` and `p_{Iᶜ}(0) = 0`. -/
def IsCostateSol {n : ℕ} (b : Module.Basis (Fin n) ℝ V) (F₀ F₁ : V → ℝ → V) (C : V → ℝ)
    (x : ℝ → V) (s T : ℝ) (I E : Finset (Fin n)) (p : ℝ → StrongDual ℝ V) : Prop :=
  AbsolutelyContinuousOnInterval p 0 T ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt p
        (-(ODE.dualCompCLM
          (if t < s then modeJacobian F₀ (x t) t else modeJacobian F₁ (x t) t)) (p t)) t) ∧
    dualCoordProj b Eᶜ (p T) = dualCoordProj b Eᶜ (fderiv ℝ C (x T)) ∧
    dualCoordProj b Iᶜ (p 0) = 0

/-- Defining conjunction for `Papers.arxiv_2307_09722.IsCostateSol`. -/
theorem isCostateSol_def {n : ℕ} (b : Module.Basis (Fin n) ℝ V) (F₀ F₁ : V → ℝ → V) (C : V → ℝ)
    (x : ℝ → V) (s T : ℝ) (I E : Finset (Fin n)) (p : ℝ → StrongDual ℝ V) :
    IsCostateSol b F₀ F₁ C x s T I E p =
      (AbsolutelyContinuousOnInterval p 0 T ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T),
          HasDerivAt p
            (-(ODE.dualCompCLM
              (if t < s then modeJacobian F₀ (x t) t else modeJacobian F₁ (x t) t))
              (p t)) t) ∧
        dualCoordProj b Eᶜ (p T) = dualCoordProj b Eᶜ (fderiv ℝ C (x T)) ∧
        dualCoordProj b Iᶜ (p 0) = 0) := rfl

/-- Equivalence characterization for `Papers.arxiv_2307_09722.IsCostateSol`. -/
@[simp, grind =]
theorem isCostateSol_iff {n : ℕ} (b : Module.Basis (Fin n) ℝ V) (F₀ F₁ : V → ℝ → V) (C : V → ℝ)
    (x : ℝ → V) (s T : ℝ) (I E : Finset (Fin n)) (p : ℝ → StrongDual ℝ V) :
    IsCostateSol b F₀ F₁ C x s T I E p ↔
      AbsolutelyContinuousOnInterval p 0 T ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T),
          HasDerivAt p
            (-(ODE.dualCompCLM
              (if t < s then modeJacobian F₀ (x t) t else modeJacobian F₁ (x t) t))
              (p t)) t) ∧
        dualCoordProj b Eᶜ (p T) = dualCoordProj b Eᶜ (fderiv ℝ C (x T)) ∧
        dualCoordProj b Iᶜ (p 0) = 0 :=
  Iff.rfl

private lemma isCostateSol_eq_fundamental {n : ℕ} (b : Module.Basis (Fin n) ℝ V)
    {F₀ F₁ : V → ℝ → V} {C : V → ℝ} {x : ℝ → V} {s T ρ : ℝ} {L : ℝ≥0}
    {I E : Finset (Fin n)} (hds : DynamicsSmoothness F₀ F₁ x s T ρ L)
    {q : ℝ → StrongDual ℝ V} (hq : IsCostateSol b F₀ F₁ C x s T I E q) :
    ∀ t ∈ Icc 0 T,
      q t = costateFundamentalOp F₀ F₁ x s T (Ioo_subset_Icc_self hds.hs_mem) t (q 0) := by
  let _ : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let hs := Ioo_subset_Icc_self hds.hs_mem
  let Φ := stateFundamentalOp F₀ F₁ x s T hs
  have hΦ_ac_ae : AbsolutelyContinuousOnInterval Φ 0 T ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T),
        HasDerivAt Φ
          (if t < s then (modeJacobian F₀ (x t) t).comp (Φ t)
            else (modeJacobian F₁ (x t) t).comp (Φ t)) t := by
    refine ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_of_piecewise hs
      (continuousOn_stateFundamentalOp hs hds) ?_ ?_
      (fun t ht ↦ stateFundamentalOp_hasDerivAt_left hs hds ht)
      (fun t ht ↦ stateFundamentalOp_hasDerivAt_right hs hds ht)
    · have hcont := continuousOn_modeJacobian₀ hds
      have hΦc := (continuousOn_stateFundamentalOp hs hds).mono (Icc_subset_Icc_right hs.2)
      exact (ContinuousLinearMap.compL ℝ V V V).continuous₂.comp_continuousOn (hcont.prodMk hΦc)
    · have hcont := continuousOn_modeJacobian₁ hds
      have hΦc := (continuousOn_stateFundamentalOp hs hds).mono (Icc_subset_Icc_left hs.1)
      exact (ContinuousLinearMap.compL ℝ V V V).continuous₂.comp_continuousOn (hcont.prodMk hΦc)
  let u : ℝ → StrongDual ℝ V := fun t ↦ (q t).comp (Φ t)
  have hu_ac : AbsolutelyContinuousOnInterval u 0 T := by
    let B : StrongDual ℝ V × (V →L[ℝ] V) → StrongDual ℝ V :=
      fun p ↦ ContinuousLinearMap.compL ℝ V V ℝ p.1 p.2
    have hB : ContDiff ℝ ⊤ B :=
      (ContinuousLinearMap.compL ℝ V V ℝ).isBoundedBilinearMap.contDiff
    exact (AbsolutelyContinuousOnInterval.prodMk hq.1 hΦ_ac_ae.1).comp_of_contDiffAt
      (fun _ _ ↦ hB.contDiffAt.of_le (by simp))
  have h0T : (0 : ℝ) ≤ T := hds.hs_mem.1.le.trans hds.hs_mem.2.le
  have hu_deriv : ∀ᵐ t, t ∈ uIcc 0 T → HasDerivAt u 0 t := by
    rw [uIcc_of_le h0T]
    have hq_d := (ae_restrict_iff' measurableSet_Icc).1 hq.2.1
    have hΦ_d := (ae_restrict_iff' measurableSet_Icc).1 hΦ_ac_ae.2
    have hnes : ∀ᵐ t : ℝ, t ≠ s := by simp [ae_iff, measure_singleton]
    filter_upwards [hq_d, hΦ_d, hnes] with t hqt hΦt hts ht
    have hqt' := hqt ht
    have hΦt' := hΦt ht
    refine (hqt'.clm_comp hΦt').congr_deriv ?_
    ext v
    by_cases hlt : t < s
    · simp [hlt, ODE.dualCompCLM_apply]
    · simp [hlt, ODE.dualCompCLM_apply]
  obtain ⟨c, hc⟩ := AbsolutelyContinuousOnInterval.const_of_ae_hasDerivAt_zero hu_ac hu_deriv
  have hc0 : q 0 = c := by
    have h0 := hc 0 (uIcc_of_le h0T ▸ left_mem_Icc.2 h0T)
    simpa [u, Φ, stateFundamentalOp_zero hs hds, ContinuousLinearMap.one_def] using h0
  intro t ht
  have hut := hc t (uIcc_of_le h0T ▸ ht)
  rw [← hc0] at hut
  calc q t = (q t).comp ((Φ t).comp (stateFundamentalInvOp F₀ F₁ x s T hs t)) := by
        rw [stateFundamentalOp_comp_inv hs hds t, ContinuousLinearMap.comp_id]
    _ = (u t).comp (stateFundamentalInvOp F₀ F₁ x s T hs t) := by
        rw [ContinuousLinearMap.comp_assoc]
    _ = (q 0).comp (stateFundamentalInvOp F₀ F₁ x s T hs t) := by
        rw [hut]
    _ = costateFundamentalOp F₀ F₁ x s T hs t (q 0) := rfl

/-- Existence and `[0, T]`-uniqueness of the costate trajectory `IsCostateSol` under
`DynamicsSmoothness` and invertibility of the dual coordinate block
`(dualCoordBlock b Eᶜ I (costateFundamentalOp F₀ F₁ x s T hs T)).IsInvertible`. -/
theorem existsUnique_isCostateSol
    {n : ℕ} (b : Module.Basis (Fin n) ℝ V)
    {F₀ F₁ : V → ℝ → V} {C : V → ℝ} {x : ℝ → V} {s T ρ : ℝ} {L : ℝ≥0}
    {I E : Finset (Fin n)}
    (hds : DynamicsSmoothness F₀ F₁ x s T ρ L)
    (hinv : (dualCoordBlock b Eᶜ I
      (costateFundamentalOp F₀ F₁ x s T (Ioo_subset_Icc_self hds.hs_mem) T)).IsInvertible) :
    ∃ p : ℝ → StrongDual ℝ V, IsCostateSol b F₀ F₁ C x s T I E p ∧
      ∀ q : ℝ → StrongDual ℝ V, IsCostateSol b F₀ F₁ C x s T I E q → EqOn q p (Icc 0 T) := by
  let _ : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let hs := Ioo_subset_Icc_self hds.hs_mem
  let Ψ := costateFundamentalOp F₀ F₁ x s T hs
  let B := dualCoordBlock b Eᶜ I (Ψ T)
  let p₀ : StrongDual ℝ V :=
    dualCoordIncl b I (B.inverse (dualCoordProj b Eᶜ (fderiv ℝ C (x T))))
  let p : ℝ → StrongDual ℝ V := fun t ↦ Ψ t p₀
  have hp_ac_ae : AbsolutelyContinuousOnInterval p 0 T ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T),
        HasDerivAt p
          (if t < s then -ODE.dualCompCLM (modeJacobian F₀ (x t) t) (p t)
            else -ODE.dualCompCLM (modeJacobian F₁ (x t) t) (p t)) t := by
    refine ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_of_piecewise hs
      ((continuousOn_costateFundamentalOp hs hds).clm_apply (continuousOn_const (c := p₀))) ?_ ?_
      (fun t ht ↦ costateFundamentalOp_hasDerivAt_left hs hds p₀ ht)
      (fun t ht ↦ costateFundamentalOp_hasDerivAt_right hs hds p₀ ht)
    · have hc₀ := continuousOn_modeJacobian₀ hds
      have hpc := ((continuousOn_costateFundamentalOp hs hds).clm_apply
        (continuousOn_const (c := p₀))).mono (Icc_subset_Icc_right hs.2)
      exact ((ODE.dualCompCLM : (V →L[ℝ] V) →L[ℝ]
        (StrongDual ℝ V →L[ℝ] StrongDual ℝ V)).continuous.comp_continuousOn hc₀
          |>.clm_apply hpc).neg
    · have hc₁ := continuousOn_modeJacobian₁ hds
      have hpc := ((continuousOn_costateFundamentalOp hs hds).clm_apply
        (continuousOn_const (c := p₀))).mono (Icc_subset_Icc_left hs.1)
      exact ((ODE.dualCompCLM : (V →L[ℝ] V) →L[ℝ]
        (StrongDual ℝ V →L[ℝ] StrongDual ℝ V)).continuous.comp_continuousOn hc₁
          |>.clm_apply hpc).neg
  have hp_sol : IsCostateSol b F₀ F₁ C x s T I E p := by
    refine ⟨hp_ac_ae.1, ?_, ?_, ?_⟩
    · filter_upwards [hp_ac_ae.2] with t ht
      refine ht.congr_deriv ?_
      by_cases hlt : t < s <;> simp [hlt]
    · change dualCoordProj b Eᶜ (Ψ T (dualCoordIncl b I
        (B.inverse (dualCoordProj b Eᶜ (fderiv ℝ C (x T)))))) = _
      change B (B.inverse (dualCoordProj b Eᶜ (fderiv ℝ C (x T)))) = _
      exact hinv.self_apply_inverse _
    · change dualCoordProj b Iᶜ (Ψ 0 p₀) = 0
      rw [show Ψ 0 = 1 from costateFundamentalOp_zero hs hds, one_apply_eq_self]
      exact dualCoordProj_dualCoordIncl_of_disjoint b disjoint_compl_left _
  refine ⟨p, hp_sol, fun q hq t ht ↦ ?_⟩
  rw [isCostateSol_eq_fundamental b hds hq t ht]
  have hq0_split : q 0 = dualCoordIncl b I (dualCoordProj b I (q 0)) := by
    have hadd := dualCoordIncl_dualCoordProj_add_compl b I (q 0)
    rw [hq.2.2.2, map_zero, add_zero] at hadd
    exact hadd.symm
  have hp0_split : p₀ = dualCoordIncl b I (dualCoordProj b I p₀) := by
    simp [p₀]
  have hB_eq : B (dualCoordProj b I (q 0)) = B (dualCoordProj b I p₀) := by
    calc B (dualCoordProj b I (q 0))
        = dualCoordProj b Eᶜ (Ψ T (dualCoordIncl b I (dualCoordProj b I (q 0)))) := rfl
      _ = dualCoordProj b Eᶜ (Ψ T (q 0)) := by rw [← hq0_split]
      _ = dualCoordProj b Eᶜ (q T) := by
          rw [← isCostateSol_eq_fundamental b hds hq T (right_mem_Icc.2 (hs.1.trans hs.2))]
      _ = dualCoordProj b Eᶜ (fderiv ℝ C (x T)) := hq.2.2.1
      _ = dualCoordProj b Eᶜ (p T) := hp_sol.2.2.1.symm
      _ = dualCoordProj b Eᶜ (Ψ T p₀) := rfl
      _ = dualCoordProj b Eᶜ (Ψ T (dualCoordIncl b I (dualCoordProj b I p₀))) := by
          nth_rw 1 [hp0_split]
      _ = B (dualCoordProj b I p₀) := rfl
  have hproj_eq : dualCoordProj b I (q 0) = dualCoordProj b I p₀ := hinv.injective hB_eq
  have hq0_eq : q 0 = p₀ := by rw [hq0_split, hproj_eq, ← hp0_split]
  rw [hq0_eq]

end NormedSwitchedBVP

end SwitchedBVP


/-! ### 4. Primal–Dual Block Invertibility Equivalence -/

section PrimalDualInvertibility

private lemma dualCoordSubspace_finrank_eq_card {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b : Module.Basis (Fin n) ℝ V) (S : Finset (Fin n)) :
    Module.finrank ℝ (dualCoordSubspace b S) = S.card := by
  let _ : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let db := dualBasis b
  let v : S → dualCoordSubspace b S := fun i ↦
    ⟨db i.1, fun j hj ↦ by
      have hij : i.1 ≠ j := fun h ↦ hj (h ▸ i.2)
      simp [db, dualBasis_apply, hij]⟩
  have hli : LinearIndependent ℝ v :=
    (db.linearIndependent.comp Subtype.val Subtype.coe_injective).of_comp
      (dualCoordSubspace b S).subtype
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    intro p _
    have hp : (p : StrongDual ℝ V) = ∑ i : S, (p : StrongDual ℝ V) (b i.1) • db i.1 := by
      have hsum := db.sum_repr (p : StrongDual ℝ V)
      have hsub : ∑ i ∈ S, db.repr (p : StrongDual ℝ V) i • db i =
          ∑ i : Fin n, db.repr (p : StrongDual ℝ V) i • db i :=
        Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by
          rw [dualBasis_repr, (mem_dualCoordSubspace_iff b S p).1 p.2 i hi, zero_smul]
      calc (p : StrongDual ℝ V) = ∑ i : Fin n, db.repr (p : StrongDual ℝ V) i • db i := hsum.symm
        _ = ∑ i ∈ S, db.repr (p : StrongDual ℝ V) i • db i := hsub.symm
        _ = ∑ i : S, db.repr (p : StrongDual ℝ V) i.1 • db i.1 :=
            (Finset.sum_coe_sort S fun i ↦ db.repr (p : StrongDual ℝ V) i • db i).symm
        _ = ∑ i : S, (p : StrongDual ℝ V) (b i.1) • db i.1 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [dualBasis_repr]
    have hp_sub : p = ∑ i : S, (p : StrongDual ℝ V) (b i.1) • v i := by
      ext x
      have hx := congrArg (fun q : StrongDual ℝ V ↦ q x) hp
      simpa [v] using hx
    rw [hp_sub]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp), Fintype.card_coe]

private lemma card_compl_eq_card_iff_card_eq_card_compl {n : ℕ} (I E : Finset (Fin n)) :
    Iᶜ.card = E.card ↔ I.card = Eᶜ.card := by
  have hI : I.card + Iᶜ.card = n := by simp [Fintype.card_fin]
  have hE : E.card + Eᶜ.card = n := by simp [Fintype.card_fin]
  omega

private lemma dualCoordIncl_dualCoordProj_add_compl_left {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b : Module.Basis (Fin n) ℝ V) (S : Finset (Fin n)) (p : StrongDual ℝ V) :
    dualCoordIncl b Sᶜ (dualCoordProj b Sᶜ p) + dualCoordIncl b S (dualCoordProj b S p) = p := by
  rw [add_comm]
  exact dualCoordIncl_dualCoordProj_add_compl b S p

/-- Equivalence between invertibility of the state fundamental coordinate block
`Φ_{EJ}(T) = coordBlock b E Iᶜ (stateFundamentalOp ... T)` and the dual costate block
`Ψ_{FI}(T) = dualCoordBlock b Eᶜ I (costateFundamentalOp ... T)`. -/
theorem isInvertible_coordBlock_state_iff_dualCoordBlock_costate
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b : Module.Basis (Fin n) ℝ V)
    {F₀ F₁ : V → ℝ → V} {x : ℝ → V} {s T ρ : ℝ} {L : ℝ≥0}
    {I E : Finset (Fin n)}
    (hds : DynamicsSmoothness F₀ F₁ x s T ρ L) :
    (coordBlock b E Iᶜ
      (stateFundamentalOp F₀ F₁ x s T (Ioo_subset_Icc_self hds.hs_mem) T)).IsInvertible ↔
    (dualCoordBlock b Eᶜ I
      (costateFundamentalOp F₀ F₁ x s T (Ioo_subset_Icc_self hds.hs_mem) T)).IsInvertible := by
  let _ : FiniteDimensional ℝ V := Module.Finite.of_basis b
  let _ : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let hs := Ioo_subset_Icc_self hds.hs_mem
  let Φ := stateFundamentalOp F₀ F₁ x s T hs T
  let Φ_inv := stateFundamentalInvOp F₀ F₁ x s T hs T
  let Ψ := costateFundamentalOp F₀ F₁ x s T hs T
  let A := coordBlock b E Iᶜ Φ
  let B := dualCoordBlock b Eᶜ I Ψ
  have hinv_Φ : Φ_inv.comp Φ = ContinuousLinearMap.id ℝ V :=
    stateFundamentalInv_comp_op hs hds T
  constructor
  · rintro ⟨eA, heA⟩
    have hcard_dim : Module.finrank ℝ (coordSubspace b Iᶜ) = Module.finrank ℝ (coordSubspace b E) :=
      eA.toLinearEquiv.finrank_eq
    rw [finrank_coordSubspace, finrank_coordSubspace] at hcard_dim
    have hcard_dual : Module.finrank ℝ (dualCoordSubspace b I) =
        Module.finrank ℝ (dualCoordSubspace b Eᶜ) := by
      rw [dualCoordSubspace_finrank_eq_card, dualCoordSubspace_finrank_eq_card]
      exact (card_compl_eq_card_iff_card_eq_card_compl I E).1 hcard_dim
    have hinj : Function.Injective (B : dualCoordSubspace b I →ₗ[ℝ] dualCoordSubspace b Eᶜ) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro p hp
      have hBp : B p = 0 := hp
      have hΨp_Ecompl : ∀ w ∈ coordSubspace b Eᶜ, Ψ (p : StrongDual ℝ V) w = 0 := by
        intro w hw
        have hw_split : Ψ (p : StrongDual ℝ V) =
            dualCoordIncl b Eᶜ (dualCoordProj b Eᶜ (Ψ (p : StrongDual ℝ V))) +
              dualCoordIncl b E (dualCoordProj b E (Ψ (p : StrongDual ℝ V))) :=
          (dualCoordIncl_dualCoordProj_add_compl_left b E (Ψ (p : StrongDual ℝ V))).symm
        have hproj0 : dualCoordProj b Eᶜ (Ψ (p : StrongDual ℝ V)) = 0 := hBp
        rw [hw_split, hproj0, map_zero, zero_add]
        exact dual_apply_eq_zero_of_disjoint b (dualCoordProj b E _).2 hw disjoint_compl_right
      have hΨp_E : ∀ y : coordSubspace b E,
          Ψ (p : StrongDual ℝ V) (coordIncl b E y) = 0 := by
        intro y
        let u := eA.symm y
        have hAu : A u = y := by
          have h1 := congrArg (fun f : coordSubspace b Iᶜ →L[ℝ] coordSubspace b E ↦ f u) heA
          exact h1.symm.trans (eA.apply_symm_apply y)
        have hΦu_split : Φ (coordIncl b Iᶜ u) =
            coordIncl b E y + coordIncl b Eᶜ (coordProj b Eᶜ (Φ (coordIncl b Iᶜ u))) := by
          have hadd := coordIncl_coordProj_add_compl b E (Φ (coordIncl b Iᶜ u))
          change coordIncl b E (A u) + _ = _ at hadd
          rw [hAu] at hadd
          exact hadd.symm
        have hLHS : Ψ (p : StrongDual ℝ V) (Φ (coordIncl b Iᶜ u)) = 0 := by
          change (p : StrongDual ℝ V) (Φ_inv (Φ (coordIncl b Iᶜ u))) = 0
          have hcomp : Φ_inv (Φ (coordIncl b Iᶜ u)) = coordIncl b Iᶜ u := by
            have := congrArg (fun f : V →L[ℝ] V ↦ f (coordIncl b Iᶜ u)) hinv_Φ
            simpa using this
          rw [hcomp]
          exact dual_apply_eq_zero_of_disjoint b p.2 u.2 disjoint_compl_right
        have hRHS : Ψ (p : StrongDual ℝ V) (Φ (coordIncl b Iᶜ u)) =
            Ψ (p : StrongDual ℝ V) (coordIncl b E y) := by
          rw [hΦu_split, map_add]
          have hz := hΨp_Ecompl (coordIncl b Eᶜ (coordProj b Eᶜ (Φ (coordIncl b Iᶜ u))))
            (coordProj b Eᶜ _).2
          rw [hz, add_zero]
        exact hRHS.symm.trans hLHS
      have hΨp_zero : Ψ (p : StrongDual ℝ V) = 0 := by
        ext v
        have hv := coordIncl_coordProj_add_compl b E v
        rw [← hv, map_add, hΨp_E]
        have hz := hΨp_Ecompl (coordIncl b Eᶜ (coordProj b Eᶜ v)) (coordProj b Eᶜ _).2
        rw [hz, add_zero, zero_apply]
      ext v
      have hcomp : Φ_inv (Φ v) = v := by
        have := congrArg (fun f : V →L[ℝ] V ↦ f v) hinv_Φ
        simpa using this
      calc (p : StrongDual ℝ V) v
          = (p : StrongDual ℝ V) (Φ_inv (Φ v)) := congrArg (p : StrongDual ℝ V) hcomp.symm
        _ = Ψ (p : StrongDual ℝ V) (Φ v) := rfl
        _ = 0 := by rw [hΨp_zero]; simp
    have hbij : Function.Bijective (B : dualCoordSubspace b I →ₗ[ℝ] dualCoordSubspace b Eᶜ) :=
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hcard_dual).1 hinj⟩
    let eB : dualCoordSubspace b I ≃L[ℝ] dualCoordSubspace b Eᶜ :=
      (LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv
    exact ⟨eB, by ext p v; rfl⟩
  · rintro ⟨eB, heB⟩
    have hcard_dual : Module.finrank ℝ (dualCoordSubspace b I) =
        Module.finrank ℝ (dualCoordSubspace b Eᶜ) :=
      eB.toLinearEquiv.finrank_eq
    rw [dualCoordSubspace_finrank_eq_card, dualCoordSubspace_finrank_eq_card] at hcard_dual
    have hcard_dim :
        Module.finrank ℝ (coordSubspace b Iᶜ) = Module.finrank ℝ (coordSubspace b E) := by
      rw [finrank_coordSubspace, finrank_coordSubspace]
      exact (card_compl_eq_card_iff_card_eq_card_compl I E).2 hcard_dual
    have hinj : Function.Injective (A : coordSubspace b Iᶜ →ₗ[ℝ] coordSubspace b E) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro u hu
      have hAu : A u = 0 := hu
      have hΦu_Ecompl : Φ (coordIncl b Iᶜ u) ∈ coordSubspace b Eᶜ := by
        have hadd := (coordIncl_coordProj_add_compl b E (Φ (coordIncl b Iᶜ u))).symm
        have hproj0 : coordProj b E (Φ (coordIncl b Iᶜ u)) = 0 := hAu
        rw [hproj0, map_zero, zero_add] at hadd
        rw [hadd]
        exact (coordProj b Eᶜ _).2
      have hpair_F : ∀ q : dualCoordSubspace b Eᶜ,
          (q : StrongDual ℝ V) (Φ (coordIncl b Iᶜ u)) = 0 := by
        intro q
        let p := eB.symm q
        have hBp : B p = q := by
          have h1 := congrArg (fun f : dualCoordSubspace b I →L[ℝ] dualCoordSubspace b Eᶜ ↦ f p) heB
          exact h1.symm.trans (eB.apply_symm_apply q)
        have hΨp_split : Ψ (p : StrongDual ℝ V) =
            dualCoordIncl b Eᶜ q +
              dualCoordIncl b E (dualCoordProj b E (Ψ (p : StrongDual ℝ V))) := by
          have hadd :=
            (dualCoordIncl_dualCoordProj_add_compl_left b E (Ψ (p : StrongDual ℝ V))).symm
          have hBp' : dualCoordProj b Eᶜ (Ψ (p : StrongDual ℝ V)) = q := hBp
          rw [hBp'] at hadd
          exact hadd
        have hLHS : Ψ (p : StrongDual ℝ V) (Φ (coordIncl b Iᶜ u)) = 0 := by
          change (p : StrongDual ℝ V) (Φ_inv (Φ (coordIncl b Iᶜ u))) = 0
          have hcomp : Φ_inv (Φ (coordIncl b Iᶜ u)) = coordIncl b Iᶜ u := by
            have := congrArg (fun f : V →L[ℝ] V ↦ f (coordIncl b Iᶜ u)) hinv_Φ
            simpa using this
          rw [hcomp]
          exact dual_apply_eq_zero_of_disjoint b p.2 u.2 disjoint_compl_right
        have hRHS : Ψ (p : StrongDual ℝ V) (Φ (coordIncl b Iᶜ u)) =
            (q : StrongDual ℝ V) (Φ (coordIncl b Iᶜ u)) := by
          rw [hΨp_split, add_apply, dualCoordIncl_apply, dualCoordIncl_apply]
          rw [@dual_apply_eq_zero_of_disjoint _ _ _ _ b E Eᶜ _ _
            (dualCoordProj b E _).2 hΦu_Ecompl disjoint_compl_right, add_zero]
        exact hRHS.symm.trans hLHS
      have hΦu_zero : Φ (coordIncl b Iᶜ u) = 0 := by
        apply b.repr.injective
        ext i
        rw [map_zero, Finsupp.zero_apply]
        by_cases hi : i ∈ Eᶜ
        · let qi : dualCoordSubspace b Eᶜ :=
            ⟨dualBasis b i, fun j hj ↦ by
              have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
              simp [dualBasis_apply, hij]⟩
          have h0 := hpair_F qi
          have hqi_eq : ∑ j, b.repr (Φ (coordIncl b Iᶜ u)) j * dualBasis b i (b j) =
              b.repr (Φ (coordIncl b Iᶜ u)) i := by
            simp [dualBasis_apply]
          change (dualBasis b i) (Φ (coordIncl b Iᶜ u)) = 0 at h0
          rw [dual_apply_eq_sum b (dualBasis b i) (Φ (coordIncl b Iᶜ u)), hqi_eq] at h0
          exact h0
        · exact (mem_coordSubspace_iff b Eᶜ (Φ (coordIncl b Iᶜ u))).1 hΦu_Ecompl i hi
      have hu_coe : (u : V) = 0 := by
        have hcomp : Φ_inv (Φ (coordIncl b Iᶜ u)) = coordIncl b Iᶜ u := by
          have := congrArg (fun f : V →L[ℝ] V ↦ f (coordIncl b Iᶜ u)) hinv_Φ
          simpa using this
        rw [← coordIncl_apply b Iᶜ u, ← hcomp, hΦu_zero, map_zero]
      exact Subtype.ext hu_coe
    have hbij : Function.Bijective (A : coordSubspace b Iᶜ →ₗ[ℝ] coordSubspace b E) :=
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hcard_dim).1 hinj⟩
    let eA : coordSubspace b Iᶜ ≃L[ℝ] coordSubspace b E :=
      (LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv
    exact ⟨eA, by ext u; rfl⟩

end PrimalDualInvertibility

end Papers.arxiv_2307_09722
