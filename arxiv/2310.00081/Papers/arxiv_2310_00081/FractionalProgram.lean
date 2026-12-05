module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Welington de Oliveira, Valentina Sessa,
   David Sossa, "Computing critical angles between two convex cones", arXiv:2310.00081,
   https://arxiv.org/abs/2310.00081v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00081.LiscCones
public import Papers.arxiv_2310_00081.Stationarity

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Spherical and Fractional LISC Formulations for Critical Angles

This module formalizes Section 4 (`Critical angles between LISC cones`) of Welington de Oliveira,
Valentina Sessa, and David Sossa, *"Computing critical angles between two convex cones"*
(`arXiv:2310.00081v1`), in Lean with standard Lean axioms:

1. **Spherical LISC formulation**: `maxpolObj`, `normMapSubOne`, `IsMaxpolFeasible`,
   `maxpolFeasibleSet`, `IsMaxpolSolution`, `HasMaxpolMultipliers`, and `IsMaxpolStationary`,
   together with Fréchet gradients of `x ↦ ⟪G x, H y⟫_ℝ`, `y ↦ ⟪G x, H y⟫_ℝ`, and `x ↦ ‖G x‖ - 1`,
   Lagrange multiplier identification (`stationaryMultipliers_maxpol_eq`), complementarity
   stationarity characterization (`isMaxpolStationary_iff`), and the full correspondence with
   critical and antipodal pairs of `(P, Q)` (`Proposition 3`).
2. **Fractional LISC formulation over spectraplexes**: `fracObj`, `innerOneSubOne`,
   `IsMaxfracFeasible`, `maxfracFeasibleSet`, `IsMaxfracSolution`, `HasMaxfracMultipliers`, and
   `IsMaxfracStationary`, componentwise and joint `WithLp 2 (X × Y)` Fréchet derivatives, vanishing
   Lagrange multipliers (`stationaryMultipliers_maxfrac_eq`), complementarity characterization
   (`isMaxfracStationary_iff`), bidirectional equivalence with the spherical LISC program
   (`IsMaxpolStationary.to_maxfrac`, `IsMaxfracStationary.to_maxpol`, and solution counterparts),
   the cosine infimum identity `cos_maxAngle_eq_sInf_fracObj`, global solution existence, and the
   direct equivalence with critical and antipodal pairs of `(P, Q)`.

## Main declarations

- `Papers.arxiv_2310_00081.maxpolObj`, `Papers.arxiv_2310_00081.normMapSubOne`,
  `Papers.arxiv_2310_00081.IsMaxpolFeasible`, `Papers.arxiv_2310_00081.maxpolFeasibleSet`,
  `Papers.arxiv_2310_00081.IsMaxpolSolution`,
  `Papers.arxiv_2310_00081.HasMaxpolMultipliers`,
  `Papers.arxiv_2310_00081.IsMaxpolStationary`,
  `Papers.arxiv_2310_00081.stationaryMultipliers_maxpol_eq`,
  `Papers.arxiv_2310_00081.isMaxpolStationary_iff`,
  `Papers.arxiv_2310_00081.image_maxpolFeasibleSet_eq_unitSliceProd`,
  `Papers.arxiv_2310_00081.IsMaxpolStationary.isCriticalPair`,
  `Papers.arxiv_2310_00081.IsMaxpolSolution.isAntipodalPair`,
  `Papers.arxiv_2310_00081.exists_isMaxpolStationary_of_isCriticalPair`,
  `Papers.arxiv_2310_00081.exists_isMaxpolSolution_of_isAntipodalPair`.
- `Papers.arxiv_2310_00081.fracObj`, `Papers.arxiv_2310_00081.innerOneSubOne`,
  `Papers.arxiv_2310_00081.IsMaxfracFeasible`, `Papers.arxiv_2310_00081.maxfracFeasibleSet`,
  `Papers.arxiv_2310_00081.IsMaxfracSolution`,
  `Papers.arxiv_2310_00081.HasMaxfracMultipliers`,
  `Papers.arxiv_2310_00081.IsMaxfracStationary`,
  `Papers.arxiv_2310_00081.hasFDerivAt_fracObj_prodLp`,
  `Papers.arxiv_2310_00081.stationaryMultipliers_maxfrac_eq`,
  `Papers.arxiv_2310_00081.isMaxfracStationary_iff`,
  `Papers.arxiv_2310_00081.IsMaxpolStationary.to_maxfrac`,
  `Papers.arxiv_2310_00081.IsMaxfracStationary.to_maxpol`,
  `Papers.arxiv_2310_00081.cos_maxAngle_eq_sInf_fracObj`,
  `Papers.arxiv_2310_00081.exists_isMaxfracSolution`,
  `Papers.arxiv_2310_00081.IsMaxfracStationary.isCriticalPair`,
  `Papers.arxiv_2310_00081.IsMaxfracSolution.isAntipodalPair`.

## Source correspondence

`main.tex`, Section 4 (, lines 611–764):
- Spherical LISC model `\eqref{maxpol}`: `maxpolObj`, `normMapSubOne`, `IsMaxpolFeasible`,
  `maxpolFeasibleSet`, `IsMaxpolSolution`, `HasMaxpolMultipliers`, `IsMaxpolStationary`.
- Lemma 3 (`\eqref{stat1}`): `hasGradientAt_maxpolObj_left`, `hasGradientAt_maxpolObj_right`,
  `hasGradientAt_normMapSubOne`, `stationaryMultipliers_maxpol_eq`, `isMaxpolStationary_iff`.
- Proposition 3 (, `\eqref{feaseq}`):
  `image_maxpolFeasibleSet_eq_unitSliceProd`, `IsMaxpolStationary.isCriticalPair`,
  `IsMaxpolSolution.isAntipodalPair`, `exists_isMaxpolStationary_of_isCriticalPair`,
  `exists_isMaxpolSolution_of_isAntipodalPair`.
- Fractional program `\eqref{maxfrac}` and gradients `\eqref{gradphi}`: `fracObj`,
  `innerOneSubOne`, `IsMaxfracFeasible`, `maxfracFeasibleSet`, `IsMaxfracSolution`,
  `HasMaxfracMultipliers`, `IsMaxfracStationary`, `hasGradientAt_fracObj_left`,
  `hasGradientAt_fracObj_right`, `hasFDerivAt_fracObj_prodLp`.
- Lemma 4 (`\eqref{stat2}`): `stationaryMultipliers_maxfrac_eq`, `isMaxfracStationary_iff`.
- Theorem 2 & cosine identity `\eqref{maxfrac}`:
  `IsMaxpolStationary.to_maxfrac`, `IsMaxpolSolution.to_maxfrac`,
  `IsMaxfracStationary.to_maxpol`, `IsMaxfracSolution.to_maxpol`,
  `cos_maxAngle_eq_sInf_fracObj`, `exists_isMaxfracSolution`.
- Corollary 2: `IsMaxfracStationary.isCriticalPair`,
  `IsMaxfracSolution.isAntipodalPair`, `exists_isMaxfracStationary_of_isCriticalPair`,
  `exists_isMaxfracSolution_of_isAntipodalPair`.

## Formalization Notes

None.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace Papers.arxiv_2310_00081

/-! ### 1. Spherical LISC Program `\eqref{maxpol}`, Lemma 3 (`\eqref{stat1}`), and Proposition 3 -/

section MaxpolLinearDefs

variable {X Y V : Type*}

/-- Objective function `(x, y) ↦ ⟪G x, H y⟫_ℝ` of the spherical LISC program. -/
def maxpolObj [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (x : X) (y : Y) : ℝ :=
  ⟪G x, H y⟫_ℝ

/-- Definitional unfolding of `maxpolObj`. -/
theorem maxpolObj_def [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (x : X) (y : Y) :
    maxpolObj G H x y = ⟪G x, H y⟫_ℝ := rfl

/-- Characterization of `maxpolObj`. -/
@[simp, grind =]
theorem maxpolObj_apply [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (x : X) (y : Y) :
    maxpolObj G H x y = ⟪G x, H y⟫_ℝ := rfl

/-- Spherical constraint map `x ↦ ‖G x‖ - 1` for a linear operator `G : X →ₗ[ℝ] V`. -/
def normMapSubOne [AddCommMonoid X] [Module ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (G : X →ₗ[ℝ] V) (x : X) : ℝ :=
  ‖G x‖ - 1

/-- Definitional unfolding of `normMapSubOne`. -/
theorem normMapSubOne_def [AddCommMonoid X] [Module ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (G : X →ₗ[ℝ] V) (x : X) :
    normMapSubOne G x = ‖G x‖ - 1 := rfl

/-- Characterization of `normMapSubOne`. -/
@[simp, grind =]
theorem normMapSubOne_apply [AddCommMonoid X] [Module ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (G : X →ₗ[ℝ] V) (x : X) :
    normMapSubOne G x = ‖G x‖ - 1 := rfl

end MaxpolLinearDefs

section MaxpolModel

variable {X Y V : Type*}
  [CommJordan.EuclideanJordanAlgebra X] [FiniteDimensional ℝ X]
  [CommJordan.EuclideanJordanAlgebra Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Feasibility predicate for the spherical LISC program, instantiated from `IsModelFeasible`. -/
def IsMaxpolFeasible (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (x : X) (y : Y) : Prop :=
  IsModelFeasible (symmetricCone X) (symmetricCone Y)
    (normMapSubOne G) (normMapSubOne H) x y

/-- Definitional unfolding of `IsMaxpolFeasible` in terms of `IsModelFeasible`. -/
theorem isMaxpolFeasible_def (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (x : X) (y : Y) :
    IsMaxpolFeasible G H x y =
      IsModelFeasible (symmetricCone X) (symmetricCone Y)
        (normMapSubOne G) (normMapSubOne H) x y := rfl

/-- Characterization of `IsMaxpolFeasible G H x y`. -/
@[simp, grind =]
theorem isMaxpolFeasible_iff {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {x : X} {y : Y} :
    IsMaxpolFeasible G H x y ↔
      x ∈ symmetricCone X ∧ ‖G x‖ = 1 ∧ y ∈ symmetricCone Y ∧ ‖H y‖ = 1 := by
  rw [isMaxpolFeasible_def, isModelFeasible_iff, normMapSubOne_apply, normMapSubOne_apply,
    sub_eq_zero, sub_eq_zero]

/-- Feasible set of the spherical LISC program, instantiated from `modelFeasibleSet`. -/
noncomputable def maxpolFeasibleSet (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) : Set (X × Y) :=
  modelFeasibleSet (symmetricCone X) (symmetricCone Y)
    (normMapSubOne G) (normMapSubOne H)

/-- Definitional unfolding of `maxpolFeasibleSet` in terms of `modelFeasibleSet`. -/
theorem maxpolFeasibleSet_def (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) :
    maxpolFeasibleSet G H =
      modelFeasibleSet (symmetricCone X) (symmetricCone Y)
        (normMapSubOne G) (normMapSubOne H) := rfl

/-- Membership characterization for `maxpolFeasibleSet G H`. -/
@[simp, grind =]
theorem mem_maxpolFeasibleSet_iff {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {p : X × Y} :
    p ∈ maxpolFeasibleSet G H ↔
      p.1 ∈ symmetricCone X ∧ ‖G p.1‖ = 1 ∧ p.2 ∈ symmetricCone Y ∧ ‖H p.2‖ = 1 := by
  rw [maxpolFeasibleSet_def, mem_modelFeasibleSet_iff, isModelFeasible_iff, normMapSubOne_apply,
    normMapSubOne_apply, sub_eq_zero, sub_eq_zero]

/-- Global optimality predicate for the spherical LISC program, instantiated from
`IsModelSolution`. -/
def IsMaxpolSolution (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (x : X) (y : Y) : Prop :=
  IsModelSolution (symmetricCone X) (symmetricCone Y)
    (maxpolObj G H) (normMapSubOne G) (normMapSubOne H) x y

/-- Definitional unfolding of `IsMaxpolSolution` in terms of `IsModelSolution`. -/
theorem isMaxpolSolution_def (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (x : X) (y : Y) :
    IsMaxpolSolution G H x y =
      IsModelSolution (symmetricCone X) (symmetricCone Y)
        (maxpolObj G H) (normMapSubOne G) (normMapSubOne H) x y := rfl

/-- Characterization of `IsMaxpolSolution G H x y`. -/
@[simp, grind =]
theorem isMaxpolSolution_iff {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {x : X} {y : Y} :
    IsMaxpolSolution G H x y ↔
      IsMaxpolFeasible G H x y ∧
        IsMinOn (fun p : X × Y ↦ maxpolObj G H p.1 p.2) (maxpolFeasibleSet G H) (x, y) := Iff.rfl

/-- Stationary multiplier predicate for the spherical LISC program, instantiated from
`HasStationaryMultipliers`. -/
def HasMaxpolMultipliers (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V)
    (x : X) (y : Y) (γ₁ γ₂ : ℝ) : Prop :=
  HasStationaryMultipliers (symmetricCone X) (symmetricCone Y)
    (maxpolObj G H) (normMapSubOne G) (normMapSubOne H) x y γ₁ γ₂

/-- Definitional unfolding of `HasMaxpolMultipliers` in terms of `HasStationaryMultipliers`. -/
theorem hasMaxpolMultipliers_def (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V)
    (x : X) (y : Y) (γ₁ γ₂ : ℝ) :
    HasMaxpolMultipliers G H x y γ₁ γ₂ =
      HasStationaryMultipliers (symmetricCone X) (symmetricCone Y)
        (maxpolObj G H) (normMapSubOne G) (normMapSubOne H) x y γ₁ γ₂ := rfl

/-- Complementarity stationarity predicate for the spherical LISC program, instantiated from
`IsStationaryPoint`. -/
def IsMaxpolStationary (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (x : X) (y : Y) : Prop :=
  IsStationaryPoint (symmetricCone X) (symmetricCone Y)
    (maxpolObj G H) (normMapSubOne G) (normMapSubOne H) x y

/-- Definitional unfolding of `IsMaxpolStationary` in terms of `IsStationaryPoint`. -/
theorem isMaxpolStationary_def (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (x : X) (y : Y) :
    IsMaxpolStationary G H x y =
      IsStationaryPoint (symmetricCone X) (symmetricCone Y)
        (maxpolObj G H) (normMapSubOne G) (normMapSubOne H) x y := rfl

/-- Characterization of `IsMaxpolStationary G H x y` via existence of stationary multipliers. -/
theorem isMaxpolStationary_iff_exists {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {x : X} {y : Y} :
    IsMaxpolStationary G H x y ↔ ∃ γ₁ γ₂ : ℝ, HasMaxpolMultipliers G H x y γ₁ γ₂ := Iff.rfl

end MaxpolModel

section MaxpolGradients

/-- For fixed `y : Y`, `x' ↦ ⟪G x', H y⟫_ℝ` has Fréchet gradient `G.adjoint (H y)` at `x`. -/
theorem hasGradientAt_maxpolObj_left {X Y V : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommMonoid Y] [Module ℝ Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (y : Y) (x : X) :
    HasGradientAt (fun x' : X ↦ ⟪G x', H y⟫_ℝ) (G.adjoint (H y)) x := by
  have := FiniteDimensional.completeSpace ℝ X
  rw [hasGradientAt_iff_hasFDerivAt]
  have heq : (fun x' : X ↦ ⟪G x', H y⟫_ℝ) =
      ⇑(InnerProductSpace.toDual ℝ X (G.adjoint (H y))) := by
    ext x'
    simp only [InnerProductSpace.toDual_apply_apply, LinearMap.adjoint_inner_left,
      real_inner_comm]
  rw [heq]
  exact (InnerProductSpace.toDual ℝ X (G.adjoint (H y))).hasFDerivAt

/-- Gradient formula `gradient (fun x' ↦ ⟪G x', H y⟫_ℝ) x = G.adjoint (H y)`. -/
theorem gradient_maxpolObj_left {X Y V : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [AddCommMonoid Y] [Module ℝ Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (y : Y) (x : X) :
    gradient (fun x' : X ↦ ⟪G x', H y⟫_ℝ) x = G.adjoint (H y) :=
  (hasGradientAt_maxpolObj_left G H y x).gradient

/-- For fixed `x : X`, `y' ↦ ⟪G x, H y'⟫_ℝ` has Fréchet gradient `H.adjoint (G x)` at `y`. -/
theorem hasGradientAt_maxpolObj_right {X Y V : Type*}
    [AddCommMonoid X] [Module ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (x : X) (y : Y) :
    HasGradientAt (fun y' : Y ↦ ⟪G x, H y'⟫_ℝ) (H.adjoint (G x)) y := by
  have := FiniteDimensional.completeSpace ℝ Y
  rw [hasGradientAt_iff_hasFDerivAt]
  have heq : (fun y' : Y ↦ ⟪G x, H y'⟫_ℝ) =
      ⇑(InnerProductSpace.toDual ℝ Y (H.adjoint (G x))) := by
    ext y'
    simp only [InnerProductSpace.toDual_apply_apply, LinearMap.adjoint_inner_left]
  rw [heq]
  exact (InnerProductSpace.toDual ℝ Y (H.adjoint (G x))).hasFDerivAt

/-- Gradient formula `gradient (fun y' ↦ ⟪G x, H y'⟫_ℝ) y = H.adjoint (G x)`. -/
theorem gradient_maxpolObj_right {X Y V : Type*}
    [AddCommMonoid X] [Module ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (x : X) (y : Y) :
    gradient (fun y' : Y ↦ ⟪G x, H y'⟫_ℝ) y = H.adjoint (G x) :=
  (hasGradientAt_maxpolObj_right G H x y).gradient

/-- Whenever `G x ≠ 0`, `z ↦ ‖G z‖ - 1` has Fréchet gradient `‖G x‖⁻¹ • G.adjoint (G x)` at `x`. -/
theorem hasGradientAt_normMapSubOne {X V : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (G : X →ₗ[ℝ] V) {x : X} (hx : G x ≠ 0) :
    HasGradientAt (normMapSubOne G) (‖G x‖⁻¹ • G.adjoint (G x)) x := by
  have := FiniteDimensional.completeSpace ℝ X
  have := FiniteDimensional.completeSpace ℝ V
  have hcomp := (hasGradientAt_norm_sub_one hx).hasFDerivAt.comp x
    G.toContinuousLinearMap.hasFDerivAt
  have hderiv :
      InnerProductSpace.toDual ℝ X (‖G x‖⁻¹ • G.adjoint (G x)) =
        (InnerProductSpace.toDual ℝ V (‖G x‖⁻¹ • G x)).comp G.toContinuousLinearMap := by
    ext w
    simp only [InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
      LinearMap.adjoint_inner_left, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap']
  rw [hasGradientAt_iff_hasFDerivAt, hderiv]
  exact hcomp

/-- Gradient formula `gradient (normMapSubOne G) x = ‖G x‖⁻¹ • G.adjoint (G x)` when `G x ≠ 0`. -/
theorem gradient_normMapSubOne {X V : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (G : X →ₗ[ℝ] V) {x : X} (hx : G x ≠ 0) :
    gradient (normMapSubOne G) x = ‖G x‖⁻¹ • G.adjoint (G x) :=
  (hasGradientAt_normMapSubOne G hx).gradient

end MaxpolGradients

section MaxpolLemma3AndProp3

variable {X Y V : Type*}
  [CommJordan.EuclideanJordanAlgebra X] [FiniteDimensional ℝ X]
  [CommJordan.EuclideanJordanAlgebra Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Identification of the Lagrange multipliers for the spherical LISC program (`Lemma 3`):
any stationary multipliers `γ₁, γ₂` at `(xBar, yBar)` satisfy `γ₁ = -⟪G xBar, H yBar⟫_ℝ` and
`γ₂ = -⟪G xBar, H yBar⟫_ℝ`. -/
theorem stationaryMultipliers_maxpol_eq {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V}
    {xBar : X} {yBar : Y} {γ₁ γ₂ : ℝ} (h : HasMaxpolMultipliers G H xBar yBar γ₁ γ₂) :
    γ₁ = -⟪G xBar, H yBar⟫_ℝ ∧ γ₂ = -⟪G xBar, H yBar⟫_ℝ := by
  rcases h with ⟨_, _, horth_x, _, _, horth_y, hφ₁, hφ₂⟩
  have hnx : ‖G xBar‖ = 1 := sub_eq_zero.mp hφ₁
  have hny : ‖H yBar‖ = 1 := sub_eq_zero.mp hφ₂
  have hGx0 : G xBar ≠ 0 := fun h0 ↦ by simp [h0] at hnx
  have hHy0 : H yBar ≠ 0 := fun h0 ↦ by simp [h0] at hny
  change ⟪xBar, gradient (fun x' ↦ ⟪G x', H yBar⟫_ℝ) xBar +
      γ₁ • gradient (normMapSubOne G) xBar⟫_ℝ = 0 at horth_x
  change ⟪yBar, gradient (fun y' ↦ ⟪G xBar, H y'⟫_ℝ) yBar +
      γ₂ • gradient (normMapSubOne H) yBar⟫_ℝ = 0 at horth_y
  rw [gradient_maxpolObj_left, gradient_normMapSubOne G hGx0, hnx, inv_one, one_smul,
    inner_add_right, inner_smul_right, LinearMap.adjoint_inner_right,
    LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq, hnx, one_pow, mul_one] at horth_x
  rw [gradient_maxpolObj_right, gradient_normMapSubOne H hHy0, hny, inv_one, one_smul,
    inner_add_right, inner_smul_right, LinearMap.adjoint_inner_right,
    LinearMap.adjoint_inner_right, real_inner_comm (G xBar) (H yBar),
    real_inner_self_eq_norm_sq, hny, one_pow, mul_one] at horth_y
  exact ⟨by linarith, by linarith⟩

/-- Multiplier-level characterization of `HasMaxpolMultipliers` matching `\eqref{stat1}`. -/
theorem hasMaxpolMultipliers_iff {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V}
    {xBar : X} {yBar : Y} {γ₁ γ₂ : ℝ} :
    HasMaxpolMultipliers G H xBar yBar γ₁ γ₂ ↔
      xBar ∈ symmetricCone X ∧
        G.adjoint (H yBar) - ⟪G xBar, H yBar⟫_ℝ • G.adjoint (G xBar) ∈ symmetricCone X ∧
        ⟪xBar, G.adjoint (H yBar) - ⟪G xBar, H yBar⟫_ℝ • G.adjoint (G xBar)⟫_ℝ = 0 ∧
        yBar ∈ symmetricCone Y ∧
        H.adjoint (G xBar) - ⟪G xBar, H yBar⟫_ℝ • H.adjoint (H yBar) ∈ symmetricCone Y ∧
        ⟪yBar, H.adjoint (G xBar) - ⟪G xBar, H yBar⟫_ℝ • H.adjoint (H yBar)⟫_ℝ = 0 ∧
        ‖G xBar‖ = 1 ∧ ‖H yBar‖ = 1 ∧
        γ₁ = -⟪G xBar, H yBar⟫_ℝ ∧ γ₂ = -⟪G xBar, H yBar⟫_ℝ := by
  constructor
  · intro h
    obtain ⟨rfl, rfl⟩ := stationaryMultipliers_maxpol_eq h
    rcases h with ⟨hx, hdX, horth_x, hy, hdY, horth_y, hφ₁, hφ₂⟩
    have hnx : ‖G xBar‖ = 1 := sub_eq_zero.mp hφ₁
    have hny : ‖H yBar‖ = 1 := sub_eq_zero.mp hφ₂
    have hGx0 : G xBar ≠ 0 := fun h0 ↦ by simp [h0] at hnx
    have hHy0 : H yBar ≠ 0 := fun h0 ↦ by simp [h0] at hny
    change gradient (fun x' ↦ ⟪G x', H yBar⟫_ℝ) xBar +
        (-⟪G xBar, H yBar⟫_ℝ) • gradient (normMapSubOne G) xBar ∈
      ProperCone.innerDual (symmetricCone X : Set X) at hdX
    change ⟪xBar, gradient (fun x' ↦ ⟪G x', H yBar⟫_ℝ) xBar +
        (-⟪G xBar, H yBar⟫_ℝ) • gradient (normMapSubOne G) xBar⟫_ℝ = 0 at horth_x
    change gradient (fun y' ↦ ⟪G xBar, H y'⟫_ℝ) yBar +
        (-⟪G xBar, H yBar⟫_ℝ) • gradient (normMapSubOne H) yBar ∈
      ProperCone.innerDual (symmetricCone Y : Set Y) at hdY
    change ⟪yBar, gradient (fun y' ↦ ⟪G xBar, H y'⟫_ℝ) yBar +
        (-⟪G xBar, H yBar⟫_ℝ) • gradient (normMapSubOne H) yBar⟫_ℝ = 0 at horth_y
    rw [gradient_maxpolObj_left, gradient_normMapSubOne G hGx0, hnx, inv_one, one_smul,
      neg_smul, ← sub_eq_add_neg, innerDual_symmetricCone] at hdX
    rw [gradient_maxpolObj_left, gradient_normMapSubOne G hGx0, hnx, inv_one, one_smul,
      neg_smul, ← sub_eq_add_neg] at horth_x
    rw [gradient_maxpolObj_right, gradient_normMapSubOne H hHy0, hny, inv_one, one_smul,
      neg_smul, ← sub_eq_add_neg, innerDual_symmetricCone] at hdY
    rw [gradient_maxpolObj_right, gradient_normMapSubOne H hHy0, hny, inv_one, one_smul,
      neg_smul, ← sub_eq_add_neg] at horth_y
    exact ⟨hx, hdX, horth_x, hy, hdY, horth_y, hnx, hny, rfl, rfl⟩
  · rintro ⟨hx, hdX, horth_x, hy, hdY, horth_y, hnx, hny, rfl, rfl⟩
    have hGx0 : G xBar ≠ 0 := fun h0 ↦ by simp [h0] at hnx
    have hHy0 : H yBar ≠ 0 := fun h0 ↦ by simp [h0] at hny
    refine ⟨hx, ?_, ?_, hy, ?_, ?_, sub_eq_zero.mpr hnx, sub_eq_zero.mpr hny⟩
    · change gradient (fun x' ↦ ⟪G x', H yBar⟫_ℝ) xBar +
          (-⟪G xBar, H yBar⟫_ℝ) • gradient (normMapSubOne G) xBar ∈
        ProperCone.innerDual (symmetricCone X : Set X)
      rwa [gradient_maxpolObj_left, gradient_normMapSubOne G hGx0, hnx, inv_one, one_smul,
        neg_smul, ← sub_eq_add_neg, innerDual_symmetricCone]
    · change ⟪xBar, gradient (fun x' ↦ ⟪G x', H yBar⟫_ℝ) xBar +
          (-⟪G xBar, H yBar⟫_ℝ) • gradient (normMapSubOne G) xBar⟫_ℝ = 0
      rwa [gradient_maxpolObj_left, gradient_normMapSubOne G hGx0, hnx, inv_one, one_smul,
        neg_smul, ← sub_eq_add_neg]
    · change gradient (fun y' ↦ ⟪G xBar, H y'⟫_ℝ) yBar +
          (-⟪G xBar, H yBar⟫_ℝ) • gradient (normMapSubOne H) yBar ∈
        ProperCone.innerDual (symmetricCone Y : Set Y)
      rwa [gradient_maxpolObj_right, gradient_normMapSubOne H hHy0, hny, inv_one, one_smul,
        neg_smul, ← sub_eq_add_neg, innerDual_symmetricCone]
    · change ⟪yBar, gradient (fun y' ↦ ⟪G xBar, H y'⟫_ℝ) yBar +
          (-⟪G xBar, H yBar⟫_ℝ) • gradient (normMapSubOne H) yBar⟫_ℝ = 0
      rwa [gradient_maxpolObj_right, gradient_normMapSubOne H hHy0, hny, inv_one, one_smul,
        neg_smul, ← sub_eq_add_neg]

/-- Characterization of stationarity for the spherical LISC program (`Lemma 3`, `\eqref{stat1}`). -/
@[simp, grind =]
theorem isMaxpolStationary_iff {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {xBar : X} {yBar : Y} :
    IsMaxpolStationary G H xBar yBar ↔
      xBar ∈ symmetricCone X ∧
        G.adjoint (H yBar) - ⟪G xBar, H yBar⟫_ℝ • G.adjoint (G xBar) ∈ symmetricCone X ∧
        ⟪xBar, G.adjoint (H yBar) - ⟪G xBar, H yBar⟫_ℝ • G.adjoint (G xBar)⟫_ℝ = 0 ∧
        yBar ∈ symmetricCone Y ∧
        H.adjoint (G xBar) - ⟪G xBar, H yBar⟫_ℝ • H.adjoint (H yBar) ∈ symmetricCone Y ∧
        ⟪yBar, H.adjoint (G xBar) - ⟪G xBar, H yBar⟫_ℝ • H.adjoint (H yBar)⟫_ℝ = 0 ∧
        ‖G xBar‖ = 1 ∧ ‖H yBar‖ = 1 := by
  rw [isMaxpolStationary_iff_exists]
  simp_rw [hasMaxpolMultipliers_iff]
  exact ⟨fun ⟨_, _, h⟩ ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩,
    fun h ↦ ⟨-⟪G xBar, H yBar⟫_ℝ, -⟪G xBar, H yBar⟫_ℝ, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
      h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2, rfl, rfl⟩⟩

private lemma adjoint_mem_symmetricCone_iff {E : Type*} [CommJordan.EuclideanJordanAlgebra E]
    [FiniteDimensional ℝ E] {A : E →ₗ[ℝ] V} {C : ProperCone ℝ V} (hA : IsLiscRep A C)
    {w : V} :
    A.adjoint w ∈ symmetricCone E ↔ w ∈ ProperCone.innerDual (C : Set V) := by
  rw [← innerDual_symmetricCone, mem_innerDual_properCone_iff, mem_innerDual_properCone_iff]
  constructor
  · intro h p hp
    obtain ⟨x, hx, rfl⟩ := hA.exists_mem_symmetricCone hp
    rw [← LinearMap.adjoint_inner_left]
    exact h x hx
  · intro h x hx
    rw [LinearMap.adjoint_inner_left]
    exact h (A x) (hA.map_mem hx)

end MaxpolLemma3AndProp3

/-- Image identity `\eqref{feaseq}` in Proposition 3: under `IsLiscRep G P` and `IsLiscRep H Q`,
`(x, y) ↦ (G x, H y)` maps `maxpolFeasibleSet G H` onto `unitSliceProd P Q`. -/
theorem image_maxpolFeasibleSet_eq_unitSliceProd {X Y V : Type*}
    [CommJordan.EuclideanJordanAlgebra X] [FiniteDimensional ℝ X]
    [CommJordan.EuclideanJordanAlgebra Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {P Q : ProperCone ℝ V}
    (hG : IsLiscRep G P) (hH : IsLiscRep H Q) :
    (fun p : X × Y ↦ (G p.1, H p.2)) '' maxpolFeasibleSet G H = unitSliceProd P Q := by
  ext ⟨u, v⟩
  simp only [Set.mem_image, mem_maxpolFeasibleSet_iff, Prod.ext_iff, Prod.exists,
    mem_unitSliceProd_iff, mem_unitSlice_iff]
  constructor
  · rintro ⟨x, y, ⟨hx, hnx, hy, hny⟩, rfl, rfl⟩
    exact ⟨⟨hG.map_mem hx, hnx⟩, ⟨hH.map_mem hy, hny⟩⟩
  · rintro ⟨⟨hu, hnu⟩, ⟨hv, hnv⟩⟩
    obtain ⟨x, hx, rfl⟩ := hG.exists_mem_symmetricCone hu
    obtain ⟨y, hy, rfl⟩ := hH.exists_mem_symmetricCone hv
    exact ⟨x, y, ⟨hx, hnu, hy, hnv⟩, rfl, rfl⟩

/-- Forward optimality part of `Proposition 3`: every global
solution `(xBar, yBar)` of `\eqref{maxpol}` maps to an antipodal pair `(G xBar, H yBar)` of
`(P, Q)`. -/
theorem IsMaxpolSolution.isAntipodalPair {X Y V : Type*}
    [CommJordan.EuclideanJordanAlgebra X] [FiniteDimensional ℝ X]
    [CommJordan.EuclideanJordanAlgebra Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {P Q : ProperCone ℝ V}
    (hG : IsLiscRep G P) (hH : IsLiscRep H Q) {xBar : X} {yBar : Y}
    (hsol : IsMaxpolSolution G H xBar yBar) : IsAntipodalPair P Q (G xBar) (H yBar) := by
  rw [isMaxpolSolution_iff] at hsol
  have hfeas := hsol.1
  rw [isMaxpolFeasible_iff] at hfeas
  refine ⟨⟨mem_unitSlice_iff.mpr ⟨hG.map_mem hfeas.1, hfeas.2.1⟩,
      mem_unitSlice_iff.mpr ⟨hH.map_mem hfeas.2.2.1, hfeas.2.2.2⟩⟩, ?_⟩
  intro q hq
  rw [← image_maxpolFeasibleSet_eq_unitSliceProd hG hH] at hq
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := hq
  exact hsol.2 hxy

/-- Converse optimality part of `Proposition 3`: every antipodal
pair `(u, v)` of `(P, Q)` lifts to a global solution `(xBar, yBar)` of `\eqref{maxpol}` with
`u = G xBar` and `v = H yBar`. -/
theorem exists_isMaxpolSolution_of_isAntipodalPair {X Y V : Type*}
    [CommJordan.EuclideanJordanAlgebra X] [FiniteDimensional ℝ X]
    [CommJordan.EuclideanJordanAlgebra Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {P Q : ProperCone ℝ V}
    (hG : IsLiscRep G P) (hH : IsLiscRep H Q) {u v : V}
    (hant : IsAntipodalPair P Q u v) :
    ∃ xBar : X, ∃ yBar : Y, IsMaxpolSolution G H xBar yBar ∧ u = G xBar ∧ v = H yBar := by
  obtain ⟨huv_mem, hmin⟩ := hant
  rw [← image_maxpolFeasibleSet_eq_unitSliceProd hG hH] at huv_mem
  obtain ⟨⟨xBar, yBar⟩, hfeas, huv_eq⟩ := huv_mem
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp huv_eq
  refine ⟨xBar, yBar, isMaxpolSolution_iff.mpr ⟨hfeas, ?_⟩, rfl, rfl⟩
  intro q hq
  change ⟪G xBar, H yBar⟫_ℝ ≤ ⟪G q.1, H q.2⟫_ℝ
  have hmem : (G q.1, H q.2) ∈ unitSliceProd P Q := by
    rw [← image_maxpolFeasibleSet_eq_unitSliceProd hG hH]
    exact ⟨q, hq, rfl⟩
  exact hmin hmem

section MaxpolProp3Stationarity

variable {X Y V : Type*}
  [CommJordan.EuclideanJordanAlgebra X] [FiniteDimensional ℝ X]
  [CommJordan.EuclideanJordanAlgebra Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Forward stationarity part of `Proposition 3`: every stationary
point `(xBar, yBar)` of `\eqref{maxpol}` maps to a critical pair `(G xBar, H yBar)` of `(P, Q)`. -/
theorem IsMaxpolStationary.isCriticalPair {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V}
    {P Q : ProperCone ℝ V} (hG : IsLiscRep G P) (hH : IsLiscRep H Q) {xBar : X} {yBar : Y}
    (hstat : IsMaxpolStationary G H xBar yBar) : IsCriticalPair P Q (G xBar) (H yBar) := by
  rw [isMaxpolStationary_iff] at hstat
  rcases hstat with ⟨hx, hdX, _, hy, hdY, _, hnx, hny⟩
  rw [← map_smul, ← map_sub] at hdX hdY
  rw [adjoint_mem_symmetricCone_iff hG] at hdX
  rw [adjoint_mem_symmetricCone_iff hH] at hdY
  exact ⟨hG.map_mem hx, hnx, hH.map_mem hy, hny, hdX, hdY⟩

/-- Converse stationarity part of `Proposition 3`: every critical
pair `(u, v)` of `(P, Q)` lifts to a stationary point `(xBar, yBar)` of `\eqref{maxpol}` with
`u = G xBar` and `v = H yBar`. -/
theorem exists_isMaxpolStationary_of_isCriticalPair {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V}
    {P Q : ProperCone ℝ V} (hG : IsLiscRep G P) (hH : IsLiscRep H Q) {u v : V}
    (hcrit : IsCriticalPair P Q u v) :
    ∃ xBar : X, ∃ yBar : Y, IsMaxpolStationary G H xBar yBar ∧ u = G xBar ∧ v = H yBar := by
  rcases hcrit with ⟨hu, hnu, hv, hnv, hP, hQ⟩
  obtain ⟨xBar, hxBar, rfl⟩ := hG.exists_mem_symmetricCone hu
  obtain ⟨yBar, hyBar, rfl⟩ := hH.exists_mem_symmetricCone hv
  have hX : G.adjoint (H yBar) - ⟪G xBar, H yBar⟫_ℝ • G.adjoint (G xBar) ∈ symmetricCone X := by
    rw [← map_smul, ← map_sub, adjoint_mem_symmetricCone_iff hG]; exact hP
  have hY : H.adjoint (G xBar) - ⟪G xBar, H yBar⟫_ℝ • H.adjoint (H yBar) ∈ symmetricCone Y := by
    rw [← map_smul, ← map_sub, adjoint_mem_symmetricCone_iff hH]; exact hQ
  have horthX : ⟪xBar, G.adjoint (H yBar) - ⟪G xBar, H yBar⟫_ℝ • G.adjoint (G xBar)⟫_ℝ = 0 := by
    rw [inner_sub_right, inner_smul_right, LinearMap.adjoint_inner_right,
      LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq, hnu, one_pow, mul_one, sub_self]
  have horthY : ⟪yBar, H.adjoint (G xBar) - ⟪G xBar, H yBar⟫_ℝ • H.adjoint (H yBar)⟫_ℝ = 0 := by
    rw [inner_sub_right, inner_smul_right, LinearMap.adjoint_inner_right,
      LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq, hnv, one_pow, mul_one,
      real_inner_comm (G xBar) (H yBar), sub_self]
  exact ⟨xBar, yBar, isMaxpolStationary_iff.mpr
    ⟨hxBar, hX, horthX, hyBar, hY, horthY, hnu, hnv⟩, rfl, rfl⟩

end MaxpolProp3Stationarity

/-! ### 2. Fractional LISC Program `\eqref{maxfrac}`, Gradients, Lemma 4, Theorem 2, and
Corollary 2 -/

section MaxfracDefs

variable {X Y V : Type*}

/-- Fractional cosine-similarity objective `(x, y) ↦ ⟪G x, H y⟫_ℝ / (‖G x‖ * ‖H y‖)` of
`\eqref{maxfrac}`. -/
noncomputable def fracObj [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (x : X) (y : Y) : ℝ :=
  ⟪G x, H y⟫_ℝ / (‖G x‖ * ‖H y‖)

/-- Definitional unfolding of `fracObj`. -/
theorem fracObj_def [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (x : X) (y : Y) :
    fracObj G H x y = ⟪G x, H y⟫_ℝ / (‖G x‖ * ‖H y‖) := rfl

/-- Characterization of `fracObj`. -/
@[simp, grind =]
theorem fracObj_apply [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (x : X) (y : Y) :
    fracObj G H x y = ⟪G x, H y⟫_ℝ / (‖G x‖ * ‖H y‖) := rfl

/-- Positive homogeneity of degree zero of `fracObj` in each variable. -/
theorem fracObj_smul_left_smul_right [AddCommMonoid X] [Module ℝ X]
    [AddCommMonoid Y] [Module ℝ Y] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : X) (y : Y) :
    fracObj G H (a • x) (b • y) = fracObj G H x y := by
  simp only [fracObj_apply, map_smul, real_inner_smul_left, real_inner_smul_right, norm_smul,
    Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le]
  have ha0 : a ≠ 0 := ha.ne'
  have hb0 : b ≠ 0 := hb.ne'
  by_cases hGx : ‖G x‖ = 0 <;> by_cases hHy : ‖H y‖ = 0
  · simp [hGx, hHy]
  · simp [hGx]
  · simp [hHy]
  · field_simp [ha0, hb0, hGx, hHy]

/-- Spectraplex hyperplane map `x ↦ ⟪(1 : X), x⟫_ℝ - 1`. -/
def innerOneSubOne [NormedAddCommGroup X] [InnerProductSpace ℝ X] [One X] (x : X) : ℝ :=
  ⟪(1 : X), x⟫_ℝ - 1

/-- Definitional unfolding of `innerOneSubOne`. -/
theorem innerOneSubOne_def [NormedAddCommGroup X] [InnerProductSpace ℝ X] [One X] (x : X) :
    innerOneSubOne x = ⟪(1 : X), x⟫_ℝ - 1 := rfl

/-- Characterization of `innerOneSubOne`. -/
@[simp, grind =]
theorem innerOneSubOne_apply [NormedAddCommGroup X] [InnerProductSpace ℝ X] [One X] (x : X) :
    innerOneSubOne x = ⟪(1 : X), x⟫_ℝ - 1 := rfl

/-- `innerOneSubOne` has Fréchet gradient `1` everywhere on `X`. -/
theorem hasGradientAt_innerOneSubOne [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [One X] (x : X) :
    HasGradientAt (innerOneSubOne : X → ℝ) (1 : X) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  change HasFDerivAt (fun z ↦ ⟪(1 : X), z⟫_ℝ - 1) (InnerProductSpace.toDual ℝ X 1) x
  exact (hasGradientAt_inner_right (1 : X) x).hasFDerivAt.sub_const 1

/-- Gradient formula `gradient innerOneSubOne x = 1`. -/
theorem gradient_innerOneSubOne [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [One X] (x : X) :
    gradient (innerOneSubOne : X → ℝ) x = (1 : X) :=
  (hasGradientAt_innerOneSubOne x).gradient

end MaxfracDefs

section MaxfracModel

variable (X Y : Type*)
  [CommJordan.EuclideanJordanAlgebra X] [FiniteDimensional ℝ X]
  [CommJordan.EuclideanJordanAlgebra Y] [FiniteDimensional ℝ Y]

/-- Feasibility predicate for the fractional LISC program `\eqref{maxfrac}`, instantiated from
`IsModelFeasible`. -/
def IsMaxfracFeasible (x : X) (y : Y) : Prop :=
  IsModelFeasible (symmetricCone X) (symmetricCone Y) innerOneSubOne innerOneSubOne x y

/-- Definitional unfolding of `IsMaxfracFeasible` in terms of `IsModelFeasible`. -/
theorem isMaxfracFeasible_def (x : X) (y : Y) :
    IsMaxfracFeasible X Y x y =
      IsModelFeasible (symmetricCone X) (symmetricCone Y) innerOneSubOne innerOneSubOne x y := rfl

/-- Feasible set of the fractional LISC program `\eqref{maxfrac}`, instantiated from
`modelFeasibleSet`. -/
noncomputable def maxfracFeasibleSet : Set (X × Y) :=
  modelFeasibleSet (symmetricCone X) (symmetricCone Y) innerOneSubOne innerOneSubOne

/-- Definitional unfolding of `maxfracFeasibleSet` in terms of `modelFeasibleSet`. -/
theorem maxfracFeasibleSet_def :
    maxfracFeasibleSet X Y =
      modelFeasibleSet (symmetricCone X) (symmetricCone Y) innerOneSubOne innerOneSubOne := rfl

/-- The feasible set `maxfracFeasibleSet X Y` coincides with `spectraplexProd X Y`. -/
@[simp]
theorem maxfracFeasibleSet_eq_spectraplexProd :
    maxfracFeasibleSet X Y = spectraplexProd X Y := by
  ext ⟨x, y⟩
  rw [maxfracFeasibleSet_def, mem_modelFeasibleSet_iff, isModelFeasible_iff,
    innerOneSubOne_apply, innerOneSubOne_apply, sub_eq_zero, sub_eq_zero,
    mem_spectraplexProd_iff, mem_spectraplex_iff, mem_spectraplex_iff]
  tauto

variable {X Y}

/-- Characterization of `IsMaxfracFeasible X Y x y` as `(x, y) ∈ spectraplexProd X Y`. -/
@[grind =]
theorem isMaxfracFeasible_iff {x : X} {y : Y} :
    IsMaxfracFeasible X Y x y ↔ (x, y) ∈ spectraplexProd X Y := by
  rw [isMaxfracFeasible_def, isModelFeasible_iff, innerOneSubOne_apply, innerOneSubOne_apply,
    sub_eq_zero, sub_eq_zero, mem_spectraplexProd_iff, mem_spectraplex_iff, mem_spectraplex_iff]
  tauto

/-- Simp-normal characterization of `IsMaxfracFeasible X Y x y`. -/
@[simp]
theorem isMaxfracFeasible_iff_mem {x : X} {y : Y} :
    IsMaxfracFeasible X Y x y ↔ x ∈ spectraplex X ∧ y ∈ spectraplex Y := by
  rw [isMaxfracFeasible_iff, mem_spectraplexProd_iff]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Global optimality predicate for the fractional LISC program `\eqref{maxfrac}`, instantiated
from `IsModelSolution`. -/
def IsMaxfracSolution (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (x : X) (y : Y) : Prop :=
  IsModelSolution (symmetricCone X) (symmetricCone Y)
    (fracObj G H) innerOneSubOne innerOneSubOne x y

/-- Definitional unfolding of `IsMaxfracSolution` in terms of `IsModelSolution`. -/
theorem isMaxfracSolution_def (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (x : X) (y : Y) :
    IsMaxfracSolution G H x y =
      IsModelSolution (symmetricCone X) (symmetricCone Y)
        (fracObj G H) innerOneSubOne innerOneSubOne x y := rfl

/-- Characterization of `IsMaxfracSolution G H x y`. -/
@[simp, grind =]
theorem isMaxfracSolution_iff {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {x : X} {y : Y} :
    IsMaxfracSolution G H x y ↔
      (x ∈ spectraplex X ∧ y ∈ spectraplex Y) ∧
        IsMinOn (fun p : X × Y ↦ fracObj G H p.1 p.2) (spectraplexProd X Y) (x, y) := by
  rw [isMaxfracSolution_def, isModelSolution_iff]
  change IsMaxfracFeasible X Y x y ∧
      IsMinOn (fun p : X × Y ↦ fracObj G H p.1 p.2) (maxfracFeasibleSet X Y) (x, y) ↔ _
  rw [isMaxfracFeasible_iff_mem, maxfracFeasibleSet_eq_spectraplexProd]

/-- Stationary multiplier predicate for `\eqref{maxfrac}`, instantiated from
`HasStationaryMultipliers`. -/
def HasMaxfracMultipliers (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V)
    (x : X) (y : Y) (γ₁ γ₂ : ℝ) : Prop :=
  HasStationaryMultipliers (symmetricCone X) (symmetricCone Y)
    (fracObj G H) innerOneSubOne innerOneSubOne x y γ₁ γ₂

/-- Definitional unfolding of `HasMaxfracMultipliers`. -/
theorem hasMaxfracMultipliers_def (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V)
    (x : X) (y : Y) (γ₁ γ₂ : ℝ) :
    HasMaxfracMultipliers G H x y γ₁ γ₂ =
      HasStationaryMultipliers (symmetricCone X) (symmetricCone Y)
        (fracObj G H) innerOneSubOne innerOneSubOne x y γ₁ γ₂ := rfl

/-- Complementarity stationarity predicate for `\eqref{maxfrac}`, instantiated from
`IsStationaryPoint`. -/
def IsMaxfracStationary (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (x : X) (y : Y) : Prop :=
  IsStationaryPoint (symmetricCone X) (symmetricCone Y)
    (fracObj G H) innerOneSubOne innerOneSubOne x y

/-- Definitional unfolding of `IsMaxfracStationary`. -/
theorem isMaxfracStationary_def (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V) (x : X) (y : Y) :
    IsMaxfracStationary G H x y =
      IsStationaryPoint (symmetricCone X) (symmetricCone Y)
        (fracObj G H) innerOneSubOne innerOneSubOne x y := rfl

/-- Characterization of `IsMaxfracStationary G H x y` via existence of stationary multipliers. -/
theorem isMaxfracStationary_iff_exists {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {x : X} {y : Y} :
    IsMaxfracStationary G H x y ↔ ∃ γ₁ γ₂ : ℝ, HasMaxfracMultipliers G H x y γ₁ γ₂ := Iff.rfl

end MaxfracModel

section MaxfracGradients

variable {X Y V : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Joint Fréchet gradient of `z ↦ fracObj G H z.fst z.snd` on `WithLp 2 (X × Y)` whenever
`G z.fst ≠ 0` and `H z.snd ≠ 0`. -/
theorem hasGradientAt_fracObj_prodLp (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V)
    {z : WithLp 2 (X × Y)} (hGx : G z.fst ≠ 0) (hHy : H z.snd ≠ 0) :
    HasGradientAt (fun w : WithLp 2 (X × Y) ↦ fracObj G H w.fst w.snd)
      (WithLp.toLp 2
        ((‖G z.fst‖ * ‖H z.snd‖)⁻¹ • G.adjoint (H z.snd) -
            (fracObj G H z.fst z.snd / ‖G z.fst‖ ^ 2) • G.adjoint (G z.fst),
          (‖G z.fst‖ * ‖H z.snd‖)⁻¹ • H.adjoint (G z.fst) -
            (fracObj G H z.fst z.snd / ‖H z.snd‖ ^ 2) • H.adjoint (H z.snd))) z := by
  have := FiniteDimensional.completeSpace ℝ X
  have := FiniteDimensional.completeSpace ℝ Y
  have := FiniteDimensional.completeSpace ℝ V
  let x := z.fst
  let y := z.snd
  have hn1 : ‖G x‖ ≠ 0 := norm_ne_zero_iff.mpr hGx
  have hn2 : ‖H y‖ ≠ 0 := norm_ne_zero_iff.mpr hHy
  have hden0 : ‖G x‖ * ‖H y‖ ≠ 0 := mul_ne_zero hn1 hn2
  let Gf : WithLp 2 (X × Y) →L[ℝ] V := G.toContinuousLinearMap.comp (WithLp.fstL 2 ℝ X Y)
  let Hf : WithLp 2 (X × Y) →L[ℝ] V := H.toContinuousLinearMap.comp (WithLp.sndL 2 ℝ X Y)
  have hnum := Gf.hasFDerivAt.inner ℝ Hf.hasFDerivAt (x := z)
  have hnorm1 : HasFDerivAt (fun w : WithLp 2 (X × Y) ↦ ‖G w.fst‖)
      ((InnerProductSpace.toDual ℝ V (‖G x‖⁻¹ • G x)).comp Gf) z :=
    (hasGradientAt_norm hGx).hasFDerivAt.comp z Gf.hasFDerivAt
  have hnorm2 : HasFDerivAt (fun w : WithLp 2 (X × Y) ↦ ‖H w.snd‖)
      ((InnerProductSpace.toDual ℝ V (‖H y‖⁻¹ • H y)).comp Hf) z :=
    (hasGradientAt_norm hHy).hasFDerivAt.comp z Hf.hasFDerivAt
  have hinv := (hasFDerivAt_inv' hden0).comp z (hnorm1.mul hnorm2)
  have hderiv :
      InnerProductSpace.toDual ℝ (WithLp 2 (X × Y))
        (WithLp.toLp 2
          ((‖G z.fst‖ * ‖H z.snd‖)⁻¹ • G.adjoint (H z.snd) -
              (fracObj G H z.fst z.snd / ‖G z.fst‖ ^ 2) • G.adjoint (G z.fst),
            (‖G z.fst‖ * ‖H z.snd‖)⁻¹ • H.adjoint (G z.fst) -
              (fracObj G H z.fst z.snd / ‖H z.snd‖ ^ 2) • H.adjoint (H z.snd))) =
        (⟪Gf z, Hf z⟫_ℝ •
            ((-ContinuousLinearMap.mulLeftRight ℝ ℝ
                (‖G x‖ * ‖H y‖)⁻¹ (‖G x‖ * ‖H y‖)⁻¹).comp
              (‖G z.fst‖ • ((InnerProductSpace.toDual ℝ V (‖H y‖⁻¹ • H y)).comp Hf) +
                ‖H z.snd‖ • ((InnerProductSpace.toDual ℝ V (‖G x‖⁻¹ • G x)).comp Gf))) +
          (Inv.inv ∘ ((fun w : WithLp 2 (X × Y) ↦ ‖G w.fst‖) *
            fun w : WithLp 2 (X × Y) ↦ ‖H w.snd‖)) z •
              ((fderivInnerCLM ℝ (Gf z, Hf z)).comp (Gf.prod Hf))) := by
    ext w
    simp only [InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply, inner_sub_left,
      real_inner_smul_left, LinearMap.adjoint_inner_left, add_apply, smul_apply, neg_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.mulLeftRight_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, WithLp.fstL_apply, WithLp.sndL_apply,
      LinearMap.coe_toContinuousLinearMap', Function.comp_apply, Pi.mul_apply, smul_eq_mul,
      Gf, Hf, fracObj_apply, x, y]
    change (‖G z.fst‖ * ‖H z.snd‖)⁻¹ * ⟪H z.snd, G w.fst⟫_ℝ -
          ⟪G z.fst, H z.snd⟫_ℝ / (‖G z.fst‖ * ‖H z.snd‖) / ‖G z.fst‖ ^ 2 *
            ⟪G z.fst, G w.fst⟫_ℝ +
        ((‖G z.fst‖ * ‖H z.snd‖)⁻¹ * ⟪G z.fst, H w.snd⟫_ℝ -
          ⟪G z.fst, H z.snd⟫_ℝ / (‖G z.fst‖ * ‖H z.snd‖) / ‖H z.snd‖ ^ 2 *
            ⟪H z.snd, H w.snd⟫_ℝ) = _
    rw [real_inner_comm (H z.snd) (G w.fst)]
    field_simp [hn1, hn2]
    ring
  rw [hasGradientAt_iff_hasFDerivAt, hderiv]
  refine (hnum.mul hinv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
  simp [div_eq_mul_inv, Gf, Hf]

/-- Joint `HasFDerivAt` for `(w : WithLp 2 (X × Y)) ↦ fracObj G H w.fst w.snd` whenever
`G z.fst ≠ 0` and `H z.snd ≠ 0`. -/
theorem hasFDerivAt_fracObj_prodLp (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V)
    {z : WithLp 2 (X × Y)} (hGx : G z.fst ≠ 0) (hHy : H z.snd ≠ 0) :
    HasFDerivAt (fun w : WithLp 2 (X × Y) ↦ fracObj G H w.fst w.snd)
      (InnerProductSpace.toDual ℝ (WithLp 2 (X × Y))
        (WithLp.toLp 2
          ((‖G z.fst‖ * ‖H z.snd‖)⁻¹ • G.adjoint (H z.snd) -
              (fracObj G H z.fst z.snd / ‖G z.fst‖ ^ 2) • G.adjoint (G z.fst),
            (‖G z.fst‖ * ‖H z.snd‖)⁻¹ • H.adjoint (G z.fst) -
              (fracObj G H z.fst z.snd / ‖H z.snd‖ ^ 2) • H.adjoint (H z.snd)))) z :=
  (hasGradientAt_fracObj_prodLp G H hGx hHy).hasFDerivAt

/-- Differentiability of `w ↦ fracObj G H w.fst w.snd` on `WithLp 2 (X × Y)` whenever
`G z.fst ≠ 0` and `H z.snd ≠ 0`. -/
theorem differentiableAt_fracObj_prodLp (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V)
    {z : WithLp 2 (X × Y)} (hGx : G z.fst ≠ 0) (hHy : H z.snd ≠ 0) :
    DifferentiableAt ℝ (fun w : WithLp 2 (X × Y) ↦ fracObj G H w.fst w.snd) z :=
  (hasGradientAt_fracObj_prodLp G H hGx hHy).differentiableAt

/-- Joint `HasFDerivAt` for `(p : X × Y) ↦ fracObj G H p.1 p.2` whenever `G p.1 ≠ 0` and
`H p.2 ≠ 0`. -/
theorem hasFDerivAt_fracObj_prod (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V)
    {p : X × Y} (hGx : G p.1 ≠ 0) (hHy : H p.2 ≠ 0) :
    HasFDerivAt (fun q : X × Y ↦ fracObj G H q.1 q.2)
      ((InnerProductSpace.toDual ℝ (WithLp 2 (X × Y))
        (WithLp.toLp 2
          ((‖G p.1‖ * ‖H p.2‖)⁻¹ • G.adjoint (H p.2) -
              (fracObj G H p.1 p.2 / ‖G p.1‖ ^ 2) • G.adjoint (G p.1),
            (‖G p.1‖ * ‖H p.2‖)⁻¹ • H.adjoint (G p.1) -
              (fracObj G H p.1 p.2 / ‖H p.2‖ ^ 2) • H.adjoint (H p.2)))).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.toContinuousLinearMap) p := by
  have := FiniteDimensional.completeSpace ℝ X
  have := FiniteDimensional.completeSpace ℝ Y
  exact (hasFDerivAt_fracObj_prodLp G H (z := WithLp.toLp 2 p) hGx hHy).comp p
    (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.toContinuousLinearMap.hasFDerivAt

/-- Differentiability of `q ↦ fracObj G H q.1 q.2` on `X × Y` whenever `G p.1 ≠ 0` and
`H p.2 ≠ 0`. -/
theorem differentiableAt_fracObj_prod (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V)
    {p : X × Y} (hGx : G p.1 ≠ 0) (hHy : H p.2 ≠ 0) :
    DifferentiableAt ℝ (fun q : X × Y ↦ fracObj G H q.1 q.2) p :=
  (hasFDerivAt_fracObj_prod G H hGx hHy).differentiableAt

/-- Partial Fréchet gradient `\eqref{gradphi}` of `x' ↦ fracObj G H x' y` whenever `G x ≠ 0`
and `H y ≠ 0`. -/
theorem hasGradientAt_fracObj_left (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V)
    {x : X} {y : Y} (hGx : G x ≠ 0) (hHy : H y ≠ 0) :
    HasGradientAt (fun x' : X ↦ fracObj G H x' y)
      ((‖G x‖ * ‖H y‖)⁻¹ • G.adjoint (H y) -
        (fracObj G H x y / ‖G x‖ ^ 2) • G.adjoint (G x)) x := by
  have := FiniteDimensional.completeSpace ℝ X
  have := FiniteDimensional.completeSpace ℝ Y
  have hin : HasFDerivAt (fun x' : X ↦ (x', y)) (ContinuousLinearMap.inl ℝ X Y) x := by
    simpa using (ContinuousLinearMap.inl ℝ X Y).hasFDerivAt.add_const ((0 : X), y)
  have hcomp := (hasFDerivAt_fracObj_prod G H (p := (x, y)) hGx hHy).comp x hin
  have hderiv :
      InnerProductSpace.toDual ℝ X
          ((‖G x‖ * ‖H y‖)⁻¹ • G.adjoint (H y) -
            (fracObj G H x y / ‖G x‖ ^ 2) • G.adjoint (G x)) =
        ((InnerProductSpace.toDual ℝ (WithLp 2 (X × Y))
          (WithLp.toLp 2
            ((‖G x‖ * ‖H y‖)⁻¹ • G.adjoint (H y) -
                (fracObj G H x y / ‖G x‖ ^ 2) • G.adjoint (G x),
              (‖G x‖ * ‖H y‖)⁻¹ • H.adjoint (G x) -
                (fracObj G H x y / ‖H y‖ ^ 2) • H.adjoint (H y)))).comp
          (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.toContinuousLinearMap).comp
          (ContinuousLinearMap.inl ℝ X Y) := by
    ext w
    simp [inner_sub_left, real_inner_smul_left]
  rw [hasGradientAt_iff_hasFDerivAt, hderiv]
  exact hcomp

/-- Partial gradient formula `\eqref{gradphi}` for `x' ↦ fracObj G H x' y` when `G x ≠ 0` and
`H y ≠ 0`. -/
theorem gradient_fracObj_left (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V)
    {x : X} {y : Y} (hGx : G x ≠ 0) (hHy : H y ≠ 0) :
    gradient (fun x' : X ↦ fracObj G H x' y) x =
      (‖G x‖ * ‖H y‖)⁻¹ • G.adjoint (H y) -
        (fracObj G H x y / ‖G x‖ ^ 2) • G.adjoint (G x) :=
  (hasGradientAt_fracObj_left G H hGx hHy).gradient

/-- Partial Fréchet gradient `\eqref{gradphi}` of `y' ↦ fracObj G H x y'` whenever `G x ≠ 0`
and `H y ≠ 0`. -/
theorem hasGradientAt_fracObj_right (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V)
    {x : X} {y : Y} (hGx : G x ≠ 0) (hHy : H y ≠ 0) :
    HasGradientAt (fun y' : Y ↦ fracObj G H x y')
      ((‖G x‖ * ‖H y‖)⁻¹ • H.adjoint (G x) -
        (fracObj G H x y / ‖H y‖ ^ 2) • H.adjoint (H y)) y := by
  have := FiniteDimensional.completeSpace ℝ X
  have := FiniteDimensional.completeSpace ℝ Y
  have hin : HasFDerivAt (fun y' : Y ↦ (x, y')) (ContinuousLinearMap.inr ℝ X Y) y := by
    simpa using (ContinuousLinearMap.inr ℝ X Y).hasFDerivAt.const_add (x, (0 : Y))
  have hcomp := (hasFDerivAt_fracObj_prod G H (p := (x, y)) hGx hHy).comp y hin
  have hderiv :
      InnerProductSpace.toDual ℝ Y
          ((‖G x‖ * ‖H y‖)⁻¹ • H.adjoint (G x) -
            (fracObj G H x y / ‖H y‖ ^ 2) • H.adjoint (H y)) =
        ((InnerProductSpace.toDual ℝ (WithLp 2 (X × Y))
          (WithLp.toLp 2
            ((‖G x‖ * ‖H y‖)⁻¹ • G.adjoint (H y) -
                (fracObj G H x y / ‖G x‖ ^ 2) • G.adjoint (G x),
              (‖G x‖ * ‖H y‖)⁻¹ • H.adjoint (G x) -
                (fracObj G H x y / ‖H y‖ ^ 2) • H.adjoint (H y)))).comp
          (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.toContinuousLinearMap).comp
          (ContinuousLinearMap.inr ℝ X Y) := by
    ext w
    simp [inner_sub_left, real_inner_smul_left]
  rw [hasGradientAt_iff_hasFDerivAt, hderiv]
  exact hcomp

/-- Partial gradient formula `\eqref{gradphi}` for `y' ↦ fracObj G H x y'` when `G x ≠ 0` and
`H y ≠ 0`. -/
theorem gradient_fracObj_right (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V)
    {x : X} {y : Y} (hGx : G x ≠ 0) (hHy : H y ≠ 0) :
    gradient (fun y' : Y ↦ fracObj G H x y') y =
      (‖G x‖ * ‖H y‖)⁻¹ • H.adjoint (G x) -
        (fracObj G H x y / ‖H y‖ ^ 2) • H.adjoint (H y) :=
  (hasGradientAt_fracObj_right G H hGx hHy).gradient

end MaxfracGradients

private lemma map_smul_inv_inner_one_eq_self {E V : Type*}
    [CommJordan.EuclideanJordanAlgebra E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {A : E →ₗ[ℝ] V} {x : E}
    (hx : x ∈ symmetricCone E) (hnx : ‖A x‖ = 1) :
    ‖A ((⟪(1 : E), x⟫_ℝ)⁻¹ • x)‖⁻¹ • A ((⟪(1 : E), x⟫_ℝ)⁻¹ • x) = A x := by
  have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hnx
  have h1x_pos : 0 < ⟪(1 : E), x⟫_ℝ := inner_one_pos_of_mem_symmetricCone_ne_zero hx hx0
  have ha : 0 < (⟪(1 : E), x⟫_ℝ)⁻¹ := inv_pos.mpr h1x_pos
  rw [map_smul, norm_smul, Real.norm_of_nonneg ha.le, hnx, mul_one, inv_inv, smul_smul,
    mul_inv_cancel₀ h1x_pos.ne', one_smul]

section MaxfracLemma4Theorem2Cor2

variable {X Y V : Type*}
  [CommJordan.EuclideanJordanAlgebra X] [FiniteDimensional ℝ X]
  [CommJordan.EuclideanJordanAlgebra Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private lemma inner_self_gradient_fracObj_left (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V)
    {x : X} {y : Y} (hGx : G x ≠ 0) (hHy : H y ≠ 0) :
    ⟪x, gradient (fun x' : X ↦ fracObj G H x' y) x⟫_ℝ = 0 := by
  have hn1 : ‖G x‖ ≠ 0 := norm_ne_zero_iff.mpr hGx
  have hn2 : ‖H y‖ ≠ 0 := norm_ne_zero_iff.mpr hHy
  rw [gradient_fracObj_left G H hGx hHy, inner_sub_right, inner_smul_right, inner_smul_right,
    LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq,
    fracObj_apply]
  field_simp [hn1, hn2]
  ring

private lemma inner_self_gradient_fracObj_right (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V)
    {x : X} {y : Y} (hGx : G x ≠ 0) (hHy : H y ≠ 0) :
    ⟪y, gradient (fun y' : Y ↦ fracObj G H x y') y⟫_ℝ = 0 := by
  have hn1 : ‖G x‖ ≠ 0 := norm_ne_zero_iff.mpr hGx
  have hn2 : ‖H y‖ ≠ 0 := norm_ne_zero_iff.mpr hHy
  rw [gradient_fracObj_right G H hGx hHy, inner_sub_right, inner_smul_right, inner_smul_right,
    LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq,
    real_inner_comm (G x) (H y), fracObj_apply]
  field_simp [hn1, hn2]
  ring

/-- Vanishing of the Lagrange multipliers for `\eqref{maxfrac}` (`Lemma 4`): under LISC
representations `hG : IsLiscRep G P` and `hH : IsLiscRep H Q`, any stationary multipliers
`γ₁, γ₂` satisfy `γ₁ = 0` and `γ₂ = 0`. -/
theorem stationaryMultipliers_maxfrac_eq {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V}
    {P Q : ProperCone ℝ V} (hG : IsLiscRep G P) (hH : IsLiscRep H Q)
    {xBar : X} {yBar : Y} {γ₁ γ₂ : ℝ} (h : HasMaxfracMultipliers G H xBar yBar γ₁ γ₂) :
    γ₁ = 0 ∧ γ₂ = 0 := by
  rcases h with ⟨hx, _, horth_x, hy, _, horth_y, hφ₁, hφ₂⟩
  have h1x : ⟪(1 : X), xBar⟫_ℝ = 1 := sub_eq_zero.mp hφ₁
  have h1y : ⟪(1 : Y), yBar⟫_ℝ = 1 := sub_eq_zero.mp hφ₂
  have hGx : G xBar ≠ 0 := map_ne_zero_of_mem_spectraplex hG ⟨hx, h1x⟩
  have hHy : H yBar ≠ 0 := map_ne_zero_of_mem_spectraplex hH ⟨hy, h1y⟩
  rw [inner_add_right, inner_smul_right, gradient_innerOneSubOne,
    inner_self_gradient_fracObj_left G H hGx hHy, zero_add, real_inner_comm 1 xBar, h1x,
    mul_one] at horth_x
  rw [inner_add_right, inner_smul_right, gradient_innerOneSubOne,
    inner_self_gradient_fracObj_right G H hGx hHy, zero_add, real_inner_comm 1 yBar, h1y,
    mul_one] at horth_y
  exact ⟨horth_x, horth_y⟩

private lemma gradient_fracObj_left_eq_inv_norm_smul (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V)
    {x : X} {y : Y} (hGx : G x ≠ 0) (hHy : H y ≠ 0) :
    gradient (fun x' : X ↦ fracObj G H x' y) x =
      ‖G x‖⁻¹ • (‖H y‖⁻¹ • G.adjoint (H y) -
        (fracObj G H x y * ‖G x‖⁻¹) • G.adjoint (G x)) := by
  have hn1 : ‖G x‖ ≠ 0 := norm_ne_zero_iff.mpr hGx
  have hn2 : ‖H y‖ ≠ 0 := norm_ne_zero_iff.mpr hHy
  rw [gradient_fracObj_left G H hGx hHy, smul_sub, smul_smul, smul_smul]
  congr 2
  · rw [mul_inv_rev, mul_comm ‖H y‖⁻¹ ‖G x‖⁻¹]
  · field_simp [hn1, hn2]

private lemma gradient_fracObj_right_eq_inv_norm_smul (G : X →ₗ[ℝ] V) (H : Y →ₗ[ℝ] V)
    {x : X} {y : Y} (hGx : G x ≠ 0) (hHy : H y ≠ 0) :
    gradient (fun y' : Y ↦ fracObj G H x y') y =
      ‖H y‖⁻¹ • (‖G x‖⁻¹ • H.adjoint (G x) -
        (fracObj G H x y * ‖H y‖⁻¹) • H.adjoint (H y)) := by
  have hn1 : ‖G x‖ ≠ 0 := norm_ne_zero_iff.mpr hGx
  have hn2 : ‖H y‖ ≠ 0 := norm_ne_zero_iff.mpr hHy
  rw [gradient_fracObj_right G H hGx hHy, smul_sub, smul_smul, smul_smul]
  congr 2
  · rw [mul_inv_rev]
  · field_simp [hn1, hn2]

/-- Complementarity characterization of stationarity for `\eqref{maxfrac}` (`Lemma 4`,
`\eqref{stat2}`) under LISC representations `hG : IsLiscRep G P` and `hH : IsLiscRep H Q`. -/
theorem isMaxfracStationary_iff {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V}
    {P Q : ProperCone ℝ V} (hG : IsLiscRep G P) (hH : IsLiscRep H Q)
    {xBar : X} {yBar : Y} :
    IsMaxfracStationary G H xBar yBar ↔
      xBar ∈ symmetricCone X ∧
        ‖H yBar‖⁻¹ • G.adjoint (H yBar) -
            (fracObj G H xBar yBar * ‖G xBar‖⁻¹) • G.adjoint (G xBar) ∈ symmetricCone X ∧
        ⟪xBar, ‖H yBar‖⁻¹ • G.adjoint (H yBar) -
            (fracObj G H xBar yBar * ‖G xBar‖⁻¹) • G.adjoint (G xBar)⟫_ℝ = 0 ∧
        yBar ∈ symmetricCone Y ∧
        ‖G xBar‖⁻¹ • H.adjoint (G xBar) -
            (fracObj G H xBar yBar * ‖H yBar‖⁻¹) • H.adjoint (H yBar) ∈ symmetricCone Y ∧
        ⟪yBar, ‖G xBar‖⁻¹ • H.adjoint (G xBar) -
            (fracObj G H xBar yBar * ‖H yBar‖⁻¹) • H.adjoint (H yBar)⟫_ℝ = 0 ∧
        ⟪(1 : X), xBar⟫_ℝ = 1 ∧ ⟪(1 : Y), yBar⟫_ℝ = 1 := by
  constructor
  · rintro ⟨γ₁, γ₂, hmult⟩
    obtain ⟨rfl, rfl⟩ := stationaryMultipliers_maxfrac_eq hG hH hmult
    rcases hmult with ⟨hx, hdX, horth_x, hy, hdY, horth_y, hφ₁, hφ₂⟩
    have h1x : ⟪(1 : X), xBar⟫_ℝ = 1 := sub_eq_zero.mp hφ₁
    have h1y : ⟪(1 : Y), yBar⟫_ℝ = 1 := sub_eq_zero.mp hφ₂
    have hGx : G xBar ≠ 0 := map_ne_zero_of_mem_spectraplex hG ⟨hx, h1x⟩
    have hHy : H yBar ≠ 0 := map_ne_zero_of_mem_spectraplex hH ⟨hy, h1y⟩
    have hn1_pos : 0 < ‖G xBar‖ := norm_pos_iff.mpr hGx
    have hn2_pos : 0 < ‖H yBar‖ := norm_pos_iff.mpr hHy
    rw [zero_smul, add_zero, innerDual_symmetricCone,
      gradient_fracObj_left_eq_inv_norm_smul G H hGx hHy] at hdX
    rw [zero_smul, add_zero, gradient_fracObj_left_eq_inv_norm_smul G H hGx hHy,
      real_inner_smul_right] at horth_x
    rw [zero_smul, add_zero, innerDual_symmetricCone,
      gradient_fracObj_right_eq_inv_norm_smul G H hGx hHy] at hdY
    rw [zero_smul, add_zero, gradient_fracObj_right_eq_inv_norm_smul G H hGx hHy,
      real_inner_smul_right] at horth_y
    have hdX' : ‖H yBar‖⁻¹ • G.adjoint (H yBar) -
        (fracObj G H xBar yBar * ‖G xBar‖⁻¹) • G.adjoint (G xBar) ∈ symmetricCone X := by
      have hs := (symmetricCone X).smul_mem hdX hn1_pos.le
      rwa [smul_smul, mul_inv_cancel₀ hn1_pos.ne', one_smul] at hs
    have hdY' : ‖G xBar‖⁻¹ • H.adjoint (G xBar) -
        (fracObj G H xBar yBar * ‖H yBar‖⁻¹) • H.adjoint (H yBar) ∈ symmetricCone Y := by
      have hs := (symmetricCone Y).smul_mem hdY hn2_pos.le
      rwa [smul_smul, mul_inv_cancel₀ hn2_pos.ne', one_smul] at hs
    have horthX' := (mul_eq_zero.mp horth_x).resolve_left (inv_ne_zero hn1_pos.ne')
    have horthY' := (mul_eq_zero.mp horth_y).resolve_left (inv_ne_zero hn2_pos.ne')
    exact ⟨hx, hdX', horthX', hy, hdY', horthY', h1x, h1y⟩
  · rintro ⟨hx, hdX, horth_x, hy, hdY, horth_y, h1x, h1y⟩
    have hGx : G xBar ≠ 0 := map_ne_zero_of_mem_spectraplex hG ⟨hx, h1x⟩
    have hHy : H yBar ≠ 0 := map_ne_zero_of_mem_spectraplex hH ⟨hy, h1y⟩
    refine ⟨0, 0, hx, ?_, ?_, hy, ?_, ?_, sub_eq_zero.mpr h1x, sub_eq_zero.mpr h1y⟩
    · rw [zero_smul, add_zero, innerDual_symmetricCone,
        gradient_fracObj_left_eq_inv_norm_smul G H hGx hHy]
      exact (symmetricCone X).smul_mem hdX (inv_nonneg.mpr (norm_nonneg _))
    · rw [zero_smul, add_zero, gradient_fracObj_left_eq_inv_norm_smul G H hGx hHy,
        real_inner_smul_right, horth_x, mul_zero]
    · rw [zero_smul, add_zero, innerDual_symmetricCone,
        gradient_fracObj_right_eq_inv_norm_smul G H hGx hHy]
      exact (symmetricCone Y).smul_mem hdY (inv_nonneg.mpr (norm_nonneg _))
    · rw [zero_smul, add_zero, gradient_fracObj_right_eq_inv_norm_smul G H hGx hHy,
        real_inner_smul_right, horth_y, mul_zero]

/-- Forward stationarity part of `Theorem 2`: if `(xBar, yBar)` is a
stationary point of `\eqref{maxpol}`, then `((⟪1, xBar⟫_ℝ)⁻¹ • xBar, (⟪1, yBar⟫_ℝ)⁻¹ • yBar)`
is a stationary point of `\eqref{maxfrac}`. -/
theorem IsMaxpolStationary.to_maxfrac {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V}
    {P Q : ProperCone ℝ V} (hG : IsLiscRep G P) (hH : IsLiscRep H Q)
    {xBar : X} {yBar : Y} (hstat : IsMaxpolStationary G H xBar yBar) :
    IsMaxfracStationary G H ((⟪(1 : X), xBar⟫_ℝ)⁻¹ • xBar) ((⟪(1 : Y), yBar⟫_ℝ)⁻¹ • yBar) := by
  rw [isMaxpolStationary_iff] at hstat
  rcases hstat with ⟨hx, hdX, horth_x, hy, hdY, horth_y, hnx, hny⟩
  have hx0 : xBar ≠ 0 := fun h0 ↦ by simp [h0] at hnx
  have hy0 : yBar ≠ 0 := fun h0 ↦ by simp [h0] at hny
  have h1x_pos : 0 < ⟪(1 : X), xBar⟫_ℝ := inner_one_pos_of_mem_symmetricCone_ne_zero hx hx0
  have h1y_pos : 0 < ⟪(1 : Y), yBar⟫_ℝ := inner_one_pos_of_mem_symmetricCone_ne_zero hy hy0
  set a : ℝ := (⟪(1 : X), xBar⟫_ℝ)⁻¹
  set b : ℝ := (⟪(1 : Y), yBar⟫_ℝ)⁻¹
  have ha : 0 < a := inv_pos.mpr h1x_pos
  have hb : 0 < b := inv_pos.mpr h1y_pos
  have hGax : ‖G (a • xBar)‖ = a := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg ha.le, hnx, mul_one]
  have hHby : ‖H (b • yBar)‖ = b := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg hb.le, hny, mul_one]
  have hfrac : fracObj G H (a • xBar) (b • yBar) = ⟪G xBar, H yBar⟫_ℝ := by
    rw [fracObj_smul_left_smul_right G H ha hb, fracObj_apply, hnx, hny, mul_one, div_one]
  have hx_sp := inv_inner_one_smul_mem_spectraplex hx hx0
  have hy_sp := inv_inner_one_smul_mem_spectraplex hy hy0
  rw [isMaxfracStationary_iff hG hH]
  have hX_eq : ‖H (b • yBar)‖⁻¹ • G.adjoint (H (b • yBar)) -
      (fracObj G H (a • xBar) (b • yBar) * ‖G (a • xBar)‖⁻¹) • G.adjoint (G (a • xBar)) =
      G.adjoint (H yBar) - ⟪G xBar, H yBar⟫_ℝ • G.adjoint (G xBar) := by
    rw [hGax, hHby, hfrac, map_smul, map_smul, map_smul, map_smul, smul_smul,
      inv_mul_cancel₀ hb.ne', one_smul, smul_smul, mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]
  have hY_eq : ‖G (a • xBar)‖⁻¹ • H.adjoint (G (a • xBar)) -
      (fracObj G H (a • xBar) (b • yBar) * ‖H (b • yBar)‖⁻¹) • H.adjoint (H (b • yBar)) =
      H.adjoint (G xBar) - ⟪G xBar, H yBar⟫_ℝ • H.adjoint (H yBar) := by
    rw [hGax, hHby, hfrac, map_smul, map_smul, map_smul, map_smul, smul_smul,
      inv_mul_cancel₀ ha.ne', one_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hb.ne', mul_one]
  refine ⟨hx_sp.1, ?_, ?_, hy_sp.1, ?_, ?_, hx_sp.2, hy_sp.2⟩
  · rwa [hX_eq]
  · rw [hX_eq, real_inner_smul_left, horth_x, mul_zero]
  · rwa [hY_eq]
  · rw [hY_eq, real_inner_smul_left, horth_y, mul_zero]

/-- Converse stationarity part of `Theorem 2`: if `(xTilde, yTilde)` is a
stationary point of `\eqref{maxfrac}`, then `(‖G xTilde‖⁻¹ • xTilde, ‖H yTilde‖⁻¹ • yTilde)` is a
stationary point of `\eqref{maxpol}`. -/
theorem IsMaxfracStationary.to_maxpol {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V}
    {P Q : ProperCone ℝ V} (hG : IsLiscRep G P) (hH : IsLiscRep H Q)
    {xTilde : X} {yTilde : Y} (hstat : IsMaxfracStationary G H xTilde yTilde) :
    IsMaxpolStationary G H (‖G xTilde‖⁻¹ • xTilde) (‖H yTilde‖⁻¹ • yTilde) := by
  rw [isMaxfracStationary_iff hG hH] at hstat
  rcases hstat with ⟨hx, hdX, horth_x, hy, hdY, horth_y, h1x, h1y⟩
  have hGx : G xTilde ≠ 0 := map_ne_zero_of_mem_spectraplex hG ⟨hx, h1x⟩
  have hHy : H yTilde ≠ 0 := map_ne_zero_of_mem_spectraplex hH ⟨hy, h1y⟩
  have hn1_pos : 0 < ‖G xTilde‖ := norm_pos_iff.mpr hGx
  have hn2_pos : 0 < ‖H yTilde‖ := norm_pos_iff.mpr hHy
  have ha : 0 < ‖G xTilde‖⁻¹ := inv_pos.mpr hn1_pos
  have hb : 0 < ‖H yTilde‖⁻¹ := inv_pos.mpr hn2_pos
  have hnx : ‖G (‖G xTilde‖⁻¹ • xTilde)‖ = 1 := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg ha.le, inv_mul_cancel₀ hn1_pos.ne']
  have hny : ‖H (‖H yTilde‖⁻¹ • yTilde)‖ = 1 := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg hb.le, inv_mul_cancel₀ hn2_pos.ne']
  have hinner : ⟪G (‖G xTilde‖⁻¹ • xTilde), H (‖H yTilde‖⁻¹ • yTilde)⟫_ℝ =
      fracObj G H xTilde yTilde := by
    rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_right, fracObj_apply]
    field_simp [hn1_pos.ne', hn2_pos.ne']
  have hX_eq : G.adjoint (H (‖H yTilde‖⁻¹ • yTilde)) -
      ⟪G (‖G xTilde‖⁻¹ • xTilde), H (‖H yTilde‖⁻¹ • yTilde)⟫_ℝ •
        G.adjoint (G (‖G xTilde‖⁻¹ • xTilde)) =
      ‖H yTilde‖⁻¹ • G.adjoint (H yTilde) -
        (fracObj G H xTilde yTilde * ‖G xTilde‖⁻¹) • G.adjoint (G xTilde) := by
    rw [hinner, map_smul, map_smul, map_smul, map_smul, smul_smul]
  have hY_eq : H.adjoint (G (‖G xTilde‖⁻¹ • xTilde)) -
      ⟪G (‖G xTilde‖⁻¹ • xTilde), H (‖H yTilde‖⁻¹ • yTilde)⟫_ℝ •
        H.adjoint (H (‖H yTilde‖⁻¹ • yTilde)) =
      ‖G xTilde‖⁻¹ • H.adjoint (G xTilde) -
        (fracObj G H xTilde yTilde * ‖H yTilde‖⁻¹) • H.adjoint (H yTilde) := by
    rw [hinner, map_smul, map_smul, map_smul, map_smul, smul_smul]
  rw [isMaxpolStationary_iff]
  refine ⟨(symmetricCone X).smul_mem hx ha.le, ?_, ?_, (symmetricCone Y).smul_mem hy hb.le,
    ?_, ?_, hnx, hny⟩
  · rwa [hX_eq]
  · rw [hX_eq, real_inner_smul_left, horth_x, mul_zero]
  · rwa [hY_eq]
  · rw [hY_eq, real_inner_smul_left, horth_y, mul_zero]

/-- Forward stationarity part of `Corollary 2`: every stationary point
`(xTilde, yTilde)` of `\eqref{maxfrac}` induces a critical pair
`(‖G xTilde‖⁻¹ • G xTilde, ‖H yTilde‖⁻¹ • H yTilde)` of `(P, Q)`. -/
theorem IsMaxfracStationary.isCriticalPair {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V}
    {P Q : ProperCone ℝ V} (hG : IsLiscRep G P) (hH : IsLiscRep H Q)
    {xTilde : X} {yTilde : Y} (hstat : IsMaxfracStationary G H xTilde yTilde) :
    IsCriticalPair P Q (‖G xTilde‖⁻¹ • G xTilde) (‖H yTilde‖⁻¹ • H yTilde) := by
  simpa only [map_smul] using (hstat.to_maxpol hG hH).isCriticalPair hG hH

/-- Converse stationarity part of `Corollary 2`: every critical pair
`(u, v)` of `(P, Q)` lifts to a stationary point `(xTilde, yTilde)` of `\eqref{maxfrac}` with
`u = ‖G xTilde‖⁻¹ • G xTilde` and `v = ‖H yTilde‖⁻¹ • H yTilde`. -/
theorem exists_isMaxfracStationary_of_isCriticalPair {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V}
    {P Q : ProperCone ℝ V} (hG : IsLiscRep G P) (hH : IsLiscRep H Q) {u v : V}
    (hcrit : IsCriticalPair P Q u v) :
    ∃ xTilde : X, ∃ yTilde : Y, IsMaxfracStationary G H xTilde yTilde ∧
      u = ‖G xTilde‖⁻¹ • G xTilde ∧ v = ‖H yTilde‖⁻¹ • H yTilde := by
  obtain ⟨xBar, yBar, hstat, rfl, rfl⟩ := exists_isMaxpolStationary_of_isCriticalPair hG hH hcrit
  have hstat_f := hstat.to_maxfrac hG hH
  rw [isMaxpolStationary_iff] at hstat
  refine ⟨(⟪(1 : X), xBar⟫_ℝ)⁻¹ • xBar, (⟪(1 : Y), yBar⟫_ℝ)⁻¹ • yBar, hstat_f, ?_, ?_⟩
  · exact (map_smul_inv_inner_one_eq_self hstat.1 hstat.2.2.2.2.2.2.1).symm
  · exact (map_smul_inv_inner_one_eq_self hstat.2.2.2.1 hstat.2.2.2.2.2.2.2).symm

end MaxfracLemma4Theorem2Cor2

section MaxfracTheorem2Solutions

variable {X Y V : Type*}
  [CommJordan.EuclideanJordanAlgebra X] [FiniteDimensional ℝ X]
  [CommJordan.EuclideanJordanAlgebra Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Forward optimality part of `Theorem 2`: if `(xBar, yBar)` is a global
solution of `\eqref{maxpol}`, then `((⟪1, xBar⟫_ℝ)⁻¹ • xBar, (⟪1, yBar⟫_ℝ)⁻¹ • yBar)` is a global
solution of `\eqref{maxfrac}`. -/
theorem IsMaxpolSolution.to_maxfrac {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V}
    {P Q : ProperCone ℝ V} (hG : IsLiscRep G P) (hH : IsLiscRep H Q)
    {xBar : X} {yBar : Y} (hsol : IsMaxpolSolution G H xBar yBar) :
    IsMaxfracSolution G H ((⟪(1 : X), xBar⟫_ℝ)⁻¹ • xBar) ((⟪(1 : Y), yBar⟫_ℝ)⁻¹ • yBar) := by
  rw [isMaxpolSolution_iff, isMaxpolFeasible_iff] at hsol
  rcases hsol with ⟨⟨hx, hnx, hy, hny⟩, hmin⟩
  have hx0 : xBar ≠ 0 := fun h0 ↦ by simp [h0] at hnx
  have hy0 : yBar ≠ 0 := fun h0 ↦ by simp [h0] at hny
  have ha : 0 < (⟪(1 : X), xBar⟫_ℝ)⁻¹ :=
    inv_pos.mpr (inner_one_pos_of_mem_symmetricCone_ne_zero hx hx0)
  have hb : 0 < (⟪(1 : Y), yBar⟫_ℝ)⁻¹ :=
    inv_pos.mpr (inner_one_pos_of_mem_symmetricCone_ne_zero hy hy0)
  refine isMaxfracSolution_iff.mpr
    ⟨⟨inv_inner_one_smul_mem_spectraplex hx hx0, inv_inner_one_smul_mem_spectraplex hy hy0⟩, ?_⟩
  intro q hq
  rw [mem_spectraplexProd_iff] at hq
  have hGq : G q.1 ≠ 0 := map_ne_zero_of_mem_spectraplex hG hq.1
  have hHq : H q.2 ≠ 0 := map_ne_zero_of_mem_spectraplex hH hq.2
  have hq1_pos : 0 < ‖G q.1‖ := norm_pos_iff.mpr hGq
  have hq2_pos : 0 < ‖H q.2‖ := norm_pos_iff.mpr hHq
  have hq_feas : (‖G q.1‖⁻¹ • q.1, ‖H q.2‖⁻¹ • q.2) ∈ maxpolFeasibleSet G H := by
    rw [mem_maxpolFeasibleSet_iff]
    refine ⟨(symmetricCone X).smul_mem hq.1.1 (inv_nonneg.mpr hq1_pos.le), ?_,
      (symmetricCone Y).smul_mem hq.2.1 (inv_nonneg.mpr hq2_pos.le), ?_⟩
    · rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hq1_pos.le),
        inv_mul_cancel₀ hq1_pos.ne']
    · rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hq2_pos.le),
        inv_mul_cancel₀ hq2_pos.ne']
  have hle : ⟪G xBar, H yBar⟫_ℝ ≤ ⟪G (‖G q.1‖⁻¹ • q.1), H (‖H q.2‖⁻¹ • q.2)⟫_ℝ := hmin hq_feas
  change fracObj G H ((⟪(1 : X), xBar⟫_ℝ)⁻¹ • xBar) ((⟪(1 : Y), yBar⟫_ℝ)⁻¹ • yBar) ≤
    fracObj G H q.1 q.2
  rw [fracObj_smul_left_smul_right G H ha hb, fracObj_apply, hnx, hny, mul_one, div_one]
  simpa only [fracObj_apply, map_smul, real_inner_smul_left, real_inner_smul_right,
    div_eq_inv_mul, mul_inv_rev, mul_assoc] using hle

/-- Converse optimality part of `Theorem 2`: if `(xTilde, yTilde)` is a global
solution of `\eqref{maxfrac}`, then `(‖G xTilde‖⁻¹ • xTilde, ‖H yTilde‖⁻¹ • yTilde)` is a global
solution of `\eqref{maxpol}`. -/
theorem IsMaxfracSolution.to_maxpol {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V}
    {P Q : ProperCone ℝ V} (hG : IsLiscRep G P) (hH : IsLiscRep H Q)
    {xTilde : X} {yTilde : Y} (hsol : IsMaxfracSolution G H xTilde yTilde) :
    IsMaxpolSolution G H (‖G xTilde‖⁻¹ • xTilde) (‖H yTilde‖⁻¹ • yTilde) := by
  rw [isMaxfracSolution_iff] at hsol
  rcases hsol with ⟨⟨hx, hy⟩, hmin⟩
  have hGx : G xTilde ≠ 0 := map_ne_zero_of_mem_spectraplex hG hx
  have hHy : H yTilde ≠ 0 := map_ne_zero_of_mem_spectraplex hH hy
  have hn1_pos : 0 < ‖G xTilde‖ := norm_pos_iff.mpr hGx
  have hn2_pos : 0 < ‖H yTilde‖ := norm_pos_iff.mpr hHy
  have hnx : ‖G (‖G xTilde‖⁻¹ • xTilde)‖ = 1 := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn1_pos.le),
      inv_mul_cancel₀ hn1_pos.ne']
  have hny : ‖H (‖H yTilde‖⁻¹ • yTilde)‖ = 1 := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn2_pos.le),
      inv_mul_cancel₀ hn2_pos.ne']
  refine isMaxpolSolution_iff.mpr ⟨isMaxpolFeasible_iff.mpr
    ⟨(symmetricCone X).smul_mem hx.1 (inv_nonneg.mpr hn1_pos.le), hnx,
      (symmetricCone Y).smul_mem hy.1 (inv_nonneg.mpr hn2_pos.le), hny⟩, ?_⟩
  intro q hq
  rw [mem_maxpolFeasibleSet_iff] at hq
  rcases hq with ⟨hqx, hqnx, hqy, hqny⟩
  have hqx0 : q.1 ≠ 0 := fun h0 ↦ by simp [h0] at hqnx
  have hqy0 : q.2 ≠ 0 := fun h0 ↦ by simp [h0] at hqny
  have ha : 0 < (⟪(1 : X), q.1⟫_ℝ)⁻¹ :=
    inv_pos.mpr (inner_one_pos_of_mem_symmetricCone_ne_zero hqx hqx0)
  have hb : 0 < (⟪(1 : Y), q.2⟫_ℝ)⁻¹ :=
    inv_pos.mpr (inner_one_pos_of_mem_symmetricCone_ne_zero hqy hqy0)
  have hq_sp : ((⟪(1 : X), q.1⟫_ℝ)⁻¹ • q.1, (⟪(1 : Y), q.2⟫_ℝ)⁻¹ • q.2) ∈ spectraplexProd X Y :=
    ⟨inv_inner_one_smul_mem_spectraplex hqx hqx0, inv_inner_one_smul_mem_spectraplex hqy hqy0⟩
  have hle : fracObj G H xTilde yTilde ≤
      fracObj G H ((⟪(1 : X), q.1⟫_ℝ)⁻¹ • q.1) ((⟪(1 : Y), q.2⟫_ℝ)⁻¹ • q.2) := hmin hq_sp
  have hq_val : fracObj G H ((⟪(1 : X), q.1⟫_ℝ)⁻¹ • q.1) ((⟪(1 : Y), q.2⟫_ℝ)⁻¹ • q.2) =
      ⟪G q.1, H q.2⟫_ℝ := by
    rw [fracObj_smul_left_smul_right G H ha hb, fracObj_apply, hqnx, hqny, mul_one, div_one]
  rw [hq_val] at hle
  change ⟪G (‖G xTilde‖⁻¹ • xTilde), H (‖H yTilde‖⁻¹ • yTilde)⟫_ℝ ≤ ⟪G q.1, H q.2⟫_ℝ
  have heq : ⟪G (‖G xTilde‖⁻¹ • xTilde), H (‖H yTilde‖⁻¹ • yTilde)⟫_ℝ =
      fracObj G H xTilde yTilde := by
    rw [map_smul, map_smul, real_inner_smul_left, real_inner_smul_right, fracObj_apply]
    field_simp [hn1_pos.ne', hn2_pos.ne']
  exact heq ▸ hle

/-- Image equality linking the fractional objective on `spectraplexProd X Y` and the inner product
on `unitSliceProd P Q`. -/
theorem image_fracObj_spectraplexProd_eq_inner_unitSliceProd
    {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V} {P Q : ProperCone ℝ V}
    (hG : IsLiscRep G P) (hH : IsLiscRep H Q) :
    (fun p : X × Y ↦ fracObj G H p.1 p.2) '' spectraplexProd X Y =
      (fun p : V × V ↦ ⟪p.1, p.2⟫_ℝ) '' unitSliceProd P Q := by
  ext t
  simp only [Set.mem_image, Prod.exists, mem_spectraplexProd_iff]
  constructor
  · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩
    have hGx : G x ≠ 0 := map_ne_zero_of_mem_spectraplex hG hx
    have hHy : H y ≠ 0 := map_ne_zero_of_mem_spectraplex hH hy
    have hn1 : 0 < ‖G x‖ := norm_pos_iff.mpr hGx
    have hn2 : 0 < ‖H y‖ := norm_pos_iff.mpr hHy
    refine ⟨‖G x‖⁻¹ • G x, ‖H y‖⁻¹ • H y,
      ⟨(norm_inv_smul_mem_unitSlice (hG.map_mem hx.1) hGx).1,
       (norm_inv_smul_mem_unitSlice (hH.map_mem hy.1) hHy).1⟩, ?_⟩
    rw [real_inner_smul_left, real_inner_smul_right, fracObj_apply]
    field_simp [hn1.ne', hn2.ne']
  · rintro ⟨u, v, huv, rfl⟩
    rw [← image_maxpolFeasibleSet_eq_unitSliceProd hG hH] at huv
    obtain ⟨⟨x, y⟩, hxy, huv_eq⟩ := huv
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp huv_eq
    rw [mem_maxpolFeasibleSet_iff] at hxy
    rcases hxy with ⟨hx, hnx, hy, hny⟩
    have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hnx
    have hy0 : y ≠ 0 := fun h0 ↦ by simp [h0] at hny
    have ha : 0 < (⟪(1 : X), x⟫_ℝ)⁻¹ :=
      inv_pos.mpr (inner_one_pos_of_mem_symmetricCone_ne_zero hx hx0)
    have hb : 0 < (⟪(1 : Y), y⟫_ℝ)⁻¹ :=
      inv_pos.mpr (inner_one_pos_of_mem_symmetricCone_ne_zero hy hy0)
    refine ⟨(⟪(1 : X), x⟫_ℝ)⁻¹ • x, (⟪(1 : Y), y⟫_ℝ)⁻¹ • y,
      ⟨inv_inner_one_smul_mem_spectraplex hx hx0, inv_inner_one_smul_mem_spectraplex hy hy0⟩, ?_⟩
    rw [fracObj_smul_left_smul_right G H ha hb, fracObj_apply, hnx, hny, mul_one, div_one]

/-- Cosine identity `\eqref{maxfrac}`: under LISC representations `hG : IsLiscRep G P` and
`hH : IsLiscRep H Q` of nonzero cones `P ≠ ⊥` and `Q ≠ ⊥`, `Real.cos (maxAngle P Q)` equals the
infimum of `fracObj G H p.1 p.2` over `spectraplexProd X Y`. -/
theorem cos_maxAngle_eq_sInf_fracObj {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V}
    {P Q : ProperCone ℝ V} (hG : IsLiscRep G P) (hH : IsLiscRep H Q)
    (hP : P ≠ ⊥) (hQ : Q ≠ ⊥) :
    Real.cos (maxAngle P Q) =
      sInf ((fun p : X × Y ↦ fracObj G H p.1 p.2) '' spectraplexProd X Y) := by
  rw [cos_maxAngle hP hQ, image_fracObj_spectraplexProd_eq_inner_unitSliceProd hG hH]

/-- Forward optimality part of `Corollary 2`: every global solution
`(xTilde, yTilde)` of `\eqref{maxfrac}` induces an antipodal pair
`(‖G xTilde‖⁻¹ • G xTilde, ‖H yTilde‖⁻¹ • H yTilde)` of `(P, Q)`. -/
theorem IsMaxfracSolution.isAntipodalPair {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V}
    {P Q : ProperCone ℝ V} (hG : IsLiscRep G P) (hH : IsLiscRep H Q)
    {xTilde : X} {yTilde : Y} (hsol : IsMaxfracSolution G H xTilde yTilde) :
    IsAntipodalPair P Q (‖G xTilde‖⁻¹ • G xTilde) (‖H yTilde‖⁻¹ • H yTilde) := by
  simpa only [map_smul] using (hsol.to_maxpol hG hH).isAntipodalPair hG hH

/-- Global solution existence for the fractional LISC program `\eqref{maxfrac}` when `P ≠ ⊥` and
`Q ≠ ⊥`. -/
theorem exists_isMaxfracSolution [FiniteDimensional ℝ V] {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V}
    {P Q : ProperCone ℝ V} (hG : IsLiscRep G P) (hH : IsLiscRep H Q)
    (hP : P ≠ ⊥) (hQ : Q ≠ ⊥) :
    ∃ x : X, ∃ y : Y, IsMaxfracSolution G H x y := by
  obtain ⟨u, v, hant⟩ := exists_isAntipodalPair hP hQ
  obtain ⟨xBar, yBar, hsol, _, _⟩ := exists_isMaxpolSolution_of_isAntipodalPair hG hH hant
  exact ⟨_, _, hsol.to_maxfrac hG hH⟩

/-- Converse optimality part of `Corollary 2`: every antipodal pair
`(u, v)` of `(P, Q)` lifts to a global solution `(xTilde, yTilde)` of `\eqref{maxfrac}` with
`u = ‖G xTilde‖⁻¹ • G xTilde` and `v = ‖H yTilde‖⁻¹ • H yTilde`. -/
theorem exists_isMaxfracSolution_of_isAntipodalPair {G : X →ₗ[ℝ] V} {H : Y →ₗ[ℝ] V}
    {P Q : ProperCone ℝ V} (hG : IsLiscRep G P) (hH : IsLiscRep H Q) {u v : V}
    (hant : IsAntipodalPair P Q u v) :
    ∃ xTilde : X, ∃ yTilde : Y, IsMaxfracSolution G H xTilde yTilde ∧
      u = ‖G xTilde‖⁻¹ • G xTilde ∧ v = ‖H yTilde‖⁻¹ • H yTilde := by
  obtain ⟨xBar, yBar, hsol, rfl, rfl⟩ := exists_isMaxpolSolution_of_isAntipodalPair hG hH hant
  have hsol_f := hsol.to_maxfrac hG hH
  rw [isMaxpolSolution_iff, isMaxpolFeasible_iff] at hsol
  have hfeas := hsol.1
  refine ⟨(⟪(1 : X), xBar⟫_ℝ)⁻¹ • xBar, (⟪(1 : Y), yBar⟫_ℝ)⁻¹ • yBar, hsol_f, ?_, ?_⟩
  · exact (map_smul_inv_inner_one_eq_self hfeas.1 hfeas.2.1).symm
  · exact (map_smul_inv_inner_one_eq_self hfeas.2.2.1 hfeas.2.2.2).symm

end MaxfracTheorem2Solutions

end Papers.arxiv_2310_00081
