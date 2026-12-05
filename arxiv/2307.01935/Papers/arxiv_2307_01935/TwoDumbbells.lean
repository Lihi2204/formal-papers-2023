module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jodin Morey, "Relative Equilibria of
   Dumbbells Orbiting in a Planar Newtonian Gravitational System", arXiv:2307.01935v1,
   https://arxiv.org/abs/2307.01935. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2307_01935.AmendedPotential
public import Papers.arxiv_2307_01935.PerpendicularBisector

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Planar Two-Dumbbell Problem: Kinematics, Amended Potential, EOMs, and Linearization

Formalization of Chapter 5, Sections 5.1–5.3 of Jodin Morey, *Relative Equilibria of Dumbbells
Orbiting in a Planar Newtonian Gravitational System* (`arXiv:2307.01935v1`, lines 882–1033),
proved under standard Lean axioms.

## Main declarations

`TwoDumbbells`, `TwoDumbbells.ofRatios`, `TwoDumbbells.equalMass`, `TwoDumbbells.moi₁`,
`TwoDumbbells.moi₂`, `TwoDumbbells.moiSum`, `TwoDumbbells.pos₁`, `TwoDumbbells.pos₂`,
`TwoDumbbells.toDumbbell₁`, `TwoDumbbells.toDumbbell₂`, `TwoDumbbells.distSq2DB`,
`TwoDumbbells.dist2DB`, `TwoDumbbells.unreducedKinetic_eq`, `TwoDumbbells.potential2DB`,
`TwoDumbbells.cyclicLagrangian2DB`, `TwoDumbbells.amendedPotential2DB`,
`TwoDumbbells.collisionFreeSet2DB`, `TwoDumbbells.angMomSq2DB`,
`TwoDumbbells.deriv_amendedPotential2DB_r`, `TwoDumbbells.angularReq₁_eq_zero_iff`,
`TwoDumbbells.angularReq₂_eq_zero_iff`, `TwoDumbbells.coordHessian_amendedPotential2DB_00_at_re`,
`TwoDumbbells.reducedEOMs_equiv`, `linearizedMatrix2DB`, `charPolyC2_2DB`, `charPolyC1_2DB`,
`charPolyC0_2DB`, `linearizedMatrix2DB_charpoly`, `cubicDiscr_monic_eq`,
`sextic_purelyImaginary_roots_iff`, `sextic_distinct_purelyImaginary_roots_iff`,
`paper_charpoly_and_discr_counterexample`, `paper_cubicDiscr_counterexample`.

In Section 5.3 (lines 1025–1027), the printed `c₁` and `c₀` replace mixed partials `∂²_{r,θᵢ} V`
with diagonal partials `∂²_{θᵢ} V`, and the printed cubic discriminant writes `-4 c₁²` instead of
`-4 c₁³`. Repaired statements and counterexamples are proved below.
-/

@[expose] public section

namespace Papers.arxiv_2307_01935

open Filter Matrix Polynomial Set
open scoped Topology BigOperators

/-! ### 1. Nontrivial Planar Two-Dumbbell Pair & Scaled Moments of Inertia -/

/-- A nontrivial planar pair of massless-rod dumbbells normalized to `M₁ + M₂ = 1`,
`x₁₁ + x₁₂ = 1`, `x₂₁ + x₂₂ = 1`, and `ℓ₁ + ℓ₂ = 1` (Section 5.1, `arXiv:2307.01935v1`). -/
@[ext] structure TwoDumbbells where
  /-- Mass fraction `M₁`. -/ M₁ : ℝ
  /-- Mass fraction `M₂`. -/ M₂ : ℝ
  /-- Endpoint mass fraction `x₁₁`. -/ x₁₁ : ℝ
  /-- Endpoint mass fraction `x₁₂`. -/ x₁₂ : ℝ
  /-- Endpoint mass fraction `x₂₁`. -/ x₂₁ : ℝ
  /-- Endpoint mass fraction `x₂₂`. -/ x₂₂ : ℝ
  /-- Rod length `ℓ₁`. -/ ℓ₁ : ℝ
  /-- Rod length `ℓ₂`. -/ ℓ₂ : ℝ
  /-- `0 < M₁`. -/ hM₁ : 0 < M₁
  /-- `0 < M₂`. -/ hM₂ : 0 < M₂
  /-- `M₁ + M₂ = 1`. -/ hM_sum : M₁ + M₂ = 1
  /-- `0 < x₁₁`. -/ hx₁₁ : 0 < x₁₁
  /-- `0 < x₁₂`. -/ hx₁₂ : 0 < x₁₂
  /-- `x₁₁ + x₁₂ = 1`. -/ hx₁_sum : x₁₁ + x₁₂ = 1
  /-- `0 < x₂₁`. -/ hx₂₁ : 0 < x₂₁
  /-- `0 < x₂₂`. -/ hx₂₂ : 0 < x₂₂
  /-- `x₂₁ + x₂₂ = 1`. -/ hx₂_sum : x₂₁ + x₂₂ = 1
  /-- `0 < ℓ₁`. -/ hℓ₁ : 0 < ℓ₁
  /-- `0 < ℓ₂`. -/ hℓ₂ : 0 < ℓ₂
  /-- `ℓ₁ + ℓ₂ = 1`. -/ hℓ_sum : ℓ₁ + ℓ₂ = 1

namespace TwoDumbbells

/-- Construct `TwoDumbbells` from independent ratios `M₁, x₁₁, x₂₁, ℓ₁ ∈ (0, 1)`. -/
def ofRatios (M₁ x₁₁ x₂₁ ℓ₁ : ℝ) (hM₁ : 0 < M₁) (hM₁_lt : M₁ < 1) (hx₁₁ : 0 < x₁₁)
    (hx₁₁_lt : x₁₁ < 1) (hx₂₁ : 0 < x₂₁) (hx₂₁_lt : x₂₁ < 1) (hℓ₁ : 0 < ℓ₁)
    (hℓ₁_lt : ℓ₁ < 1) : TwoDumbbells :=
  ⟨M₁, 1 - M₁, x₁₁, 1 - x₁₁, x₂₁, 1 - x₂₁, ℓ₁, 1 - ℓ₁, hM₁, sub_pos.mpr hM₁_lt,
    add_sub_cancel M₁ 1, hx₁₁, sub_pos.mpr hx₁₁_lt, add_sub_cancel x₁₁ 1, hx₂₁,
    sub_pos.mpr hx₂₁_lt, add_sub_cancel x₂₁ 1, hℓ₁, sub_pos.mpr hℓ₁_lt, add_sub_cancel ℓ₁ 1⟩

/-- Pairwise equal-mass `TwoDumbbells` with `x₁₁ = x₁₂ = x₂₁ = x₂₂ = 1 / 2`. -/
noncomputable def equalMass (M₁ ℓ₁ : ℝ) (hM₁ : 0 < M₁) (hM₁_lt : M₁ < 1) (hℓ₁ : 0 < ℓ₁)
    (hℓ₁_lt : ℓ₁ < 1) : TwoDumbbells := ofRatios M₁ (1 / 2) (1 / 2) ℓ₁ hM₁ hM₁_lt
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) hℓ₁ hℓ₁_lt
section EqualMassSimp
variable {a b : ℝ} (h₁ : 0 < a) (h₂ : a < 1) (h₃ : 0 < b) (h₄ : b < 1)
@[simp] lemma equalMass_M₁ : (equalMass a b h₁ h₂ h₃ h₄).M₁ = a := rfl
@[simp] lemma equalMass_M₂ : (equalMass a b h₁ h₂ h₃ h₄).M₂ = 1 - a := rfl
@[simp] lemma equalMass_x₁₁ : (equalMass a b h₁ h₂ h₃ h₄).x₁₁ = 1 / 2 := rfl
@[simp] lemma equalMass_x₁₂ : (equalMass a b h₁ h₂ h₃ h₄).x₁₂ = 1 / 2 := by
  unfold equalMass ofRatios; norm_num
@[simp] lemma equalMass_x₂₁ : (equalMass a b h₁ h₂ h₃ h₄).x₂₁ = 1 / 2 := rfl
@[simp] lemma equalMass_x₂₂ : (equalMass a b h₁ h₂ h₃ h₄).x₂₂ = 1 / 2 := by
  unfold equalMass ofRatios; norm_num
@[simp] lemma equalMass_ℓ₁ : (equalMass a b h₁ h₂ h₃ h₄).ℓ₁ = b := rfl
@[simp] lemma equalMass_ℓ₂ : (equalMass a b h₁ h₂ h₃ h₄).ℓ₂ = 1 - b := rfl
end EqualMassSimp
variable (S : TwoDumbbells)
/-- Scaled moment of inertia `B₁ = x₁₁ x₁₂ / M₂ * ℓ₁²` (`\label{eq:2DB_MomOfInertExpressions}`). -/
noncomputable def moi₁ : ℝ := S.x₁₁ * S.x₁₂ / S.M₂ * S.ℓ₁ ^ 2
/-- Scaled moment of inertia `B₂ = x₂₁ x₂₂ / M₁ * ℓ₂²` (`\label{eq:2DB_MomOfInertExpressions}`). -/
noncomputable def moi₂ : ℝ := S.x₂₁ * S.x₂₂ / S.M₁ * S.ℓ₂ ^ 2
/-- Total scaled internal moment of inertia `B₁ + B₂`. -/
noncomputable def moiSum : ℝ := S.moi₁ + S.moi₂
theorem moi₁_def : S.moi₁ = S.x₁₁ * S.x₁₂ / S.M₂ * S.ℓ₁ ^ 2 := rfl
theorem moi₂_def : S.moi₂ = S.x₂₁ * S.x₂₂ / S.M₁ * S.ℓ₂ ^ 2 := rfl
theorem moiSum_def : S.moiSum = S.moi₁ + S.moi₂ := rfl
theorem moi₁_pos : 0 < S.moi₁ :=
  mul_pos (div_pos (mul_pos S.hx₁₁ S.hx₁₂) S.hM₂) (sq_pos_of_pos S.hℓ₁)
theorem moi₂_pos : 0 < S.moi₂ :=
  mul_pos (div_pos (mul_pos S.hx₂₁ S.hx₂₂) S.hM₁) (sq_pos_of_pos S.hℓ₂)
theorem moiSum_pos : 0 < S.moiSum := add_pos S.moi₁_pos S.moi₂_pos
theorem rotInertia_pos (r : ℝ) : 0 < r ^ 2 + S.moiSum := by linarith [sq_nonneg r, S.moiSum_pos]

/-! ### 2. Positions, Centers of Mass, Distances & Bridge to `PerpendicularBisector` -/

/-- Unit planar vector `(cos α, sin α)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def unitVec2DB (α : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos α, Real.sin α]
@[simp] lemma norm_unitVec2DB (α : ℝ) : ‖unitVec2DB α‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [unitVec2DB]
/-- Signed endpoint offsets `[-x₁₂ ℓ₁, x₁₁ ℓ₁]` along dumbbell 1. -/
def rodOffset₁ : Fin 2 → ℝ := ![-S.x₁₂ * S.ℓ₁, S.x₁₁ * S.ℓ₁]
/-- Signed endpoint offsets `[-x₂₂ ℓ₂, x₂₁ ℓ₂]` along dumbbell 2. -/
def rodOffset₂ : Fin 2 → ℝ := ![-S.x₂₂ * S.ℓ₂, S.x₂₁ * S.ℓ₂]
/-- Endpoint mass fractions `[x₁₁, x₁₂]` of dumbbell 1. -/
def massRatio₁ : Fin 2 → ℝ := ![S.x₁₁, S.x₁₂]
/-- Endpoint mass fractions `[x₂₁, x₂₂]` of dumbbell 2. -/
def massRatio₂ : Fin 2 → ℝ := ![S.x₂₁, S.x₂₂]
@[simp] lemma rodOffset₁_zero : S.rodOffset₁ 0 = -S.x₁₂ * S.ℓ₁ := rfl
@[simp] lemma rodOffset₁_one : S.rodOffset₁ 1 = S.x₁₁ * S.ℓ₁ := rfl
@[simp] lemma rodOffset₂_zero : S.rodOffset₂ 0 = -S.x₂₂ * S.ℓ₂ := rfl
@[simp] lemma rodOffset₂_one : S.rodOffset₂ 1 = S.x₂₁ * S.ℓ₂ := rfl
@[simp] lemma massRatio₁_zero : S.massRatio₁ 0 = S.x₁₁ := rfl
@[simp] lemma massRatio₁_one : S.massRatio₁ 1 = S.x₁₂ := rfl
@[simp] lemma massRatio₂_zero : S.massRatio₂ 0 = S.x₂₁ := rfl
@[simp] lemma massRatio₂_one : S.massRatio₂ 1 = S.x₂₂ := rfl
/-- Endpoint position `r_{1,u}` of dumbbell 1 in `EuclideanSpace ℝ (Fin 2)` (line 885). -/
noncomputable def pos₁ (u : Fin 2) (r φ θ₁ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  -(S.M₂ * r) • unitVec2DB φ + S.rodOffset₁ u • unitVec2DB (φ + θ₁)
/-- Endpoint position `r_{2,v}` of dumbbell 2 in `EuclideanSpace ℝ (Fin 2)` (line 885). -/
noncomputable def pos₂ (v : Fin 2) (r φ θ₂ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (S.M₁ * r) • unitVec2DB φ + S.rodOffset₂ v • unitVec2DB (φ + θ₂)
theorem norm_pos₁_sub (r φ θ₁ : ℝ) : ‖S.pos₁ 1 r φ θ₁ - S.pos₁ 0 r φ θ₁‖ = S.ℓ₁ := by
  rw [show S.pos₁ 1 r φ θ₁ - S.pos₁ 0 r φ θ₁ = S.ℓ₁ • unitVec2DB (φ + θ₁) by
    simp only [pos₁, rodOffset₁_one, rodOffset₁_zero, add_sub_add_left_eq_sub, ← sub_smul]
    congr 1; linear_combination S.ℓ₁ * S.hx₁_sum,
    norm_smul, Real.norm_of_nonneg S.hℓ₁.le, norm_unitVec2DB, mul_one]
theorem norm_pos₂_sub (r φ θ₂ : ℝ) : ‖S.pos₂ 1 r φ θ₂ - S.pos₂ 0 r φ θ₂‖ = S.ℓ₂ := by
  rw [show S.pos₂ 1 r φ θ₂ - S.pos₂ 0 r φ θ₂ = S.ℓ₂ • unitVec2DB (φ + θ₂) by
    simp only [pos₂, rodOffset₂_one, rodOffset₂_zero, add_sub_add_left_eq_sub, ← sub_smul]
    congr 1; linear_combination S.ℓ₂ * S.hx₂_sum,
    norm_smul, Real.norm_of_nonneg S.hℓ₂.le, norm_unitVec2DB, mul_one]
theorem pos₁_zero_ne_one (r φ θ₁ : ℝ) : S.pos₁ 0 r φ θ₁ ≠ S.pos₁ 1 r φ θ₁ := fun h ↦ by
  have h0 := S.norm_pos₁_sub r φ θ₁; rw [h, sub_self, norm_zero] at h0; exact S.hℓ₁.ne h0
theorem pos₂_zero_ne_one (r φ θ₂ : ℝ) : S.pos₂ 0 r φ θ₂ ≠ S.pos₂ 1 r φ θ₂ := fun h ↦ by
  have h0 := S.norm_pos₂_sub r φ θ₂; rw [h, sub_self, norm_zero] at h0; exact S.hℓ₂.ne h0
theorem totalCenterOfMass_eq_zero (r φ θ₁ θ₂ : ℝ) :
    ∑ u : Fin 2, (S.M₁ * S.massRatio₁ u) • S.pos₁ u r φ θ₁ +
      ∑ v : Fin 2, (S.M₂ * S.massRatio₂ v) • S.pos₂ v r φ θ₂ = 0 := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two]; ext i
  simp only [pos₁, pos₂, massRatio₁_zero, massRatio₁_one, massRatio₂_zero, massRatio₂_one,
    rodOffset₁_zero, rodOffset₁_one, rodOffset₂_zero, rodOffset₂_one, PiLp.add_apply,
    PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
  linear_combination (-S.M₁ * S.M₂ * r * unitVec2DB φ i) * (S.hx₁_sum - S.hx₂_sum)
/-- Bridge to `PerpendicularBisector.Dumbbell` for dumbbell 1. -/
noncomputable def toDumbbell₁ (r φ θ₁ : ℝ) : Dumbbell := ⟨S.pos₁ 0 r φ θ₁, S.pos₁ 1 r φ θ₁,
  S.pos₁_zero_ne_one r φ θ₁, S.M₁, S.x₁₁, S.x₁₂, S.hM₁, S.hx₁₁, S.hx₁₂, S.hx₁_sum⟩
/-- Bridge to `PerpendicularBisector.Dumbbell` for dumbbell 2. -/
noncomputable def toDumbbell₂ (r φ θ₂ : ℝ) : Dumbbell := ⟨S.pos₂ 0 r φ θ₂, S.pos₂ 1 r φ θ₂,
  S.pos₂_zero_ne_one r φ θ₂, S.M₂, S.x₂₁, S.x₂₂, S.hM₂, S.hx₂₁, S.hx₂₂, S.hx₂_sum⟩
/-- Pairwise squared distance `d_{uv}²` (`\label{eq:2DB_Distances}`, line 889). -/
noncomputable def distSq2DB (u v : Fin 2) (r θ₁ θ₂ : ℝ) : ℝ :=
  r ^ 2 - 2 * S.rodOffset₁ u * r * Real.cos θ₁ + 2 * S.rodOffset₂ v * r * Real.cos θ₂ -
    2 * S.rodOffset₁ u * S.rodOffset₂ v * Real.cos (θ₁ - θ₂) + (S.rodOffset₁ u) ^ 2 +
    (S.rodOffset₂ v) ^ 2
/-- Pairwise Euclidean distance `d_{uv} = √(distSq2DB u v)` (`\label{eq:2DB_Distances}`). -/
noncomputable def dist2DB (u v : Fin 2) (r θ₁ θ₂ : ℝ) : ℝ := Real.sqrt (S.distSq2DB u v r θ₁ θ₂)
theorem distSq2DB_def (u v : Fin 2) (r θ₁ θ₂ : ℝ) : S.distSq2DB u v r θ₁ θ₂ =
    r ^ 2 - 2 * S.rodOffset₁ u * r * Real.cos θ₁ + 2 * S.rodOffset₂ v * r * Real.cos θ₂ -
      2 * S.rodOffset₁ u * S.rodOffset₂ v * Real.cos (θ₁ - θ₂) + (S.rodOffset₁ u) ^ 2 +
      (S.rodOffset₂ v) ^ 2 := rfl
theorem dist2DB_def (u v : Fin 2) (r θ₁ θ₂ : ℝ) :
    S.dist2DB u v r θ₁ θ₂ = Real.sqrt (S.distSq2DB u v r θ₁ θ₂) := rfl
@[simp] theorem distSq2DB_00 (r θ₁ θ₂ : ℝ) : S.distSq2DB 0 0 r θ₁ θ₂ =
    r ^ 2 + 2 * S.x₁₂ * S.ℓ₁ * r * Real.cos θ₁ - 2 * S.x₂₂ * S.ℓ₂ * r * Real.cos θ₂ -
      2 * S.x₁₂ * S.x₂₂ * S.ℓ₁ * S.ℓ₂ * Real.cos (θ₁ - θ₂) + S.x₁₂ ^ 2 * S.ℓ₁ ^ 2 +
      S.x₂₂ ^ 2 * S.ℓ₂ ^ 2 := by simp only [distSq2DB, rodOffset₁_zero, rodOffset₂_zero]; ring
@[simp] theorem distSq2DB_01 (r θ₁ θ₂ : ℝ) : S.distSq2DB 0 1 r θ₁ θ₂ =
    r ^ 2 + 2 * S.x₁₂ * S.ℓ₁ * r * Real.cos θ₁ + 2 * S.x₂₁ * S.ℓ₂ * r * Real.cos θ₂ +
      2 * S.x₁₂ * S.x₂₁ * S.ℓ₁ * S.ℓ₂ * Real.cos (θ₁ - θ₂) + S.x₁₂ ^ 2 * S.ℓ₁ ^ 2 +
      S.x₂₁ ^ 2 * S.ℓ₂ ^ 2 := by simp only [distSq2DB, rodOffset₁_zero, rodOffset₂_one]; ring
@[simp] theorem distSq2DB_10 (r θ₁ θ₂ : ℝ) : S.distSq2DB 1 0 r θ₁ θ₂ =
    r ^ 2 - 2 * S.x₁₁ * S.ℓ₁ * r * Real.cos θ₁ - 2 * S.x₂₂ * S.ℓ₂ * r * Real.cos θ₂ +
      2 * S.x₁₁ * S.x₂₂ * S.ℓ₁ * S.ℓ₂ * Real.cos (θ₁ - θ₂) + S.x₁₁ ^ 2 * S.ℓ₁ ^ 2 +
      S.x₂₂ ^ 2 * S.ℓ₂ ^ 2 := by simp only [distSq2DB, rodOffset₁_one, rodOffset₂_zero]; ring
@[simp] theorem distSq2DB_11 (r θ₁ θ₂ : ℝ) : S.distSq2DB 1 1 r θ₁ θ₂ =
    r ^ 2 - 2 * S.x₁₁ * S.ℓ₁ * r * Real.cos θ₁ + 2 * S.x₂₁ * S.ℓ₂ * r * Real.cos θ₂ -
      2 * S.x₁₁ * S.x₂₁ * S.ℓ₁ * S.ℓ₂ * Real.cos (θ₁ - θ₂) + S.x₁₁ ^ 2 * S.ℓ₁ ^ 2 +
      S.x₂₁ ^ 2 * S.ℓ₂ ^ 2 := by simp only [distSq2DB, rodOffset₁_one, rodOffset₂_one]; ring
theorem distSq2DB_eq_sum_sq (u v : Fin 2) (r θ₁ θ₂ : ℝ) : S.distSq2DB u v r θ₁ θ₂ =
    (r + S.rodOffset₂ v * Real.cos θ₂ - S.rodOffset₁ u * Real.cos θ₁) ^ 2 +
      (S.rodOffset₂ v * Real.sin θ₂ - S.rodOffset₁ u * Real.sin θ₁) ^ 2 := by
  rw [distSq2DB_def, Real.cos_sub]; linear_combination -(S.rodOffset₁ u) ^ 2 *
    Real.cos_sq_add_sin_sq θ₁ - (S.rodOffset₂ v) ^ 2 * Real.cos_sq_add_sin_sq θ₂
theorem distSq2DB_nonneg (u v : Fin 2) (r θ₁ θ₂ : ℝ) : 0 ≤ S.distSq2DB u v r θ₁ θ₂ := by
  rw [S.distSq2DB_eq_sum_sq]; positivity
@[simp] theorem dist2DB_sq (u v : Fin 2) (r θ₁ θ₂ : ℝ) :
    (S.dist2DB u v r θ₁ θ₂) ^ 2 = S.distSq2DB u v r θ₁ θ₂ :=
  Real.sq_sqrt (S.distSq2DB_nonneg u v r θ₁ θ₂)
theorem norm_pos₂_sub_pos₁ (u v : Fin 2) (r φ θ₁ θ₂ : ℝ) :
    ‖S.pos₂ v r φ θ₂ - S.pos₁ u r φ θ₁‖ = S.dist2DB u v r θ₁ θ₂ := by
  rw [dist2DB_def, ← Real.sqrt_sq (norm_nonneg _)]; congr 1
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, distSq2DB_eq_sum_sq]
  simp only [pos₁, pos₂, unitVec2DB, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
    Real.cos_add, Real.sin_add, show S.M₂ = 1 - S.M₁ by linarith [S.hM_sum]]
  linear_combination ((r + S.rodOffset₂ v * Real.cos θ₂ - S.rodOffset₁ u * Real.cos θ₁) ^ 2 +
    (S.rodOffset₂ v * Real.sin θ₂ - S.rodOffset₁ u * Real.sin θ₁) ^ 2) * Real.cos_sq_add_sin_sq φ

/-! ### 3. Unreduced Kinetic Energy, Potential, `CyclicLagrangian 3` & Amended Potential -/

/-- Velocity vector `v_{1,u}` of endpoint `u` on dumbbell 1 (line 894). -/
noncomputable def vel₁ (u : Fin 2) (r φ θ₁ dr dφ dθ₁ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (-S.M₂ * dr) • unitVec2DB φ + (-S.M₂ * r * dφ) • perpRot (unitVec2DB φ) +
    (S.rodOffset₁ u * (dφ + dθ₁)) • perpRot (unitVec2DB (φ + θ₁))
/-- Velocity vector `v_{2,v}` of endpoint `v` on dumbbell 2 (line 894). -/
noncomputable def vel₂ (v : Fin 2) (r φ θ₂ dr dφ dθ₂ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (S.M₁ * dr) • unitVec2DB φ + (S.M₁ * r * dφ) • perpRot (unitVec2DB φ) +
    (S.rodOffset₂ v * (dφ + dθ₂)) • perpRot (unitVec2DB (φ + θ₂))
private lemma hasDerivAt_unitVec2DB {α : ℝ → ℝ} {t α' : ℝ} (hα : HasDerivAt α α' t) :
    HasDerivAt (fun s ↦ unitVec2DB (α s)) (α' • perpRot (unitVec2DB (α t))) t := by
  have heq : (fun s ↦ unitVec2DB (α s)) = fun s ↦ Real.cos (α s) •
      (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
      Real.sin (α s) • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) := by
    ext s i; fin_cases i <;> simp [unitVec2DB]
  rw [heq]; exact ((((Real.hasDerivAt_cos (α t)).comp t hα).smul_const _).add
    (((Real.hasDerivAt_sin (α t)).comp t hα).smul_const _)).congr_deriv
      (by ext i; fin_cases i <;> (simp [unitVec2DB, perpRot_apply_zero, perpRot_apply_one]; ring))
theorem hasDerivAt_pos₁ (u : Fin 2) {r φ θ₁ : ℝ → ℝ} {t dr dφ dθ₁ : ℝ}
    (hr : HasDerivAt r dr t) (hφ : HasDerivAt φ dφ t) (hθ₁ : HasDerivAt θ₁ dθ₁ t) :
    HasDerivAt (fun s ↦ S.pos₁ u (r s) (φ s) (θ₁ s)) (S.vel₁ u (r t) (φ t) (θ₁ t) dr dφ dθ₁) t :=
  ((((hr.const_mul S.M₂).neg).smul (hasDerivAt_unitVec2DB hφ)).add
    ((hasDerivAt_unitVec2DB (hφ.add hθ₁)).const_smul (S.rodOffset₁ u))).congr_deriv (by
      ext i; simp only [vel₁, PiLp.add_apply, PiLp.smul_apply, Pi.neg_apply, Pi.add_apply,
        smul_eq_mul]; ring)
theorem hasDerivAt_pos₂ (v : Fin 2) {r φ θ₂ : ℝ → ℝ} {t dr dφ dθ₂ : ℝ}
    (hr : HasDerivAt r dr t) (hφ : HasDerivAt φ dφ t) (hθ₂ : HasDerivAt θ₂ dθ₂ t) :
    HasDerivAt (fun s ↦ S.pos₂ v (r s) (φ s) (θ₂ s)) (S.vel₂ v (r t) (φ t) (θ₂ t) dr dφ dθ₂) t :=
  (((hr.const_mul S.M₁).smul (hasDerivAt_unitVec2DB hφ)).add
    ((hasDerivAt_unitVec2DB (hφ.add hθ₂)).const_smul (S.rodOffset₂ v))).congr_deriv (by
      ext i; simp only [vel₂, PiLp.add_apply, PiLp.smul_apply, Pi.add_apply, smul_eq_mul]; ring)
private lemma norm_sq_vel_general (c a r φ θ dr dφ dθ : ℝ) :
    ‖(c * dr) • unitVec2DB φ + (c * r * dφ) • perpRot (unitVec2DB φ) +
      (a * (dφ + dθ)) • perpRot (unitVec2DB (φ + θ))‖ ^ 2 =
      c ^ 2 * (dr ^ 2 + r ^ 2 * dφ ^ 2) + a ^ 2 * (dθ + dφ) ^ 2 +
        2 * c * a * (dθ + dφ) * (r * dφ * Real.cos θ - dr * Real.sin θ) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [unitVec2DB, perpRot_apply_zero, perpRot_apply_one, PiLp.add_apply, PiLp.smul_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
    Real.cos_add, Real.sin_add]
  linear_combination (c ^ 2 * (dr ^ 2 + r ^ 2 * dφ ^ 2) +
      a ^ 2 * (dθ + dφ) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) +
      2 * c * a * (dθ + dφ) * (r * dφ * Real.cos θ - dr * Real.sin θ)) *
    Real.cos_sq_add_sin_sq φ + a ^ 2 * (dθ + dφ) ^ 2 * Real.cos_sq_add_sin_sq θ
/-- Unreduced planar kinetic energy identity (lines 894–900). -/
theorem unreducedKinetic_eq (r φ θ₁ θ₂ dr dφ dθ₁ dθ₂ : ℝ) :
    (1 / 2) * (∑ u : Fin 2, S.M₁ * S.massRatio₁ u * ‖S.vel₁ u r φ θ₁ dr dφ dθ₁‖ ^ 2 +
        ∑ v : Fin 2, S.M₂ * S.massRatio₂ v * ‖S.vel₂ v r φ θ₂ dr dφ dθ₂‖ ^ 2) =
      S.M₁ * S.M₂ * ((1 / 2) * (dr ^ 2 + r ^ 2 * dφ ^ 2) +
        (1 / 2) * S.moi₁ * (dθ₁ + dφ) ^ 2 + (1 / 2) * S.moi₂ * (dθ₂ + dφ) ^ 2) := by
  simp only [Fin.sum_univ_two, vel₁, vel₂, norm_sq_vel_general, massRatio₁_zero, massRatio₁_one,
    massRatio₂_zero, massRatio₂_one, rodOffset₁_zero, rodOffset₁_one, rodOffset₂_zero,
    rodOffset₂_one, moi₁_def, moi₂_def]
  have hB₁ : S.M₁ * S.M₂ * (S.x₁₁ * S.x₁₂ / S.M₂ * S.ℓ₁ ^ 2) =
      S.M₁ * S.x₁₁ * S.x₁₂ * S.ℓ₁ ^ 2 := by field_simp [S.hM₂.ne']
  have hB₂ : S.M₁ * S.M₂ * (S.x₂₁ * S.x₂₂ / S.M₁ * S.ℓ₂ ^ 2) =
      S.M₂ * S.x₂₁ * S.x₂₂ * S.ℓ₂ ^ 2 := by field_simp [S.hM₁.ne']
  linear_combination (1 / 2) * S.M₁ * S.M₂ ^ 2 * (dr ^ 2 + r ^ 2 * dφ ^ 2) * S.hx₁_sum +
    (1 / 2) * S.M₂ * S.M₁ ^ 2 * (dr ^ 2 + r ^ 2 * dφ ^ 2) * S.hx₂_sum +
    (1 / 2) * S.M₁ * S.M₂ * (dr ^ 2 + r ^ 2 * dφ ^ 2) * S.hM_sum +
    (1 / 2) * S.M₁ * S.x₁₁ * S.x₁₂ * S.ℓ₁ ^ 2 * (dθ₁ + dφ) ^ 2 * S.hx₁_sum +
    (1 / 2) * S.M₂ * S.x₂₁ * S.x₂₂ * S.ℓ₂ ^ 2 * (dθ₂ + dφ) ^ 2 * S.hx₂_sum -
    (1 / 2) * (dθ₁ + dφ) ^ 2 * hB₁ - (1 / 2) * (dθ₂ + dφ) ^ 2 * hB₂
/-- Scaled gravitational potential `U(r, θ₁, θ₂) = -∑ u, ∑ v, x₁ᵤ x₂ᵥ / d_{uv}` (line 894). -/
noncomputable def potential2DB (r θ₁ θ₂ : ℝ) : ℝ :=
  -∑ u : Fin 2, ∑ v : Fin 2, S.massRatio₁ u * S.massRatio₂ v / S.dist2DB u v r θ₁ θ₂
theorem potential2DB_def (r θ₁ θ₂ : ℝ) : S.potential2DB r θ₁ θ₂ =
    -∑ u : Fin 2, ∑ v : Fin 2, S.massRatio₁ u * S.massRatio₂ v / S.dist2DB u v r θ₁ θ₂ := rfl
/-- Scaled amended potential `V(L; r, θ₁, θ₂) = L² / (2 (r² + B₁ + B₂)) + U` (line 928). -/
noncomputable def amendedPotential2DB (L r θ₁ θ₂ : ℝ) : ℝ :=
  L ^ 2 / (2 * (r ^ 2 + S.moiSum)) + S.potential2DB r θ₁ θ₂
theorem amendedPotential2DB_def (L r θ₁ θ₂ : ℝ) : S.amendedPotential2DB L r θ₁ θ₂ =
    L ^ 2 / (2 * (r ^ 2 + S.moiSum)) + S.potential2DB r θ₁ θ₂ := rfl
/-- Planar two-dumbbell `CyclicLagrangian 3` on `q = ![r, θ₁, θ₂]`. -/
noncomputable def cyclicLagrangian2DB : CyclicLagrangian 3 :=
  ⟨fun _ ↦ Matrix.diagonal ![1, S.moi₁, S.moi₂], fun _ ↦ ![0, S.moi₁, S.moi₂],
    fun q ↦ (q 0) ^ 2 + S.moi₁ + S.moi₂, fun q ↦ S.potential2DB (q 0) (q 1) (q 2)⟩
@[simp] theorem cyclicLagrangian2DB_lagrangian (q dq : Fin 3 → ℝ) (dφ : ℝ) :
    S.cyclicLagrangian2DB.lagrangian q dq dφ = (1 / 2) * (dq 0 ^ 2 + q 0 ^ 2 * dφ ^ 2) +
      (1 / 2) * S.moi₁ * (dq 1 + dφ) ^ 2 + (1 / 2) * S.moi₂ * (dq 2 + dφ) ^ 2 -
      S.potential2DB (q 0) (q 1) (q 2) := by
  rw [CyclicLagrangian.lagrangian_def]; simp only [cyclicLagrangian2DB, Matrix.mulVec_diagonal,
    dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
@[simp] theorem cyclicLagrangian2DB_angularMomentum (q dq : Fin 3 → ℝ) (dφ : ℝ) :
    S.cyclicLagrangian2DB.angularMomentum q dq dφ =
      q 0 ^ 2 * dφ + S.moi₁ * (dq 1 + dφ) + S.moi₂ * (dq 2 + dφ) := by
  rw [CyclicLagrangian.angularMomentum_def]; simp only [cyclicLagrangian2DB, dotProduct,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]; ring
@[simp] theorem cyclicLagrangian2DB_rotationSpeed (L : ℝ) (q dq : Fin 3 → ℝ) :
    S.cyclicLagrangian2DB.rotationSpeed L q dq =
      (L - S.moi₁ * dq 1 - S.moi₂ * dq 2) / (q 0 ^ 2 + S.moiSum) := by
  rw [CyclicLagrangian.rotationSpeed_def]; simp only [cyclicLagrangian2DB, moiSum_def, dotProduct,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]; ring
@[simp] theorem cyclicLagrangian2DB_amendedPotential (L : ℝ) (q : Fin 3 → ℝ) :
    S.cyclicLagrangian2DB.amendedPotential L q = S.amendedPotential2DB L (q 0) (q 1) (q 2) := by
  rw [CyclicLagrangian.amendedPotential_def]
  simp only [cyclicLagrangian2DB, amendedPotential2DB, moiSum_def]; ring
theorem cyclicLagrangian2DB_reducedKinetic (q dq : Fin 3 → ℝ) :
    S.cyclicLagrangian2DB.reducedKinetic q dq =
      (1 / 2) * (dq 0 ^ 2 + S.moi₁ * (q 0 ^ 2 + S.moi₂) / (q 0 ^ 2 + S.moiSum) * dq 1 ^ 2 +
        S.moi₂ * (q 0 ^ 2 + S.moi₁) / (q 0 ^ 2 + S.moiSum) * dq 2 ^ 2) -
        S.moi₁ * S.moi₂ * dq 1 * dq 2 / (q 0 ^ 2 + S.moiSum) := by
  have hI : q 0 ^ 2 + S.moi₁ + S.moi₂ ≠ 0 := by linarith [sq_nonneg (q 0), S.moi₁_pos, S.moi₂_pos]
  rw [CyclicLagrangian.reducedKinetic_def]; simp only [cyclicLagrangian2DB, Matrix.mulVec_diagonal,
    dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, moiSum_def, ← add_assoc]; field_simp [hI]; ring
theorem cyclicLagrangian2DB_reducedLagrangian (L : ℝ) (q dq : Fin 3 → ℝ) :
    S.cyclicLagrangian2DB.reducedLagrangian L q dq =
      (1 / 2) * (dq 0 ^ 2 + S.moi₁ * (q 0 ^ 2 + S.moi₂) / (q 0 ^ 2 + S.moiSum) * dq 1 ^ 2 +
        S.moi₂ * (q 0 ^ 2 + S.moi₁) / (q 0 ^ 2 + S.moiSum) * dq 2 ^ 2) +
        (L * (S.moi₁ * dq 1 + S.moi₂ * dq 2) - S.moi₁ * S.moi₂ * dq 1 * dq 2) /
          (q 0 ^ 2 + S.moiSum) - S.amendedPotential2DB L (q 0) (q 1) (q 2) := by
  have hI : q 0 ^ 2 + S.moi₁ + S.moi₂ ≠ 0 := by linarith [sq_nonneg (q 0), S.moi₁_pos, S.moi₂_pos]
  rw [CyclicLagrangian.reducedLagrangian_def, S.cyclicLagrangian2DB_reducedKinetic,
    S.cyclicLagrangian2DB_amendedPotential]; simp only [cyclicLagrangian2DB, dotProduct,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, moiSum_def, ← add_assoc]; field_simp [hI]; ring
/-- Strict positivity of `reducedKinetic` on `0 < q 0` for all `dq ≠ 0`. -/
theorem cyclicLagrangian2DB_reducedKinetic_pos {q dq : Fin 3 → ℝ} (hr : 0 < q 0) (hdq : dq ≠ 0) :
    0 < S.cyclicLagrangian2DB.reducedKinetic q dq := by
  have hI := S.rotInertia_pos (q 0); have hB₁ := S.moi₁_pos; have hB₂ := S.moi₂_pos
  have hid : 2 * (q 0 ^ 2 + S.moiSum) * S.cyclicLagrangian2DB.reducedKinetic q dq =
      (q 0 ^ 2 + S.moiSum) * dq 0 ^ 2 + q 0 ^ 2 * S.moi₁ * dq 1 ^ 2 +
        q 0 ^ 2 * S.moi₂ * dq 2 ^ 2 + S.moi₁ * S.moi₂ * (dq 1 - dq 2) ^ 2 := by
    rw [S.cyclicLagrangian2DB_reducedKinetic]; field_simp [hI.ne']; ring
  by_contra! hle; have hm := mul_nonpos_of_nonneg_of_nonpos (mul_pos two_pos hI).le hle
  rw [hid] at hm
  have ht0 : 0 ≤ (q 0 ^ 2 + S.moiSum) * dq 0 ^ 2 := by positivity
  have ht1 : 0 ≤ q 0 ^ 2 * S.moi₁ * dq 1 ^ 2 := by positivity
  have ht2 : 0 ≤ q 0 ^ 2 * S.moi₂ * dq 2 ^ 2 := by positivity
  have ht3 : 0 ≤ S.moi₁ * S.moi₂ * (dq 1 - dq 2) ^ 2 := by positivity
  have h0 : dq 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (dq 0)])
  have h1 : dq 1 = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [mul_pos (sq_pos_of_pos hr) hB₁, sq_nonneg (dq 1)])
  have h2 : dq 2 = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [mul_pos (sq_pos_of_pos hr) hB₂, sq_nonneg (dq 2)])
  exact hdq (by ext i; fin_cases i <;> simp [h0, h1, h2])
/-- Open collision-free domain `{q | 0 < q 0 ∧ ∀ u v, 0 < dist2DB u v (q 0) (q 1) (q 2)}`. -/
def collisionFreeSet2DB : Set (Fin 3 → ℝ) :=
  {q | 0 < q 0 ∧ ∀ u v : Fin 2, 0 < S.dist2DB u v (q 0) (q 1) (q 2)}
@[simp] theorem mem_collisionFreeSet2DB_iff (q : Fin 3 → ℝ) :
    q ∈ S.collisionFreeSet2DB ↔ 0 < q 0 ∧ ∀ u v : Fin 2, 0 < S.dist2DB u v (q 0) (q 1) (q 2) :=
  Iff.rfl
private lemma contDiff_distSq2DB (u v : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) fun q : Fin 3 → ℝ ↦ S.distSq2DB u v (q 0) (q 1) (q 2) := by
  have hc (i : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) fun q : Fin 3 → ℝ ↦ q i := contDiff_apply ℝ _ i
  exact ((((((hc 0).pow 2).sub ((contDiff_const.mul (hc 0)).mul
    (Real.contDiff_cos.comp (hc 1)))).add ((contDiff_const.mul (hc 0)).mul
    (Real.contDiff_cos.comp (hc 2)))).sub (contDiff_const.mul
    (Real.contDiff_cos.comp ((hc 1).sub (hc 2))))).add contDiff_const).add contDiff_const
theorem isOpen_collisionFreeSet2DB : IsOpen S.collisionFreeSet2DB := by
  rw [show S.collisionFreeSet2DB = {q : Fin 3 → ℝ | 0 < q 0} ∩
      ⋂ u : Fin 2, ⋂ v : Fin 2, {q : Fin 3 → ℝ | 0 < S.dist2DB u v (q 0) (q 1) (q 2)} by
    ext q; simp [collisionFreeSet2DB]]
  exact (isOpen_lt continuous_const (continuous_apply 0)).inter
    (isOpen_iInter_of_finite fun u ↦ isOpen_iInter_of_finite fun v ↦
      isOpen_lt continuous_const ((S.contDiff_distSq2DB u v).continuous.sqrt))
theorem contDiffOn_potential2DB :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Fin 3 → ℝ ↦ S.potential2DB (q 0) (q 1) (q 2))
      S.collisionFreeSet2DB := fun q hq ↦ by
  refine (ContDiffAt.neg (ContDiffAt.sum fun u _ ↦ ContDiffAt.sum fun v _ ↦ ?_)).contDiffWithinAt
  have hsq_ne : S.distSq2DB u v (q 0) (q 1) (q 2) ≠ 0 := by
    rw [← S.dist2DB_sq]; exact (sq_pos_of_pos (hq.2 u v)).ne'
  exact contDiffAt_const.div
    ((Real.contDiffAt_sqrt hsq_ne).comp q (S.contDiff_distSq2DB u v).contDiffAt) (hq.2 u v).ne'
theorem contDiffOn_amendedPotential2DB (L : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Fin 3 → ℝ ↦ S.amendedPotential2DB L (q 0) (q 1) (q 2))
      S.collisionFreeSet2DB := fun q hq ↦
  ((contDiffAt_const.div (contDiffAt_const.mul
      ((((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0).contDiffAt).pow 2).add contDiffAt_const))
    (by positivity [S.rotInertia_pos (q 0)])).contDiffWithinAt).add (S.contDiffOn_potential2DB q hq)

/-! ### 4. Radial & Angular Requirements and Second Radial Derivative -/

private lemma hasDerivAt_c_div_sqrt {c : ℝ} {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x)
    (hpos : 0 < Real.sqrt (f x)) :
    HasDerivAt (fun t ↦ c / Real.sqrt (f t)) (-c * f' / (2 * (Real.sqrt (f x)) ^ 3)) x := by
  have hfx : f x ≠ 0 := fun h0 ↦ by rw [h0, Real.sqrt_zero] at hpos; exact lt_irrefl 0 hpos
  exact (((((Real.hasDerivAt_sqrt hfx).comp x hf).inv hpos.ne').const_mul c).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ (div_eq_mul_inv c _).symm)).congr_deriv
      (by simp only [Function.comp_apply]; field_simp [hpos.ne'])
private lemma hasDerivAt_distSq2DB_r (u v : Fin 2) (r θ₁ θ₂ : ℝ) :
    HasDerivAt (fun r' ↦ S.distSq2DB u v r' θ₁ θ₂)
      (2 * (r - S.rodOffset₁ u * Real.cos θ₁ + S.rodOffset₂ v * Real.cos θ₂)) r :=
  ((((((hasDerivAt_pow 2 r).sub (((hasDerivAt_id' r).const_mul
    (2 * S.rodOffset₁ u)).mul_const (Real.cos θ₁))).add (((hasDerivAt_id' r).const_mul
    (2 * S.rodOffset₂ v)).mul_const (Real.cos θ₂))).sub_const _).add_const _).add_const
    _).congr_deriv (by ring)
private lemma hasDerivAt_distSq2DB_θ₁ (u v : Fin 2) (r θ₁ θ₂ : ℝ) :
    HasDerivAt (fun θ₁' ↦ S.distSq2DB u v r θ₁' θ₂)
      (2 * S.rodOffset₁ u * (r * Real.sin θ₁ + S.rodOffset₂ v * Real.sin (θ₁ - θ₂))) θ₁ :=
  ((((((hasDerivAt_const θ₁ (r ^ 2)).sub ((Real.hasDerivAt_cos θ₁).const_mul
    (2 * S.rodOffset₁ u * r))).add_const _).sub (((Real.hasDerivAt_cos (θ₁ - θ₂)).comp θ₁
    ((hasDerivAt_id' θ₁).sub_const θ₂)).const_mul (2 * S.rodOffset₁ u *
    S.rodOffset₂ v))).add_const _).add_const _).congr_deriv (by ring)
private lemma hasDerivAt_distSq2DB_θ₂ (u v : Fin 2) (r θ₁ θ₂ : ℝ) :
    HasDerivAt (fun θ₂' ↦ S.distSq2DB u v r θ₁ θ₂')
      (-2 * S.rodOffset₂ v * (r * Real.sin θ₂ + S.rodOffset₁ u * Real.sin (θ₁ - θ₂))) θ₂ :=
  (((((hasDerivAt_const θ₂ _).add ((Real.hasDerivAt_cos θ₂).const_mul
    (2 * S.rodOffset₂ v * r))).sub (((Real.hasDerivAt_cos (θ₁ - θ₂)).comp θ₂
    ((hasDerivAt_const θ₂ θ₁).sub (hasDerivAt_id' θ₂))).const_mul (2 * S.rodOffset₁ u *
    S.rodOffset₂ v))).add_const _).add_const _).congr_deriv (by ring)
/-- Radial derivative of `potential2DB` (`\label{eq:2DB_RadialREQ}`). -/
theorem hasDerivAt_potential2DB_r {r θ₁ θ₂ : ℝ} (hd : ∀ u v : Fin 2, 0 < S.dist2DB u v r θ₁ θ₂) :
    HasDerivAt (fun r' ↦ S.potential2DB r' θ₁ θ₂)
      (∑ u : Fin 2, ∑ v : Fin 2, S.massRatio₁ u * S.massRatio₂ v *
        (r - S.rodOffset₁ u * Real.cos θ₁ + S.rodOffset₂ v * Real.cos θ₂) /
        (S.dist2DB u v r θ₁ θ₂) ^ 3) r := by
  unfold potential2DB
  refine (HasDerivAt.fun_sum fun u (_ : u ∈ Finset.univ) ↦ HasDerivAt.fun_sum
    fun v (_ : v ∈ Finset.univ) ↦ hasDerivAt_c_div_sqrt (c := S.massRatio₁ u * S.massRatio₂ v)
      (S.hasDerivAt_distSq2DB_r u v r θ₁ θ₂) (hd u v)).neg.congr_deriv ?_
  simp only [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun u _ ↦
    Finset.sum_congr rfl fun v _ ↦ by
      have hd0 := (hd u v).ne'; simp only [dist2DB_def] at hd0 ⊢; field_simp [hd0]
/-- Squared angular momentum function `g(r, θ₁, θ₂)` (`\label{eq:2DB_Radial_REQ}`). -/
noncomputable def angMomSq2DB (r θ₁ θ₂ : ℝ) : ℝ :=
  ((r ^ 2 + S.moiSum) ^ 2 / r) * ∑ u : Fin 2, ∑ v : Fin 2, S.massRatio₁ u * S.massRatio₂ v *
    (r - S.rodOffset₁ u * Real.cos θ₁ + S.rodOffset₂ v * Real.cos θ₂) / (S.dist2DB u v r θ₁ θ₂) ^ 3
theorem angMomSq2DB_def (r θ₁ θ₂ : ℝ) : S.angMomSq2DB r θ₁ θ₂ =
    ((r ^ 2 + S.moiSum) ^ 2 / r) * ∑ u : Fin 2, ∑ v : Fin 2, S.massRatio₁ u * S.massRatio₂ v *
      (r - S.rodOffset₁ u * Real.cos θ₁ + S.rodOffset₂ v * Real.cos θ₂) /
      (S.dist2DB u v r θ₁ θ₂) ^ 3 := rfl
theorem angMomSq2DB_expand (r θ₁ θ₂ : ℝ) : S.angMomSq2DB r θ₁ θ₂ =
    ((r ^ 2 + S.moiSum) ^ 2 / r) *
      (S.x₁₁ * (S.x₂₁ * (r + S.x₁₂ * S.ℓ₁ * Real.cos θ₁ - S.x₂₂ * S.ℓ₂ * Real.cos θ₂) /
          (S.dist2DB 0 0 r θ₁ θ₂) ^ 3 +
        S.x₂₂ * (r + S.x₁₂ * S.ℓ₁ * Real.cos θ₁ + S.x₂₁ * S.ℓ₂ * Real.cos θ₂) /
          (S.dist2DB 0 1 r θ₁ θ₂) ^ 3) +
      S.x₁₂ * (S.x₂₁ * (r - S.x₁₁ * S.ℓ₁ * Real.cos θ₁ - S.x₂₂ * S.ℓ₂ * Real.cos θ₂) /
          (S.dist2DB 1 0 r θ₁ θ₂) ^ 3 +
        S.x₂₂ * (r - S.x₁₁ * S.ℓ₁ * Real.cos θ₁ + S.x₂₁ * S.ℓ₂ * Real.cos θ₂) /
          (S.dist2DB 1 1 r θ₁ θ₂) ^ 3)) := by
  rw [angMomSq2DB_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [massRatio₁_zero, massRatio₁_one, massRatio₂_zero, massRatio₂_one,
    rodOffset₁_zero, rodOffset₁_one, rodOffset₂_zero, rodOffset₂_one]; ring
theorem hasDerivAt_amendedPotential2DB_r (L : ℝ) {r θ₁ θ₂ : ℝ}
    (hd : ∀ u v : Fin 2, 0 < S.dist2DB u v r θ₁ θ₂) :
    HasDerivAt (fun r' ↦ S.amendedPotential2DB L r' θ₁ θ₂)
      ((∑ u : Fin 2, ∑ v : Fin 2, S.massRatio₁ u * S.massRatio₂ v *
        (r - S.rodOffset₁ u * Real.cos θ₁ + S.rodOffset₂ v * Real.cos θ₂) /
        (S.dist2DB u v r θ₁ θ₂) ^ 3) - r * L ^ 2 / (r ^ 2 + S.moiSum) ^ 2) r := by
  have hI := (S.rotInertia_pos r).ne'
  exact ((((((((hasDerivAt_pow 2 r).add_const S.moiSum).const_mul 2).inv
    (mul_ne_zero two_ne_zero hI)).const_mul (L ^ 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [div_eq_mul_inv])).congr_deriv
        (by field_simp [hI]; ring) :
      HasDerivAt _ (-(r * L ^ 2 / (r ^ 2 + S.moiSum) ^ 2)) r).add
        (S.hasDerivAt_potential2DB_r hd)).congr_deriv (by ring)
theorem deriv_amendedPotential2DB_r (L : ℝ) {r θ₁ θ₂ : ℝ} (hr : r ≠ 0)
    (hd : ∀ u v : Fin 2, 0 < S.dist2DB u v r θ₁ θ₂) :
    deriv (fun r' ↦ S.amendedPotential2DB L r' θ₁ θ₂) r =
      (S.angMomSq2DB r θ₁ θ₂ - L ^ 2) * r / (r ^ 2 + S.moiSum) ^ 2 := by
  rw [(S.hasDerivAt_amendedPotential2DB_r L hd).deriv, angMomSq2DB_def]
  set s := ∑ u : Fin 2, ∑ v : Fin 2, S.massRatio₁ u * S.massRatio₂ v *
    (r - S.rodOffset₁ u * Real.cos θ₁ + S.rodOffset₂ v * Real.cos θ₂) / (S.dist2DB u v r θ₁ θ₂) ^ 3
  field_simp [hr, (S.rotInertia_pos r).ne']
theorem deriv_amendedPotential2DB_r_eq_zero_iff (L : ℝ) {r θ₁ θ₂ : ℝ} (hr : 0 < r)
    (hd : ∀ u v : Fin 2, 0 < S.dist2DB u v r θ₁ θ₂) :
    deriv (fun r' ↦ S.amendedPotential2DB L r' θ₁ θ₂) r = 0 ↔ L ^ 2 = S.angMomSq2DB r θ₁ θ₂ := by
  rw [S.deriv_amendedPotential2DB_r L hr.ne' hd, div_eq_zero_iff]
  simp only [(sq_pos_of_pos (S.rotInertia_pos r)).ne', or_false, mul_eq_zero, hr.ne', sub_eq_zero]
  exact eq_comm
theorem hasDerivAt_amendedPotential2DB_θ₁ (L : ℝ) {r θ₁ θ₂ : ℝ}
    (hd : ∀ u v : Fin 2, 0 < S.dist2DB u v r θ₁ θ₂) :
    HasDerivAt (fun θ₁' ↦ S.amendedPotential2DB L r θ₁' θ₂)
      (S.x₁₁ * S.x₁₂ * S.ℓ₁ *
        (S.x₂₁ * (S.x₂₂ * S.ℓ₂ * Real.sin (θ₁ - θ₂) - r * Real.sin θ₁) *
            (1 / (S.dist2DB 0 0 r θ₁ θ₂) ^ 3 - 1 / (S.dist2DB 1 0 r θ₁ θ₂) ^ 3) +
          S.x₂₂ * (S.x₂₁ * S.ℓ₂ * Real.sin (θ₁ - θ₂) + r * Real.sin θ₁) *
            (1 / (S.dist2DB 1 1 r θ₁ θ₂) ^ 3 - 1 / (S.dist2DB 0 1 r θ₁ θ₂) ^ 3))) θ₁ := by
  unfold amendedPotential2DB potential2DB
  refine ((hasDerivAt_const θ₁ _).add (HasDerivAt.fun_sum fun u (_ : u ∈ Finset.univ) ↦
    HasDerivAt.fun_sum fun v (_ : v ∈ Finset.univ) ↦
      hasDerivAt_c_div_sqrt (c := S.massRatio₁ u * S.massRatio₂ v)
        (S.hasDerivAt_distSq2DB_θ₁ u v r θ₁ θ₂) (hd u v)).neg).congr_deriv ?_
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [massRatio₁_zero, massRatio₁_one, massRatio₂_zero, massRatio₂_one,
    rodOffset₁_zero, rodOffset₁_one, rodOffset₂_zero, rodOffset₂_one, ← dist2DB_def]; ring
theorem hasDerivAt_amendedPotential2DB_θ₂ (L : ℝ) {r θ₁ θ₂ : ℝ}
    (hd : ∀ u v : Fin 2, 0 < S.dist2DB u v r θ₁ θ₂) :
    HasDerivAt (fun θ₂' ↦ S.amendedPotential2DB L r θ₁ θ₂')
      (S.x₂₁ * S.x₂₂ * S.ℓ₂ *
        (S.x₁₁ * (S.x₁₂ * S.ℓ₁ * Real.sin (θ₁ - θ₂) - r * Real.sin θ₂) *
            (1 / (S.dist2DB 0 1 r θ₁ θ₂) ^ 3 - 1 / (S.dist2DB 0 0 r θ₁ θ₂) ^ 3) +
          S.x₁₂ * (S.x₁₁ * S.ℓ₁ * Real.sin (θ₁ - θ₂) + r * Real.sin θ₂) *
            (1 / (S.dist2DB 1 0 r θ₁ θ₂) ^ 3 - 1 / (S.dist2DB 1 1 r θ₁ θ₂) ^ 3))) θ₂ := by
  unfold amendedPotential2DB potential2DB
  refine ((hasDerivAt_const θ₂ _).add (HasDerivAt.fun_sum fun u (_ : u ∈ Finset.univ) ↦
    HasDerivAt.fun_sum fun v (_ : v ∈ Finset.univ) ↦
      hasDerivAt_c_div_sqrt (c := S.massRatio₁ u * S.massRatio₂ v)
        (S.hasDerivAt_distSq2DB_θ₂ u v r θ₁ θ₂) (hd u v)).neg).congr_deriv ?_
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [massRatio₁_zero, massRatio₁_one, massRatio₂_zero, massRatio₂_one,
    rodOffset₁_zero, rodOffset₁_one, rodOffset₂_zero, rodOffset₂_one, ← dist2DB_def]; ring
theorem angularReq₁_eq_zero_iff (L : ℝ) {r θ₁ θ₂ : ℝ}
    (hd : ∀ u v : Fin 2, 0 < S.dist2DB u v r θ₁ θ₂) :
    deriv (fun θ₁' ↦ S.amendedPotential2DB L r θ₁' θ₂) θ₁ = 0 ↔
      S.x₂₁ * (S.x₂₂ * S.ℓ₂ * Real.sin (θ₁ - θ₂) - r * Real.sin θ₁) *
          (1 / (S.dist2DB 0 0 r θ₁ θ₂) ^ 3 - 1 / (S.dist2DB 1 0 r θ₁ θ₂) ^ 3) +
        S.x₂₂ * (S.x₂₁ * S.ℓ₂ * Real.sin (θ₁ - θ₂) + r * Real.sin θ₁) *
          (1 / (S.dist2DB 1 1 r θ₁ θ₂) ^ 3 - 1 / (S.dist2DB 0 1 r θ₁ θ₂) ^ 3) = 0 := by
  rw [(S.hasDerivAt_amendedPotential2DB_θ₁ L hd).deriv, mul_eq_zero]
  simp [(mul_pos (mul_pos S.hx₁₁ S.hx₁₂) S.hℓ₁).ne']
theorem angularReq₂_eq_zero_iff (L : ℝ) {r θ₁ θ₂ : ℝ}
    (hd : ∀ u v : Fin 2, 0 < S.dist2DB u v r θ₁ θ₂) :
    deriv (fun θ₂' ↦ S.amendedPotential2DB L r θ₁ θ₂') θ₂ = 0 ↔
      S.x₁₁ * (S.x₁₂ * S.ℓ₁ * Real.sin (θ₁ - θ₂) - r * Real.sin θ₂) *
          (1 / (S.dist2DB 0 0 r θ₁ θ₂) ^ 3 - 1 / (S.dist2DB 0 1 r θ₁ θ₂) ^ 3) -
        S.x₁₂ * (S.x₁₁ * S.ℓ₁ * Real.sin (θ₁ - θ₂) + r * Real.sin θ₂) *
          (1 / (S.dist2DB 1 0 r θ₁ θ₂) ^ 3 - 1 / (S.dist2DB 1 1 r θ₁ θ₂) ^ 3) = 0 := by
  rw [(S.hasDerivAt_amendedPotential2DB_θ₂ L hd).deriv, mul_eq_zero]
  simp only [(mul_pos (mul_pos S.hx₂₁ S.hx₂₂) S.hℓ₂).ne', false_or]
  constructor <;> intro h <;> linarith
/-- Second radial derivative at a radial RE (`L² = g(r, θ₁, θ₂)`):
`∂²_r V|_{RE} = r / (r² + B₁ + B₂)² * ∂_r g` (line 976). -/
theorem coordHessian_amendedPotential2DB_00_at_re (L : ℝ) {r θ₁ θ₂ : ℝ} (hr : 0 < r)
    (hd : ∀ u v : Fin 2, 0 < S.dist2DB u v r θ₁ θ₂) (hre : L ^ 2 = S.angMomSq2DB r θ₁ θ₂) :
    coordHessian (S.cyclicLagrangian2DB.amendedPotential L) ![r, θ₁, θ₂] 0 0 =
      r / (r ^ 2 + S.moiSum) ^ 2 * deriv (fun r' ↦ S.angMomSq2DB r' θ₁ θ₂) r := by
  have hmem : (![r, θ₁, θ₂] : Fin 3 → ℝ) ∈ S.collisionFreeSet2DB := ⟨hr, hd⟩
  have hV_cd : ContDiffAt ℝ 2 (fun q : Fin 3 → ℝ ↦ S.amendedPotential2DB L (q 0) (q 1) (q 2))
      ![r, θ₁, θ₂] := ((S.contDiffOn_amendedPotential2DB L).contDiffAt
        (S.isOpen_collisionFreeSet2DB.mem_nhds hmem)).of_le (by simp)
  have hVcd : ContDiffAt ℝ 2 (S.cyclicLagrangian2DB.amendedPotential L) ![r, θ₁, θ₂] := by
    rwa [show S.cyclicLagrangian2DB.amendedPotential L =
      fun q ↦ S.amendedPotential2DB L (q 0) (q 1) (q 2) from
        funext fun q ↦ S.cyclicLagrangian2DB_amendedPotential L q]
  rw [coordHessian_diag_eq_deriv_deriv hVcd 0, show (fun u ↦ S.cyclicLagrangian2DB.amendedPotential
      L (Function.update ![r, θ₁, θ₂] 0 u)) = fun r' ↦ S.amendedPotential2DB L r' θ₁ θ₂ by
    ext r'; rw [S.cyclicLagrangian2DB_amendedPotential]; simp, Matrix.cons_val_zero]
  have hline : ContDiffAt ℝ 2 (fun r' : ℝ ↦ (![r', θ₁, θ₂] : Fin 3 → ℝ)) r :=
    contDiffAt_pi.mpr fun i ↦ by
      fin_cases i <;> [exact contDiffAt_id; exact contDiffAt_const; exact contDiffAt_const]
  have hev_mem : ∀ᶠ r' in 𝓝 r, (![r', θ₁, θ₂] : Fin 3 → ℝ) ∈ S.collisionFreeSet2DB :=
    hline.continuousAt.eventually (S.isOpen_collisionFreeSet2DB.mem_nhds hmem)
  have hev_d : deriv (fun r' ↦ S.amendedPotential2DB L r' θ₁ θ₂) =ᶠ[𝓝 r]
      fun r' ↦ (S.angMomSq2DB r' θ₁ θ₂ - L ^ 2) * (r' / (r' ^ 2 + S.moiSum) ^ 2) := by
    filter_upwards [hev_mem] with r' hr'
    have h1 : 0 < r' := hr'.1; have h2 : ∀ u v : Fin 2, 0 < S.dist2DB u v r' θ₁ θ₂ := hr'.2
    rw [S.deriv_amendedPotential2DB_r L h1.ne' h2]; ring
  have hd_diff : DifferentiableAt ℝ (deriv fun r' ↦ S.amendedPotential2DB L r' θ₁ θ₂) r :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp r
      ((((hV_cd.comp r hline).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp)).fderiv_right (m := 1)
          (by norm_num)).differentiableAt one_ne_zero)
  have hg_diff : DifferentiableAt ℝ (fun r' ↦ S.angMomSq2DB r' θ₁ θ₂) r :=
    ((hd_diff.mul ((((differentiableAt_id.pow 2).add (differentiableAt_const S.moiSum)).pow 2).div
      differentiableAt_id hr.ne')).add (differentiableAt_const (L ^ 2))).congr_of_eventuallyEq (by
        filter_upwards [hev_mem] with r' hr'
        have h1 : 0 < r' := hr'.1; have h2 : ∀ u v : Fin 2, 0 < S.dist2DB u v r' θ₁ θ₂ := hr'.2
        dsimp only [Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply, id_eq]
        rw [S.deriv_amendedPotential2DB_r L h1.ne' h2]
        field_simp [(S.rotInertia_pos r').ne', h1.ne']; ring)
  have hfac_diff : DifferentiableAt ℝ (fun r' ↦ r' / (r' ^ 2 + S.moiSum) ^ 2) r :=
    differentiableAt_id.div
      (((differentiableAt_id.pow 2).add (differentiableAt_const S.moiSum)).pow 2)
      (sq_pos_of_pos (S.rotInertia_pos r)).ne'
  rw [hev_d.deriv_eq, ((hg_diff.hasDerivAt.sub_const (L ^ 2)).fun_mul hfac_diff.hasDerivAt).deriv,
    ← hre, sub_self, zero_mul, add_zero, mul_comm]
theorem coordHessian_amendedPotential2DB_00_pos_iff (L : ℝ) {r θ₁ θ₂ : ℝ} (hr : 0 < r)
    (hd : ∀ u v : Fin 2, 0 < S.dist2DB u v r θ₁ θ₂) (hre : L ^ 2 = S.angMomSq2DB r θ₁ θ₂) :
    0 < deriv (fun r' ↦ S.angMomSq2DB r' θ₁ θ₂) r ↔
      0 < coordHessian (S.cyclicLagrangian2DB.amendedPotential L) ![r, θ₁, θ₂] 0 0 := by
  rw [S.coordHessian_amendedPotential2DB_00_at_re L hr hd hre]
  exact (mul_pos_iff_of_pos_left (div_pos hr (sq_pos_of_pos (S.rotInertia_pos r)))).symm

/-! ### 5. Reduced EOMs, `6 × 6` Linearized Matrix, Characteristic Polynomial & Stability -/

/-- Equivalence of `\eqref{eq:2DB_EOMs}` and `\eqref{eq:2DB_EOMs_for_Linearization}` (line 986). -/
theorem reducedEOMs_equiv {r dr ddr dθ₁ dθ₂ ddθ₁ ddθ₂ dφ ddφ L Ur Uθ₁ Uθ₂ : ℝ} (hr : r ≠ 0)
    (hdφ : dφ = (L - S.moi₁ * dθ₁ - S.moi₂ * dθ₂) / (r ^ 2 + S.moiSum))
    (hddφ : ddφ = -2 * r * dr * (L - S.moi₁ * dθ₁ - S.moi₂ * dθ₂) / (r ^ 2 + S.moiSum) ^ 2 -
      (S.moi₁ * ddθ₁ + S.moi₂ * ddθ₂) / (r ^ 2 + S.moiSum)) :
    (ddr - r * dφ ^ 2 = -Ur ∧ S.moi₁ * (ddθ₁ + ddφ) = -Uθ₁ ∧ S.moi₂ * (ddθ₂ + ddφ) = -Uθ₂) ↔
      (ddr = r * (S.moi₁ * dθ₁ + S.moi₂ * dθ₂) * (S.moi₁ * dθ₁ + S.moi₂ * dθ₂ - 2 * L) /
          (r ^ 2 + S.moiSum) ^ 2 - (Ur - r * L ^ 2 / (r ^ 2 + S.moiSum) ^ 2) ∧
        ddθ₁ = -2 * dr * (S.moi₁ * dθ₁ + S.moi₂ * dθ₂ - L) / (r * (r ^ 2 + S.moiSum)) -
          (1 / S.moi₁ + 1 / r ^ 2) * Uθ₁ - (1 / r ^ 2) * Uθ₂ ∧
        ddθ₂ = -2 * dr * (S.moi₁ * dθ₁ + S.moi₂ * dθ₂ - L) / (r * (r ^ 2 + S.moiSum)) -
          (1 / S.moi₂ + 1 / r ^ 2) * Uθ₂ - (1 / r ^ 2) * Uθ₁) := by
  have hB₁ := S.moi₁_pos.ne'; have hB₂ := S.moi₂_pos.ne'; have hI := (S.rotInertia_pos r).ne'
  have hrad : ddr - r * dφ ^ 2 = -Ur ↔
      ddr = r * (S.moi₁ * dθ₁ + S.moi₂ * dθ₂) * (S.moi₁ * dθ₁ + S.moi₂ * dθ₂ - 2 * L) /
        (r ^ 2 + S.moiSum) ^ 2 - (Ur - r * L ^ 2 / (r ^ 2 + S.moiSum) ^ 2) := by
    rw [hdφ, show r * ((L - S.moi₁ * dθ₁ - S.moi₂ * dθ₂) / (r ^ 2 + S.moiSum)) ^ 2 =
        r * (S.moi₁ * dθ₁ + S.moi₂ * dθ₂) * (S.moi₁ * dθ₁ + S.moi₂ * dθ₂ - 2 * L) /
          (r ^ 2 + S.moiSum) ^ 2 + r * L ^ 2 / (r ^ 2 + S.moiSum) ^ 2 by field_simp [hI]; ring]
    constructor <;> intro h <;> linarith
  refine and_congr hrad ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have hddφ' : ddφ = -2 * dr * (L - S.moi₁ * dθ₁ - S.moi₂ * dθ₂) / (r * (r ^ 2 + S.moiSum)) +
        (Uθ₁ + Uθ₂) / r ^ 2 := by
      rw [show S.moi₁ * ddθ₁ + S.moi₂ * ddθ₂ = -(Uθ₁ + Uθ₂) - S.moiSum * ddφ by
        rw [moiSum_def]; linear_combination h1 + h2] at hddφ
      have hmul := congr_arg (· * (r ^ 2 + S.moiSum) ^ 2) hddφ
      field_simp [hr, hI] at hmul ⊢; linear_combination hmul
    exact ⟨by rw [hddφ'] at h1; field_simp [hr, hB₁, hI] at h1 ⊢; linear_combination h1,
      by rw [hddφ'] at h2; field_simp [hr, hB₂, hI] at h2 ⊢; linear_combination h2⟩
  · rw [hddφ, h1, h2]; simp only [moiSum_def] at hI ⊢
    exact ⟨by field_simp [hr, hB₁, hB₂, hI]; ring, by field_simp [hr, hB₁, hB₂, hI]; ring⟩
end TwoDumbbells
/-- Lower-left `3 × 3` stiffness block `A₃` of the linearized matrix (lines 1014–1017). -/
noncomputable def linearizedBlockA3_2DB (B₁ B₂ r : ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ := Matrix.of
  ![![-H 0 0, -H 0 1, -H 0 2],
    ![-(1 / r ^ 2) * (H 0 2 + (r ^ 2 + B₁) / B₁ * H 0 1),
      -(1 / r ^ 2) * (H 1 2 + (r ^ 2 + B₁) / B₁ * H 1 1),
      -(1 / r ^ 2) * (H 2 2 + (r ^ 2 + B₁) / B₁ * H 1 2)],
    ![-(1 / r ^ 2) * (H 0 1 + (r ^ 2 + B₂) / B₂ * H 0 2),
      -(1 / r ^ 2) * (H 1 1 + (r ^ 2 + B₂) / B₂ * H 1 2),
      -(1 / r ^ 2) * (H 1 2 + (r ^ 2 + B₂) / B₂ * H 2 2)]]
/-- Lower-right `3 × 3` gyroscopic block `A₄` of the linearized matrix (lines 1018–1021). -/
noncomputable def linearizedBlockA4_2DB (B₁ B₂ r L : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of
  ![![0, -(2 * B₁ * L * r) / (r ^ 2 + B₁ + B₂) ^ 2, -(2 * B₂ * L * r) / (r ^ 2 + B₁ + B₂) ^ 2],
    ![2 * L / (r * (r ^ 2 + B₁ + B₂)), 0, 0], ![2 * L / (r * (r ^ 2 + B₁ + B₂)), 0, 0]]
/-- Canonical block reindexing equivalence `Fin 3 ⊕ Fin 3 ≃ Fin 6`. -/
def fin3SumEquivFin6 : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
/-- `6 × 6` linearized matrix `A_{RE} = [[0, I₃], [A₃, A₄]]` (lines 1011–1021). -/
noncomputable def linearizedMatrix2DB (B₁ B₂ r L : ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 6) (Fin 6) ℝ := Matrix.reindex fin3SumEquivFin6 fin3SumEquivFin6
  (Matrix.fromBlocks (0 : Matrix (Fin 3) (Fin 3) ℝ) (1 : Matrix (Fin 3) (Fin 3) ℝ)
    (linearizedBlockA3_2DB B₁ B₂ r H) (linearizedBlockA4_2DB B₁ B₂ r L))
/-- True `z⁴` coefficient `c₂` of `(linearizedMatrix2DB B₁ B₂ r L H).charpoly` (line 1024). -/
noncomputable def charPolyC2_2DB (B₁ B₂ r L : ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  4 * L ^ 2 * (B₁ + B₂) / (r ^ 2 + B₁ + B₂) ^ 3 + (r ^ 2 + B₁) / (B₁ * r ^ 2) * H 1 1 +
    (r ^ 2 + B₂) / (B₂ * r ^ 2) * H 2 2 + 2 / r ^ 2 * H 1 2 + H 0 0
/-- True `z²` coefficient `c₁` of `(linearizedMatrix2DB B₁ B₂ r L H).charpoly` (repaired from
line 1025, which printed `(∂²_{θᵢ} V)²` instead of `(∂²_{r,θᵢ} V)²`). -/
noncomputable def charPolyC1_2DB (B₁ B₂ r L : ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  4 * L ^ 2 / (B₁ * B₂ * (r ^ 2 + B₁ + B₂) ^ 3) * (B₁ ^ 2 * H 2 2 + B₂ ^ 2 * H 1 1 -
    2 * B₁ * B₂ * H 1 2) + (r ^ 2 + B₁ + B₂) / (B₁ * B₂ * r ^ 2) * (H 1 1 * H 2 2 - (H 1 2) ^ 2) +
    (r ^ 2 + B₁) / (B₁ * r ^ 2) * (H 0 0 * H 1 1 - (H 0 1) ^ 2) +
    (r ^ 2 + B₂) / (B₂ * r ^ 2) * (H 0 0 * H 2 2 - (H 0 2) ^ 2) +
    2 / r ^ 2 * (H 0 0 * H 1 2 - H 0 1 * H 0 2)
/-- True constant term `c₀` of `(linearizedMatrix2DB B₁ B₂ r L H).charpoly` (line 1026). -/
noncomputable def charPolyC0_2DB (B₁ B₂ r : ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (r ^ 2 + B₁ + B₂) / (B₁ * B₂ * r ^ 2) * H.det
theorem charPolyC2_2DB_def (B₁ B₂ r L : ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    charPolyC2_2DB B₁ B₂ r L H = 4 * L ^ 2 * (B₁ + B₂) / (r ^ 2 + B₁ + B₂) ^ 3 + (r ^ 2 + B₁) /
      (B₁ * r ^ 2) * H 1 1 + (r ^ 2 + B₂) / (B₂ * r ^ 2) * H 2 2 + 2 / r ^ 2 * H 1 2 + H 0 0 := rfl
theorem charPolyC1_2DB_def (B₁ B₂ r L : ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    charPolyC1_2DB B₁ B₂ r L H = 4 * L ^ 2 / (B₁ * B₂ * (r ^ 2 + B₁ + B₂) ^ 3) *
      (B₁ ^ 2 * H 2 2 + B₂ ^ 2 * H 1 1 - 2 * B₁ * B₂ * H 1 2) + (r ^ 2 + B₁ + B₂) /
      (B₁ * B₂ * r ^ 2) * (H 1 1 * H 2 2 - (H 1 2) ^ 2) + (r ^ 2 + B₁) / (B₁ * r ^ 2) *
      (H 0 0 * H 1 1 - (H 0 1) ^ 2) + (r ^ 2 + B₂) / (B₂ * r ^ 2) * (H 0 0 * H 2 2 - (H 0 2) ^ 2) +
      2 / r ^ 2 * (H 0 0 * H 1 2 - H 0 1 * H 0 2) := rfl
theorem charPolyC0_2DB_def (B₁ B₂ r : ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    charPolyC0_2DB B₁ B₂ r H = (r ^ 2 + B₁ + B₂) / (B₁ * B₂ * r ^ 2) * H.det := rfl
private lemma charpoly_fromBlocks_zero_one {n : ℕ} (A₃ A₄ : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ)
      A₃ A₄).charpoly = ((X : ℝ[X]) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ[X]) -
        (X : ℝ[X]) • A₄.map C - A₃.map C).det := by
  let M := Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) A₃ A₄
  let C₁ : Matrix (Fin n) (Fin n) ℝ[X] :=
    (X : ℝ[X]) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ[X]) - (X : ℝ[X]) • A₄.map C - A₃.map C
  let D₁ : Matrix (Fin n) (Fin n) ℝ[X] := (X : ℝ[X]) • 1 - A₄.map C
  have hcm : M.charmatrix = Matrix.fromBlocks ((X : ℝ[X]) • (1 : Matrix (Fin n) (Fin n) ℝ[X]))
      (-1) (-A₃.map C) D₁ := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;>
      simp [M, D₁, Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  let U : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ[X] :=
    Matrix.fromBlocks 1 0 ((X : ℝ[X]) • (1 : Matrix (Fin n) (Fin n) ℝ[X])) 1
  let L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ[X] := Matrix.fromBlocks 1 0 (C₁ + D₁) 1
  let R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ[X] := Matrix.fromBlocks 1 0 1 1
  have hmul : L * (M.charmatrix * U) * R = Matrix.fromBlocks (-1) (-1) 0 (-C₁) := by
    have h1 : M.charmatrix * U = Matrix.fromBlocks 0 (-1) C₁ D₁ := by
      rw [hcm]; dsimp [U, C₁, D₁]; rw [Matrix.fromBlocks_multiply]; congr 1 <;> [simp; simp;
        (rw [Matrix.mul_one, Matrix.mul_smul, Matrix.mul_one, smul_sub, smul_smul, ← sq]; abel);
        simp]
    rw [h1, Matrix.mul_assoc, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    congr 1 <;> simp
  have hdet := congr_arg Matrix.det hmul
  have hL : L.det = 1 := by rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  have hU : U.det = 1 := by rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  have hR : R.det = 1 := by rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, hL, hU, hR, one_mul, mul_one, mul_one,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_neg, Matrix.det_neg, Matrix.det_one, mul_one,
    Fintype.card_fin] at hdet
  rw [Matrix.charpoly, hdet, ← mul_assoc, ← mul_pow,
    show (-1 : ℝ[X]) * (-1) = 1 by norm_num, one_pow, one_mul]
/-- Exact characteristic polynomial of `linearizedMatrix2DB B₁ B₂ r L H` for any symmetric `H`. -/
theorem linearizedMatrix2DB_charpoly {B₁ B₂ r L : ℝ} {H : Matrix (Fin 3) (Fin 3) ℝ}
    (hSymm : H.IsSymm) (hB₁ : B₁ ≠ 0) (hB₂ : B₂ ≠ 0) (hr : r ≠ 0) (hI : r ^ 2 + B₁ + B₂ ≠ 0) :
    (linearizedMatrix2DB B₁ B₂ r L H).charpoly = X ^ 6 + C (charPolyC2_2DB B₁ B₂ r L H) * X ^ 4 +
      C (charPolyC1_2DB B₁ B₂ r L H) * X ^ 2 + C (charPolyC0_2DB B₁ B₂ r H) := by
  have h10 : H 1 0 = H 0 1 := congr_fun (congr_fun hSymm 0) 1
  have h20 : H 2 0 = H 0 2 := congr_fun (congr_fun hSymm 0) 2
  have h21 : H 2 1 = H 1 2 := congr_fun (congr_fun hSymm 1) 2
  rw [linearizedMatrix2DB, Matrix.charpoly_reindex, charpoly_fromBlocks_zero_one]
  apply Polynomial.funext; intro z; change (Polynomial.evalRingHom z) _ = _
  rw [(Polynomial.evalRingHom z).map_det, show (Polynomial.evalRingHom z).mapMatrix
      ((X : ℝ[X]) ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ[X]) -
        (X : ℝ[X]) • (linearizedBlockA4_2DB B₁ B₂ r L).map C -
        (linearizedBlockA3_2DB B₁ B₂ r H).map C) =
      z ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) - z • linearizedBlockA4_2DB B₁ B₂ r L -
        linearizedBlockA3_2DB B₁ B₂ r H by
    ext i j; simp [Matrix.one_apply, smul_eq_mul, apply_ite (Polynomial.eval z)]; ring,
    Matrix.det_fin_three]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    linearizedBlockA3_2DB, linearizedBlockA4_2DB, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    charPolyC2_2DB, charPolyC1_2DB, charPolyC0_2DB, Matrix.det_fin_three, h10, h20, h21,
    smul_eq_mul, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  field_simp [hB₁, hB₂, hr, hI]; ring
/-- Explicit monic cubic discriminant formula (repairing `-4 c₁²` on line 1027 to `-4 c₁³`). -/
theorem cubicDiscr_monic_eq (c₂ c₁ c₀ : ℝ) : Cubic.discr ⟨(1 : ℝ), c₂, c₁, c₀⟩ =
    -27 * c₀ ^ 2 - 4 * c₁ ^ 3 + 18 * c₀ * c₁ * c₂ + c₁ ^ 2 * c₂ ^ 2 - 4 * c₀ * c₂ ^ 3 := by
  simp only [Cubic.discr]; ring
private lemma cubicDiscr_factor_of_root {c₂ c₁ c₀ r : ℝ}
    (hr : r ^ 3 + c₂ * r ^ 2 + c₁ * r + c₀ = 0) :
    Cubic.discr ⟨(1 : ℝ), c₂, c₁, c₀⟩ = ((c₂ + r) ^ 2 - 4 * (c₁ + r * (c₂ + r))) *
      (r ^ 2 + (c₂ + r) * r + (c₁ + r * (c₂ + r))) ^ 2 := by
  rw [cubicDiscr_monic_eq, show c₀ = -(r ^ 3 + c₂ * r ^ 2 + c₁ * r) by linarith]; ring
private lemma cubic_factor_real_roots {c₂ c₁ c₀ : ℝ} (hd : 0 ≤ Cubic.discr ⟨(1 : ℝ), c₂, c₁, c₀⟩) :
    ∃ r s₁ s₂ : ℝ, s₁ ≤ s₂ ∧
      (∀ w : ℂ, w ^ 3 + (c₂ : ℂ) * w ^ 2 + (c₁ : ℂ) * w + (c₀ : ℂ) =
        (w - (r : ℂ)) * (w - (s₁ : ℂ)) * (w - (s₂ : ℂ))) ∧
      Cubic.discr ⟨(1 : ℝ), c₂, c₁, c₀⟩ = ((r - s₁) * (r - s₂) * (s₁ - s₂)) ^ 2 := by
  obtain ⟨r, hr⟩ := Polynomial.exists_real_root_of_cubic c₂ c₁ c₀
  set p := c₂ + r; set q := c₁ + r * (c₂ + r)
  have hD : 0 ≤ p ^ 2 - 4 * q := by
    by_cases hrep : r ^ 2 + p * r + q = 0
    · nlinarith [sq_nonneg (2 * r + p)]
    · have := sq_pos_of_ne_zero hrep; rw [cubicDiscr_factor_of_root hr] at hd; nlinarith
  let d := Real.sqrt (p ^ 2 - 4 * q); have hd2 : d ^ 2 = p ^ 2 - 4 * q := Real.sq_sqrt hD
  let s₁ := (-p - d) / 2; let s₂ := (-p + d) / 2
  refine ⟨r, s₁, s₂, by dsimp [s₁, s₂]; linarith [Real.sqrt_nonneg (p ^ 2 - 4 * q)], fun w ↦ ?_, ?_⟩
  · rw [mul_assoc, show (w - (s₁ : ℂ)) * (w - (s₂ : ℂ)) = w ^ 2 + (p : ℂ) * w + (q : ℂ) by
      dsimp [s₁, s₂]; push_cast; linear_combination -(by exact_mod_cast hd2 :
        (d : ℂ) ^ 2 = (p : ℂ) ^ 2 - 4 * (q : ℂ)) / 4]
    dsimp [p, q]; push_cast; linear_combination (by exact_mod_cast hr :
      (r : ℂ) ^ 3 + (c₂ : ℂ) * (r : ℂ) ^ 2 + (c₁ : ℂ) * (r : ℂ) + (c₀ : ℂ) = 0)
  · rw [cubicDiscr_factor_of_root hr, show ((r - s₁) * (r - s₂) * (s₁ - s₂)) ^ 2 =
      (s₁ - s₂) ^ 2 * ((r - s₁) * (r - s₂)) ^ 2 by ring,
      show (s₁ - s₂) ^ 2 = p ^ 2 - 4 * q by dsimp [s₁, s₂]; linear_combination hd2,
      show (r - s₁) * (r - s₂) = r ^ 2 + p * r + q by dsimp [s₁, s₂]; linear_combination -hd2 / 4]
private lemma vieta_of_cubic_factor {c₂ c₁ c₀ w₁ w₂ w₃ : ℝ}
    (hfac : ∀ w : ℂ, w ^ 3 + (c₂ : ℂ) * w ^ 2 + (c₁ : ℂ) * w + (c₀ : ℂ) =
      (w - (w₁ : ℂ)) * (w - (w₂ : ℂ)) * (w - (w₃ : ℂ))) :
    c₂ = -(w₁ + w₂ + w₃) ∧ c₁ = w₁ * w₂ + w₁ * w₃ + w₂ * w₃ ∧ c₀ = -(w₁ * w₂ * w₃) := by
  have hc (w : ℂ) : ((c₂ : ℂ) + (w₁ + w₂ + w₃)) * w ^ 2 +
      ((c₁ : ℂ) - (w₁ * w₂ + w₁ * w₃ + w₂ * w₃)) * w + ((c₀ : ℂ) + w₁ * w₂ * w₃) = 0 := by
    linear_combination hfac w
  have h0 := hc 0; have h1 := hc 1; have hm1 := hc (-1)
  refine ⟨Complex.ofReal_injective (by push_cast; linear_combination (h1 + hm1 - 2 * h0) / 2),
    Complex.ofReal_injective (by push_cast; linear_combination (h1 - hm1) / 2),
    Complex.ofReal_injective (by
      simp only [zero_pow two_ne_zero, mul_zero, add_zero, zero_add] at h0
      push_cast; linear_combination h0)⟩
private lemma cubic_real_neg_roots_iff (c₂ c₁ c₀ : ℝ) :
    (∀ w : ℂ, w ^ 3 + (c₂ : ℂ) * w ^ 2 + (c₁ : ℂ) * w + (c₀ : ℂ) = 0 → w.im = 0 ∧ w.re < 0) ↔
      0 ≤ Cubic.discr ⟨(1 : ℝ), c₂, c₁, c₀⟩ ∧ 0 < c₂ ∧ 0 < c₁ ∧ 0 < c₀ := by
  constructor
  · intro hall; obtain ⟨r, hr⟩ := Polynomial.exists_real_root_of_cubic c₂ c₁ c₀
    set p := c₂ + r; set q := c₁ + r * (c₂ + r)
    have hD : 0 ≤ p ^ 2 - 4 * q := by
      by_contra! hlt; let v := Real.sqrt (4 * q - p ^ 2) / 2
      have hv2 : v ^ 2 = (4 * q - p ^ 2) / 4 := by
        dsimp [v]; rw [div_pow, Real.sq_sqrt (by linarith)]; ring
      let w : ℂ := ⟨-p / 2, v⟩
      have hroot : w ^ 3 + (c₂ : ℂ) * w ^ 2 + (c₁ : ℂ) * w + (c₀ : ℂ) = 0 := by
        rw [Polynomial.cubic_factor_of_root (by exact_mod_cast hr :
          (r : ℂ) ^ 3 + (c₂ : ℂ) * (r : ℂ) ^ 2 + (c₁ : ℂ) * (r : ℂ) + (c₀ : ℂ) = 0),
          show w ^ 2 + ((c₂ : ℂ) + r) * w + ((c₁ : ℂ) + r * ((c₂ : ℂ) + r)) = 0 from Complex.ext
            (by simp [w, sq, Complex.add_re, Complex.mul_re, p]; nlinarith [hv2])
            (by simp [w, sq, Complex.add_im, Complex.mul_im, p]; ring), mul_zero]
      exact (div_pos (Real.sqrt_pos.mpr (by linarith)) two_pos).ne' (hall w hroot).1
    have hd : 0 ≤ Cubic.discr ⟨(1 : ℝ), c₂, c₁, c₀⟩ := by
      rw [cubicDiscr_factor_of_root hr]; positivity
    obtain ⟨w₁, w₂, w₃, _, hfac, _⟩ := cubic_factor_real_roots hd
    have hneg (x : ℝ) (hx : (x : ℂ) ^ 3 + c₂ * x ^ 2 + c₁ * x + c₀ = 0) : x < 0 := by
      simpa using (hall x hx).2
    have hw1 := hneg w₁ (by rw [hfac]; ring); have hw2 := hneg w₂ (by rw [hfac]; ring)
    have hw3 := hneg w₃ (by rw [hfac]; ring); obtain ⟨hc2, hc1, hc0⟩ := vieta_of_cubic_factor hfac
    exact ⟨hd, by linarith, by rw [hc1]; nlinarith,
      by rw [hc0]; nlinarith [mul_pos_of_neg_of_neg hw1 hw2]⟩
  · rintro ⟨hd, hc2, hc1, hc0⟩ w hw
    obtain ⟨w₁, w₂, w₃, _, hfac, _⟩ := cubic_factor_real_roots hd
    have him : w.im = 0 := by
      have hw' := hw; rw [hfac, mul_eq_zero, mul_eq_zero] at hw'
      rcases hw' with (h | h) | h <;> rw [sub_eq_zero.mp h, Complex.ofReal_im]
    refine ⟨him, by_contra fun hge ↦ ?_⟩; push Not at hge
    have hre := congr_arg Complex.re hw
    rw [Complex.ext rfl him (z := w) (w := (w.re : ℂ))] at hre
    have hreal : w.re ^ 3 + c₂ * w.re ^ 2 + c₁ * w.re + c₀ = 0 := by
      simpa only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_add,
        Complex.ofReal_re, Complex.zero_re] using hre
    linarith [show 0 ≤ w.re ^ 3 + c₂ * w.re ^ 2 + c₁ * w.re by positivity]
/-- **Cubic Spectral Linear Stability Criterion** (`\label{eq:2DB_Linear_Stability_Criteria}`,
line 1031). -/
theorem sextic_purelyImaginary_roots_iff (c₂ c₁ c₀ : ℝ) :
    (∀ z : ℂ, z ^ 6 + (c₂ : ℂ) * z ^ 4 + (c₁ : ℂ) * z ^ 2 + (c₀ : ℂ) = 0 → z.re = 0 ∧ z ≠ 0) ↔
      0 ≤ Cubic.discr ⟨(1 : ℝ), c₂, c₁, c₀⟩ ∧ 0 < c₂ ∧ 0 < c₁ ∧ 0 < c₀ := by
  rw [← cubic_real_neg_roots_iff]; constructor
  · intro hall w hw; obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq w two_pos
    obtain ⟨hzre, hzne⟩ := hall z (by
      rw [show z ^ 6 = w ^ 3 by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hz],
        show z ^ 4 = w ^ 2 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hz], hz, hw])
    rw [show w = (-(z.im ^ 2) : ℝ) by
      rw [← hz]; apply Complex.ext <;> simp [sq, Complex.mul_re, Complex.mul_im, hzre]]
    exact ⟨Complex.ofReal_im _, by
      rw [Complex.ofReal_re]; linarith [sq_pos_of_ne_zero fun h0 ↦ hzne (Complex.ext hzre h0)]⟩
  · intro hcub z hz; obtain ⟨him, hre⟩ := hcub (z ^ 2) (by linear_combination hz)
    have hzre : z.re = 0 := by
      rcases mul_eq_zero.mp (by simp only [sq, Complex.mul_im] at him; linarith : z.re * z.im = 0)
        with h | h
      · exact h
      · simp only [sq, Complex.mul_re, h] at hre; nlinarith [sq_nonneg z.re]
    exact ⟨hzre, fun h0 ↦ by simp [h0] at hre⟩
/-- Strict discriminant variant: `0 < Cubic.discr ⟨1, c₂, c₁, c₀⟩ ∧ c₂, c₁, c₀ > 0` iff the cubic
in `z²` splits into three distinct strictly negative real roots. -/
theorem sextic_distinct_purelyImaginary_roots_iff (c₂ c₁ c₀ : ℝ) :
    (0 < Cubic.discr ⟨(1 : ℝ), c₂, c₁, c₀⟩ ∧ 0 < c₂ ∧ 0 < c₁ ∧ 0 < c₀) ↔
      ∃ w₁ w₂ w₃ : ℝ, w₁ < w₂ ∧ w₂ < w₃ ∧ w₃ < 0 ∧
        ∀ z : ℂ, z ^ 6 + (c₂ : ℂ) * z ^ 4 + (c₁ : ℂ) * z ^ 2 + (c₀ : ℂ) =
          (z ^ 2 - (w₁ : ℂ)) * (z ^ 2 - (w₂ : ℂ)) * (z ^ 2 - (w₃ : ℂ)) := by
  constructor
  · rintro ⟨hd, hc2, hc1, hc0⟩
    obtain ⟨r, s₁, s₂, hs12, hfac, hdiscr⟩ := cubic_factor_real_roots hd.le
    have hall := (cubic_real_neg_roots_iff c₂ c₁ c₀).mpr ⟨hd.le, hc2, hc1, hc0⟩
    have hne : (r - s₁) * (r - s₂) * (s₁ - s₂) ≠ 0 := fun h0 ↦ by rw [h0] at hdiscr; linarith
    have hrs₁ : r ≠ s₁ := sub_ne_zero.mp (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
    have hrs₂ : r ≠ s₂ := sub_ne_zero.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hne))
    have hs12' : s₁ < s₂ := lt_of_le_of_ne hs12 (sub_ne_zero.mp (right_ne_zero_of_mul hne))
    have hr_neg : r < 0 := by simpa using (hall r (by rw [hfac]; ring)).2
    have hs₂_neg : s₂ < 0 := by simpa using (hall s₂ (by rw [hfac]; ring)).2
    have hfac6 (z : ℂ) : z ^ 6 + (c₂ : ℂ) * z ^ 4 + (c₁ : ℂ) * z ^ 2 + (c₀ : ℂ) =
        (z ^ 2 - (r : ℂ)) * (z ^ 2 - (s₁ : ℂ)) * (z ^ 2 - (s₂ : ℂ)) := by
      linear_combination hfac (z ^ 2)
    rcases lt_or_gt_of_ne hrs₁ with hlt | hgt
    · exact ⟨r, s₁, s₂, hlt, hs12', hs₂_neg, hfac6⟩
    · rcases lt_or_gt_of_ne hrs₂ with hlt2 | hgt2
      · exact ⟨s₁, r, s₂, hgt, hlt2, hs₂_neg, fun z ↦ by rw [hfac6 z]; ring⟩
      · exact ⟨s₁, s₂, r, hs12', hgt2, hr_neg, fun z ↦ by rw [hfac6 z]; ring⟩
  · rintro ⟨w₁, w₂, w₃, h12, h23, h30, hfac6⟩
    have hfac3 : ∀ w : ℂ, w ^ 3 + (c₂ : ℂ) * w ^ 2 + (c₁ : ℂ) * w + (c₀ : ℂ) =
        (w - (w₁ : ℂ)) * (w - (w₂ : ℂ)) * (w - (w₃ : ℂ)) := fun w ↦ by
      obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq w two_pos; linear_combination hfac6 z
    obtain ⟨hc2, hc1, hc0⟩ := vieta_of_cubic_factor hfac3
    have h10 : w₁ < 0 := h12.trans (h23.trans h30); have h20 : w₂ < 0 := h23.trans h30
    refine ⟨?_, by linarith, by rw [hc1]; nlinarith,
      by rw [hc0]; nlinarith [mul_pos_of_neg_of_neg h10 h20]⟩
    rw [show Cubic.discr ⟨(1 : ℝ), c₂, c₁, c₀⟩ = ((w₁ - w₂) * (w₁ - w₃) * (w₂ - w₃)) ^ 2 by
      rw [cubicDiscr_monic_eq, hc2, hc1, hc0]; ring]
    exact sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h12.ne)
      (sub_ne_zero.mpr (h12.trans h23).ne)) (sub_ne_zero.mpr h23.ne))

/-! ### 6. Counterexamples for Erratum 5 (Lines 1025–1027) -/

/-- Counterexample on equal-mass `TwoDumbbells` (`M₁ = M₂ = xᵢⱼ = ℓ₁ = ℓ₂ = 1/2`, `r = 4`):
the printed `c₁, c₀` (lines 1025–1026) disagree with `charpoly`, and the printed `-4 c₁²`
discriminant (line 1027) is negative while the true discriminant and `cᵢ` are strictly positive. -/
theorem paper_charpoly_and_discr_counterexample :
    ∃ (S : TwoDumbbells) (r L : ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ),
      let c₂ := charPolyC2_2DB S.moi₁ S.moi₂ r L H; let c₁ := charPolyC1_2DB S.moi₁ S.moi₂ r L H
      let c₀ := charPolyC0_2DB S.moi₁ S.moi₂ r H
      0 < r ∧ 0 < L ∧ H.IsSymm ∧ H.PosDef ∧ H 0 1 = 0 ∧ H 0 2 = 0 ∧
      L ^ 2 = S.angMomSq2DB r 0 0 ∧ (∀ u v : Fin 2, 0 < S.dist2DB u v r 0 0) ∧
      (linearizedMatrix2DB S.moi₁ S.moi₂ r L H).charpoly =
        X ^ 6 + C c₂ * X ^ 4 + C c₁ * X ^ 2 + C c₀ ∧
      0 < c₂ ∧ 0 < c₁ ∧ 0 < c₀ ∧ 0 < Cubic.discr ⟨1, c₂, c₁, c₀⟩ ∧
      (4 * L ^ 2 / (S.moi₁ * S.moi₂ * (r ^ 2 + S.moiSum) ^ 3) *
          (S.moi₁ ^ 2 * H 2 2 + S.moi₂ ^ 2 * H 1 1 - 2 * S.moi₁ * S.moi₂ * H 1 2) +
        (r ^ 2 + S.moiSum) / (S.moi₁ * S.moi₂ * r ^ 2) * (H 1 1 * H 2 2 - (H 1 2) ^ 2) +
        (r ^ 2 + S.moi₁) / (S.moi₁ * r ^ 2) * (H 0 0 * H 1 1 - (H 1 1) ^ 2) +
        (r ^ 2 + S.moi₂) / (S.moi₂ * r ^ 2) * (H 0 0 * H 2 2 - (H 2 2) ^ 2) +
        2 / r ^ 2 * (H 0 0 * H 1 2 - H 1 1 * H 2 2)) ≠ c₁ ∧
      (-(r ^ 2 + S.moiSum) / (S.moi₁ * S.moi₂ * r ^ 2) *
          (H 1 1 * ((H 2 2) ^ 2 - H 0 0 * H 2 2) + H 0 0 * (H 1 2) ^ 2) -
        (r ^ 2 + S.moiSum) / (S.moi₁ * S.moi₂ * r ^ 2) *
          ((H 1 1) ^ 2 * H 2 2 - 2 * H 1 1 * H 2 2 * H 1 2)) ≠ c₀ ∧
      -27 * c₀ ^ 2 - 4 * c₁ ^ 2 + 18 * c₀ * c₁ * c₂ + c₁ ^ 2 * c₂ ^ 2 - 4 * c₀ * c₂ ^ 3 < 0 := by
  let S := TwoDumbbells.equalMass (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hB₁ : S.moi₁ = 1 / 8 := by rw [TwoDumbbells.moi₁_def]; simp [S]; norm_num
  have hB₂ : S.moi₂ = 1 / 8 := by rw [TwoDumbbells.moi₂_def]; simp [S]; norm_num
  have hBs : S.moiSum = 1 / 4 := by rw [TwoDumbbells.moiSum_def, hB₁, hB₂]; norm_num
  have hsq {a b : ℝ} (hb : 0 ≤ b) (h : a = b ^ 2) : Real.sqrt a = b := by rw [h, Real.sqrt_sq hb]
  have hd00 : S.dist2DB 0 0 4 0 0 = 4 := hsq (by norm_num) (by simp [S]; norm_num)
  have hd01 : S.dist2DB 0 1 4 0 0 = 9 / 2 := hsq (by norm_num) (by simp [S]; norm_num)
  have hd10 : S.dist2DB 1 0 4 0 0 = 7 / 2 := hsq (by norm_num) (by simp [S]; norm_num)
  have hd11 : S.dist2DB 1 1 4 0 0 = 4 := hsq (by norm_num) (by simp [S]; norm_num)
  have hg_val : S.angMomSq2DB 4 0 0 = ((4 ^ 2 + (1 / 4 : ℝ)) ^ 2 / 4) *
      ((1 / 4 : ℝ) * (1 / 4 ^ 2 + 1 / (9 / 2) ^ 2 + 1 / (7 / 2) ^ 2 + 1 / 4 ^ 2)) := by
    rw [S.angMomSq2DB_expand, hBs, hd00, hd01, hd10, hd11]; simp [S]; norm_num
  have hg_pos : 0 < S.angMomSq2DB 4 0 0 := by rw [hg_val]; norm_num
  let L := Real.sqrt (S.angMomSq2DB 4 0 0); have hL2 : L ^ 2 = S.angMomSq2DB 4 0 0 :=
    Real.sq_sqrt hg_pos.le
  let H : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![14 / 1000, 0, 0], ![0, 3 / 1000, 1 / 10000], ![0, 1 / 10000, 3 / 1000]]
  have hSymm : H.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  have hPosDef : H.PosDef := (posDef_fin3_blockDiag_iff (by simp [H]) (by simp [H]) (by simp [H])
    (by simp [H])).mpr ⟨by norm_num [H], (posDef_fin2_iff (by ext i j; fin_cases i <;> fin_cases j
      <;> simp [H])).mpr (by rw [Matrix.det_fin_two]; norm_num [H])⟩
  refine ⟨S, 4, L, H, by norm_num, Real.sqrt_pos.mpr hg_pos, hSymm, hPosDef, by simp [H],
    by simp [H], hL2, fun u v ↦ by fin_cases u <;> fin_cases v <;> simp [hd00, hd01, hd10, hd11],
    linearizedMatrix2DB_charpoly (L := L) hSymm S.moi₁_pos.ne' S.moi₂_pos.ne' (by norm_num)
      (by linarith [S.moi₁_pos, S.moi₂_pos]), ?_⟩
  simp only [cubicDiscr_monic_eq, charPolyC2_2DB, charPolyC1_2DB, charPolyC0_2DB,
    hB₁, hB₂, hBs, hL2, hg_val, Matrix.det_fin_three]; norm_num [H]
/-- Direct algebraic counterexample for the `-4 c₁²` typo (line 1027). -/
theorem paper_cubicDiscr_counterexample :
    let c₂ : ℝ := 3 / 10; let c₁ : ℝ := 3 / 100; let c₀ : ℝ := 1 / 1000
    (∀ z : ℂ, z ^ 6 + (c₂ : ℂ) * z ^ 4 + (c₁ : ℂ) * z ^ 2 + (c₀ : ℂ) = 0 → z.re = 0 ∧ z ≠ 0) ∧
    Cubic.discr ⟨(1 : ℝ), c₂, c₁, c₀⟩ = 0 ∧
    -27 * c₀ ^ 2 - 4 * c₁ ^ 2 + 18 * c₀ * c₁ * c₂ + c₁ ^ 2 * c₂ ^ 2 - 4 * c₀ * c₂ ^ 3 < 0 := by
  have hd : Cubic.discr ⟨(1 : ℝ), 3 / 10, 3 / 100, 1 / 1000⟩ = 0 := by
    rw [cubicDiscr_monic_eq]; norm_num
  exact ⟨(sextic_purelyImaginary_roots_iff (3 / 10) (3 / 100) (1 / 1000)).mpr
    ⟨by linarith [hd], by norm_num, by norm_num, by norm_num⟩, hd, by norm_num⟩

end Papers.arxiv_2307_01935
