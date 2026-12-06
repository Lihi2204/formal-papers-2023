module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinrich Freistuhler, "A Causal Formulation
   of Dissipative Relativistic Fluid Dynamics with or without Diffusion", arXiv:2301.05424 (v1),
   https://arxiv.org/abs/2301.05424v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.MinkowskiSpace
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Causal Relativistic Fluid Dynamics: Foundational Definitions and Tensors

Foundational Minkowski geometry (including convenience bilinearity lemmas
`minkowskiInner_add_left`, `minkowskiInner_add_right`, `minkowskiInner_smul_left`,
`minkowskiInner_smul_right` for `PseudoEuclidean.minkowskiInner`), Lorentzian orthogonal
decomposition, ideal polytropic thermodynamics, dissipation parameter algebra, covariant and
rest-frame relativistic Navier--Stokes dissipation tensors, and conservation laws for
`arXiv:2301.05424v1`.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2301_05424

open PseudoEuclidean TauCeti.Manifold
open scoped BigOperators Matrix

/-! ### 1. Minkowski Metric and Lorentzian Orthogonal Decomposition -/

section MinkowskiGeometry

/-- Diagonal Minkowski metric tensor `g^{αβ}` of signature `(-, +, +, +)` on `Fin 4`. -/
def minkowskiMetric (α β : Fin 4) : ℝ :=
  if α = β then minkowski13Sign α else 0

/-- Definitional unfolding of `minkowskiMetric`. -/
theorem minkowskiMetric_def :
    minkowskiMetric = fun α β ↦ if α = β then minkowski13Sign α else 0 := by rfl

/-- Coordinate formula for `minkowskiMetric`. -/
@[simp] theorem minkowskiMetric_apply (α β : Fin 4) :
    minkowskiMetric α β = if α = β then minkowski13Sign α else 0 := by rfl

/-- Symmetry of the Minkowski metric tensor. -/
theorem minkowskiMetric_symm (α β : Fin 4) :
    minkowskiMetric α β = minkowskiMetric β α := by
  by_cases h : α = β
  · subst h; rfl
  · simp [h, Ne.symm h]

/-- Diagonal entries of `minkowskiMetric`. -/
theorem minkowskiMetric_self (α : Fin 4) : minkowskiMetric α α = minkowski13Sign α := by
  simp

/-- Off-diagonal entries of `minkowskiMetric` vanish. -/
theorem minkowskiMetric_of_ne {α β : Fin 4} (h : α ≠ β) : minkowskiMetric α β = 0 := by
  simp [h]

/-- Self-contraction of `minkowskiMetric` yields the Kronecker delta. -/
theorem minkowskiMetric_mul_self_sum (α β : Fin 4) :
    ∑ γ : Fin 4, minkowskiMetric α γ * minkowskiMetric γ β = if α = β then 1 else 0 := by
  fin_cases α <;> fin_cases β <;> simp

/-- Contracting `minkowskiMetric` with a vector applies the Minkowski signature. -/
theorem sum_minkowskiMetric_mul (α : Fin 4) (v : Fin 4 → ℝ) :
    ∑ β : Fin 4, minkowskiMetric α β * v β = minkowski13Sign α * v α := by
  fin_cases α <;> simp

/-- Contracting `minkowskiMetric` with two vectors yields `minkowskiInner`. -/
theorem sum_mul_minkowskiMetric_mul (u v : Fin 4 → ℝ) :
    ∑ α : Fin 4, ∑ β : Fin 4, minkowskiMetric α β * u α * v β = minkowskiInner u v := by
  simp only [Fin.sum_univ_four, minkowskiMetric_apply, minkowskiInner_apply]
  simp only [minkowski13Sign_zero, minkowski13Sign_one, minkowski13Sign_two, minkowski13Sign_three]
  norm_num

/-- Index-lowering map `v_α = g_{αβ} v^β = minkowski13Sign α * v α` on `Fin 4 → ℝ`. -/
def lowerIndex (v : Fin 4 → ℝ) (α : Fin 4) : ℝ := minkowski13Sign α * v α

/-- Definitional unfolding of `lowerIndex`. -/
theorem lowerIndex_def : lowerIndex = fun v α ↦ minkowski13Sign α * v α := by rfl

/-- Coordinate formula for `lowerIndex`. -/
@[simp] theorem lowerIndex_apply (v : Fin 4 → ℝ) (α : Fin 4) :
    lowerIndex v α = minkowski13Sign α * v α := by rfl

/-- Index-raising map `v^α = g^{αβ} v_β`, identical to `lowerIndex` in Minkowski coordinates. -/
def raiseIndex (v : Fin 4 → ℝ) (α : Fin 4) : ℝ := lowerIndex v α

/-- Definitional unfolding of `raiseIndex`. -/
theorem raiseIndex_def : raiseIndex = lowerIndex := by rfl

/-- Coordinate formula for `raiseIndex`. -/
@[simp] theorem raiseIndex_apply (v : Fin 4 → ℝ) (α : Fin 4) :
    raiseIndex v α = minkowski13Sign α * v α := by rfl

/-- `lowerIndex` is an involution on `Fin 4 → ℝ`. -/
@[simp] theorem lowerIndex_lowerIndex (v : Fin 4 → ℝ) : lowerIndex (lowerIndex v) = v := by
  ext α; fin_cases α <;> simp

/-- Coordinatewise involution identity for `lowerIndex`. -/
theorem lowerIndex_lowerIndex_apply (v : Fin 4 → ℝ) (α : Fin 4) :
    lowerIndex (lowerIndex v) α = v α := by
  rw [lowerIndex_lowerIndex]

/-- Pairing a vector with an index-lowered vector yields `minkowskiInner`. -/
theorem sum_mul_lowerIndex (u v : Fin 4 → ℝ) :
    ∑ α : Fin 4, u α * lowerIndex v α = minkowskiInner u v := by
  simp only [Fin.sum_univ_four, lowerIndex_apply, minkowskiInner_apply,
    minkowski13Sign_zero, minkowski13Sign_one, minkowski13Sign_two, minkowski13Sign_three]
  ring

/-- Pairing an index-lowered vector with a vector yields `minkowskiInner`. -/
theorem sum_lowerIndex_mul (u v : Fin 4 → ℝ) :
    ∑ α : Fin 4, lowerIndex u α * v α = minkowskiInner u v := by
  simp only [Fin.sum_univ_four, lowerIndex_apply, minkowskiInner_apply,
    minkowski13Sign_zero, minkowski13Sign_one, minkowski13Sign_two, minkowski13Sign_three]
  ring

/-- `lowerIndex` is an isometry of `minkowskiInner`. -/
theorem minkowskiInner_lowerIndex (u v : Fin 4 → ℝ) :
    minkowskiInner (lowerIndex u) (lowerIndex v) = minkowskiInner u v := by
  simp only [minkowskiInner_apply, lowerIndex_apply,
    minkowski13Sign_zero, minkowski13Sign_one, minkowski13Sign_two, minkowski13Sign_three]
  ring

/-- Additivity of `minkowskiInner` in the left argument. -/
theorem minkowskiInner_add_left (u₁ u₂ v : Fin 4 → ℝ) :
    minkowskiInner (u₁ + u₂) v = minkowskiInner u₁ v + minkowskiInner u₂ v := by
  rw [minkowskiInner_def, signedInner_add_left, ← minkowskiInner_def, ← minkowskiInner_def]

/-- Additivity of `minkowskiInner` in the right argument. -/
theorem minkowskiInner_add_right (u v₁ v₂ : Fin 4 → ℝ) :
    minkowskiInner u (v₁ + v₂) = minkowskiInner u v₁ + minkowskiInner u v₂ := by
  rw [minkowskiInner_def, signedInner_add_right, ← minkowskiInner_def, ← minkowskiInner_def]

/-- Scalar homogeneity of `minkowskiInner` in the left argument. -/
theorem minkowskiInner_smul_left (c : ℝ) (u v : Fin 4 → ℝ) :
    minkowskiInner (c • u) v = c * minkowskiInner u v := by
  rw [minkowskiInner_def, signedInner_smul_left, ← minkowskiInner_def]

/-- Scalar homogeneity of `minkowskiInner` in the right argument. -/
theorem minkowskiInner_smul_right (c : ℝ) (u v : Fin 4 → ℝ) :
    minkowskiInner u (c • v) = c * minkowskiInner u v := by
  rw [minkowskiInner_def, signedInner_smul_right, ← minkowskiInner_def]

/-- Predicate asserting that `U : Fin 4 → ℝ` is a unit timelike 4-velocity (`⟨U, U⟩ = -1`). -/
def IsUnitTimelike (U : Fin 4 → ℝ) : Prop := minkowskiInner U U = -1

/-- Definitional unfolding of `IsUnitTimelike`. -/
theorem isUnitTimelike_def : IsUnitTimelike = fun U ↦ minkowskiInner U U = -1 := by rfl

/-- Characterization of `IsUnitTimelike` in terms of `minkowskiInner`. -/
theorem isUnitTimelike_eq (U : Fin 4 → ℝ) :
    IsUnitTimelike U ↔ minkowskiInner U U = -1 := by exact Iff.rfl

/-- Coordinate characterization of `IsUnitTimelike`. -/
@[simp] theorem isUnitTimelike_iff (U : Fin 4 → ℝ) :
    IsUnitTimelike U ↔ -U 0 * U 0 + U 1 * U 1 + U 2 * U 2 + U 3 * U 3 = -1 := by
  rw [isUnitTimelike_eq, minkowskiInner_apply]

/-- A unit timelike vector is timelike with respect to `minkowskiBilin`. -/
theorem IsUnitTimelike.isTimelikeVec {U : Fin 4 → ℝ} (hU : IsUnitTimelike U) :
    IsTimelikeVec minkowskiBilin U := by
  rw [isTimelikeVec_minkowskiBilin_iff, (isUnitTimelike_eq U).mp hU]
  norm_num

/-- The squared time component of a unit timelike vector is at least `1`. -/
theorem IsUnitTimelike.one_le_sq_zero {U : Fin 4 → ℝ} (hU : IsUnitTimelike U) :
    1 ≤ U 0 ^ 2 := by
  rw [isUnitTimelike_iff] at hU
  nlinarith [sq_nonneg (U 1), sq_nonneg (U 2), sq_nonneg (U 3)]

/-- The time component of a unit timelike vector is nonzero. -/
theorem IsUnitTimelike.apply_zero_ne_zero {U : Fin 4 → ℝ} (hU : IsUnitTimelike U) :
    U 0 ≠ 0 := by
  intro h0
  have h1 := hU.one_le_sq_zero
  rw [h0] at h1
  norm_num at h1

/-- Orthogonal spatial projector `Π^{αβ} = g^{αβ} + U^α U^β` relative to `U`. -/
def projTensor (U : Fin 4 → ℝ) (α β : Fin 4) : ℝ :=
  minkowskiMetric α β + U α * U β

/-- Definitional unfolding of `projTensor`. -/
theorem projTensor_def :
    projTensor = fun U α β ↦ minkowskiMetric α β + U α * U β := by rfl

/-- Unexpanded formula for `projTensor` in terms of `minkowskiMetric`. -/
theorem projTensor_eq (U : Fin 4 → ℝ) (α β : Fin 4) :
    projTensor U α β = minkowskiMetric α β + U α * U β := by rfl

/-- Coordinate formula for `projTensor`. -/
@[simp] theorem projTensor_apply (U : Fin 4 → ℝ) (α β : Fin 4) :
    projTensor U α β = (if α = β then minkowski13Sign α else 0) + U α * U β := by rfl

/-- Symmetry of `projTensor`. -/
theorem projTensor_symm (U : Fin 4 → ℝ) (α β : Fin 4) :
    projTensor U α β = projTensor U β α := by
  rw [projTensor_eq, projTensor_eq, minkowskiMetric_symm, mul_comm]

/-- Right contraction of `projTensor U` with `lowerIndex U` vanishes when `IsUnitTimelike U`. -/
theorem projTensor_mul_lowerIndex_self {U : Fin 4 → ℝ} (hU : IsUnitTimelike U) (α : Fin 4) :
    ∑ β : Fin 4, projTensor U α β * lowerIndex U β = 0 := by
  rw [isUnitTimelike_iff] at hU
  fin_cases α <;>
    · simp only [Fin.sum_univ_four, projTensor_apply, lowerIndex_apply,
        minkowski13Sign_zero, minkowski13Sign_one, minkowski13Sign_two, minkowski13Sign_three]
      norm_num
      linear_combination U _ * hU

/-- Left contraction of `lowerIndex U` with `projTensor U` vanishes when `IsUnitTimelike U`. -/
theorem lowerIndex_mul_projTensor_self {U : Fin 4 → ℝ} (hU : IsUnitTimelike U) (β : Fin 4) :
    ∑ α : Fin 4, lowerIndex U α * projTensor U α β = 0 := by
  simp_rw [mul_comm (lowerIndex U _), projTensor_symm U _ β]
  exact projTensor_mul_lowerIndex_self hU β

/-- Idempotency of `projTensor U` against `minkowskiMetric` when `IsUnitTimelike U`. -/
theorem projTensor_idemp {U : Fin 4 → ℝ} (hU : IsUnitTimelike U) (α β : Fin 4) :
    ∑ γ : Fin 4, ∑ δ : Fin 4,
      projTensor U α γ * minkowskiMetric γ δ * projTensor U δ β = projTensor U α β := by
  rw [isUnitTimelike_eq, ← sum_mul_lowerIndex] at hU
  have hinner : ∀ γ : Fin 4,
      ∑ δ : Fin 4, projTensor U α γ * minkowskiMetric γ δ * projTensor U δ β =
        projTensor U α γ * (minkowski13Sign γ * projTensor U γ β) := fun γ ↦ by
    simp_rw [mul_assoc, ← Finset.mul_sum, sum_minkowskiMetric_mul]
  simp_rw [hinner, projTensor_eq, add_mul, mul_add, Finset.sum_add_distrib]
  have h1 : ∑ γ : Fin 4, minkowskiMetric α γ * (minkowski13Sign γ * minkowskiMetric γ β) =
      minkowskiMetric α β := by
    rw [Finset.sum_eq_single α]
    · rw [minkowskiMetric_self, ← mul_assoc, isCausalSignVec_minkowski13Sign.mul_self α, one_mul]
    · intro γ _ hγα
      rw [minkowskiMetric_of_ne hγα.symm, zero_mul]
    · intro ha; exact absurd (Finset.mem_univ α) ha
  have h2 : ∑ γ : Fin 4, minkowskiMetric α γ * (minkowski13Sign γ * (U γ * U β)) =
      U α * U β := by
    rw [Finset.sum_eq_single α]
    · rw [minkowskiMetric_self, ← mul_assoc, isCausalSignVec_minkowski13Sign.mul_self α, one_mul]
    · intro γ _ hγα
      rw [minkowskiMetric_of_ne hγα.symm, zero_mul]
    · intro ha; exact absurd (Finset.mem_univ α) ha
  have h3 : ∑ γ : Fin 4, U α * U γ * (minkowski13Sign γ * minkowskiMetric γ β) =
      U α * U β := by
    rw [Finset.sum_eq_single β]
    · rw [minkowskiMetric_self, isCausalSignVec_minkowski13Sign.mul_self β, mul_one]
    · intro γ _ hγβ
      rw [minkowskiMetric_of_ne hγβ, mul_zero, mul_zero]
    · intro hb; exact absurd (Finset.mem_univ β) hb
  have h4 : ∑ γ : Fin 4, U α * U γ * (minkowski13Sign γ * (U γ * U β)) = -(U α * U β) := by
    have hterm : ∀ γ : Fin 4,
        U α * U γ * (minkowski13Sign γ * (U γ * U β)) =
          (U α * U β) * (U γ * lowerIndex U γ) := fun γ ↦ by
      rw [lowerIndex_apply]; ring
    simp_rw [hterm, ← Finset.mul_sum, hU]
    ring
  rw [h1, h2, h3, h4]
  ring

/-- Parallel scalar component `-(⟨U, v⟩)` of `v` along `U`. -/
def velParallel (U v : Fin 4 → ℝ) : ℝ := -(minkowskiInner U v)

/-- Definitional unfolding of `velParallel`. -/
theorem velParallel_def : velParallel = fun U v ↦ -(minkowskiInner U v) := by rfl

/-- Unexpanded formula for `velParallel` in terms of `minkowskiInner`. -/
theorem velParallel_eq (U v : Fin 4 → ℝ) : velParallel U v = -(minkowskiInner U v) := by rfl

/-- Coordinate formula for `velParallel`. -/
@[simp] theorem velParallel_apply (U v : Fin 4 → ℝ) :
    velParallel U v = -(-U 0 * v 0 + U 1 * v 1 + U 2 * v 2 + U 3 * v 3) := by
  rw [velParallel_eq, minkowskiInner_apply]

/-- Orthogonal projection `v + ⟨U, v⟩ U` of `v` onto `U⊥`. -/
def velOrth (U v : Fin 4 → ℝ) : Fin 4 → ℝ := v + minkowskiInner U v • U

/-- Definitional unfolding of `velOrth`. -/
theorem velOrth_def : velOrth = fun U v ↦ v + minkowskiInner U v • U := by rfl

/-- Unexpanded formula for `velOrth`. -/
theorem velOrth_eq (U v : Fin 4 → ℝ) : velOrth U v = v + minkowskiInner U v • U := by rfl

/-- Coordinate formula for `velOrth`. -/
@[simp] theorem velOrth_apply (U v : Fin 4 → ℝ) (α : Fin 4) :
    velOrth U v α = v α + (-U 0 * v 0 + U 1 * v 1 + U 2 * v 2 + U 3 * v 3) * U α := by
  simp [velOrth_eq]

/-- Orthogonal decomposition `v = velParallel U v • U + velOrth U v`. -/
theorem vel_decomp (U v : Fin 4 → ℝ) :
    v = velParallel U v • U + velOrth U v := by
  rw [velParallel_eq, velOrth_eq, neg_smul, add_comm v, ← add_assoc, neg_add_cancel, zero_add]

/-- The projected vector `velOrth U v` is Minkowski-orthogonal to a unit timelike `U`. -/
theorem minkowskiInner_velOrth {U : Fin 4 → ℝ} (hU : IsUnitTimelike U) (v : Fin 4 → ℝ) :
    minkowskiInner U (velOrth U v) = 0 := by
  rw [isUnitTimelike_eq] at hU
  rw [velOrth_eq, minkowskiInner_add_right, minkowskiInner_smul_right, hU]
  ring

/-- Minkowski inner product splits orthogonally along `U` and `U⊥`. -/
theorem minkowskiInner_decomp {U : Fin 4 → ℝ} (hU : IsUnitTimelike U) (u v : Fin 4 → ℝ) :
    minkowskiInner u v =
      -(velParallel U u * velParallel U v) + minkowskiInner (velOrth U u) (velOrth U v) := by
  rw [isUnitTimelike_eq] at hU
  rw [velParallel_eq, velParallel_eq, velOrth_eq, velOrth_eq,
    minkowskiInner_add_left, minkowskiInner_add_right, minkowskiInner_add_right,
    minkowskiInner_smul_left, minkowskiInner_smul_right, minkowskiInner_smul_left,
    minkowskiInner_smul_right, minkowskiInner_comm u U, hU]
  ring

/-- Contracting `projTensor U` with `lowerIndex v` yields `velOrth U v`. -/
theorem sum_projTensor_mul_lowerIndex (U v : Fin 4 → ℝ) (α : Fin 4) :
    ∑ β : Fin 4, projTensor U α β * lowerIndex v β = velOrth U v α := by
  fin_cases α <;>
    · simp only [Fin.sum_univ_four, projTensor_apply, lowerIndex_apply, velOrth_apply,
        minkowski13Sign_zero, minkowski13Sign_one, minkowski13Sign_two, minkowski13Sign_three]
      norm_num
      ring

/-- Any vector Minkowski-orthogonal to a unit timelike vector `U` has non-negative norm squared. -/
theorem minkowskiInner_self_nonneg_of_orth {U w : Fin 4 → ℝ}
    (hU : IsUnitTimelike U) (hw : minkowskiInner U w = 0) :
    0 ≤ minkowskiInner w w := by
  have hU0 : 0 < U 0 ^ 2 := lt_of_lt_of_le zero_lt_one hU.one_le_sq_zero
  rw [isUnitTimelike_iff] at hU
  rw [minkowskiInner_apply] at hw ⊢
  have hid : U 0 ^ 2 * (-w 0 * w 0 + w 1 * w 1 + w 2 * w 2 + w 3 * w 3) =
      (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) + (U 1 * w 2 - U 2 * w 1) ^ 2 +
        (U 2 * w 3 - U 3 * w 2) ^ 2 + (U 3 * w 1 - U 1 * w 3) ^ 2 := by
    linear_combination -(w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) * hU +
      (U 0 * w 0 + U 1 * w 1 + U 2 * w 2 + U 3 * w 3) * hw
  have hnonneg : 0 ≤ U 0 ^ 2 * (-w 0 * w 0 + w 1 * w 1 + w 2 * w 2 + w 3 * w 3) := by
    rw [hid]
    positivity
  exact nonneg_of_mul_nonneg_right hnonneg hU0

/-- A vector orthogonal to a unit timelike `U` is null if and only if it is zero. -/
theorem minkowskiInner_self_eq_zero_iff_of_orth {U w : Fin 4 → ℝ}
    (hU : IsUnitTimelike U) (hw : minkowskiInner U w = 0) :
    minkowskiInner w w = 0 ↔ w = 0 := by
  refine ⟨fun hww ↦ ?_, fun h0 ↦ by simp [h0]⟩
  have hU0 : U 0 ≠ 0 := hU.apply_zero_ne_zero
  rw [isUnitTimelike_iff] at hU
  rw [minkowskiInner_apply] at hw hww
  have hid : U 0 ^ 2 * (-w 0 * w 0 + w 1 * w 1 + w 2 * w 2 + w 3 * w 3) =
      (w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) + (U 1 * w 2 - U 2 * w 1) ^ 2 +
        (U 2 * w 3 - U 3 * w 2) ^ 2 + (U 3 * w 1 - U 1 * w 3) ^ 2 := by
    linear_combination -(w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2) * hU +
      (U 0 * w 0 + U 1 * w 1 + U 2 * w 2 + U 3 * w 3) * hw
  rw [hww, mul_zero] at hid
  have hw1 : w 1 = 0 := by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]
  have hw2 : w 2 = 0 := by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]
  have hw3 : w 3 = 0 := by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]
  have hw0 : w 0 = 0 := by
    rw [hw1, hw2, hw3] at hw
    have : U 0 * w 0 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hU0
  ext α
  fin_cases α <;> assumption

/-- Cauchy--Schwarz inequality on the spacelike orthogonal complement `U⊥`. -/
theorem sq_minkowskiInner_orth_le {U w z : Fin 4 → ℝ}
    (hU : IsUnitTimelike U) (hw : minkowskiInner U w = 0) (hz : minkowskiInner U z = 0) :
    minkowskiInner w z ^ 2 ≤ minkowskiInner w w * minkowskiInner z z := by
  have hz_nonneg : 0 ≤ minkowskiInner z z := minkowskiInner_self_nonneg_of_orth hU hz
  rcases eq_or_lt_of_le hz_nonneg with hzz | hzz_pos
  · have hz0 : z = 0 := (minkowskiInner_self_eq_zero_iff_of_orth hU hz).mp hzz.symm
    simp [hz0]
  · set a := minkowskiInner z z
    set b := minkowskiInner w z
    set c := minkowskiInner w w
    have hcomb : minkowskiInner U (w + (-b / a) • z) = 0 := by
      rw [minkowskiInner_add_right, minkowskiInner_smul_right, hw, hz, mul_zero, add_zero]
    have hnonneg : 0 ≤ minkowskiInner (w + (-b / a) • z) (w + (-b / a) • z) :=
      minkowskiInner_self_nonneg_of_orth hU hcomb
    have hquad : minkowskiInner (w + (-b / a) • z) (w + (-b / a) • z) =
        c + 2 * (-b / a) * b + (-b / a) ^ 2 * a := by
      rw [minkowskiInner_add_left, minkowskiInner_add_right, minkowskiInner_add_right,
        minkowskiInner_smul_left, minkowskiInner_smul_right, minkowskiInner_smul_left,
        minkowskiInner_smul_right, minkowskiInner_comm z w]
      change c + (-b / a) * b + ((-b / a) * b + (-b / a) * ((-b / a) * a)) = _
      ring
    rw [hquad] at hnonneg
    have hmul : 0 ≤ a * (c + 2 * (-b / a) * b + (-b / a) ^ 2 * a) :=
      mul_nonneg hzz_pos.le hnonneg
    have hid : a * (c + 2 * (-b / a) * b + (-b / a) ^ 2 * a) = c * a - b ^ 2 := by
      field_simp [hzz_pos.ne']
      ring
    linarith [hmul, hid]

/-- Standard fluid rest-frame velocity `e_0 = (1, 0, 0, 0)`. -/
def restVelocity : Fin 4 → ℝ := ![1, 0, 0, 0]

/-- Definitional unfolding of `restVelocity`. -/
theorem restVelocity_def : restVelocity = ![1, 0, 0, 0] := by rfl

/-- Coordinate formula for `restVelocity`. -/
@[simp] theorem restVelocity_apply (α : Fin 4) :
    restVelocity α = if α = 0 then 1 else 0 := by
  fin_cases α <;> rfl

/-- The time component of `restVelocity` is `1`. -/
theorem restVelocity_zero : restVelocity 0 = 1 := by rfl

/-- The spatial components of `restVelocity` vanish. -/
theorem restVelocity_succ (i : Fin 3) : restVelocity i.succ = 0 := by
  fin_cases i <;> rfl

/-- `restVelocity` is a unit timelike 4-velocity. -/
theorem isUnitTimelike_restVelocity : IsUnitTimelike restVelocity := by
  simp [isUnitTimelike_iff]

/-- Pairing `restVelocity` on the left yields `-v 0`. -/
theorem minkowskiInner_restVelocity_left (v : Fin 4 → ℝ) :
    minkowskiInner restVelocity v = -v 0 := by
  simp [minkowskiInner_apply]

/-- Pairing `restVelocity` on the right yields `-v 0`. -/
theorem minkowskiInner_restVelocity_right (v : Fin 4 → ℝ) :
    minkowskiInner v restVelocity = -v 0 := by
  rw [minkowskiInner_comm, minkowskiInner_restVelocity_left]

/-- Coordinate formula for `projTensor restVelocity`. -/
theorem projTensor_restVelocity (α β : Fin 4) :
    projTensor restVelocity α β = if α = β ∧ α ≠ 0 then 1 else 0 := by
  fin_cases α <;> fin_cases β <;> simp

/-- Zero-row entries of `projTensor restVelocity` vanish. -/
theorem projTensor_restVelocity_zero_left (β : Fin 4) :
    projTensor restVelocity 0 β = 0 := by
  rw [projTensor_restVelocity]; simp

/-- Zero-column entries of `projTensor restVelocity` vanish. -/
theorem projTensor_restVelocity_zero_right (α : Fin 4) :
    projTensor restVelocity α 0 = 0 := by
  rw [projTensor_restVelocity]; simp

/-- Spatial block of `projTensor restVelocity` is the identity matrix. -/
theorem projTensor_restVelocity_succ_succ (i j : Fin 3) :
    projTensor restVelocity i.succ j.succ = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp

/-- Embed a spatial 3-vector `Fin 3 → ℝ` into `Fin 4 → ℝ` with zero time coordinate. -/
def spaceEmbed (v : Fin 3 → ℝ) : Fin 4 → ℝ := Fin.cons (α := fun _ ↦ ℝ) (0 : ℝ) v

/-- Definitional unfolding of `spaceEmbed`. -/
theorem spaceEmbed_def :
    spaceEmbed = fun v ↦ Fin.cons (α := fun _ ↦ ℝ) (0 : ℝ) v := by rfl

/-- Coordinate formula for `spaceEmbed`. -/
@[simp] theorem spaceEmbed_apply (v : Fin 3 → ℝ) (α : Fin 4) :
    spaceEmbed v α = Fin.cons (α := fun _ ↦ ℝ) (0 : ℝ) v α := by rfl

/-- The time component of `spaceEmbed v` is `0`. -/
theorem spaceEmbed_zero (v : Fin 3 → ℝ) : spaceEmbed v 0 = 0 := by rfl

/-- The spatial components of `spaceEmbed v` equal `v`. -/
theorem spaceEmbed_succ (v : Fin 3 → ℝ) (i : Fin 3) : spaceEmbed v i.succ = v i := by rfl

/-- Project a spacetime 4-vector onto its spatial 3-vector part. -/
def spaceProj (v : Fin 4 → ℝ) : Fin 3 → ℝ := fun i ↦ v i.succ

/-- Definitional unfolding of `spaceProj`. -/
theorem spaceProj_def : spaceProj = fun v i ↦ v i.succ := by rfl

/-- Coordinate formula for `spaceProj`. -/
@[simp] theorem spaceProj_apply (v : Fin 4 → ℝ) (i : Fin 3) :
    spaceProj v i = v i.succ := by rfl

/-- `spaceProj` is a left inverse of `spaceEmbed`. -/
@[simp] theorem spaceProj_spaceEmbed (v : Fin 3 → ℝ) :
    spaceProj (spaceEmbed v) = v := by rfl

/-- Parallel component along `restVelocity` is `v 0`. -/
theorem velParallel_restVelocity (v : Fin 4 → ℝ) :
    velParallel restVelocity v = v 0 := by
  simp [velParallel_apply]

/-- Orthogonal projection along `restVelocity` is `spaceEmbed (spaceProj v)`. -/
theorem velOrth_restVelocity (v : Fin 4 → ℝ) :
    velOrth restVelocity v = spaceEmbed (spaceProj v) := by
  ext α
  cases α using Fin.cases with
  | zero => simp
  | succ i => simp

end MinkowskiGeometry

/-! ### 2. Thermodynamics and Model Coefficients -/

section Thermodynamics

/-- Polytropic fluid parameter regime `m > 0` and `1 < γ < 2`. -/
def IsPolytropicParams (m γ : ℝ) : Prop := 0 < m ∧ 1 < γ ∧ γ < 2

/-- Definitional unfolding of `IsPolytropicParams`. -/
theorem isPolytropicParams_def :
    IsPolytropicParams = fun m γ ↦ 0 < m ∧ 1 < γ ∧ γ < 2 := by rfl

/-- Equivalence characterizing `IsPolytropicParams`. -/
@[simp] theorem isPolytropicParams_iff (m γ : ℝ) :
    IsPolytropicParams m γ ↔ 0 < m ∧ 1 < γ ∧ γ < 2 := by exact Iff.rfl

/-- Polytropic equation of state `ρ = m n + p / (γ - 1)`. -/
def IsPolytropicEOS (m γ ρ p n : ℝ) : Prop := ρ = m * n + p / (γ - 1)

/-- Definitional unfolding of `IsPolytropicEOS`. -/
theorem isPolytropicEOS_def :
    IsPolytropicEOS = fun m γ ρ p n ↦ ρ = m * n + p / (γ - 1) := by rfl

/-- Equivalence characterizing `IsPolytropicEOS`. -/
@[simp] theorem isPolytropicEOS_iff (m γ ρ p n : ℝ) :
    IsPolytropicEOS m γ ρ p n ↔ ρ = m * n + p / (γ - 1) := by exact Iff.rfl

/-- Specific enthalpy `h = (ρ + p) / n`. -/
noncomputable def specificEnthalpy (ρ p n : ℝ) : ℝ := (ρ + p) / n

/-- Definitional unfolding of `specificEnthalpy`. -/
theorem specificEnthalpy_def : specificEnthalpy = fun ρ p n ↦ (ρ + p) / n := by rfl

/-- Formula for `specificEnthalpy`. -/
@[simp] theorem specificEnthalpy_apply (ρ p n : ℝ) :
    specificEnthalpy ρ p n = (ρ + p) / n := by rfl

/-- Specific enthalpy of an ideal polytropic gas with `p = n θ`. -/
theorem specificEnthalpy_idealPolytropic {m γ ρ p n θ : ℝ}
    (heos : IsPolytropicEOS m γ ρ p n) (hp : p = n * θ) (hn : n ≠ 0) (hγ : γ ≠ 1) :
    specificEnthalpy ρ p n = m + γ / (γ - 1) * θ := by
  rw [isPolytropicEOS_iff] at heos
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  rw [specificEnthalpy_apply, heos, hp]
  field_simp [hn, hγ1]
  ring

/-- For an ideal polytropic gas with `θ > 0` and `γ > 1`, `m < h`. -/
theorem lt_specificEnthalpy_idealPolytropic {m γ ρ p n θ : ℝ}
    (heos : IsPolytropicEOS m γ ρ p n) (hp : p = n * θ) (hn : n ≠ 0)
    (hγ : 1 < γ) (hθ : 0 < θ) :
    m < specificEnthalpy ρ p n := by
  rw [specificEnthalpy_idealPolytropic heos hp hn hγ.ne']
  have hpos : 0 < γ / (γ - 1) * θ :=
    mul_pos (div_pos (by linarith) (sub_pos.mpr hγ)) hθ
  linarith

/-- Active-dissipation regime `η > 0`, `ζ ≥ 0`, `χ > 0`, `μ > 0`. -/
def IsDissipationActive (η ζ χ μ : ℝ) : Prop := 0 < η ∧ 0 ≤ ζ ∧ 0 < χ ∧ 0 < μ

/-- Definitional unfolding of `IsDissipationActive`. -/
theorem isDissipationActive_def :
    IsDissipationActive = fun η ζ χ μ ↦ 0 < η ∧ 0 ≤ ζ ∧ 0 < χ ∧ 0 < μ := by rfl

/-- Equivalence characterizing `IsDissipationActive`. -/
@[simp] theorem isDissipationActive_iff (η ζ χ μ : ℝ) :
    IsDissipationActive η ζ χ μ ↔ 0 < η ∧ 0 ≤ ζ ∧ 0 < χ ∧ 0 < μ := by exact Iff.rfl

/-- Diffusion-free dissipation regime `η > 0`, `ζ ≥ 0`, `χ > 0`, `μ = 0`. -/
def IsDissipationNoDiff (η ζ χ μ : ℝ) : Prop := 0 < η ∧ 0 ≤ ζ ∧ 0 < χ ∧ μ = 0

/-- Definitional unfolding of `IsDissipationNoDiff`. -/
theorem isDissipationNoDiff_def :
    IsDissipationNoDiff = fun η ζ χ μ ↦ 0 < η ∧ 0 ≤ ζ ∧ 0 < χ ∧ μ = 0 := by rfl

/-- Equivalence characterizing `IsDissipationNoDiff`. -/
@[simp] theorem isDissipationNoDiff_iff (η ζ χ μ : ℝ) :
    IsDissipationNoDiff η ζ χ μ ↔ 0 < η ∧ 0 ≤ ζ ∧ 0 < χ ∧ μ = 0 := by exact Iff.rfl

/-- Unified non-negative diffusion regime `η > 0`, `ζ ≥ 0`, `χ > 0`, `μ ≥ 0`. -/
def IsDissipationNonneg (η ζ χ μ : ℝ) : Prop := 0 < η ∧ 0 ≤ ζ ∧ 0 < χ ∧ 0 ≤ μ

/-- Definitional unfolding of `IsDissipationNonneg`. -/
theorem isDissipationNonneg_def :
    IsDissipationNonneg = fun η ζ χ μ ↦ 0 < η ∧ 0 ≤ ζ ∧ 0 < χ ∧ 0 ≤ μ := by rfl

/-- Equivalence characterizing `IsDissipationNonneg`. -/
@[simp] theorem isDissipationNonneg_iff (η ζ χ μ : ℝ) :
    IsDissipationNonneg η ζ χ μ ↔ 0 < η ∧ 0 ≤ ζ ∧ 0 < χ ∧ 0 ≤ μ := by exact Iff.rfl

/-- Active dissipation implies non-negative diffusion. -/
theorem IsDissipationActive.isDissipationNonneg {η ζ χ μ : ℝ}
    (h : IsDissipationActive η ζ χ μ) : IsDissipationNonneg η ζ χ μ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.le⟩

/-- Diffusion-free dissipation implies non-negative diffusion. -/
theorem IsDissipationNoDiff.isDissipationNonneg {η ζ χ μ : ℝ}
    (h : IsDissipationNoDiff η ζ χ μ) : IsDissipationNonneg η ζ χ μ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.ge⟩

/-- Denominator `1 - (γ - 1) (1 - m / h)` in the closed formula for `σ`. -/
noncomputable def polyDenom (γ m h : ℝ) : ℝ := 1 - (γ - 1) * (1 - m / h)

/-- Definitional unfolding of `polyDenom`. -/
theorem polyDenom_def : polyDenom = fun γ m h ↦ 1 - (γ - 1) * (1 - m / h) := by rfl

/-- Formula for `polyDenom`. -/
@[simp] theorem polyDenom_apply (γ m h : ℝ) :
    polyDenom γ m h = 1 - (γ - 1) * (1 - m / h) := by rfl

/-- Positivity of `polyDenom` in the polytropic regime `1 < γ < 2` and `0 < m < h`. -/
theorem polyDenom_pos {γ m h : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2) (hm : 0 < m) (hmh : m < h) :
    0 < polyDenom γ m h := by
  have hh : 0 < h := lt_trans hm hmh
  have hmh1 : m / h < 1 := (div_lt_one hh).mpr hmh
  have hmh0 : 0 < m / h := div_pos hm hh
  have hprod : (γ - 1) * (1 - m / h) < 1 := by nlinarith
  rw [polyDenom_apply]
  linarith

/-- First thermodynamic shift term `tildeZeta1 = -(γ - 1)(2 - γ + m / h) χ θ`. -/
noncomputable def tildeZeta1 (γ m h χ θ : ℝ) : ℝ := -((γ - 1) * (2 - γ + m / h) * χ * θ)

/-- Definitional unfolding of `tildeZeta1`. -/
theorem tildeZeta1_def :
    tildeZeta1 = fun γ m h χ θ ↦ -((γ - 1) * (2 - γ + m / h) * χ * θ) := by rfl

/-- Formula for `tildeZeta1`. -/
@[simp] theorem tildeZeta1_apply (γ m h χ θ : ℝ) :
    tildeZeta1 γ m h χ θ = -((γ - 1) * (2 - γ + m / h) * χ * θ) := by rfl

/-- Diffusion bulk-shift term `tildeZeta3 = (γ - 1)^2 (m^2 / θ) μ`. -/
noncomputable def tildeZeta3 (γ m θ μ : ℝ) : ℝ := (γ - 1) ^ 2 * (m ^ 2 / θ) * μ

/-- Definitional unfolding of `tildeZeta3`. -/
theorem tildeZeta3_def :
    tildeZeta3 = fun γ m θ μ ↦ (γ - 1) ^ 2 * (m ^ 2 / θ) * μ := by rfl

/-- Formula for `tildeZeta3`. -/
@[simp] theorem tildeZeta3_apply (γ m θ μ : ℝ) :
    tildeZeta3 γ m θ μ = (γ - 1) ^ 2 * (m ^ 2 / θ) * μ := by rfl

/-- Non-negativity of `tildeZeta3` when `θ > 0` and `μ ≥ 0`. -/
theorem tildeZeta3_nonneg {γ m θ μ : ℝ} (hθ : 0 < θ) (hμ : 0 ≤ μ) :
    0 ≤ tildeZeta3 γ m θ μ := by
  rw [tildeZeta3_apply]
  positivity

/-- Closed-form dissipation coefficient `σ`. -/
noncomputable def sigmaCoeff (m γ θ h η ζ χ μ : ℝ) : ℝ :=
  (4 / 3 * η + ζ + tildeZeta1 γ m h χ θ + tildeZeta3 γ m θ μ) / polyDenom γ m h

/-- Definitional unfolding of `sigmaCoeff`. -/
theorem sigmaCoeff_def :
    sigmaCoeff = fun m γ θ h η ζ χ μ ↦
      (4 / 3 * η + ζ + tildeZeta1 γ m h χ θ + tildeZeta3 γ m θ μ) / polyDenom γ m h := by rfl

/-- Unexpanded formula for `sigmaCoeff`. -/
theorem sigmaCoeff_eq_div (m γ θ h η ζ χ μ : ℝ) :
    sigmaCoeff m γ θ h η ζ χ μ =
      (4 / 3 * η + ζ + tildeZeta1 γ m h χ θ + tildeZeta3 γ m θ μ) / polyDenom γ m h := by rfl

/-- Expanded formula for `sigmaCoeff`. -/
@[simp] theorem sigmaCoeff_apply (m γ θ h η ζ χ μ : ℝ) :
    sigmaCoeff m γ θ h η ζ χ μ =
      (4 / 3 * η + ζ + -((γ - 1) * (2 - γ + m / h) * χ * θ) +
        (γ - 1) ^ 2 * (m ^ 2 / θ) * μ) / (1 - (γ - 1) * (1 - m / h)) := by rfl

/-- Second thermodynamic shift term `tildeZeta2 = (γ - 1)(1 - m / h) σ`. -/
noncomputable def tildeZeta2 (γ m h σ : ℝ) : ℝ := (γ - 1) * (1 - m / h) * σ

/-- Definitional unfolding of `tildeZeta2`. -/
theorem tildeZeta2_def :
    tildeZeta2 = fun γ m h σ ↦ (γ - 1) * (1 - m / h) * σ := by rfl

/-- Formula for `tildeZeta2`. -/
@[simp] theorem tildeZeta2_apply (γ m h σ : ℝ) :
    tildeZeta2 γ m h σ = (γ - 1) * (1 - m / h) * σ := by rfl

/-- Effective bulk viscosity `tildeZeta = ζ + tildeZeta1 + tildeZeta2 σ + tildeZeta3`. -/
noncomputable def tildeZeta (m γ θ h η ζ χ μ : ℝ) : ℝ :=
  ζ + tildeZeta1 γ m h χ θ + tildeZeta2 γ m h (sigmaCoeff m γ θ h η ζ χ μ) +
    tildeZeta3 γ m θ μ

/-- Definitional unfolding of `tildeZeta`. -/
theorem tildeZeta_def :
    tildeZeta = fun m γ θ h η ζ χ μ ↦
      ζ + tildeZeta1 γ m h χ θ + tildeZeta2 γ m h (sigmaCoeff m γ θ h η ζ χ μ) +
        tildeZeta3 γ m θ μ := by rfl

/-- Unexpanded formula for `tildeZeta`. -/
theorem tildeZeta_eq_sum (m γ θ h η ζ χ μ : ℝ) :
    tildeZeta m γ θ h η ζ χ μ =
      ζ + tildeZeta1 γ m h χ θ + tildeZeta2 γ m h (sigmaCoeff m γ θ h η ζ χ μ) +
        tildeZeta3 γ m θ μ := by rfl

/-- Expanded formula for `tildeZeta`. -/
@[simp] theorem tildeZeta_apply (m γ θ h η ζ χ μ : ℝ) :
    tildeZeta m γ θ h η ζ χ μ =
      ζ + -((γ - 1) * (2 - γ + m / h) * χ * θ) +
        (γ - 1) * (1 - m / h) * ((4 / 3 * η + ζ + -((γ - 1) * (2 - γ + m / h) * χ * θ) +
          (γ - 1) ^ 2 * (m ^ 2 / θ) * μ) / (1 - (γ - 1) * (1 - m / h))) +
        (γ - 1) ^ 2 * (m ^ 2 / θ) * μ := by rfl

/-- Coupled particle-current coefficient `tildeSigma = (σ + χ θ) / h`. -/
noncomputable def tildeSigma (σ χ θ h : ℝ) : ℝ := (σ + χ * θ) / h

/-- Definitional unfolding of `tildeSigma`. -/
theorem tildeSigma_def : tildeSigma = fun σ χ θ h ↦ (σ + χ * θ) / h := by rfl

/-- Formula for `tildeSigma`. -/
@[simp] theorem tildeSigma_apply (σ χ θ h : ℝ) :
    tildeSigma σ χ θ h = (σ + χ * θ) / h := by rfl

/-- Upper causal threshold `χ_*` on the heat conductivity `χ`. -/
noncomputable def chiStar (m γ θ h η ζ μ : ℝ) : ℝ :=
  ((1 / 3 + (γ - 1) * (1 - m / h)) * η + ζ + tildeZeta3 γ m θ μ) /
    ((γ - 1) * (2 - γ + m / h) * θ)

/-- Definitional unfolding of `chiStar`. -/
theorem chiStar_def :
    chiStar = fun m γ θ h η ζ μ ↦
      ((1 / 3 + (γ - 1) * (1 - m / h)) * η + ζ + tildeZeta3 γ m θ μ) /
        ((γ - 1) * (2 - γ + m / h) * θ) := by rfl

/-- Unexpanded formula for `chiStar`. -/
theorem chiStar_eq_div (m γ θ h η ζ μ : ℝ) :
    chiStar m γ θ h η ζ μ =
      ((1 / 3 + (γ - 1) * (1 - m / h)) * η + ζ + tildeZeta3 γ m θ μ) /
        ((γ - 1) * (2 - γ + m / h) * θ) := by rfl

/-- Expanded formula for `chiStar`. -/
@[simp] theorem chiStar_apply (m γ θ h η ζ μ : ℝ) :
    chiStar m γ θ h η ζ μ =
      ((1 / 3 + (γ - 1) * (1 - m / h)) * η + ζ + (γ - 1) ^ 2 * (m ^ 2 / θ) * μ) /
        ((γ - 1) * (2 - γ + m / h) * θ) := by rfl

/-- Strict HKM-definiteness upper threshold on `χ`. -/
noncomputable def chiMaxHKM (m γ θ h η ζ μ : ℝ) : ℝ :=
  (4 / 3 * η + ζ + tildeZeta3 γ m θ μ) / ((γ - 1) * (2 - γ + m / h) * θ)

/-- Definitional unfolding of `chiMaxHKM`. -/
theorem chiMaxHKM_def :
    chiMaxHKM = fun m γ θ h η ζ μ ↦
      (4 / 3 * η + ζ + tildeZeta3 γ m θ μ) / ((γ - 1) * (2 - γ + m / h) * θ) := by rfl

/-- Unexpanded formula for `chiMaxHKM`. -/
theorem chiMaxHKM_eq_div (m γ θ h η ζ μ : ℝ) :
    chiMaxHKM m γ θ h η ζ μ =
      (4 / 3 * η + ζ + tildeZeta3 γ m θ μ) / ((γ - 1) * (2 - γ + m / h) * θ) := by rfl

/-- Expanded formula for `chiMaxHKM`. -/
@[simp] theorem chiMaxHKM_apply (m γ θ h η ζ μ : ℝ) :
    chiMaxHKM m γ θ h η ζ μ =
      (4 / 3 * η + ζ + (γ - 1) ^ 2 * (m ^ 2 / θ) * μ) /
        ((γ - 1) * (2 - γ + m / h) * θ) := by rfl

private theorem chiDenom_pos {γ m h θ : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 2) (hm : 0 < m) (hmh : m < h) (hθ : 0 < θ) :
    0 < (γ - 1) * (2 - γ + m / h) * θ := by
  have hh : 0 < h := lt_trans hm hmh
  have hmh0 : 0 < m / h := div_pos hm hh
  exact mul_pos (mul_pos (sub_pos.mpr hγ1) (by linarith)) hθ

/-- Fundamental identity `σ = (4 / 3) η + tildeZeta`. -/
theorem sigmaCoeff_eq {m γ θ h η ζ χ μ : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 2) (hm : 0 < m) (hmh : m < h) :
    sigmaCoeff m γ θ h η ζ χ μ = 4 / 3 * η + tildeZeta m γ θ h η ζ χ μ := by
  have hd : polyDenom γ m h ≠ 0 := (polyDenom_pos hγ1 hγ2 hm hmh).ne'
  rw [sigmaCoeff_eq_div, tildeZeta_eq_sum, sigmaCoeff_eq_div]
  rw [polyDenom_apply] at hd ⊢
  rw [tildeZeta2_apply]
  field_simp [hd]
  ring

/-- Equivalence between the causality threshold on `tildeZeta` and `η ≤ σ`. -/
theorem tildeZeta_ge_neg_third_iff_sigmaCoeff {m γ θ h η ζ χ μ : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 2) (hm : 0 < m) (hmh : m < h) :
    -(1 / 3) * η ≤ tildeZeta m γ θ h η ζ χ μ ↔ η ≤ sigmaCoeff m γ θ h η ζ χ μ := by
  rw [sigmaCoeff_eq hγ1 hγ2 hm hmh]
  constructor <;> intro h <;> linarith

/-- Equivalence between the causality threshold on `tildeZeta` and `χ ≤ chiStar`. -/
theorem tildeZeta_ge_neg_third_iff {m γ θ h η ζ χ μ : ℝ}
    (hθ : 0 < θ) (hm : 0 < m) (hmh : m < h) (hγ1 : 1 < γ) (hγ2 : γ < 2) :
    -(1 / 3) * η ≤ tildeZeta m γ θ h η ζ χ μ ↔ χ ≤ chiStar m γ θ h η ζ μ := by
  rw [tildeZeta_ge_neg_third_iff_sigmaCoeff hγ1 hγ2 hm hmh]
  have hd : 0 < polyDenom γ m h := polyDenom_pos hγ1 hγ2 hm hmh
  have hc : 0 < (γ - 1) * (2 - γ + m / h) * θ := chiDenom_pos hγ1 hγ2 hm hmh hθ
  rw [sigmaCoeff_eq_div, le_div_iff₀ hd, chiStar_eq_div, le_div_iff₀ hc]
  rw [polyDenom_apply, tildeZeta1_apply]
  constructor <;> intro h <;> linarith

/-- Equivalence between sharp causality on `tildeZeta` and `σ = η`. -/
theorem tildeZeta_eq_neg_third_iff_sigmaCoeff {m γ θ h η ζ χ μ : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 2) (hm : 0 < m) (hmh : m < h) :
    tildeZeta m γ θ h η ζ χ μ = -(1 / 3) * η ↔ sigmaCoeff m γ θ h η ζ χ μ = η := by
  rw [sigmaCoeff_eq hγ1 hγ2 hm hmh]
  constructor <;> intro h <;> linarith

/-- Equivalence between sharp causality on `tildeZeta` and `χ = chiStar`. -/
theorem tildeZeta_eq_neg_third_iff {m γ θ h η ζ χ μ : ℝ}
    (hθ : 0 < θ) (hm : 0 < m) (hmh : m < h) (hγ1 : 1 < γ) (hγ2 : γ < 2) :
    tildeZeta m γ θ h η ζ χ μ = -(1 / 3) * η ↔ χ = chiStar m γ θ h η ζ μ := by
  rw [tildeZeta_eq_neg_third_iff_sigmaCoeff hγ1 hγ2 hm hmh]
  have hd : 0 < polyDenom γ m h := polyDenom_pos hγ1 hγ2 hm hmh
  have hc : 0 < (γ - 1) * (2 - γ + m / h) * θ := chiDenom_pos hγ1 hγ2 hm hmh hθ
  rw [sigmaCoeff_eq_div, div_eq_iff hd.ne', chiStar_eq_div, eq_div_iff hc.ne']
  rw [polyDenom_apply, tildeZeta1_apply]
  constructor <;> intro h <;> linarith

/-- Equivalence between `0 < σ` and `-(4 / 3) η < tildeZeta`. -/
theorem sigmaCoeff_pos_iff_tildeZeta {m γ θ h η ζ χ μ : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 2) (hm : 0 < m) (hmh : m < h) :
    0 < sigmaCoeff m γ θ h η ζ χ μ ↔ -(4 / 3) * η < tildeZeta m γ θ h η ζ χ μ := by
  rw [sigmaCoeff_eq hγ1 hγ2 hm hmh]
  constructor <;> intro h <;> linarith

/-- Equivalence between `0 < σ` and `χ < chiMaxHKM`. -/
theorem sigmaCoeff_pos_iff {m γ θ h η ζ χ μ : ℝ}
    (hθ : 0 < θ) (hm : 0 < m) (hmh : m < h) (hγ1 : 1 < γ) (hγ2 : γ < 2) :
    0 < sigmaCoeff m γ θ h η ζ χ μ ↔ χ < chiMaxHKM m γ θ h η ζ μ := by
  have hd : 0 < polyDenom γ m h := polyDenom_pos hγ1 hγ2 hm hmh
  have hc : 0 < (γ - 1) * (2 - γ + m / h) * θ := chiDenom_pos hγ1 hγ2 hm hmh hθ
  rw [sigmaCoeff_eq_div, div_pos_iff_of_pos_right hd, chiMaxHKM_eq_div, lt_div_iff₀ hc]
  rw [tildeZeta1_apply]
  constructor <;> intro h <;> linarith

/-- Positivity of the causal conductivity threshold `chiStar`. -/
theorem chiStar_pos {m γ θ h η ζ μ : ℝ}
    (hθ : 0 < θ) (hm : 0 < m) (hmh : m < h) (hγ1 : 1 < γ) (hγ2 : γ < 2)
    (hη : 0 < η) (hζ : 0 ≤ ζ) (hμ : 0 ≤ μ) :
    0 < chiStar m γ θ h η ζ μ := by
  have hc : 0 < (γ - 1) * (2 - γ + m / h) * θ := chiDenom_pos hγ1 hγ2 hm hmh hθ
  have hh : 0 < h := lt_trans hm hmh
  have hmh1 : m / h < 1 := (div_lt_one hh).mpr hmh
  have hterm : 0 < (1 / 3 + (γ - 1) * (1 - m / h)) * η :=
    mul_pos (by nlinarith) hη
  have htz3 : 0 ≤ tildeZeta3 γ m θ μ := tildeZeta3_nonneg hθ hμ
  rw [chiStar_eq_div]
  exact div_pos (by linarith) hc

/-- Strict separation `chiStar < chiMaxHKM`. -/
theorem chiStar_lt_chiMaxHKM {m γ θ h η ζ μ : ℝ}
    (hθ : 0 < θ) (hm : 0 < m) (hmh : m < h) (hγ1 : 1 < γ) (hγ2 : γ < 2) (hη : 0 < η) :
    chiStar m γ θ h η ζ μ < chiMaxHKM m γ θ h η ζ μ := by
  have hc : 0 < (γ - 1) * (2 - γ + m / h) * θ := chiDenom_pos hγ1 hγ2 hm hmh hθ
  have hd : 0 < polyDenom γ m h := polyDenom_pos hγ1 hγ2 hm hmh
  rw [chiStar_eq_div, chiMaxHKM_eq_div, div_lt_div_iff_of_pos_right hc]
  have hdiff : 4 / 3 * η - (1 / 3 + (γ - 1) * (1 - m / h)) * η = polyDenom γ m h * η := by
    rw [polyDenom_apply]
    ring
  nlinarith [mul_pos hd hη]

end Thermodynamics

/-! ### 3. Fluid Tensors, Spacetime Derivatives, and Rest-Frame Matrices -/

section FluidTensors

/-- Spacetime coordinate partial derivative `∂f / ∂x^δ` of a scalar field. -/
noncomputable def spacetimeDeriv (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (δ : Fin 4) : ℝ :=
  fderiv ℝ f x (Pi.single δ 1)

/-- Definitional unfolding of `spacetimeDeriv`. -/
theorem spacetimeDeriv_def :
    spacetimeDeriv = fun (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (δ : Fin 4) ↦
      fderiv ℝ f x (Pi.single δ 1) := by rfl

/-- Evaluation formula for `spacetimeDeriv`. -/
@[simp] theorem spacetimeDeriv_apply (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (δ : Fin 4) :
    spacetimeDeriv f x δ = fderiv ℝ f x (Pi.single δ 1) := by rfl

/-- Spacetime partial derivative of a constant scalar field vanishes. -/
theorem spacetimeDeriv_const (c : ℝ) (x : Fin 4 → ℝ) (δ : Fin 4) :
    spacetimeDeriv (fun _ ↦ c) x δ = 0 := by
  simp [spacetimeDeriv_apply]

/-- Spacetime partial derivative of a vector field `∂U^γ / ∂x^δ`. -/
noncomputable def spacetimeVecDeriv (U : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ)
    (δ γ : Fin 4) : ℝ :=
  fderiv ℝ U x (Pi.single δ 1) γ

/-- Definitional unfolding of `spacetimeVecDeriv`. -/
theorem spacetimeVecDeriv_def :
    spacetimeVecDeriv = fun (U : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) (δ γ : Fin 4) ↦
      fderiv ℝ U x (Pi.single δ 1) γ := by rfl

/-- Evaluation formula for `spacetimeVecDeriv`. -/
@[simp] theorem spacetimeVecDeriv_apply (U : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ)
    (δ γ : Fin 4) :
    spacetimeVecDeriv U x δ γ = fderiv ℝ U x (Pi.single δ 1) γ := by rfl

/-- Coordinatewise identification between `spacetimeVecDeriv` and `spacetimeDeriv`. -/
theorem spacetimeVecDeriv_eq_spacetimeDeriv {U : (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hU : DifferentiableAt ℝ U x) (δ γ : Fin 4) :
    spacetimeVecDeriv U x δ γ = spacetimeDeriv (fun y ↦ U y γ) x δ := by
  have hcomp : HasFDerivAt (fun y ↦ U y γ)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) γ).comp (fderiv ℝ U x)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) γ).hasFDerivAt.comp x
      hU.hasFDerivAt
  rw [spacetimeVecDeriv_apply, spacetimeDeriv_apply, hcomp.fderiv]
  rfl

/-- Orthogonality `⟨U(x), ∂_δ U(x)⟩ = 0` when `U` is unit timelike near `x`. -/
theorem deriv_isUnitTimelike_orth_eventually {U : (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hU : DifferentiableAt ℝ U x) (hunit : ∀ᶠ y in nhds x, IsUnitTimelike (U y))
    (δ : Fin 4) :
    minkowskiInner (U x) (spacetimeVecDeriv U x δ) = 0 := by
  let e : Fin 4 → ℝ := Pi.single δ 1
  let γ : ℝ → Fin 4 → ℝ := fun t ↦ x + t • e
  have hγ : HasDerivAt γ e 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have hUγ' : HasFDerivAt U (fderiv ℝ U x) (γ 0) := by
    simpa [γ] using hU.hasFDerivAt
  have hUγ : HasDerivAt (fun t ↦ U (γ t)) (fderiv ℝ U x e) 0 :=
    hUγ'.comp_hasDerivAt 0 hγ
  have hnorm : HasDerivAt (fun t ↦ minkowskiInner (U (γ t)) (U (γ t)))
      (minkowskiInner (fderiv ℝ U x e) (U x) +
        minkowskiInner (U x) (fderiv ℝ U x e)) 0 := by
    simpa [γ] using hasDerivAt_minkowskiInner hUγ hUγ
  have hev : ∀ᶠ t in nhds (0 : ℝ), minkowskiInner (U (γ t)) (U (γ t)) = -1 := by
    have hcont : Filter.Tendsto γ (nhds 0) (nhds x) := by
      simpa [γ] using hγ.continuousAt.tendsto
    exact (hcont.eventually hunit).mono fun t ht ↦ (isUnitTimelike_eq (U (γ t))).mp ht
  have hconst : HasDerivAt (fun t ↦ minkowskiInner (U (γ t)) (U (γ t))) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (-1 : ℝ)).congr_of_eventuallyEq hev
  have hzero : minkowskiInner (fderiv ℝ U x e) (U x) +
      minkowskiInner (U x) (fderiv ℝ U x e) = 0 := hnorm.unique hconst
  rw [minkowskiInner_comm (fderiv ℝ U x e) (U x)] at hzero
  change minkowskiInner (U x) (spacetimeVecDeriv U x δ) +
      minkowskiInner (U x) (spacetimeVecDeriv U x δ) = 0 at hzero
  linarith

/-- Orthogonality `⟨U(x), ∂_δ U(x)⟩ = 0` when `U` is everywhere unit timelike. -/
theorem deriv_isUnitTimelike_orth {U : (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hU : DifferentiableAt ℝ U x) (hunit : ∀ y, IsUnitTimelike (U y)) (δ : Fin 4) :
    minkowskiInner (U x) (spacetimeVecDeriv U x δ) = 0 :=
  deriv_isUnitTimelike_orth_eventually hU (Filter.Eventually.of_forall hunit) δ

/-- At the rest velocity `U x = restVelocity`, `∂_δ U^0(x) = 0`. -/
theorem deriv_isUnitTimelike_orth_restVelocity_eventually
    {U : (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hU : DifferentiableAt ℝ U x) (hunit : ∀ᶠ y in nhds x, IsUnitTimelike (U y))
    (hrest : U x = restVelocity) (δ : Fin 4) :
    spacetimeVecDeriv U x δ 0 = 0 := by
  have horth := deriv_isUnitTimelike_orth_eventually hU hunit δ
  rw [hrest, minkowskiInner_restVelocity_left] at horth
  linarith

/-- At the rest velocity `U x = restVelocity`, `∂_δ U^0(x) = 0` (global unit timelike `U`). -/
theorem deriv_isUnitTimelike_orth_restVelocity
    {U : (Fin 4 → ℝ) → Fin 4 → ℝ} {x : Fin 4 → ℝ}
    (hU : DifferentiableAt ℝ U x) (hunit : ∀ y, IsUnitTimelike (U y))
    (hrest : U x = restVelocity) (δ : Fin 4) :
    spacetimeVecDeriv U x δ 0 = 0 :=
  deriv_isUnitTimelike_orth_restVelocity_eventually hU (Filter.Eventually.of_forall hunit) hrest δ

/-- Dissipation-free relativistic Euler energy-momentum tensor `T^{αβ}`. -/
def eulerStressEnergy (ρ p : ℝ) (U : Fin 4 → ℝ) (α β : Fin 4) : ℝ :=
  (ρ + p) * U α * U β + p * minkowskiMetric α β

/-- Definitional unfolding of `eulerStressEnergy`. -/
theorem eulerStressEnergy_def :
    eulerStressEnergy = fun ρ p U α β ↦ (ρ + p) * U α * U β + p * minkowskiMetric α β := by rfl

/-- Unexpanded formula for `eulerStressEnergy`. -/
theorem eulerStressEnergy_eq (ρ p : ℝ) (U : Fin 4 → ℝ) (α β : Fin 4) :
    eulerStressEnergy ρ p U α β = (ρ + p) * U α * U β + p * minkowskiMetric α β := by rfl

/-- Coordinate formula for `eulerStressEnergy`. -/
@[simp] theorem eulerStressEnergy_apply (ρ p : ℝ) (U : Fin 4 → ℝ) (α β : Fin 4) :
    eulerStressEnergy ρ p U α β =
      (ρ + p) * U α * U β + p * (if α = β then minkowski13Sign α else 0) := by rfl

/-- Symmetry of the Euler energy-momentum tensor. -/
theorem eulerStressEnergy_symm (ρ p : ℝ) (U : Fin 4 → ℝ) (α β : Fin 4) :
    eulerStressEnergy ρ p U α β = eulerStressEnergy ρ p U β α := by
  rw [eulerStressEnergy_eq, eulerStressEnergy_eq, minkowskiMetric_symm]
  ring

/-- Dissipation-free particle number current `N^β = n U^β`. -/
def eulerNumberCurrent (n : ℝ) (U : Fin 4 → ℝ) (β : Fin 4) : ℝ := n * U β

/-- Definitional unfolding of `eulerNumberCurrent`. -/
theorem eulerNumberCurrent_def : eulerNumberCurrent = fun n U β ↦ n * U β := by rfl

/-- Formula for `eulerNumberCurrent`. -/
@[simp] theorem eulerNumberCurrent_apply (n : ℝ) (U : Fin 4 → ℝ) (β : Fin 4) :
    eulerNumberCurrent n U β = n * U β := by rfl

/-- Negated covariant energy-momentum dissipation tensor `-ΔT^{αβ}`. -/
noncomputable def negDeltaT (η tildeZeta σ χ : ℝ) (U : Fin 4 → ℝ) (dU : Fin 4 → Fin 4 → ℝ)
    (dθ : Fin 4 → ℝ) (α β : Fin 4) : ℝ :=
  η * ∑ γ, ∑ δ, projTensor U α γ * projTensor U β δ *
      (lowerIndex (dU δ) γ + lowerIndex (dU γ) δ -
        (2 / 3) * minkowskiMetric γ δ * ∑ ε, dU ε ε) +
    tildeZeta * projTensor U α β * ∑ γ, dU γ γ +
    σ * (U α * U β * ∑ γ, dU γ γ -
      ∑ γ, ∑ δ, (minkowskiMetric α γ * U β + minkowskiMetric β γ * U α) *
        U δ * lowerIndex (dU δ) γ) +
    χ * (U α * lowerIndex dθ β + U β * lowerIndex dθ α -
      minkowskiMetric α β * ∑ γ, U γ * dθ γ)

/-- Definitional unfolding of `negDeltaT`. -/
theorem negDeltaT_def :
    negDeltaT = fun η tildeZeta σ χ U dU dθ α β ↦
      η * ∑ γ, ∑ δ, projTensor U α γ * projTensor U β δ *
          (lowerIndex (dU δ) γ + lowerIndex (dU γ) δ -
            (2 / 3) * minkowskiMetric γ δ * ∑ ε, dU ε ε) +
        tildeZeta * projTensor U α β * ∑ γ, dU γ γ +
        σ * (U α * U β * ∑ γ, dU γ γ -
          ∑ γ, ∑ δ, (minkowskiMetric α γ * U β + minkowskiMetric β γ * U α) *
            U δ * lowerIndex (dU δ) γ) +
        χ * (U α * lowerIndex dθ β + U β * lowerIndex dθ α -
          minkowskiMetric α β * ∑ γ, U γ * dθ γ) := by rfl

/-- Unexpanded formula for `negDeltaT`. -/
theorem negDeltaT_eq (η tildeZeta σ χ : ℝ) (U : Fin 4 → ℝ) (dU : Fin 4 → Fin 4 → ℝ)
    (dθ : Fin 4 → ℝ) (α β : Fin 4) :
    negDeltaT η tildeZeta σ χ U dU dθ α β =
      η * ∑ γ, ∑ δ, projTensor U α γ * projTensor U β δ *
          (lowerIndex (dU δ) γ + lowerIndex (dU γ) δ -
            (2 / 3) * minkowskiMetric γ δ * ∑ ε, dU ε ε) +
        tildeZeta * projTensor U α β * ∑ γ, dU γ γ +
        σ * (U α * U β * ∑ γ, dU γ γ -
          ∑ γ, ∑ δ, (minkowskiMetric α γ * U β + minkowskiMetric β γ * U α) *
            U δ * lowerIndex (dU δ) γ) +
        χ * (U α * lowerIndex dθ β + U β * lowerIndex dθ α -
          minkowskiMetric α β * ∑ γ, U γ * dθ γ) := by rfl

/-- Expanded formula for `negDeltaT`. -/
@[simp] theorem negDeltaT_apply (η tildeZeta σ χ : ℝ) (U : Fin 4 → ℝ) (dU : Fin 4 → Fin 4 → ℝ)
    (dθ : Fin 4 → ℝ) (α β : Fin 4) :
    negDeltaT η tildeZeta σ χ U dU dθ α β =
      η * ∑ γ, ∑ δ, ((if α = γ then minkowski13Sign α else 0) + U α * U γ) *
          ((if β = δ then minkowski13Sign β else 0) + U β * U δ) *
          (minkowski13Sign γ * dU δ γ + minkowski13Sign δ * dU γ δ -
            (2 / 3) * (if γ = δ then minkowski13Sign γ else 0) * ∑ ε, dU ε ε) +
        tildeZeta * ((if α = β then minkowski13Sign α else 0) + U α * U β) * ∑ γ, dU γ γ +
        σ * (U α * U β * ∑ γ, dU γ γ -
          ∑ γ, ∑ δ, ((if α = γ then minkowski13Sign α else 0) * U β +
            (if β = γ then minkowski13Sign β else 0) * U α) *
            U δ * (minkowski13Sign γ * dU δ γ)) +
        χ * (U α * (minkowski13Sign β * dθ β) + U β * (minkowski13Sign α * dθ α) -
          (if α = β then minkowski13Sign α else 0) * ∑ γ, U γ * dθ γ) := by rfl

/-- Symmetry of the energy-momentum dissipation tensor `-ΔT^{αβ}`. -/
theorem negDeltaT_symm (η tildeZeta σ χ : ℝ) (U : Fin 4 → ℝ) (dU : Fin 4 → Fin 4 → ℝ)
    (dθ : Fin 4 → ℝ) (α β : Fin 4) :
    negDeltaT η tildeZeta σ χ U dU dθ α β = negDeltaT η tildeZeta σ χ U dU dθ β α := by
  rw [negDeltaT_eq, negDeltaT_eq]
  have hshear : ∑ γ, ∑ δ, projTensor U α γ * projTensor U β δ *
        (lowerIndex (dU δ) γ + lowerIndex (dU γ) δ -
          (2 / 3) * minkowskiMetric γ δ * ∑ ε, dU ε ε) =
      ∑ γ, ∑ δ, projTensor U β γ * projTensor U α δ *
        (lowerIndex (dU δ) γ + lowerIndex (dU γ) δ -
          (2 / 3) * minkowskiMetric γ δ * ∑ ε, dU ε ε) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun δ _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [minkowskiMetric_symm δ γ]
    ring
  rw [hshear, projTensor_symm U α β, minkowskiMetric_symm α β]
  congr 1
  · congr 1
    congr 1
    simp only [mul_comm (U α) (U β), add_comm (minkowskiMetric α _ * U β)]
  · ring

/-- Negated covariant particle-number dissipation current `-ΔN^β`. -/
def negDeltaN (μ tildeSigma : ℝ) (U : Fin 4 → ℝ) (dU : Fin 4 → Fin 4 → ℝ)
    (dψ : Fin 4 → ℝ) (β : Fin 4) : ℝ :=
  μ * lowerIndex dψ β + tildeSigma * (U β * ∑ γ, dU γ γ - ∑ γ, U γ * dU γ β)

/-- Definitional unfolding of `negDeltaN`. -/
theorem negDeltaN_def :
    negDeltaN = fun μ tildeSigma U dU dψ β ↦
      μ * lowerIndex dψ β + tildeSigma * (U β * ∑ γ, dU γ γ - ∑ γ, U γ * dU γ β) := by rfl

/-- Unexpanded formula for `negDeltaN`. -/
theorem negDeltaN_eq (μ tildeSigma : ℝ) (U : Fin 4 → ℝ) (dU : Fin 4 → Fin 4 → ℝ)
    (dψ : Fin 4 → ℝ) (β : Fin 4) :
    negDeltaN μ tildeSigma U dU dψ β =
      μ * lowerIndex dψ β + tildeSigma * (U β * ∑ γ, dU γ γ - ∑ γ, U γ * dU γ β) := by rfl

/-- Expanded formula for `negDeltaN`. -/
@[simp] theorem negDeltaN_apply (μ tildeSigma : ℝ) (U : Fin 4 → ℝ) (dU : Fin 4 → Fin 4 → ℝ)
    (dψ : Fin 4 → ℝ) (β : Fin 4) :
    negDeltaN μ tildeSigma U dU dψ β =
      μ * (minkowski13Sign β * dψ β) +
        tildeSigma * (U β * ∑ γ, dU γ γ - ∑ γ, U γ * dU γ β) := by rfl

/-- Trace-free spatial shear-strain tensor `(S u)_{ij} = ∂_j u_i + ∂_i u_j - (2/3) δ_{ij} ∇·u`. -/
noncomputable def shearStrain (du : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  du j i + du i j - (2 / 3) * (if i = j then ∑ k, du k k else 0)

/-- Definitional unfolding of `shearStrain`. -/
theorem shearStrain_def :
    shearStrain = fun du i j ↦
      du j i + du i j - (2 / 3) * (if i = j then ∑ k, du k k else 0) := by rfl

/-- Coordinate formula for `shearStrain`. -/
@[simp] theorem shearStrain_apply (du : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) :
    shearStrain du i j = du j i + du i j - (2 / 3) * (if i = j then ∑ k, du k k else 0) := by rfl

/-- Symmetry of the spatial shear-strain tensor. -/
theorem shearStrain_symm (du : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) :
    shearStrain du i j = shearStrain du j i := by
  by_cases h : i = j
  · subst h; rfl
  · simp [h, Ne.symm h, add_comm]

/-- The spatial shear-strain tensor is trace-free. -/
theorem shearStrain_trace (du : Fin 3 → Fin 3 → ℝ) :
    ∑ i : Fin 3, shearStrain du i i = 0 := by
  simp [Fin.sum_univ_three]
  ring

/-- Rest-frame 5 × 4 dissipation matrix `(-ΔT|_0 ; -ΔN|_0)`. -/
noncomputable def restFrameDissipationMat (η tildeZeta σ χ μ tildeSigma : ℝ)
    (θDot : ℝ) (gradθ uDot : Fin 3 → ℝ) (du : Fin 3 → Fin 3 → ℝ)
    (ψDot : ℝ) (gradψ : Fin 3 → ℝ) : Matrix (Fin 5) (Fin 4) ℝ :=
  Matrix.of (Fin.snoc (α := fun _ ↦ Fin 4 → ℝ)
    (Fin.cons (α := fun _ ↦ Fin 4 → ℝ)
      (Fin.cons (α := fun _ ↦ ℝ) (-χ * θDot + σ * ∑ k, du k k)
        (fun j ↦ χ * gradθ j - σ * uDot j))
      (fun i ↦ Fin.cons (α := fun _ ↦ ℝ) (χ * gradθ i - σ * uDot i)
        (fun j ↦ η * shearStrain du i j +
          if i = j then tildeZeta * ∑ k, du k k - χ * θDot else 0)))
    (Fin.cons (α := fun _ ↦ ℝ) (-μ * ψDot + tildeSigma * ∑ k, du k k)
      (fun j ↦ μ * gradψ j - tildeSigma * uDot j)))

/-- Definitional unfolding of `restFrameDissipationMat`. -/
theorem restFrameDissipationMat_def :
    restFrameDissipationMat = fun η tildeZeta σ χ μ tildeSigma
        θDot gradθ uDot du ψDot gradψ ↦
      Matrix.of (Fin.snoc (α := fun _ ↦ Fin 4 → ℝ)
        (Fin.cons (α := fun _ ↦ Fin 4 → ℝ)
          (Fin.cons (α := fun _ ↦ ℝ) (-χ * θDot + σ * ∑ k, du k k)
            (fun j ↦ χ * gradθ j - σ * uDot j))
          (fun i ↦ Fin.cons (α := fun _ ↦ ℝ) (χ * gradθ i - σ * uDot i)
            (fun j ↦ η * shearStrain du i j +
              if i = j then tildeZeta * ∑ k, du k k - χ * θDot else 0)))
        (Fin.cons (α := fun _ ↦ ℝ) (-μ * ψDot + tildeSigma * ∑ k, du k k)
          (fun j ↦ μ * gradψ j - tildeSigma * uDot j))) := by rfl

/-- Unexpanded entry formula for `restFrameDissipationMat`. -/
theorem restFrameDissipationMat_eq (η tildeZeta σ χ μ tildeSigma : ℝ)
    (θDot : ℝ) (gradθ uDot : Fin 3 → ℝ) (du : Fin 3 → Fin 3 → ℝ)
    (ψDot : ℝ) (gradψ : Fin 3 → ℝ) (a : Fin 5) (b : Fin 4) :
    restFrameDissipationMat η tildeZeta σ χ μ tildeSigma
        θDot gradθ uDot du ψDot gradψ a b =
      Fin.snoc (α := fun _ ↦ Fin 4 → ℝ)
        (Fin.cons (α := fun _ ↦ Fin 4 → ℝ)
          (Fin.cons (α := fun _ ↦ ℝ) (-χ * θDot + σ * ∑ k, du k k)
            (fun j ↦ χ * gradθ j - σ * uDot j))
          (fun i ↦ Fin.cons (α := fun _ ↦ ℝ) (χ * gradθ i - σ * uDot i)
            (fun j ↦ η * shearStrain du i j +
              if i = j then tildeZeta * ∑ k, du k k - χ * θDot else 0)))
        (Fin.cons (α := fun _ ↦ ℝ) (-μ * ψDot + tildeSigma * ∑ k, du k k)
          (fun j ↦ μ * gradψ j - tildeSigma * uDot j)) a b := by rfl

/-- Expanded entry formula for `restFrameDissipationMat`. -/
@[simp] theorem restFrameDissipationMat_apply (η tildeZeta σ χ μ tildeSigma : ℝ)
    (θDot : ℝ) (gradθ uDot : Fin 3 → ℝ) (du : Fin 3 → Fin 3 → ℝ)
    (ψDot : ℝ) (gradψ : Fin 3 → ℝ) (a : Fin 5) (b : Fin 4) :
    restFrameDissipationMat η tildeZeta σ χ μ tildeSigma
        θDot gradθ uDot du ψDot gradψ a b =
      Fin.snoc (α := fun _ ↦ Fin 4 → ℝ)
        (Fin.cons (α := fun _ ↦ Fin 4 → ℝ)
          (Fin.cons (α := fun _ ↦ ℝ) (-χ * θDot + σ * ∑ k, du k k)
            (fun j ↦ χ * gradθ j - σ * uDot j))
          (fun i ↦ Fin.cons (α := fun _ ↦ ℝ) (χ * gradθ i - σ * uDot i)
            (fun j ↦ η * (du j i + du i j -
                (2 / 3) * (if i = j then ∑ k, du k k else 0)) +
              if i = j then tildeZeta * ∑ k, du k k - χ * θDot else 0)))
        (Fin.cons (α := fun _ ↦ ℝ) (-μ * ψDot + tildeSigma * ∑ k, du k k)
          (fun j ↦ μ * gradψ j - tildeSigma * uDot j)) a b := by rfl

/-- Top-left `(0, 0)` entry of `restFrameDissipationMat`. -/
theorem restFrameDissipationMat_zero_zero (η tildeZeta σ χ μ tildeSigma : ℝ)
    (θDot : ℝ) (gradθ uDot : Fin 3 → ℝ) (du : Fin 3 → Fin 3 → ℝ)
    (ψDot : ℝ) (gradψ : Fin 3 → ℝ) :
    restFrameDissipationMat η tildeZeta σ χ μ tildeSigma
        θDot gradθ uDot du ψDot gradψ 0 0 =
      -χ * θDot + σ * ∑ k, du k k := by
  rw [restFrameDissipationMat_eq]
  have h0 : (0 : Fin 5) = (0 : Fin 4).castSucc := rfl
  rw [h0, Fin.snoc_castSucc, Fin.cons_zero, Fin.cons_zero]

/-- Top-right `(0, j + 1)` entry of `restFrameDissipationMat`. -/
theorem restFrameDissipationMat_zero_succ (η tildeZeta σ χ μ tildeSigma : ℝ)
    (θDot : ℝ) (gradθ uDot : Fin 3 → ℝ) (du : Fin 3 → Fin 3 → ℝ)
    (ψDot : ℝ) (gradψ : Fin 3 → ℝ) (j : Fin 3) :
    restFrameDissipationMat η tildeZeta σ χ μ tildeSigma
        θDot gradθ uDot du ψDot gradψ 0 j.succ =
      χ * gradθ j - σ * uDot j := by
  rw [restFrameDissipationMat_eq]
  have h0 : (0 : Fin 5) = (0 : Fin 4).castSucc := rfl
  rw [h0, Fin.snoc_castSucc, Fin.cons_zero, Fin.cons_succ]

/-- Spatial-time `(i + 1, 0)` entry of `restFrameDissipationMat`. -/
theorem restFrameDissipationMat_succ_zero (η tildeZeta σ χ μ tildeSigma : ℝ)
    (θDot : ℝ) (gradθ uDot : Fin 3 → ℝ) (du : Fin 3 → Fin 3 → ℝ)
    (ψDot : ℝ) (gradψ : Fin 3 → ℝ) (i : Fin 3) :
    restFrameDissipationMat η tildeZeta σ χ μ tildeSigma
        θDot gradθ uDot du ψDot gradψ i.succ.castSucc 0 =
      χ * gradθ i - σ * uDot i := by
  rw [restFrameDissipationMat_eq, Fin.snoc_castSucc, Fin.cons_succ, Fin.cons_zero]

/-- Spatial-spatial `(i + 1, j + 1)` entry of `restFrameDissipationMat`. -/
theorem restFrameDissipationMat_succ_succ (η tildeZeta σ χ μ tildeSigma : ℝ)
    (θDot : ℝ) (gradθ uDot : Fin 3 → ℝ) (du : Fin 3 → Fin 3 → ℝ)
    (ψDot : ℝ) (gradψ : Fin 3 → ℝ) (i j : Fin 3) :
    restFrameDissipationMat η tildeZeta σ χ μ tildeSigma
        θDot gradθ uDot du ψDot gradψ i.succ.castSucc j.succ =
      η * shearStrain du i j + if i = j then tildeZeta * ∑ k, du k k - χ * θDot else 0 := by
  rw [restFrameDissipationMat_eq, Fin.snoc_castSucc, Fin.cons_succ, Fin.cons_succ]

/-- Bottom-left `(4, 0)` entry of `restFrameDissipationMat`. -/
theorem restFrameDissipationMat_last_zero (η tildeZeta σ χ μ tildeSigma : ℝ)
    (θDot : ℝ) (gradθ uDot : Fin 3 → ℝ) (du : Fin 3 → Fin 3 → ℝ)
    (ψDot : ℝ) (gradψ : Fin 3 → ℝ) :
    restFrameDissipationMat η tildeZeta σ χ μ tildeSigma
        θDot gradθ uDot du ψDot gradψ 4 0 =
      -μ * ψDot + tildeSigma * ∑ k, du k k := by
  rw [restFrameDissipationMat_eq]
  have h4 : (4 : Fin 5) = Fin.last 4 := rfl
  rw [h4, Fin.snoc_last, Fin.cons_zero]

/-- Bottom-right `(4, j + 1)` entry of `restFrameDissipationMat`. -/
theorem restFrameDissipationMat_last_succ (η tildeZeta σ χ μ tildeSigma : ℝ)
    (θDot : ℝ) (gradθ uDot : Fin 3 → ℝ) (du : Fin 3 → Fin 3 → ℝ)
    (ψDot : ℝ) (gradψ : Fin 3 → ℝ) (j : Fin 3) :
    restFrameDissipationMat η tildeZeta σ χ μ tildeSigma
        θDot gradθ uDot du ψDot gradψ 4 j.succ =
      μ * gradψ j - tildeSigma * uDot j := by
  rw [restFrameDissipationMat_eq]
  have h4 : (4 : Fin 5) = Fin.last 4 := rfl
  rw [h4, Fin.snoc_last, Fin.cons_succ]

private theorem minkowski13Sign_succ (i : Fin 3) : minkowski13Sign i.succ = 1 := by
  fin_cases i <;> rfl

private theorem lowerIndex_succ (v : Fin 4 → ℝ) (i : Fin 3) : lowerIndex v i.succ = v i.succ := by
  rw [lowerIndex_apply, minkowski13Sign_succ, one_mul]

private theorem minkowskiMetric_succ_succ (i j : Fin 3) :
    minkowskiMetric i.succ j.succ = if i = j then 1 else 0 := by
  simp [minkowskiMetric_apply, minkowski13Sign_succ]

/-- Rest-frame equivalence between `negDeltaT` and rows `0..3` of `restFrameDissipationMat`. -/
theorem negDeltaT_restFrame (η tildeZeta σ χ μ tildeSigma : ℝ)
    {U : Fin 4 → ℝ} {dU : Fin 4 → Fin 4 → ℝ} {dθ : Fin 4 → ℝ}
    {θDot : ℝ} {gradθ uDot : Fin 3 → ℝ} {du : Fin 3 → Fin 3 → ℝ}
    (ψDot : ℝ) (gradψ : Fin 3 → ℝ)
    (hU : U = restVelocity) (hdU0 : ∀ δ, dU δ 0 = 0)
    (huDot : ∀ i, uDot i = dU 0 i.succ) (hdu : ∀ j i, du j i = dU j.succ i.succ)
    (hθDot : θDot = dθ 0) (hgradθ : ∀ i, gradθ i = dθ i.succ)
    (α β : Fin 4) :
    negDeltaT η tildeZeta σ χ U dU dθ α β =
      restFrameDissipationMat η tildeZeta σ χ μ tildeSigma
        θDot gradθ uDot du ψDot gradψ α.castSucc β := by
  subst hU
  have htr : ∑ ε : Fin 4, dU ε ε = ∑ k : Fin 3, du k k := by
    rw [Fin.sum_univ_succ, hdU0 0, zero_add]
    exact Finset.sum_congr rfl fun k _ ↦ (hdu k k).symm
  have hdθ_sum : ∑ γ : Fin 4, restVelocity γ * dθ γ = θDot := by
    rw [Fin.sum_univ_succ, restVelocity_zero, one_mul, hθDot]
    simp
  have h0j : ∀ j : Fin 3,
      negDeltaT η tildeZeta σ χ restVelocity dU dθ 0 j.succ = χ * gradθ j - σ * uDot j := by
    intro j
    rw [negDeltaT_eq, htr, hdθ_sum]
    have hη : ∑ γ : Fin 4, ∑ δ : Fin 4,
        projTensor restVelocity 0 γ * projTensor restVelocity j.succ δ *
          (lowerIndex (dU δ) γ + lowerIndex (dU γ) δ -
            (2 / 3) * minkowskiMetric γ δ * ∑ k, du k k) = 0 := by
      simp only [projTensor_restVelocity_zero_left, zero_mul, Finset.sum_const_zero]
    have hσ : ∑ γ : Fin 4, ∑ δ : Fin 4,
        (minkowskiMetric 0 γ * restVelocity j.succ +
          minkowskiMetric j.succ γ * restVelocity 0) *
          restVelocity δ * lowerIndex (dU δ) γ = uDot j := by
      simp_rw [restVelocity_zero, mul_one, restVelocity_succ, mul_zero, zero_add]
      have hδ : ∀ γ : Fin 4, ∑ δ : Fin 4,
          minkowskiMetric j.succ γ * restVelocity δ * lowerIndex (dU δ) γ =
          minkowskiMetric j.succ γ * lowerIndex (dU 0) γ := fun γ ↦ by
        rw [Fin.sum_univ_succ, restVelocity_zero, mul_one]
        simp
      simp_rw [hδ]
      rw [Fin.sum_univ_succ, minkowskiMetric_of_ne (Fin.succ_ne_zero j), zero_mul, zero_add]
      simp only [minkowskiMetric_succ_succ, lowerIndex_succ, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      exact (huDot j).symm
    rw [hη, projTensor_restVelocity_zero_left, hσ, restVelocity_zero, restVelocity_succ,
      minkowskiMetric_of_ne (Fin.succ_ne_zero j).symm, lowerIndex_succ, ← hgradθ j]
    ring
  cases α using Fin.cases with
  | zero =>
    cases β using Fin.cases with
    | zero =>
      rw [show (0 : Fin 4).castSucc = 0 from rfl, restFrameDissipationMat_zero_zero]
      rw [negDeltaT_eq, htr, hdθ_sum]
      have hη : ∑ γ : Fin 4, ∑ δ : Fin 4,
          projTensor restVelocity 0 γ * projTensor restVelocity 0 δ *
            (lowerIndex (dU δ) γ + lowerIndex (dU γ) δ -
              (2 / 3) * minkowskiMetric γ δ * ∑ k, du k k) = 0 := by
        simp only [projTensor_restVelocity_zero_left, zero_mul, Finset.sum_const_zero]
      have hσ : ∑ γ : Fin 4, ∑ δ : Fin 4,
          (minkowskiMetric 0 γ * restVelocity 0 + minkowskiMetric 0 γ * restVelocity 0) *
            restVelocity δ * lowerIndex (dU δ) γ = 0 := by
        have hδ : ∀ γ : Fin 4, ∑ δ : Fin 4,
            (minkowskiMetric 0 γ * restVelocity 0 + minkowskiMetric 0 γ * restVelocity 0) *
              restVelocity δ * lowerIndex (dU δ) γ =
            (minkowskiMetric 0 γ * 1 + minkowskiMetric 0 γ * 1) * lowerIndex (dU 0) γ :=
          fun γ ↦ by
            rw [Fin.sum_univ_succ, restVelocity_zero, mul_one]
            simp
        simp_rw [hδ]
        rw [Fin.sum_univ_succ, minkowskiMetric_self, lowerIndex_apply, hdU0 0, mul_zero, mul_zero,
          zero_add]
        exact Finset.sum_eq_zero fun k _ ↦ by
          rw [minkowskiMetric_of_ne (Fin.succ_ne_zero k).symm, zero_mul, add_zero, zero_mul]
      rw [hη, projTensor_restVelocity_zero_left, hσ, restVelocity_zero, minkowskiMetric_self,
        lowerIndex_apply, minkowski13Sign_zero, ← hθDot]
      ring
    | succ j =>
      rw [show (0 : Fin 4).castSucc = 0 from rfl, restFrameDissipationMat_zero_succ]
      exact h0j j
  | succ i =>
    cases β using Fin.cases with
    | zero =>
      rw [restFrameDissipationMat_succ_zero, negDeltaT_symm]
      exact h0j i
    | succ j =>
      rw [restFrameDissipationMat_succ_succ, negDeltaT_eq, htr, hdθ_sum]
      have hη : ∑ γ : Fin 4, ∑ δ : Fin 4,
          projTensor restVelocity i.succ γ * projTensor restVelocity j.succ δ *
            (lowerIndex (dU δ) γ + lowerIndex (dU γ) δ -
              (2 / 3) * minkowskiMetric γ δ * ∑ k, du k k) = shearStrain du i j := by
        rw [Fin.sum_univ_succ]
        simp only [projTensor_restVelocity_zero_right, zero_mul, Finset.sum_const_zero, zero_add]
        have hcol : ∀ k : Fin 3, ∑ δ : Fin 4,
            projTensor restVelocity i.succ k.succ * projTensor restVelocity j.succ δ *
              (lowerIndex (dU δ) k.succ + lowerIndex (dU k.succ) δ -
                (2 / 3) * minkowskiMetric k.succ δ * ∑ m, du m m) =
            (if i = k then 1 else 0) *
              (dU j.succ k.succ + dU k.succ j.succ -
                (2 / 3) * (if k = j then 1 else 0) * ∑ m, du m m) := fun k ↦ by
          rw [Fin.sum_univ_succ, projTensor_restVelocity_zero_right, mul_zero, zero_mul, zero_add,
            Finset.sum_eq_single j]
          · rw [projTensor_restVelocity_succ_succ, projTensor_restVelocity_succ_succ,
              ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one, lowerIndex_succ, lowerIndex_succ,
              minkowskiMetric_succ_succ]
          · intro m _ hmj
            rw [projTensor_restVelocity_succ_succ (i := j) (j := m),
              ite_eq_right_iff.mpr fun h ↦ absurd h.symm hmj, mul_zero, zero_mul]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        simp_rw [hcol]
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          hdu, shearStrain_apply]
        by_cases hij : i = j <;> simp [hij]
      rw [hη, projTensor_restVelocity_succ_succ, minkowskiMetric_succ_succ]
      simp_rw [restVelocity_succ]
      simp only [mul_zero, zero_mul, add_zero, Finset.sum_const_zero, sub_zero, zero_sub]
      by_cases hij : i = j <;> simp [hij]; ring

/-- Rest-frame equivalence between `negDeltaN` and row `4` of `restFrameDissipationMat`. -/
theorem negDeltaN_restFrame (η tildeZeta σ χ μ tildeSigma : ℝ)
    (θDot : ℝ) (gradθ : Fin 3 → ℝ)
    {U : Fin 4 → ℝ} {dU : Fin 4 → Fin 4 → ℝ} {dψ : Fin 4 → ℝ}
    {uDot : Fin 3 → ℝ} {du : Fin 3 → Fin 3 → ℝ} {ψDot : ℝ} {gradψ : Fin 3 → ℝ}
    (hU : U = restVelocity) (hdU0 : ∀ δ, dU δ 0 = 0)
    (huDot : ∀ i, uDot i = dU 0 i.succ) (hdu : ∀ j i, du j i = dU j.succ i.succ)
    (hψDot : ψDot = dψ 0) (hgradψ : ∀ i, gradψ i = dψ i.succ)
    (β : Fin 4) :
    negDeltaN μ tildeSigma U dU dψ β =
      restFrameDissipationMat η tildeZeta σ χ μ tildeSigma
        θDot gradθ uDot du ψDot gradψ 4 β := by
  subst hU
  have htr : ∑ γ : Fin 4, dU γ γ = ∑ k : Fin 3, du k k := by
    rw [Fin.sum_univ_succ, hdU0 0, zero_add]
    exact Finset.sum_congr rfl fun k _ ↦ (hdu k k).symm
  have hrow : ∀ δ : Fin 4, ∑ γ : Fin 4, restVelocity γ * dU γ δ = dU 0 δ := fun δ ↦ by
    rw [Fin.sum_univ_succ, restVelocity_zero, one_mul]
    simp
  cases β using Fin.cases with
  | zero =>
    rw [restFrameDissipationMat_last_zero, negDeltaN_eq, htr, hrow, hdU0 0, restVelocity_zero,
      one_mul, sub_zero, lowerIndex_apply, minkowski13Sign_zero, ← hψDot]
    ring
  | succ j =>
    rw [restFrameDissipationMat_last_succ, negDeltaN_eq, hrow, restVelocity_succ, zero_mul,
      zero_sub, lowerIndex_succ, hgradψ j, huDot j]
    ring

/-- Relativistic Navier--Stokes conservation laws `∂_β (T^{αβ} + ΔT^{αβ}) = 0` and
`∂_β (N^β + ΔN^β) = 0` at a spacetime point `x`. -/
def SatisfiesConservationLaws (ρ p n : (Fin 4 → ℝ) → ℝ)
    (U : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (dT : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ)
    (dN : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (x : Fin 4 → ℝ) : Prop :=
  (∀ α : Fin 4,
    ∑ β : Fin 4,
      spacetimeDeriv (fun y ↦ eulerStressEnergy (ρ y) (p y) (U y) α β + dT y α β) x β = 0) ∧
  (∑ β : Fin 4,
    spacetimeDeriv (fun y ↦ eulerNumberCurrent (n y) (U y) β + dN y β) x β = 0)

/-- Definitional unfolding of `SatisfiesConservationLaws`. -/
theorem satisfiesConservationLaws_def :
    SatisfiesConservationLaws = fun ρ p n U dT dN x ↦
      (∀ α : Fin 4,
        ∑ β : Fin 4,
          spacetimeDeriv (fun y ↦ eulerStressEnergy (ρ y) (p y) (U y) α β + dT y α β) x β = 0) ∧
      (∑ β : Fin 4,
        spacetimeDeriv (fun y ↦ eulerNumberCurrent (n y) (U y) β + dN y β) x β = 0) := by rfl

/-- Unexpanded characterization of `SatisfiesConservationLaws`. -/
theorem satisfiesConservationLaws_eq (ρ p n : (Fin 4 → ℝ) → ℝ)
    (U : (Fin 4 → ℝ) → Fin 4 → ℝ) (dT : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ)
    (dN : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) :
    SatisfiesConservationLaws ρ p n U dT dN x ↔
      (∀ α : Fin 4,
        ∑ β : Fin 4,
          spacetimeDeriv (fun y ↦ eulerStressEnergy (ρ y) (p y) (U y) α β + dT y α β) x β = 0) ∧
      (∑ β : Fin 4,
        spacetimeDeriv (fun y ↦ eulerNumberCurrent (n y) (U y) β + dN y β) x β = 0) := by
  exact Iff.rfl

/-- Expanded characterization of `SatisfiesConservationLaws`. -/
@[simp] theorem satisfiesConservationLaws_iff (ρ p n : (Fin 4 → ℝ) → ℝ)
    (U : (Fin 4 → ℝ) → Fin 4 → ℝ) (dT : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ)
    (dN : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) :
    SatisfiesConservationLaws ρ p n U dT dN x ↔
      (∀ α : Fin 4,
        ∑ β : Fin 4,
          fderiv ℝ (fun y ↦ (ρ y + p y) * U y α * U y β +
            p y * (if α = β then minkowski13Sign α else 0) + dT y α β) x (Pi.single β 1) = 0) ∧
      (∑ β : Fin 4,
        fderiv ℝ (fun y ↦ n y * U y β + dN y β) x (Pi.single β 1) = 0) := by
  exact Iff.rfl

end FluidTensors

attribute [nolint defsWithUnderscore] minkowskiMetric lowerIndex raiseIndex IsUnitTimelike
  projTensor velParallel velOrth restVelocity spaceEmbed spaceProj IsPolytropicParams
  IsPolytropicEOS specificEnthalpy IsDissipationActive IsDissipationNoDiff IsDissipationNonneg
  polyDenom tildeZeta1 tildeZeta3 sigmaCoeff tildeZeta2 tildeZeta tildeSigma chiStar chiMaxHKM
  spacetimeDeriv spacetimeVecDeriv eulerStressEnergy eulerNumberCurrent negDeltaT negDeltaN
  shearStrain restFrameDissipationMat SatisfiesConservationLaws

end Papers.arxiv_2301_05424

end
