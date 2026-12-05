module

public import Papers.arxiv_2307_01132.Basic
public import Papers.arxiv_2307_01132.InvertibleCase
public import PaperLib.Probability.Distributions.CramerDecomposition

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases

/-!
# Canonical `2 × 2` Operators and Symmetric Gaussian Covariance Equations in `ℝ²`

This module defines the normal-form linear operators and covariance-matrix lemmas used in G.M.
Feldman's spectral classification in `ℝ²` (`arXiv:2307.01132`, Section 2, pp. 13–15):

1. **Canonical `2 × 2` normal-form operators**:
   * `diagOp₂` (`diagOp₂_def`) and `diagEquiv₂`: diagonal operator `diag(d₀, d₁)`.
   * `jordanOp₂` (`jordanOp₂_def`) and `jordanEquiv₂`: Jordan block `[[lam₀, 1], [0, lam₀]]`.
   * `rotScaleOp₂` (`rotScaleOp₂_def`) and `rotScaleEquiv₂`: rotation-scaling operator
     `[[x₀, y₀], [-y₀, x₀]]`.
2. **Coordinate axes, adjoints, kernels, and eigenspaces**: `axisZeroSubmodule`,
   `axisOneSubmodule`, adjoint formulas, `ker_one_add_diagOp₂`, `eigenspace_diagOp₂_left`,
   `eigenspace_diagOp₂_right`, and `eigenspace_jordanOp₂`.
3. **Symmetric Gaussian covariance equation (`main.tex:513-525`)**:
   `heyde_symmetricGaussian_operator_eq` derives `⟪A₁ u, v⟫ + ⟪A₂ u, α.adjoint v⟫ = 0` for
   centered Gaussian measures solving Heyde's equation, together with `2 × 2` positive-semidefinite
   support criteria (`dirac_zero_of_psd_diag_zero`, `compl_axisZero_eq_zero_of_psd_c_zero`,
   `compl_axisOne_eq_zero_of_psd_a_zero`, `fullSupport_of_psd_det_pos`,
   `finrank_orthogonal_ker_eq_one_of_psd_rank_one`).

## Source correspondence

Corresponds to `main.tex` (lines 494–526).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_01132

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

section CanonicalPlaneOperators

private lemma ext_fin2 {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by
  ext i; fin_cases i <;> assumption

/-- Construct a vector in `EuclideanSpace ℝ (Fin 2)` from its two coordinates `(a, b)`. -/
noncomputable def vec₂ (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a, b]

/-- First coordinate of `vec₂ a b`. -/
@[simp]
theorem vec₂_zero (a b : ℝ) : vec₂ a b 0 = a := rfl

/-- Second coordinate of `vec₂ a b`. -/
@[simp]
theorem vec₂_one (a b : ℝ) : vec₂ a b 1 = b := rfl

/-- Coordinate reconstruction `x = vec₂ (x 0) (x 1)` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem eq_vec₂ (x : EuclideanSpace ℝ (Fin 2)) : x = vec₂ (x 0) (x 1) := ext_fin2 rfl rfl

/-- Coordinate formula for the Euclidean inner product on `EuclideanSpace ℝ (Fin 2)`. -/
theorem inner_vec₂ (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_two]; ring

/-- First standard basis vector `(1, 0)` of `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def basisE₀ : EuclideanSpace ℝ (Fin 2) := vec₂ 1 0

/-- First coordinate of `basisE₀`. -/
@[simp]
theorem basisE₀_zero : basisE₀ 0 = 1 := rfl

/-- Second coordinate of `basisE₀`. -/
@[simp]
theorem basisE₀_one : basisE₀ 1 = 0 := rfl

/-- Second standard basis vector `(0, 1)` of `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def basisE₁ : EuclideanSpace ℝ (Fin 2) := vec₂ 0 1

/-- First coordinate of `basisE₁`. -/
@[simp]
theorem basisE₁_zero : basisE₁ 0 = 0 := rfl

/-- Second coordinate of `basisE₁`. -/
@[simp]
theorem basisE₁_one : basisE₁ 1 = 1 := rfl

/-- Expansion `vec₂ a b = a • basisE₀ + b • basisE₁` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem vec₂_eq_smul_add_smul (a b : ℝ) :
    vec₂ a b = a • basisE₀ + b • basisE₁ :=
  ext_fin2 (by simp [basisE₀, basisE₁, vec₂]) (by simp [basisE₀, basisE₁, vec₂])

/-- Diagonal linear operator `diag(d₀, d₁)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def diagOp₂ (d₀ d₁ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![d₀ * x 0, d₁ * x 1]
  map_add' x y := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring

/-- Definitional unfolding of `diagOp₂`. -/
theorem diagOp₂_def (d₀ d₁ : ℝ) :
    diagOp₂ d₀ d₁ =
      { toFun := fun x ↦ WithLp.toLp 2 ![d₀ * x 0, d₁ * x 1]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mul_add]
        map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp <;> ring } := rfl

/-- First coordinate of `diagOp₂ d₀ d₁ x`. -/
@[simp]
theorem diagOp₂_apply_zero (d₀ d₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (diagOp₂ d₀ d₁ x) 0 = d₀ * x 0 := rfl

/-- Second coordinate of `diagOp₂ d₀ d₁ x`. -/
@[simp]
theorem diagOp₂_apply_one (d₀ d₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (diagOp₂ d₀ d₁ x) 1 = d₁ * x 1 := rfl

/-- Invertible diagonal linear equivalence `diag(d₀, d₁)` on `EuclideanSpace ℝ (Fin 2)` when
`d₀ ≠ 0` and `d₁ ≠ 0`. -/
noncomputable def diagEquiv₂ (d₀ d₁ : ℝ) (hd₀ : d₀ ≠ 0) (hd₁ : d₁ ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.ofLinearMap (diagOp₂ d₀ d₁) (diagOp₂ d₀⁻¹ d₁⁻¹)
    (by ext x i; fin_cases i <;> dsimp <;> field_simp [hd₀, hd₁])
    (by ext x i; fin_cases i <;> dsimp <;> field_simp [hd₀, hd₁])

/-- Underlying linear map of `diagEquiv₂`. -/
@[simp]
theorem diagEquiv₂_toLinearMap (d₀ d₁ : ℝ) (hd₀ : d₀ ≠ 0) (hd₁ : d₁ ≠ 0) :
    (diagEquiv₂ d₀ d₁ hd₀ hd₁).toLinearMap = diagOp₂ d₀ d₁ := rfl

/-- Upper-triangular Jordan block operator `[[lam₀, 1], [0, lam₀]]` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def jordanOp₂ (lam₀ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![lam₀ * x 0 + x 1, lam₀ * x 1]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring

/-- Definitional unfolding of `jordanOp₂`. -/
theorem jordanOp₂_def (lam₀ : ℝ) :
    jordanOp₂ lam₀ =
      { toFun := fun x ↦ WithLp.toLp 2 ![lam₀ * x 0 + x 1, lam₀ * x 1]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp <;> ring } := rfl

/-- First coordinate of `jordanOp₂ lam₀ x`. -/
@[simp]
theorem jordanOp₂_apply_zero (lam₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (jordanOp₂ lam₀ x) 0 = lam₀ * x 0 + x 1 := rfl

/-- Second coordinate of `jordanOp₂ lam₀ x`. -/
@[simp]
theorem jordanOp₂_apply_one (lam₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (jordanOp₂ lam₀ x) 1 = lam₀ * x 1 := rfl

/-- Invertible Jordan block linear equivalence `[[lam₀, 1], [0, lam₀]]` on
`EuclideanSpace ℝ (Fin 2)` for `lam₀ ≠ 0`. -/
noncomputable def jordanEquiv₂ (lam₀ : ℝ) (hlam₀ : lam₀ ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let inv : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ WithLp.toLp 2 ![lam₀⁻¹ * x 0 - lam₀⁻¹ ^ 2 * x 1, lam₀⁻¹ * x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp <;> ring }
  LinearEquiv.ofLinearMap (jordanOp₂ lam₀) inv
    (by
      ext x i; fin_cases i <;> dsimp [inv, jordanOp₂]
      · calc lam₀ * (lam₀⁻¹ * x 0 - lam₀⁻¹ ^ 2 * x 1) + lam₀⁻¹ * x 1
            = (lam₀ * lam₀⁻¹) * x 0 - (lam₀ * lam₀⁻¹) * (lam₀⁻¹ * x 1) + lam₀⁻¹ * x 1 := by ring
          _ = x 0 := by rw [mul_inv_cancel₀ hlam₀]; ring
      · exact mul_inv_cancel_left₀ hlam₀ _)
    (by
      ext x i; fin_cases i <;> dsimp [inv, jordanOp₂]
      · calc lam₀⁻¹ * (lam₀ * x 0 + x 1) - lam₀⁻¹ ^ 2 * (lam₀ * x 1)
            = (lam₀⁻¹ * lam₀) * x 0 + lam₀⁻¹ * x 1 - (lam₀⁻¹ * lam₀) * (lam₀⁻¹ * x 1) := by ring
          _ = x 0 := by rw [inv_mul_cancel₀ hlam₀]; ring
      · exact inv_mul_cancel_left₀ hlam₀ _)

/-- Underlying linear map of `jordanEquiv₂`. -/
@[simp]
theorem jordanEquiv₂_toLinearMap (lam₀ : ℝ) (hlam₀ : lam₀ ≠ 0) :
    (jordanEquiv₂ lam₀ hlam₀).toLinearMap = jordanOp₂ lam₀ := rfl

/-- Real-Schur rotation-scaling operator `[[x₀, y₀], [-y₀, x₀]]` on
`EuclideanSpace ℝ (Fin 2)` corresponding to complex-conjugate roots `x₀ ± i y₀`. -/
noncomputable def rotScaleOp₂ (x₀ y₀ : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![x₀ * x 0 + y₀ * x 1, -y₀ * x 0 + x₀ * x 1]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp <;> ring

/-- Definitional unfolding of `rotScaleOp₂`. -/
theorem rotScaleOp₂_def (x₀ y₀ : ℝ) :
    rotScaleOp₂ x₀ y₀ =
      { toFun := fun x ↦ WithLp.toLp 2 ![x₀ * x 0 + y₀ * x 1, -y₀ * x 0 + x₀ * x 1]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp <;> ring } := rfl

/-- First coordinate of `rotScaleOp₂ x₀ y₀ x`. -/
@[simp]
theorem rotScaleOp₂_apply_zero (x₀ y₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (rotScaleOp₂ x₀ y₀ x) 0 = x₀ * x 0 + y₀ * x 1 := rfl

/-- Second coordinate of `rotScaleOp₂ x₀ y₀ x`. -/
@[simp]
theorem rotScaleOp₂_apply_one (x₀ y₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (rotScaleOp₂ x₀ y₀ x) 1 = -y₀ * x 0 + x₀ * x 1 := rfl

/-- Invertible rotation-scaling equivalence `[[x₀, y₀], [-y₀, x₀]]` on
`EuclideanSpace ℝ (Fin 2)` when `y₀ ≠ 0`. -/
noncomputable def rotScaleEquiv₂ (x₀ y₀ : ℝ) (hy₀ : y₀ ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let r : ℝ := (x₀ ^ 2 + y₀ ^ 2)⁻¹
  have hr : x₀ ^ 2 + y₀ ^ 2 ≠ 0 := by positivity
  LinearEquiv.ofLinearMap (rotScaleOp₂ x₀ y₀) (r • rotScaleOp₂ x₀ (-y₀))
    (by ext x i; fin_cases i <;> dsimp [r, rotScaleOp₂] <;> field_simp [hr] <;> ring)
    (by ext x i; fin_cases i <;> dsimp [r, rotScaleOp₂] <;> field_simp [hr] <;> ring)

/-- Underlying linear map of `rotScaleEquiv₂`. -/
@[simp]
theorem rotScaleEquiv₂_toLinearMap (x₀ y₀ : ℝ) (hy₀ : y₀ ≠ 0) :
    (rotScaleEquiv₂ x₀ y₀ hy₀).toLinearMap = rotScaleOp₂ x₀ y₀ := rfl

/-- Self-adjointness of the diagonal operator `diagOp₂ d₀ d₁`. -/
theorem adjoint_diagOp₂ (d₀ d₁ : ℝ) :
    LinearMap.adjoint (diagOp₂ d₀ d₁) = diagOp₂ d₀ d₁ := by
  apply LinearMap.ext; intro y; apply ext_inner_left ℝ; intro x
  rw [LinearMap.adjoint_inner_right]; simp only [inner_vec₂, diagOp₂_apply_zero, diagOp₂_apply_one]
  ring

/-- Action of `LinearMap.adjoint (jordanOp₂ lam₀)` on `basisE₀`. -/
theorem adjoint_jordanOp₂_basisE₀ (lam₀ : ℝ) :
    LinearMap.adjoint (jordanOp₂ lam₀) basisE₀ = lam₀ • basisE₀ + basisE₁ := by
  have h0 := LinearMap.adjoint_inner_left (jordanOp₂ lam₀) basisE₀ basisE₀
  have h1 := LinearMap.adjoint_inner_left (jordanOp₂ lam₀) basisE₁ basisE₀
  simp only [inner_vec₂, basisE₀, basisE₁, vec₂_zero, vec₂_one, jordanOp₂_apply_zero,
    jordanOp₂_apply_one, mul_zero, zero_mul, one_mul, add_zero, zero_add] at h0 h1
  exact ext_fin2
    (by simp only [basisE₀, basisE₁, vec₂_zero, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]; linarith)
    (by simp only [basisE₀, basisE₁, vec₂_one, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]; linarith)

/-- Action of `LinearMap.adjoint (jordanOp₂ lam₀)` on `basisE₁`. -/
theorem adjoint_jordanOp₂_basisE₁ (lam₀ : ℝ) :
    LinearMap.adjoint (jordanOp₂ lam₀) basisE₁ = lam₀ • basisE₁ := by
  have h0 := LinearMap.adjoint_inner_left (jordanOp₂ lam₀) basisE₀ basisE₁
  have h1 := LinearMap.adjoint_inner_left (jordanOp₂ lam₀) basisE₁ basisE₁
  simp only [inner_vec₂, basisE₀, basisE₁, vec₂_zero, vec₂_one, jordanOp₂_apply_zero,
    jordanOp₂_apply_one, mul_zero, zero_mul, one_mul, add_zero, zero_add] at h0 h1
  exact ext_fin2
    (by simp only [basisE₁, vec₂_zero, PiLp.smul_apply, smul_eq_mul]; linarith)
    (by simp only [basisE₁, vec₂_one, PiLp.smul_apply, smul_eq_mul]; linarith)

/-- Adjoint of `rotScaleOp₂ x₀ y₀` equals `rotScaleOp₂ x₀ (-y₀)`. -/
theorem adjoint_rotScaleOp₂ (x₀ y₀ : ℝ) :
    LinearMap.adjoint (rotScaleOp₂ x₀ y₀) = rotScaleOp₂ x₀ (-y₀) := by
  apply LinearMap.ext; intro y; apply ext_inner_left ℝ; intro x
  rw [LinearMap.adjoint_inner_right]; simp only [inner_vec₂, rotScaleOp₂_apply_zero,
    rotScaleOp₂_apply_one]; ring

/-- First coordinate axis `{x ∈ ℝ² | x 1 = 0}`. -/
noncomputable def axisZeroSubmodule : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) where
  carrier := {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0}
  zero_mem' := rfl
  add_mem' {x y} hx hy := by
    change x 1 + y 1 = 0
    rw [show x 1 = 0 from hx, show y 1 = 0 from hy, add_zero]
  smul_mem' r {x} hx := by
    change r * x 1 = 0
    rw [show x 1 = 0 from hx, mul_zero]

/-- Second coordinate axis `{x ∈ ℝ² | x 0 = 0}`. -/
noncomputable def axisOneSubmodule : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) where
  carrier := {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0}
  zero_mem' := rfl
  add_mem' {x y} hx hy := by
    change x 0 + y 0 = 0
    rw [show x 0 = 0 from hx, show y 0 = 0 from hy, add_zero]
  smul_mem' r {x} hx := by
    change r * x 0 = 0
    rw [show x 0 = 0 from hx, mul_zero]

/-- Membership characterization for `axisZeroSubmodule`. -/
@[simp]
theorem mem_axisZeroSubmodule_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ axisZeroSubmodule ↔ x 1 = 0 := Iff.rfl

/-- Membership characterization for `axisOneSubmodule`. -/
@[simp]
theorem mem_axisOneSubmodule_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ axisOneSubmodule ↔ x 0 = 0 := Iff.rfl

/-- `axisZeroSubmodule` has dimension `1`. -/
theorem finrank_axisZeroSubmodule : Module.finrank ℝ axisZeroSubmodule = 1 := by
  have heq : axisZeroSubmodule = Submodule.span ℝ ({basisE₀} : Set (EuclideanSpace ℝ (Fin 2))) :=
    le_antisymm (fun x hx ↦ Submodule.mem_span_singleton.mpr
      ⟨x 0, ext_fin2 (by simp [basisE₀, vec₂]) (by simp [basisE₀, vec₂, show x 1 = 0 from hx])⟩)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (by simp [basisE₀, vec₂]))
  rw [heq]; exact finrank_span_singleton fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [basisE₀, vec₂] at h0

/-- `axisOneSubmodule` has dimension `1`. -/
theorem finrank_axisOneSubmodule : Module.finrank ℝ axisOneSubmodule = 1 := by
  have heq : axisOneSubmodule = Submodule.span ℝ ({basisE₁} : Set (EuclideanSpace ℝ (Fin 2))) :=
    le_antisymm (fun x hx ↦ Submodule.mem_span_singleton.mpr
      ⟨x 1, ext_fin2 (by simp [basisE₁, vec₂, show x 0 = 0 from hx]) (by simp [basisE₁, vec₂])⟩)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (by simp [basisE₁, vec₂]))
  rw [heq]; exact finrank_span_singleton fun h ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h; simp [basisE₁, vec₂] at h1

/-- Kernel of `I + diagOp₂ (-1) lam₀` for `lam₀ ≠ -1` equals `axisZeroSubmodule`. -/
theorem ker_one_add_diagOp₂ {lam₀ : ℝ} (hlam₀ : lam₀ ≠ -1) :
    LinearMap.ker ((LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) +
      diagOp₂ (-1) lam₀) = axisZeroSubmodule := by
  ext x; rw [LinearMap.mem_ker, mem_axisZeroSubmodule_iff]
  refine ⟨fun h ↦ ?_, fun hx1 ↦ ext_fin2 (by simp) (by simp [hx1])⟩
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  simp only [LinearMap.add_apply, LinearMap.id_coe, id_eq, PiLp.add_apply,
    diagOp₂_apply_one, PiLp.zero_apply] at h1
  exact (mul_eq_zero.mp (by linarith : (1 + lam₀) * x 1 = 0)).resolve_left
    (fun h0 ↦ hlam₀ (by linarith))

/-- Eigenspace of `diagOp₂ d₀ d₁` for `d₀ ≠ d₁` at `d₀` equals `axisZeroSubmodule`. -/
theorem eigenspace_diagOp₂_left {d₀ d₁ : ℝ} (hne : d₀ ≠ d₁) :
    Module.End.eigenspace (diagOp₂ d₀ d₁) d₀ = axisZeroSubmodule := by
  ext x; rw [Module.End.mem_eigenspace_iff, mem_axisZeroSubmodule_iff]
  refine ⟨fun h ↦ ?_, fun hx1 ↦ ext_fin2 (by simp) (by simp [hx1])⟩
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  simp only [diagOp₂_apply_one, PiLp.smul_apply, smul_eq_mul] at h1
  exact (mul_eq_zero.mp (by linarith : (d₁ - d₀) * x 1 = 0)).resolve_left (sub_ne_zero.mpr hne.symm)

/-- Eigenspace of `diagOp₂ d₀ d₁` for `d₀ ≠ d₁` at `d₁` equals `axisOneSubmodule`. -/
theorem eigenspace_diagOp₂_right {d₀ d₁ : ℝ} (hne : d₀ ≠ d₁) :
    Module.End.eigenspace (diagOp₂ d₀ d₁) d₁ = axisOneSubmodule := by
  ext x; rw [Module.End.mem_eigenspace_iff, mem_axisOneSubmodule_iff]
  refine ⟨fun h ↦ ?_, fun hx0 ↦ ext_fin2 (by simp [hx0]) (by simp)⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  simp only [diagOp₂_apply_zero, PiLp.smul_apply, smul_eq_mul] at h0
  exact (mul_eq_zero.mp (by linarith : (d₀ - d₁) * x 0 = 0)).resolve_left (sub_ne_zero.mpr hne)

/-- Eigenspace of `jordanOp₂ lam₀` at `lam₀` equals `axisZeroSubmodule`. -/
theorem eigenspace_jordanOp₂ (lam₀ : ℝ) :
    Module.End.eigenspace (jordanOp₂ lam₀) lam₀ = axisZeroSubmodule := by
  ext x; rw [Module.End.mem_eigenspace_iff, mem_axisZeroSubmodule_iff]
  refine ⟨fun h ↦ ?_, fun hx1 ↦ ext_fin2 (by simp [hx1]) (by simp [hx1])⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  simp only [jordanOp₂_apply_zero, PiLp.smul_apply, smul_eq_mul] at h0; linarith

end CanonicalPlaneOperators

section SymmetricGaussianMatrixAnalysis

private lemma orthogonal_ne_bot_of_lt_top
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) (hW : W < ⊤) : Wᗮ ≠ ⊥ := by
  intro hbot
  have hsum := Submodule.finrank_add_finrank_orthogonal W
  have horth0 : Module.finrank ℝ Wᗮ = 0 := by rw [hbot]; exact finrank_bot ℝ _
  have hfin_tot : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  exact hW.ne (Submodule.eq_top_of_finrank_eq (by omega))

/-- Convolution with `Measure.dirac c` coincides with pushforward under `fun x ↦ x + c`. -/
theorem conv_dirac_eq_map_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (c : E) :
    μ ∗ Measure.dirac c = μ.map (fun x ↦ x + c) := by
  apply Measure.ext_of_charFun; ext y
  rw [charFun_conv, charFun_dirac, charFun_apply, charFun_apply,
    integral_map (by fun_prop) (by fun_prop), ← integral_mul_const]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
    simp only [inner_add_left, Complex.ofReal_add, add_mul, Complex.exp_add])

/-- Associativity of convolution on finite Borel measures on `E`. -/
theorem conv_assoc_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ₁ μ₂ μ₃ : Measure E) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure μ₃] :
    (μ₁ ∗ μ₂) ∗ μ₃ = μ₁ ∗ (μ₂ ∗ μ₃) := by
  apply Measure.ext_of_charFun; ext y
  rw [charFun_conv, charFun_conv, charFun_conv, charFun_conv, mul_assoc]

/-- Every Gaussian measure `μ` on `E` decomposes as `μ = γ ∗ Measure.dirac x₀` for a symmetric
Gaussian measure `γ` and mean vector `x₀`. -/
theorem exists_symmGaussian_conv_dirac_of_isGaussian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsGaussian μ] :
    ∃ (γ : Measure E) (x₀ : E), IsGaussian γ ∧ γ.map (-id) = γ ∧ μ = γ ∗ Measure.dirac x₀ := by
  let x₀ : E := ∫ x, x ∂μ
  let γ : Measure E := μ.map (fun x ↦ x - x₀)
  have hμ_eq : μ = γ ∗ Measure.dirac x₀ := by
    rw [conv_dirac_eq_map_add, Measure.map_map (by fun_prop) (by fun_prop)]
    have hid : ((fun x : E ↦ x + x₀) ∘ (fun x : E ↦ x - x₀)) = id :=
      funext fun _ ↦ sub_add_cancel _ _
    rw [hid, Measure.map_id]
  have hγ_mean : ∀ t : E, ∫ x, ⟪t, x⟫ ∂γ = 0 := fun t ↦ by
    dsimp [γ]; rw [integral_map (by fun_prop) (by fun_prop)]
    let b := stdOrthonormalBasis ℝ E
    have hint : Integrable (fun x : E ↦ x) μ := by
      have hrepr : (fun x : E ↦ x) = fun x ↦ ∑ i, ⟪b i, x⟫ • b i := by
        ext x; simp_rw [← b.repr_apply_apply x]; exact (b.sum_repr x).symm
      rw [hrepr]
      refine Finset.univ.induction_on (integrable_zero E E μ) fun i s hi ih ↦ ?_
      simp_rw [Finset.sum_insert hi]
      exact ((IsGaussian.integrable_dual μ
        (InnerProductSpace.toDual ℝ E (b i))).smul_const _).add ih
    have hsub : (fun x : E ↦ ⟪t, x - x₀⟫) =
        (fun x : E ↦ (InnerProductSpace.toDual ℝ E t) x - ⟪t, x₀⟫) :=
      funext fun x ↦ inner_sub_right t x x₀
    rw [hsub, integral_sub (IsGaussian.integrable_dual μ _) (integrable_const _),
      integral_const, probReal_univ, one_smul,
      (InnerProductSpace.toDual ℝ E t).integral_comp_comm hint,
      InnerProductSpace.toDual_apply_apply, sub_self]
  have hγ_symm : γ.map (-id) = γ := by
    apply Measure.ext_of_charFun; ext t
    have hneg_map : charFun (γ.map (-id)) t = charFun γ (-t) := by
      rw [charFun_apply, integral_map (by fun_prop) (by fun_prop), charFun_apply]
      congr with x; simp [inner_neg_left, inner_neg_right]
    rw [hneg_map, IsGaussian.charFun_eq (-t), IsGaussian.charFun_eq t,
      integral_complex_ofReal, integral_complex_ofReal, hγ_mean (-t), hγ_mean t]
    have hfn : (fun x : E ↦ ⟪-t, x⟫) = -(fun x : E ↦ ⟪t, x⟫) := funext fun x ↦ inner_neg_left t x
    rw [hfn, variance_neg]
  exact ⟨γ, x₀, inferInstance, hγ_symm, hμ_eq⟩

/-- **Case 2 covariance operator equation (`main.tex:513-525`).** Symmetric Gaussian solutions
`γ₁, γ₂` to Heyde's equation have covariance operators `A₁, A₂` satisfying
`⟪A₁ u, v⟫ + ⟪A₂ u, LinearMap.adjoint α v⟫ = 0` for all `u, v : E`. -/
theorem heyde_symmetricGaussian_operator_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (α : E →ₗ[ℝ] E) {γ₁ γ₂ : Measure E}
    [IsGaussian γ₁] [IsGaussian γ₂] (hsymm₁ : γ₁.map (-id) = γ₁) (hsymm₂ : γ₂.map (-id) = γ₂)
    (hheyde : SatisfiesHeydeEq α γ₁ γ₂) :
    ∃ A₁ A₂ : E →ₗ[ℝ] E,
      A₁.IsSymmetric ∧ (∀ y : E, 0 ≤ ⟪A₁ y, y⟫) ∧
      (∀ y : E, charFun γ₁ y = Complex.exp (-⟪A₁ y, y⟫)) ∧
      A₂.IsSymmetric ∧ (∀ y : E, 0 ≤ ⟪A₂ y, y⟫) ∧
      (∀ y : E, charFun γ₂ y = Complex.exp (-⟪A₂ y, y⟫)) ∧
      ∀ u v : E, ⟪A₁ u, v⟫ + ⟪A₂ u, LinearMap.adjoint α v⟫ = 0 := by
  obtain ⟨A₁, hA₁_symm, hA₁_pos, hcf₁⟩ :=
    ProbabilityTheory.isGaussian_charFun_exp_neg_inner_self γ₁ hsymm₁
  obtain ⟨A₂, hA₂_symm, hA₂_pos, hcf₂⟩ :=
    ProbabilityTheory.isGaussian_charFun_exp_neg_inner_self γ₂ hsymm₂
  refine ⟨A₁, A₂, hA₁_symm, hA₁_pos, hcf₁, hA₂_symm, hA₂_pos, hcf₂, fun u v ↦ ?_⟩
  have heq := hheyde u v
  rw [hcf₁ (u + v), hcf₂ (u + LinearMap.adjoint α v), hcf₁ (u - v),
    hcf₂ (u - LinearMap.adjoint α v), ← Complex.exp_add, ← Complex.exp_add] at heq
  have hnorm := congrArg (fun z : ℂ ↦ ‖z‖) heq
  rw [Complex.norm_exp, Complex.norm_exp, Real.exp_eq_exp] at hnorm
  simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re] at hnorm
  have hpol : ∀ (A : E →ₗ[ℝ] E), A.IsSymmetric → ∀ x y : E,
      ⟪A (x + y), x + y⟫ - ⟪A (x - y), x - y⟫ = 4 * ⟪A x, y⟫ := fun A hAs x y ↦ by
    have hsym : ⟪A y, x⟫ = ⟪A x, y⟫ := by rw [hAs y x, real_inner_comm]
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
    linarith
  have h1 := hpol A₁ hA₁_symm u v; have h2 := hpol A₂ hA₂_symm u (LinearMap.adjoint α v); linarith

/-- Sylvester determinant and diagonal nonnegativity bounds for a symmetric positive-semidefinite
linear operator on `EuclideanSpace ℝ (Fin 2)`. -/
theorem psd_two_bounds (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hAsymm : A.IsSymmetric) (hApos : ∀ y, 0 ≤ ⟪A y, y⟫) :
    0 ≤ ⟪A basisE₀, basisE₀⟫ ∧ 0 ≤ ⟪A basisE₁, basisE₁⟫ ∧
      ⟪A basisE₁, basisE₀⟫ ^ 2 ≤ ⟪A basisE₀, basisE₀⟫ * ⟪A basisE₁, basisE₁⟫ := by
  let a : ℝ := ⟪A basisE₀, basisE₀⟫; let b : ℝ := ⟪A basisE₁, basisE₀⟫
  let c : ℝ := ⟪A basisE₁, basisE₁⟫
  have hsym : ⟪A basisE₀, basisE₁⟫ = b := by dsimp [b]; rw [hAsymm basisE₀ basisE₁, real_inner_comm]
  have hquad : ∀ s t : ℝ, 0 ≤ a * s ^ 2 + 2 * b * s * t + c * t ^ 2 := fun s t ↦ by
    have h0 := hApos (s • basisE₀ + t • basisE₁)
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hsym] at h0
    change 0 ≤ s * (s * a) + s * (t * b) + (t * (s * b) + t * (t * c)) at h0; linarith
  refine ⟨hApos basisE₀, hApos basisE₁, ?_⟩
  rcases eq_or_lt_of_le (hApos basisE₀) with ha0 | ha_pos
  · have ha0' : a = 0 := ha0.symm
    have hb0 : b = 0 := by
      by_contra hbne; have h1 := hquad (-(c + 1) / (2 * b)) 1
      have h2 : a * (-(c + 1) / (2 * b)) ^ 2 = 0 := by rw [ha0']; ring
      have h3 : 2 * b * (-(c + 1) / (2 * b)) * 1 = -(c + 1) := by field_simp [hbne]
      linarith
    change b ^ 2 ≤ a * c; rw [hb0, ha0']; norm_num
  · have h1 := hquad (-b) a
    have h2 : a * (-b) ^ 2 + 2 * b * (-b) * a + c * a ^ 2 = a * (a * c - b ^ 2) := by ring
    rw [h2] at h1; have := nonneg_of_mul_nonneg_right h1 ha_pos; change b ^ 2 ≤ a * c; linarith

/-- A symmetric Gaussian on `EuclideanSpace ℝ (Fin 2)` with vanishing diagonal covariance entries
equals `Measure.dirac 0`. -/
theorem dirac_zero_of_psd_diag_zero
    (γ : Measure (EuclideanSpace ℝ (Fin 2))) [IsGaussian γ]
    (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hAsymm : A.IsSymmetric) (hApos : ∀ y, 0 ≤ ⟪A y, y⟫)
    (hcf : ∀ y, charFun γ y = Complex.exp (-⟪A y, y⟫))
    (ha0 : ⟪A basisE₀, basisE₀⟫ = 0) (hc0 : ⟪A basisE₁, basisE₁⟫ = 0) :
    γ = Measure.dirac 0 := by
  obtain ⟨_, _, hb_le⟩ := psd_two_bounds A hAsymm hApos; rw [ha0, hc0, mul_zero] at hb_le
  have hb0 : ⟪A basisE₁, basisE₀⟫ = 0 := sq_eq_zero_iff.mp (le_antisymm hb_le (sq_nonneg _))
  have hsym : ⟪A basisE₀, basisE₁⟫ = 0 := by rw [hAsymm basisE₀ basisE₁, real_inner_comm, hb0]
  apply Measure.ext_of_charFun; ext y; rw [hcf y, charFun_dirac]
  have hy : y = y 0 • basisE₀ + y 1 • basisE₁ := by rw [← vec₂_eq_smul_add_smul, ← eq_vec₂]
  have hAy : ⟪A y, y⟫ = 0 := by
    rw [hy]; simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, ha0, hb0, hc0, hsym]; ring
  simp [hAy]

/-- Vanishing of `⟪A basisE₁, basisE₁⟫` forces a symmetric Gaussian to be supported in
`axisZeroSubmodule`. -/
theorem compl_axisZero_eq_zero_of_psd_c_zero
    (γ : Measure (EuclideanSpace ℝ (Fin 2))) [IsGaussian γ]
    (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hAsymm : A.IsSymmetric) (hApos : ∀ y, 0 ≤ ⟪A y, y⟫)
    (hcf : ∀ y, charFun γ y = Complex.exp (-⟪A y, y⟫))
    (hc0 : ⟪A basisE₁, basisE₁⟫ = 0) :
    γ (axisZeroSubmodule : Set (EuclideanSpace ℝ (Fin 2)))ᶜ = 0 := by
  rw [ProbabilityTheory.isGaussian_measure_compl_submodule_eq_zero_iff γ A hAsymm hApos hcf]
  obtain ⟨_, _, hb_le⟩ := psd_two_bounds A hAsymm hApos; rw [hc0, mul_zero] at hb_le
  have hb0 : ⟪A basisE₁, basisE₀⟫ = 0 := sq_eq_zero_iff.mp (le_antisymm hb_le (sq_nonneg _))
  have hAe₁ : A basisE₁ = 0 := ext_fin2
    (by simpa [inner_vec₂, basisE₀, vec₂] using hb0)
    (by simpa [inner_vec₂, basisE₁, vec₂] using hc0)
  intro y hy; rw [Submodule.mem_orthogonal] at hy
  have hy0 : y 0 = 0 := by
    simpa [inner_vec₂, basisE₀, vec₂] using hy basisE₀ (by simp [basisE₀, vec₂])
  have hy_eq : y = y 1 • basisE₁ :=
    ext_fin2 (by simp [basisE₁, vec₂, hy0]) (by simp [basisE₁, vec₂])
  rw [hy_eq, map_smul, hAe₁, smul_zero]

/-- Vanishing of `⟪A basisE₀, basisE₀⟫` forces a symmetric Gaussian to be supported in
`axisOneSubmodule`. -/
theorem compl_axisOne_eq_zero_of_psd_a_zero
    (γ : Measure (EuclideanSpace ℝ (Fin 2))) [IsGaussian γ]
    (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hAsymm : A.IsSymmetric) (hApos : ∀ y, 0 ≤ ⟪A y, y⟫)
    (hcf : ∀ y, charFun γ y = Complex.exp (-⟪A y, y⟫))
    (ha0 : ⟪A basisE₀, basisE₀⟫ = 0) :
    γ (axisOneSubmodule : Set (EuclideanSpace ℝ (Fin 2)))ᶜ = 0 := by
  rw [ProbabilityTheory.isGaussian_measure_compl_submodule_eq_zero_iff γ A hAsymm hApos hcf]
  obtain ⟨_, _, hb_le⟩ := psd_two_bounds A hAsymm hApos; rw [ha0, zero_mul] at hb_le
  have hb0 : ⟪A basisE₁, basisE₀⟫ = 0 := sq_eq_zero_iff.mp (le_antisymm hb_le (sq_nonneg _))
  have hsym : ⟪A basisE₀, basisE₁⟫ = 0 := by rw [hAsymm basisE₀ basisE₁, real_inner_comm, hb0]
  have hAe₀ : A basisE₀ = 0 := ext_fin2
    (by simpa [inner_vec₂, basisE₀, vec₂] using ha0)
    (by simpa [inner_vec₂, basisE₁, vec₂] using hsym)
  intro y hy; rw [Submodule.mem_orthogonal] at hy
  have hy1 : y 1 = 0 := by
    simpa [inner_vec₂, basisE₁, vec₂] using hy basisE₁ (by simp [basisE₁, vec₂])
  have hy_eq : y = y 0 • basisE₀ :=
    ext_fin2 (by simp [basisE₀, vec₂]) (by simp [basisE₀, vec₂, hy1])
  rw [hy_eq, map_smul, hAe₀, smul_zero]

/-- Strict positivity of the `2 × 2` covariance determinant implies full support (`γ Wᶜ ≠ 0` for
every proper linear subspace `W < ⊤`). -/
theorem fullSupport_of_psd_det_pos
    (γ : Measure (EuclideanSpace ℝ (Fin 2))) [IsGaussian γ]
    (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hAsymm : A.IsSymmetric) (hApos : ∀ y, 0 ≤ ⟪A y, y⟫)
    (hcf : ∀ y, charFun γ y = Complex.exp (-⟪A y, y⟫))
    (hdet : 0 < ⟪A basisE₀, basisE₀⟫ * ⟪A basisE₁, basisE₁⟫ - ⟪A basisE₁, basisE₀⟫ ^ 2)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) (hW : W < ⊤) :
    γ (W : Set (EuclideanSpace ℝ (Fin 2)))ᶜ ≠ 0 := by
  intro hsupp
  rw [ProbabilityTheory.isGaussian_measure_compl_submodule_eq_zero_iff γ A hAsymm hApos hcf]
    at hsupp
  have horth := orthogonal_ne_bot_of_lt_top W hW; rw [Submodule.ne_bot_iff] at horth
  obtain ⟨y, hyW, hy_ne⟩ := horth; have hAy : A y = 0 := hsupp y hyW
  have hsym : ⟪A basisE₀, basisE₁⟫ = ⟪A basisE₁, basisE₀⟫ := by
    rw [hAsymm basisE₀ basisE₁, real_inner_comm]
  have hy_expand : y = y 0 • basisE₀ + y 1 • basisE₁ := by rw [← vec₂_eq_smul_add_smul, ← eq_vec₂]
  have heq0 : ⟪A basisE₀, basisE₀⟫ * y 0 + ⟪A basisE₁, basisE₀⟫ * y 1 = 0 := by
    have h0 := congrArg (fun z ↦ ⟪z, basisE₀⟫) hAy; rw [hy_expand] at h0
    simp only [map_add, map_smul, inner_add_left, real_inner_smul_left, inner_zero_left] at h0
    linarith
  have heq1 : ⟪A basisE₁, basisE₀⟫ * y 0 + ⟪A basisE₁, basisE₁⟫ * y 1 = 0 := by
    have h1 := congrArg (fun z ↦ ⟪z, basisE₁⟫) hAy; rw [hy_expand] at h1
    simp only [map_add, map_smul, inner_add_left, real_inner_smul_left, inner_zero_left,
      hsym] at h1
    linarith
  have hdet_y0 :
      (⟪A basisE₀, basisE₀⟫ * ⟪A basisE₁, basisE₁⟫ - ⟪A basisE₁, basisE₀⟫ ^ 2) * y 0 = 0 := by
    linear_combination ⟪A basisE₁, basisE₁⟫ * heq0 - ⟪A basisE₁, basisE₀⟫ * heq1
  have hy0 : y 0 = 0 := (mul_eq_zero.mp hdet_y0).resolve_left hdet.ne'
  have hdet_y1 :
      (⟪A basisE₀, basisE₀⟫ * ⟪A basisE₁, basisE₁⟫ - ⟪A basisE₁, basisE₀⟫ ^ 2) * y 1 = 0 := by
    linear_combination ⟪A basisE₀, basisE₀⟫ * heq1 - ⟪A basisE₁, basisE₀⟫ * heq0
  have hy1 : y 1 = 0 := (mul_eq_zero.mp hdet_y1).resolve_left hdet.ne'
  exact hy_ne (ext_fin2 hy0 hy1)

/-- A non-zero symmetric `2 × 2` operator of zero determinant has a `1`-dimensional orthogonal
kernel `(LinearMap.ker A)ᗮ`. -/
theorem finrank_orthogonal_ker_eq_one_of_psd_rank_one
    (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hAsymm : A.IsSymmetric)
    (hne : ⟪A basisE₀, basisE₀⟫ ≠ 0 ∨ ⟪A basisE₁, basisE₁⟫ ≠ 0)
    (hdet0 : ⟪A basisE₀, basisE₀⟫ * ⟪A basisE₁, basisE₁⟫ - ⟪A basisE₁, basisE₀⟫ ^ 2 = 0) :
    Module.finrank ℝ (LinearMap.ker A)ᗮ = 1 := by
  have hsym : ⟪A basisE₀, basisE₁⟫ = ⟪A basisE₁, basisE₀⟫ := by
    rw [hAsymm basisE₀ basisE₁, real_inner_comm]
  have hker_ne_top : LinearMap.ker A ≠ ⊤ := by
    intro htop; rcases hne with ha | hc
    · have h0 : A basisE₀ = 0 := LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top); simp [h0] at ha
    · have h0 : A basisE₁ = 0 := LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top); simp [h0] at hc
  have hker_ne_bot : LinearMap.ker A ≠ ⊥ := by
    rw [Submodule.ne_bot_iff]; rcases hne with ha | hc
    · refine ⟨(-⟪A basisE₁, basisE₀⟫) • basisE₀ + ⟪A basisE₀, basisE₀⟫ • basisE₁, ?_, fun h0 ↦ ?_⟩
      · rw [LinearMap.mem_ker]; refine ext_fin2 ?_ ?_
        · have h0 : ⟪A ((-⟪A basisE₁, basisE₀⟫) • basisE₀ + ⟪A basisE₀, basisE₀⟫ • basisE₁),
              basisE₀⟫ = 0 := by
            simp only [map_add, map_smul, inner_add_left, real_inner_smul_left]; ring
          simpa [inner_vec₂, basisE₀, vec₂] using h0
        · have h1 : ⟪A ((-⟪A basisE₁, basisE₀⟫) • basisE₀ + ⟪A basisE₀, basisE₀⟫ • basisE₁),
              basisE₁⟫ = 0 := by
            simp only [map_add, map_smul, inner_add_left, real_inner_smul_left, hsym]; linarith
          simpa [inner_vec₂, basisE₁, vec₂] using h1
      · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
        have h1' : -⟪A basisE₀, basisE₀⟫ = 0 := by simpa [basisE₀, basisE₁, vec₂] using h1
        exact ha (neg_eq_zero.mp h1')
    · refine ⟨⟪A basisE₁, basisE₁⟫ • basisE₀ + (-⟪A basisE₁, basisE₀⟫) • basisE₁, ?_, fun h0 ↦ ?_⟩
      · rw [LinearMap.mem_ker]; refine ext_fin2 ?_ ?_
        · have h0 : ⟪A (⟪A basisE₁, basisE₁⟫ • basisE₀ + (-⟪A basisE₁, basisE₀⟫) • basisE₁),
              basisE₀⟫ = 0 := by
            simp only [map_add, map_smul, inner_add_left, real_inner_smul_left]; linarith
          simpa [inner_vec₂, basisE₀, vec₂] using h0
        · have h1 : ⟪A (⟪A basisE₁, basisE₁⟫ • basisE₀ + (-⟪A basisE₁, basisE₀⟫) • basisE₁),
              basisE₁⟫ = 0 := by
            simp only [map_add, map_smul, inner_add_left, real_inner_smul_left, hsym]; ring
          simpa [inner_vec₂, basisE₁, vec₂] using h1
      · have h0' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
        have h0'' : -⟪A basisE₁, basisE₁⟫ = 0 := by simpa [basisE₀, basisE₁, vec₂] using h0'
        exact hc (neg_eq_zero.mp h0'')
  have hfin_tot : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have hfin_le : Module.finrank ℝ (LinearMap.ker A) ≤ 2 := by
    simpa [hfin_tot] using Submodule.finrank_le (LinearMap.ker A)
  have hfin_ne2 : Module.finrank ℝ (LinearMap.ker A) ≠ 2 := fun h2 ↦
    hker_ne_top (Submodule.eq_top_of_finrank_eq (h2.trans hfin_tot.symm))
  have hfin_pos : 0 < Module.finrank ℝ (LinearMap.ker A) := by
    rw [Submodule.ne_bot_iff] at hker_ne_bot; obtain ⟨v, hv, hv_ne⟩ := hker_ne_bot
    exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v, hv⟩, Subtype.coe_ne_coe.mp hv_ne⟩
  have hfin_ker : Module.finrank ℝ (LinearMap.ker A) = 1 := by omega
  have hsum := Submodule.finrank_add_finrank_orthogonal (LinearMap.ker A); omega

end SymmetricGaussianMatrixAnalysis

end Papers.arxiv_2307_01132
