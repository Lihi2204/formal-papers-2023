module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Reichle, Jeremias Arf, Bernd
   Simeon, Sven Klinkel, "Smooth multi-patch scaled boundary isogeometric analysis for
   Kirchhoff-Love shells", arXiv:2304.05857 (v1), https://arxiv.org/abs/2304.05857. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Linear Kirchhoff-Love Shell Formulation

Formalizes the linear Kirchhoff-Love shell geometry, linearized kinematics, plane-stress
isotropic Hooke elasticity tensor, stress resultants, and discrete weak variational
formulation on a smooth surface $\mathbf{a} : \mathbb{R}^2 \to \mathbb{R}^3$, proved under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2304.05857».cross3`, `norm_cross3_sq`, `cross3_leibniz`: 3D Euclidean cross
  product bridge with Lagrange's identity and derivation law.
- `Papers.«arxiv-2304.05857».partialCoord`, `partialCoord2`, `surfaceNormal`, `surfaceJacobian`,
  `unitNormal`, `shellConfig`, `covariantMetric`, `contravariantMetric`, `contravariantBasis`:
  mid-surface geometry, metric positivity (`covariantMetric_posDef`,
  `contravariantMetric_posDef`), determinant identity, and basis duality.
- `Papers.«arxiv-2304.05857».membraneStrain`, `bendingStrain`, `linearizedGreenLagrange`,
  `hasDerivAt_neg_secondFundamentalForm`, `hasDerivAt_neg_secondFundamentalForm_surface`,
  `rigidBody_membraneStrain_eq_zero`, `rigidBody_bendingStrain_eq_zero`: linearized kinematics,
  exact first variation of the negative second fundamental form, and rigid-body invariance.
- `Papers.«arxiv-2304.05857».erratum_line152_unitNormal_norm_counterexample`: smooth regular
  paraboloid witness for the line-152 $\bar{J}$ definition discrepancy.
- `Papers.«arxiv-2304.05857».hookeTensor`, `hookeTensor_posDef`, `membraneForce`,
  `bendingMoment`, `shellBilinearForm`, `shellBilinearForm_symm`, `shellBilinearForm_nonneg`,
  `shellBodyForceForm`, `shellLinearForm`, `IsDiscreteKLSolution`,
  `isDiscreteKLSolution_rigidBody_compat`: constitutive law and weak variational problem.

## Source correspondence

Formalizes Section 2 (`\label{Kirchhoff}`, `Manuscript.tex` lines 143–213) of
`arXiv:2304.05857v1`: shell configuration and normal frame (L145–152), covariant and
contravariant metrics and dual basis (L153–158), discrete weak form
(`\label{eq:variational_form_0}`, `\label{eq:variational_form}`, L164–179), linearized
strains (L180–193), and stress resultants and Hooke elasticity tensor (L194–212).
-/

@[expose] public section

namespace Papers.arxiv_2304_05857

open Matrix MeasureTheory

/-! ### 1. 3D Euclidean Cross Product Bridge -/

section Cross3

variable (u v w : EuclideanSpace ℝ (Fin 3))

/-- Euclidean cross product on `EuclideanSpace ℝ (Fin 3)` induced by `crossProduct`. -/
def cross3 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (crossProduct u.ofLp v.ofLp)

@[simp]
theorem cross3_ofLp : (cross3 u v).ofLp = crossProduct u.ofLp v.ofLp := rfl

private lemma inner_eq_dotProduct3 : inner ℝ u v = u.ofLp ⬝ᵥ v.ofLp := by
  rw [PiLp.inner_apply, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
  simp [RCLike.inner_apply, mul_comm]

/-- Antisymmetry of the 3D Euclidean cross product. -/
theorem cross3_swap : cross3 u v = -cross3 v u :=
  WithLp.ofLp_injective 2 (cross_anticomm v.ofLp u.ofLp).symm

@[simp]
theorem cross3_self : cross3 u u = 0 :=
  WithLp.ofLp_injective 2 (cross_self u.ofLp)

@[simp]
theorem cross3_zero_left : cross3 0 v = 0 :=
  WithLp.ofLp_injective 2 (by simp [cross3])

@[simp]
theorem cross3_zero_right : cross3 u 0 = 0 :=
  WithLp.ofLp_injective 2 (by simp [cross3])

/-- Additivity of `cross3` in the left argument. -/
theorem cross3_add_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 3)) :
    cross3 (u₁ + u₂) v = cross3 u₁ v + cross3 u₂ v :=
  WithLp.ofLp_injective 2 (by simp [cross3, map_add])

/-- Additivity of `cross3` in the right argument. -/
theorem cross3_add_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (v₁ + v₂) = cross3 u v₁ + cross3 u v₂ :=
  WithLp.ofLp_injective 2 (by simp [cross3, map_add])

/-- Scalar homogeneity of `cross3` in the left argument. -/
theorem cross3_smul_left (c : ℝ) : cross3 (c • u) v = c • cross3 u v :=
  WithLp.ofLp_injective 2 (by simp [cross3, map_smul])

/-- Scalar homogeneity of `cross3` in the right argument. -/
theorem cross3_smul_right (c : ℝ) : cross3 u (c • v) = c • cross3 u v :=
  WithLp.ofLp_injective 2 (by simp [cross3, map_smul])

/-- Cyclic invariance of the scalar triple product (`u · (v × w) = w · (u × v)`). -/
theorem inner_cross3_cycle : inner ℝ u (cross3 v w) = inner ℝ w (cross3 u v) := by
  simp only [inner_eq_dotProduct3, cross3_ofLp]
  rw [triple_product_permutation, triple_product_permutation]

/-- Cyclic invariance of the scalar triple product (`u · (v × w) = v · (w × u)`). -/
theorem inner_cross3_cycle' : inner ℝ u (cross3 v w) = inner ℝ v (cross3 w u) := by
  simp only [inner_eq_dotProduct3, cross3_ofLp]
  exact triple_product_permutation u.ofLp v.ofLp w.ofLp

@[simp]
theorem inner_self_cross3 : inner ℝ u (cross3 u v) = 0 := by
  simp only [inner_eq_dotProduct3, cross3_ofLp]
  exact dot_self_cross u.ofLp v.ofLp

@[simp]
theorem inner_cross3_self : inner ℝ v (cross3 u v) = 0 := by
  simp only [inner_eq_dotProduct3, cross3_ofLp]
  exact dot_cross_self u.ofLp v.ofLp

/-- Derivation (Leibniz/Jacobi) identity for `cross3`. -/
theorem cross3_leibniz (ω : EuclideanSpace ℝ (Fin 3)) :
    cross3 (cross3 ω u) v + cross3 u (cross3 ω v) = cross3 ω (cross3 u v) :=
  WithLp.ofLp_injective 2 (leibniz_cross ω.ofLp u.ofLp v.ofLp).symm

/-- Lagrange's identity `‖u × v‖² = ‖u‖² ‖v‖² - (u · v)²`. -/
theorem norm_cross3_sq : ‖cross3 u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - (inner ℝ u v) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq (cross3 u v), ← real_inner_self_eq_norm_sq u,
    ← real_inner_self_eq_norm_sq v]
  simp only [inner_eq_dotProduct3, cross3_ofLp]
  rw [cross_dot_cross, dotProduct_comm v.ofLp u.ofLp, sq]

private noncomputable def cross3LeftCLM (ω : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := cross3 ω
      map_add' := cross3_add_right ω
      map_smul' := fun c v ↦ cross3_smul_right ω v c }

end Cross3

/-! ### 2. Mid-Surface Differential Geometry and Metric Tensors -/

section SurfaceGeometry

variable (a : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
  (θ : EuclideanSpace ℝ (Fin 2))

/-- First partial derivative of a surface field with respect to parametric coordinate `α`. -/
noncomputable def partialCoord (α : Fin 2)
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  fderiv ℝ f θ (EuclideanSpace.single α 1)

/-- Second partial derivative `∂_β (∂_α f)` of a surface field. -/
noncomputable def partialCoord2 (α β : Fin 2)
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  partialCoord β (partialCoord α f) θ

/-- Unnormalized surface normal vector `a₁ × a₂` of a mid-surface parametrization `a`. -/
noncomputable def surfaceNormal : EuclideanSpace ℝ (Fin 3) :=
  cross3 (partialCoord 0 a θ) (partialCoord 1 a θ)

/-- Surface area Jacobian `‖a₁ × a₂‖` of a mid-surface parametrization `a`. -/
noncomputable def surfaceJacobian : ℝ := ‖surfaceNormal a θ‖

/-- The surface Jacobian is everywhere nonnegative. -/
theorem surfaceJacobian_nonneg : 0 ≤ surfaceJacobian a θ := norm_nonneg _

/-- Unit normal director vector `a₃ = (a₁ × a₂) / ‖a₁ × a₂‖` on the mid-surface. -/
noncomputable def unitNormal : EuclideanSpace ℝ (Fin 3) :=
  (surfaceJacobian a θ)⁻¹ • surfaceNormal a θ

/-- At any regular point (`surfaceJacobian a θ ≠ 0`), `unitNormal a θ` has unit norm. -/
theorem norm_unitNormal_eq_one {a : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 2)} (hJ : surfaceJacobian a θ ≠ 0) :
    ‖unitNormal a θ‖ = 1 := by
  rw [unitNormal, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (surfaceJacobian_nonneg a θ))]
  exact inv_mul_cancel₀ hJ

/-- The unit normal vector is orthogonal to both covariant tangent basis vectors. -/
theorem inner_partialCoord_unitNormal (α : Fin 2) :
    inner ℝ (partialCoord α a θ) (unitNormal a θ) = 0 := by
  rw [unitNormal, inner_smul_right, surfaceNormal]
  fin_cases α <;> simp

/-- Three-dimensional initial Kirchhoff-Love shell configuration `a(θ) + θ₃ · a₃(θ)`. -/
noncomputable def shellConfig (θ₃ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  a θ + θ₃ • unitNormal a θ

/-- Covariant first fundamental form (metric tensor) `a_{αβ} = a_α · a_β`. -/
noncomputable def covariantMetric : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun α β ↦ inner ℝ (partialCoord α a θ) (partialCoord β a θ)

@[simp]
theorem covariantMetric_apply (α β : Fin 2) :
    covariantMetric a θ α β = inner ℝ (partialCoord α a θ) (partialCoord β a θ) := rfl

/-- The covariant metric tensor is symmetric. -/
theorem covariantMetric_isSymm : (covariantMetric a θ).IsSymm := by
  ext α β; simp [covariantMetric, real_inner_comm]

/-- The determinant of the covariant metric equals the squared surface Jacobian. -/
theorem covariantMetric_det : (covariantMetric a θ).det = surfaceJacobian a θ ^ 2 := by
  rw [Matrix.det_fin_two, surfaceJacobian, surfaceNormal, norm_cross3_sq]
  simp only [covariantMetric_apply, real_inner_self_eq_norm_sq]
  rw [real_inner_comm (partialCoord 1 a θ) (partialCoord 0 a θ)]
  ring

/-- At any regular point (`0 < surfaceJacobian a θ`), the covariant metric is positive
definite. -/
theorem covariantMetric_posDef {a : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 2)} (hJ : 0 < surfaceJacobian a θ) :
    (covariantMetric a θ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        exact covariantMetric_isSymm a θ) ?_
  intro x hx
  set a₁ := partialCoord 0 a θ; set a₂ := partialCoord 1 a θ
  have hq : star x ⬝ᵥ covariantMetric a θ *ᵥ x = ‖x 0 • a₁ + x 1 • a₂‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, covariantMetric_apply,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    ring
  rw [hq]
  refine sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun hlin ↦ ?_)
  have hcross_ne : cross3 a₁ a₂ ≠ 0 := fun h0 ↦
    hJ.ne' (by simp [surfaceJacobian, surfaceNormal, a₁, a₂, h0])
  have hx0 : x 0 = 0 := by
    have h1 : cross3 (x 0 • a₁ + x 1 • a₂) a₂ = 0 := by rw [hlin, cross3_zero_left]
    rw [cross3_add_left, cross3_smul_left, cross3_smul_left, cross3_self, smul_zero,
      add_zero] at h1
    exact (smul_eq_zero.mp h1).resolve_right hcross_ne
  have hx1 : x 1 = 0 := by
    have h2 : cross3 a₁ (x 0 • a₁ + x 1 • a₂) = 0 := by rw [hlin, cross3_zero_right]
    rw [cross3_add_right, cross3_smul_right, cross3_smul_right, cross3_self, smul_zero,
      zero_add] at h2
    exact (smul_eq_zero.mp h2).resolve_right hcross_ne
  exact hx (funext fun i ↦ by fin_cases i <;> assumption)

/-- Contravariant metric tensor `{a^{αβ}} = {a_{αβ}}⁻¹`. -/
noncomputable def contravariantMetric : Matrix (Fin 2) (Fin 2) ℝ :=
  (covariantMetric a θ)⁻¹

/-- The contravariant metric tensor is symmetric. -/
theorem contravariantMetric_isSymm : (contravariantMetric a θ).IsSymm :=
  (covariantMetric_isSymm a θ).inv

/-- At any regular point (`0 < surfaceJacobian a θ`), the contravariant metric is positive
definite. -/
theorem contravariantMetric_posDef
    {a : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 2)} (hJ : 0 < surfaceJacobian a θ) :
    (contravariantMetric a θ).PosDef :=
  (covariantMetric_posDef hJ).inv

/-- Explicit quadratic-form strict positivity of the contravariant metric tensor. -/
theorem contravariantMetric_quadForm_pos
    {a : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 2)} (hJ : 0 < surfaceJacobian a θ)
    {x : Fin 2 → ℝ} (hx : x ≠ 0) :
    0 < ∑ α : Fin 2, ∑ β : Fin 2, x α * contravariantMetric a θ α β * x β := by
  convert (contravariantMetric_posDef hJ).dotProduct_mulVec_pos hx using 1
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two]
  ring

/-- Contravariant tangent basis vector `a^α = ∑_β a^{αβ} a_β`. -/
noncomputable def contravariantBasis (α : Fin 2) : EuclideanSpace ℝ (Fin 3) :=
  ∑ β : Fin 2, contravariantMetric a θ α β • partialCoord β a θ

/-- Duality relation `a^α · a_β = δ^α_β` between contravariant and covariant surface
tangent bases at any regular point. -/
theorem inner_contravariantBasis_covariant
    {a : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 2)} (hJ : surfaceJacobian a θ ≠ 0) (α β : Fin 2) :
    inner ℝ (contravariantBasis a θ α) (partialCoord β a θ) = if α = β then 1 else 0 := by
  have hdet : IsUnit (covariantMetric a θ).det := by
    rw [covariantMetric_det]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hJ)
  have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M α β)
    (Matrix.nonsing_inv_mul (covariantMetric a θ) hdet)
  simp only [Matrix.mul_apply, Matrix.one_apply, covariantMetric_apply] at hentry
  rw [contravariantBasis, sum_inner]
  simpa [contravariantMetric, inner_smul_left] using hentry

end SurfaceGeometry

/-! ### 3. Linearized Kinematics, First Variation, Rigid-Body Invariance, and Erratum -/

section Kinematics

variable (a v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
  (θ : EuclideanSpace ℝ (Fin 2))

/-- Pointwise linearized membrane strain component `½ (a_β · v_α + a_α · v_β)`. -/
noncomputable def membraneStrainPointwise
    (aα aβ vα vβ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * (inner ℝ aβ vα + inner ℝ aα vβ)

/-- Pointwise linearized bending strain component expressed in terms of surface tangent
vectors, second derivative `a_{α,β}`, and displacement derivatives. -/
noncomputable def bendingStrainPointwise
    (a₁ a₂ aαβ v₁ v₂ vαβ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let J := ‖cross3 a₁ a₂‖
  let a₃ := J⁻¹ • cross3 a₁ a₂
  (-inner ℝ a₃ vαβ) +
    (inner ℝ aαβ a₃ / J) *
      (inner ℝ (cross3 a₂ a₃) v₁ - inner ℝ (cross3 a₁ a₃) v₂) +
    (1 / J) *
      (inner ℝ (cross3 aαβ a₂) v₁ - inner ℝ (cross3 aαβ a₁) v₂)

/-- Linearized membrane strain tensor component `ε_{αβ}(v)` on the mid-surface `a`. -/
noncomputable def membraneStrain (α β : Fin 2) : ℝ :=
  membraneStrainPointwise
    (partialCoord α a θ) (partialCoord β a θ)
    (partialCoord α v θ) (partialCoord β v θ)

/-- The linearized membrane strain tensor is symmetric in `(α, β)`. -/
theorem membraneStrain_symm (α β : Fin 2) :
    membraneStrain a v θ α β = membraneStrain a v θ β α := by
  simp only [membraneStrain, membraneStrainPointwise]; ring

/-- Linearized bending strain tensor component `κ_{αβ}(v)` on the mid-surface `a`. -/
noncomputable def bendingStrain (α β : Fin 2) : ℝ :=
  bendingStrainPointwise
    (partialCoord 0 a θ) (partialCoord 1 a θ) (partialCoord2 α β a θ)
    (partialCoord 0 v θ) (partialCoord 1 v θ) (partialCoord2 α β v θ)

/-- Through-thickness linearized Green-Lagrange strain `ε_{αβ} + θ₃ κ_{αβ}`. -/
noncomputable def linearizedGreenLagrange (θ₃ : ℝ) (α β : Fin 2) : ℝ :=
  membraneStrain a v θ α β + θ₃ * bendingStrain a v θ α β

private lemma bendingStrainPointwise_eq_variation
    (a₁ a₂ aαβ v₁ v₂ vαβ : EuclideanSpace ℝ (Fin 3)) :
    let J := ‖cross3 a₁ a₂‖
    let a₃ := J⁻¹ • cross3 a₁ a₂
    let n' := cross3 v₁ a₂ + cross3 a₁ v₂
    bendingStrainPointwise a₁ a₂ aαβ v₁ v₂ vαβ =
      -inner ℝ a₃ vαβ - (1 / J) * inner ℝ aαβ n' +
        (inner ℝ aαβ a₃ / J) * inner ℝ a₃ n' := by
  intro J a₃ n'
  have h1 : inner ℝ a₃ n' =
      inner ℝ (cross3 a₂ a₃) v₁ - inner ℝ (cross3 a₁ a₃) v₂ := by
    rw [inner_add_right, inner_cross3_cycle' a₃ v₁ a₂, real_inner_comm v₁,
      inner_cross3_cycle a₃ a₁ v₂, cross3_swap a₃ a₁, inner_neg_right, real_inner_comm v₂]
    ring
  have h2 : -inner ℝ aαβ n' =
      inner ℝ (cross3 aαβ a₂) v₁ - inner ℝ (cross3 aαβ a₁) v₂ := by
    rw [inner_add_right, cross3_swap v₁ a₂, inner_neg_right, inner_cross3_cycle aαβ a₂ v₁,
      real_inner_comm v₁, inner_cross3_cycle aαβ a₁ v₂, real_inner_comm v₂]
    ring
  dsimp only [bendingStrainPointwise]; rw [h1, ← h2]; ring

/-- Exact first variation of the negative second fundamental form: differentiating
`-⟨a_{α,β} + s v_{α,β}, n(s) / ‖n(s)‖⟩` at `s = 0` yields `bendingStrainPointwise`. -/
theorem hasDerivAt_neg_secondFundamentalForm
    {a₁ a₂ aαβ v₁ v₂ vαβ : EuclideanSpace ℝ (Fin 3)}
    (hJ : ‖cross3 a₁ a₂‖ ≠ 0) :
    HasDerivAt
      (fun s : ℝ ↦
        -inner ℝ (aαβ + s • vαβ)
          ((‖cross3 (a₁ + s • v₁) (a₂ + s • v₂)‖)⁻¹ •
            cross3 (a₁ + s • v₁) (a₂ + s • v₂)))
      (bendingStrainPointwise a₁ a₂ aαβ v₁ v₂ vαβ) 0 := by
  set n₀ := cross3 a₁ a₂
  set n' := cross3 v₁ a₂ + cross3 a₁ v₂
  set J := ‖n₀‖
  have hcross_expand : ∀ s : ℝ,
      cross3 (a₁ + s • v₁) (a₂ + s • v₂) = n₀ + s • n' + (s ^ 2) • cross3 v₁ v₂ := by
    intro s
    rw [cross3_add_left, cross3_add_right, cross3_add_right, cross3_smul_left,
      cross3_smul_right, cross3_smul_left, cross3_smul_right, smul_smul, ← sq, smul_add]
    abel
  have hn : HasDerivAt (fun s : ℝ ↦ cross3 (a₁ + s • v₁) (a₂ + s • v₂)) n' 0 := by
    have h1 := ((hasDerivAt_const (0 : ℝ) n₀).fun_add
      ((hasDerivAt_id (0 : ℝ)).smul_const n')).fun_add
      ((hasDerivAt_pow 2 (0 : ℝ)).smul_const (cross3 v₁ v₂))
    simpa [hcross_expand] using h1
  have hnormSq : HasDerivAt (fun s : ℝ ↦ ‖cross3 (a₁ + s • v₁) (a₂ + s • v₂)‖ ^ 2)
      (2 * inner ℝ n₀ n') 0 := by simpa [n₀] using hn.norm_sq
  have hnorm : HasDerivAt (fun s : ℝ ↦ ‖cross3 (a₁ + s • v₁) (a₂ + s • v₂)‖)
      (inner ℝ n₀ n' / J) 0 := by
    have hsq := hnormSq.sqrt (by simp only [zero_smul, add_zero]; exact pow_ne_zero 2 hJ)
    have hfun : (fun s : ℝ ↦ √(‖cross3 (a₁ + s • v₁) (a₂ + s • v₂)‖ ^ 2)) =
        (fun s : ℝ ↦ ‖cross3 (a₁ + s • v₁) (a₂ + s • v₂)‖) :=
      funext fun s ↦ Real.sqrt_sq (norm_nonneg _)
    rw [hfun] at hsq
    simp only [zero_smul, add_zero, Real.sqrt_sq (norm_nonneg _)] at hsq
    convert hsq using 1
    dsimp only [J, n₀]; field_simp [hJ]
  have hinv := hnorm.inv (by simp only [zero_smul, add_zero]; exact hJ)
  have ha3 := hinv.fun_smul hn
  have hcurve := (hasDerivAt_const (0 : ℝ) aαβ).fun_add
    ((hasDerivAt_id' (0 : ℝ)).smul_const vαβ)
  have hdot : HasDerivAt
      (fun s : ℝ ↦
        -inner ℝ (aαβ + s • vαβ)
          ((‖cross3 (a₁ + s • v₁) (a₂ + s • v₂)‖)⁻¹ •
            cross3 (a₁ + s • v₁) (a₂ + s • v₂))) _ 0 :=
    ((HasDerivAt.inner ℝ hcurve ha3).neg).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp only [Pi.neg_apply, Pi.inv_apply])
  convert hdot using 1
  rw [bendingStrainPointwise_eq_variation]
  simp only [n₀, n', J, zero_smul, add_zero, zero_add, one_smul, Pi.inv_apply,
    inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    real_inner_comm vαβ]
  field_simp [hJ]
  ring

private lemma differentiableAt_partialCoord
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f θ) (α : Fin 2) :
    DifferentiableAt ℝ (partialCoord α f) θ := by
  unfold partialCoord
  exact (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace.single α 1)).differentiableAt.comp θ
    ((hf.fderiv_right (by norm_num) : ContDiffAt ℝ 1 (fderiv ℝ f) θ).differentiableAt
      (by decide))

private lemma partialCoord_add_smul {a v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 2)} (ha : DifferentiableAt ℝ a θ)
    (hv : DifferentiableAt ℝ v θ) (s : ℝ) (α : Fin 2) :
    partialCoord α (fun θ' ↦ a θ' + s • v θ') θ =
      partialCoord α a θ + s • partialCoord α v θ := by
  have hfd := ha.hasFDerivAt.fun_add (hv.hasFDerivAt.const_smul s)
  have hfn : (fun i ↦ a i + (s • v) i) = (fun θ' ↦ a θ' + s • v θ') :=
    funext fun _ ↦ by simp [Pi.smul_apply]
  rw [hfn] at hfd
  simp [partialCoord, hfd.fderiv]

private lemma partialCoord2_add_smul {a v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 2)} (ha : ContDiffAt ℝ 2 a θ)
    (hv : ContDiffAt ℝ 2 v θ) (s : ℝ) (α β : Fin 2) :
    partialCoord2 α β (fun θ' ↦ a θ' + s • v θ') θ =
      partialCoord2 α β a θ + s • partialCoord2 α β v θ := by
  have heq : partialCoord α (fun θ' ↦ a θ' + s • v θ') =ᶠ[nhds θ]
      fun θ' ↦ partialCoord α a θ' + s • partialCoord α v θ' :=
    ((ha.eventually (by decide)).and (hv.eventually (by decide))).mono fun θ' ⟨ha', hv'⟩ ↦
      partialCoord_add_smul (ha'.differentiableAt (by decide))
        (hv'.differentiableAt (by decide)) s α
  rw [partialCoord2, partialCoord, heq.fderiv_eq]
  exact partialCoord_add_smul (differentiableAt_partialCoord ha α)
    (differentiableAt_partialCoord hv α) s β

/-- Smooth surface-level first variation of the negative second fundamental form: for `C²`
mid-surface `a` and displacement `v` at a regular point `θ`, the derivative of
`-⟨(a + s v)_{α,β}, a₃(a + s v)⟩` at `s = 0` equals `bendingStrain a v θ α β`. -/
theorem hasDerivAt_neg_secondFundamentalForm_surface
    {a v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 2)} (ha : ContDiffAt ℝ 2 a θ)
    (hv : ContDiffAt ℝ 2 v θ) (hJ : surfaceJacobian a θ ≠ 0) (α β : Fin 2) :
    HasDerivAt
      (fun s : ℝ ↦
        -inner ℝ (partialCoord2 α β (fun θ' ↦ a θ' + s • v θ') θ)
          (unitNormal (fun θ' ↦ a θ' + s • v θ') θ))
      (bendingStrain a v θ α β) 0 := by
  have hfun : (fun s : ℝ ↦
      -inner ℝ (partialCoord2 α β (fun θ' ↦ a θ' + s • v θ') θ)
        (unitNormal (fun θ' ↦ a θ' + s • v θ') θ)) =
      (fun s : ℝ ↦
        -inner ℝ (partialCoord2 α β a θ + s • partialCoord2 α β v θ)
          ((‖cross3 (partialCoord 0 a θ + s • partialCoord 0 v θ)
              (partialCoord 1 a θ + s • partialCoord 1 v θ)‖)⁻¹ •
            cross3 (partialCoord 0 a θ + s • partialCoord 0 v θ)
              (partialCoord 1 a θ + s • partialCoord 1 v θ))) := by
    ext s
    simp only [unitNormal, surfaceJacobian, surfaceNormal,
      partialCoord_add_smul (ha.differentiableAt (by decide))
        (hv.differentiableAt (by decide)) s,
      partialCoord2_add_smul ha hv s]
  rw [hfun]
  exact hasDerivAt_neg_secondFundamentalForm hJ

private lemma partialCoord_rigidBody {a : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 2)} (ha : DifferentiableAt ℝ a θ)
    (c ω : EuclideanSpace ℝ (Fin 3)) (α : Fin 2) :
    partialCoord α (fun θ' ↦ c + cross3 ω (a θ')) θ =
      cross3 ω (partialCoord α a θ) := by
  have h1 : HasFDerivAt (fun θ' ↦ cross3 ω (a θ'))
      ((cross3LeftCLM ω).comp (fderiv ℝ a θ)) θ :=
    (cross3LeftCLM ω).hasFDerivAt.comp θ ha.hasFDerivAt
  have hcomp : HasFDerivAt (fun θ' ↦ c + cross3 ω (a θ'))
      ((cross3LeftCLM ω).comp (fderiv ℝ a θ)) θ := by
    simpa only [zero_add] using (hasFDerivAt_const c θ).fun_add h1
  simp [partialCoord, hcomp.fderiv, cross3LeftCLM]

private lemma partialCoord2_rigidBody {a : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 2)} (ha : ContDiffAt ℝ 2 a θ)
    (c ω : EuclideanSpace ℝ (Fin 3)) (α β : Fin 2) :
    partialCoord2 α β (fun θ' ↦ c + cross3 ω (a θ')) θ =
      cross3 ω (partialCoord2 α β a θ) := by
  have heq : partialCoord α (fun θ' ↦ c + cross3 ω (a θ')) =ᶠ[nhds θ]
      fun θ' ↦ (0 : EuclideanSpace ℝ (Fin 3)) + cross3 ω (partialCoord α a θ') :=
    (ha.eventually (by decide)).mono fun θ' ha' ↦ by
      simp [partialCoord_rigidBody (ha'.differentiableAt (by decide)) c ω α]
  rw [partialCoord2, partialCoord, heq.fderiv_eq]
  exact partialCoord_rigidBody (differentiableAt_partialCoord ha α) 0 ω β

/-- Linearized membrane strains vanish under any infinitesimal rigid-body displacement
`v(θ) = c + ω × a(θ)`. -/
theorem rigidBody_membraneStrain_eq_zero
    {a : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 2)} (ha : DifferentiableAt ℝ a θ)
    (c ω : EuclideanSpace ℝ (Fin 3)) (α β : Fin 2) :
    membraneStrain a (fun θ' ↦ c + cross3 ω (a θ')) θ α β = 0 := by
  rw [membraneStrain, membraneStrainPointwise,
    partialCoord_rigidBody ha c ω α, partialCoord_rigidBody ha c ω β,
    inner_cross3_cycle' (partialCoord β a θ), inner_cross3_cycle' (partialCoord α a θ),
    cross3_swap (partialCoord β a θ) (partialCoord α a θ), inner_neg_right]
  ring

/-- Linearized bending strains vanish under any infinitesimal rigid-body displacement
`v(θ) = c + ω × a(θ)` at any regular `C²` surface point. -/
theorem rigidBody_bendingStrain_eq_zero
    {a : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {θ : EuclideanSpace ℝ (Fin 2)} (ha : ContDiffAt ℝ 2 a θ)
    (hJ : surfaceJacobian a θ ≠ 0) (c ω : EuclideanSpace ℝ (Fin 3)) (α β : Fin 2) :
    bendingStrain a (fun θ' ↦ c + cross3 ω (a θ')) θ α β = 0 := by
  have ha1 : DifferentiableAt ℝ a θ := ha.differentiableAt (by decide)
  rw [bendingStrain, partialCoord_rigidBody ha1 c ω 0, partialCoord_rigidBody ha1 c ω 1,
    partialCoord2_rigidBody ha c ω α β, bendingStrainPointwise_eq_variation]
  set a₁ := partialCoord 0 a θ; set a₂ := partialCoord 1 a θ
  set aαβ := partialCoord2 α β a θ; set J := ‖cross3 a₁ a₂‖; set a₃ := J⁻¹ • cross3 a₁ a₂
  have hJ' : J ≠ 0 := hJ
  have hleib : cross3 (cross3 ω a₁) a₂ + cross3 a₁ (cross3 ω a₂) = J • cross3 ω a₃ := by
    rw [cross3_leibniz, cross3_smul_right, smul_smul, mul_inv_cancel₀ hJ', one_smul]
  have horth : inner ℝ a₃ (cross3 ω a₃) = 0 := by
    rw [cross3_swap ω a₃, inner_neg_right, inner_self_cross3, neg_zero]
  have hswap : inner ℝ aαβ (cross3 ω a₃) = -inner ℝ a₃ (cross3 ω aαβ) := by
    rw [inner_cross3_cycle', cross3_swap a₃ aαβ, inner_neg_right, inner_cross3_cycle]
  rw [hleib]; simp only [inner_smul_right, horth, hswap]; field_simp [hJ']; ring

/-- Bending strain expression obtained by replacing `‖a₁ × a₂‖` with `‖a₃‖` (the Euclidean
norm of the unit normal vector). -/
noncomputable def bendingStrainLiteralJ (α β : Fin 2) : ℝ :=
  let a₁ := partialCoord 0 a θ; let a₂ := partialCoord 1 a θ; let a₃ := unitNormal a θ
  let aαβ := partialCoord2 α β a θ
  let v₁ := partialCoord 0 v θ; let v₂ := partialCoord 1 v θ
  let vαβ := partialCoord2 α β v θ
  let Jlit := ‖a₃‖
  (-inner ℝ a₃ vαβ) +
    (inner ℝ aαβ a₃ / Jlit) *
      (inner ℝ (cross3 a₂ a₃) v₁ - inner ℝ (cross3 a₁ a₃) v₂) +
    (1 / Jlit) *
      (inner ℝ (cross3 aαβ a₂) v₁ - inner ℝ (cross3 aαβ a₁) v₂)

/-- Smooth, everywhere-regular paraboloid counterexample demonstrating that setting
`J = ‖a₃‖ = 1` in the bending strain formula violates rigid-body invariance, whereas the
true surface Jacobian `J = ‖a₁ × a₂‖` gives exact vanishing. -/
theorem erratum_line152_unitNormal_norm_counterexample :
    ∃ (a v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)),
      ContDiff ℝ 2 a ∧
      (∀ θ, 0 < surfaceJacobian a θ) ∧
      (∃ ω : EuclideanSpace ℝ (Fin 3), v = fun θ ↦ cross3 ω (a θ)) ∧
      bendingStrain a v 0 0 0 = 0 ∧
      bendingStrainLiteralJ a v 0 0 0 ≠ 0 := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let v1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3, 0, 4]
  let v2 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
  let e2 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    p0.smulRight v1 + p1.smulRight v2
  let a : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun θ ↦
    L θ + (p0 θ ^ 2) • e2
  let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun θ ↦ cross3 v2 (a θ)
  have ha_smooth : ContDiff ℝ 2 a :=
    L.contDiff.add ((p0.contDiff.pow 2).smul contDiff_const)
  have hda : ∀ θ, HasFDerivAt a
      (L + (((2 : ℕ) • p0 θ ^ (2 - 1)) • p0).smulRight e2) θ := fun θ ↦
    L.hasFDerivAt.fun_add ((p0.hasFDerivAt.pow 2).smul_const e2)
  have ha1 : ∀ θ, partialCoord 0 a θ = v1 + (2 * p0 θ) • e2 := fun θ ↦ by
    rw [partialCoord, (hda θ).fderiv]
    simp [L, p0, p1]
  have ha2 : ∀ θ, partialCoord 1 a θ = v2 := fun θ ↦ by
    rw [partialCoord, (hda θ).fderiv]
    simp [L, p0, p1]
  have hJ_pos : ∀ θ, 0 < surfaceJacobian a θ := fun θ ↦ by
    rw [surfaceJacobian, surfaceNormal, ha1 θ, ha2 θ]
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h0
    simp [cross3, cross_apply, v1, v2, e2] at h2
  have ha11_0 : partialCoord2 0 0 a 0 = (2 : ℝ) • e2 := by
    have heq : partialCoord 0 a = fun θ ↦ v1 + (2 * p0 θ) • e2 := funext ha1
    have hd : HasFDerivAt (fun θ ↦ v1 + (2 * p0 θ) • e2)
        (0 + ((2 : ℝ) • p0).smulRight e2) 0 :=
      (hasFDerivAt_const v1 0).fun_add ((p0.hasFDerivAt.const_mul 2).smul_const e2)
    rw [partialCoord2, heq, partialCoord, hd.fderiv]
    simp [p0]
  have hv_eq : v = fun θ ↦ (0 : EuclideanSpace ℝ (Fin 3)) + cross3 v2 (a θ) := by
    ext θ i; simp [v]
  have hrb_zero : bendingStrain a v 0 0 0 = 0 := by
    rw [hv_eq]
    exact rigidBody_bendingStrain_eq_zero ha_smooth.contDiffAt (hJ_pos 0).ne' 0 v2 0 0
  refine ⟨a, v, ha_smooth, hJ_pos, ⟨v2, rfl⟩, hrb_zero, ?_⟩
  have ha1_0 : (partialCoord 0 a 0).ofLp = ![3, 0, 4] := by
    ext i; rw [ha1 0]; fin_cases i <;> simp [p0, v1, e2]
  have ha2_0 : (partialCoord 1 a 0).ofLp = ![0, 1, 0] := by
    rw [ha2 0]
  have ha11_0' : (partialCoord2 0 0 a 0).ofLp = ![0, 0, 2] := by
    ext i; rw [ha11_0]; fin_cases i <;> simp [e2]
  have hn0 : (surfaceNormal a 0).ofLp = ![-4, 0, 3] := by
    ext i; rw [surfaceNormal, cross3_ofLp, ha1_0, ha2_0, cross_apply]
    fin_cases i <;> norm_num
  have hJ0 : surfaceJacobian a 0 = 5 := by
    have hsq : surfaceJacobian a 0 ^ 2 = 25 := by
      rw [surfaceJacobian, ← real_inner_self_eq_norm_sq, inner_eq_dotProduct3, hn0,
        dotProduct, Fin.sum_univ_three]
      norm_num
    nlinarith [surfaceJacobian_nonneg a 0]
  have ha3_0 : (unitNormal a 0).ofLp = ![-4 / 5, 0, 3 / 5] := by
    ext i; rw [unitNormal, hJ0, WithLp.ofLp_smul, hn0]; fin_cases i <;> norm_num
  have ha_diff0 : DifferentiableAt ℝ a 0 := ha_smooth.differentiable (by decide) 0
  have hv1_0 : (partialCoord 0 v 0).ofLp = ![4, 0, -3] := by
    have h : partialCoord 0 v 0 = cross3 v2 (partialCoord 0 a 0) := by
      rw [hv_eq]; exact partialCoord_rigidBody ha_diff0 0 v2 0
    ext i; rw [h, cross3_ofLp, ha1_0, cross_apply]; fin_cases i <;> simp [v2]
  have hv2_0 : (partialCoord 1 v 0).ofLp = ![0, 0, 0] := by
    have h : partialCoord 1 v 0 = cross3 v2 (partialCoord 1 a 0) := by
      rw [hv_eq]; exact partialCoord_rigidBody ha_diff0 0 v2 1
    ext i; rw [h, cross3_ofLp, ha2_0, cross_apply]; fin_cases i <;> simp [v2]
  have hv11_0 : (partialCoord2 0 0 v 0).ofLp = ![2, 0, 0] := by
    have h : partialCoord2 0 0 v 0 = cross3 v2 (partialCoord2 0 0 a 0) := by
      rw [hv_eq]; exact partialCoord2_rigidBody ha_smooth.contDiffAt 0 v2 0 0
    ext i; rw [h, cross3_ofLp, ha11_0', cross_apply]; fin_cases i <;> simp [v2]
  have hlit_val : bendingStrainLiteralJ a v 0 0 0 = -32 / 5 := by
    dsimp only [bendingStrainLiteralJ]
    rw [norm_unitNormal_eq_one (hJ_pos 0).ne']
    simp only [inner_eq_dotProduct3, cross3_ofLp, ha1_0, ha2_0, ha11_0', ha3_0, hv1_0, hv2_0,
      hv11_0, cross_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  rw [hlit_val]; norm_num

end Kinematics

/-! ### 4. Constitutive Hooke Tensor, Stress Resultants, and Weak Formulation -/

section ConstitutiveAndWeakForm

/-- Plane-stress isotropic fourth-order Hooke elasticity tensor `D^{αβλμ}` with Young's
modulus `E`, Poisson's ratio `ν`, and contravariant metric tensor `aInv`. -/
noncomputable def hookeTensor (E ν : ℝ) (aInv : Matrix (Fin 2) (Fin 2) ℝ)
    (α β lam μ : Fin 2) : ℝ :=
  (E / (2 * (1 + ν))) *
    (aInv α lam * aInv β μ + aInv α μ * aInv β lam +
      (2 * ν / (1 - ν)) * aInv α β * aInv lam μ)

/-- Minor symmetry of `hookeTensor` in the first pair of indices `(α, β)`. -/
theorem hookeTensor_symm_left {E ν : ℝ} {aInv : Matrix (Fin 2) (Fin 2) ℝ}
    (ha : aInv.IsSymm) (α β lam μ : Fin 2) :
    hookeTensor E ν aInv α β lam μ = hookeTensor E ν aInv β α lam μ := by
  have hαβ : aInv β α = aInv α β := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M α β) ha
  simp only [hookeTensor, hαβ]; ring

/-- Minor symmetry of `hookeTensor` in the second pair of indices `(lam, μ)`. -/
theorem hookeTensor_symm_right {E ν : ℝ} {aInv : Matrix (Fin 2) (Fin 2) ℝ}
    (ha : aInv.IsSymm) (α β lam μ : Fin 2) :
    hookeTensor E ν aInv α β lam μ = hookeTensor E ν aInv α β μ lam := by
  have hlm : aInv μ lam = aInv lam μ :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M lam μ) ha
  simp only [hookeTensor, hlm]; ring

/-- Major symmetry of `hookeTensor` exchanging `(α, β)` and `(lam, μ)`. -/
theorem hookeTensor_major_symm {E ν : ℝ} {aInv : Matrix (Fin 2) (Fin 2) ℝ}
    (ha : aInv.IsSymm) (α β lam μ : Fin 2) :
    hookeTensor E ν aInv α β lam μ = hookeTensor E ν aInv lam μ α β := by
  have h : ∀ i j : Fin 2, aInv j i = aInv i j := fun i j ↦
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M i j) ha
  simp only [hookeTensor, h α lam, h β μ, h α μ, h β lam]; ring

private lemma hookeTensor_cholesky_sos {E ν : ℝ} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.PosDef) (hν1 : -1 < ν) (hν2 : ν < 1) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (hS : S.IsSymm) :
    let p := √(M 0 0); let q := M 1 0 / p; let r := √(M.det / M 0 0)
    let t00 := p ^ 2 * S 0 0 + 2 * p * q * S 0 1 + q ^ 2 * S 1 1
    let t01 := p * r * S 0 1 + q * r * S 1 1
    let t11 := r ^ 2 * S 1 1
    (∑ α : Fin 2, ∑ β : Fin 2, ∑ lam : Fin 2, ∑ μ : Fin 2,
        S α β * hookeTensor E ν M α β lam μ * S lam μ) =
      (E / (1 - ν ^ 2)) *
        ((t00 + ν * t11) ^ 2 + (1 - ν ^ 2) * t11 ^ 2 + 2 * (1 - ν) * t01 ^ 2) := by
  intro p q r t00 t01 t11
  have hM00 : 0 < M 0 0 := hM.diag_pos
  have hp_pos : 0 < p := Real.sqrt_pos.mpr hM00
  have hp2 : p ^ 2 = M 0 0 := Real.sq_sqrt hM00.le
  have hr2 : r ^ 2 = M.det / M 0 0 := Real.sq_sqrt (div_nonneg hM.det_pos.le hM00.le)
  have hMsym : M 0 1 = M 1 0 := by
    simpa using congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 1 0) hM.isHermitian
  have hSsym : S 1 0 = S 0 1 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 1) hS
  have hM10 : M 1 0 = p * q := by dsimp only [q]; field_simp [hp_pos.ne']
  have hM11 : M 1 1 = q ^ 2 + r ^ 2 := by
    rw [hr2, Matrix.det_fin_two, hMsym]; dsimp only [q]; rw [div_pow, hp2]
    field_simp [hM00.ne']; ring
  have h1p : 1 + ν ≠ 0 := by linarith
  have h1m : 1 - ν ≠ 0 := by linarith
  have h1sq : 1 - ν ^ 2 ≠ 0 := by nlinarith
  simp only [Fin.sum_univ_two, hookeTensor, hMsym, hSsym, hM11, hM10, ← hp2]
  dsimp only [t00, t01, t11]; field_simp [h1p, h1m, h1sq]; ring

private lemma hookeTensor_quadForm_symmetrize {E ν : ℝ} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsSymm) (S : Matrix (Fin 2) (Fin 2) ℝ) :
    (∑ α : Fin 2, ∑ β : Fin 2, ∑ lam : Fin 2, ∑ μ : Fin 2,
        S α β * hookeTensor E ν M α β lam μ * S lam μ) =
      ∑ α : Fin 2, ∑ β : Fin 2, ∑ lam : Fin 2, ∑ μ : Fin 2,
        ((1 / 2 : ℝ) • (S + Sᵀ)) α β * hookeTensor E ν M α β lam μ *
          ((1 / 2 : ℝ) • (S + Sᵀ)) lam μ := by
  have hMsym : M 1 0 = M 0 1 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 1) hM
  simp only [Fin.sum_univ_two, hookeTensor, hMsym, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, smul_eq_mul]; ring

/-- Nonnegativity of the Hooke elasticity quadratic form on arbitrary `2 × 2` strain
matrices when `0 < E`, `-1 < ν < 1`, and `aInv` is positive definite. -/
theorem hookeTensor_quadForm_nonneg {E ν : ℝ} {aInv : Matrix (Fin 2) (Fin 2) ℝ}
    (hE : 0 < E) (hν1 : -1 < ν) (hν2 : ν < 1) (ha : aInv.PosDef)
    (S : Matrix (Fin 2) (Fin 2) ℝ) :
    0 ≤ ∑ α : Fin 2, ∑ β : Fin 2, ∑ lam : Fin 2, ∑ μ : Fin 2,
      S α β * hookeTensor E ν aInv α β lam μ * S lam μ := by
  have hMsym : aInv.IsSymm := by
    simpa [Matrix.IsHermitian, Matrix.IsSymm] using ha.isHermitian
  set Ssym : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (S + Sᵀ)
  have hSsym : Ssym.IsSymm := by ext i j; simp [Ssym, add_comm]
  rw [hookeTensor_quadForm_symmetrize hMsym S, hookeTensor_cholesky_sos ha hν1 hν2 Ssym hSsym]
  have h1sq : 0 < 1 - ν ^ 2 := by nlinarith
  exact mul_nonneg (div_nonneg hE.le h1sq.le)
    (add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg h1sq.le (sq_nonneg _)))
      (mul_nonneg (by linarith) (sq_nonneg _)))

/-- Strict positive definiteness of the plane-stress Hooke elasticity tensor on nonzero
symmetric `2 × 2` strain tensors when `0 < E`, `-1 < ν < 1`, and `aInv` is positive
definite. -/
theorem hookeTensor_posDef {E ν : ℝ} {aInv : Matrix (Fin 2) (Fin 2) ℝ}
    (hE : 0 < E) (hν1 : -1 < ν) (hν2 : ν < 1) (ha : aInv.PosDef)
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.IsSymm) (hSne : S ≠ 0) :
    0 < ∑ α : Fin 2, ∑ β : Fin 2, ∑ lam : Fin 2, ∑ μ : Fin 2,
      S α β * hookeTensor E ν aInv α β lam μ * S lam μ := by
  rw [hookeTensor_cholesky_sos ha hν1 hν2 S hS]
  set p := √(aInv 0 0); set q := aInv 1 0 / p; set r := √(aInv.det / aInv 0 0)
  set t00 := p ^ 2 * S 0 0 + 2 * p * q * S 0 1 + q ^ 2 * S 1 1
  set t01 := p * r * S 0 1 + q * r * S 1 1; set t11 := r ^ 2 * S 1 1
  have hp_pos : 0 < p := Real.sqrt_pos.mpr ha.diag_pos
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos ha.det_pos ha.diag_pos)
  have h1sq : 0 < 1 - ν ^ 2 := by nlinarith
  have hnonneg : 0 ≤ (t00 + ν * t11) ^ 2 + (1 - ν ^ 2) * t11 ^ 2 + 2 * (1 - ν) * t01 ^ 2 :=
    add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg h1sq.le (sq_nonneg _)))
      (mul_nonneg (by linarith) (sq_nonneg _))
  refine mul_pos (div_pos hE h1sq) (lt_of_le_of_ne hnonneg fun hzero ↦ ?_)
  have ht11 : t11 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp
    (by nlinarith [sq_nonneg (t00 + ν * t11), sq_nonneg t01] :
      (1 - ν ^ 2) * t11 ^ 2 = 0)).resolve_left h1sq.ne')
  have ht01 : t01 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp
    (by nlinarith [sq_nonneg (t00 + ν * t11), sq_nonneg t11] :
      2 * (1 - ν) * t01 ^ 2 = 0)).resolve_left (by linarith))
  have ht00 : t00 = 0 := by
    have hsum : t00 + ν * t11 = 0 :=
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg t11, sq_nonneg t01])
    simpa [ht11] using hsum
  have hS11 : S 1 1 = 0 := (mul_eq_zero.mp ht11).resolve_left (pow_ne_zero 2 hr_pos.ne')
  have hS01 : S 0 1 = 0 :=
    (mul_eq_zero.mp (by simpa [t01, hS11] using ht01)).resolve_left
      (mul_ne_zero hp_pos.ne' hr_pos.ne')
  have hS10 : S 1 0 = 0 := by
    simpa [hS01] using congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 1) hS
  have hS00 : S 0 0 = 0 :=
    (mul_eq_zero.mp (by simpa [t00, hS11, hS01] using ht00)).resolve_left
      (pow_ne_zero 2 hp_pos.ne')
  exact hSne (by ext i j; fin_cases i <;> fin_cases j <;> assumption)

variable (E ν t : ℝ) (a : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))

/-- Membrane stress resultant tensor `n^{αβ}(u) = t · D^{αβλμ} ε_{λμ}(u)`. -/
noncomputable def membraneForce (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) (α β : Fin 2) : ℝ :=
  t * ∑ lam : Fin 2, ∑ μ : Fin 2,
    hookeTensor E ν (contravariantMetric a θ) α β lam μ * membraneStrain a u θ lam μ

/-- Bending moment resultant tensor `m^{αβ}(u) = (t³ / 12) · D^{αβλμ} κ_{λμ}(u)`. -/
noncomputable def bendingMoment (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (θ : EuclideanSpace ℝ (Fin 2)) (α β : Fin 2) : ℝ :=
  (t ^ 3 / 12) * ∑ lam : Fin 2, ∑ μ : Fin 2,
    hookeTensor E ν (contravariantMetric a θ) α β lam μ * bendingStrain a u θ lam μ

/-- Internal virtual-work bilinear form `a(u, v)` of the linear Kirchhoff-Love shell over a
parametric domain `Ω ⊂ ℝ²`. -/
noncomputable def shellBilinearForm (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ θ in Ω,
    ((∑ α : Fin 2, ∑ β : Fin 2,
        membraneStrain a v θ α β * membraneForce E ν t a u θ α β) +
      (∑ α : Fin 2, ∑ β : Fin 2,
        bendingStrain a v θ α β * bendingMoment E ν t a u θ α β)) *
      surfaceJacobian a θ

private lemma contract_hookeTensor_symm {E ν : ℝ} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsSymm) (c : ℝ) (A B : Fin 2 → Fin 2 → ℝ) :
    (∑ α : Fin 2, ∑ β : Fin 2, A α β *
        (c * ∑ lam : Fin 2, ∑ μ : Fin 2, hookeTensor E ν M α β lam μ * B lam μ)) =
      ∑ α : Fin 2, ∑ β : Fin 2, B α β *
        (c * ∑ lam : Fin 2, ∑ μ : Fin 2, hookeTensor E ν M α β lam μ * A lam μ) := by
  have hMsym : M 1 0 = M 0 1 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 0 1) hM
  simp only [Fin.sum_univ_two, hookeTensor, hMsym]; ring

private lemma contract_hookeTensor_nonneg {E ν c : ℝ} {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hE : 0 < E) (hν1 : -1 < ν) (hν2 : ν < 1) (hc : 0 ≤ c) (hM : M.PosDef)
    (A : Fin 2 → Fin 2 → ℝ) :
    0 ≤ ∑ α : Fin 2, ∑ β : Fin 2, A α β *
      (c * ∑ lam : Fin 2, ∑ μ : Fin 2, hookeTensor E ν M α β lam μ * A lam μ) := by
  have heq : (∑ α : Fin 2, ∑ β : Fin 2, A α β *
      (c * ∑ lam : Fin 2, ∑ μ : Fin 2, hookeTensor E ν M α β lam μ * A lam μ)) =
      c * ∑ α : Fin 2, ∑ β : Fin 2, ∑ lam : Fin 2, ∑ μ : Fin 2,
        (Matrix.of A) α β * hookeTensor E ν M α β lam μ * (Matrix.of A) lam μ := by
    simp only [Fin.sum_univ_two, Matrix.of_apply]; ring
  rw [heq]
  exact mul_nonneg hc (hookeTensor_quadForm_nonneg hE hν1 hν2 hM (Matrix.of A))

/-- Symmetry `a(u, v) = a(v, u)` of the linear Kirchhoff-Love shell bilinear form. -/
theorem shellBilinearForm_symm (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    shellBilinearForm E ν t a Ω u v = shellBilinearForm E ν t a Ω v u := by
  unfold shellBilinearForm; congr 1; ext θ
  have hM := contravariantMetric_isSymm a θ
  simp only [membraneForce, bendingMoment]
  rw [contract_hookeTensor_symm hM t (membraneStrain a v θ) (membraneStrain a u θ),
    contract_hookeTensor_symm hM (t ^ 3 / 12) (bendingStrain a v θ) (bendingStrain a u θ)]

/-- Positive semidefiniteness `0 ≤ a(v, v)` of the linear Kirchhoff-Love shell strain energy
whenever `0 < E`, `-1 < ν < 1`, and `0 ≤ t`. -/
theorem shellBilinearForm_nonneg {E ν t : ℝ} (hE : 0 < E) (hν1 : -1 < ν) (hν2 : ν < 1)
    (ht : 0 ≤ t) (a : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ shellBilinearForm E ν t a Ω v v := by
  refine MeasureTheory.integral_nonneg fun θ ↦ ?_
  by_cases hJ : surfaceJacobian a θ = 0
  · simp [hJ]
  · have hJpos : 0 < surfaceJacobian a θ :=
      lt_of_le_of_ne (surfaceJacobian_nonneg a θ) (Ne.symm hJ)
    have haInv : (contravariantMetric a θ).PosDef := contravariantMetric_posDef hJpos
    exact mul_nonneg
      (add_nonneg
        (contract_hookeTensor_nonneg hE hν1 hν2 ht haInv (membraneStrain a v θ))
        (contract_hookeTensor_nonneg hE hν1 hν2
          (div_nonneg (pow_nonneg ht 3) (by norm_num)) haInv (bendingStrain a v θ)))
      hJpos.le

/-- The shell bilinear form vanishes whenever the test displacement is an infinitesimal
rigid-body motion on a `C²` mid-surface. -/
theorem rigidBody_shellBilinearForm_eq_zero
    {a : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (ha : ∀ θ ∈ Ω, ContDiffAt ℝ 2 a θ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (c ω : EuclideanSpace ℝ (Fin 3)) :
    shellBilinearForm E ν t a Ω u (fun θ ↦ c + cross3 ω (a θ)) = 0 := by
  unfold shellBilinearForm
  refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun θ hθ ↦ ?_
  by_cases hJ : surfaceJacobian a θ = 0
  · simp [hJ]
  · have haθ : ContDiffAt ℝ 2 a θ := ha θ hθ
    have hmem := rigidBody_membraneStrain_eq_zero (haθ.differentiableAt (by decide)) c ω
    have hbend := rigidBody_bendingStrain_eq_zero haθ hJ c ω
    simp [hmem, hbend]

/-- Body-force contribution `∫_Ω g · v dΩ` to the external virtual-work functional. -/
noncomputable def shellBodyForceForm (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (g v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ θ in Ω, inner ℝ (g θ) (v θ) * surfaceJacobian a θ

/-- Full external virtual-work linear form combining body forces over `Ω`, boundary
tractions over `ΓQ`, boundary bending moments over `ΓM` with normal rotation `βn`, and
corner twisting moments over `χN`. -/
noncomputable def shellLinearForm (Ω ΓQ ΓM : Set (EuclideanSpace ℝ (Fin 2)))
    (μΓ : Measure (EuclideanSpace ℝ (Fin 2)))
    (g Q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (M : EuclideanSpace ℝ (Fin 2) → ℝ)
    (βn : (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) →
      EuclideanSpace ℝ (Fin 2) → ℝ)
    (χN : Finset (EuclideanSpace ℝ (Fin 2))) (S : EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  shellBodyForceForm a Ω g v +
    (∫ θ in ΓQ, inner ℝ (Q θ) (v θ) ∂μΓ) +
    (∫ θ in ΓM, M θ * βn v θ ∂μΓ) +
    ∑ e ∈ χN, S e * inner ℝ (v e) (unitNormal a e)

/-- With empty Neumann traction/moment boundaries and no loaded corners, `shellLinearForm`
reduces to `shellBodyForceForm`. -/
theorem shellLinearForm_bodyForce_only (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (μΓ : Measure (EuclideanSpace ℝ (Fin 2)))
    (g Q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (M : EuclideanSpace ℝ (Fin 2) → ℝ)
    (βn : (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) →
      EuclideanSpace ℝ (Fin 2) → ℝ)
    (S : EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    shellLinearForm a Ω ∅ ∅ μΓ g Q M βn ∅ S v = shellBodyForceForm a Ω g v := by
  simp [shellLinearForm]

/-- Predicate expressing that `u ∈ Vh` solves the discrete Kirchhoff-Love weak variational
problem `a(u, v) = F(v)` for all `v ∈ Vh`. -/
def IsDiscreteKLSolution (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (Vh : Submodule ℝ (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)))
    (F : (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  u ∈ Vh ∧ ∀ v ∈ Vh, shellBilinearForm E ν t a Ω u v = F v

@[simp]
theorem isDiscreteKLSolution_iff (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (Vh : Submodule ℝ (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)))
    (F : (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    IsDiscreteKLSolution E ν t a Ω Vh F u ↔
      u ∈ Vh ∧ ∀ v ∈ Vh, shellBilinearForm E ν t a Ω u v = F v := Iff.rfl

/-- Static equilibrium compatibility condition: if a discrete Kirchhoff-Love solution exists
on a `C²` mid-surface and an infinitesimal rigid-body mode belongs to `Vh`, then the
external load functional must vanish on that mode. -/
theorem isDiscreteKLSolution_rigidBody_compat {E ν t : ℝ}
    {a : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (ha : ∀ θ ∈ Ω, ContDiffAt ℝ 2 a θ)
    {Vh : Submodule ℝ (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))}
    {F : (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) → ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hsol : IsDiscreteKLSolution E ν t a Ω Vh F u)
    {c ω : EuclideanSpace ℝ (Fin 3)}
    (hrb : (fun θ ↦ c + cross3 ω (a θ)) ∈ Vh) :
    F (fun θ ↦ c + cross3 ω (a θ)) = 0 := by
  rw [← hsol.2 _ hrb]
  exact rigidBody_shellBilinearForm_eq_zero E ν t ha u c ω

end ConstitutiveAndWeakForm

end Papers.arxiv_2304_05857
