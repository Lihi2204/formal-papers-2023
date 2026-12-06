module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Savvopoulos, Panayiotis Stavrinos,
   "Anisotropic Conformal Dark Gravity on the Lorentz Tangent Bundle Spacetime",
   arXiv:2308.13308 (v1), https://arxiv.org/abs/2308.13308, DOI:
   https://doi.org/10.1103/PhysRevD.108.044048. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Finsler.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.Basic

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap

/-!
# Anisotropic Conformal Tangent Bundle Metric Structure and Adapted Frame

Formalizes the metric structure, adapted tangent-bundle frame `{δ_μ, ∂̄_a}`, Cartan nonlinear
connection, non-integrability tensor `R^c_{ρσ}`, and Sasaki-type anisotropic conformal metric `𝒢`
from Section 2 of *Anisotropic Conformal Dark Gravity on the Lorentz Tangent
Bundle Spacetime* (`arXiv:2308.13308v1`).

## Main declarations

* `metricMatrix`, `metricInv`, `isUnit_det_metricMatrix`, `sum_metricMatrix_mul_metricInv`,
  `sum_metricInv_mul_metricMatrix`, `metricInv_isSymm`, `metricInv_comm`.
* `baseChristoffel`, `baseChristoffel_eq`, `baseChristoffel_comm`,
  `partialDeriv_metricMatrix_eq_christoffel`.
* `horizPartial`, `vertPartial`, `adaptedDeriv`, `cartanNonlinearConn`, `nonlinIntegrability`,
  `IsIntegrableNonlinearConn`.
* `sigmaFactor`, `conformalMetricMatrix`, `conformalMetricInv`, `nonlinearConnCLM`,
  `vertAdaptedProj`, `sasakiConformalMetric`, `sasakiConformalMetric_isSymm`,
  `sasakiConformalMetric_nondegenerate`.

## Source correspondence

* `apssamp.tex` (Sec. 2, Eqs. (1)--(10) and non-integrability relation `R^c_{ρσ}`):
  Riemann-Sasaki base metric, anisotropic conformal metric `𝒢 = e^f (γ_{μν} dx^μ dx^ν +
  γ_{ab} δy^a δy^b)`, adapted frame `{δ_μ, ∂̄_a}`, and Cartan nonlinear connection.

## Formalization Notes

None in the metric structure or adapted frame definitions.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_13308

open Filter Matrix Set Topology

/-! ### 1. Base Pseudo-Riemannian Metric Matrix, Inverse, and Christoffel Symbols -/

section BaseMetric

variable {n : ℕ}

/-- Coordinate matrix `γ_{μν}(x) = γ(x)(e_μ, e_ν)` of a bilinear form field `γ` on
`EuclideanSpace ℝ (Fin n)`. -/
@[nolint defsWithUnderscore]
def metricMatrix
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ γ x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Definitional formula for `metricMatrix`. -/
theorem metricMatrix_def
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    metricMatrix γ x =
      Matrix.of fun i j ↦ γ x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by rfl

/-- Entrywise evaluation of `metricMatrix`. -/
@[simp]
theorem metricMatrix_apply
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    metricMatrix γ x i j = γ x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by rfl

/-- Inverse metric matrix `γ^{μν}(x) = (γ(x))⁻¹` in coordinates. -/
@[nolint defsWithUnderscore]
def metricInv
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (metricMatrix γ x)⁻¹

/-- Definitional formula for `metricInv`. -/
theorem metricInv_def
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    metricInv γ x = (metricMatrix γ x)⁻¹ := by rfl

/-- Coordinate symmetry of `metricMatrix γ x` from bilinear form symmetry. -/
theorem metricMatrix_isSymm
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hsymm : (γ x).toBilinForm.IsSymm) :
    (metricMatrix γ x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, metricMatrix_apply]
  exact hsymm.eq (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)

/-- Symmetry entrywise for `metricMatrix`. -/
theorem metricMatrix_comm
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hsymm : (γ x).toBilinForm.IsSymm) (i j : Fin n) :
    metricMatrix γ x i j = metricMatrix γ x j i := by
  simp only [metricMatrix_apply]
  exact (hsymm.eq (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)).symm

/-- Coordinate matrix `metricMatrix γ x` agrees with `LinearMap.toMatrix₂` in the standard basis. -/
theorem metricMatrix_eq_toMatrix₂
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    metricMatrix γ x =
      LinearMap.toMatrix₂ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (γ x).toBilinForm := by
  ext i j
  simp [metricMatrix_apply, LinearMap.toMatrix₂_apply]

/-- Nondegeneracy of `(γ x).toBilinForm` implies `IsUnit (metricMatrix γ x).det`. -/
theorem isUnit_det_metricMatrix
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hnd : (γ x).toBilinForm.Nondegenerate) :
    IsUnit (metricMatrix γ x).det := by
  rw [metricMatrix_eq_toMatrix₂]
  have hndM := (LinearMap.nondegenerate_iff_det_ne_zero
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis).mp hnd
  exact isUnit_iff_ne_zero.mpr hndM

/-- Matrix right-inverse identity `metricMatrix γ x * metricInv γ x = 1`. -/
theorem metricMatrix_mul_metricInv
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hnd : (γ x).toBilinForm.Nondegenerate) :
    metricMatrix γ x * metricInv γ x = 1 :=
  Matrix.mul_nonsing_inv (metricMatrix γ x) (isUnit_det_metricMatrix hnd)

/-- Matrix left-inverse identity `metricInv γ x * metricMatrix γ x = 1`. -/
theorem metricInv_mul_metricMatrix
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hnd : (γ x).toBilinForm.Nondegenerate) :
    metricInv γ x * metricMatrix γ x = 1 :=
  Matrix.nonsing_inv_mul (metricMatrix γ x) (isUnit_det_metricMatrix hnd)

/-- Right-inverse contraction `∑ λ, γ_{i λ} γ^{λ j} = δ_{ij}`. -/
theorem sum_metricMatrix_mul_metricInv
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hnd : (γ x).toBilinForm.Nondegenerate) (i j : Fin n) :
    ∑ k : Fin n, metricMatrix γ x i k * metricInv γ x k j = if i = j then 1 else 0 := by
  have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j)
    (metricMatrix_mul_metricInv hnd)
  simpa [Matrix.mul_apply, Matrix.one_apply] using hentry

/-- Left-inverse contraction `∑ λ, γ^{i λ} γ_{λ j} = δ_{ij}`. -/
theorem sum_metricInv_mul_metricMatrix
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hnd : (γ x).toBilinForm.Nondegenerate) (i j : Fin n) :
    ∑ k : Fin n, metricInv γ x i k * metricMatrix γ x k j = if i = j then 1 else 0 := by
  have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j)
    (metricInv_mul_metricMatrix hnd)
  simpa [Matrix.mul_apply, Matrix.one_apply] using hentry

/-- Symmetry of the inverse metric matrix `metricInv γ x`. -/
theorem metricInv_isSymm
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hsymm : (γ x).toBilinForm.IsSymm) :
    (metricInv γ x).IsSymm := by
  rw [metricInv_def, Matrix.IsSymm, Matrix.transpose_nonsing_inv, (metricMatrix_isSymm hsymm).eq]

/-- Symmetry entrywise for `metricInv`. -/
theorem metricInv_comm
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hsymm : (γ x).toBilinForm.IsSymm) (i j : Fin n) :
    metricInv γ x i j = metricInv γ x j i := by
  have h := metricInv_isSymm hsymm
  have h' := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) h
  simpa [Matrix.transpose_apply] using h'.symm

/-- Coordinate Christoffel symbols `γ^λ_{μν}(x)` extracted from
`TauCeti.Manifold.christoffelSecondKind` in the canonical basis of `EuclideanSpace ℝ (Fin n)`. -/
@[nolint defsWithUnderscore]
def baseChristoffel
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam mu nu : Fin n) : ℝ :=
  (EuclideanSpace.basisFun (Fin n) ℝ).repr
    (TauCeti.Manifold.christoffelSecondKind γ x (EuclideanSpace.single mu 1)
      (EuclideanSpace.single nu 1)) lam

/-- Definitional formula for `baseChristoffel`. -/
theorem baseChristoffel_def
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam mu nu : Fin n) :
    baseChristoffel γ x lam mu nu =
      (EuclideanSpace.basisFun (Fin n) ℝ).repr
        (TauCeti.Manifold.christoffelSecondKind γ x (EuclideanSpace.single mu 1)
          (EuclideanSpace.single nu 1)) lam := by rfl

/-- Explicit index formula for `baseChristoffel` via
`TauCeti.Manifold.repr_christoffelSecondKind`. -/
theorem baseChristoffel_eq
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hγ : DifferentiableAt ℝ γ x)
    (hsymm : (γ x).toBilinForm.IsSymm) (hnd : (γ x).toBilinForm.Nondegenerate)
    (lam mu nu : Fin n) :
    baseChristoffel γ x lam mu nu =
      2⁻¹ * ∑ rho : Fin n, metricInv γ x lam rho *
        (FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z nu rho) x mu +
          FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z mu rho) x nu -
          FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z mu nu) x rho) := by
  rw [baseChristoffel_def]
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hb (i : Fin n) : b i = EuclideanSpace.single i 1 := by simp [b]
  have hrepr := TauCeti.Manifold.repr_christoffelSecondKind (g := γ) hsymm hnd b mu nu lam
  simp only [hb] at hrepr
  rw [← OrthonormalBasis.coe_toBasis_repr_apply, hrepr, ← metricMatrix_eq_toMatrix₂ γ x,
    ← metricInv_def]
  refine congrArg (2⁻¹ * ·) (Finset.sum_congr rfl fun rho _ ↦ ?_)
  have hf (i j k : Fin n) :
      fderiv ℝ γ x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
          (EuclideanSpace.single k 1) =
        FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z j k) x i := by
    rw [FinslerGeometry.partialDeriv_apply]
    exact (TauCeti.fderiv_clm_apply_const_apply₂ hγ
      (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) (EuclideanSpace.single i 1)).symm
  rw [hf mu nu rho, hf nu mu rho, hf rho mu nu]

/-- Symmetry of `baseChristoffel γ x lam mu nu` in its lower indices `mu, nu`. -/
theorem baseChristoffel_comm
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hsymm : ∀ᶠ z in 𝓝 x, (γ z).toBilinForm.IsSymm)
    (lam mu nu : Fin n) :
    baseChristoffel γ x lam mu nu = baseChristoffel γ x lam nu mu := by
  simp only [baseChristoffel_def, TauCeti.Manifold.christoffelSecondKind_comm hsymm]

/-- Metric compatibility of the base Christoffel symbols:
`∂_ρ γ_{μν} = ∑ λ, (γ^λ_{μρ} γ_{λν} + γ^λ_{νρ} γ_{μλ})`. -/
theorem partialDeriv_metricMatrix_eq_christoffel
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hγ : DifferentiableAt ℝ γ x)
    (hsymm : ∀ᶠ z in 𝓝 x, (γ z).toBilinForm.IsSymm) (hnd : (γ x).toBilinForm.Nondegenerate)
    (mu nu rho : Fin n) :
    FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z mu nu) x rho =
      ∑ lam : Fin n,
        (baseChristoffel γ x lam rho mu * metricMatrix γ x lam nu +
          baseChristoffel γ x lam rho nu * metricMatrix γ x mu lam) := by
  have hf : FinslerGeometry.partialDeriv (fun z ↦ metricMatrix γ z mu nu) x rho =
      fderiv ℝ γ x (EuclideanSpace.single rho 1) (EuclideanSpace.single mu 1)
        (EuclideanSpace.single nu 1) := by
    rw [FinslerGeometry.partialDeriv_apply]
    exact TauCeti.fderiv_clm_apply_const_apply₂ hγ
      (EuclideanSpace.single mu 1) (EuclideanSpace.single nu 1) (EuclideanSpace.single rho 1)
  rw [hf, TauCeti.Manifold.fderiv_apply_eq_christoffelSecondKind_add hsymm hnd]
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hdecomp (a c : Fin n) :
      TauCeti.Manifold.christoffelSecondKind γ x (EuclideanSpace.single a 1)
          (EuclideanSpace.single c 1) =
        ∑ lam : Fin n, baseChristoffel γ x lam a c • EuclideanSpace.single lam 1 := by
    conv_lhs => rw [← b.sum_repr (TauCeti.Manifold.christoffelSecondKind γ x
      (EuclideanSpace.single a 1) (EuclideanSpace.single c 1))]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    simp [baseChristoffel_def, b, OrthonormalBasis.coe_toBasis_repr_apply]
  rw [hdecomp rho mu, hdecomp rho nu]
  simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, metricMatrix_apply]
  rw [← Finset.sum_add_distrib]

end BaseMetric

/-! ### 2. Tangent Bundle Differential Operators, Adapted Frame, and Nonlinear Connection -/

section TangentBundleFrame

variable {n : ℕ}

/-- Horizontal partial derivative `∂_μ φ(x, y)` on `E_n × E_n`. -/
@[nolint defsWithUnderscore]
def horizPartial
    (φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (mu : Fin n) (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  FinslerGeometry.partialDeriv (fun z ↦ φ (z, p.2)) p.1 mu

/-- Definitional formula for `horizPartial`. -/
theorem horizPartial_def
    (φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (mu : Fin n) (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    horizPartial φ mu p = FinslerGeometry.partialDeriv (fun z ↦ φ (z, p.2)) p.1 mu := by rfl

/-- Evaluation of `horizPartial` in terms of `fderiv`. -/
@[simp]
theorem horizPartial_apply
    (φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (mu : Fin n) (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    horizPartial φ mu p =
      fderiv ℝ (fun z ↦ φ (z, p.2)) p.1 (EuclideanSpace.single mu 1) := by rfl

/-- Vertical partial derivative `∂̄_a φ(x, y)` on `E_n × E_n`. -/
@[nolint defsWithUnderscore]
def vertPartial
    (φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (a : Fin n) (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  FinslerGeometry.partialDeriv (fun w ↦ φ (p.1, w)) p.2 a

/-- Definitional formula for `vertPartial`. -/
theorem vertPartial_def
    (φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (a : Fin n) (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    vertPartial φ a p = FinslerGeometry.partialDeriv (fun w ↦ φ (p.1, w)) p.2 a := by rfl

/-- Evaluation of `vertPartial` in terms of `fderiv`. -/
@[simp]
theorem vertPartial_apply
    (φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (a : Fin n) (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    vertPartial φ a p =
      fderiv ℝ (fun w ↦ φ (p.1, w)) p.2 (EuclideanSpace.single a 1) := by rfl

/-- Adapted horizontal derivation `δ_μ φ(x, y) = ∂_μ φ(x, y) - ∑ c, N^c_μ(x, y) ∂̄_c φ(x, y)`. -/
@[nolint defsWithUnderscore]
def adaptedDeriv
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    (φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (mu : Fin n) (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  horizPartial φ mu p - ∑ c : Fin n, N p c mu * vertPartial φ c p

/-- Definitional formula for `adaptedDeriv`. -/
theorem adaptedDeriv_def
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    (φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (mu : Fin n) (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    adaptedDeriv N φ mu p =
      horizPartial φ mu p - ∑ c : Fin n, N p c mu * vertPartial φ c p := by rfl

/-- When the nonlinear connection vanishes (`N = 0`), `adaptedDeriv` reduces to `horizPartial`. -/
@[simp]
theorem adaptedDeriv_zero
    (φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (mu : Fin n) (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    adaptedDeriv (fun _ _ _ ↦ 0) φ mu p = horizPartial φ mu p := by
  simp [adaptedDeriv_def]

/-- If `φ` depends only on the base coordinate `x`, then `vertPartial φ a p = 0`. -/
theorem vertPartial_base
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (a : Fin n)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    vertPartial (fun q ↦ ψ q.1) a p = 0 := by
  simp [vertPartial_apply]

/-- If `φ` depends only on the base coordinate `x`, then `adaptedDeriv N φ μ p` reduces to the
base partial derivative `∂_μ ψ(x)`. -/
theorem adaptedDeriv_base
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (mu : Fin n)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    adaptedDeriv N (fun q ↦ ψ q.1) mu p = FinslerGeometry.partialDeriv ψ p.1 mu := by
  simp [adaptedDeriv_def, horizPartial_apply, FinslerGeometry.partialDeriv_apply]

/-- Cartan-type nonlinear connection `N^a_κ(x, y) = ∑ b, γ^a_{bκ}(x) y^b`
(Section 2 and Appendix A). -/
@[nolint defsWithUnderscore]
def cartanNonlinearConn
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (a kappa : Fin n) : ℝ :=
  ∑ b : Fin n, baseChristoffel γ p.1 a b kappa * p.2 b

/-- Definitional formula for `cartanNonlinearConn`. -/
theorem cartanNonlinearConn_def
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (a kappa : Fin n) :
    cartanNonlinearConn γ p a kappa =
      ∑ b : Fin n, baseChristoffel γ p.1 a b kappa * p.2 b := by rfl

/-- Non-integrability tensor `R^c_{ρσ} = δ_σ N^c_ρ - δ_ρ N^c_σ` (Section 2, Eq. (20)). -/
@[nolint defsWithUnderscore]
def nonlinIntegrability
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (c rho sigma : Fin n) : ℝ :=
  adaptedDeriv N (fun q ↦ N q c rho) sigma p - adaptedDeriv N (fun q ↦ N q c sigma) rho p

/-- Definitional formula for `nonlinIntegrability`. -/
theorem nonlinIntegrability_def
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (c rho sigma : Fin n) :
    nonlinIntegrability N p c rho sigma =
      adaptedDeriv N (fun q ↦ N q c rho) sigma p -
        adaptedDeriv N (fun q ↦ N q c sigma) rho p := by rfl

/-- Antisymmetry of `nonlinIntegrability`: `R^c_{ρσ} = -R^c_{σρ}`. -/
theorem nonlinIntegrability_antisymm
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (c rho sigma : Fin n) :
    nonlinIntegrability N p c rho sigma = -nonlinIntegrability N p c sigma rho := by
  simp only [nonlinIntegrability_def]; ring

/-- Predicate asserting that the nonlinear connection `N` is integrable
(`R^c_{ρσ} = 0` everywhere). -/
@[nolint defsWithUnderscore]
def IsIntegrableNonlinearConn
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ) : Prop :=
  ∀ p c rho sigma, nonlinIntegrability N p c rho sigma = 0

/-- Unfolding equivalence for `IsIntegrableNonlinearConn`. -/
@[simp]
theorem isIntegrableNonlinearConn_iff
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ) :
    IsIntegrableNonlinearConn N ↔ ∀ p c rho sigma, nonlinIntegrability N p c rho sigma = 0 :=
  Iff.rfl

/-- The trivial nonlinear connection `N = 0` is integrable. -/
theorem isIntegrableNonlinearConn_zero :
    IsIntegrableNonlinearConn (fun (_ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (_ _ : Fin n) ↦ (0 : ℝ)) := by
  intro p c rho sigma
  simp [nonlinIntegrability_def, adaptedDeriv_zero, horizPartial_apply]

end TangentBundleFrame

/-! ### 3. Sasaki-Type Anisotropic Conformal Bundle Metric -/

section SasakiMetric

variable {n : ℕ}

/-- Conformal factor `σ(x, y) = exp(f(x, y))` (Eq. (4)). -/
@[nolint defsWithUnderscore]
def sigmaFactor
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (f p)

/-- Definitional formula for `sigmaFactor`. -/
theorem sigmaFactor_def
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    sigmaFactor f p = Real.exp (f p) := by rfl

/-- Positivity of `sigmaFactor`. -/
@[simp]
theorem sigmaFactor_pos
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    0 < sigmaFactor f p := by rw [sigmaFactor_def]; exact Real.exp_pos (f p)

/-- Nonvanishing of `sigmaFactor`. -/
@[simp]
theorem sigmaFactor_ne_zero
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    sigmaFactor f p ≠ 0 := (sigmaFactor_pos f p).ne'

/-- Coordinate block `g_{μν}(x, y) = exp(f(x, y)) γ_{μν}(x)` (Eqs. (6)--(7)). -/
@[nolint defsWithUnderscore]
def conformalMetricMatrix
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Real.exp (f p) • metricMatrix γ p.1

/-- Definitional formula for `conformalMetricMatrix`. -/
theorem conformalMetricMatrix_def
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    conformalMetricMatrix γ f p = Real.exp (f p) • metricMatrix γ p.1 := by rfl

/-- Entrywise formula for `conformalMetricMatrix`. -/
@[simp]
theorem conformalMetricMatrix_apply
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    conformalMetricMatrix γ f p i j = Real.exp (f p) * metricMatrix γ p.1 i j := by rfl

/-- Inverse coordinate block `g^{μν}(x, y) = exp(-f(x, y)) γ^{μν}(x)`. -/
@[nolint defsWithUnderscore]
def conformalMetricInv
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Real.exp (-f p) • metricInv γ p.1

/-- Definitional formula for `conformalMetricInv`. -/
theorem conformalMetricInv_def
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    conformalMetricInv γ f p = Real.exp (-f p) • metricInv γ p.1 := by rfl

/-- Entrywise formula for `conformalMetricInv`. -/
@[simp]
theorem conformalMetricInv_apply
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    conformalMetricInv γ f p i j = Real.exp (-f p) * metricInv γ p.1 i j := by rfl

/-- Right-inverse contraction for the conformal block `∑ k, g_{i k} g^{k j} = δ_{ij}`. -/
theorem sum_conformalMetricMatrix_mul_conformalMetricInv
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hnd : (γ p.1).toBilinForm.Nondegenerate) (i j : Fin n) :
    ∑ k : Fin n, conformalMetricMatrix γ f p i k * conformalMetricInv γ f p k j =
      if i = j then 1 else 0 := by
  have hexp : Real.exp (f p) * Real.exp (-f p) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc ∑ k : Fin n, (Real.exp (f p) * metricMatrix γ p.1 i k) *
        (Real.exp (-f p) * metricInv γ p.1 k j)
      = (Real.exp (f p) * Real.exp (-f p)) *
          ∑ k : Fin n, metricMatrix γ p.1 i k * metricInv γ p.1 k j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = if i = j then 1 else 0 := by
        rw [hexp, one_mul, sum_metricMatrix_mul_metricInv hnd]

/-- Left-inverse contraction for the conformal block `∑ k, g^{i k} g_{k j} = δ_{ij}`. -/
theorem sum_conformalMetricInv_mul_conformalMetricMatrix
    {γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hnd : (γ p.1).toBilinForm.Nondegenerate) (i j : Fin n) :
    ∑ k : Fin n, conformalMetricInv γ f p i k * conformalMetricMatrix γ f p k j =
      if i = j then 1 else 0 := by
  have hexp : Real.exp (-f p) * Real.exp (f p) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc ∑ k : Fin n, (Real.exp (-f p) * metricInv γ p.1 i k) *
        (Real.exp (f p) * metricMatrix γ p.1 k j)
      = (Real.exp (-f p) * Real.exp (f p)) *
          ∑ k : Fin n, metricInv γ p.1 i k * metricMatrix γ p.1 k j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = if i = j then 1 else 0 := by
        rw [hexp, one_mul, sum_metricInv_mul_metricMatrix hnd]

/-- Continuous linear map `(N^a_μ)` at `p` acting on horizontal tangent vectors. -/
@[nolint defsWithUnderscore]
def nonlinearConnCLM
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ∑ a : Fin n, ∑ mu : Fin n,
    N p a mu • ((EuclideanSpace.proj (𝕜 := ℝ) mu).smulRight (EuclideanSpace.single a 1))

/-- Definitional formula for `nonlinearConnCLM`. -/
theorem nonlinearConnCLM_def
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    nonlinearConnCLM N p =
      ∑ a : Fin n, ∑ mu : Fin n,
        N p a mu • ((EuclideanSpace.proj (𝕜 := ℝ) mu).smulRight (EuclideanSpace.single a 1)) := by
  rfl

/-- Coordinate evaluation of `nonlinearConnCLM`. -/
@[simp]
theorem nonlinearConnCLM_apply_coord
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) (a : Fin n) :
    nonlinearConnCLM N p v a = ∑ mu : Fin n, N p a mu * v mu := by
  simp only [nonlinearConnCLM, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum, WithLp.ofLp_smul,
    ContinuousLinearMap.smulRight_apply, EuclideanSpace.proj, PiLp.proj_apply,
    PiLp.single_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun mu _ ↦ ?_
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Adapted vertical projection `δy(v, w) = w + N(p) v` onto `E_n`. -/
@[nolint defsWithUnderscore]
def vertAdaptedProj
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearMap.snd ℝ _ _ +
    (nonlinearConnCLM N p).comp (ContinuousLinearMap.fst ℝ _ _)

/-- Definitional formula for `vertAdaptedProj`. -/
theorem vertAdaptedProj_def
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    vertAdaptedProj N p =
      ContinuousLinearMap.snd ℝ _ _ +
        (nonlinearConnCLM N p).comp (ContinuousLinearMap.fst ℝ _ _) := by rfl

/-- Evaluation of `vertAdaptedProj`. -/
@[simp]
theorem vertAdaptedProj_apply
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (v w : EuclideanSpace ℝ (Fin n)) :
    vertAdaptedProj N p (v, w) = w + nonlinearConnCLM N p v := by rfl

/-- Sasaki-type anisotropic conformal metric `𝒢` on `T(TM)` in coordinates `E_n × E_n`:
`ds² = e^{f(x,y)} (γ_{μν}(x) dx^μ dx^ν + γ_{ab}(x) δy^a δy^b)` (Eqs. (1)--(7)). -/
@[nolint defsWithUnderscore]
def sasakiConformalMetric
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ :=
  Real.exp (f p) •
    ((γ p.1).bilinearComp (ContinuousLinearMap.fst ℝ _ _) (ContinuousLinearMap.fst ℝ _ _) +
     (γ p.1).bilinearComp (vertAdaptedProj N p) (vertAdaptedProj N p))

/-- Definitional formula for `sasakiConformalMetric`. -/
theorem sasakiConformalMetric_def
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    sasakiConformalMetric γ N f p =
      Real.exp (f p) •
        ((γ p.1).bilinearComp (ContinuousLinearMap.fst ℝ _ _) (ContinuousLinearMap.fst ℝ _ _) +
         (γ p.1).bilinearComp (vertAdaptedProj N p) (vertAdaptedProj N p)) := by rfl

/-- Pointwise evaluation of `sasakiConformalMetric` on tangent vectors `(v₁, w₁), (v₂, w₂)`. -/
@[simp]
theorem sasakiConformalMetric_apply
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (v₁ w₁ v₂ w₂ : EuclideanSpace ℝ (Fin n)) :
    sasakiConformalMetric γ N f p (v₁, w₁) (v₂, w₂) =
      Real.exp (f p) *
        (γ p.1 v₁ v₂ +
          γ p.1 (w₁ + nonlinearConnCLM N p v₁) (w₂ + nonlinearConnCLM N p v₂)) := by
  simp only [sasakiConformalMetric, smul_apply, add_apply,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.coe_fst',
    vertAdaptedProj_apply, smul_eq_mul]

/-- Symmetry of the Sasaki-type anisotropic conformal metric `𝒢`. -/
theorem sasakiConformalMetric_isSymm
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (hsymm : (γ p.1).toBilinForm.IsSymm) :
    (sasakiConformalMetric γ N f p).toBilinForm.IsSymm := by
  refine ⟨fun ⟨v₁, w₁⟩ ⟨v₂, w₂⟩ ↦ ?_⟩
  simp only [ContinuousLinearMap.toBilinForm_apply, sasakiConformalMetric_apply]
  have h1 := hsymm.eq v₂ v₁
  have h2 := hsymm.eq (w₂ + nonlinearConnCLM N p v₂) (w₁ + nonlinearConnCLM N p v₁)
  simp only [ContinuousLinearMap.toBilinForm_apply] at h1 h2
  rw [h1, h2]

/-- Nondegeneracy of the Sasaki-type anisotropic conformal metric `𝒢`. -/
theorem sasakiConformalMetric_nondegenerate
    (γ : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (N : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (hsymm : (γ p.1).toBilinForm.IsSymm) (hnd : (γ p.1).toBilinForm.Nondegenerate) :
    (sasakiConformalMetric γ N f p).toBilinForm.Nondegenerate := by
  have hsep : ∀ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      (∀ z', (sasakiConformalMetric γ N f p).toBilinForm z z' = 0) → z = 0 := by
    intro ⟨v₁, w₁⟩ hzero
    have hvert : ∀ w₂, γ p.1 (w₁ + nonlinearConnCLM N p v₁) w₂ = 0 := fun w₂ ↦ by
      have h := hzero (0, w₂)
      simp only [ContinuousLinearMap.toBilinForm_apply, sasakiConformalMetric_apply, map_zero,
        add_zero, zero_add] at h
      exact (mul_eq_zero.mp h).resolve_left (Real.exp_pos _).ne'
    have hw_eq : w₁ + nonlinearConnCLM N p v₁ = 0 := hnd.1 _ hvert
    have hhoriz : ∀ v₂, γ p.1 v₁ v₂ = 0 := fun v₂ ↦ by
      have h := hzero (v₂, -nonlinearConnCLM N p v₂)
      simp only [ContinuousLinearMap.toBilinForm_apply, sasakiConformalMetric_apply,
        neg_add_cancel, map_zero, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (Real.exp_pos _).ne'
    have hv1 : v₁ = 0 := hnd.1 _ hhoriz
    have hw1 : w₁ = 0 := by simpa [hv1, map_zero] using hw_eq
    exact Prod.ext hv1 hw1
  exact ⟨hsep, fun z' hz' ↦ hsep z' fun z ↦ by
    rw [(sasakiConformalMetric_isSymm γ N f p hsymm).eq]; exact hz' z⟩

end SasakiMetric

end Papers.arxiv_2308_13308
