module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Pan-Collantes, José A.
   Álvarez-García, "Surfaces associated with first-order ODEs", arXiv:2312.04489,
   https://arxiv.org/abs/2312.04489. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_04489.SurfaceGeometry

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_2312_04489.ODESymmetries
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Associated and Deformed Surfaces of a First-Order Planar ODE

This module constructs the canonical Riemannian metric `g` associated with a first-order planar ODE
`du/dx = φ(x, u)` on an open subset `U ⊆ ℝ²` (Definition 3.1) together with its smooth deformation
family `g_ε` indexed by `ε ∈ C^∞(U)` (Section 4), and establishes their global orthonormal frames,
dual coframes, Levi-Civita connection `1`-forms, covariant derivatives along `A`, and Gaussian
curvature formulas under standard Lean axioms.

## Main declarations

* `deformedMetricMatrix`, `deformedMetric`, `DeformedSurface`: the deformed metric matrix
  `[[1 + φ² e^{2ε}, -φ e^{2ε}], [-φ e^{2ε}, e^{2ε}]]`, smooth Riemannian metric `g_ε`, and surface
  `S_ε = TauCeti.WithMetric (deformedMetric φ hφ ε hε)`.
* `assocMetricMatrix`, `assocMetric`, `AssocSurface`, `deformedMetric_zero`: the associated metric
  matrix `[[1 + φ², -φ], [-φ, 1]]`, smooth Riemannian metric `g`, associated surface `S`, and the
  identity `g_0 = g` (Remark 4.2).
* `deformedVecA`, `deformedVecE2`, `isGlobalOrthonormalFrame_deformed`,
  `assocVecA`, `assocVecU`, `isGlobalOrthonormalFrame_assoc`: global orthonormal frames
  `{A, e^{-ε} ∂_u}` on `S_ε` and `{A, ∂_u}` on `S` (Remark 3.2).
* `deformedDelta`, `T12_1_deformed`, `T12_2_deformed`, `connectionOneForm12_deformed_apply`,
  `T12_1_assoc`, `T12_2_assoc`, `connectionOneForm12_assoc_apply`: structure coefficients and
  Levi-Civita connection `1`-forms.
* `odeVecField_isGeodesicVecField_deformed`, `odeVecField_isGeodesicVecField_assoc`,
  `covDerivVec_deformedVecA_deformedVecE2`, `covDerivVec_assocVecA_assocVecU`: parallel transport
  of `{A, e^{-ε} ∂_u}` along `A` (Proposition 4.5, Remark 3.4).
* `gaussianCurvature_deformed`, `gaussianCurvature_assoc`: Gaussian curvature formulas
  `K_ε = -A(Δ_ε) - Δ_ε²` (Proposition 4.6) and `K = -∂_u(A(φ))` (Proposition 3.13).

## Source correspondence

* Section 3 (`arXiv:2312.04489v4`): Definition 3.1 (`def:asurf`, `metricBay`), Remark 3.2
  (`rem:prop`), Remark 3.4 (geodesic property of `A`), and Proposition 3.5 (`curvat0`,
  `eq:curvat0`).
* Section 4 (`arXiv:2312.04489v4`): Equations (25) and (28) (`deformations`, `metrigepsilon`),
  Remark 4.2, `Δ_ε = A(ε) + φ_u`, Proposition 4.3 (`geodesicDef`), and Proposition 4.4
  (`prop:curvature`).
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Manifold Set TopologicalSpace VectorField
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

namespace Papers.arxiv_2312_04489

/-! ### Extensionality of Smooth Riemannian Metrics -/

/-- Two smooth Riemannian metrics on `U : Opens Plane` are equal whenever they induce the same
pointwise inner product on every tangent space. -/
theorem contMDiffRiemannianMetric_ext {U : Opens Plane}
    {g₁ g₂ : ContMDiffRiemannianMetric I2 ∞ Plane (fun x : U ↦ TangentSpace I2 x)}
    (h : ∀ (p : U) (v w : TangentSpace I2 p), g₁.inner p v w = g₂.inner p v w) :
    g₁ = g₂ := by
  cases g₁; cases g₂; congr
  funext p; ext v w; exact h p v w

/-! ### Deformed and Associated Metric Matrices (Def 3.1, Eqs. 25, 28, Rem 4.2) -/

section MetricConstruction

variable {U : Opens Plane}

/-- Coordinate `2 × 2` matrix of the deformed Riemannian metric `g_ε` on `U`:
`[[1 + φ² e^{2ε}, -φ e^{2ε}], [-φ e^{2ε}, e^{2ε}]]`. -/
def deformedMetricMatrix (φ ε : U → ℝ) (p : U) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 + φ p ^ 2 * Real.exp (2 * ε p), -φ p * Real.exp (2 * ε p)],
    ![-φ p * Real.exp (2 * ε p), Real.exp (2 * ε p)]]

theorem deformedMetricMatrix_def (φ ε : U → ℝ) (p : U) :
    deformedMetricMatrix φ ε p =
      Matrix.of ![![1 + φ p ^ 2 * Real.exp (2 * ε p), -φ p * Real.exp (2 * ε p)],
        ![-φ p * Real.exp (2 * ε p), Real.exp (2 * ε p)]] := by
  rw [deformedMetricMatrix]

@[simp]
theorem deformedMetricMatrix_zero_zero (φ ε : U → ℝ) (p : U) :
    deformedMetricMatrix φ ε p 0 0 = 1 + φ p ^ 2 * Real.exp (2 * ε p) := by
  rw [deformedMetricMatrix_def]; rfl

@[simp]
theorem deformedMetricMatrix_zero_one (φ ε : U → ℝ) (p : U) :
    deformedMetricMatrix φ ε p 0 1 = -φ p * Real.exp (2 * ε p) := by
  rw [deformedMetricMatrix_def]; rfl

@[simp]
theorem deformedMetricMatrix_one_zero (φ ε : U → ℝ) (p : U) :
    deformedMetricMatrix φ ε p 1 0 = -φ p * Real.exp (2 * ε p) := by
  rw [deformedMetricMatrix_def]; rfl

@[simp]
theorem deformedMetricMatrix_one_one (φ ε : U → ℝ) (p : U) :
    deformedMetricMatrix φ ε p 1 1 = Real.exp (2 * ε p) := by
  rw [deformedMetricMatrix_def]; rfl

/-- Coordinate `2 × 2` matrix of the associated Riemannian metric `g` on `U` (Definition 3.1):
`[[1 + φ², -φ], [-φ, 1]]`. -/
def assocMetricMatrix (φ : U → ℝ) (p : U) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 + φ p ^ 2, -φ p], ![-φ p, 1]]

theorem assocMetricMatrix_def (φ : U → ℝ) (p : U) :
    assocMetricMatrix φ p = Matrix.of ![![1 + φ p ^ 2, -φ p], ![-φ p, 1]] := by
  rw [assocMetricMatrix]

@[simp]
theorem assocMetricMatrix_zero_zero (φ : U → ℝ) (p : U) :
    assocMetricMatrix φ p 0 0 = 1 + φ p ^ 2 := by
  rw [assocMetricMatrix_def]; rfl

@[simp]
theorem assocMetricMatrix_zero_one (φ : U → ℝ) (p : U) :
    assocMetricMatrix φ p 0 1 = -φ p := by
  rw [assocMetricMatrix_def]; rfl

@[simp]
theorem assocMetricMatrix_one_zero (φ : U → ℝ) (p : U) :
    assocMetricMatrix φ p 1 0 = -φ p := by
  rw [assocMetricMatrix_def]; rfl

@[simp]
theorem assocMetricMatrix_one_one (φ : U → ℝ) (p : U) :
    assocMetricMatrix φ p 1 1 = 1 := by
  rw [assocMetricMatrix_def]; rfl

/-- At `ε = 0`, `deformedMetricMatrix φ 0` coincides with `assocMetricMatrix φ`. -/
@[simp]
theorem deformedMetricMatrix_zero (φ : U → ℝ) :
    deformedMetricMatrix φ 0 = assocMetricMatrix φ := by
  funext p; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Every matrix `deformedMetricMatrix φ ε p` is positive definite, with determinant
`e^{2ε(p)} > 0`. -/
theorem posDef_deformedMetricMatrix (φ ε : U → ℝ) (p : U) :
    (deformedMetricMatrix φ ε p).PosDef := by
  rw [deformedMetricMatrix_def]
  have hexp : 0 < Real.exp (2 * ε p) := Real.exp_pos _
  refine posDef_matrix_fin_two (by positivity) ?_
  have hdet : (1 + φ p ^ 2 * Real.exp (2 * ε p)) * Real.exp (2 * ε p) -
      (-φ p * Real.exp (2 * ε p)) ^ 2 = Real.exp (2 * ε p) := by ring
  rw [hdet]; exact hexp

/-- Every matrix `assocMetricMatrix φ p` is positive definite, with determinant `1`. -/
theorem posDef_assocMetricMatrix (φ : U → ℝ) (p : U) :
    (assocMetricMatrix φ p).PosDef := by
  rw [← deformedMetricMatrix_zero]; exact posDef_deformedMetricMatrix φ 0 p

/-- Entries of `deformedMetricMatrix φ ε` are smooth whenever `φ` and `ε` are smooth. -/
theorem contMDiff_deformedMetricMatrix_entry {φ ε : U → ℝ}
    (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε) :
    ∀ i j, ContMDiff I2 𝓘(ℝ) ∞ (fun p : U ↦ deformedMetricMatrix φ ε p i j) := by
  have hexp : ContMDiff I2 𝓘(ℝ) ∞ (fun p : U ↦ Real.exp (2 * ε p)) :=
    Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hε)
  intro i j; fin_cases i <;> fin_cases j
  · exact contMDiff_const.add ((hφ.pow 2).mul hexp)
  · exact hφ.neg.mul hexp
  · exact hφ.neg.mul hexp
  · exact hexp

/-- Entries of `assocMetricMatrix φ` are smooth whenever `φ` is smooth. -/
theorem contMDiff_assocMetricMatrix_entry {φ : U → ℝ} (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) :
    ∀ i j, ContMDiff I2 𝓘(ℝ) ∞ (fun p : U ↦ assocMetricMatrix φ p i j) := by
  intro i j; fin_cases i <;> fin_cases j
  · exact contMDiff_const.add (hφ.pow 2)
  · exact hφ.neg
  · exact hφ.neg
  · exact contMDiff_const

/-- The deformed smooth Riemannian metric `g_ε` on `U` associated to `du/dx = φ` and
`ε ∈ C^∞(U)`. -/
def deformedMetric (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε) :
    ContMDiffRiemannianMetric I2 ∞ Plane (fun p : U ↦ TangentSpace I2 p) :=
  openMatrixRiemannianMetric (deformedMetricMatrix φ ε)
    (contMDiff_deformedMetricMatrix_entry hφ hε) (posDef_deformedMetricMatrix φ ε)

theorem deformedMetric_def (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε) :
    deformedMetric φ hφ ε hε =
      openMatrixRiemannianMetric (deformedMetricMatrix φ ε)
        (contMDiff_deformedMetricMatrix_entry hφ hε) (posDef_deformedMetricMatrix φ ε) := by
  rw [deformedMetric]

/-- Explicit coordinate formula for `g_ε(v, w)`:
`(1 + φ² e^{2ε}) v_x w_x - φ e^{2ε} v_x w_u - φ e^{2ε} v_u w_x + e^{2ε} v_u w_u`. -/
theorem deformedMetric_inner (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε) (p : U) (v w : TangentSpace I2 p) :
    (deformedMetric φ hφ ε hε).inner p v w =
      (1 + φ p ^ 2 * Real.exp (2 * ε p)) *
          coordX (tangentSpaceCastModel I2 p v) * coordX (tangentSpaceCastModel I2 p w) -
        φ p * Real.exp (2 * ε p) *
          coordX (tangentSpaceCastModel I2 p v) * coordU (tangentSpaceCastModel I2 p w) -
        φ p * Real.exp (2 * ε p) *
          coordU (tangentSpaceCastModel I2 p v) * coordX (tangentSpaceCastModel I2 p w) +
        Real.exp (2 * ε p) *
          coordU (tangentSpaceCastModel I2 p v) * coordU (tangentSpaceCastModel I2 p w) := by
  rw [deformedMetric_def, openMatrixRiemannianMetric_inner]
  simp only [Fin.sum_univ_two, deformedMetricMatrix_zero_zero, deformedMetricMatrix_zero_one,
    deformedMetricMatrix_one_zero, deformedMetricMatrix_one_one, coordX_def, coordU_def]
  ring

/-- The associated smooth Riemannian metric `g` on `U` (Definition 3.1). -/
def assocMetric (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) :
    ContMDiffRiemannianMetric I2 ∞ Plane (fun p : U ↦ TangentSpace I2 p) :=
  openMatrixRiemannianMetric (assocMetricMatrix φ)
    (contMDiff_assocMetricMatrix_entry hφ) (posDef_assocMetricMatrix φ)

theorem assocMetric_def (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) :
    assocMetric φ hφ =
      openMatrixRiemannianMetric (assocMetricMatrix φ)
        (contMDiff_assocMetricMatrix_entry hφ) (posDef_assocMetricMatrix φ) := by
  rw [assocMetric]

/-- Explicit coordinate formula for `g(v, w)` (Definition 3.1, equations (11)-(12)):
`(1 + φ²) v_x w_x - φ v_x w_u - φ v_u w_x + v_u w_u`. -/
theorem assocMetric_inner (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (p : U) (v w : TangentSpace I2 p) :
    (assocMetric φ hφ).inner p v w =
      (1 + φ p ^ 2) *
          coordX (tangentSpaceCastModel I2 p v) * coordX (tangentSpaceCastModel I2 p w) -
        φ p * coordX (tangentSpaceCastModel I2 p v) * coordU (tangentSpaceCastModel I2 p w) -
        φ p * coordU (tangentSpaceCastModel I2 p v) * coordX (tangentSpaceCastModel I2 p w) +
        coordU (tangentSpaceCastModel I2 p v) * coordU (tangentSpaceCastModel I2 p w) := by
  rw [assocMetric_def, openMatrixRiemannianMetric_inner]
  simp only [Fin.sum_univ_two, assocMetricMatrix_zero_zero, assocMetricMatrix_zero_one,
    assocMetricMatrix_one_zero, assocMetricMatrix_one_one, coordX_def, coordU_def]
  ring

/-- **Remark 4.2**: the member `g_0` of the deformed metric family corresponding to `ε = 0` is
the associated metric `g`. -/
@[simp]
theorem deformedMetric_zero (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) :
    deformedMetric φ hφ (fun _ ↦ 0) contMDiff_const = assocMetric φ hφ := by
  apply contMDiffRiemannianMetric_ext; intro p v w
  rw [deformedMetric_inner, assocMetric_inner]
  simp

/-- The deformed surface `S_ε = (U, g_ε)` as a smooth Riemannian 2-manifold. -/
abbrev DeformedSurface (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε) : Type :=
  TauCeti.WithMetric (deformedMetric φ hφ ε hε)

/-- The associated surface `S = (U, g)` of Definition 3.1 as a smooth Riemannian 2-manifold. -/
abbrev AssocSurface (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) : Type :=
  TauCeti.WithMetric (assocMetric φ hφ)

/-! ### Orthonormal Frames, Dual Coframes, Connection Forms, and Curvature -/

/-- The unit vector field `e^{-\varepsilon} ∂_u` on `U`. -/
def scaledPartialUField (ε : U → ℝ) (p : U) : TangentSpace I2 p :=
  Real.exp (-ε p) • partialUField U p

theorem scaledPartialUField_def (ε : U → ℝ) (p : U) :
    scaledPartialUField ε p = Real.exp (-ε p) • partialUField U p := by
  rw [scaledPartialUField]

@[simp]
theorem scaledPartialUField_zero (p : U) :
    scaledPartialUField (0 : U → ℝ) p = partialUField U p := by
  simp [scaledPartialUField_def]

theorem contMDiff_scaledPartialUField {ε : U → ℝ} (hε : ContMDiff I2 𝓘(ℝ) ∞ ε) :
    ContMDiff I2 I2.tangent ∞ (fun p : U ↦ (scaledPartialUField ε p : TangentBundle I2 U)) := by
  rw [show scaledPartialUField ε = fun p : U ↦ Real.exp (-ε p) • partialUField U p from
    funext (scaledPartialUField_def ε)]
  exact (Real.contDiff_exp.contMDiff.comp hε.neg).smul_section (contMDiff_partialUField U)

/-- The associated ODE vector field `A` lifted to the deformed surface `S_ε`. -/
def deformedVecA (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε) :
    Π p : DeformedSurface φ hφ ε hε, TangentSpace I2 p :=
  liftVecField (deformedMetric φ hφ ε hε) (odeVecField φ)

theorem deformedVecA_def (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε) :
    deformedVecA φ hφ ε hε = liftVecField (deformedMetric φ hφ ε hε) (odeVecField φ) := by
  rw [deformedVecA]

/-- The second orthonormal frame vector field `e^{-\varepsilon} ∂_u` lifted to `S_ε`. -/
def deformedVecE2 (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε) :
    Π p : DeformedSurface φ hφ ε hε, TangentSpace I2 p :=
  liftVecField (deformedMetric φ hφ ε hε) (scaledPartialUField ε)

theorem deformedVecE2_def (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε) :
    deformedVecE2 φ hφ ε hε =
      liftVecField (deformedMetric φ hφ ε hε) (scaledPartialUField ε) := by
  rw [deformedVecE2]

/-- The associated ODE vector field `A` lifted to the associated surface `S`. -/
def assocVecA (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) :
    Π p : AssocSurface φ hφ, TangentSpace I2 p :=
  liftVecField (assocMetric φ hφ) (odeVecField φ)

theorem assocVecA_def (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) :
    assocVecA φ hφ = liftVecField (assocMetric φ hφ) (odeVecField φ) := by
  rw [assocVecA]

/-- The vertical coordinate vector field `∂_u` lifted to the associated surface `S`. -/
def assocVecU (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) :
    Π p : AssocSurface φ hφ, TangentSpace I2 p :=
  liftVecField (assocMetric φ hφ) (partialUField U)

theorem assocVecU_def (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) :
    assocVecU φ hφ = liftVecField (assocMetric φ hφ) (partialUField U) := by
  rw [assocVecU]

/-- Inner product `g_ε(V, A) = V^x = dx(V)` on `U`. -/
theorem deformedMetric_inner_odeVecField_right (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε) (p : U) (v : TangentSpace I2 p) :
    (deformedMetric φ hφ ε hε).inner p v (odeVecField φ p) =
      coordX (tangentSpaceCastModel I2 p v) := by
  rw [deformedMetric_inner, coordX_odeVecField, coordU_odeVecField]; ring

/-- Inner product `g_ε(V, e^{-ε} ∂_u) = e^ε (V^u - φ V^x) = e^ε ω(V)` on `U`. -/
theorem deformedMetric_inner_scaledPartialUField_right (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε) (p : U) (v : TangentSpace I2 p) :
    (deformedMetric φ hφ ε hε).inner p v (scaledPartialUField ε p) =
      Real.exp (ε p) * (odeForm φ hφ).1 p ![v] := by
  rw [deformedMetric_inner, scaledPartialUField_def, map_smul, partialUField_apply,
    coordX_smul, coordU_smul, coordX_basisU, coordU_basisU, odeForm_apply]
  have hexp : Real.exp (2 * ε p) * Real.exp (-ε p) = Real.exp (ε p) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    (1 + φ p ^ 2 * Real.exp (2 * ε p)) * coordX (tangentSpaceCastModel I2 p v) *
          (Real.exp (-ε p) * 0) -
        φ p * Real.exp (2 * ε p) * coordX (tangentSpaceCastModel I2 p v) *
          (Real.exp (-ε p) * 1) -
        φ p * Real.exp (2 * ε p) * coordU (tangentSpaceCastModel I2 p v) *
          (Real.exp (-ε p) * 0) +
        Real.exp (2 * ε p) * coordU (tangentSpaceCastModel I2 p v) *
          (Real.exp (-ε p) * 1)
      = (-φ p * coordX (tangentSpaceCastModel I2 p v) +
          coordU (tangentSpaceCastModel I2 p v)) *
            (Real.exp (2 * ε p) * Real.exp (-ε p)) := by ring
    _ = Real.exp (ε p) * (-φ p * coordX (tangentSpaceCastModel I2 p v) +
          coordU (tangentSpaceCastModel I2 p v)) := by rw [hexp]; ring

/-- Inner product `g(v, A) = v^x = dx(v)` on `U`. -/
theorem assocMetric_inner_odeVecField_right (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (p : U) (v : TangentSpace I2 p) :
    (assocMetric φ hφ).inner p v (odeVecField φ p) = coordX (tangentSpaceCastModel I2 p v) := by
  rw [← deformedMetric_zero]
  exact deformedMetric_inner_odeVecField_right φ hφ (fun _ ↦ 0) contMDiff_const p v

/-- Inner product `g(v, ∂_u) = v^u - φ v^x = ω(v)` on `U`. -/
theorem assocMetric_inner_partialUField_right (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (p : U) (v : TangentSpace I2 p) :
    (assocMetric φ hφ).inner p v (partialUField U p) = (odeForm φ hφ).1 p ![v] := by
  have hs0 : scaledPartialUField (fun _ : U ↦ (0 : ℝ)) p = partialUField U p := by
    simp [scaledPartialUField_def]
  rw [← deformedMetric_zero, ← hs0]
  simpa using deformedMetric_inner_scaledPartialUField_right φ hφ (fun _ ↦ 0) contMDiff_const p v

/-- `{A, e^{-ε} ∂_u}` is a global smooth orthonormal frame on `S_ε`. -/
theorem isGlobalOrthonormalFrame_deformed (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε) :
    IsGlobalOrthonormalFrame (deformedVecA φ hφ ε hε) (deformedVecE2 φ hφ ε hε) where
  smooth_fst := contMDiff_liftVecField _ (contMDiff_odeVecField hφ)
  smooth_snd := contMDiff_liftVecField _ (contMDiff_scaledPartialUField hε)
  orthonormal p := by
    have h11 : ⟪deformedVecA φ hφ ε hε p, deformedVecA φ hφ ε hε p⟫_ℝ = 1 := by
      rw [deformedVecA_def, inner_liftVecField, deformedMetric_inner_odeVecField_right,
        coordX_odeVecField]
    have h12 : ⟪deformedVecA φ hφ ε hε p, deformedVecE2 φ hφ ε hε p⟫_ℝ = 0 := by
      rw [deformedVecA_def, deformedVecE2_def, inner_liftVecField,
        deformedMetric_inner_scaledPartialUField_right, odeForm_odeVecField, mul_zero]
    have h22 : ⟪deformedVecE2 φ hφ ε hε p, deformedVecE2 φ hφ ε hε p⟫_ℝ = 1 := by
      rw [deformedVecE2_def, inner_liftVecField, deformedMetric_inner_scaledPartialUField_right,
        scaledPartialUField_def, odeForm_apply, map_smul, partialUField_apply, coordX_smul,
        coordU_smul, coordX_basisU, coordU_basisU]
      have hexp : Real.exp (ε p.ofWithMetric) * Real.exp (-ε p.ofWithMetric) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc Real.exp (ε p.ofWithMetric) * (-φ p.ofWithMetric * (Real.exp (-ε p.ofWithMetric) * 0) +
              Real.exp (-ε p.ofWithMetric) * 1)
          = Real.exp (ε p.ofWithMetric) * Real.exp (-ε p.ofWithMetric) := by ring
        _ = 1 := hexp
    refine orthonormal_iff_ite.2 fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · exact h11
    · exact h12
    · exact (real_inner_comm _ _).trans h12
    · exact h22

/-- **Remark 3.2(a)**: `‖A‖ = 1` everywhere on `S_ε`. -/
@[simp]
theorem norm_deformedVecA (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε) (p : DeformedSurface φ hφ ε hε) :
    ‖deformedVecA φ hφ ε hε p‖ = 1 :=
  ((isGlobalOrthonormalFrame_deformed φ hφ ε hε).orthonormal p).1 0

@[simp]
theorem norm_deformedVecE2 (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε) (p : DeformedSurface φ hφ ε hε) :
    ‖deformedVecE2 φ hφ ε hε p‖ = 1 :=
  ((isGlobalOrthonormalFrame_deformed φ hφ ε hε).orthonormal p).1 1

/-- `{A, ∂_u}` is a global smooth orthonormal frame on `S` (Remark 3.2). -/
theorem isGlobalOrthonormalFrame_assoc (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) :
    IsGlobalOrthonormalFrame (assocVecA φ hφ) (assocVecU φ hφ) where
  smooth_fst := contMDiff_liftVecField _ (contMDiff_odeVecField hφ)
  smooth_snd := contMDiff_liftVecField _ (contMDiff_partialUField U)
  orthonormal p := by
    have h11 : ⟪assocVecA φ hφ p, assocVecA φ hφ p⟫_ℝ = 1 := by
      rw [assocVecA_def, inner_liftVecField, assocMetric_inner_odeVecField_right,
        coordX_odeVecField]
    have h12 : ⟪assocVecA φ hφ p, assocVecU φ hφ p⟫_ℝ = 0 := by
      rw [assocVecA_def, assocVecU_def, inner_liftVecField,
        assocMetric_inner_partialUField_right, odeForm_odeVecField]
    have h22 : ⟪assocVecU φ hφ p, assocVecU φ hφ p⟫_ℝ = 1 := by
      rw [assocVecU_def, inner_liftVecField, assocMetric_inner_partialUField_right,
        odeForm_partialUField]
    refine orthonormal_iff_ite.2 fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · exact h11
    · exact h12
    · exact (real_inner_comm _ _).trans h12
    · exact h22

/-- **Remark 3.2(a)**: `‖A‖ = 1` everywhere on the associated surface `S`. -/
@[simp]
theorem norm_assocVecA (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) (p : AssocSurface φ hφ) :
    ‖assocVecA φ hφ p‖ = 1 :=
  ((isGlobalOrthonormalFrame_assoc φ hφ).orthonormal p).1 0

/-- **Remark 3.2(b)**: `A` and `∂_u` are orthogonal everywhere on `S`. -/
@[simp]
theorem inner_assocVecA_assocVecU (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (p : AssocSurface φ hφ) :
    ⟪assocVecA φ hφ p, assocVecU φ hφ p⟫_ℝ = 0 :=
  ((isGlobalOrthonormalFrame_assoc φ hφ).orthonormal p).2 (by decide : (0 : Fin 2) ≠ 1)

/-- `‖∂_u‖ = 1` everywhere on the associated surface `S`. -/
@[simp]
theorem norm_assocVecU (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) (p : AssocSurface φ hφ) :
    ‖assocVecU φ hφ p‖ = 1 :=
  ((isGlobalOrthonormalFrame_assoc φ hφ).orthonormal p).1 1

/-- Dual coframe `ω_ε^1 = dx` on `S_ε` (equation (27)). -/
theorem dualCoframe1_deformed_apply (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε) (p : DeformedSurface φ hφ ε hε)
    (v : TangentSpace I2 p) :
    (dualCoframe1 (isGlobalOrthonormalFrame_deformed φ hφ ε hε)).1 p ![v] =
      (dxForm U).1 p.ofWithMetric
        ![mfderiv I2 I2 (TauCeti.WithMetric.ofWithMetric : DeformedSurface φ hφ ε hε → U) p v] := by
  rw [dualCoframe1_apply, deformedVecA_def, TauCeti.WithMetric.inner_def,
    mfderiv_ofWithMetric_liftVecField, deformedMetric_inner_odeVecField_right, dxForm_apply]

/-- Dual coframe `ω_ε^2 = -e^ε φ dx + e^ε du = e^ε ω` on `S_ε` (equation (27)). -/
theorem dualCoframe2_deformed_apply (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε) (p : DeformedSurface φ hφ ε hε)
    (v : TangentSpace I2 p) :
    (dualCoframe2 (isGlobalOrthonormalFrame_deformed φ hφ ε hε)).1 p ![v] =
      Real.exp (ε p.ofWithMetric) * (odeForm φ hφ).1 p.ofWithMetric
        ![mfderiv I2 I2 (TauCeti.WithMetric.ofWithMetric : DeformedSurface φ hφ ε hε → U) p v] := by
  rw [dualCoframe2_apply, deformedVecE2_def, TauCeti.WithMetric.inner_def,
    mfderiv_ofWithMetric_liftVecField, deformedMetric_inner_scaledPartialUField_right]

/-- Dual coframe `ω^1 = dx` on `S`. -/
theorem dualCoframe1_assoc_apply (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (p : AssocSurface φ hφ) (v : TangentSpace I2 p) :
    (dualCoframe1 (isGlobalOrthonormalFrame_assoc φ hφ)).1 p ![v] =
      (dxForm U).1 p.ofWithMetric
        ![mfderiv I2 I2 (TauCeti.WithMetric.ofWithMetric : AssocSurface φ hφ → U) p v] := by
  rw [dualCoframe1_apply, assocVecA_def, TauCeti.WithMetric.inner_def,
    mfderiv_ofWithMetric_liftVecField, assocMetric_inner_odeVecField_right, dxForm_apply]

/-- Dual coframe `ω^2 = -φ dx + du = ω` on `S`. -/
theorem dualCoframe2_assoc_apply (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (p : AssocSurface φ hφ) (v : TangentSpace I2 p) :
    (dualCoframe2 (isGlobalOrthonormalFrame_assoc φ hφ)).1 p ![v] =
      (odeForm φ hφ).1 p.ofWithMetric
        ![mfderiv I2 I2 (TauCeti.WithMetric.ofWithMetric : AssocSurface φ hφ → U) p v] := by
  rw [dualCoframe2_apply, assocVecU_def, TauCeti.WithMetric.inner_def,
    mfderiv_ofWithMetric_liftVecField, assocMetric_inner_partialUField_right]

/-- Auxiliary function `Δ_ε = A(ε) + φ_u` of Section 4. -/
def deformedDelta (φ ε : U → ℝ) (p : U) : ℝ :=
  dirDeriv (odeVecField φ) ε p + dirDeriv (partialUField U) φ p

theorem deformedDelta_def (φ ε : U → ℝ) (p : U) :
    deformedDelta φ ε p = dirDeriv (odeVecField φ) ε p + dirDeriv (partialUField U) φ p := by
  rw [deformedDelta]

@[simp]
theorem deformedDelta_apply (φ ε : U → ℝ) (p : U) :
    deformedDelta φ ε p = dirDeriv (odeVecField φ) ε p + dirDeriv (partialUField U) φ p := by
  rw [deformedDelta_def]

theorem deformedDelta_zero (φ : U → ℝ) (p : U) :
    deformedDelta φ 0 p = dirDeriv (partialUField U) φ p := by
  rw [deformedDelta_def]
  change dirDeriv (odeVecField φ) (fun _ : U ↦ (0 : ℝ)) p + dirDeriv (partialUField U) φ p = _
  rw [dirDeriv_const, zero_add]

theorem contMDiff_deformedDelta {φ ε : U → ℝ}
    (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε) :
    ContMDiff I2 𝓘(ℝ) ∞ (deformedDelta φ ε) := by
  rw [show deformedDelta φ ε = fun p : U ↦
      dirDeriv (odeVecField φ) ε p + dirDeriv (partialUField U) φ p from
    funext (deformedDelta_def φ ε)]
  exact (contMDiff_dirDeriv (contMDiff_odeVecField hφ) (by simpa using hε)).add
    (contMDiff_dirDeriv (contMDiff_partialUField U) (by simpa using hφ))

/-- Lie bracket `[A, e^{-ε} ∂_u] = -Δ_ε (e^{-ε} ∂_u)` on `U`. -/
theorem mlieBracket_odeVecField_scaledPartialUField (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε) (p : U) :
    mlieBracket I2 (odeVecField φ) (scaledPartialUField ε) p =
      -deformedDelta φ ε p • scaledPartialUField ε p := by
  have hA_sm := contMDiff_odeVecField hφ
  have he_sm := contMDiff_scaledPartialUField hε
  apply (tangentSpaceCastModel I2 p).injective
  ext i; fin_cases i
  · change coordX (tangentSpaceCastModel I2 p
        (mlieBracket I2 (odeVecField φ) (scaledPartialUField ε) p)) =
      coordX (tangentSpaceCastModel I2 p (-deformedDelta φ ε p • scaledPartialUField ε p))
    rw [coordX_mlieBracket hA_sm he_sm p]
    simp [scaledPartialUField_def, dirDeriv_const]
  · change coordU (tangentSpaceCastModel I2 p
        (mlieBracket I2 (odeVecField φ) (scaledPartialUField ε) p)) =
      coordU (tangentSpaceCastModel I2 p (-deformedDelta φ ε p • scaledPartialUField ε p))
    rw [coordU_mlieBracket hA_sm he_sm p]
    have hfun : (fun q : U ↦ coordU (tangentSpaceCastModel I2 q (scaledPartialUField ε q))) =
        fun q : U ↦ Real.exp (-ε q) := by
      funext q; simp [scaledPartialUField_def]
    have hdirA : dirDeriv (odeVecField φ) (fun q : U ↦ Real.exp (-ε q)) p =
        -Real.exp (-ε p) * dirDeriv (odeVecField φ) ε p := by
      have h1 := dirDeriv_exp (odeVecField φ) (hε.neg.mdifferentiable (by simp) p)
      rw [dirDeriv_neg] at h1; linarith
    have hdirE : dirDeriv (scaledPartialUField ε) φ p =
        Real.exp (-ε p) * dirDeriv (partialUField U) φ p := by
      rw [show scaledPartialUField ε = fun q : U ↦ Real.exp (-ε q) • partialUField U q from
        funext (scaledPartialUField_def ε)]
      exact dirDeriv_smul_field (fun q : U ↦ Real.exp (-ε q)) (partialUField U) φ p
    rw [hfun, show (fun q : U ↦ coordU (tangentSpaceCastModel I2 q (odeVecField φ q))) = φ from
      funext (coordU_odeVecField φ), hdirA, hdirE]
    simp only [map_smul, scaledPartialUField_def, partialUField_apply,
      coordU_smul, coordU_basisU, mul_one, deformedDelta_apply]
    ring

/-- Lie bracket `[A, ∂_u] = -φ_u ∂_u` on `U`. -/
theorem mlieBracket_odeVecField_partialUField (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) (p : U) :
    mlieBracket I2 (odeVecField φ) (partialUField U) p =
      -dirDeriv (partialUField U) φ p • partialUField U p := by
  have h := mlieBracket_odeVecField_scaledPartialUField φ hφ (fun _ ↦ 0) contMDiff_const p
  have hs0 : scaledPartialUField (fun _ : U ↦ (0 : ℝ)) = partialUField U := by
    funext q; simp [scaledPartialUField_def]
  have hd0 : deformedDelta φ (fun _ : U ↦ (0 : ℝ)) p = dirDeriv (partialUField U) φ p := by
    rw [deformedDelta_def, dirDeriv_const, zero_add]
  rw [hs0, hd0] at h
  exact h

/-- First structure coefficient `T^1_{12} = 0` on `S_ε` (`dω_ε^1 = 0`). -/
@[simp]
theorem T12_1_deformed (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε) (p : DeformedSurface φ hφ ε hε) :
    T12_1 (isGlobalOrthonormalFrame_deformed φ hφ ε hε) p = 0 := by
  rw [T12_1_eq_neg_inner_mlieBracket, deformedVecA_def, deformedVecE2_def,
    mlieBracket_liftVecField _ ((contMDiff_odeVecField hφ).mdifferentiable (by simp) _)
      ((contMDiff_scaledPartialUField hε).mdifferentiable (by simp) _)]
  have hbr : liftVecField (deformedMetric φ hφ ε hε)
      (mlieBracket I2 (odeVecField φ) (scaledPartialUField ε)) p =
      (-deformedDelta φ ε p.ofWithMetric) • deformedVecE2 φ hφ ε hε p := by
    rw [liftVecField_apply, mlieBracket_odeVecField_scaledPartialUField φ hφ ε hε, map_smul,
      deformedVecE2_def, liftVecField_apply]
  rw [hbr, ← deformedVecA_def, real_inner_smul_left]
  have horth : ⟪deformedVecE2 φ hφ ε hε p, deformedVecA φ hφ ε hε p⟫_ℝ = 0 :=
    ((isGlobalOrthonormalFrame_deformed φ hφ ε hε).orthonormal p).2 (by decide : (1 : Fin 2) ≠ 0)
  rw [horth, mul_zero, neg_zero]

/-- Second structure coefficient `T^2_{12} = Δ_ε` on `S_ε` (`dω_ε^2 = Δ_ε ω_ε^1 ∧ ω_ε^2`). -/
@[simp]
theorem T12_2_deformed (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε) (p : DeformedSurface φ hφ ε hε) :
    T12_2 (isGlobalOrthonormalFrame_deformed φ hφ ε hε) p =
      deformedDelta φ ε p.ofWithMetric := by
  rw [T12_2_eq_neg_inner_mlieBracket, deformedVecA_def, deformedVecE2_def,
    mlieBracket_liftVecField _ ((contMDiff_odeVecField hφ).mdifferentiable (by simp) _)
      ((contMDiff_scaledPartialUField hε).mdifferentiable (by simp) _)]
  have hbr : liftVecField (deformedMetric φ hφ ε hε)
      (mlieBracket I2 (odeVecField φ) (scaledPartialUField ε)) p =
      (-deformedDelta φ ε p.ofWithMetric) • deformedVecE2 φ hφ ε hε p := by
    rw [liftVecField_apply, mlieBracket_odeVecField_scaledPartialUField φ hφ ε hε, map_smul,
      deformedVecE2_def, liftVecField_apply]
  rw [hbr, ← deformedVecE2_def, real_inner_smul_left]
  have h22 : ⟪deformedVecE2 φ hφ ε hε p, deformedVecE2 φ hφ ε hε p⟫_ℝ = 1 :=
    inner_self_eq_one_of_norm_eq_one (norm_deformedVecE2 φ hφ ε hε p)
  rw [h22]; ring

/-- Connection `1`-form `Θ^1_2 = -Δ_ε ω_ε^2` on `S_ε` (equation (32)). -/
theorem connectionOneForm12_deformed_apply (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε) (p : DeformedSurface φ hφ ε hε)
    (v : TangentSpace I2 p) :
    (connectionOneForm12 (isGlobalOrthonormalFrame_deformed φ hφ ε hε)).1 p ![v] =
      -deformedDelta φ ε p.ofWithMetric *
        (dualCoframe2 (isGlobalOrthonormalFrame_deformed φ hφ ε hε)).1 p ![v] := by
  rw [connectionOneForm12_eq, T12_1_deformed, T12_2_deformed]; ring

/-- First structure coefficient `T^1_{12} = 0` on `S`. -/
@[simp]
theorem T12_1_assoc (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) (p : AssocSurface φ hφ) :
    T12_1 (isGlobalOrthonormalFrame_assoc φ hφ) p = 0 := by
  rw [T12_1_eq_neg_inner_mlieBracket, assocVecA_def, assocVecU_def,
    mlieBracket_liftVecField _ ((contMDiff_odeVecField hφ).mdifferentiable (by simp) _)
      ((contMDiff_partialUField U).mdifferentiable (by simp) _)]
  have hbr : liftVecField (assocMetric φ hφ)
      (mlieBracket I2 (odeVecField φ) (partialUField U)) p =
      (-dirDeriv (partialUField U) φ p.ofWithMetric) • assocVecU φ hφ p := by
    rw [liftVecField_apply, mlieBracket_odeVecField_partialUField φ hφ, map_smul,
      assocVecU_def, liftVecField_apply]
  have horth : ⟪assocVecU φ hφ p, assocVecA φ hφ p⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans (inner_assocVecA_assocVecU φ hφ p)
  rw [hbr, ← assocVecA_def, real_inner_smul_left, horth, mul_zero, neg_zero]

/-- Second structure coefficient `T^2_{12} = φ_u` on `S`. -/
@[simp]
theorem T12_2_assoc (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) (p : AssocSurface φ hφ) :
    T12_2 (isGlobalOrthonormalFrame_assoc φ hφ) p =
      dirDeriv (partialUField U) φ p.ofWithMetric := by
  rw [T12_2_eq_neg_inner_mlieBracket, assocVecA_def, assocVecU_def,
    mlieBracket_liftVecField _ ((contMDiff_odeVecField hφ).mdifferentiable (by simp) _)
      ((contMDiff_partialUField U).mdifferentiable (by simp) _)]
  have hbr : liftVecField (assocMetric φ hφ)
      (mlieBracket I2 (odeVecField φ) (partialUField U)) p =
      (-dirDeriv (partialUField U) φ p.ofWithMetric) • assocVecU φ hφ p := by
    rw [liftVecField_apply, mlieBracket_odeVecField_partialUField φ hφ, map_smul,
      assocVecU_def, liftVecField_apply]
  rw [hbr, ← assocVecU_def, real_inner_smul_left]
  have h22 : ⟪assocVecU φ hφ p, assocVecU φ hφ p⟫_ℝ = 1 :=
    inner_self_eq_one_of_norm_eq_one (norm_assocVecU φ hφ p)
  rw [h22]; ring

/-- Connection `1`-form `Θ^1_2 = -φ_u ω^2` on `S`. -/
theorem connectionOneForm12_assoc_apply (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (p : AssocSurface φ hφ) (v : TangentSpace I2 p) :
    (connectionOneForm12 (isGlobalOrthonormalFrame_assoc φ hφ)).1 p ![v] =
      -dirDeriv (partialUField U) φ p.ofWithMetric *
        (dualCoframe2 (isGlobalOrthonormalFrame_assoc φ hφ)).1 p ![v] := by
  rw [connectionOneForm12_eq, T12_1_assoc, T12_2_assoc]; ring

/-! ### Covariant Derivatives Along `A` and Geodesic Vector Field Property -/

/-- `∇_A A = 0` on every deformed surface `S_ε`. -/
theorem covDerivVec_deformedVecA_self (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε) (p : DeformedSurface φ hφ ε hε) :
    covDerivVec (deformedVecA φ hφ ε hε) (deformedVecA φ hφ ε hε) p = 0 := by
  let hF := isGlobalOrthonormalFrame_deformed φ hφ ε hε
  obtain ⟨hc1, hc2⟩ := covDerivVec_components hF hF.smooth_fst hF.smooth_fst p
  have hx1_f : (fun q ↦ ⟪deformedVecA φ hφ ε hε q, deformedVecA φ hφ ε hε q⟫_ℝ) =
      fun _ ↦ (1 : ℝ) :=
    funext fun q ↦ inner_self_eq_one_of_norm_eq_one (norm_deformedVecA φ hφ ε hε q)
  have hx2_f : (fun q ↦ ⟪deformedVecA φ hφ ε hε q, deformedVecE2 φ hφ ε hε q⟫_ℝ) =
      fun _ ↦ (0 : ℝ) :=
    funext fun q ↦ (hF.orthonormal q).2 (by decide : (0 : Fin 2) ≠ 1)
  have hx2_p : ⟪deformedVecA φ hφ ε hε p, deformedVecE2 φ hφ ε hε p⟫_ℝ = 0 := congrFun hx2_f p
  dsimp only at hc1 hc2
  rw [hx1_f, mvfderiv_const (c := (1 : ℝ)), zero_apply, hx2_p] at hc1
  rw [hx2_f, mvfderiv_const (c := (0 : ℝ)), zero_apply, T12_1_deformed, hx2_p] at hc2
  have h1 : ⟪covDerivVec (deformedVecA φ hφ ε hε) (deformedVecA φ hφ ε hε) p,
      deformedVecA φ hφ ε hε p⟫_ℝ = 0 := by linarith
  have h2 : ⟪covDerivVec (deformedVecA φ hφ ε hε) (deformedVecA φ hφ ε hε) p,
      deformedVecE2 φ hφ ε hε p⟫_ℝ = 0 := by linarith
  rw [frame_repr hF p (covDerivVec (deformedVecA φ hφ ε hε) (deformedVecA φ hφ ε hε) p),
      h1, h2, zero_smul, zero_smul, add_zero]

/-- **Proposition 4.5** (`geodesicDef`): `A` is a geodesic vector field on every deformed surface
`S_ε`. -/
theorem odeVecField_isGeodesicVecField_deformed (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε) :
    IsGeodesicVecField (DeformedSurface φ hφ ε hε) (deformedVecA φ hφ ε hε) where
  smooth := (isGlobalOrthonormalFrame_deformed φ hφ ε hε).smooth_fst
  covDeriv_self_eq_zero p := covDerivVec_deformedVecA_self φ hφ ε hε p

/-- `∇_A (e^{-ε} ∂_u) = 0` on every deformed surface `S_ε`. -/
theorem covDerivVec_deformedVecA_deformedVecE2 (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε) (p : DeformedSurface φ hφ ε hε) :
    covDerivVec (deformedVecA φ hφ ε hε) (deformedVecE2 φ hφ ε hε) p = 0 := by
  let hF := isGlobalOrthonormalFrame_deformed φ hφ ε hε
  obtain ⟨hc1, hc2⟩ := covDerivVec_components hF hF.smooth_fst hF.smooth_snd p
  have hx2 : ⟪deformedVecA φ hφ ε hε p, deformedVecE2 φ hφ ε hε p⟫_ℝ = 0 :=
    (hF.orthonormal p).2 (by decide : (0 : Fin 2) ≠ 1)
  have hy1_f : (fun q ↦ ⟪deformedVecE2 φ hφ ε hε q, deformedVecA φ hφ ε hε q⟫_ℝ) =
      fun _ ↦ (0 : ℝ) :=
    funext fun q ↦ (hF.orthonormal q).2 (by decide : (1 : Fin 2) ≠ 0)
  have hy2_f : (fun q ↦ ⟪deformedVecE2 φ hφ ε hε q, deformedVecE2 φ hφ ε hε q⟫_ℝ) =
      fun _ ↦ (1 : ℝ) :=
    funext fun q ↦ inner_self_eq_one_of_norm_eq_one (norm_deformedVecE2 φ hφ ε hε q)
  have hy1_p : ⟪deformedVecE2 φ hφ ε hε p, deformedVecA φ hφ ε hε p⟫_ℝ = 0 := congrFun hy1_f p
  dsimp only at hc1 hc2
  rw [hy1_f, mvfderiv_const (c := (0 : ℝ)), zero_apply, T12_1_deformed, hx2] at hc1
  rw [hy2_f, mvfderiv_const (c := (1 : ℝ)), zero_apply, hy1_p] at hc2
  have h1 : ⟪covDerivVec (deformedVecA φ hφ ε hε) (deformedVecE2 φ hφ ε hε) p,
      deformedVecA φ hφ ε hε p⟫_ℝ = 0 := by linarith
  have h2 : ⟪covDerivVec (deformedVecA φ hφ ε hε) (deformedVecE2 φ hφ ε hε) p,
      deformedVecE2 φ hφ ε hε p⟫_ℝ = 0 := by linarith
  rw [frame_repr hF p (covDerivVec (deformedVecA φ hφ ε hε) (deformedVecE2 φ hφ ε hε) p),
      h1, h2, zero_smul, zero_smul, add_zero]

/-- `∇_A A = 0` on the associated surface `S`. -/
theorem covDerivVec_assocVecA_self (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (p : AssocSurface φ hφ) :
    covDerivVec (assocVecA φ hφ) (assocVecA φ hφ) p = 0 := by
  let hF := isGlobalOrthonormalFrame_assoc φ hφ
  obtain ⟨hc1, hc2⟩ := covDerivVec_components hF hF.smooth_fst hF.smooth_fst p
  have hx1_f : (fun q ↦ ⟪assocVecA φ hφ q, assocVecA φ hφ q⟫_ℝ) = fun _ ↦ (1 : ℝ) :=
    funext fun q ↦ inner_self_eq_one_of_norm_eq_one (norm_assocVecA φ hφ q)
  have hx2_f : (fun q ↦ ⟪assocVecA φ hφ q, assocVecU φ hφ q⟫_ℝ) = fun _ ↦ (0 : ℝ) :=
    funext fun q ↦ inner_assocVecA_assocVecU φ hφ q
  have hx2_p : ⟪assocVecA φ hφ p, assocVecU φ hφ p⟫_ℝ = 0 := inner_assocVecA_assocVecU φ hφ p
  dsimp only at hc1 hc2
  rw [hx1_f, mvfderiv_const (c := (1 : ℝ)), zero_apply, hx2_p] at hc1
  rw [hx2_f, mvfderiv_const (c := (0 : ℝ)), zero_apply, T12_1_assoc, hx2_p] at hc2
  have h1 : ⟪covDerivVec (assocVecA φ hφ) (assocVecA φ hφ) p, assocVecA φ hφ p⟫_ℝ = 0 := by
    linarith
  have h2 : ⟪covDerivVec (assocVecA φ hφ) (assocVecA φ hφ) p, assocVecU φ hφ p⟫_ℝ = 0 := by
    linarith
  rw [frame_repr hF p (covDerivVec (assocVecA φ hφ) (assocVecA φ hφ) p),
    h1, h2, zero_smul, zero_smul, add_zero]

/-- **Remark 3.4** (part 1): `A` is a geodesic vector field on the associated surface `S`. -/
theorem odeVecField_isGeodesicVecField_assoc (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ) :
    IsGeodesicVecField (AssocSurface φ hφ) (assocVecA φ hφ) where
  smooth := (isGlobalOrthonormalFrame_assoc φ hφ).smooth_fst
  covDeriv_self_eq_zero p := covDerivVec_assocVecA_self φ hφ p

/-- `∇_A ∂_u = 0` on the associated surface `S`. -/
theorem covDerivVec_assocVecA_assocVecU (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (p : AssocSurface φ hφ) :
    covDerivVec (assocVecA φ hφ) (assocVecU φ hφ) p = 0 := by
  let hF := isGlobalOrthonormalFrame_assoc φ hφ
  obtain ⟨hc1, hc2⟩ := covDerivVec_components hF hF.smooth_fst hF.smooth_snd p
  have hx2 : ⟪assocVecA φ hφ p, assocVecU φ hφ p⟫_ℝ = 0 := inner_assocVecA_assocVecU φ hφ p
  have hy1_f : (fun q ↦ ⟪assocVecU φ hφ q, assocVecA φ hφ q⟫_ℝ) = fun _ ↦ (0 : ℝ) :=
    funext fun q ↦ (real_inner_comm _ _).trans (inner_assocVecA_assocVecU φ hφ q)
  have hy2_f : (fun q ↦ ⟪assocVecU φ hφ q, assocVecU φ hφ q⟫_ℝ) = fun _ ↦ (1 : ℝ) :=
    funext fun q ↦ inner_self_eq_one_of_norm_eq_one (norm_assocVecU φ hφ q)
  have hy1_p : ⟪assocVecU φ hφ p, assocVecA φ hφ p⟫_ℝ = 0 := congrFun hy1_f p
  dsimp only at hc1 hc2
  rw [hy1_f, mvfderiv_const (c := (0 : ℝ)), zero_apply, T12_1_assoc, hx2] at hc1
  rw [hy2_f, mvfderiv_const (c := (1 : ℝ)), zero_apply, hy1_p] at hc2
  have h1 : ⟪covDerivVec (assocVecA φ hφ) (assocVecU φ hφ) p, assocVecA φ hφ p⟫_ℝ = 0 := by
    linarith
  have h2 : ⟪covDerivVec (assocVecA φ hφ) (assocVecU φ hφ) p, assocVecU φ hφ p⟫_ℝ = 0 := by
    linarith
  rw [frame_repr hF p (covDerivVec (assocVecA φ hφ) (assocVecU φ hφ) p),
    h1, h2, zero_smul, zero_smul, add_zero]

/-- First covariant derivative along `A` of `σ A + δ e^{-ε} ∂_u` on `S_ε`:
`∇_A (σ A + δ e^{-ε} ∂_u) = A(σ) A + A(δ) e^{-ε} ∂_u`. -/
theorem covDerivVec_deformedVecA_linearComb (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε) {σ δ : U → ℝ}
    (hσ : ContMDiff I2 𝓘(ℝ) ∞ σ) (hδ : ContMDiff I2 𝓘(ℝ) ∞ δ)
    (p : DeformedSurface φ hφ ε hε) :
    let g := deformedMetric φ hφ ε hε
    covDerivVec (deformedVecA φ hφ ε hε)
        (fun q ↦ liftScalar g σ q • deformedVecA φ hφ ε hε q +
          liftScalar g δ q • deformedVecE2 φ hφ ε hε q) p =
      dirDeriv (odeVecField φ) σ p.ofWithMetric • deformedVecA φ hφ ε hε p +
        dirDeriv (odeVecField φ) δ p.ofWithMetric • deformedVecE2 φ hφ ε hε p := by
  intro g
  let S := DeformedSurface φ hφ ε hε
  let hF := isGlobalOrthonormalFrame_deformed φ hφ ε hε
  have hσ_l := contMDiff_liftScalar g hσ
  have hδ_l := contMDiff_liftScalar g hδ
  let Y : Π q : S, TangentSpace I2 q :=
    fun q ↦ liftScalar g σ q • deformedVecA φ hφ ε hε q +
      liftScalar g δ q • deformedVecE2 φ hφ ε hε q
  have hY_sm : ContMDiff I2 I2.tangent ∞ (fun q : S ↦ (Y q : TangentBundle I2 S)) :=
    (hσ_l.smul_section hF.smooth_fst).add_section (hδ_l.smul_section hF.smooth_snd)
  obtain ⟨hc1, hc2⟩ := covDerivVec_components hF hF.smooth_fst hY_sm p
  have hx1 : ⟪deformedVecA φ hφ ε hε p, deformedVecA φ hφ ε hε p⟫_ℝ = 1 :=
    inner_self_eq_one_of_norm_eq_one (norm_deformedVecA φ hφ ε hε p)
  have hx2 : ⟪deformedVecA φ hφ ε hε p, deformedVecE2 φ hφ ε hε p⟫_ℝ = 0 :=
    (hF.orthonormal p).2 (by decide : (0 : Fin 2) ≠ 1)
  have hy1 : (fun q ↦ ⟪Y q, deformedVecA φ hφ ε hε q⟫_ℝ) = liftScalar g σ := by
    funext q
    have h11 : ⟪deformedVecA φ hφ ε hε q, deformedVecA φ hφ ε hε q⟫_ℝ = 1 :=
      inner_self_eq_one_of_norm_eq_one (norm_deformedVecA φ hφ ε hε q)
    have h21 : ⟪deformedVecE2 φ hφ ε hε q, deformedVecA φ hφ ε hε q⟫_ℝ = 0 :=
      (hF.orthonormal q).2 (by decide : (1 : Fin 2) ≠ 0)
    simp only [Y, inner_add_left, real_inner_smul_left, h11, h21, mul_one, mul_zero, add_zero]
  have hy2 : (fun q ↦ ⟪Y q, deformedVecE2 φ hφ ε hε q⟫_ℝ) = liftScalar g δ := by
    funext q
    have h12 : ⟪deformedVecA φ hφ ε hε q, deformedVecE2 φ hφ ε hε q⟫_ℝ = 0 :=
      (hF.orthonormal q).2 (by decide : (0 : Fin 2) ≠ 1)
    have h22 : ⟪deformedVecE2 φ hφ ε hε q, deformedVecE2 φ hφ ε hε q⟫_ℝ = 1 :=
      inner_self_eq_one_of_norm_eq_one (norm_deformedVecE2 φ hφ ε hε q)
    simp only [Y, inner_add_left, real_inner_smul_left, h12, h22, mul_zero, mul_one, zero_add]
  have hdσ : mvfderiv I2 (liftScalar g σ) p (deformedVecA φ hφ ε hε p) =
      dirDeriv (odeVecField φ) σ p.ofWithMetric := by
    rw [deformedVecA_def, mvfderiv_liftScalar_liftVecField, ← dirDeriv_def]
  have hdδ : mvfderiv I2 (liftScalar g δ) p (deformedVecA φ hφ ε hε p) =
      dirDeriv (odeVecField φ) δ p.ofWithMetric := by
    rw [deformedVecA_def, mvfderiv_liftScalar_liftVecField, ← dirDeriv_def]
  dsimp only at hc1 hc2
  rw [hy1, T12_1_deformed, hx1, hx2, hdσ] at hc1
  rw [hy2, T12_1_deformed, hx1, hx2, hdδ] at hc2
  have h1 : ⟪covDerivVec (deformedVecA φ hφ ε hε) Y p, deformedVecA φ hφ ε hε p⟫_ℝ =
      dirDeriv (odeVecField φ) σ p.ofWithMetric := by linarith
  have h2 : ⟪covDerivVec (deformedVecA φ hφ ε hε) Y p, deformedVecE2 φ hφ ε hε p⟫_ℝ =
      dirDeriv (odeVecField φ) δ p.ofWithMetric := by linarith
  rw [frame_repr hF p (covDerivVec (deformedVecA φ hφ ε hε) Y p), h1, h2]

/-! ### Gaussian Curvature of `S_ε` (Prop 4.6) and `S` (Prop 3.13) -/

/-- **Proposition 4.6** (`prop:curvature`): the Gaussian curvature of the deformed surface `S_ε`
is `K_ε = -A(Δ_ε) - Δ_ε²`. -/
theorem gaussianCurvature_deformed (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (ε : U → ℝ) (hε : ContMDiff I2 𝓘(ℝ) ∞ ε) (p : DeformedSurface φ hφ ε hε) :
    gaussianCurvature (DeformedSurface φ hφ ε hε) p =
      -dirDeriv (odeVecField φ) (deformedDelta φ ε) p.ofWithMetric -
        deformedDelta φ ε p.ofWithMetric ^ 2 := by
  let hF := isGlobalOrthonormalFrame_deformed φ hφ ε hε
  let g := deformedMetric φ hφ ε hε
  rw [gaussianCurvature_eq_mextDeriv_connectionOneForm12 hF p,
    TauCeti.SmoothForm.mextDeriv_apply_one
      (hF.smooth_fst.mdifferentiable (by simp) p) (hF.smooth_snd.mdifferentiable (by simp) p)]
  have hΘ2 : (fun q ↦ (connectionOneForm12 hF).1 q ![deformedVecE2 φ hφ ε hε q]) =
      liftScalar g (fun r ↦ -deformedDelta φ ε r) := by
    funext q
    rw [connectionOneForm12_deformed_apply, dualCoframe2_apply]
    have h22 : ⟪deformedVecE2 φ hφ ε hε q, deformedVecE2 φ hφ ε hε q⟫_ℝ = 1 :=
      inner_self_eq_one_of_norm_eq_one (norm_deformedVecE2 φ hφ ε hε q)
    rw [h22, mul_one, liftScalar_apply]
  have hΘ1 : (fun q ↦ (connectionOneForm12 hF).1 q ![deformedVecA φ hφ ε hε q]) =
      fun _ ↦ (0 : ℝ) := by
    funext q
    rw [connectionOneForm12_deformed_apply, dualCoframe2_apply]
    have h12 : ⟪deformedVecA φ hφ ε hε q, deformedVecE2 φ hφ ε hε q⟫_ℝ = 0 :=
      (hF.orthonormal q).2 (by decide : (0 : Fin 2) ≠ 1)
    rw [h12, mul_zero]
  have hbr : mlieBracket I2 (deformedVecA φ hφ ε hε) (deformedVecE2 φ hφ ε hε) p =
      (-deformedDelta φ ε p.ofWithMetric) • deformedVecE2 φ hφ ε hε p := by
    rw [deformedVecA_def, deformedVecE2_def,
      mlieBracket_liftVecField _ ((contMDiff_odeVecField hφ).mdifferentiable (by simp) _)
        ((contMDiff_scaledPartialUField hε).mdifferentiable (by simp) _),
      liftVecField_apply, mlieBracket_odeVecField_scaledPartialUField φ hφ ε hε, map_smul,
      ← liftVecField_apply]
  have hΘbr : (connectionOneForm12 hF).1 p
      ![mlieBracket I2 (deformedVecA φ hφ ε hε) (deformedVecE2 φ hφ ε hε) p] =
      deformedDelta φ ε p.ofWithMetric ^ 2 := by
    rw [hbr, connectionOneForm12_apply, map_smul, real_inner_smul_left,
      ← connectionOneForm12_apply hF, connectionOneForm12_deformed_apply, dualCoframe2_apply]
    have h22 : ⟪deformedVecE2 φ hφ ε hε p, deformedVecE2 φ hφ ε hε p⟫_ℝ = 1 :=
      inner_self_eq_one_of_norm_eq_one (norm_deformedVecE2 φ hφ ε hε p)
    rw [h22]; ring
  have hdΔ : mvfderiv I2 (liftScalar g fun r ↦ -deformedDelta φ ε r) p
      (deformedVecA φ hφ ε hε p) =
      -dirDeriv (odeVecField φ) (deformedDelta φ ε) p.ofWithMetric := by
    rw [deformedVecA_def, mvfderiv_liftScalar_liftVecField, ← dirDeriv_def, dirDeriv_neg]
  rw [hΘ2, hΘ1, mvfderiv_const (c := (0 : ℝ)), zero_apply, hΘbr, hdΔ]
  ring

/-- Identity `∂_u(A(φ)) = A(φ_u) + φ_u²` for any smooth `φ : U → ℝ`. -/
theorem dirDeriv_partialUField_dirDeriv_odeVecField (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (p : U) :
    dirDeriv (partialUField U) (dirDeriv (odeVecField φ) φ) p =
      dirDeriv (odeVecField φ) (dirDeriv (partialUField U) φ) p +
        dirDeriv (partialUField U) φ p ^ 2 := by
  have hbr := dirDeriv_mlieBracket (V := odeVecField φ) (W := partialUField U)
    (f := φ) (x := p) (hφ.contMDiffAt.of_le (by simp))
    ((contMDiff_odeVecField hφ).mdifferentiable (by simp) p)
    ((contMDiff_partialUField U).mdifferentiable (by simp) p)
  have hbr_eval : dirDeriv (mlieBracket I2 (odeVecField φ) (partialUField U)) φ p =
      -dirDeriv (partialUField U) φ p ^ 2 := by
    rw [dirDeriv_def, mlieBracket_odeVecField_partialUField φ hφ p, map_smul,
      ← dirDeriv_def, smul_eq_mul]; ring
  linarith

/-- **Proposition 3.13** (`curvat0`, `eq:curvat0`): the Gaussian curvature of the associated
surface `S` is `K = -∂_u(A(φ))` (equivalently `-A(φ_u) - φ_u²`). -/
theorem gaussianCurvature_assoc (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (p : AssocSurface φ hφ) :
    gaussianCurvature (AssocSurface φ hφ) p =
      -dirDeriv (partialUField U) (dirDeriv (odeVecField φ) φ) p.ofWithMetric := by
  let hF := isGlobalOrthonormalFrame_assoc φ hφ
  let g := assocMetric φ hφ
  rw [gaussianCurvature_eq_mextDeriv_connectionOneForm12 hF p,
    TauCeti.SmoothForm.mextDeriv_apply_one
      (hF.smooth_fst.mdifferentiable (by simp) p) (hF.smooth_snd.mdifferentiable (by simp) p)]
  have hΘ2 : (fun q ↦ (connectionOneForm12 hF).1 q ![assocVecU φ hφ q]) =
      liftScalar g (fun r ↦ -dirDeriv (partialUField U) φ r) := by
    funext q
    rw [connectionOneForm12_assoc_apply, dualCoframe2_apply]
    have h22 : ⟪assocVecU φ hφ q, assocVecU φ hφ q⟫_ℝ = 1 :=
      inner_self_eq_one_of_norm_eq_one (norm_assocVecU φ hφ q)
    rw [h22, mul_one, liftScalar_apply]
  have hΘ1 : (fun q ↦ (connectionOneForm12 hF).1 q ![assocVecA φ hφ q]) = fun _ ↦ (0 : ℝ) := by
    funext q
    rw [connectionOneForm12_assoc_apply, dualCoframe2_apply, inner_assocVecA_assocVecU, mul_zero]
  have hbr : mlieBracket I2 (assocVecA φ hφ) (assocVecU φ hφ) p =
      (-dirDeriv (partialUField U) φ p.ofWithMetric) • assocVecU φ hφ p := by
    rw [assocVecA_def, assocVecU_def,
      mlieBracket_liftVecField _ ((contMDiff_odeVecField hφ).mdifferentiable (by simp) _)
        ((contMDiff_partialUField U).mdifferentiable (by simp) _),
      liftVecField_apply, mlieBracket_odeVecField_partialUField φ hφ, map_smul,
      ← liftVecField_apply]
  have hΘbr : (connectionOneForm12 hF).1 p
      ![mlieBracket I2 (assocVecA φ hφ) (assocVecU φ hφ) p] =
      dirDeriv (partialUField U) φ p.ofWithMetric ^ 2 := by
    rw [hbr, connectionOneForm12_apply, map_smul, real_inner_smul_left,
      ← connectionOneForm12_apply hF, connectionOneForm12_assoc_apply, dualCoframe2_apply]
    have h22 : ⟪assocVecU φ hφ p, assocVecU φ hφ p⟫_ℝ = 1 :=
      inner_self_eq_one_of_norm_eq_one (norm_assocVecU φ hφ p)
    rw [h22]; ring
  have hdφu : mvfderiv I2 (liftScalar g fun r ↦ -dirDeriv (partialUField U) φ r) p
      (assocVecA φ hφ p) =
      -dirDeriv (odeVecField φ) (dirDeriv (partialUField U) φ) p.ofWithMetric := by
    rw [assocVecA_def, mvfderiv_liftScalar_liftVecField, ← dirDeriv_def, dirDeriv_neg]
  rw [hΘ2, hΘ1, mvfderiv_const (c := (0 : ℝ)), zero_apply, hΘbr, hdφu,
    dirDeriv_partialUField_dirDeriv_odeVecField φ hφ p.ofWithMetric]
  ring

/-- Equivalent expanded form `K = -A(φ_u) - φ_u²` on `AssocSurface`. -/
theorem gaussianCurvature_assoc_eq_neg_dirDeriv_add_sq (φ : U → ℝ) (hφ : ContMDiff I2 𝓘(ℝ) ∞ φ)
    (p : AssocSurface φ hφ) :
    gaussianCurvature (AssocSurface φ hφ) p =
      -dirDeriv (odeVecField φ) (dirDeriv (partialUField U) φ) p.ofWithMetric -
        dirDeriv (partialUField U) φ p.ofWithMetric ^ 2 := by
  rw [gaussianCurvature_assoc, dirDeriv_partialUField_dirDeriv_odeVecField φ hφ]; ring

end MetricConstruction

end Papers.arxiv_2312_04489

end
