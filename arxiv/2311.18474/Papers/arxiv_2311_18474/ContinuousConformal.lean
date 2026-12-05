module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhong-Heng Tan, Tiexiang Li, Wen-Wei Lin,
Shing-Tung Yau, "A Robust Hessian-based Trust Region Algorithm for Spherical Conformal
Parameterizations", arXiv:2311.18474 (v1), https://arxiv.org/abs/2311.18474. Original paper
copyright (c) 2023 Zhong-Heng Tan, Tiexiang Li, Wen-Wei Lin, Shing-Tung Yau, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Basic
public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Christoffel
public import PaperLib.Geometry.Euclidean.OrientedTriangleArea
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Continuous Conformal Surface Maps and the Conformal Energy Functional

This module formalizes the continuous geometric foundations of conformal surface parameterizations
and conformal energy minimization in $\mathbb{R}^3$, building directly on the canonical
parametric-surface carriers `ParametricSurface.paramTangent`, `ParametricSurface.normalCross`,
`ParametricSurface.firstFundForm`, `ParametricSurface.invFirstFundForm`,
`ParametricSurface.areaElement`, and `EuclideanGeometry.euclideanCross`:

1. **Cross-product bridge and regular parametric immersions**:
   compatibility of `ParametricSurface.normalCross` with `EuclideanGeometry.euclideanCross`,
   Lagrange's determinant-area identity via `EuclideanGeometry.euclideanCross`, and regular
   immersions `IsRegularParamSurface` on measurable domains.
2. **Conformality and intersection angle preservation**:
   metric conformality `IsConformalSurfaceMap` ($\tilde{I} = \eta I$ with $\eta > 0$ on $\Omega$)
   and the biconditional equivalence between conformal rescaling of the first fundamental form at
   a regular point and preservation of intersection angles `InnerProductGeometry.angle` across all
   nonzero tangent vectors and intersecting curves.
3. **Continuous Dirichlet energy, image area, and conformal energy**:
   intrinsic squared Frobenius norm of the tangential gradient `tangentialGradNormSq` (with
   explicit coordinate formula and flat-chart reduction), `continuousDirichletEnergy`,
   `continuousImageArea`, and `continuousConformalEnergy`.
4. **Hutchinson / Pinkall–Polthier conformal energy theorem and constant-map degeneration**:
   pointwise conformal energy nonnegativity and equality iff weak/immersive conformality, integral
   nonnegativity $E_C(f) \ge 0$ and vanishing characterization $E_C(f) = 0 \iff f\text{ conformal}$
   for $C^1$ immersions on open domains, and degeneration of constant maps (`E_C = 0` with zero
   image area and non-conformality).

## Main declarations

- `normalCross_eq_euclideanCross`, `firstFundForm_det_eq_norm_sq_euclideanCross`,
  `areaElement_eq_norm_euclideanCross`, `IsRegularParamSurface`.
- `IsConformalSurfaceMap`, `firstFundForm_eq_pos_smul_iff_angle_fderiv_eq`,
  `isConformalSurfaceMap_iff_angle_fderiv_eq`, `IsConformalSurfaceMap.angle_deriv_comp_eq`.
- `tangentialGradNormSq`, `tangentialGradNormSq_eq_div_det`,
  `tangentialGradNormSq_of_firstFundForm_eq_one`, `tangentialGradNormSq_nonneg`,
  `tangentialGradNormSq_self`, `continuousDirichletEnergy`, `continuousImageArea`,
  `continuousConformalEnergy`.
- `pointwiseConformalEnergy_nonneg`, `pointwiseConformalEnergy_eq_zero_iff`,
  `pointwiseConformalEnergy_eq_zero_iff_pos`, `continuousConformalEnergy_nonneg`,
  `continuousOn_areaElement`, `continuousConformalEnergy_eq_zero_iff`,
  `integrableOn_dirichletIntegrand_of_subset_compact`,
  `integrableOn_areaDensity_of_subset_compact`.
- `continuousDirichletEnergy_const`, `continuousImageArea_const`,
  `continuousConformalEnergy_const`, `not_isConformalSurfaceMap_const`.

## Source correspondence

Formalizes Section 2 (`\label{sec:conformal}`, lines 87–124) of `arXiv:2311.18474v1`:
- Parametric surfaces $\mathcal{M} = \mathbf{r}(u, v)$, $\widetilde{\mathcal{M}} =
  \tilde{\mathbf{r}}(u, v)$, partial derivatives $\mathbf{r}_u, \mathbf{r}_v$, first fundamental
  forms $I(u, v), \tilde{I}(u, v)$, and equivalence between angle preservation and
  $\tilde{I}(u, v) = \eta(u, v) I(u, v)$ ($\eta > 0$) (lines 91–110):
  `IsRegularParamSurface`, `IsConformalSurfaceMap`,
  `firstFundForm_eq_pos_smul_iff_angle_fderiv_eq`, `isConformalSurfaceMap_iff_angle_fderiv_eq`,
  `IsConformalSurfaceMap.angle_deriv_comp_eq`.
- Continuous conformal energy functional `\label{def: continuous conformal energy}`
  $E_C(f) = \frac{1}{2} \int_{\mathcal{M}} \|\nabla_{\mathcal{M}} f\|_F^2\,\mathrm{d}\sigma -
  \mathcal{A}(f)$ and Hutchinson / Pinkall–Polthier theorem $E_C(f) \ge 0$ with $E_C(f) = 0 \iff f$
  is conformal (lines 110–119):
  `tangentialGradNormSq`, `continuousDirichletEnergy`, `continuousImageArea`,
  `continuousConformalEnergy`, `pointwiseConformalEnergy_nonneg`,
  `pointwiseConformalEnergy_eq_zero_iff_pos`, `continuousConformalEnergy_nonneg`,
  `continuousConformalEnergy_eq_zero_iff`.
- Trivial constant-map degeneration $f = \mathrm{constant}$ with zero image area and violation of
  injectivity/conformality (lines 121–122):
  `continuousDirichletEnergy_const`, `continuousImageArea_const`,
  `continuousConformalEnergy_const`, `not_isConformalSurfaceMap_const`.

## Formalization notes

None.
-/

@[expose] public section

open MeasureTheory Matrix Set WithLp
open scoped ComplexOrder ContDiff Matrix RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2311_18474

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private theorem ext_fin2 {x y : ℝ²} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption

private theorem ext_mat2 {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

private theorem paramTangent_const (c : ℝ³) (p : ℝ²) (i : Fin 2) :
    ParametricSurface.paramTangent (fun _ ↦ c) p i = 0 := by
  simp [ParametricSurface.paramTangent_def]

private theorem firstFundForm_const (c : ℝ³) (p : ℝ²) :
    ParametricSurface.firstFundForm (fun _ ↦ c) p = 0 := by
  ext i j; simp [ParametricSurface.firstFundForm_apply, paramTangent_const]

private theorem areaElement_const (c : ℝ³) (p : ℝ²) :
    ParametricSurface.areaElement (fun _ ↦ c) p = 0 := by
  simp [ParametricSurface.areaElement_def, firstFundForm_const]

private theorem norm_sq_fderiv_eq_dotProduct_firstFundForm (r : ℝ² → ℝ³) (p w : ℝ²) :
    ‖fderiv ℝ r p w‖ ^ 2 = ofLp w ⬝ᵥ (ParametricSurface.firstFundForm r p *ᵥ ofLp w) := by
  rw [← real_inner_self_eq_norm_sq,
    ParametricSurface.inner_fderiv_eq_dotProduct_firstFundForm_mulVec]

private theorem firstFundForm_det (r : ℝ² → ℝ³) (p : ℝ²) :
    (ParametricSurface.firstFundForm r p).det =
      ⟪ParametricSurface.paramTangent r p 0, ParametricSurface.paramTangent r p 0⟫ *
        ⟪ParametricSurface.paramTangent r p 1, ParametricSurface.paramTangent r p 1⟫ -
      ⟪ParametricSurface.paramTangent r p 0, ParametricSurface.paramTangent r p 1⟫ ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [Fin.isValue, ParametricSurface.firstFundForm_apply,
    real_inner_comm (ParametricSurface.paramTangent r p 0)]
  ring

private theorem firstFundForm_zero_zero_pos_of_det_pos {r : ℝ² → ℝ³} {p : ℝ²}
    (hdet : 0 < (ParametricSurface.firstFundForm r p).det) :
    0 < ParametricSurface.firstFundForm r p 0 0 := by
  rw [firstFundForm_det] at hdet
  rw [ParametricSurface.firstFundForm_apply]
  by_contra! hle
  have hE0 : ⟪ParametricSurface.paramTangent r p 0, ParametricSurface.paramTangent r p 0⟫ = 0 :=
    le_antisymm hle real_inner_self_nonneg
  rw [hE0, zero_mul, zero_sub] at hdet
  linarith [sq_nonneg
    ⟪ParametricSurface.paramTangent r p 0, ParametricSurface.paramTangent r p 1⟫]

private theorem fderiv_ne_zero_of_det_pos {r : ℝ² → ℝ³} {p w : ℝ²}
    (hdet : 0 < (ParametricSurface.firstFundForm r p).det) (hw : w ≠ 0) :
    fderiv ℝ r p w ≠ 0 := by
  have hinj : Function.Injective (fderiv ℝ r p) :=
    ((ParametricSurface.injective_fderiv_iff_normalCross_ne_zero r p).trans
      (ParametricSurface.firstFundForm_det_pos_iff r p).symm).mpr hdet
  exact fun hw0 ↦ hw (hinj (hw0.trans (map_zero _).symm))

/-! ### Part 1: Cross-product bridges and regular parametric immersions -/

section FundamentalForm

/-- `ParametricSurface.normalCross r p` coincides with `EuclideanGeometry.euclideanCross` of the
coordinate tangent vectors `paramTangent r p 0` and `paramTangent r p 1`. -/
theorem normalCross_eq_euclideanCross (r : ℝ² → ℝ³) (p : ℝ²) :
    ParametricSurface.normalCross r p =
      EuclideanGeometry.euclideanCross
        (ParametricSurface.paramTangent r p 0) (ParametricSurface.paramTangent r p 1) := by
  rw [ParametricSurface.normalCross_def, EuclideanGeometry.euclideanCross_apply]

/-- Lagrange's determinant-area identity $\det I(p) = \|r_u(p) \times r_v(p)\|^2$ expressed via
`EuclideanGeometry.euclideanCross`. -/
theorem firstFundForm_det_eq_norm_sq_euclideanCross (r : ℝ² → ℝ³) (p : ℝ²) :
    (ParametricSurface.firstFundForm r p).det =
      ‖EuclideanGeometry.euclideanCross
        (ParametricSurface.paramTangent r p 0) (ParametricSurface.paramTangent r p 1)‖ ^ 2 := by
  rw [← normalCross_eq_euclideanCross, ParametricSurface.firstFundForm_det_eq_norm_sq_normalCross]

/-- `ParametricSurface.areaElement r p` equals $\|r_u(p) \times r_v(p)\|$ via
`EuclideanGeometry.euclideanCross`. -/
theorem areaElement_eq_norm_euclideanCross (r : ℝ² → ℝ³) (p : ℝ²) :
    ParametricSurface.areaElement r p =
      ‖EuclideanGeometry.euclideanCross
        (ParametricSurface.paramTangent r p 0) (ParametricSurface.paramTangent r p 1)‖ := by
  rw [← normalCross_eq_euclideanCross, ParametricSurface.areaElement_eq_norm_normalCross]

/-- Regular parametric surface immersion on a measurable parameter domain $\Omega \subset
\mathbb{R}^2$: `Ω` is measurable, `r` is differentiable on `Ω`, and `det I(p) > 0` on `Ω`. -/
def IsRegularParamSurface (Ω : Set ℝ²) (r : ℝ² → ℝ³) : Prop :=
  MeasurableSet Ω ∧ DifferentiableOn ℝ r Ω ∧
    ∀ p ∈ Ω, 0 < (ParametricSurface.firstFundForm r p).det

theorem isRegularParamSurface_def (Ω : Set ℝ²) (r : ℝ² → ℝ³) :
    IsRegularParamSurface Ω r ↔
      MeasurableSet Ω ∧ DifferentiableOn ℝ r Ω ∧
        ∀ p ∈ Ω, 0 < (ParametricSurface.firstFundForm r p).det :=
  Iff.rfl

@[simp, grind =]
theorem isRegularParamSurface_iff (Ω : Set ℝ²) (r : ℝ² → ℝ³) :
    IsRegularParamSurface Ω r ↔
      MeasurableSet Ω ∧ DifferentiableOn ℝ r Ω ∧
        ∀ p ∈ Ω, 0 < (ParametricSurface.firstFundForm r p).det :=
  Iff.rfl

/-- Extract measurability of the parameter domain from `IsRegularParamSurface`. -/
theorem IsRegularParamSurface.measurableSet {Ω : Set ℝ²} {r : ℝ² → ℝ³}
    (hr : IsRegularParamSurface Ω r) : MeasurableSet Ω := hr.1

/-- Extract differentiability on `Ω` from `IsRegularParamSurface`. -/
theorem IsRegularParamSurface.differentiableOn {Ω : Set ℝ²} {r : ℝ² → ℝ³}
    (hr : IsRegularParamSurface Ω r) : DifferentiableOn ℝ r Ω := hr.2.1

/-- Extract pointwise determinant positivity on `Ω` from `IsRegularParamSurface`. -/
theorem IsRegularParamSurface.det_pos {Ω : Set ℝ²} {r : ℝ² → ℝ³}
    (hr : IsRegularParamSurface Ω r) {p : ℝ²} (hp : p ∈ Ω) :
    0 < (ParametricSurface.firstFundForm r p).det := hr.2.2 p hp

/-- Every point of a `IsRegularParamSurface` has a positive-definite first fundamental form. -/
theorem IsRegularParamSurface.posDef {Ω : Set ℝ²} {r : ℝ² → ℝ³}
    (hr : IsRegularParamSurface Ω r) {p : ℝ²} (hp : p ∈ Ω) :
    (ParametricSurface.firstFundForm r p).PosDef :=
  ((ParametricSurface.firstFundForm_posDef_iff_normalCross_ne_zero r p).trans
    (ParametricSurface.firstFundForm_det_pos_iff r p).symm).mpr (hr.det_pos hp)

/-- At every point of a `IsRegularParamSurface`, `fderiv ℝ r p` is injective. -/
theorem IsRegularParamSurface.injective_fderiv {Ω : Set ℝ²} {r : ℝ² → ℝ³}
    (hr : IsRegularParamSurface Ω r) {p : ℝ²} (hp : p ∈ Ω) :
    Function.Injective (fderiv ℝ r p) :=
  ((ParametricSurface.injective_fderiv_iff_normalCross_ne_zero r p).trans
    (ParametricSurface.firstFundForm_det_pos_iff r p).symm).mpr (hr.det_pos hp)

end FundamentalForm

/-! ### Orthonormalized tangent frame at a regular point -/

section OrthonormalTangentFrame

private def orthoParam1 (r : ℝ² → ℝ³) (p : ℝ²) : ℝ² :=
  toLp 2 ![1 / Real.sqrt (ParametricSurface.firstFundForm r p 0 0), 0]

private def orthoParam2 (r : ℝ² → ℝ³) (p : ℝ²) : ℝ² :=
  toLp 2 ![-ParametricSurface.firstFundForm r p 0 1 /
      (Real.sqrt (ParametricSurface.firstFundForm r p 0 0) *
        Real.sqrt (ParametricSurface.firstFundForm r p).det),
    Real.sqrt (ParametricSurface.firstFundForm r p 0 0) /
      Real.sqrt (ParametricSurface.firstFundForm r p).det]

private theorem orthoParam1_ne_zero {r : ℝ² → ℝ³} {p : ℝ²}
    (hdet : 0 < (ParametricSurface.firstFundForm r p).det) : orthoParam1 r p ≠ 0 := by
  have hE := firstFundForm_zero_zero_pos_of_det_pos hdet
  intro h0; have h00 : orthoParam1 r p 0 = 0 := by simp [h0]
  simp only [orthoParam1, Matrix.cons_val_zero] at h00
  exact (one_div_pos.mpr (Real.sqrt_pos.mpr hE)).ne' h00

private theorem orthoParam2_ne_zero {r : ℝ² → ℝ³} {p : ℝ²}
    (hdet : 0 < (ParametricSurface.firstFundForm r p).det) : orthoParam2 r p ≠ 0 := by
  have hE := firstFundForm_zero_zero_pos_of_det_pos hdet
  intro h0; have h01 : orthoParam2 r p 1 = 0 := by simp [h0]
  simp only [orthoParam2, Matrix.cons_val_one, Matrix.cons_val_zero] at h01
  exact (div_pos (Real.sqrt_pos.mpr hE) (Real.sqrt_pos.mpr hdet)).ne' h01

private theorem orthoParam1_add_orthoParam2_ne_zero {r : ℝ² → ℝ³} {p : ℝ²}
    (hdet : 0 < (ParametricSurface.firstFundForm r p).det) :
    orthoParam1 r p + orthoParam2 r p ≠ 0 := by
  have hE := firstFundForm_zero_zero_pos_of_det_pos hdet
  intro h0; have h01 : (orthoParam1 r p + orthoParam2 r p) 1 = 0 := by simp [h0]
  simp only [PiLp.add_apply, orthoParam1, orthoParam2, Matrix.cons_val_one, Matrix.cons_val_zero,
    zero_add] at h01
  exact (div_pos (Real.sqrt_pos.mpr hE) (Real.sqrt_pos.mpr hdet)).ne' h01

private theorem fderiv_orthoParam1_norm_sq {r : ℝ² → ℝ³} {p : ℝ²}
    (hdet : 0 < (ParametricSurface.firstFundForm r p).det) :
    ‖fderiv ℝ r p (orthoParam1 r p)‖ ^ 2 = 1 := by
  have hE := firstFundForm_zero_zero_pos_of_det_pos hdet
  rw [norm_sq_fderiv_eq_dotProduct_firstFundForm]
  simp only [orthoParam1, ofLp_toLp, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, zero_mul]
  field_simp [Real.sqrt_ne_zero'.mpr hE]; exact (Real.sq_sqrt hE.le).symm

private theorem fderiv_orthoParam1_inner_orthoParam2 {r : ℝ² → ℝ³} {p : ℝ²}
    (hdet : 0 < (ParametricSurface.firstFundForm r p).det) :
    ⟪fderiv ℝ r p (orthoParam1 r p), fderiv ℝ r p (orthoParam2 r p)⟫ = 0 := by
  have hE := firstFundForm_zero_zero_pos_of_det_pos hdet
  rw [ParametricSurface.inner_fderiv_eq_dotProduct_firstFundForm_mulVec]
  simp only [orthoParam1, orthoParam2, ofLp_toLp, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero]
  field_simp [Real.sqrt_ne_zero'.mpr hE, Real.sqrt_ne_zero'.mpr hdet]
  rw [Real.sq_sqrt hE.le]; ring

private theorem fderiv_orthoParam2_norm_sq {r : ℝ² → ℝ³} {p : ℝ²}
    (hdet : 0 < (ParametricSurface.firstFundForm r p).det) :
    ‖fderiv ℝ r p (orthoParam2 r p)‖ ^ 2 = 1 := by
  have hE := firstFundForm_zero_zero_pos_of_det_pos hdet
  have hsymm : ParametricSurface.firstFundForm r p 1 0 =
      ParametricSurface.firstFundForm r p 0 1 := by
    simp [ParametricSurface.firstFundForm_apply, real_inner_comm]
  have hdet_eq : (ParametricSurface.firstFundForm r p).det =
      ParametricSurface.firstFundForm r p 0 0 * ParametricSurface.firstFundForm r p 1 1 -
        ParametricSurface.firstFundForm r p 0 1 ^ 2 := by
    rw [Matrix.det_fin_two, hsymm]; ring
  rw [norm_sq_fderiv_eq_dotProduct_firstFundForm]
  simp only [orthoParam2, ofLp_toLp, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, hsymm]
  field_simp [Real.sqrt_ne_zero'.mpr hE, Real.sqrt_ne_zero'.mpr hdet]
  rw [Real.sq_sqrt hE.le, Real.sq_sqrt hdet.le, hdet_eq]; ring

private theorem single0_eq_orthoParam1 {r : ℝ² → ℝ³} {p : ℝ²}
    (hdet : 0 < (ParametricSurface.firstFundForm r p).det) :
    EuclideanSpace.single 0 (1 : ℝ) =
      Real.sqrt (ParametricSurface.firstFundForm r p 0 0) • orthoParam1 r p := by
  have hE := firstFundForm_zero_zero_pos_of_det_pos hdet
  refine ext_fin2 ?_ (by simp [orthoParam1])
  change (1 : ℝ) = Real.sqrt (ParametricSurface.firstFundForm r p 0 0) *
    (1 / Real.sqrt (ParametricSurface.firstFundForm r p 0 0))
  exact (mul_one_div_cancel (Real.sqrt_ne_zero'.mpr hE)).symm

private theorem single1_eq_orthoParam {r : ℝ² → ℝ³} {p : ℝ²}
    (hdet : 0 < (ParametricSurface.firstFundForm r p).det) :
    EuclideanSpace.single 1 (1 : ℝ) =
      (ParametricSurface.firstFundForm r p 0 1 /
          Real.sqrt (ParametricSurface.firstFundForm r p 0 0)) • orthoParam1 r p +
        (Real.sqrt (ParametricSurface.firstFundForm r p).det /
          Real.sqrt (ParametricSurface.firstFundForm r p 0 0)) • orthoParam2 r p := by
  have hE := firstFundForm_zero_zero_pos_of_det_pos hdet
  have hsE : Real.sqrt (ParametricSurface.firstFundForm r p 0 0) ≠ 0 := Real.sqrt_ne_zero'.mpr hE
  have hsD : Real.sqrt (ParametricSurface.firstFundForm r p).det ≠ 0 :=
    Real.sqrt_ne_zero'.mpr hdet
  refine ext_fin2 ?_ ?_
  · change (0 : ℝ) =
      (ParametricSurface.firstFundForm r p 0 1 /
          Real.sqrt (ParametricSurface.firstFundForm r p 0 0)) *
        (1 / Real.sqrt (ParametricSurface.firstFundForm r p 0 0)) +
      (Real.sqrt (ParametricSurface.firstFundForm r p).det /
          Real.sqrt (ParametricSurface.firstFundForm r p 0 0)) *
        (-ParametricSurface.firstFundForm r p 0 1 /
          (Real.sqrt (ParametricSurface.firstFundForm r p 0 0) *
            Real.sqrt (ParametricSurface.firstFundForm r p).det))
    field_simp [hsE, hsD]; ring
  · change (1 : ℝ) =
      (ParametricSurface.firstFundForm r p 0 1 /
          Real.sqrt (ParametricSurface.firstFundForm r p 0 0)) * 0 +
      (Real.sqrt (ParametricSurface.firstFundForm r p).det /
          Real.sqrt (ParametricSurface.firstFundForm r p 0 0)) *
        (Real.sqrt (ParametricSurface.firstFundForm r p 0 0) /
          Real.sqrt (ParametricSurface.firstFundForm r p).det)
    field_simp [hsE, hsD]; ring

private theorem firstFundForm_rTilde_in_orthoParam {r rTilde : ℝ² → ℝ³} {p : ℝ²}
    (hdet : 0 < (ParametricSurface.firstFundForm r p).det) :
    let u₁ := fderiv ℝ rTilde p (orthoParam1 r p)
    let u₂ := fderiv ℝ rTilde p (orthoParam2 r p)
    let E := ParametricSurface.firstFundForm r p 0 0
    let F := ParametricSurface.firstFundForm r p 0 1
    let D := (ParametricSurface.firstFundForm r p).det
    ParametricSurface.firstFundForm rTilde p 0 0 = E * ‖u₁‖ ^ 2 ∧
      ParametricSurface.firstFundForm rTilde p 0 1 = F * ‖u₁‖ ^ 2 + Real.sqrt D * ⟪u₁, u₂⟫ ∧
      ParametricSurface.firstFundForm rTilde p 1 1 =
        (F ^ 2 / E) * ‖u₁‖ ^ 2 + (2 * F * Real.sqrt D / E) * ⟪u₁, u₂⟫ +
          (D / E) * ‖u₂‖ ^ 2 := by
  intro u₁ u₂ E F D
  have hE : 0 < E := firstFundForm_zero_zero_pos_of_det_pos hdet
  have hu : ParametricSurface.paramTangent rTilde p 0 = Real.sqrt E • u₁ := by
    rw [ParametricSurface.paramTangent_def, single0_eq_orthoParam1 hdet, map_smul]
  have hv : ParametricSurface.paramTangent rTilde p 1 =
      (F / Real.sqrt E) • u₁ + (Real.sqrt D / Real.sqrt E) • u₂ := by
    rw [ParametricSurface.paramTangent_def, single1_eq_orthoParam hdet, map_add, map_smul, map_smul]
  refine ⟨?_, ?_, ?_⟩
  · rw [ParametricSurface.firstFundForm_apply, hu, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, ← mul_assoc, ← sq, Real.sq_sqrt hE.le]
  · rw [ParametricSurface.firstFundForm_apply, hu, hv, inner_add_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    field_simp [Real.sqrt_ne_zero'.mpr hE]
  · have hsqE : Real.sqrt E ^ 2 = E := Real.sq_sqrt hE.le
    have hsqD : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hdet.le
    rw [ParametricSurface.firstFundForm_apply, hv, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm u₁ u₂]
    field_simp [Real.sqrt_ne_zero'.mpr hE, hE.ne']
    rw [hsqE]; linear_combination ‖u₂‖ ^ 2 * E * hsqD

private theorem firstFundForm_eq_smul_iff_orthoParam {r rTilde : ℝ² → ℝ³} {p : ℝ²}
    (hdet : 0 < (ParametricSurface.firstFundForm r p).det) (η : ℝ) :
    ParametricSurface.firstFundForm rTilde p = η • ParametricSurface.firstFundForm r p ↔
      ‖fderiv ℝ rTilde p (orthoParam1 r p)‖ ^ 2 = η ∧
        ‖fderiv ℝ rTilde p (orthoParam2 r p)‖ ^ 2 = η ∧
        ⟪fderiv ℝ rTilde p (orthoParam1 r p), fderiv ℝ rTilde p (orthoParam2 r p)⟫ = 0 := by
  obtain ⟨h00, h01, h11⟩ := firstFundForm_rTilde_in_orthoParam (rTilde := rTilde) hdet
  set u₁ := fderiv ℝ rTilde p (orthoParam1 r p)
  set u₂ := fderiv ℝ rTilde p (orthoParam2 r p)
  set E := ParametricSurface.firstFundForm r p 0 0
  set F := ParametricSurface.firstFundForm r p 0 1
  set G := ParametricSurface.firstFundForm r p 1 1
  set D := (ParametricSurface.firstFundForm r p).det
  have hE : 0 < E := firstFundForm_zero_zero_pos_of_det_pos hdet
  have hsD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hdet
  have hdet_eq : D = E * G - F ^ 2 := by
    simpa [D, E, F, G, ParametricSurface.firstFundForm_apply] using firstFundForm_det r p
  refine ⟨fun hmat ↦ ?_, fun ⟨hu₁, hu₂, hu12⟩ ↦ ?_⟩
  · have hm00 : ParametricSurface.firstFundForm rTilde p 0 0 = η * E := by
      simpa [E] using congr_fun (congr_fun hmat 0) 0
    have hm01 : ParametricSurface.firstFundForm rTilde p 0 1 = η * F := by
      simpa [F] using congr_fun (congr_fun hmat 0) 1
    have hm11 : ParametricSurface.firstFundForm rTilde p 1 1 = η * G := by
      simpa [G] using congr_fun (congr_fun hmat 1) 1
    have hnorm1 : ‖u₁‖ ^ 2 = η := by nlinarith [h00, hm00]
    have hinner : ⟪u₁, u₂⟫ = 0 := by
      have hsub : Real.sqrt D * ⟪u₁, u₂⟫ = 0 := by rw [hnorm1] at h01; linarith [h01, hm01]
      exact (mul_eq_zero.mp hsub).resolve_left hsD.ne'
    have hnorm2 : ‖u₂‖ ^ 2 = η := by
      rw [hnorm1, hinner] at h11
      have hmulE : E * ParametricSurface.firstFundForm rTilde p 1 1 =
          F ^ 2 * η + D * ‖u₂‖ ^ 2 := by
        field_simp [hE.ne'] at h11 ⊢; linarith
      exact mul_left_cancel₀ hdet.ne' (by nlinarith [hmulE, hm11, hdet_eq])
    exact ⟨hnorm1, hnorm2, hinner⟩
  · have hc00 : ParametricSurface.firstFundForm rTilde p 0 0 =
        (η • ParametricSurface.firstFundForm r p) 0 0 := by
      change ParametricSurface.firstFundForm rTilde p 0 0 = η * E; rw [h00, hu₁]; ring
    have hc01 : ParametricSurface.firstFundForm rTilde p 0 1 =
        (η • ParametricSurface.firstFundForm r p) 0 1 := by
      change ParametricSurface.firstFundForm rTilde p 0 1 = η * F; rw [h01, hu₁, hu12]; ring
    have hc10 : ParametricSurface.firstFundForm rTilde p 1 0 =
        (η • ParametricSurface.firstFundForm r p) 1 0 := by
      have hsT : ParametricSurface.firstFundForm rTilde p 1 0 =
          ParametricSurface.firstFundForm rTilde p 0 1 := by
        simpa using
          congr_fun (congr_fun (ParametricSurface.firstFundForm_isSymm rTilde p) 0) 1
      have hsR : ParametricSurface.firstFundForm r p 1 0 = F := by
        simpa [F] using
          congr_fun (congr_fun (ParametricSurface.firstFundForm_isSymm r p) 0) 1
      change ParametricSurface.firstFundForm rTilde p 1 0 =
        η * ParametricSurface.firstFundForm r p 1 0
      rw [hsT, hsR, h01, hu₁, hu12]; ring
    have hc11 : ParametricSurface.firstFundForm rTilde p 1 1 =
        (η • ParametricSurface.firstFundForm r p) 1 1 := by
      change ParametricSurface.firstFundForm rTilde p 1 1 = η * G
      rw [h11, hu₁, hu₂, hu12]; field_simp [hE.ne']; rw [hdet_eq]; ring
    exact ext_mat2 hc00 hc01 hc10 hc11

end OrthonormalTangentFrame

/-! ### Part 2: Conformality and intersection angle preservation -/

section Conformality

/-- Conformality between parametric surfaces `r` and `rTilde` on $\Omega \subset \mathbb{R}^2$:
there exists $\eta : \mathbb{R}^2 \to \mathbb{R}$ strictly positive on $\Omega$ such that
$\tilde{I}(p) = \eta(p) I(p)$ for all $p \in \Omega$. -/
def IsConformalSurfaceMap (Ω : Set ℝ²) (r rTilde : ℝ² → ℝ³) : Prop :=
  ∃ η : ℝ² → ℝ, (∀ p ∈ Ω, 0 < η p) ∧
    ∀ p ∈ Ω, ParametricSurface.firstFundForm rTilde p =
      η p • ParametricSurface.firstFundForm r p

theorem isConformalSurfaceMap_def (Ω : Set ℝ²) (r rTilde : ℝ² → ℝ³) :
    IsConformalSurfaceMap Ω r rTilde ↔
      ∃ η : ℝ² → ℝ, (∀ p ∈ Ω, 0 < η p) ∧
        ∀ p ∈ Ω, ParametricSurface.firstFundForm rTilde p =
          η p • ParametricSurface.firstFundForm r p :=
  Iff.rfl

@[simp, grind =]
theorem isConformalSurfaceMap_iff (Ω : Set ℝ²) (r rTilde : ℝ² → ℝ³) :
    IsConformalSurfaceMap Ω r rTilde ↔
      ∃ η : ℝ² → ℝ, (∀ p ∈ Ω, 0 < η p) ∧
        ∀ p ∈ Ω, ParametricSurface.firstFundForm rTilde p =
          η p • ParametricSurface.firstFundForm r p :=
  Iff.rfl

/-- Every surface is conformal to itself with unit conformal factor $\eta \equiv 1$. -/
theorem isConformalSurfaceMap_refl (Ω : Set ℝ²) (r : ℝ² → ℝ³) :
    IsConformalSurfaceMap Ω r r :=
  ⟨fun _ ↦ 1, fun _ _ ↦ one_pos, fun _ _ ↦ (one_smul _ _).symm⟩

/-- Symmetry of `IsConformalSurfaceMap` via inversion of the positive conformal factor. -/
theorem IsConformalSurfaceMap.symm {Ω : Set ℝ²} {r rTilde : ℝ² → ℝ³}
    (h : IsConformalSurfaceMap Ω r rTilde) : IsConformalSurfaceMap Ω rTilde r := by
  rcases h with ⟨η, hη_pos, hη_eq⟩
  refine ⟨fun p ↦ (η p)⁻¹, fun p hp ↦ inv_pos.mpr (hη_pos p hp), fun p hp ↦ ?_⟩
  rw [hη_eq p hp, smul_smul, inv_mul_cancel₀ (hη_pos p hp).ne', one_smul]

/-- Transitivity of `IsConformalSurfaceMap` via multiplication of positive conformal factors. -/
theorem IsConformalSurfaceMap.trans {Ω : Set ℝ²} {r₁ r₂ r₃ : ℝ² → ℝ³}
    (h₁₂ : IsConformalSurfaceMap Ω r₁ r₂) (h₂₃ : IsConformalSurfaceMap Ω r₂ r₃) :
    IsConformalSurfaceMap Ω r₁ r₃ := by
  rcases h₁₂ with ⟨η₁, hpos₁, heq₁⟩; rcases h₂₃ with ⟨η₂, hpos₂, heq₂⟩
  refine ⟨fun p ↦ η₂ p * η₁ p, fun p hp ↦ mul_pos (hpos₂ p hp) (hpos₁ p hp), fun p hp ↦ ?_⟩
  rw [heq₂ p hp, heq₁ p hp, smul_smul]

/-- **Pointwise angle-preservation equivalence.** At any regular point $p$ (`0 < det I(p)`), the
first fundamental forms satisfy $\tilde{I}(p) = \eta I(p)$ for some $\eta > 0$ if and only if all
pairs of nonzero parameter vectors $w_1, w_2 \in \mathbb{R}^2$ have identical intersection angles
under $dr_p$ and $d\tilde{r}_p$. -/
theorem firstFundForm_eq_pos_smul_iff_angle_fderiv_eq {r rTilde : ℝ² → ℝ³} {p : ℝ²}
    (hr : 0 < (ParametricSurface.firstFundForm r p).det) :
    (∃ η : ℝ, 0 < η ∧
      ParametricSurface.firstFundForm rTilde p = η • ParametricSurface.firstFundForm r p) ↔
      ∀ w₁ : ℝ², w₁ ≠ 0 → ∀ w₂ : ℝ², w₂ ≠ 0 →
        InnerProductGeometry.angle (fderiv ℝ rTilde p w₁) (fderiv ℝ rTilde p w₂) =
          InnerProductGeometry.angle (fderiv ℝ r p w₁) (fderiv ℝ r p w₂) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨η, hη, hmat⟩ w₁ _hw₁ w₂ _hw₂
    have hinner (a b : ℝ²) :
        ⟪fderiv ℝ rTilde p a, fderiv ℝ rTilde p b⟫ = η * ⟪fderiv ℝ r p a, fderiv ℝ r p b⟫ := by
      rw [ParametricSurface.inner_fderiv_eq_dotProduct_firstFundForm_mulVec,
        ParametricSurface.inner_fderiv_eq_dotProduct_firstFundForm_mulVec, hmat,
        Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hnorm (a : ℝ²) : ‖fderiv ℝ rTilde p a‖ = Real.sqrt η * ‖fderiv ℝ r p a‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [← real_inner_self_eq_norm_sq, hinner a a, real_inner_self_eq_norm_sq, mul_pow,
        Real.sq_sqrt hη.le]
    rw [InnerProductGeometry.angle, InnerProductGeometry.angle, hinner w₁ w₂, hnorm w₁, hnorm w₂]
    congr 1
    have hmul : (Real.sqrt η * ‖fderiv ℝ r p w₁‖) * (Real.sqrt η * ‖fderiv ℝ r p w₂‖) =
        η * (‖fderiv ℝ r p w₁‖ * ‖fderiv ℝ r p w₂‖) := by
      calc (Real.sqrt η * ‖fderiv ℝ r p w₁‖) * (Real.sqrt η * ‖fderiv ℝ r p w₂‖)
          = (Real.sqrt η ^ 2) * (‖fderiv ℝ r p w₁‖ * ‖fderiv ℝ r p w₂‖) := by ring
        _ = η * (‖fderiv ℝ r p w₁‖ * ‖fderiv ℝ r p w₂‖) := by rw [Real.sq_sqrt hη.le]
    rw [hmul, mul_div_mul_left _ _ hη.ne']
  · intro hang
    have hrT_ne (w : ℝ²) (hw : w ≠ 0) : fderiv ℝ rTilde p w ≠ 0 := by
      intro hzero; have hself := hang w hw w hw
      rw [hzero, InnerProductGeometry.angle_zero_left,
        InnerProductGeometry.angle_self (fderiv_ne_zero_of_det_pos hr hw)] at hself
      linarith [Real.pi_pos]
    set v₁ := orthoParam1 r p; set v₂ := orthoParam2 r p
    have hv₁ := orthoParam1_ne_zero hr; have hv₂ := orthoParam2_ne_zero hr
    have hv₁₂ := orthoParam1_add_orthoParam2_ne_zero hr
    set e₁ := fderiv ℝ r p v₁; set e₂ := fderiv ℝ r p v₂
    set u₁ := fderiv ℝ rTilde p v₁; set u₂ := fderiv ℝ rTilde p v₂
    have he₁ : ‖e₁‖ = 1 := (sq_eq_one_iff.mp (fderiv_orthoParam1_norm_sq hr)).resolve_right
      (by linarith [norm_nonneg e₁])
    have he₂ : ‖e₂‖ = 1 := (sq_eq_one_iff.mp (fderiv_orthoParam2_norm_sq hr)).resolve_right
      (by linarith [norm_nonneg e₂])
    have he12 : ⟪e₁, e₂⟫ = 0 := fderiv_orthoParam1_inner_orthoParam2 hr
    have hu₁_ne : u₁ ≠ 0 := hrT_ne v₁ hv₁
    have hu₂_ne : u₂ ≠ 0 := hrT_ne v₂ hv₂
    have hu₁₂_ne : u₁ + u₂ ≠ 0 := by simpa [u₁, u₂, map_add] using hrT_ne (v₁ + v₂) hv₁₂
    have hu12 : ⟪u₁, u₂⟫ = 0 := by
      have hcos := congr_arg Real.cos (hang v₁ hv₁ v₂ hv₂)
      rw [InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle, he12, zero_div] at hcos
      exact (div_eq_zero_iff.mp hcos).resolve_right
        (mul_pos (norm_pos_iff.mpr hu₁_ne) (norm_pos_iff.mpr hu₂_ne)).ne'
    have he_add :
        InnerProductGeometry.angle e₁ (e₁ + e₂) = InnerProductGeometry.angle e₂ (e₁ + e₂) := by
      rw [InnerProductGeometry.angle, InnerProductGeometry.angle, he₁, he₂, inner_add_right,
        inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he₁, he₂,
        real_inner_comm e₁ e₂, he12]
      ring_nf
    have hu_cos : Real.cos (InnerProductGeometry.angle u₁ (u₁ + u₂)) =
        Real.cos (InnerProductGeometry.angle u₂ (u₁ + u₂)) := by
      have h1 := hang v₁ hv₁ (v₁ + v₂) hv₁₂
      have h2 := hang v₂ hv₂ (v₁ + v₂) hv₁₂
      rw [map_add, map_add] at h1 h2; rw [h1, h2, he_add]
    have hu_norm : ‖u₁‖ = ‖u₂‖ := by
      rw [InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle, inner_add_right,
        inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        real_inner_comm u₁ u₂, hu12, add_zero, zero_add] at hu_cos
      have h1 : 0 < ‖u₁‖ := norm_pos_iff.mpr hu₁_ne
      have h2 : 0 < ‖u₂‖ := norm_pos_iff.mpr hu₂_ne
      have h12 : 0 < ‖u₁ + u₂‖ := norm_pos_iff.mpr hu₁₂_ne
      have hs1 : ‖u₁‖ ^ 2 / (‖u₁‖ * ‖u₁ + u₂‖) = ‖u₁‖ / ‖u₁ + u₂‖ := by
        field_simp [h1.ne', h12.ne']
      have hs2 : ‖u₂‖ ^ 2 / (‖u₂‖ * ‖u₁ + u₂‖) = ‖u₂‖ / ‖u₁ + u₂‖ := by
        field_simp [h2.ne', h12.ne']
      rwa [hs1, hs2, div_left_inj₀ h12.ne'] at hu_cos
    exact ⟨‖u₁‖ ^ 2, sq_pos_of_pos (norm_pos_iff.mpr hu₁_ne),
      (firstFundForm_eq_smul_iff_orthoParam hr (‖u₁‖ ^ 2)).mpr
        ⟨rfl, by rw [hu_norm], hu12⟩⟩

/-- **Global angle-preservation equivalence on $\Omega$.** When `r` has strictly positive metric
determinant on $\Omega$, `IsConformalSurfaceMap Ω r rTilde` holds if and only if pushforward
tangent vectors have identical intersection angles at every point $p \in \Omega$. -/
theorem isConformalSurfaceMap_iff_angle_fderiv_eq {Ω : Set ℝ²} {r rTilde : ℝ² → ℝ³}
    (hr : ∀ p ∈ Ω, 0 < (ParametricSurface.firstFundForm r p).det) :
    IsConformalSurfaceMap Ω r rTilde ↔
      ∀ p ∈ Ω, ∀ w₁ : ℝ², w₁ ≠ 0 → ∀ w₂ : ℝ², w₂ ≠ 0 →
        InnerProductGeometry.angle (fderiv ℝ rTilde p w₁) (fderiv ℝ rTilde p w₂) =
          InnerProductGeometry.angle (fderiv ℝ r p w₁) (fderiv ℝ r p w₂) := by
  refine ⟨fun ⟨η, hη_pos, hη_eq⟩ p hp ↦
    (firstFundForm_eq_pos_smul_iff_angle_fderiv_eq (hr p hp)).mp
      ⟨η p, hη_pos p hp, hη_eq p hp⟩, fun hang ↦ ?_⟩
  refine ⟨fun p ↦ ParametricSurface.firstFundForm rTilde p 0 0 /
      ParametricSurface.firstFundForm r p 0 0,
    fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · dsimp only
    obtain ⟨η, hη_pos, hη_eq⟩ :=
      (firstFundForm_eq_pos_smul_iff_angle_fderiv_eq (hr p hp)).mpr (hang p hp)
    have hE := firstFundForm_zero_zero_pos_of_det_pos (hr p hp)
    have h00 : ParametricSurface.firstFundForm rTilde p 0 0 =
        η * ParametricSurface.firstFundForm r p 0 0 := by
      simpa using congr_fun (congr_fun hη_eq 0) 0
    rw [h00, mul_div_cancel_right₀ _ hE.ne']; exact hη_pos
  · dsimp only
    obtain ⟨η, _, hη_eq⟩ :=
      (firstFundForm_eq_pos_smul_iff_angle_fderiv_eq (hr p hp)).mpr (hang p hp)
    have hE := firstFundForm_zero_zero_pos_of_det_pos (hr p hp)
    have h00 : ParametricSurface.firstFundForm rTilde p 0 0 =
        η * ParametricSurface.firstFundForm r p 0 0 := by
      simpa using congr_fun (congr_fun hη_eq 0) 0
    rw [h00, mul_div_cancel_right₀ _ hE.ne']; exact hη_eq

/-- Under a conformal surface map on $\Omega$, any two differentiable parameter curves $\gamma_1,
\gamma_2 : \mathbb{R} \to \mathbb{R}^2$ intersecting at $p = \gamma_1(t_0) = \gamma_2(t_0) \in
\Omega$ with nonzero velocities preserve their surface intersection angle in $\mathbb{R}^3$. -/
theorem IsConformalSurfaceMap.angle_deriv_comp_eq {Ω : Set ℝ²} {r rTilde : ℝ² → ℝ³}
    (hconf : IsConformalSurfaceMap Ω r rTilde) {p : ℝ²} (hp : p ∈ Ω)
    (hr_det : 0 < (ParametricSurface.firstFundForm r p).det)
    (hr_diff : DifferentiableAt ℝ r p) (hrT_diff : DifferentiableAt ℝ rTilde p)
    {γ₁ γ₂ : ℝ → ℝ²} {w₁ w₂ : ℝ²} {t₀ : ℝ}
    (hγ₁ : HasDerivAt γ₁ w₁ t₀) (hγ₂ : HasDerivAt γ₂ w₂ t₀)
    (hp₁ : γ₁ t₀ = p) (hp₂ : γ₂ t₀ = p) (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) :
    InnerProductGeometry.angle (deriv (rTilde ∘ γ₁) t₀) (deriv (rTilde ∘ γ₂) t₀) =
      InnerProductGeometry.angle (deriv (r ∘ γ₁) t₀) (deriv (r ∘ γ₂) t₀) := by
  have hd_r1 : deriv (r ∘ γ₁) t₀ = fderiv ℝ r p w₁ := by
    rw [← hp₁] at hr_diff ⊢; exact (hr_diff.hasFDerivAt.comp_hasDerivAt t₀ hγ₁).deriv
  have hd_r2 : deriv (r ∘ γ₂) t₀ = fderiv ℝ r p w₂ := by
    rw [← hp₂] at hr_diff ⊢; exact (hr_diff.hasFDerivAt.comp_hasDerivAt t₀ hγ₂).deriv
  have hd_rT1 : deriv (rTilde ∘ γ₁) t₀ = fderiv ℝ rTilde p w₁ := by
    rw [← hp₁] at hrT_diff ⊢; exact (hrT_diff.hasFDerivAt.comp_hasDerivAt t₀ hγ₁).deriv
  have hd_rT2 : deriv (rTilde ∘ γ₂) t₀ = fderiv ℝ rTilde p w₂ := by
    rw [← hp₂] at hrT_diff ⊢; exact (hrT_diff.hasFDerivAt.comp_hasDerivAt t₀ hγ₂).deriv
  rw [hd_r1, hd_r2, hd_rT1, hd_rT2]
  rcases hconf with ⟨η, hη_pos, hη_eq⟩
  exact (firstFundForm_eq_pos_smul_iff_angle_fderiv_eq hr_det).mp
    ⟨η p, hη_pos p hp, hη_eq p hp⟩ w₁ hw₁ w₂ hw₂

end Conformality

/-! ### Part 3: Tangential gradient norm and continuous conformal energy -/

section ConformalEnergy

/-- Intrinsic squared Frobenius norm $\|\nabla_{\mathcal{M}} f\|_F^2(p) =
\mathrm{trace}(I(p)^{-1} \tilde{I}(p))$ of the tangential gradient between `r` and `rTilde`. -/
def tangentialGradNormSq (r rTilde : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  (ParametricSurface.invFirstFundForm r p * ParametricSurface.firstFundForm rTilde p).trace

theorem tangentialGradNormSq_def (r rTilde : ℝ² → ℝ³) (p : ℝ²) :
    tangentialGradNormSq r rTilde p =
      (ParametricSurface.invFirstFundForm r p * ParametricSurface.firstFundForm rTilde p).trace :=
  rfl

@[simp]
theorem tangentialGradNormSq_const_right (r : ℝ² → ℝ³) (c : ℝ³) (p : ℝ²) :
    tangentialGradNormSq r (fun _ ↦ c) p = 0 := by
  simp [tangentialGradNormSq_def, firstFundForm_const]

/-- Explicit coordinate formula $\frac{G\tilde{E} - 2F\tilde{F} + E\tilde{G}}{EG - F^2}$ for
`tangentialGradNormSq r rTilde p` at a regular point (`0 < det I(p)`). -/
theorem tangentialGradNormSq_eq_div_det {r rTilde : ℝ² → ℝ³} {p : ℝ²}
    (hdet : 0 < (ParametricSurface.firstFundForm r p).det) :
    tangentialGradNormSq r rTilde p =
      (ParametricSurface.firstFundForm r p 1 1 * ParametricSurface.firstFundForm rTilde p 0 0 -
        2 * ParametricSurface.firstFundForm r p 0 1 * ParametricSurface.firstFundForm rTilde p 0 1 +
        ParametricSurface.firstFundForm r p 0 0 * ParametricSurface.firstFundForm rTilde p 1 1) /
      (ParametricSurface.firstFundForm r p).det := by
  have hsymm : ParametricSurface.firstFundForm r p 1 0 =
      ParametricSurface.firstFundForm r p 0 1 := by
    simpa using congr_fun (congr_fun (ParametricSurface.firstFundForm_isSymm r p) 0) 1
  have hsymmT : ParametricSurface.firstFundForm rTilde p 1 0 =
      ParametricSurface.firstFundForm rTilde p 0 1 := by
    simpa using congr_fun (congr_fun (ParametricSurface.firstFundForm_isSymm rTilde p) 0) 1
  rw [tangentialGradNormSq_def, ParametricSurface.invFirstFundForm_def, Matrix.inv_def,
    Ring.inverse_eq_inv, Matrix.smul_mul, Matrix.trace_smul, Matrix.adjugate_fin_two,
    Matrix.trace_fin_two]
  simp only [Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, hsymm, hsymmT]
  field_simp [hdet.ne']; ring

/-- On an isometric flat chart (`ParametricSurface.firstFundForm r p = 1`), `tangentialGradNormSq`
reduces to $\|\tilde{r}_u(p)\|^2 + \|\tilde{r}_v(p)\|^2$. -/
theorem tangentialGradNormSq_of_firstFundForm_eq_one {r rTilde : ℝ² → ℝ³} {p : ℝ²}
    (hI : ParametricSurface.firstFundForm r p = 1) :
    tangentialGradNormSq r rTilde p =
      ‖ParametricSurface.paramTangent rTilde p 0‖ ^ 2 +
        ‖ParametricSurface.paramTangent rTilde p 1‖ ^ 2 := by
  rw [tangentialGradNormSq_def, ParametricSurface.invFirstFundForm_def, hI, inv_one,
    Matrix.one_mul, Matrix.trace_fin_two]
  simp [ParametricSurface.firstFundForm_apply]

private theorem tangentialGradNormSq_eq_orthoParam_norm_sq {r rTilde : ℝ² → ℝ³} {p : ℝ²}
    (hdet : 0 < (ParametricSurface.firstFundForm r p).det) :
    tangentialGradNormSq r rTilde p =
      ‖fderiv ℝ rTilde p (orthoParam1 r p)‖ ^ 2 + ‖fderiv ℝ rTilde p (orthoParam2 r p)‖ ^ 2 := by
  obtain ⟨h00, h01, h11⟩ := firstFundForm_rTilde_in_orthoParam (rTilde := rTilde) hdet
  have hE := firstFundForm_zero_zero_pos_of_det_pos hdet
  rw [tangentialGradNormSq_eq_div_det hdet, h00, h01, h11]
  field_simp [hdet.ne', hE.ne']; rw [firstFundForm_det r p]
  simp only [ParametricSurface.firstFundForm_apply]; ring

/-- Nonnegativity of `tangentialGradNormSq r rTilde p` at any regular point of `r`. -/
theorem tangentialGradNormSq_nonneg {r rTilde : ℝ² → ℝ³} {p : ℝ²}
    (hdet : 0 < (ParametricSurface.firstFundForm r p).det) :
    0 ≤ tangentialGradNormSq r rTilde p := by
  rw [tangentialGradNormSq_eq_orthoParam_norm_sq hdet]; positivity

/-- At a regular point of `r`, `tangentialGradNormSq r r p = 2`. -/
theorem tangentialGradNormSq_self {r : ℝ² → ℝ³} {p : ℝ²}
    (hdet : 0 < (ParametricSurface.firstFundForm r p).det) :
    tangentialGradNormSq r r p = 2 := by
  have hnc : ParametricSurface.normalCross r p ≠ 0 :=
    (ParametricSurface.firstFundForm_det_pos_iff r p).mp hdet
  rw [tangentialGradNormSq_def, ParametricSurface.invFirstFundForm_mul_firstFundForm hnc,
    Matrix.trace_one, Fintype.card_fin]
  norm_num

private theorem det_rTilde_eq_det_mul_orthoParam {r rTilde : ℝ² → ℝ³} {p : ℝ²}
    (hdet : 0 < (ParametricSurface.firstFundForm r p).det) :
    let u₁ := fderiv ℝ rTilde p (orthoParam1 r p)
    let u₂ := fderiv ℝ rTilde p (orthoParam2 r p)
    (ParametricSurface.firstFundForm rTilde p).det =
      (ParametricSurface.firstFundForm r p).det * (‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 - ⟪u₁, u₂⟫ ^ 2) := by
  intro u₁ u₂
  obtain ⟨h00, h01, h11⟩ := firstFundForm_rTilde_in_orthoParam (rTilde := rTilde) hdet
  have hE := firstFundForm_zero_zero_pos_of_det_pos hdet
  have hsymmT : ParametricSurface.firstFundForm rTilde p 1 0 =
      ParametricSurface.firstFundForm rTilde p 0 1 := by
    simpa using congr_fun (congr_fun (ParametricSurface.firstFundForm_isSymm rTilde p) 0) 1
  rw [Matrix.det_fin_two]; simp only [Fin.isValue, hsymmT]; rw [h00, h01, h11]
  dsimp only [u₁, u₂]; field_simp [hE.ne']
  linear_combination
    -⟪fderiv ℝ rTilde p (orthoParam1 r p), fderiv ℝ rTilde p (orthoParam2 r p)⟫ ^ 2 *
      Real.sq_sqrt hdet.le

private theorem areaElement_rTilde_eq_mul_orthoParam {r rTilde : ℝ² → ℝ³} {p : ℝ²}
    (hdet : 0 < (ParametricSurface.firstFundForm r p).det) :
    let u₁ := fderiv ℝ rTilde p (orthoParam1 r p)
    let u₂ := fderiv ℝ rTilde p (orthoParam2 r p)
    ParametricSurface.areaElement rTilde p =
      ParametricSurface.areaElement r p * Real.sqrt (‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 - ⟪u₁, u₂⟫ ^ 2) := by
  intro u₁ u₂
  rw [ParametricSurface.areaElement_def, ParametricSurface.areaElement_def,
    det_rTilde_eq_det_mul_orthoParam hdet, Real.sqrt_mul hdet.le]

/-- Continuous Dirichlet energy functional
$E_D(f) = \frac{1}{2} \int_{\Omega} \mathrm{trace}(I^{-1} \tilde{I}) \sqrt{\det I}\,\mathrm{d}p$
of a surface map from `(Ω, r)` to `rTilde`. -/
def continuousDirichletEnergy (Ω : Set ℝ²) (r rTilde : ℝ² → ℝ³) : ℝ :=
  (1 / 2 : ℝ) * ∫ p in Ω, tangentialGradNormSq r rTilde p * ParametricSurface.areaElement r p

theorem continuousDirichletEnergy_def (Ω : Set ℝ²) (r rTilde : ℝ² → ℝ³) :
    continuousDirichletEnergy Ω r rTilde =
      (1 / 2 : ℝ) * ∫ p in Ω, tangentialGradNormSq r rTilde p * ParametricSurface.areaElement r p :=
  rfl

/-- Parametric image surface area functional $\mathcal{A}(f) = \int_{\Omega} \sqrt{\det \tilde{I}}
\,\mathrm{d}p$. -/
def continuousImageArea (Ω : Set ℝ²) (rTilde : ℝ² → ℝ³) : ℝ :=
  ∫ p in Ω, ParametricSurface.areaElement rTilde p

theorem continuousImageArea_def (Ω : Set ℝ²) (rTilde : ℝ² → ℝ³) :
    continuousImageArea Ω rTilde = ∫ p in Ω, ParametricSurface.areaElement rTilde p := rfl

/-- Continuous conformal energy functional
$E_C(f) = \frac{1}{2} \int_{\mathcal{M}} \|\nabla_{\mathcal{M}} f\|_F^2\,\mathrm{d}\sigma -
\mathcal{A}(f)$ defined as the difference between the continuous Dirichlet energy and the image
surface area. -/
def continuousConformalEnergy (Ω : Set ℝ²) (r rTilde : ℝ² → ℝ³) : ℝ :=
  continuousDirichletEnergy Ω r rTilde - continuousImageArea Ω rTilde

theorem continuousConformalEnergy_def (Ω : Set ℝ²) (r rTilde : ℝ² → ℝ³) :
    continuousConformalEnergy Ω r rTilde =
      continuousDirichletEnergy Ω r rTilde - continuousImageArea Ω rTilde := rfl

end ConformalEnergy

/-! ### Part 4: Hutchinson / Pinkall–Polthier conformal energy theorem and degeneration -/

section ConformalEnergyTheorems

/-- **Pointwise conformal energy inequality.** At any regular point $p$ (`0 < det I(p)`), the
pointwise conformal energy density
$\frac{1}{2} \mathrm{trace}(I(p)^{-1}\tilde{I}(p))\sqrt{\det I(p)} - \sqrt{\det \tilde{I}(p)}$ is
nonnegative. -/
theorem pointwiseConformalEnergy_nonneg {r rTilde : ℝ² → ℝ³} {p : ℝ²}
    (hr : 0 < (ParametricSurface.firstFundForm r p).det) :
    0 ≤ (1 / 2 : ℝ) * tangentialGradNormSq r rTilde p * ParametricSurface.areaElement r p -
      ParametricSurface.areaElement rTilde p := by
  rw [tangentialGradNormSq_eq_orthoParam_norm_sq hr,
    areaElement_rTilde_eq_mul_orthoParam (rTilde := rTilde) hr]
  set u₁ := fderiv ℝ rTilde p (orthoParam1 r p); set u₂ := fderiv ℝ rTilde p (orthoParam2 r p)
  have hcs : 0 ≤ ‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 - ⟪u₁, u₂⟫ ^ 2 := by
    have habs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u₁ u₂) 2
    rw [sq_abs, mul_pow] at habs; linarith
  have hle : Real.sqrt (‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 - ⟪u₁, u₂⟫ ^ 2) ≤
      (1 / 2 : ℝ) * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) := by
    refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
    rw [Real.sq_sqrt hcs]; nlinarith [sq_nonneg (‖u₁‖ ^ 2 - ‖u₂‖ ^ 2), sq_nonneg ⟪u₁, u₂⟫]
  nlinarith [hle, ParametricSurface.areaElement_nonneg r p]

/-- **Pointwise conformal energy vanishing (weak conformality).** At any regular point $p$
(`0 < det I(p)`), the pointwise conformal energy density vanishes if and only if
$\tilde{I}(p) = \eta I(p)$ for some $\eta \ge 0$. -/
theorem pointwiseConformalEnergy_eq_zero_iff {r rTilde : ℝ² → ℝ³} {p : ℝ²}
    (hr : 0 < (ParametricSurface.firstFundForm r p).det) :
    (1 / 2 : ℝ) * tangentialGradNormSq r rTilde p * ParametricSurface.areaElement r p -
        ParametricSurface.areaElement rTilde p = 0 ↔
      ∃ η : ℝ, 0 ≤ η ∧
        ParametricSurface.firstFundForm rTilde p = η • ParametricSurface.firstFundForm r p := by
  rw [tangentialGradNormSq_eq_orthoParam_norm_sq hr,
    areaElement_rTilde_eq_mul_orthoParam (rTilde := rTilde) hr]
  set u₁ := fderiv ℝ rTilde p (orthoParam1 r p); set u₂ := fderiv ℝ rTilde p (orthoParam2 r p)
  have hd_pos : 0 < ParametricSurface.areaElement r p :=
    (ParametricSurface.areaElement_pos_iff r p).mpr
      ((ParametricSurface.firstFundForm_det_pos_iff r p).mp hr)
  have hcs : 0 ≤ ‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 - ⟪u₁, u₂⟫ ^ 2 := by
    have habs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u₁ u₂) 2
    rw [sq_abs, mul_pow] at habs; linarith
  refine ⟨fun hzero ↦ ?_, ?_⟩
  · have hfactor : (1 / 2 : ℝ) * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) =
        Real.sqrt (‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 - ⟪u₁, u₂⟫ ^ 2) := by
      have hmul : ParametricSurface.areaElement r p * ((1 / 2 : ℝ) * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) -
          Real.sqrt (‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 - ⟪u₁, u₂⟫ ^ 2)) = 0 := by linarith
      linarith [(mul_eq_zero.mp hmul).resolve_left hd_pos.ne']
    have hsq_eq : ((1 / 2 : ℝ) * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2)) ^ 2 -
        (‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 - ⟪u₁, u₂⟫ ^ 2) = 0 := by
      rw [hfactor, Real.sq_sqrt hcs, sub_self]
    have hsum_sq : (‖u₁‖ ^ 2 - ‖u₂‖ ^ 2) ^ 2 / 4 + ⟪u₁, u₂⟫ ^ 2 = 0 := by linarith [hsq_eq]
    have hnorm_eq : ‖u₁‖ ^ 2 = ‖u₂‖ ^ 2 := by
      have h0 : (‖u₁‖ ^ 2 - ‖u₂‖ ^ 2) ^ 2 = 0 := by
        nlinarith [sq_nonneg (‖u₁‖ ^ 2 - ‖u₂‖ ^ 2), sq_nonneg ⟪u₁, u₂⟫, hsum_sq]
      linarith [sq_eq_zero_iff.mp h0]
    have hinner_eq : ⟪u₁, u₂⟫ = 0 := sq_eq_zero_iff.mp
      (by nlinarith [sq_nonneg (‖u₁‖ ^ 2 - ‖u₂‖ ^ 2), sq_nonneg ⟪u₁, u₂⟫, hsum_sq])
    exact ⟨‖u₁‖ ^ 2, sq_nonneg _,
      (firstFundForm_eq_smul_iff_orthoParam hr (‖u₁‖ ^ 2)).mpr
        ⟨rfl, hnorm_eq.symm, hinner_eq⟩⟩
  · rintro ⟨η, hη_nonneg, hmat⟩
    obtain ⟨hu₁, hu₂, hu12⟩ := (firstFundForm_eq_smul_iff_orthoParam hr η).mp hmat
    rw [hu₁, hu₂, hu12]
    have hsqrt : Real.sqrt (η * η - 0 ^ 2) = η := by
      rw [zero_pow two_ne_zero, sub_zero, ← sq, Real.sqrt_sq hη_nonneg]
    rw [hsqrt]; ring

/-- **Pointwise conformal energy vanishing (immersive conformality).** When both `r` and `rTilde`
have positive metric determinants at `p`, the pointwise conformal energy density vanishes if and
only if $\tilde{I}(p) = \eta I(p)$ for some strictly positive $\eta > 0$. -/
theorem pointwiseConformalEnergy_eq_zero_iff_pos {r rTilde : ℝ² → ℝ³} {p : ℝ²}
    (hr : 0 < (ParametricSurface.firstFundForm r p).det)
    (hrTilde : 0 < (ParametricSurface.firstFundForm rTilde p).det) :
    (1 / 2 : ℝ) * tangentialGradNormSq r rTilde p * ParametricSurface.areaElement r p -
        ParametricSurface.areaElement rTilde p = 0 ↔
      ∃ η : ℝ, 0 < η ∧
        ParametricSurface.firstFundForm rTilde p = η • ParametricSurface.firstFundForm r p := by
  rw [pointwiseConformalEnergy_eq_zero_iff hr]
  refine ⟨?_, fun ⟨η, hη, hmat⟩ ↦ ⟨η, hη.le, hmat⟩⟩
  rintro ⟨η, hη, hmat⟩; refine ⟨η, lt_of_le_of_ne hη ?_, hmat⟩
  rintro rfl; rw [zero_smul] at hmat; rw [hmat,
    Matrix.det_zero] at hrTilde; exact lt_irrefl 0 hrTilde

/-- Expressing `continuousConformalEnergy` as a single integral over `Ω` when both energy terms
are integrable on `Ω`. -/
theorem continuousConformalEnergy_eq_setIntegral {Ω : Set ℝ²} {r rTilde : ℝ² → ℝ³}
    (hIntD : IntegrableOn
      (fun p ↦ tangentialGradNormSq r rTilde p * ParametricSurface.areaElement r p) Ω)
    (hIntA : IntegrableOn (ParametricSurface.areaElement rTilde) Ω) :
    continuousConformalEnergy Ω r rTilde =
      ∫ p in Ω, ((1 / 2 : ℝ) * tangentialGradNormSq r rTilde p *
        ParametricSurface.areaElement r p - ParametricSurface.areaElement rTilde p) := by
  rw [continuousConformalEnergy_def, continuousDirichletEnergy_def, continuousImageArea_def,
    ← integral_const_mul, ← integral_sub (hIntD.const_mul (1 / 2 : ℝ)) hIntA]
  congr 1 with p; ring

/-- **Integral conformal energy nonnegativity (Hutchinson / Pinkall–Polthier).** On any measurable
domain $\Omega$ where `r` has positive metric determinant and the Dirichlet and area densities are
integrable, $E_C(f) \ge 0$. -/
theorem continuousConformalEnergy_nonneg {Ω : Set ℝ²} {r rTilde : ℝ² → ℝ³}
    (hΩ : MeasurableSet Ω) (hr : ∀ p ∈ Ω, 0 < (ParametricSurface.firstFundForm r p).det)
    (hIntD : IntegrableOn
      (fun p ↦ tangentialGradNormSq r rTilde p * ParametricSurface.areaElement r p) Ω)
    (hIntA : IntegrableOn (ParametricSurface.areaElement rTilde) Ω) :
    0 ≤ continuousConformalEnergy Ω r rTilde := by
  rw [continuousConformalEnergy_eq_setIntegral hIntD hIntA]
  exact setIntegral_nonneg hΩ fun p hp ↦ pointwiseConformalEnergy_nonneg (hr p hp)

private theorem continuousOn_paramTangent {U : Set ℝ²} {r : ℝ² → ℝ³} (hU : IsOpen U)
    (hr : ContDiffOn ℝ 1 r U) (i : Fin 2) :
    ContinuousOn (fun p ↦ ParametricSurface.paramTangent r p i) U :=
  (ContinuousLinearMap.apply ℝ ℝ³ (EuclideanSpace.single i 1)).continuous.comp_continuousOn
    (hr.continuousOn_fderiv_of_isOpen hU le_rfl)

private theorem continuousOn_firstFundForm_entry {U : Set ℝ²} {r : ℝ² → ℝ³}
    (hU : IsOpen U) (hr : ContDiffOn ℝ 1 r U) (i j : Fin 2) :
    ContinuousOn (fun p ↦ ParametricSurface.firstFundForm r p i j) U := by
  simp only [ParametricSurface.firstFundForm_apply]
  exact (continuousOn_paramTangent hU hr i).inner (continuousOn_paramTangent hU hr j)

private theorem continuousOn_firstFundForm_det {U : Set ℝ²} {r : ℝ² → ℝ³}
    (hU : IsOpen U) (hr : ContDiffOn ℝ 1 r U) :
    ContinuousOn (fun p ↦ (ParametricSurface.firstFundForm r p).det) U := by
  have heq : (fun p ↦ (ParametricSurface.firstFundForm r p).det) =
      fun p ↦ ParametricSurface.firstFundForm r p 0 0 * ParametricSurface.firstFundForm r p 1 1 -
        ParametricSurface.firstFundForm r p 0 1 * ParametricSurface.firstFundForm r p 1 0 :=
    funext fun p ↦ Matrix.det_fin_two (ParametricSurface.firstFundForm r p)
  rw [heq]
  exact ((continuousOn_firstFundForm_entry hU hr 0 0).mul
    (continuousOn_firstFundForm_entry hU hr 1 1)).sub
    ((continuousOn_firstFundForm_entry hU hr 0 1).mul
      (continuousOn_firstFundForm_entry hU hr 1 0))

/-- Continuity of `ParametricSurface.areaElement r` on an open set where `r` is $C^1$. -/
theorem continuousOn_areaElement {U : Set ℝ²} {r : ℝ² → ℝ³} (hU : IsOpen U)
    (hr : ContDiffOn ℝ 1 r U) : ContinuousOn (ParametricSurface.areaElement r) U :=
  Real.continuous_sqrt.comp_continuousOn (continuousOn_firstFundForm_det hU hr)

/-- Continuity of `tangentialGradNormSq r rTilde` on an open set where `r` and `rTilde` are $C^1$
and `r` has strictly positive metric determinant. -/
theorem continuousOn_tangentialGradNormSq {U : Set ℝ²} {r rTilde : ℝ² → ℝ³} (hU : IsOpen U)
    (hr : ContDiffOn ℝ 1 r U) (hrTilde : ContDiffOn ℝ 1 rTilde U)
    (hdet : ∀ p ∈ U, 0 < (ParametricSurface.firstFundForm r p).det) :
    ContinuousOn (tangentialGradNormSq r rTilde) U := by
  have hnum : ContinuousOn
      (fun p ↦ ParametricSurface.firstFundForm r p 1 1 *
          ParametricSurface.firstFundForm rTilde p 0 0 -
        2 * ParametricSurface.firstFundForm r p 0 1 *
          ParametricSurface.firstFundForm rTilde p 0 1 +
        ParametricSurface.firstFundForm r p 0 0 *
          ParametricSurface.firstFundForm rTilde p 1 1) U :=
    (((continuousOn_firstFundForm_entry hU hr 1 1).mul
        (continuousOn_firstFundForm_entry hU hrTilde 0 0)).sub
      ((continuousOn_const.mul (continuousOn_firstFundForm_entry hU hr 0 1)).mul
        (continuousOn_firstFundForm_entry hU hrTilde 0 1))).add
      ((continuousOn_firstFundForm_entry hU hr 0 0).mul
        (continuousOn_firstFundForm_entry hU hrTilde 1 1))
  exact (hnum.div (continuousOn_firstFundForm_det hU hr) fun p hp ↦ (hdet p hp).ne').congr
    fun p hp ↦ tangentialGradNormSq_eq_div_det (hdet p hp)

/-- **Integral conformal energy vanishing theorem (Hutchinson / Pinkall–Polthier).** On an open
domain $\Omega \subset \mathbb{R}^2$ where `r` and `rTilde` are $C^1$ immersions with integrable
Dirichlet and area densities, $E_C(f) = 0$ holds if and only if `IsConformalSurfaceMap Ω r rTilde`
holds. -/
theorem continuousConformalEnergy_eq_zero_iff {Ω : Set ℝ²} {r rTilde : ℝ² → ℝ³}
    (hΩ : IsOpen Ω) (hr : ContDiffOn ℝ 1 r Ω) (hrTilde : ContDiffOn ℝ 1 rTilde Ω)
    (hr_det : ∀ p ∈ Ω, 0 < (ParametricSurface.firstFundForm r p).det)
    (hrTilde_det : ∀ p ∈ Ω, 0 < (ParametricSurface.firstFundForm rTilde p).det)
    (hIntD : IntegrableOn
      (fun p ↦ tangentialGradNormSq r rTilde p * ParametricSurface.areaElement r p) Ω)
    (hIntA : IntegrableOn (ParametricSurface.areaElement rTilde) Ω) :
    continuousConformalEnergy Ω r rTilde = 0 ↔ IsConformalSurfaceMap Ω r rTilde := by
  set g : ℝ² → ℝ := fun p ↦
    (1 / 2 : ℝ) * tangentialGradNormSq r rTilde p * ParametricSurface.areaElement r p -
      ParametricSurface.areaElement rTilde p
  have hIntG : Integrable g (volume.restrict Ω) :=
    ((hIntD.const_mul (1 / 2 : ℝ)).sub hIntA).congr
      (Filter.Eventually.of_forall fun p ↦ by dsimp [g]; ring)
  have hContG : ContinuousOn g Ω :=
    ((continuousOn_const.mul (continuousOn_tangentialGradNormSq hΩ hr hrTilde hr_det)).mul
      (continuousOn_areaElement hΩ hr)).sub (continuousOn_areaElement hΩ hrTilde)
  have hNonnegAE : 0 ≤ᵐ[volume.restrict Ω] g :=
    (ae_restrict_iff' hΩ.measurableSet).mpr
      (ae_of_all volume fun p hp ↦ pointwiseConformalEnergy_nonneg (hr_det p hp))
  rw [continuousConformalEnergy_eq_setIntegral hIntD hIntA]
  change ∫ p in Ω, g p = 0 ↔ IsConformalSurfaceMap Ω r rTilde
  rw [integral_eq_zero_iff_of_nonneg_ae hNonnegAE hIntG]
  refine ⟨fun hae ↦ ?_, fun ⟨η, hη_pos, hη_eq⟩ ↦ ?_⟩
  · have hEqOn : EqOn g 0 Ω := Measure.eqOn_open_of_ae_eq hae hΩ hContG continuousOn_const
    rw [isConformalSurfaceMap_iff_angle_fderiv_eq hr_det]
    intro p hp
    exact (firstFundForm_eq_pos_smul_iff_angle_fderiv_eq (hr_det p hp)).mp
      ((pointwiseConformalEnergy_eq_zero_iff_pos (hr_det p hp) (hrTilde_det p hp)).mp (hEqOn hp))
  · exact (ae_restrict_iff' hΩ.measurableSet).mpr (ae_of_all volume fun p hp ↦
      (pointwiseConformalEnergy_eq_zero_iff_pos (hr_det p hp) (hrTilde_det p hp)).mpr
        ⟨η p, hη_pos p hp, hη_eq p hp⟩)

/-- Automatic `IntegrableOn` of the Dirichlet integrand on any subset $\Omega \subseteq K$ of a
compact set $K \subseteq U$ inside an open neighborhood $U$ where `r` and `rTilde` are $C^1$ and
`det I > 0`. -/
theorem integrableOn_dirichletIntegrand_of_subset_compact {Ω K U : Set ℝ²} {r rTilde : ℝ² → ℝ³}
    (hU : IsOpen U) (hK : IsCompact K) (hΩK : Ω ⊆ K) (hKU : K ⊆ U)
    (hr : ContDiffOn ℝ 1 r U) (hrTilde : ContDiffOn ℝ 1 rTilde U)
    (hr_det : ∀ p ∈ U, 0 < (ParametricSurface.firstFundForm r p).det) :
    IntegrableOn
      (fun p ↦ tangentialGradNormSq r rTilde p * ParametricSurface.areaElement r p) Ω :=
  (((continuousOn_tangentialGradNormSq hU hr hrTilde hr_det).mul
    (continuousOn_areaElement hU hr)).mono hKU).integrableOn_compact hK |>.mono_set hΩK

/-- Automatic `IntegrableOn` of `ParametricSurface.areaElement rTilde` on any subset
$\Omega \subseteq K$ of a compact set $K \subseteq U$ inside an open neighborhood $U$ where
`rTilde` is $C^1$. -/
theorem integrableOn_areaDensity_of_subset_compact {Ω K U : Set ℝ²} {rTilde : ℝ² → ℝ³}
    (hU : IsOpen U) (hK : IsCompact K) (hΩK : Ω ⊆ K) (hKU : K ⊆ U)
    (hrTilde : ContDiffOn ℝ 1 rTilde U) :
    IntegrableOn (ParametricSurface.areaElement rTilde) Ω :=
  ((continuousOn_areaElement hU hrTilde).mono hKU).integrableOn_compact hK |>.mono_set hΩK

/-- **Constant-map degeneration of Dirichlet energy.** A constant target map `fun _ ↦ c` has zero
continuous Dirichlet energy. -/
@[simp]
theorem continuousDirichletEnergy_const (Ω : Set ℝ²) (r : ℝ² → ℝ³) (c : ℝ³) :
    continuousDirichletEnergy Ω r (fun _ ↦ c) = 0 := by
  simp [continuousDirichletEnergy_def]

/-- **Constant-map degeneration of image area.** A constant target map `fun _ ↦ c` collapses the
image surface to zero area. -/
@[simp]
theorem continuousImageArea_const (Ω : Set ℝ²) (c : ℝ³) :
    continuousImageArea Ω (fun _ ↦ c) = 0 := by
  simp [continuousImageArea_def, areaElement_const]

/-- **Constant-map degeneration of conformal energy.** A constant target map `fun _ ↦ c` is a
trivial zero-energy solution ($E_C(\mathrm{const}) = 0$). -/
@[simp]
theorem continuousConformalEnergy_const (Ω : Set ℝ²) (r : ℝ² → ℝ³) (c : ℝ³) :
    continuousConformalEnergy Ω r (fun _ ↦ c) = 0 := by
  simp [continuousConformalEnergy_def]

/-- **Non-conformality of constant maps.** On any nonempty domain $\Omega$ where `r` has positive
metric determinant, a constant map `fun _ ↦ c` is not a conformal surface map (`η > 0` fails). -/
theorem not_isConformalSurfaceMap_const {Ω : Set ℝ²} {r : ℝ² → ℝ³} (c : ℝ³)
    (hΩ : Ω.Nonempty) (hr : ∀ p ∈ Ω, 0 < (ParametricSurface.firstFundForm r p).det) :
    ¬ IsConformalSurfaceMap Ω r (fun _ ↦ c) := by
  rintro ⟨η, hη_pos, hη_eq⟩; rcases hΩ with ⟨p, hp⟩
  have hE := firstFundForm_zero_zero_pos_of_det_pos (hr p hp)
  have h00 := congr_fun (congr_fun (hη_eq p hp) 0) 0
  rw [firstFundForm_const] at h00
  change (0 : ℝ) = η p * ParametricSurface.firstFundForm r p 0 0 at h00
  linarith [mul_pos (hη_pos p hp) hE]

end ConformalEnergyTheorems

end Papers.arxiv_2311_18474

end
