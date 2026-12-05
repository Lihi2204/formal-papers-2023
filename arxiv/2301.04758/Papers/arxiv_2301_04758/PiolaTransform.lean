module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Olivier, Terry S. Haut, "High-Order
   Mixed Finite Element Variable Eddington Factor Methods", arXiv:2301.04758,
   https://arxiv.org/abs/2301.04758. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.Jacobian

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Finite Element Integration Transformations and the Contravariant Piola Transform

This module formalizes the two-dimensional finite element Jacobian, Frobenius contraction,
tangent/cotangent bi-orthonormal bases, scalar and componentwise vector pullback transformations,
and the contravariant Piola transformation from Samuel Olivier and Terry S. Haut, *High-Order Mixed
Finite Element Variable Eddington Factor Methods* (`arXiv:2301.04758`).

## Main declarations

* `Papers.arxiv_2301_04758.jacobianMatrix`, `Papers.arxiv_2301_04758.jacobianDet`
* `Papers.arxiv_2301_04758.grad2D`, `Papers.arxiv_2301_04758.div2D`,
  `Papers.arxiv_2301_04758.frobInner`,
  `Papers.arxiv_2301_04758.frobInner_eq_trace_mul_transpose`
* `Papers.arxiv_2301_04758.tangentBasis`, `Papers.arxiv_2301_04758.cotangentBasis`,
  `Papers.arxiv_2301_04758.dotProduct_cotangentBasis_tangentBasis`,
  `Papers.arxiv_2301_04758.eq_sum_cotangentBasis_dotProduct_smul_tangentBasis`,
  `Papers.arxiv_2301_04758.jacobianDet_smul_cotangentBasis_zero`,
  `Papers.arxiv_2301_04758.jacobianDet_smul_cotangentBasis_one`,
  `Papers.arxiv_2301_04758.cotangentBasis_zero_scaleTwo_ne_unscaled_rot`
* `Papers.arxiv_2301_04758.integral_scalar_transform`,
  `Papers.arxiv_2301_04758.grad2D_comp_inv`,
  `Papers.arxiv_2301_04758.jacobianMatrix_comp_inv`,
  `Papers.arxiv_2301_04758.jacobianMatrix_comp_inv_row`
* `Papers.arxiv_2301_04758.contravariantPiola`,
  `Papers.arxiv_2301_04758.contravariantPiola_apply_eq_tangentBasis`,
  `Papers.arxiv_2301_04758.contravariantPiola_inv_apply`

## Source correspondence

*  (`doc.tex`, lines 152–262):
  * Jacobian matrix and determinant (lines 155–161): `jacobianMatrix`, `jacobianDet`
  * Scalar transformation and reference-element integral (,
    , lines 177–189): `integral_scalar_transform`
  * Scalar gradient transformation (, lines 191–197):
    `grad2D_comp_inv`
  * Componentwise vector gradient transformation (,
    , lines 201–220): `jacobianMatrix_comp_inv`,
    `jacobianMatrix_comp_inv_row`
  * Contravariant Piola transformation and tangent-basis expansion (,
    lines 224–238): `contravariantPiola`, `tangentBasis`,
    `contravariantPiola_apply_eq_tangentBasis`
  * Cotangent basis and bi-orthonormality (, lines 240–252):
    `cotangentBasis`, `dotProduct_cotangentBasis_tangentBasis`,
    `eq_sum_cotangentBasis_dotProduct_smul_tangentBasis`
*  (`doc.tex`, lines 1583–1597):
  * Inverse Piola relation (lines 1584–1586): `contravariantPiola_inv_apply`
  * Scaled cotangent-to-tangent rotation via $J \mathbf{F}^{-1} = \mathrm{adj}(\mathbf{F})$
    (lines 1593–1597, 1657–1686): `jacobianDet_smul_cotangentBasis_zero`,
    `jacobianDet_smul_cotangentBasis_one`, `cotangentBasis_zero_scaleTwo_ne_unscaled_rot`

## Formalization Notes

* In `Appendix A` (`doc.tex`, line 1595, `arXiv:2301.04758`), the intermediate relation writes
  $\mathbf{n}_1 = \mathbf{t}_2 \times \hat{\mathbf{e}}_3$ and
  $\mathbf{n}_2 = \hat{\mathbf{e}}_3 \times \mathbf{t}_1$ without the Jacobian determinant factor
  $J$, whereas $\mathbf{F}^{-1} = J^{-1}\,\mathrm{adj}(\mathbf{F})$ yields
  $J \mathbf{n}_1 = \mathbf{t}_2 \times \hat{\mathbf{e}}_3$ and
  $J \mathbf{n}_2 = \hat{\mathbf{e}}_3 \times \mathbf{t}_1$ (used immediately afterwards in lines
  1600–1601 and 1657–1686). We prove the scaled identities `jacobianDet_smul_cotangentBasis_zero`
  and `jacobianDet_smul_cotangentBasis_one` together with the concrete counterexample
  `cotangentBasis_zero_scaleTwo_ne_unscaled_rot` on $T(\xi) = 2\xi$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2301_04758

open MeasureTheory Matrix
open scoped Topology

/-! ### 1. Differential Operators, Jacobian, Frobenius Product, and Tangent/Cotangent Bases -/

/-- The $2 \times 2$ Jacobian matrix $\mathbf{F}(\xi) = \partial \mathbf{T} / \partial \xi$ of a
planar map $T : \mathbb{R}^2 \to \mathbb{R}^2$ at $\xi$, defined as the standard-basis matrix of
the Fréchet derivative `fderiv ℝ T ξ`. -/
def jacobianMatrix (T : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (ξ : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ T ξ).toLinearMap

theorem jacobianMatrix_def (T : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (ξ : Fin 2 → ℝ) :
    jacobianMatrix T ξ = LinearMap.toMatrix' (fderiv ℝ T ξ).toLinearMap := rfl

@[simp, grind =] theorem jacobianMatrix_apply (T : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (ξ : Fin 2 → ℝ)
    (i j : Fin 2) : jacobianMatrix T ξ i j = fderiv ℝ T ξ (Pi.single j 1) i := rfl

/-- Multiplying `jacobianMatrix T ξ` by a displacement vector recovers `fderiv ℝ T ξ`. -/
@[simp] theorem jacobianMatrix_mulVec (T : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (ξ w : Fin 2 → ℝ) :
    jacobianMatrix T ξ *ᵥ w = fderiv ℝ T ξ w := by
  change Matrix.toLin' (LinearMap.toMatrix' (fderiv ℝ T ξ).toLinearMap) w = fderiv ℝ T ξ w
  rw [Matrix.toLin'_toMatrix']; rfl

/-- Entry `(i, j)` of `jacobianMatrix T ξ` is the partial derivative of the `i`-th coordinate of
`T` in the `j`-th coordinate direction when `T` is differentiable at `ξ`. -/
theorem jacobianMatrix_apply_eq_fderiv_coord {T : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {ξ : Fin 2 → ℝ}
    (hT : DifferentiableAt ℝ T ξ) (i j : Fin 2) :
    jacobianMatrix T ξ i j = fderiv ℝ (fun η ↦ T η i) ξ (Pi.single j 1) := by
  have hproj : HasFDerivAt (fun η ↦ T η i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp (fderiv ℝ T ξ)) ξ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt.comp ξ
      hT.hasFDerivAt
  rw [jacobianMatrix_apply, hproj.fderiv]; rfl

/-- The Jacobian determinant $J(\xi) = \det \mathbf{F}(\xi)$ of a planar map $T$ at $\xi$. -/
def jacobianDet (T : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (ξ : Fin 2 → ℝ) : ℝ := (jacobianMatrix T ξ).det

theorem jacobianDet_def (T : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (ξ : Fin 2 → ℝ) :
    jacobianDet T ξ = (jacobianMatrix T ξ).det := rfl

@[simp, grind =] theorem det_jacobianMatrix (T : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (ξ : Fin 2 → ℝ) :
    (jacobianMatrix T ξ).det = jacobianDet T ξ := rfl

/-- Explicit $2 \times 2$ determinant expansion of `jacobianDet T ξ`. -/
theorem jacobianDet_eq (T : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (ξ : Fin 2 → ℝ) :
    jacobianDet T ξ = jacobianMatrix T ξ 0 0 * jacobianMatrix T ξ 1 1 -
      jacobianMatrix T ξ 0 1 * jacobianMatrix T ξ 1 0 :=
  Matrix.det_fin_two (jacobianMatrix T ξ)

/-- Agreement between `jacobianDet T ξ` and `(fderiv ℝ T ξ).det`. -/
theorem fderiv_det_eq_jacobianDet (T : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (ξ : Fin 2 → ℝ) :
    (fderiv ℝ T ξ).det = jacobianDet T ξ := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', ← jacobianMatrix_def, det_jacobianMatrix]

/-- The planar scalar gradient $\nabla u(x) \in \mathbb{R}^2$ whose $i$-th component is the
directional derivative of $u$ along the $i$-th canonical basis vector. -/
def grad2D (u : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ fderiv ℝ u x (Pi.single i 1)

theorem grad2D_def (u : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    grad2D u x = fun i ↦ fderiv ℝ u x (Pi.single i 1) := rfl

@[simp, grind =] theorem grad2D_apply (u : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) (i : Fin 2) :
    grad2D u x i = fderiv ℝ u x (Pi.single i 1) := rfl

/-- Directional derivative as the Euclidean dot product with `grad2D u x`. -/
theorem grad2D_dotProduct (u : (Fin 2 → ℝ) → ℝ) (x w : Fin 2 → ℝ) :
    grad2D u x ⬝ᵥ w = fderiv ℝ u x w := by
  have hw : w = w 0 • Pi.single 0 (1 : ℝ) + w 1 • Pi.single 1 (1 : ℝ) := by
    ext j; fin_cases j <;> simp
  conv_rhs => rw [hw]
  simp [dotProduct, Fin.sum_univ_two, map_add, map_smul, mul_comm]

/-- Each row of `jacobianMatrix v x` is the scalar gradient of the corresponding coordinate of `v`
when `v` is differentiable at `x`. -/
theorem jacobianMatrix_row_eq_grad2D {v : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {x : Fin 2 → ℝ}
    (hv : DifferentiableAt ℝ v x) (i : Fin 2) :
    (fun j ↦ jacobianMatrix v x i j) = grad2D (fun y ↦ v y i) x := by
  ext j; exact jacobianMatrix_apply_eq_fderiv_coord hv i j

/-- The planar divergence $\nabla \cdot v(x) = \mathrm{tr}(\nabla v(x))$ of a vector field
$v : \mathbb{R}^2 \to \mathbb{R}^2$. -/
def div2D (v : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) : ℝ := (jacobianMatrix v x).trace

theorem div2D_def (v : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    div2D v x = (jacobianMatrix v x).trace := rfl

@[simp, grind =] theorem trace_jacobianMatrix (v : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    (jacobianMatrix v x).trace = div2D v x := rfl

/-- Explicit two-term expansion of `div2D v x`. -/
theorem div2D_eq_add (v : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    div2D v x = jacobianMatrix v x 0 0 + jacobianMatrix v x 1 1 :=
  Matrix.trace_fin_two (jacobianMatrix v x)

/-- The Frobenius (double-dot) inner product $A : B = \sum_{i,j} A_{ij} B_{ij}$ of $2 \times 2$
real matrices. -/
def frobInner (A B : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := ∑ i : Fin 2, ∑ j : Fin 2, A i j * B i j

theorem frobInner_def (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    frobInner A B = ∑ i : Fin 2, ∑ j : Fin 2, A i j * B i j := rfl

/-- The Frobenius inner product equals the matrix trace $\mathrm{tr}(A B^{\mathsf{T}})$. -/
theorem frobInner_eq_trace_mul_transpose (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    frobInner A B = (A * Bᵀ).trace := by
  simp [frobInner, Matrix.trace, Matrix.diag, Matrix.mul_apply]

/-- Contracting a $2 \times 2$ matrix against `1` in `frobInner` yields its trace. -/
@[simp] theorem frobInner_one_right (A : Matrix (Fin 2) (Fin 2) ℝ) : frobInner A 1 = A.trace := by
  rw [frobInner_eq_trace_mul_transpose, Matrix.transpose_one, Matrix.mul_one]

/-- The $j$-th tangent basis vector $\mathbf{t}_j(\xi)$, defined as the $j$-th column of the
Jacobian matrix $\mathbf{F}(\xi)$. -/
def tangentBasis (T : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (ξ : Fin 2 → ℝ) (j i : Fin 2) : ℝ :=
  jacobianMatrix T ξ i j

theorem tangentBasis_def (T : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (ξ : Fin 2 → ℝ) (j : Fin 2) :
    tangentBasis T ξ j = fun i ↦ jacobianMatrix T ξ i j := rfl

@[simp, grind =] theorem tangentBasis_apply (T : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (ξ : Fin 2 → ℝ)
    (j i : Fin 2) : tangentBasis T ξ j i = jacobianMatrix T ξ i j := rfl

/-- The $i$-th cotangent basis vector $\mathbf{n}_i(\xi)$, defined as the $i$-th row of the inverse
Jacobian matrix $\mathbf{F}(\xi)^{-1}$. -/
def cotangentBasis (T : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (ξ : Fin 2 → ℝ) (i j : Fin 2) : ℝ :=
  (jacobianMatrix T ξ)⁻¹ i j

theorem cotangentBasis_def (T : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (ξ : Fin 2 → ℝ) (i : Fin 2) :
    cotangentBasis T ξ i = fun j ↦ (jacobianMatrix T ξ)⁻¹ i j := rfl

@[simp, grind =] theorem cotangentBasis_apply (T : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (ξ : Fin 2 → ℝ)
    (i j : Fin 2) : cotangentBasis T ξ i j = (jacobianMatrix T ξ)⁻¹ i j := rfl

/-- Bi-orthonormality $\mathbf{n}_i \cdot \mathbf{t}_j = \delta_{ij}$ of the cotangent and
tangent bases whenever the Jacobian determinant is nonzero. -/
theorem dotProduct_cotangentBasis_tangentBasis {T : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {ξ : Fin 2 → ℝ}
    (hJ : jacobianDet T ξ ≠ 0) (i j : Fin 2) :
    cotangentBasis T ξ i ⬝ᵥ tangentBasis T ξ j = if i = j then 1 else 0 := by
  have hunit : IsUnit (jacobianMatrix T ξ).det := isUnit_iff_ne_zero.mpr hJ
  have hmul := congrArg (fun M ↦ M i j) (Matrix.nonsing_inv_mul (jacobianMatrix T ξ) hunit)
  simpa [dotProduct, Matrix.mul_apply, Matrix.one_apply] using hmul

/-- Expansion of any vector $v \in \mathbb{R}^2$ in the tangent basis via cotangent dual
coordinates $v = \sum_i (\mathbf{n}_i \cdot v) \mathbf{t}_i$. -/
theorem eq_sum_cotangentBasis_dotProduct_smul_tangentBasis {T : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {ξ : Fin 2 → ℝ} (hJ : jacobianDet T ξ ≠ 0) (v : Fin 2 → ℝ) :
    v = ∑ i : Fin 2, (cotangentBasis T ξ i ⬝ᵥ v) • tangentBasis T ξ i := by
  have hunit : IsUnit (jacobianMatrix T ξ).det := isUnit_iff_ne_zero.mpr hJ
  have hmv : jacobianMatrix T ξ *ᵥ ((jacobianMatrix T ξ)⁻¹ *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  ext k; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using (congrFun hmv k).symm

/-- Scaled 90-degree clockwise rotation identity
$J \mathbf{n}_1 = (F_{22}, -F_{12})^{\mathsf{T}} = \mathbf{t}_2 \times \hat{\mathbf{e}}_3$ when
$J(\xi) \neq 0$, giving the first row of $J \mathbf{F}^{-1} = \mathrm{adj}(\mathbf{F})$. -/
theorem jacobianDet_smul_cotangentBasis_zero {T : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {ξ : Fin 2 → ℝ}
    (hJ : jacobianDet T ξ ≠ 0) :
    jacobianDet T ξ • cotangentBasis T ξ 0 =
      ![jacobianMatrix T ξ 1 1, -jacobianMatrix T ξ 0 1] := by
  ext j; rw [Pi.smul_apply, cotangentBasis_apply, Matrix.inv_def, Matrix.smul_apply,
    Ring.inverse_eq_inv', smul_eq_mul, smul_eq_mul, ← mul_assoc, det_jacobianMatrix,
    mul_inv_cancel₀ hJ, one_mul, Matrix.adjugate_fin_two]; fin_cases j <;> rfl

/-- Scaled 90-degree counterclockwise rotation identity
$J \mathbf{n}_2 = (-F_{21}, F_{11})^{\mathsf{T}} = \hat{\mathbf{e}}_3 \times \mathbf{t}_1$ when
$J(\xi) \neq 0$, giving the second row of $J \mathbf{F}^{-1} = \mathrm{adj}(\mathbf{F})$. -/
theorem jacobianDet_smul_cotangentBasis_one {T : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {ξ : Fin 2 → ℝ}
    (hJ : jacobianDet T ξ ≠ 0) :
    jacobianDet T ξ • cotangentBasis T ξ 1 =
      ![-jacobianMatrix T ξ 1 0, jacobianMatrix T ξ 0 0] := by
  ext j; rw [Pi.smul_apply, cotangentBasis_apply, Matrix.inv_def, Matrix.smul_apply,
    Ring.inverse_eq_inv', smul_eq_mul, smul_eq_mul, ← mul_assoc, det_jacobianMatrix,
    mul_inv_cancel₀ hJ, one_mul, Matrix.adjugate_fin_two]; fin_cases j <;> rfl

/-- Concrete counterexample on the orientation-preserving scaling map $T(\xi) = 2\xi$ (`J = 4 > 0`)
showing that the unscaled rotation identity $\mathbf{n}_1 = \mathbf{t}_2 \times \hat{\mathbf{e}}_3$
fails without the Jacobian determinant factor $J$: here $\mathbf{n}_1 = (1/2, 0)$ whereas
$(t_{2,2}, -t_{2,1}) = (2, 0)$. -/
theorem cotangentBasis_zero_scaleTwo_ne_unscaled_rot (ξ : Fin 2 → ℝ) :
    let T : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun η ↦ (2 : ℝ) • η
    jacobianDet T ξ = 4 ∧ cotangentBasis T ξ 0 = ![(2 : ℝ)⁻¹, 0] ∧
      ![tangentBasis T ξ 1 1, -tangentBasis T ξ 1 0] = ![(2 : ℝ), 0] ∧
      cotangentBasis T ξ 0 ≠ ![tangentBasis T ξ 1 1, -tangentBasis T ξ 1 0] := by
  intro T
  have hderiv : HasFDerivAt T ((2 : ℝ) • ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) ξ :=
    ((2 : ℝ) • ContinuousLinearMap.id ℝ (Fin 2 → ℝ)).hasFDerivAt
  have hF : jacobianMatrix T ξ = Matrix.of ![![2, 0], ![0, 2]] := by
    ext i j; rw [jacobianMatrix_apply, hderiv.fderiv]; fin_cases i <;> fin_cases j <;> simp
  have hJ : jacobianDet T ξ = 4 := by rw [jacobianDet_def, hF, Matrix.det_fin_two]; norm_num
  have hcot : cotangentBasis T ξ 0 = ![(2 : ℝ)⁻¹, 0] := by
    have hsc := jacobianDet_smul_cotangentBasis_zero (T := T) (ξ := ξ) (by linarith)
    rw [hJ, hF] at hsc; ext j; have hj := congrFun hsc j; fin_cases j <;> simp at hj ⊢ <;> linarith
  have hrot : ![tangentBasis T ξ 1 1, -tangentBasis T ξ 1 0] = ![(2 : ℝ), 0] := by
    ext j; fin_cases j <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, tangentBasis_apply, hF]; norm_num
  refine ⟨hJ, hcot, hrot, ?_⟩
  rw [hcot, hrot]; intro hEq; have h0 := congrFun hEq 0; norm_num at h0

/-! ### 2. Scalar and Componentwise Vector Transformations -/

/-- Change of variables for integrating a scalar function $u = \hat{u} \circ T^{-1}$ over a curved
element $T(\hat{K})$: when $J > 0$ on $\hat{K}$,
$\int_{T(\hat{K})} (\hat{u} \circ T^{-1})\,dx = \int_{\hat{K}} \hat{u}(\xi) J(\xi)\,d\xi$. -/
theorem integral_scalar_transform {T Tinv : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {Khat : Set (Fin 2 → ℝ)}
    (hKhat : MeasurableSet Khat) (hT : ∀ ξ ∈ Khat, DifferentiableAt ℝ T ξ)
    (hLeft : ∀ ξ ∈ Khat, Tinv (T ξ) = ξ) (hPos : ∀ ξ ∈ Khat, 0 < jacobianDet T ξ)
    (uhat : (Fin 2 → ℝ) → ℝ) :
    (∫ x in T '' Khat, uhat (Tinv x)) = ∫ ξ in Khat, uhat ξ * jacobianDet T ξ := by
  have hinj : Set.InjOn T Khat := fun ξ₁ h₁ ξ₂ h₂ hEq ↦ by rw [← hLeft ξ₁ h₁, ← hLeft ξ₂ h₂, hEq]
  have hf' : ∀ ξ ∈ Khat, HasFDerivWithinAt T (fderiv ℝ T ξ) Khat ξ :=
    fun ξ hξ ↦ (hT ξ hξ).hasFDerivAt.hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hKhat hf' hinj (fun x ↦ uhat (Tinv x))]
  refine setIntegral_congr_fun hKhat fun ξ hξ ↦ ?_
  simp only [fderiv_det_eq_jacobianDet, abs_of_pos (hPos ξ hξ), hLeft ξ hξ, smul_eq_mul, mul_comm]

/-- Jacobian matrix of a local left inverse `Tinv` at `T ξ` equals `(jacobianMatrix T ξ)⁻¹`. -/
theorem jacobianMatrix_inv_eq_nonsing_inv {T Tinv : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {ξ : Fin 2 → ℝ} (hT : DifferentiableAt ℝ T ξ) (hTinv : DifferentiableAt ℝ Tinv (T ξ))
    (hLeft : (fun η ↦ Tinv (T η)) =ᶠ[𝓝 ξ] id) :
    jacobianMatrix Tinv (T ξ) = (jacobianMatrix T ξ)⁻¹ := by
  have hcomp : fderiv ℝ (Tinv ∘ T) ξ = (fderiv ℝ Tinv (T ξ)).comp (fderiv ℝ T ξ) :=
    fderiv_comp ξ hTinv hT
  have hLeft' : Tinv ∘ T =ᶠ[𝓝 ξ] id := hLeft
  have hid : fderiv ℝ (Tinv ∘ T) ξ = ContinuousLinearMap.id ℝ (Fin 2 → ℝ) := by
    rw [Filter.EventuallyEq.fderiv_eq hLeft', fderiv_id]
  have hlin : (fderiv ℝ Tinv (T ξ)).toLinearMap.comp (fderiv ℝ T ξ).toLinearMap = LinearMap.id :=
    congrArg ContinuousLinearMap.toLinearMap (hcomp.symm.trans hid)
  have hmul : jacobianMatrix Tinv (T ξ) * jacobianMatrix T ξ = 1 := by
    simpa [jacobianMatrix_def, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id] using
      congrArg LinearMap.toMatrix' hlin
  have hunit : IsUnit (jacobianMatrix T ξ).det := Matrix.isUnit_det_of_left_inverse hmul
  calc
    jacobianMatrix Tinv (T ξ) = jacobianMatrix Tinv (T ξ) * jacobianMatrix T ξ *
        (jacobianMatrix T ξ)⁻¹ := (Matrix.mul_nonsing_inv_cancel_right _ _ hunit).symm
    _ = (jacobianMatrix T ξ)⁻¹ := by rw [hmul, Matrix.one_mul]

/-- Scalar gradient transformation: for $u = \hat{u} \circ T^{-1}$,
$\nabla u(T(\xi)) = \mathbf{F}(\xi)^{-\mathsf{T}} \hat{\nabla}\hat{u}(\xi)$. -/
theorem grad2D_comp_inv {T Tinv : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {uhat : (Fin 2 → ℝ) → ℝ}
    {ξ : Fin 2 → ℝ} (hT : DifferentiableAt ℝ T ξ) (hTinv : DifferentiableAt ℝ Tinv (T ξ))
    (hLeft : (fun η ↦ Tinv (T η)) =ᶠ[𝓝 ξ] id) (hu : DifferentiableAt ℝ uhat ξ) :
    grad2D (uhat ∘ Tinv) (T ξ) = (jacobianMatrix T ξ)⁻¹ᵀ *ᵥ grad2D uhat ξ := by
  have hpt : Tinv (T ξ) = ξ := hLeft.eq_of_nhds
  have hu' : DifferentiableAt ℝ uhat (Tinv (T ξ)) := hpt.symm ▸ hu
  ext i; rw [grad2D_apply, fderiv_comp (T ξ) hu' hTinv, ContinuousLinearMap.comp_apply, hpt,
    ← grad2D_dotProduct, ← jacobianMatrix_mulVec Tinv (T ξ) (Pi.single i 1),
    jacobianMatrix_inv_eq_nonsing_inv hT hTinv hLeft]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply, mul_comm]

/-- Componentwise vector gradient transformation: for a vector field $v = \hat{v} \circ T^{-1}$
represented in the canonical basis, the physical Jacobian matrix is
$\nabla v(T(\xi)) = \hat{\nabla}\hat{v}(\xi)\,\mathbf{F}(\xi)^{-1}$. -/
theorem jacobianMatrix_comp_inv {T Tinv vhat : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {ξ : Fin 2 → ℝ}
    (hT : DifferentiableAt ℝ T ξ) (hTinv : DifferentiableAt ℝ Tinv (T ξ))
    (hLeft : (fun η ↦ Tinv (T η)) =ᶠ[𝓝 ξ] id) (hv : DifferentiableAt ℝ vhat ξ) :
    jacobianMatrix (vhat ∘ Tinv) (T ξ) = jacobianMatrix vhat ξ * (jacobianMatrix T ξ)⁻¹ := by
  have hpt : Tinv (T ξ) = ξ := hLeft.eq_of_nhds
  have hv' : DifferentiableAt ℝ vhat (Tinv (T ξ)) := hpt.symm ▸ hv
  have hcomp : fderiv ℝ (vhat ∘ Tinv) (T ξ) =
      (fderiv ℝ vhat ξ).comp (fderiv ℝ Tinv (T ξ)) := by
    simpa [hpt] using fderiv_comp (T ξ) hv' hTinv
  calc
    jacobianMatrix (vhat ∘ Tinv) (T ξ) = LinearMap.toMatrix' ((fderiv ℝ vhat ξ).toLinearMap.comp
        (fderiv ℝ Tinv (T ξ)).toLinearMap) := by rw [jacobianMatrix_def, hcomp]; rfl
    _ = jacobianMatrix vhat ξ * jacobianMatrix Tinv (T ξ) := by rw [LinearMap.toMatrix'_comp]; rfl
    _ = jacobianMatrix vhat ξ * (jacobianMatrix T ξ)⁻¹ := by
      rw [jacobianMatrix_inv_eq_nonsing_inv hT hTinv hLeft]

/-- Row-wise form of the componentwise vector gradient transformation: row `i` of
$\nabla(\hat{v} \circ T^{-1})(T(\xi))$ equals
$\mathbf{F}(\xi)^{-\mathsf{T}} \hat{\nabla}\hat{v}_i(\xi)$. -/
theorem jacobianMatrix_comp_inv_row {T Tinv vhat : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {ξ : Fin 2 → ℝ}
    (hT : DifferentiableAt ℝ T ξ) (hTinv : DifferentiableAt ℝ Tinv (T ξ))
    (hLeft : (fun η ↦ Tinv (T η)) =ᶠ[𝓝 ξ] id) (hv : DifferentiableAt ℝ vhat ξ) (i : Fin 2) :
    (fun j ↦ jacobianMatrix (vhat ∘ Tinv) (T ξ) i j) =
      (jacobianMatrix T ξ)⁻¹ᵀ *ᵥ grad2D (fun η ↦ vhat η i) ξ := by
  rw [jacobianMatrix_comp_inv hT hTinv hLeft hv]
  have hrow := jacobianMatrix_row_eq_grad2D hv i
  ext j; simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Fin.sum_univ_two, ← congrFun hrow]; ring

/-! ### 3. Contravariant Piola Transform -/

/-- The contravariant Piola transform mapping a reference vector field
$\hat{v} : \mathbb{R}^2 \to \mathbb{R}^2$ to the physical vector field
$v(x) = J(T^{-1}(x))^{-1} \mathbf{F}(T^{-1}(x)) \hat{v}(T^{-1}(x))$. -/
def contravariantPiola (T Tinv vhat : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (jacobianDet T (Tinv x))⁻¹ • (jacobianMatrix T (Tinv x) *ᵥ vhat (Tinv x))

theorem contravariantPiola_def (T Tinv vhat : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    contravariantPiola T Tinv vhat x =
      (jacobianDet T (Tinv x))⁻¹ • (jacobianMatrix T (Tinv x) *ᵥ vhat (Tinv x)) := rfl

/-- Evaluation of `contravariantPiola` at $T(\xi)$ when $T^{-1}(T(\xi)) = \xi$. -/
@[simp] theorem contravariantPiola_apply_of_left_inv {T Tinv vhat : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {ξ : Fin 2 → ℝ} (hpt : Tinv (T ξ) = ξ) :
    contravariantPiola T Tinv vhat (T ξ) =
      (jacobianDet T ξ)⁻¹ • (jacobianMatrix T ξ *ᵥ vhat ξ) := by simp [contravariantPiola, hpt]

/-- Tangent-basis expansion
$v(T(\xi)) = J(\xi)^{-1}(\hat{v}_1 \mathbf{t}_1 + \hat{v}_2 \mathbf{t}_2)$ of the contravariant
Piola transform. -/
theorem contravariantPiola_apply_eq_tangentBasis {T Tinv vhat : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {ξ : Fin 2 → ℝ} (hpt : Tinv (T ξ) = ξ) :
    contravariantPiola T Tinv vhat (T ξ) =
      (jacobianDet T ξ)⁻¹ • (vhat ξ 0 • tangentBasis T ξ 0 + vhat ξ 1 • tangentBasis T ξ 1) := by
  rw [contravariantPiola_apply_of_left_inv hpt]
  congr 1; ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

/-- Inverse contravariant Piola identity $\hat{v}(\xi) = J(\xi)\,\mathbf{F}(\xi)^{-1} v(T(\xi))$.
-/
theorem contravariantPiola_inv_apply {T Tinv vhat : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {ξ : Fin 2 → ℝ}
    (hpt : Tinv (T ξ) = ξ) (hJ : jacobianDet T ξ ≠ 0) :
    jacobianDet T ξ • ((jacobianMatrix T ξ)⁻¹ *ᵥ contravariantPiola T Tinv vhat (T ξ)) =
      vhat ξ := by
  have hunit : IsUnit (jacobianMatrix T ξ).det := isUnit_iff_ne_zero.mpr hJ
  rw [contravariantPiola_apply_of_left_inv hpt, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
    smul_smul, mul_inv_cancel₀ hJ, one_smul]

end Papers.arxiv_2301_04758

end
