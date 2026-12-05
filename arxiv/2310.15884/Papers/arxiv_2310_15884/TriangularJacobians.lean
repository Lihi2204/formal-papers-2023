module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seth D. Axen, "Efficiently generating
   inverse-Wishart matrices and their Cholesky factors", arXiv:2310.15884 (v1),
   https://arxiv.org/abs/2310.15884v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_15884.CholeskyDistributions
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Topology.Instances.Matrix

import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Prod.Lex.Basic
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Jacobians of Upper-Triangular Matrix Multiplication and Inversion

This module formalizes the differential and measure-theoretic Jacobian results for
upper-triangular matrix multiplication, upper-triangular matrix inversion, and their composite
left-division transformation $U_B = Z^{-1} U_\Omega$ from Section 3.2 of Seth D. Axen,
*Efficiently generating inverse-Wishart matrices and their Cholesky factors*
(`arXiv:2310.15884v1`).

Working in the upper-triangular coordinate space `TauCeti.upperTriangle m → ℝ`, we represent:
* left and right multiplication by a constant upper-triangular matrix $C$ as continuous linear
  maps `upperLeftMul m C` ($X \mapsto C X$) and `upperRightMul m C` ($X \mapsto X C$), with
  exact determinants $\prod_{i=1}^m c_{ii}^{m+1-i}$ and $\prod_{j=1}^m c_{jj}^j$;
* upper-triangular matrix inversion $R \mapsto T = R^{-1}$ as `upperInvCoordinates m`, whose
  Fréchet derivative at an invertible upper-triangular matrix $R$ is $H \mapsto -T H T$ with
  absolute Jacobian determinant $|R|^{-(m+1)}$;
* the composite transformation $Z \mapsto U_B = Z^{-1} U_\Omega$ as
  `upperLeftDivCoordinates m U_Ω`, with absolute Jacobian determinant
  $\left|\prod_{j=1}^m (u_\Omega)_{jj}^j\right| |Z|^{-(m+1)}$.

## Main declarations

* `Papers.arxiv_2310_15884.upperLeftMul`, `upperRightMul`: left and right multiplication on
  upper-triangular coordinates by a fixed matrix $C$.
* `Papers.arxiv_2310_15884.det_upperLeftMul`, `det_upperRightMul`: exact determinant formulas
  for left and right multiplication by an upper-triangular matrix $C$.
* `Papers.arxiv_2310_15884.map_upperLeftMul_restrict_posDiagUpperRegion`,
  `map_upperRightMul_restrict_posDiagUpperRegion`: Lebesgue measure pushforward theorems on the
  positive-diagonal upper-triangular region under left and right triangular multiplication.
* `Papers.arxiv_2310_15884.upperInvCoordinates`, `fderivUpperInvCoordinates`: upper-triangular
  matrix inversion in coordinates and its Fréchet derivative $H \mapsto -R^{-1} H R^{-1}$.
* `Papers.arxiv_2310_15884.hasFDerivAt_upperInvCoordinates`,
  `det_fderiv_upperInvCoordinates`, `abs_det_fderiv_upperInvCoordinates`: differentiability and
  Jacobian determinant $|R|^{-(m+1)}$ of upper-triangular inversion.
* `Papers.arxiv_2310_15884.invertibleUpperRegion`,
  `map_upperInvCoordinates_withDensity_posDiagUpperRegion`,
  `map_upperInvCoordinates_posDiagUpperRegion`,
  `map_upperInvCoordinates_withDensity_invertibleUpperRegion`,
  `map_upperInvCoordinates_invertibleUpperRegion`: measure-theoretic change of variables for
  upper-triangular matrix inversion on `posDiagUpperRegion m` and on the full invertible region
  `invertibleUpperRegion m`.
* `Papers.arxiv_2310_15884.upperLeftDivCoordinates`, `upperLeftDivInvCoordinates`,
  `fderivUpperLeftDivCoordinates`: the composite transformation $Z \mapsto Z^{-1} U_\Omega$,
  its inverse $U_B \mapsto U_\Omega U_B^{-1}$, and its Fréchet derivative.
* `Papers.arxiv_2310_15884.abs_det_fderiv_upperLeftDivCoordinates`,
  `map_upperLeftDivCoordinates_withDensity_posDiagUpperRegion`,
  `setLIntegral_posDiagUpperRegion_upperLeftDivCoordinates`: the Jacobian determinant and
  measure change of variables for $U_B = Z^{-1} U_\Omega$.

## Source correspondence

* Section 3.2, Theorem `\label{thm:triinvjac}`:
  `upperInvCoordinates`, `fderivUpperInvCoordinates`, `hasFDerivAt_upperInvCoordinates`,
  `det_fderiv_upperInvCoordinates`, `abs_det_fderiv_upperInvCoordinates`,
  `invertibleUpperRegion`, `map_upperInvCoordinates_withDensity_invertibleUpperRegion`,
  `map_upperInvCoordinates_invertibleUpperRegion`,
  `map_upperInvCoordinates_withDensity_posDiagUpperRegion`,
  `map_upperInvCoordinates_posDiagUpperRegion`.
* Section 3.2, Lemma `\label{lem:trimuldetjac}`:
  `upperLeftMul`, `upperRightMul`, `det_upperLeftMul`, `det_upperRightMul`,
  `hasFDerivAt_upperLeftMul`, `hasFDerivAt_upperRightMul`,
  `abs_det_fderiv_upperLeftMul`, `abs_det_fderiv_upperRightMul`,
  `map_upperLeftMul_volume`, `map_upperRightMul_volume`,
  `map_upperLeftMul_restrict_posDiagUpperRegion`,
  `map_upperRightMul_restrict_posDiagUpperRegion`.
* Section 3.2, Corollary:
  `upperLeftDivCoordinates`, `upperLeftDivInvCoordinates`,
  `bijOn_upperLeftDivCoordinates_posDiagUpperRegion`,
  `hasFDerivAt_upperLeftDivCoordinates`, `det_fderiv_upperLeftDivCoordinates`,
  `abs_det_fderiv_upperLeftDivCoordinates`,
  `map_upperLeftDivCoordinates_withDensity_posDiagUpperRegion`,
  `setLIntegral_posDiagUpperRegion_upperLeftDivCoordinates`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2310_15884

variable {m : ℕ}

/-! ### Auxiliary lemmas on upper-triangular matrix inverses and diagonal entries -/

/-- If an upper-triangular real matrix has invertible determinant, then every diagonal entry is
nonzero. -/
theorem diag_ne_zero_of_isUpperTriangular {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : U.IsUpperTriangular) (hdet : IsUnit U.det) (i : Fin m) :
    U i i ≠ 0 := by
  have hprod : ∏ j : Fin m, U j j ≠ 0 := by
    rw [← Matrix.det_of_isUpperTriangular hU]
    exact hdet.ne_zero
  exact Finset.prod_ne_zero_iff.1 hprod i (Finset.mem_univ i)

/-- The nonsingular inverse of an invertible upper-triangular matrix is upper triangular. -/
theorem isUpperTriangular_inv_of_isUpperTriangular {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : U.IsUpperTriangular) (hdet : IsUnit U.det) :
    U⁻¹.IsUpperTriangular := by
  let _ : Invertible U := Matrix.invertibleOfIsUnitDet U hdet
  exact Matrix.blockTriangular_inv_of_blockTriangular hU

/-- On the diagonal, the inverse of an invertible upper-triangular real matrix inverts
entrywise: `U⁻¹ i i = (U i i)⁻¹`. -/
theorem inv_apply_diag_of_isUpperTriangular_of_isUnit_det {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : U.IsUpperTriangular) (hdet : IsUnit U.det) (i : Fin m) :
    U⁻¹ i i = (U i i)⁻¹ := by
  let _ : Invertible U := Matrix.invertibleOfIsUnitDet U hdet
  exact eq_inv_of_mul_eq_one_left (Matrix.inv_apply_diag_mul_of_isUpperTriangular hU i)

/-- Evaluating `upperTriangleMatrix m` at the standard basis vector `Pi.single kl 1` produces the
elementary matrix `Matrix.single kl.1.1 kl.1.2 1`. -/
private theorem upperTriangleMatrix_pi_single (kl : TauCeti.upperTriangle m) :
    upperTriangleMatrix m (Pi.single kl 1) = Matrix.single kl.1.1 kl.1.2 1 := by
  refine Matrix.ext fun a b ↦ ?_
  by_cases h : a ≤ b
  · rw [upperTriangleMatrix_apply_of_le _ h, Pi.single_apply, Matrix.single_apply]
    refine if_congr ?_ rfl rfl
    rw [Subtype.ext_iff]
    exact ⟨fun hc ↦ ⟨(Prod.ext_iff.1 hc).1.symm, (Prod.ext_iff.1 hc).2.symm⟩,
      fun hc ↦ Prod.ext hc.1.symm hc.2.symm⟩
  · rw [upperTriangleMatrix_apply_of_lt _ (not_le.1 h), Matrix.single_apply, ite_eq_right]
    rintro ⟨rfl, rfl⟩
    exact h kl.2

/-! ### Left and right upper-triangular multiplication and their Jacobians -/

/-- Left multiplication $X \mapsto C X$ on upper-triangular coordinates by a fixed $m \times m$
matrix $C$. -/
def upperLeftMul (m : ℕ) (C : Matrix (Fin m) (Fin m) ℝ) :
    (TauCeti.upperTriangle m → ℝ) →L[ℝ] (TauCeti.upperTriangle m → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ij ↦ (C * upperTriangleMatrix m x) ij.1.1 ij.1.2
      map_add' := fun x y ↦ by ext ij; simp [Matrix.mul_add]
      map_smul' := fun c x ↦ by ext ij; simp }

/-- Right multiplication $X \mapsto X C$ on upper-triangular coordinates by a fixed $m \times m$
matrix $C$. -/
def upperRightMul (m : ℕ) (C : Matrix (Fin m) (Fin m) ℝ) :
    (TauCeti.upperTriangle m → ℝ) →L[ℝ] (TauCeti.upperTriangle m → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ij ↦ (upperTriangleMatrix m x * C) ij.1.1 ij.1.2
      map_add' := fun x y ↦ by ext ij; simp [Matrix.add_mul]
      map_smul' := fun c x ↦ by ext ij; simp }

@[simp]
theorem upperLeftMul_apply (C : Matrix (Fin m) (Fin m) ℝ) (x : TauCeti.upperTriangle m → ℝ)
    (ij : TauCeti.upperTriangle m) :
    upperLeftMul m C x ij = (C * upperTriangleMatrix m x) ij.1.1 ij.1.2 :=
  (rfl)

@[simp]
theorem upperRightMul_apply (C : Matrix (Fin m) (Fin m) ℝ) (x : TauCeti.upperTriangle m → ℝ)
    (ij : TauCeti.upperTriangle m) :
    upperRightMul m C x ij = (upperTriangleMatrix m x * C) ij.1.1 ij.1.2 :=
  (rfl)

/-- When $C$ is upper triangular, rebuilding the upper-triangular matrix from
`upperLeftMul m C x` yields $C \cdot \mathrm{upperTriangleMatrix}(x)$. -/
theorem upperTriangleMatrix_upperLeftMul {C : Matrix (Fin m) (Fin m) ℝ}
    (hC : C.IsUpperTriangular) (x : TauCeti.upperTriangle m → ℝ) :
    upperTriangleMatrix m (upperLeftMul m C x) = C * upperTriangleMatrix m x :=
  upperTriangleMatrix_entries (hC.mul (isUpperTriangular_upperTriangleMatrix x))

/-- When $C$ is upper triangular, rebuilding the upper-triangular matrix from
`upperRightMul m C x` yields $\mathrm{upperTriangleMatrix}(x) \cdot C$. -/
theorem upperTriangleMatrix_upperRightMul {C : Matrix (Fin m) (Fin m) ℝ}
    (hC : C.IsUpperTriangular) (x : TauCeti.upperTriangle m → ℝ) :
    upperTriangleMatrix m (upperRightMul m C x) = upperTriangleMatrix m x * C :=
  upperTriangleMatrix_entries ((isUpperTriangular_upperTriangleMatrix x).mul hC)

/-- On diagonal entries, left multiplication by an upper-triangular matrix $C$ scales the $i$-th
diagonal coordinate by $C_{ii}$. -/
theorem upperLeftMul_diag {C : Matrix (Fin m) (Fin m) ℝ} (hC : C.IsUpperTriangular)
    (x : TauCeti.upperTriangle m → ℝ) (i : Fin m) :
    upperLeftMul m C x ⟨(i, i), le_rfl⟩ = C i i * x ⟨(i, i), le_rfl⟩ := by
  rw [upperLeftMul_apply,
    Matrix.mul_apply_diag_of_isUpperTriangular hC (isUpperTriangular_upperTriangleMatrix x),
    upperTriangleMatrix_apply_of_le x le_rfl]

/-- On diagonal entries, right multiplication by an upper-triangular matrix $C$ scales the $i$-th
diagonal coordinate by $C_{ii}$. -/
theorem upperRightMul_diag {C : Matrix (Fin m) (Fin m) ℝ} (hC : C.IsUpperTriangular)
    (x : TauCeti.upperTriangle m → ℝ) (i : Fin m) :
    upperRightMul m C x ⟨(i, i), le_rfl⟩ = x ⟨(i, i), le_rfl⟩ * C i i := by
  rw [upperRightMul_apply,
    Matrix.mul_apply_diag_of_isUpperTriangular (isUpperTriangular_upperTriangleMatrix x) hC,
    upperTriangleMatrix_apply_of_le x le_rfl]

@[simp]
theorem upperLeftMul_one :
    upperLeftMul m (1 : Matrix (Fin m) (Fin m) ℝ) =
      ContinuousLinearMap.id ℝ (TauCeti.upperTriangle m → ℝ) := by
  ext x ij
  simp [upperTriangleMatrix_apply_of_le x ij.2]

@[simp]
theorem upperRightMul_one :
    upperRightMul m (1 : Matrix (Fin m) (Fin m) ℝ) =
      ContinuousLinearMap.id ℝ (TauCeti.upperTriangle m → ℝ) := by
  ext x ij
  simp [upperTriangleMatrix_apply_of_le x ij.2]

/-- Left multiplication by $C_1 C_2$ on upper-triangular coordinates factors as
`upperLeftMul m C₁` composed with `upperLeftMul m C₂` whenever $C_2$ is upper triangular. -/
theorem upperLeftMul_mul (C₁ : Matrix (Fin m) (Fin m) ℝ) {C₂ : Matrix (Fin m) (Fin m) ℝ}
    (hC₂ : C₂.IsUpperTriangular) :
    upperLeftMul m (C₁ * C₂) = (upperLeftMul m C₁).comp (upperLeftMul m C₂) := by
  ext x ij
  simp [upperTriangleMatrix_upperLeftMul hC₂, Matrix.mul_assoc]

/-- Right multiplication by $C_1 C_2$ on upper-triangular coordinates factors as
`upperRightMul m C₂` composed with `upperRightMul m C₁` whenever $C_1$ is upper triangular. -/
theorem upperRightMul_mul {C₁ : Matrix (Fin m) (Fin m) ℝ} (hC₁ : C₁.IsUpperTriangular)
    (C₂ : Matrix (Fin m) (Fin m) ℝ) :
    upperRightMul m (C₁ * C₂) = (upperRightMul m C₂).comp (upperRightMul m C₁) := by
  ext x ij
  simp [upperTriangleMatrix_upperRightMul hC₁, Matrix.mul_assoc]

/-- Left multiplication by an upper-triangular matrix $C_1$ commutes with right multiplication by
an upper-triangular matrix $C_2$. -/
theorem upperLeftMul_comp_upperRightMul {C₁ C₂ : Matrix (Fin m) (Fin m) ℝ}
    (hC₁ : C₁.IsUpperTriangular) (hC₂ : C₂.IsUpperTriangular) :
    (upperLeftMul m C₁).comp (upperRightMul m C₂) =
      (upperRightMul m C₂).comp (upperLeftMul m C₁) := by
  ext x ij
  simp [upperTriangleMatrix_upperLeftMul hC₁, upperTriangleMatrix_upperRightMul hC₂,
    Matrix.mul_assoc]

/-- The matrix of `upperLeftMul m C` in the standard coordinate basis. -/
private theorem toMatrix_upperLeftMul (C : Matrix (Fin m) (Fin m) ℝ)
    (ij kl : TauCeti.upperTriangle m) :
    LinearMap.toMatrix (Pi.basisFun ℝ (TauCeti.upperTriangle m))
        (Pi.basisFun ℝ (TauCeti.upperTriangle m)) (upperLeftMul m C) ij kl =
      if kl.1.2 = ij.1.2 then C ij.1.1 kl.1.1 else 0 := by
  rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply, ContinuousLinearMap.coe_coe,
    upperLeftMul_apply, upperTriangleMatrix_pi_single]
  simp only [Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_one, mul_zero, ite_and]
  by_cases h : kl.1.2 = ij.1.2 <;> simp [h, Finset.sum_ite_eq]

/-- The matrix of `upperRightMul m C` in the standard coordinate basis. -/
private theorem toMatrix_upperRightMul (C : Matrix (Fin m) (Fin m) ℝ)
    (ij kl : TauCeti.upperTriangle m) :
    LinearMap.toMatrix (Pi.basisFun ℝ (TauCeti.upperTriangle m))
        (Pi.basisFun ℝ (TauCeti.upperTriangle m)) (upperRightMul m C) ij kl =
      if kl.1.1 = ij.1.1 then C kl.1.2 ij.1.2 else 0 := by
  rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply, ContinuousLinearMap.coe_coe,
    upperRightMul_apply, upperTriangleMatrix_pi_single]
  simp only [Matrix.mul_apply, Matrix.single_apply, ite_mul, one_mul, zero_mul, ite_and]
  by_cases h : kl.1.1 = ij.1.1 <;> simp [h, Finset.sum_ite_eq]

/-- Lexicographic row-then-column key on upper-triangular positions, making `upperLeftMul m C`
block triangular when $C$ is upper triangular. -/
private def upperLeftKey (ij : TauCeti.upperTriangle m) : Fin m ×ₗ Fin m :=
  toLex (ij.1.1, ij.1.2)

private theorem upperLeftKey_injective :
    Function.Injective (upperLeftKey (m := m)) := by
  rintro ⟨⟨i, j⟩, hij⟩ ⟨⟨k, l⟩, hkl⟩ h
  simp only [upperLeftKey, toLex_inj, Prod.mk.injEq] at h
  exact Subtype.ext (Prod.ext h.1 h.2)

private theorem blockTriangular_toMatrix_upperLeftMul {C : Matrix (Fin m) (Fin m) ℝ}
    (hC : C.IsUpperTriangular) :
    (LinearMap.toMatrix (Pi.basisFun ℝ (TauCeti.upperTriangle m))
      (Pi.basisFun ℝ (TauCeti.upperTriangle m)) (upperLeftMul m C)).BlockTriangular
      upperLeftKey := by
  intro ij kl h
  rw [toMatrix_upperLeftMul]
  rw [upperLeftKey, upperLeftKey, Prod.Lex.toLex_lt_toLex] at h
  rcases h with hrow | ⟨_, hcol⟩
  · by_cases hc : kl.1.2 = ij.1.2
    · rw [ite_eq_left hc]
      exact hC hrow
    · exact ite_eq_right hc
  · exact ite_eq_right hcol.ne

/-- Reverse-column-then-row key on upper-triangular positions, making `upperRightMul m C` block
triangular when $C$ is upper triangular. -/
private def upperRightKey (ij : TauCeti.upperTriangle m) : (Fin m)ᵒᵈ ×ₗ Fin m :=
  toLex (OrderDual.toDual ij.1.2, ij.1.1)

private theorem upperRightKey_injective :
    Function.Injective (upperRightKey (m := m)) := by
  rintro ⟨⟨i, j⟩, hij⟩ ⟨⟨k, l⟩, hkl⟩ h
  simp only [upperRightKey, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
  exact Subtype.ext (Prod.ext h.2 h.1)

private theorem blockTriangular_toMatrix_upperRightMul {C : Matrix (Fin m) (Fin m) ℝ}
    (hC : C.IsUpperTriangular) :
    (LinearMap.toMatrix (Pi.basisFun ℝ (TauCeti.upperTriangle m))
      (Pi.basisFun ℝ (TauCeti.upperTriangle m)) (upperRightMul m C)).BlockTriangular
      upperRightKey := by
  intro ij kl h
  rw [toMatrix_upperRightMul]
  rw [upperRightKey, upperRightKey, Prod.Lex.toLex_lt_toLex, OrderDual.toDual_lt_toDual] at h
  rcases h with hcol | ⟨_, hrow⟩
  · by_cases hr : kl.1.1 = ij.1.1
    · rw [ite_eq_left hr]
      exact hC hcol
    · exact ite_eq_right hr
  · exact ite_eq_right hrow.ne

/-- The determinant of left multiplication $X \mapsto C X$ on upper-triangular coordinates by an
upper-triangular matrix $C$ is $\prod_{i=0}^{m-1} C_{ii}^{m - i}$ (in 1-based indexing,
$\prod_{i=1}^m C_{ii}^{m + 1 - i}$). -/
theorem det_upperLeftMul {C : Matrix (Fin m) (Fin m) ℝ} (hC : C.IsUpperTriangular) :
    (upperLeftMul m C).det = ∏ i : Fin m, C i i ^ (m - i.1) := by
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (Pi.basisFun ℝ (TauCeti.upperTriangle m)),
    (blockTriangular_toMatrix_upperLeftMul hC).det_eq_prod_diag upperLeftKey_injective]
  have hdiag : ∀ ij : TauCeti.upperTriangle m,
      LinearMap.toMatrix (Pi.basisFun ℝ (TauCeti.upperTriangle m))
        (Pi.basisFun ℝ (TauCeti.upperTriangle m)) (upperLeftMul m C) ij ij = C ij.1.1 ij.1.1 :=
    fun ij ↦ by rw [toMatrix_upperLeftMul, ite_eq_left rfl]
  rw [Finset.prod_congr rfl fun ij _ ↦ hdiag ij,
    ← Finset.prod_subtype ({ij : Fin m × Fin m | ij.1 ≤ ij.2} : Finset _) (fun _ ↦ by simp)
      (fun ij : Fin m × Fin m ↦ C ij.1 ij.1),
    Finset.prod_filter, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  dsimp only
  rw [← Finset.prod_filter, Finset.prod_const, Finset.filter_le_eq_Ici, Fin.card_Ici]

/-- The determinant of right multiplication $X \mapsto X C$ on upper-triangular coordinates by an
upper-triangular matrix $C$ is $\prod_{j=0}^{m-1} C_{jj}^{j + 1}$ (in 1-based indexing,
$\prod_{j=1}^m C_{jj}^j$). -/
theorem det_upperRightMul {C : Matrix (Fin m) (Fin m) ℝ} (hC : C.IsUpperTriangular) :
    (upperRightMul m C).det = ∏ j : Fin m, C j j ^ (j.1 + 1) := by
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (Pi.basisFun ℝ (TauCeti.upperTriangle m)),
    (blockTriangular_toMatrix_upperRightMul hC).det_eq_prod_diag upperRightKey_injective]
  have hdiag : ∀ ij : TauCeti.upperTriangle m,
      LinearMap.toMatrix (Pi.basisFun ℝ (TauCeti.upperTriangle m))
        (Pi.basisFun ℝ (TauCeti.upperTriangle m)) (upperRightMul m C) ij ij = C ij.1.2 ij.1.2 :=
    fun ij ↦ by rw [toMatrix_upperRightMul, ite_eq_left rfl]
  rw [Finset.prod_congr rfl fun ij _ ↦ hdiag ij,
    ← Finset.prod_subtype ({ij : Fin m × Fin m | ij.1 ≤ ij.2} : Finset _) (fun _ ↦ by simp)
      (fun ij : Fin m × Fin m ↦ C ij.2 ij.2),
    Finset.prod_filter, Fintype.prod_prod_type_right]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  dsimp only
  rw [← Finset.prod_filter, Finset.prod_const, Finset.filter_ge_eq_Iic, Fin.card_Iic]

/-- The product of the determinants of `upperLeftMul m C` and `upperRightMul m C` for an
upper-triangular matrix $C$ is $(\det C)^{m+1}$. -/
theorem det_upperLeftMul_mul_det_upperRightMul {C : Matrix (Fin m) (Fin m) ℝ}
    (hC : C.IsUpperTriangular) :
    (upperLeftMul m C).det * (upperRightMul m C).det = C.det ^ (m + 1) := by
  rw [det_upperLeftMul hC, det_upperRightMul hC, ← Finset.prod_mul_distrib,
    Matrix.det_of_isUpperTriangular hC, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← pow_add]
  have hi := i.isLt
  congr 1
  omega

/-- `upperLeftMul m C` is its own Fréchet derivative at every point `x`. -/
theorem hasFDerivAt_upperLeftMul (C : Matrix (Fin m) (Fin m) ℝ)
    (x : TauCeti.upperTriangle m → ℝ) :
    HasFDerivAt (upperLeftMul m C) (upperLeftMul m C) x :=
  (upperLeftMul m C).hasFDerivAt

/-- `upperRightMul m C` is its own Fréchet derivative at every point `x`. -/
theorem hasFDerivAt_upperRightMul (C : Matrix (Fin m) (Fin m) ℝ)
    (x : TauCeti.upperTriangle m → ℝ) :
    HasFDerivAt (upperRightMul m C) (upperRightMul m C) x :=
  (upperRightMul m C).hasFDerivAt

theorem fderiv_upperLeftMul (C : Matrix (Fin m) (Fin m) ℝ)
    (x : TauCeti.upperTriangle m → ℝ) :
    fderiv ℝ (upperLeftMul m C) x = upperLeftMul m C :=
  (hasFDerivAt_upperLeftMul C x).fderiv

theorem fderiv_upperRightMul (C : Matrix (Fin m) (Fin m) ℝ)
    (x : TauCeti.upperTriangle m → ℝ) :
    fderiv ℝ (upperRightMul m C) x = upperRightMul m C :=
  (hasFDerivAt_upperRightMul C x).fderiv

/-- The absolute Jacobian determinant of left multiplication $X \mapsto C X$ by an
upper-triangular matrix $C$ is constant in $X$ and equal to
$\left|\prod_{i=0}^{m-1} C_{ii}^{m - i}\right|$. -/
theorem abs_det_fderiv_upperLeftMul {C : Matrix (Fin m) (Fin m) ℝ} (hC : C.IsUpperTriangular)
    (x : TauCeti.upperTriangle m → ℝ) :
    |(fderiv ℝ (upperLeftMul m C) x).det| = |∏ i : Fin m, C i i ^ (m - i.1)| := by
  rw [fderiv_upperLeftMul, det_upperLeftMul hC]

/-- The absolute Jacobian determinant of right multiplication $X \mapsto X C$ by an
upper-triangular matrix $C$ is constant in $X$ and equal to
$\left|\prod_{j=0}^{m-1} C_{jj}^{j + 1}\right|$. -/
theorem abs_det_fderiv_upperRightMul {C : Matrix (Fin m) (Fin m) ℝ} (hC : C.IsUpperTriangular)
    (x : TauCeti.upperTriangle m → ℝ) :
    |(fderiv ℝ (upperRightMul m C) x).det| = |∏ j : Fin m, C j j ^ (j.1 + 1)| := by
  rw [fderiv_upperRightMul, det_upperRightMul hC]

/-- Pushing forward Lebesgue measure on upper-triangular coordinates under left multiplication
$X \mapsto C X$ by an invertible upper-triangular matrix $C$ scales `volume` by
$\left|\prod_{i=0}^{m-1} C_{ii}^{m - i}\right|^{-1}$. -/
theorem map_upperLeftMul_volume {C : Matrix (Fin m) (Fin m) ℝ} (hC : C.IsUpperTriangular)
    (hdet : IsUnit C.det) :
    (volume : Measure (TauCeti.upperTriangle m → ℝ)).map (upperLeftMul m C) =
      ENNReal.ofReal |(∏ i : Fin m, C i i ^ (m - i.1))⁻¹| • volume := by
  have hne : LinearMap.det (upperLeftMul m C :
      (TauCeti.upperTriangle m → ℝ) →ₗ[ℝ] (TauCeti.upperTriangle m → ℝ)) ≠ 0 := by
    rw [← ContinuousLinearMap.det, det_upperLeftMul hC]
    exact Finset.prod_ne_zero_iff.2 fun i _ ↦
      pow_ne_zero _ (diag_ne_zero_of_isUpperTriangular hC hdet i)
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := volume) hne
  rwa [← ContinuousLinearMap.det, det_upperLeftMul hC] at h

/-- Pushing forward Lebesgue measure on upper-triangular coordinates under right multiplication
$X \mapsto X C$ by an invertible upper-triangular matrix $C$ scales `volume` by
$\left|\prod_{j=0}^{m-1} C_{jj}^{j + 1}\right|^{-1}$. -/
theorem map_upperRightMul_volume {C : Matrix (Fin m) (Fin m) ℝ} (hC : C.IsUpperTriangular)
    (hdet : IsUnit C.det) :
    (volume : Measure (TauCeti.upperTriangle m → ℝ)).map (upperRightMul m C) =
      ENNReal.ofReal |(∏ j : Fin m, C j j ^ (j.1 + 1))⁻¹| • volume := by
  have hne : LinearMap.det (upperRightMul m C :
      (TauCeti.upperTriangle m → ℝ) →ₗ[ℝ] (TauCeti.upperTriangle m → ℝ)) ≠ 0 := by
    rw [← ContinuousLinearMap.det, det_upperRightMul hC]
    exact Finset.prod_ne_zero_iff.2 fun j _ ↦
      pow_ne_zero _ (diag_ne_zero_of_isUpperTriangular hC hdet j)
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := volume) hne
  rwa [← ContinuousLinearMap.det, det_upperRightMul hC] at h

/-- Left multiplication by a positive-diagonal upper-triangular matrix preserves the
positive-diagonal region in both directions. -/
theorem upperLeftMul_mem_posDiagUpperRegion_iff (C : PosDiagUpperTriangular m)
    {x : TauCeti.upperTriangle m → ℝ} :
    upperLeftMul m C.1 x ∈ posDiagUpperRegion m ↔ x ∈ posDiagUpperRegion m := by
  simp only [mem_posDiagUpperRegion, upperLeftMul_diag C.2.1]
  exact forall_congr' fun i ↦ mul_pos_iff_of_pos_left (C.2.2 i)

/-- Right multiplication by a positive-diagonal upper-triangular matrix preserves the
positive-diagonal region in both directions. -/
theorem upperRightMul_mem_posDiagUpperRegion_iff (C : PosDiagUpperTriangular m)
    {x : TauCeti.upperTriangle m → ℝ} :
    upperRightMul m C.1 x ∈ posDiagUpperRegion m ↔ x ∈ posDiagUpperRegion m := by
  simp only [mem_posDiagUpperRegion, upperRightMul_diag C.2.1]
  exact forall_congr' fun i ↦ mul_pos_iff_of_pos_right (C.2.2 i)

@[simp]
theorem preimage_upperLeftMul_posDiagUpperRegion (C : PosDiagUpperTriangular m) :
    upperLeftMul m C.1 ⁻¹' posDiagUpperRegion m = posDiagUpperRegion m := by
  ext x
  exact upperLeftMul_mem_posDiagUpperRegion_iff C

@[simp]
theorem preimage_upperRightMul_posDiagUpperRegion (C : PosDiagUpperTriangular m) :
    upperRightMul m C.1 ⁻¹' posDiagUpperRegion m = posDiagUpperRegion m := by
  ext x
  exact upperRightMul_mem_posDiagUpperRegion_iff C

/-- Pushing forward Lebesgue measure restricted to `posDiagUpperRegion m` under left
multiplication by a positive-diagonal upper-triangular matrix $C$ scales the restricted measure by
$\left(\prod_{i=0}^{m-1} C_{ii}^{m - i}\right)^{-1}$. -/
theorem map_upperLeftMul_restrict_posDiagUpperRegion (C : PosDiagUpperTriangular m) :
    (volume.restrict (posDiagUpperRegion m)).map (upperLeftMul m C.1) =
      ENNReal.ofReal (∏ i : Fin m, C.1 i i ^ (m - i.1))⁻¹ •
        volume.restrict (posDiagUpperRegion m) := by
  conv_lhs => rw [← preimage_upperLeftMul_posDiagUpperRegion C]
  rw [← Measure.restrict_map (upperLeftMul m C.1).continuous.measurable
      (measurableSet_posDiagUpperRegion m),
    map_upperLeftMul_volume C.2.1 C.isUnit_det, Measure.restrict_smul,
    abs_of_pos (inv_pos.2 (Finset.prod_pos fun i _ ↦ pow_pos (C.2.2 i) _))]

/-- Pushing forward Lebesgue measure restricted to `posDiagUpperRegion m` under right
multiplication by a positive-diagonal upper-triangular matrix $C$ scales the restricted measure by
$\left(\prod_{j=0}^{m-1} C_{jj}^{j + 1}\right)^{-1}$. -/
theorem map_upperRightMul_restrict_posDiagUpperRegion (C : PosDiagUpperTriangular m) :
    (volume.restrict (posDiagUpperRegion m)).map (upperRightMul m C.1) =
      ENNReal.ofReal (∏ j : Fin m, C.1 j j ^ (j.1 + 1))⁻¹ •
        volume.restrict (posDiagUpperRegion m) := by
  conv_lhs => rw [← preimage_upperRightMul_posDiagUpperRegion C]
  rw [← Measure.restrict_map (upperRightMul m C.1).continuous.measurable
      (measurableSet_posDiagUpperRegion m),
    map_upperRightMul_volume C.2.1 C.isUnit_det, Measure.restrict_smul,
    abs_of_pos (inv_pos.2 (Finset.prod_pos fun j _ ↦ pow_pos (C.2.2 j) _))]

/-- Weighted pushforward form of the left-multiplication Jacobian on `posDiagUpperRegion m`:
weighting by $\prod_{i=0}^{m-1} C_{ii}^{m - i}$ and pushing forward under `upperLeftMul m C.1`
recovers `volume.restrict (posDiagUpperRegion m)`. -/
theorem map_upperLeftMul_withDensity_posDiagUpperRegion (C : PosDiagUpperTriangular m) :
    ((volume.restrict (posDiagUpperRegion m)).withDensity
        (fun _ ↦ ENNReal.ofReal (∏ i : Fin m, C.1 i i ^ (m - i.1)))).map
      (upperLeftMul m C.1) =
      volume.restrict (posDiagUpperRegion m) := by
  have hpos : 0 < ∏ i : Fin m, C.1 i i ^ (m - i.1) :=
    Finset.prod_pos fun i _ ↦ pow_pos (C.2.2 i) _
  rw [withDensity_const, Measure.map_smul, map_upperLeftMul_restrict_posDiagUpperRegion,
    smul_smul, ← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one,
    one_smul]
  exact (upperLeftMul m C.1).continuous.aemeasurable

/-- Weighted pushforward form of the right-multiplication Jacobian on `posDiagUpperRegion m`:
weighting by $\prod_{j=0}^{m-1} C_{jj}^{j + 1}$ and pushing forward under `upperRightMul m C.1`
recovers `volume.restrict (posDiagUpperRegion m)`. -/
theorem map_upperRightMul_withDensity_posDiagUpperRegion (C : PosDiagUpperTriangular m) :
    ((volume.restrict (posDiagUpperRegion m)).withDensity
        (fun _ ↦ ENNReal.ofReal (∏ j : Fin m, C.1 j j ^ (j.1 + 1)))).map
      (upperRightMul m C.1) =
      volume.restrict (posDiagUpperRegion m) := by
  have hpos : 0 < ∏ j : Fin m, C.1 j j ^ (j.1 + 1) :=
    Finset.prod_pos fun j _ ↦ pow_pos (C.2.2 j) _
  rw [withDensity_const, Measure.map_smul, map_upperRightMul_restrict_posDiagUpperRegion,
    smul_smul, ← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one,
    one_smul]
  exact (upperRightMul m C.1).continuous.aemeasurable

/-- Lower-integral form of the right-multiplication change of variables $U_A = Z C$ on
`posDiagUpperRegion m`. -/
theorem setLIntegral_posDiagUpperRegion_upperRightMul (C : PosDiagUpperTriangular m)
    {f : (TauCeti.upperTriangle m → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ u in posDiagUpperRegion m, f u =
      ∫⁻ z in posDiagUpperRegion m,
        ENNReal.ofReal (∏ j : Fin m, C.1 j j ^ (j.1 + 1)) *
          f (upperRightMul m C.1 z) := by
  have hg : Measurable fun z ↦ f (upperRightMul m C.1 z) :=
    hf.comp (upperRightMul m C.1).continuous.measurable
  conv_lhs => rw [← map_upperRightMul_withDensity_posDiagUpperRegion C]
  rw [lintegral_map hf (upperRightMul m C.1).continuous.measurable,
    lintegral_withDensity_eq_lintegral_mul _ measurable_const hg]
  rfl

/-- Density pushforward form of the right-multiplication change of variables $U_A = Z C$ on
`posDiagUpperRegion m`: pushing forward a density of the form
$z \mapsto (\prod_{j=0}^{m-1} C_{jj}^{j+1}) \cdot f(Z C)$ along `upperRightMul m C.1` produces
`(volume.restrict (posDiagUpperRegion m)).withDensity f`. -/
theorem map_upperRightMul_withDensity_mul_posDiagUpperRegion (C : PosDiagUpperTriangular m)
    {f : (TauCeti.upperTriangle m → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ((volume.restrict (posDiagUpperRegion m)).withDensity
        (fun z ↦ ENNReal.ofReal (∏ j : Fin m, C.1 j j ^ (j.1 + 1)) *
          f (upperRightMul m C.1 z))).map
      (upperRightMul m C.1) =
      (volume.restrict (posDiagUpperRegion m)).withDensity f := by
  ext s hs
  have hmeas : Measurable (upperRightMul m C.1) := (upperRightMul m C.1).continuous.measurable
  rw [Measure.map_apply hmeas hs,
    withDensity_apply _ (hmeas hs),
    withDensity_apply _ hs,
    ← lintegral_indicator hs,
    setLIntegral_posDiagUpperRegion_upperRightMul C (hf.indicator hs),
    ← lintegral_indicator (hmeas hs)]
  refine setLIntegral_congr_fun (measurableSet_posDiagUpperRegion m) fun z _ ↦ ?_
  by_cases hzs : upperRightMul m C.1 z ∈ s
  · rw [Set.indicator_of_mem (Set.mem_preimage.2 hzs), Set.indicator_of_mem hzs]
  · rw [Set.indicator_of_notMem (Set.mem_preimage.not.2 hzs), Set.indicator_of_notMem hzs,
      mul_zero]

/-! ### Upper-triangular matrix inversion and its Jacobian -/

/-- Upper-triangular matrix inversion $R \mapsto T = R^{-1}$ read in upper-triangular coordinates
on both sides. -/
def upperInvCoordinates (m : ℕ) (r : TauCeti.upperTriangle m → ℝ) :
    TauCeti.upperTriangle m → ℝ :=
  fun ij ↦ (upperTriangleMatrix m r)⁻¹ ij.1.1 ij.1.2

@[simp]
theorem upperInvCoordinates_apply (r : TauCeti.upperTriangle m → ℝ)
    (ij : TauCeti.upperTriangle m) :
    upperInvCoordinates m r ij = (upperTriangleMatrix m r)⁻¹ ij.1.1 ij.1.2 :=
  (rfl)

/-- Reconstructing an upper-triangular matrix from `upperInvCoordinates m r` at an invertible
coordinate vector `r` gives `(upperTriangleMatrix m r)⁻¹`. -/
theorem upperTriangleMatrix_upperInvCoordinates {r : TauCeti.upperTriangle m → ℝ}
    (hr : IsUnit (upperTriangleMatrix m r).det) :
    upperTriangleMatrix m (upperInvCoordinates m r) = (upperTriangleMatrix m r)⁻¹ :=
  upperTriangleMatrix_entries
    (isUpperTriangular_inv_of_isUpperTriangular (isUpperTriangular_upperTriangleMatrix r) hr)

/-- On the diagonal, `upperInvCoordinates m r` inverts each diagonal coordinate of an invertible
upper-triangular coordinate vector `r`. -/
theorem upperInvCoordinates_diag {r : TauCeti.upperTriangle m → ℝ}
    (hr : IsUnit (upperTriangleMatrix m r).det) (i : Fin m) :
    upperInvCoordinates m r ⟨(i, i), le_rfl⟩ = (r ⟨(i, i), le_rfl⟩)⁻¹ := by
  rw [upperInvCoordinates_apply,
    inv_apply_diag_of_isUpperTriangular_of_isUnit_det
      (isUpperTriangular_upperTriangleMatrix r) hr,
    upperTriangleMatrix_apply_of_le r le_rfl]

/-- The determinant of `upperTriangleMatrix m (upperInvCoordinates m r)` at an invertible
coordinate vector `r` is the reciprocal of `(upperTriangleMatrix m r).det`. -/
theorem det_upperTriangleMatrix_upperInvCoordinates {r : TauCeti.upperTriangle m → ℝ}
    (hr : IsUnit (upperTriangleMatrix m r).det) :
    (upperTriangleMatrix m (upperInvCoordinates m r)).det =
      ((upperTriangleMatrix m r).det)⁻¹ := by
  rw [upperTriangleMatrix_upperInvCoordinates hr, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']

/-- At an invertible coordinate vector `r`, `upperInvCoordinates m r` also has invertible
determinant. -/
theorem isUnit_det_upperTriangleMatrix_upperInvCoordinates {r : TauCeti.upperTriangle m → ℝ}
    (hr : IsUnit (upperTriangleMatrix m r).det) :
    IsUnit (upperTriangleMatrix m (upperInvCoordinates m r)).det := by
  rw [det_upperTriangleMatrix_upperInvCoordinates hr, isUnit_iff_ne_zero]
  exact inv_ne_zero hr.ne_zero

/-- `upperInvCoordinates m` is an involution at every coordinate vector whose matrix is
invertible. -/
theorem upperInvCoordinates_upperInvCoordinates {r : TauCeti.upperTriangle m → ℝ}
    (hr : IsUnit (upperTriangleMatrix m r).det) :
    upperInvCoordinates m (upperInvCoordinates m r) = r := by
  funext ij
  rw [upperInvCoordinates_apply, upperTriangleMatrix_upperInvCoordinates hr,
    Matrix.nonsing_inv_nonsing_inv _ hr, upperTriangleMatrix_apply_of_le r ij.2]

/-- `upperInvCoordinates m` preserves the positive-diagonal region `posDiagUpperRegion m`. -/
theorem upperInvCoordinates_mem_posDiagUpperRegion {r : TauCeti.upperTriangle m → ℝ}
    (hr : r ∈ posDiagUpperRegion m) :
    upperInvCoordinates m r ∈ posDiagUpperRegion m := by
  rw [mem_posDiagUpperRegion]
  intro i
  rw [upperInvCoordinates_diag (isUnit_det_upperTriangleMatrix hr)]
  exact inv_pos.2 (mem_posDiagUpperRegion.1 hr i)

theorem mapsTo_upperInvCoordinates_posDiagUpperRegion (m : ℕ) :
    Set.MapsTo (upperInvCoordinates m) (posDiagUpperRegion m) (posDiagUpperRegion m) :=
  fun _ hr ↦ upperInvCoordinates_mem_posDiagUpperRegion hr

theorem leftInvOn_upperInvCoordinates_posDiagUpperRegion (m : ℕ) :
    Set.LeftInvOn (upperInvCoordinates m) (upperInvCoordinates m) (posDiagUpperRegion m) :=
  fun _ hr ↦ upperInvCoordinates_upperInvCoordinates (isUnit_det_upperTriangleMatrix hr)

/-- `upperInvCoordinates m` is a bijection of `posDiagUpperRegion m` onto itself. -/
theorem bijOn_upperInvCoordinates_posDiagUpperRegion (m : ℕ) :
    Set.BijOn (upperInvCoordinates m) (posDiagUpperRegion m) (posDiagUpperRegion m) :=
  Set.InvOn.bijOn
    ⟨leftInvOn_upperInvCoordinates_posDiagUpperRegion m,
      leftInvOn_upperInvCoordinates_posDiagUpperRegion m⟩
    (mapsTo_upperInvCoordinates_posDiagUpperRegion m)
    (mapsTo_upperInvCoordinates_posDiagUpperRegion m)

/-- `upperInvCoordinates m` is measurable on the entire coordinate space. -/
@[fun_prop]
theorem measurable_upperInvCoordinates (m : ℕ) :
    Measurable (upperInvCoordinates m) := by
  have hdet : Measurable fun r : TauCeti.upperTriangle m → ℝ ↦
      (upperTriangleMatrix m r).det :=
    continuous_upperTriangleMatrix.matrix_det.measurable
  have hadj : Measurable fun r : TauCeti.upperTriangle m → ℝ ↦
      (upperTriangleMatrix m r).adjugate :=
    continuous_upperTriangleMatrix.matrix_adjugate.measurable
  have hinv : Measurable fun r : TauCeti.upperTriangle m → ℝ ↦
      (upperTriangleMatrix m r)⁻¹ := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact hdet.inv.smul hadj
  rw [measurable_pi_iff]
  intro ij
  exact ((measurable_pi_apply ij.1.2).comp (measurable_pi_apply ij.1.1)).comp hinv

/-- The Fréchet derivative of `upperInvCoordinates m` at `r`: writing
$T = (\mathrm{upperTriangleMatrix}(r))^{-1}$, it sends an increment $H$ to the upper-triangular
coordinates of $-T H T$. -/
def fderivUpperInvCoordinates (m : ℕ) (r : TauCeti.upperTriangle m → ℝ) :
    (TauCeti.upperTriangle m → ℝ) →L[ℝ] (TauCeti.upperTriangle m → ℝ) :=
  -((upperLeftMul m (upperTriangleMatrix m r)⁻¹).comp
    (upperRightMul m (upperTriangleMatrix m r)⁻¹))

theorem fderivUpperInvCoordinates_apply {r : TauCeti.upperTriangle m → ℝ}
    (hr : IsUnit (upperTriangleMatrix m r).det)
    (h : TauCeti.upperTriangle m → ℝ) (ij : TauCeti.upperTriangle m) :
    fderivUpperInvCoordinates m r h ij =
      -((upperTriangleMatrix m r)⁻¹ * upperTriangleMatrix m h *
        (upperTriangleMatrix m r)⁻¹) ij.1.1 ij.1.2 := by
  have hinv : ((upperTriangleMatrix m r)⁻¹).IsUpperTriangular :=
    isUpperTriangular_inv_of_isUpperTriangular (isUpperTriangular_upperTriangleMatrix r) hr
  simp [fderivUpperInvCoordinates, upperTriangleMatrix_upperRightMul hinv, Matrix.mul_assoc]

/-- The continuous linear map extracting the on-or-above-diagonal coordinates of a square
matrix. -/
private def upperTriangleProj (m : ℕ) :
    Matrix (Fin m) (Fin m) ℝ →L[ℝ] (TauCeti.upperTriangle m → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ij ↦ M ij.1.1 ij.1.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- At any coordinate vector `r` whose upper-triangular matrix $R$ is invertible,
`upperInvCoordinates m` is differentiable with Fréchet derivative
`fderivUpperInvCoordinates m r` ($H \mapsto -R^{-1} H R^{-1}$). -/
theorem hasFDerivAt_upperInvCoordinates {r : TauCeti.upperTriangle m → ℝ}
    (hr : IsUnit (upperTriangleMatrix m r).det) :
    HasFDerivAt (upperInvCoordinates m) (fderivUpperInvCoordinates m r) r := by
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det (upperTriangleMatrix m r)).2 hr
  have hu' : ((u⁻¹ : (Matrix (Fin m) (Fin m) ℝ)ˣ) : Matrix (Fin m) (Fin m) ℝ) =
      (upperTriangleMatrix m r)⁻¹ := by
    rw [Matrix.coe_units_inv, hu]
  have hambient : HasFDerivAt (Ring.inverse (M₀ := Matrix (Fin m) (Fin m) ℝ))
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin m) (Fin m) ℝ)
        ((upperTriangleMatrix m r)⁻¹) ((upperTriangleMatrix m r)⁻¹))
      (upperTriangleMatrix m r) := by
    have h := hasFDerivAt_ringInverse (𝕜 := ℝ) u
    rwa [hu', hu] at h
  let ι : (TauCeti.upperTriangle m → ℝ) →L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
    (upperTriangleMatrix m).toContinuousLinearMap
  let proj : Matrix (Fin m) (Fin m) ℝ →L[ℝ] (TauCeti.upperTriangle m → ℝ) :=
    upperTriangleProj m
  have hcomp : HasFDerivAt (fun x : TauCeti.upperTriangle m → ℝ ↦ proj (Ring.inverse (ι x)))
      (proj.comp ((-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin m) (Fin m) ℝ)
        ((upperTriangleMatrix m r)⁻¹) ((upperTriangleMatrix m r)⁻¹)).comp ι)) r :=
    proj.hasFDerivAt.comp r (hambient.comp r ι.hasFDerivAt)
  have hfun : (fun x : TauCeti.upperTriangle m → ℝ ↦ proj (Ring.inverse (ι x))) =
      upperInvCoordinates m := by
    funext x ij
    change (Ring.inverse (upperTriangleMatrix m x)) ij.1.1 ij.1.2 = _
    rw [← Matrix.nonsing_inv_eq_ringInverse, upperInvCoordinates_apply]
  rw [hfun] at hcomp
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  funext ij
  rw [fderivUpperInvCoordinates_apply hr]
  rfl

theorem fderiv_upperInvCoordinates {r : TauCeti.upperTriangle m → ℝ}
    (hr : IsUnit (upperTriangleMatrix m r).det) :
    fderiv ℝ (upperInvCoordinates m) r = fderivUpperInvCoordinates m r :=
  (hasFDerivAt_upperInvCoordinates hr).fderiv

private theorem det_comp_clm
    (f g : (TauCeti.upperTriangle m → ℝ) →L[ℝ] (TauCeti.upperTriangle m → ℝ)) :
    (f.comp g).det = f.det * g.det :=
  LinearMap.det_comp (f : (TauCeti.upperTriangle m → ℝ) →ₗ[ℝ] _)
    (g : (TauCeti.upperTriangle m → ℝ) →ₗ[ℝ] _)

private theorem det_neg_clm
    (f : (TauCeti.upperTriangle m → ℝ) →L[ℝ] (TauCeti.upperTriangle m → ℝ)) :
    (-f).det = (-1 : ℝ) ^ Fintype.card (TauCeti.upperTriangle m) * f.det := by
  have hneg : -(f : Module.End ℝ (TauCeti.upperTriangle m → ℝ)) =
      (-1 : ℝ) • (f : Module.End ℝ (TauCeti.upperTriangle m → ℝ)) :=
    (neg_one_smul ℝ _).symm
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_neg, hneg,
    LinearMap.det_smul, Module.finrank_pi, ← ContinuousLinearMap.det]

/-- The determinant of the Fréchet derivative of `upperInvCoordinates m` at an invertible
upper-triangular coordinate vector `r` is
$(-1)^{m(m+1)/2} (\det R)^{-(m+1)}$. -/
theorem det_fderiv_upperInvCoordinates {r : TauCeti.upperTriangle m → ℝ}
    (hr : IsUnit (upperTriangleMatrix m r).det) :
    (fderiv ℝ (upperInvCoordinates m) r).det =
      (-1 : ℝ) ^ Fintype.card (TauCeti.upperTriangle m) *
        ((upperTriangleMatrix m r).det)⁻¹ ^ (m + 1) := by
  have hinv : ((upperTriangleMatrix m r)⁻¹).IsUpperTriangular :=
    isUpperTriangular_inv_of_isUpperTriangular (isUpperTriangular_upperTriangleMatrix r) hr
  rw [fderiv_upperInvCoordinates hr, fderivUpperInvCoordinates, det_neg_clm, det_comp_clm,
    det_upperLeftMul_mul_det_upperRightMul hinv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']

/-- The absolute Jacobian determinant of upper-triangular matrix inversion $R \mapsto T = R^{-1}$
at an invertible upper-triangular coordinate vector `r` is $|\det R|^{-(m+1)}$. -/
theorem abs_det_fderiv_upperInvCoordinates {r : TauCeti.upperTriangle m → ℝ}
    (hr : IsUnit (upperTriangleMatrix m r).det) :
    |(fderiv ℝ (upperInvCoordinates m) r).det| =
      |(upperTriangleMatrix m r).det| ^ (-((m : ℝ) + 1)) := by
  have habs : 0 < |(upperTriangleMatrix m r).det| := abs_pos.2 hr.ne_zero
  have hexp : -((m : ℝ) + 1) = -((m + 1 : ℕ) : ℝ) := by push_cast; ring
  have hrpow : |(upperTriangleMatrix m r).det| ^ (-((m : ℝ) + 1)) =
      |(upperTriangleMatrix m r).det|⁻¹ ^ (m + 1) := by
    rw [hexp, Real.rpow_neg habs.le, Real.rpow_natCast, ← inv_pow]
  rw [det_fderiv_upperInvCoordinates hr, hrpow]
  simp [abs_mul, abs_pow, abs_inv]

/-- On `posDiagUpperRegion m`, where $\det R > 0$, the absolute Jacobian determinant of
upper-triangular matrix inversion is $(\det R)^{-(m+1)}$. -/
theorem abs_det_fderiv_upperInvCoordinates_of_mem_posDiagUpperRegion
    {r : TauCeti.upperTriangle m → ℝ} (hr : r ∈ posDiagUpperRegion m) :
    |(fderiv ℝ (upperInvCoordinates m) r).det| =
      (upperTriangleMatrix m r).det ^ (-((m : ℝ) + 1)) := by
  rw [abs_det_fderiv_upperInvCoordinates (isUnit_det_upperTriangleMatrix hr),
    abs_of_pos (det_upperTriangleMatrix_pos hr)]

private lemma map_withDensity_eq_restrict_of_bijOn
    {s : Set (TauCeti.upperTriangle m → ℝ)} (hs : MeasurableSet s)
    {φ : (TauCeti.upperTriangle m → ℝ) → (TauCeti.upperTriangle m → ℝ)}
    {g : (TauCeti.upperTriangle m → ℝ) → ℝ≥0∞}
    (hbij : Set.BijOn φ s s)
    (hderiv : ∀ x ∈ s, HasFDerivWithinAt φ (fderiv ℝ φ x) s x)
    (hdet : ∀ x ∈ s, ENNReal.ofReal |(fderiv ℝ φ x).det| = g x) :
    ((volume.restrict s).withDensity g).map φ = volume.restrict s := by
  have key := MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar
    (volume : Measure (TauCeti.upperTriangle m → ℝ))
    hs.nullMeasurableSet hderiv hbij.injOn
  rw [hbij.image_eq] at key
  have hweight : (volume.restrict s).withDensity
      (fun x ↦ ENNReal.ofReal |(fderiv ℝ φ x).det|) = (volume.restrict s).withDensity g :=
    withDensity_congr_ae <| (ae_restrict_mem hs).mono hdet
  rwa [hweight] at key

/-- **Measure change of variables for upper-triangular matrix inversion (weighted pushforward)**:
on `posDiagUpperRegion m`, pushing forward Lebesgue measure weighted by
$(\det R)^{-(m+1)}$ along $R \mapsto T = R^{-1}$ yields Lebesgue measure restricted to
`posDiagUpperRegion m`. -/
theorem map_upperInvCoordinates_withDensity_posDiagUpperRegion (m : ℕ) :
    ((volume.restrict (posDiagUpperRegion m)).withDensity
        (fun r ↦ ENNReal.ofReal
          ((upperTriangleMatrix m r).det ^ (-((m : ℝ) + 1))))).map
      (upperInvCoordinates m) =
      volume.restrict (posDiagUpperRegion m) :=
  map_withDensity_eq_restrict_of_bijOn (measurableSet_posDiagUpperRegion m)
    (bijOn_upperInvCoordinates_posDiagUpperRegion m)
    (fun r hr ↦ by
      have hu := isUnit_det_upperTriangleMatrix hr
      rw [fderiv_upperInvCoordinates hu]
      exact (hasFDerivAt_upperInvCoordinates hu).hasFDerivWithinAt)
    (fun r hr ↦ by rw [abs_det_fderiv_upperInvCoordinates_of_mem_posDiagUpperRegion hr])

/-- **Measure change of variables for upper-triangular matrix inversion**:
pushing forward Lebesgue measure restricted to `posDiagUpperRegion m` along
$T \mapsto R = T^{-1}$ yields Lebesgue measure restricted to `posDiagUpperRegion m` weighted by
$(\det R)^{-(m+1)}$. -/
theorem map_upperInvCoordinates_posDiagUpperRegion (m : ℕ) :
    (volume.restrict (posDiagUpperRegion m)).map (upperInvCoordinates m) =
      (volume.restrict (posDiagUpperRegion m)).withDensity
        (fun r ↦ ENNReal.ofReal
          ((upperTriangleMatrix m r).det ^ (-((m : ℝ) + 1)))) := by
  set s : Set (TauCeti.upperTriangle m → ℝ) := posDiagUpperRegion m
  set g : (TauCeti.upperTriangle m → ℝ) → ℝ≥0∞ :=
    fun r ↦ ENNReal.ofReal ((upperTriangleMatrix m r).det ^ (-((m : ℝ) + 1)))
  have hs : MeasurableSet s := measurableSet_posDiagUpperRegion m
  have hmem : ∀ᵐ r ∂(volume.restrict s).withDensity g, r ∈ s :=
    (withDensity_absolutelyContinuous _ g).ae_le (ae_restrict_mem hs)
  have hinvol : upperInvCoordinates m ∘ upperInvCoordinates m
      =ᵐ[(volume.restrict s).withDensity g] id :=
    hmem.mono fun r hr ↦
      upperInvCoordinates_upperInvCoordinates (isUnit_det_upperTriangleMatrix hr)
  calc
    (volume.restrict s).map (upperInvCoordinates m)
      = ((((volume.restrict s).withDensity g).map (upperInvCoordinates m)).map
          (upperInvCoordinates m)) := by
          rw [map_upperInvCoordinates_withDensity_posDiagUpperRegion m]
    _ = (((volume.restrict s).withDensity g).map
          (upperInvCoordinates m ∘ upperInvCoordinates m)) :=
          Measure.map_map (measurable_upperInvCoordinates m) (measurable_upperInvCoordinates m)
    _ = (volume.restrict s).withDensity g := by
          rw [Measure.map_congr hinvol, Measure.map_id]

/-- The open region of upper-triangular coordinate vectors whose matrix is invertible
(equivalently, all diagonal entries are nonzero). -/
def invertibleUpperRegion (m : ℕ) : Set (TauCeti.upperTriangle m → ℝ) :=
  {r | IsUnit (upperTriangleMatrix m r).det}

theorem invertibleUpperRegion_def (m : ℕ) :
    invertibleUpperRegion m = {r : TauCeti.upperTriangle m → ℝ |
      IsUnit (upperTriangleMatrix m r).det} :=
  (rfl)

@[simp]
theorem mem_invertibleUpperRegion {r : TauCeti.upperTriangle m → ℝ} :
    r ∈ invertibleUpperRegion m ↔ IsUnit (upperTriangleMatrix m r).det :=
  Iff.rfl

theorem isOpen_invertibleUpperRegion (m : ℕ) : IsOpen (invertibleUpperRegion m) := by
  have heq : invertibleUpperRegion m =
      (fun r : TauCeti.upperTriangle m → ℝ ↦ (upperTriangleMatrix m r).det) ⁻¹' {0}ᶜ := by
    ext r
    simp [isUnit_iff_ne_zero]
  rw [heq]
  exact isOpen_compl_singleton.preimage continuous_upperTriangleMatrix.matrix_det

theorem measurableSet_invertibleUpperRegion (m : ℕ) :
    MeasurableSet (invertibleUpperRegion m) :=
  (isOpen_invertibleUpperRegion m).measurableSet

/-- `upperInvCoordinates m` is a bijection of `invertibleUpperRegion m` onto itself. -/
theorem bijOn_upperInvCoordinates_invertibleUpperRegion (m : ℕ) :
    Set.BijOn (upperInvCoordinates m) (invertibleUpperRegion m) (invertibleUpperRegion m) :=
  Set.InvOn.bijOn
    ⟨fun _ hr ↦ upperInvCoordinates_upperInvCoordinates hr,
      fun _ hr ↦ upperInvCoordinates_upperInvCoordinates hr⟩
    (fun _ hr ↦ isUnit_det_upperTriangleMatrix_upperInvCoordinates hr)
    (fun _ hr ↦ isUnit_det_upperTriangleMatrix_upperInvCoordinates hr)

/-- **Full-generality measure change of variables for upper-triangular matrix inversion (weighted
pushforward)**: on the full invertible region `invertibleUpperRegion m`, pushing forward Lebesgue
measure weighted by $|\det R|^{-(m+1)}$ along $R \mapsto T = R^{-1}$ yields Lebesgue measure
restricted to `invertibleUpperRegion m`. -/
theorem map_upperInvCoordinates_withDensity_invertibleUpperRegion (m : ℕ) :
    ((volume.restrict (invertibleUpperRegion m)).withDensity
        (fun r ↦ ENNReal.ofReal
          (|(upperTriangleMatrix m r).det| ^ (-((m : ℝ) + 1))))).map
      (upperInvCoordinates m) =
      volume.restrict (invertibleUpperRegion m) :=
  map_withDensity_eq_restrict_of_bijOn (measurableSet_invertibleUpperRegion m)
    (bijOn_upperInvCoordinates_invertibleUpperRegion m)
    (fun r hr ↦ by
      rw [fderiv_upperInvCoordinates hr]
      exact (hasFDerivAt_upperInvCoordinates hr).hasFDerivWithinAt)
    (fun r hr ↦ by rw [abs_det_fderiv_upperInvCoordinates hr])

/-- **Full-generality measure change of variables for upper-triangular matrix inversion**:
pushing forward Lebesgue measure restricted to `invertibleUpperRegion m` along
$T \mapsto R = T^{-1}$ yields Lebesgue measure restricted to `invertibleUpperRegion m` weighted by
$|\det R|^{-(m+1)}$. -/
theorem map_upperInvCoordinates_invertibleUpperRegion (m : ℕ) :
    (volume.restrict (invertibleUpperRegion m)).map (upperInvCoordinates m) =
      (volume.restrict (invertibleUpperRegion m)).withDensity
        (fun r ↦ ENNReal.ofReal
          (|(upperTriangleMatrix m r).det| ^ (-((m : ℝ) + 1)))) := by
  set s : Set (TauCeti.upperTriangle m → ℝ) := invertibleUpperRegion m
  set g : (TauCeti.upperTriangle m → ℝ) → ℝ≥0∞ :=
    fun r ↦ ENNReal.ofReal (|(upperTriangleMatrix m r).det| ^ (-((m : ℝ) + 1)))
  have hs : MeasurableSet s := measurableSet_invertibleUpperRegion m
  have hmem : ∀ᵐ r ∂(volume.restrict s).withDensity g, r ∈ s :=
    (withDensity_absolutelyContinuous _ g).ae_le (ae_restrict_mem hs)
  have hinvol : upperInvCoordinates m ∘ upperInvCoordinates m
      =ᵐ[(volume.restrict s).withDensity g] id :=
    hmem.mono fun r hr ↦ upperInvCoordinates_upperInvCoordinates hr
  calc
    (volume.restrict s).map (upperInvCoordinates m)
      = ((((volume.restrict s).withDensity g).map (upperInvCoordinates m)).map
          (upperInvCoordinates m)) := by
          rw [map_upperInvCoordinates_withDensity_invertibleUpperRegion m]
    _ = (((volume.restrict s).withDensity g).map
          (upperInvCoordinates m ∘ upperInvCoordinates m)) :=
          Measure.map_map (measurable_upperInvCoordinates m) (measurable_upperInvCoordinates m)
    _ = (volume.restrict s).withDensity g := by
          rw [Measure.map_congr hinvol, Measure.map_id]

/-! ### Composite transformation $U_B = Z^{-1} U_\Omega$ and its Jacobian -/

/-- The composite transformation $Z \mapsto U_B = Z^{-1} U_\Omega$ in upper-triangular
coordinates, defined as right multiplication by $U_\Omega$ after upper-triangular inversion. -/
def upperLeftDivCoordinates (m : ℕ) (U_Ω : Matrix (Fin m) (Fin m) ℝ)
    (z : TauCeti.upperTriangle m → ℝ) : TauCeti.upperTriangle m → ℝ :=
  upperRightMul m U_Ω (upperInvCoordinates m z)

/-- The inverse composite transformation $U_B \mapsto Z = U_\Omega U_B^{-1}$ in upper-triangular
coordinates, defined as left multiplication by $U_\Omega$ after upper-triangular inversion. -/
def upperLeftDivInvCoordinates (m : ℕ) (U_Ω : Matrix (Fin m) (Fin m) ℝ)
    (u : TauCeti.upperTriangle m → ℝ) : TauCeti.upperTriangle m → ℝ :=
  upperLeftMul m U_Ω (upperInvCoordinates m u)

theorem upperLeftDivCoordinates_def (U_Ω : Matrix (Fin m) (Fin m) ℝ)
    (z : TauCeti.upperTriangle m → ℝ) :
    upperLeftDivCoordinates m U_Ω z = upperRightMul m U_Ω (upperInvCoordinates m z) :=
  (rfl)

theorem upperLeftDivInvCoordinates_def (U_Ω : Matrix (Fin m) (Fin m) ℝ)
    (u : TauCeti.upperTriangle m → ℝ) :
    upperLeftDivInvCoordinates m U_Ω u = upperLeftMul m U_Ω (upperInvCoordinates m u) :=
  (rfl)

@[simp]
theorem upperLeftDivCoordinates_apply (U_Ω : Matrix (Fin m) (Fin m) ℝ)
    (z : TauCeti.upperTriangle m → ℝ) (ij : TauCeti.upperTriangle m) :
    upperLeftDivCoordinates m U_Ω z ij =
      (upperTriangleMatrix m (upperInvCoordinates m z) * U_Ω) ij.1.1 ij.1.2 :=
  (rfl)

@[simp]
theorem upperLeftDivInvCoordinates_apply (U_Ω : Matrix (Fin m) (Fin m) ℝ)
    (u : TauCeti.upperTriangle m → ℝ) (ij : TauCeti.upperTriangle m) :
    upperLeftDivInvCoordinates m U_Ω u ij =
      (U_Ω * upperTriangleMatrix m (upperInvCoordinates m u)) ij.1.1 ij.1.2 :=
  (rfl)

/-- Reconstructing an upper-triangular matrix from `upperLeftDivCoordinates m U_Ω z` when $U_\Omega$
is upper triangular and $Z$ is invertible yields $Z^{-1} U_\Omega$. -/
theorem upperTriangleMatrix_upperLeftDivCoordinates {U_Ω : Matrix (Fin m) (Fin m) ℝ}
    (hU : U_Ω.IsUpperTriangular) {z : TauCeti.upperTriangle m → ℝ}
    (hz : IsUnit (upperTriangleMatrix m z).det) :
    upperTriangleMatrix m (upperLeftDivCoordinates m U_Ω z) =
      (upperTriangleMatrix m z)⁻¹ * U_Ω := by
  rw [upperLeftDivCoordinates, upperTriangleMatrix_upperRightMul hU,
    upperTriangleMatrix_upperInvCoordinates hz]

/-- Reconstructing an upper-triangular matrix from `upperLeftDivInvCoordinates m U_Ω u` when
$U_\Omega$ is upper triangular and $U_B$ is invertible yields $U_\Omega U_B^{-1}$. -/
theorem upperTriangleMatrix_upperLeftDivInvCoordinates {U_Ω : Matrix (Fin m) (Fin m) ℝ}
    (hU : U_Ω.IsUpperTriangular) {u : TauCeti.upperTriangle m → ℝ}
    (hu : IsUnit (upperTriangleMatrix m u).det) :
    upperTriangleMatrix m (upperLeftDivInvCoordinates m U_Ω u) =
      U_Ω * (upperTriangleMatrix m u)⁻¹ := by
  rw [upperLeftDivInvCoordinates, upperTriangleMatrix_upperLeftMul hU,
    upperTriangleMatrix_upperInvCoordinates hu]

/-- On diagonal entries, `upperLeftDivCoordinates m U_Ω z` satisfies
$(u_B)_{jj} = z_{jj}^{-1} (u_\Omega)_{jj}$. -/
theorem upperLeftDivCoordinates_diag {U_Ω : Matrix (Fin m) (Fin m) ℝ}
    (hU : U_Ω.IsUpperTriangular) {z : TauCeti.upperTriangle m → ℝ}
    (hz : IsUnit (upperTriangleMatrix m z).det) (j : Fin m) :
    upperLeftDivCoordinates m U_Ω z ⟨(j, j), le_rfl⟩ =
      (z ⟨(j, j), le_rfl⟩)⁻¹ * U_Ω j j := by
  rw [upperLeftDivCoordinates, upperRightMul_diag hU, upperInvCoordinates_diag hz]

/-- On diagonal entries, `upperLeftDivInvCoordinates m U_Ω u` satisfies
$z_{jj} = (u_\Omega)_{jj} (u_B)_{jj}^{-1}$. -/
theorem upperLeftDivInvCoordinates_diag {U_Ω : Matrix (Fin m) (Fin m) ℝ}
    (hU : U_Ω.IsUpperTriangular) {u : TauCeti.upperTriangle m → ℝ}
    (hu : IsUnit (upperTriangleMatrix m u).det) (j : Fin m) :
    upperLeftDivInvCoordinates m U_Ω u ⟨(j, j), le_rfl⟩ =
      U_Ω j j * (u ⟨(j, j), le_rfl⟩)⁻¹ := by
  rw [upperLeftDivInvCoordinates, upperLeftMul_diag hU, upperInvCoordinates_diag hu]

/-- The diagonal relation $z_{jj} (u_B)_{jj} = (u_\Omega)_{jj}$ for $U_B = Z^{-1} U_\Omega$. -/
theorem mul_upperLeftDivCoordinates_diag {U_Ω : Matrix (Fin m) (Fin m) ℝ}
    (hU : U_Ω.IsUpperTriangular) {z : TauCeti.upperTriangle m → ℝ}
    (hz : IsUnit (upperTriangleMatrix m z).det) (j : Fin m) :
    z ⟨(j, j), le_rfl⟩ * upperLeftDivCoordinates m U_Ω z ⟨(j, j), le_rfl⟩ = U_Ω j j := by
  have hzj : z ⟨(j, j), le_rfl⟩ ≠ 0 := by
    rw [← upperTriangleMatrix_apply_of_le z le_rfl]
    exact diag_ne_zero_of_isUpperTriangular (isUpperTriangular_upperTriangleMatrix z) hz j
  rw [upperLeftDivCoordinates_diag hU hz, ← mul_assoc, mul_inv_cancel₀ hzj, one_mul]

/-- `upperLeftDivInvCoordinates m U_Ω` is a left inverse to `upperLeftDivCoordinates m U_Ω` at
every invertible upper-triangular coordinate vector `z`. -/
theorem upperLeftDivInvCoordinates_upperLeftDivCoordinates {U_Ω : Matrix (Fin m) (Fin m) ℝ}
    (hU : U_Ω.IsUpperTriangular) (hUdet : IsUnit U_Ω.det)
    {z : TauCeti.upperTriangle m → ℝ} (hz : IsUnit (upperTriangleMatrix m z).det) :
    upperLeftDivInvCoordinates m U_Ω (upperLeftDivCoordinates m U_Ω z) = z := by
  have hdet_div : IsUnit (upperTriangleMatrix m (upperLeftDivCoordinates m U_Ω z)).det := by
    rw [upperTriangleMatrix_upperLeftDivCoordinates hU hz, Matrix.det_mul, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv', isUnit_iff_ne_zero]
    exact mul_ne_zero (inv_ne_zero hz.ne_zero) hUdet.ne_zero
  have hmat : upperTriangleMatrix m
        (upperLeftDivInvCoordinates m U_Ω (upperLeftDivCoordinates m U_Ω z)) =
      upperTriangleMatrix m z := by
    rw [upperTriangleMatrix_upperLeftDivInvCoordinates hU hdet_div,
      upperTriangleMatrix_upperLeftDivCoordinates hU hz, Matrix.mul_inv_rev,
      Matrix.nonsing_inv_nonsing_inv _ hz, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hUdet, Matrix.one_mul]
  funext ij
  rw [← upperTriangleMatrix_apply_of_le
      (upperLeftDivInvCoordinates m U_Ω (upperLeftDivCoordinates m U_Ω z)) ij.2,
    hmat, upperTriangleMatrix_apply_of_le z ij.2]

/-- `upperLeftDivCoordinates m U_Ω` is a right inverse to `upperLeftDivInvCoordinates m U_Ω` at
every invertible upper-triangular coordinate vector `u`. -/
theorem upperLeftDivCoordinates_upperLeftDivInvCoordinates {U_Ω : Matrix (Fin m) (Fin m) ℝ}
    (hU : U_Ω.IsUpperTriangular) (hUdet : IsUnit U_Ω.det)
    {u : TauCeti.upperTriangle m → ℝ} (hu : IsUnit (upperTriangleMatrix m u).det) :
    upperLeftDivCoordinates m U_Ω (upperLeftDivInvCoordinates m U_Ω u) = u := by
  have hdet_inv : IsUnit (upperTriangleMatrix m (upperLeftDivInvCoordinates m U_Ω u)).det := by
    rw [upperTriangleMatrix_upperLeftDivInvCoordinates hU hu, Matrix.det_mul,
      Matrix.det_nonsing_inv, Ring.inverse_eq_inv', isUnit_iff_ne_zero]
    exact mul_ne_zero hUdet.ne_zero (inv_ne_zero hu.ne_zero)
  have hmat : upperTriangleMatrix m
        (upperLeftDivCoordinates m U_Ω (upperLeftDivInvCoordinates m U_Ω u)) =
      upperTriangleMatrix m u := by
    rw [upperTriangleMatrix_upperLeftDivCoordinates hU hdet_inv,
      upperTriangleMatrix_upperLeftDivInvCoordinates hU hu, Matrix.mul_inv_rev,
      Matrix.nonsing_inv_nonsing_inv _ hu, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hUdet, Matrix.mul_one]
  funext ij
  rw [← upperTriangleMatrix_apply_of_le
      (upperLeftDivCoordinates m U_Ω (upperLeftDivInvCoordinates m U_Ω u)) ij.2,
    hmat, upperTriangleMatrix_apply_of_le u ij.2]

/-- For $U_\Omega \in \mathrm{PosDiagUpperTriangular}(m)$, `upperLeftDivCoordinates m U_Ω.1` maps
`posDiagUpperRegion m` into itself. -/
theorem upperLeftDivCoordinates_mem_posDiagUpperRegion (U_Ω : PosDiagUpperTriangular m)
    {z : TauCeti.upperTriangle m → ℝ} (hz : z ∈ posDiagUpperRegion m) :
    upperLeftDivCoordinates m U_Ω.1 z ∈ posDiagUpperRegion m :=
  (upperRightMul_mem_posDiagUpperRegion_iff U_Ω).2 (upperInvCoordinates_mem_posDiagUpperRegion hz)

/-- For $U_\Omega \in \mathrm{PosDiagUpperTriangular}(m)$, `upperLeftDivInvCoordinates m U_Ω.1`
maps `posDiagUpperRegion m` into itself. -/
theorem upperLeftDivInvCoordinates_mem_posDiagUpperRegion (U_Ω : PosDiagUpperTriangular m)
    {u : TauCeti.upperTriangle m → ℝ} (hu : u ∈ posDiagUpperRegion m) :
    upperLeftDivInvCoordinates m U_Ω.1 u ∈ posDiagUpperRegion m :=
  (upperLeftMul_mem_posDiagUpperRegion_iff U_Ω).2 (upperInvCoordinates_mem_posDiagUpperRegion hu)

/-- `upperLeftDivCoordinates m U_Ω.1` is a bijection of `posDiagUpperRegion m` onto itself, with
inverse `upperLeftDivInvCoordinates m U_Ω.1`. -/
theorem bijOn_upperLeftDivCoordinates_posDiagUpperRegion (U_Ω : PosDiagUpperTriangular m) :
    Set.BijOn (upperLeftDivCoordinates m U_Ω.1) (posDiagUpperRegion m) (posDiagUpperRegion m) := by
  refine Set.InvOn.bijOn
    ⟨fun z hz ↦ upperLeftDivInvCoordinates_upperLeftDivCoordinates
        U_Ω.2.1 U_Ω.isUnit_det (isUnit_det_upperTriangleMatrix hz),
      fun u hu ↦ upperLeftDivCoordinates_upperLeftDivInvCoordinates
        U_Ω.2.1 U_Ω.isUnit_det (isUnit_det_upperTriangleMatrix hu)⟩
    (fun _ hz ↦ upperLeftDivCoordinates_mem_posDiagUpperRegion U_Ω hz)
    (fun _ hu ↦ upperLeftDivInvCoordinates_mem_posDiagUpperRegion U_Ω hu)

/-- `upperLeftDivInvCoordinates m U_Ω.1` is a bijection of `posDiagUpperRegion m` onto itself,
with inverse `upperLeftDivCoordinates m U_Ω.1`. -/
theorem bijOn_upperLeftDivInvCoordinates_posDiagUpperRegion (U_Ω : PosDiagUpperTriangular m) :
    Set.BijOn (upperLeftDivInvCoordinates m U_Ω.1)
      (posDiagUpperRegion m) (posDiagUpperRegion m) := by
  refine Set.InvOn.bijOn
    ⟨fun u hu ↦ upperLeftDivCoordinates_upperLeftDivInvCoordinates
        U_Ω.2.1 U_Ω.isUnit_det (isUnit_det_upperTriangleMatrix hu),
      fun z hz ↦ upperLeftDivInvCoordinates_upperLeftDivCoordinates
        U_Ω.2.1 U_Ω.isUnit_det (isUnit_det_upperTriangleMatrix hz)⟩
    (fun _ hu ↦ upperLeftDivInvCoordinates_mem_posDiagUpperRegion U_Ω hu)
    (fun _ hz ↦ upperLeftDivCoordinates_mem_posDiagUpperRegion U_Ω hz)

@[fun_prop]
theorem measurable_upperLeftDivCoordinates (U_Ω : Matrix (Fin m) (Fin m) ℝ) :
    Measurable (upperLeftDivCoordinates m U_Ω) :=
  (upperRightMul m U_Ω).continuous.measurable.comp (measurable_upperInvCoordinates m)

@[fun_prop]
theorem measurable_upperLeftDivInvCoordinates (U_Ω : Matrix (Fin m) (Fin m) ℝ) :
    Measurable (upperLeftDivInvCoordinates m U_Ω) :=
  (upperLeftMul m U_Ω).continuous.measurable.comp (measurable_upperInvCoordinates m)

/-- The Fréchet derivative of `upperLeftDivCoordinates m U_Ω` at `z`: right multiplication by
$U_\Omega$ composed with `fderivUpperInvCoordinates m z`. -/
def fderivUpperLeftDivCoordinates (m : ℕ) (U_Ω : Matrix (Fin m) (Fin m) ℝ)
    (z : TauCeti.upperTriangle m → ℝ) :
    (TauCeti.upperTriangle m → ℝ) →L[ℝ] (TauCeti.upperTriangle m → ℝ) :=
  (upperRightMul m U_Ω).comp (fderivUpperInvCoordinates m z)

/-- At any coordinate vector `z` whose upper-triangular matrix $Z$ is invertible,
`upperLeftDivCoordinates m U_Ω` is differentiable with Fréchet derivative
`fderivUpperLeftDivCoordinates m U_Ω z`. -/
theorem hasFDerivAt_upperLeftDivCoordinates (U_Ω : Matrix (Fin m) (Fin m) ℝ)
    {z : TauCeti.upperTriangle m → ℝ} (hz : IsUnit (upperTriangleMatrix m z).det) :
    HasFDerivAt (upperLeftDivCoordinates m U_Ω) (fderivUpperLeftDivCoordinates m U_Ω z) z :=
  (upperRightMul m U_Ω).hasFDerivAt.comp z (hasFDerivAt_upperInvCoordinates hz)

theorem fderiv_upperLeftDivCoordinates (U_Ω : Matrix (Fin m) (Fin m) ℝ)
    {z : TauCeti.upperTriangle m → ℝ} (hz : IsUnit (upperTriangleMatrix m z).det) :
    fderiv ℝ (upperLeftDivCoordinates m U_Ω) z = fderivUpperLeftDivCoordinates m U_Ω z :=
  (hasFDerivAt_upperLeftDivCoordinates U_Ω hz).fderiv

/-- The determinant of the Fréchet derivative of `upperLeftDivCoordinates m U_Ω` at an invertible
upper-triangular coordinate vector `z` when $U_\Omega$ is upper triangular. -/
theorem det_fderiv_upperLeftDivCoordinates {U_Ω : Matrix (Fin m) (Fin m) ℝ}
    (hU : U_Ω.IsUpperTriangular) {z : TauCeti.upperTriangle m → ℝ}
    (hz : IsUnit (upperTriangleMatrix m z).det) :
    (fderiv ℝ (upperLeftDivCoordinates m U_Ω) z).det =
      (-1 : ℝ) ^ Fintype.card (TauCeti.upperTriangle m) *
        (∏ j : Fin m, U_Ω j j ^ (j.1 + 1)) *
        ((upperTriangleMatrix m z).det)⁻¹ ^ (m + 1) := by
  rw [fderiv_upperLeftDivCoordinates U_Ω hz, fderivUpperLeftDivCoordinates, det_comp_clm,
    det_upperRightMul hU, ← fderiv_upperInvCoordinates hz,
    det_fderiv_upperInvCoordinates hz]
  ring

/-- The absolute Jacobian determinant of $Z \mapsto U_B = Z^{-1} U_\Omega$ at an invertible
upper-triangular coordinate vector `z` when $U_\Omega$ is upper triangular:
$\left|\prod_{j=0}^{m-1} (u_\Omega)_{jj}^{j+1}\right| |\det Z|^{-(m+1)}$. -/
theorem abs_det_fderiv_upperLeftDivCoordinates {U_Ω : Matrix (Fin m) (Fin m) ℝ}
    (hU : U_Ω.IsUpperTriangular) {z : TauCeti.upperTriangle m → ℝ}
    (hz : IsUnit (upperTriangleMatrix m z).det) :
    |(fderiv ℝ (upperLeftDivCoordinates m U_Ω) z).det| =
      |∏ j : Fin m, U_Ω j j ^ (j.1 + 1)| *
        |(upperTriangleMatrix m z).det| ^ (-((m : ℝ) + 1)) := by
  rw [fderiv_upperLeftDivCoordinates U_Ω hz, fderivUpperLeftDivCoordinates, det_comp_clm,
    abs_mul, det_upperRightMul hU, ← fderiv_upperInvCoordinates hz,
    abs_det_fderiv_upperInvCoordinates hz]

/-- On `posDiagUpperRegion m` for $U_\Omega \in \mathrm{PosDiagUpperTriangular}(m)$, the absolute
Jacobian determinant of $Z \mapsto U_B = Z^{-1} U_\Omega$ is
$\left(\prod_{j=0}^{m-1} (u_\Omega)_{jj}^{j+1}\right) (\det Z)^{-(m+1)}$. -/
theorem abs_det_fderiv_upperLeftDivCoordinates_of_mem_posDiagUpperRegion
    (U_Ω : PosDiagUpperTriangular m) {z : TauCeti.upperTriangle m → ℝ}
    (hz : z ∈ posDiagUpperRegion m) :
    |(fderiv ℝ (upperLeftDivCoordinates m U_Ω.1) z).det| =
      (∏ j : Fin m, U_Ω.1 j j ^ (j.1 + 1)) *
        (upperTriangleMatrix m z).det ^ (-((m : ℝ) + 1)) := by
  rw [abs_det_fderiv_upperLeftDivCoordinates U_Ω.2.1 (isUnit_det_upperTriangleMatrix hz),
    abs_of_pos (Finset.prod_pos fun j _ ↦ pow_pos (U_Ω.2.2 j) _),
    abs_of_pos (det_upperTriangleMatrix_pos hz)]

/-- **Measure change of variables for $U_B = Z^{-1} U_\Omega$**: on `posDiagUpperRegion m`,
pushing forward Lebesgue measure weighted by the Jacobian determinant
$\left(\prod_{j=0}^{m-1} (u_\Omega)_{jj}^{j+1}\right) (\det Z)^{-(m+1)}$ along
`upperLeftDivCoordinates m U_Ω.1` yields Lebesgue measure restricted to `posDiagUpperRegion m`. -/
theorem map_upperLeftDivCoordinates_withDensity_posDiagUpperRegion
    (U_Ω : PosDiagUpperTriangular m) :
    ((volume.restrict (posDiagUpperRegion m)).withDensity
        (fun z ↦ ENNReal.ofReal
          ((∏ j : Fin m, U_Ω.1 j j ^ (j.1 + 1)) *
            (upperTriangleMatrix m z).det ^ (-((m : ℝ) + 1))))).map
      (upperLeftDivCoordinates m U_Ω.1) =
      volume.restrict (posDiagUpperRegion m) :=
  map_withDensity_eq_restrict_of_bijOn (measurableSet_posDiagUpperRegion m)
    (bijOn_upperLeftDivCoordinates_posDiagUpperRegion U_Ω)
    (fun z hz ↦ by
      have hu := isUnit_det_upperTriangleMatrix hz
      rw [fderiv_upperLeftDivCoordinates U_Ω.1 hu]
      exact (hasFDerivAt_upperLeftDivCoordinates U_Ω.1 hu).hasFDerivWithinAt)
    (fun z hz ↦ by rw [abs_det_fderiv_upperLeftDivCoordinates_of_mem_posDiagUpperRegion U_Ω hz])

/-- Lower-integral form of the change of variables $U_B = Z^{-1} U_\Omega$ on
`posDiagUpperRegion m`. -/
theorem setLIntegral_posDiagUpperRegion_upperLeftDivCoordinates
    (U_Ω : PosDiagUpperTriangular m)
    {f : (TauCeti.upperTriangle m → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ u in posDiagUpperRegion m, f u =
      ∫⁻ z in posDiagUpperRegion m,
        ENNReal.ofReal
          ((∏ j : Fin m, U_Ω.1 j j ^ (j.1 + 1)) *
            (upperTriangleMatrix m z).det ^ (-((m : ℝ) + 1))) *
          f (upperLeftDivCoordinates m U_Ω.1 z) := by
  have hJ : Measurable fun z : TauCeti.upperTriangle m → ℝ ↦
      ENNReal.ofReal
        ((∏ j : Fin m, U_Ω.1 j j ^ (j.1 + 1)) *
          (upperTriangleMatrix m z).det ^ (-((m : ℝ) + 1))) :=
    ENNReal.measurable_ofReal.comp <| measurable_const.mul <|
      continuous_upperTriangleMatrix.matrix_det.measurable.pow_const _
  have hg : Measurable fun z ↦ f (upperLeftDivCoordinates m U_Ω.1 z) :=
    hf.comp (measurable_upperLeftDivCoordinates U_Ω.1)
  conv_lhs => rw [← map_upperLeftDivCoordinates_withDensity_posDiagUpperRegion U_Ω]
  rw [lintegral_map hf (measurable_upperLeftDivCoordinates U_Ω.1),
    lintegral_withDensity_eq_lintegral_mul _ hJ hg]
  rfl

/-- Density pushforward form of the change of variables $U_B = Z^{-1} U_\Omega$ on
`posDiagUpperRegion m`: pushing forward a density of the form
$z \mapsto |J_{U_B}(z)| \cdot f(Z^{-1} U_\Omega)$ along `upperLeftDivCoordinates m U_Ω.1` produces
`(volume.restrict (posDiagUpperRegion m)).withDensity f`. -/
theorem map_upperLeftDivCoordinates_withDensity_mul_posDiagUpperRegion
    (U_Ω : PosDiagUpperTriangular m)
    {f : (TauCeti.upperTriangle m → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ((volume.restrict (posDiagUpperRegion m)).withDensity
        (fun z ↦ ENNReal.ofReal
          ((∏ j : Fin m, U_Ω.1 j j ^ (j.1 + 1)) *
            (upperTriangleMatrix m z).det ^ (-((m : ℝ) + 1))) *
          f (upperLeftDivCoordinates m U_Ω.1 z))).map
      (upperLeftDivCoordinates m U_Ω.1) =
      (volume.restrict (posDiagUpperRegion m)).withDensity f := by
  ext s hs
  rw [Measure.map_apply (measurable_upperLeftDivCoordinates U_Ω.1) hs,
    withDensity_apply _ (measurable_upperLeftDivCoordinates U_Ω.1 hs),
    withDensity_apply _ hs,
    ← lintegral_indicator hs,
    setLIntegral_posDiagUpperRegion_upperLeftDivCoordinates U_Ω (hf.indicator hs),
    ← lintegral_indicator (measurable_upperLeftDivCoordinates U_Ω.1 hs)]
  refine setLIntegral_congr_fun (measurableSet_posDiagUpperRegion m) fun z _ ↦ ?_
  by_cases hzs : upperLeftDivCoordinates m U_Ω.1 z ∈ s
  · rw [Set.indicator_of_mem (Set.mem_preimage.2 hzs), Set.indicator_of_mem hzs]
  · rw [Set.indicator_of_notMem (Set.mem_preimage.not.2 hzs), Set.indicator_of_notMem hzs,
      mul_zero]

end Papers.arxiv_2310_15884
