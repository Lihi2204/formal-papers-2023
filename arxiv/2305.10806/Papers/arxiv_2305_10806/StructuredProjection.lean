module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quirin Aumann, Steffen W. R. Werner,
   "Adaptive choice of near-optimal expansion points for interpolation-based
   structure-preserving model reduction", arXiv:2305.10806, https://arxiv.org/abs/2305.10806,
   DOI: https://doi.org/10.1007/s10444-024-10166-z. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PencilPoleResidue.Basic
public import PaperLib.NumericalAnalysis.ModelReduction.RationalKrylov
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Structured Frequency-Domain Systems and Projection-Based Interpolation

Formalization of Sections 1 and 2.1 of Aumann & Werner (`arXiv:2305.10806`):

1. **Frequency-domain structured transfer functions**: `structuredTransfer K B C s`
   (`C s * (K s)⁻¹ * B s`) and Petrov–Galerkin projected matrices `projectedK`, `projectedB`,
   `projectedC`.
2. **Frequency-affine structure preservation**: `freqAffineMatrix g M s := ∑ j, g j s • M j`,
   proving exact preservation of the scalar frequency dependence `g j` under Petrov–Galerkin
   projection (`projectedK_freqAffineMatrix`, `projectedB_freqAffineMatrix`,
   `projectedC_freqAffineMatrix`).
3. **Structured subspace and Hermite interpolation (Proposition 1)**: algebraic resolvent and
   transfer-function matching under column-space containment
   (`structuredTransfer_eq_projected_right`, `structuredTransfer_eq_projected_left`), basis-change
   gauge invariance (`structuredTransfer_projected_basis_invariant`), complex analyticity and
   derivative matching (`structuredTransfer_analyticAt`, `hasDerivAt_structuredTransfer`,
   `structuredTransfer_hermite_interp_of_ranges`), and tangential Hermite interpolation variants
   (`structuredTransfer_mulVec_eq_projected`, `vecMul_structuredTransfer_eq_projected`,
   `dotProduct_deriv_structuredTransfer_mulVec_eq_projected`).
4. **Concrete `Fin 2` witnesses**: positive non-first-order structured projection witness and
   negative sharpness witness when the resolvent span leaves `range V`.

## Main declarations

* `Papers.arxiv_2305_10806.structuredTransfer`, `Papers.arxiv_2305_10806.projectedK`,
  `Papers.arxiv_2305_10806.projectedB`, `Papers.arxiv_2305_10806.projectedC`,
  `Papers.arxiv_2305_10806.freqAffineMatrix`.
* `Papers.arxiv_2305_10806.projectedK_freqAffineMatrix`,
  `Papers.arxiv_2305_10806.projectedB_freqAffineMatrix`,
  `Papers.arxiv_2305_10806.projectedC_freqAffineMatrix`.
* `Papers.arxiv_2305_10806.structuredTransfer_eq_projected_right`,
  `Papers.arxiv_2305_10806.structuredTransfer_eq_projected_left`,
  `Papers.arxiv_2305_10806.structuredTransfer_projected_basis_invariant`,
  `Papers.arxiv_2305_10806.structuredTransfer_mulVec_eq_projected`,
  `Papers.arxiv_2305_10806.vecMul_structuredTransfer_eq_projected`,
  `Papers.arxiv_2305_10806.structuredTransfer_analyticAt`,
  `Papers.arxiv_2305_10806.hasDerivAt_structuredTransfer`,
  `Papers.arxiv_2305_10806.structuredTransfer_hermite_interp_of_ranges`,
  `Papers.arxiv_2305_10806.dotProduct_deriv_structuredTransfer_mulVec_eq_projected`.
* `Papers.arxiv_2305_10806.structuredProjection_witness_fin_two`,
  `Papers.arxiv_2305_10806.not_structuredProjection_witness_fin_two`.

## Source correspondence

`main.tex` (`arXiv:2305.10806`):
* Equations `(eqn:freqsys)`–`(eqn:transfun)`: `structuredTransfer`.
* Equations `(eqn:freqaff)`–`(eqn:freqaff_red)`: `freqAffineMatrix`,
  `projectedK_freqAffineMatrix`, `projectedB_freqAffineMatrix`, `projectedC_freqAffineMatrix`.
* Equation `(eqn:projection)`: `projectedK`, `projectedB`, `projectedC`.
* Proposition 1: `structuredTransfer_eq_projected_right`,
  `structuredTransfer_eq_projected_left`, `structuredTransfer_hermite_interp_of_ranges`, and
  tangential forms `structuredTransfer_mulVec_eq_projected`,
  `vecMul_structuredTransfer_eq_projected`,
  `dotProduct_deriv_structuredTransfer_mulVec_eq_projected`.

## Formalization Notes

None for Sections 1 and 2.1.
-/

public section

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2305_10806

private lemma mul_inv_cancel_left' {n m R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} (hA : IsUnit A) (B : Matrix n m R) : A * (A⁻¹ * B) = B := by
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv A ((isUnit_iff_isUnit_det A).1 hA),
    Matrix.one_mul]

private lemma inv_mul_cancel_left' {n m R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} (hA : IsUnit A) (B : Matrix n m R) : A⁻¹ * (A * B) = B := by
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul A ((isUnit_iff_isUnit_det A).1 hA),
    Matrix.one_mul]

private lemma mul_inv_cancel_right' {m n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} (hA : IsUnit A) (C : Matrix m n R) : C * A * A⁻¹ = C := by
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv A ((isUnit_iff_isUnit_det A).1 hA),
    Matrix.mul_one]

private lemma mulVec_inv_mulVec_cancel' {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} (hA : IsUnit A) (x : n → R) : A *ᵥ (A⁻¹ *ᵥ x) = x := by
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv A ((isUnit_iff_isUnit_det A).1 hA), one_mulVec]

private lemma inv_mulVec_mulVec_cancel' {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} (hA : IsUnit A) (x : n → R) : A⁻¹ *ᵥ (A *ᵥ x) = x := by
  rw [mulVec_mulVec, Matrix.nonsing_inv_mul A ((isUnit_iff_isUnit_det A).1 hA), one_mulVec]

private lemma isUnit_conjTranspose' {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜]
    [StarRing 𝕜] {A : Matrix n n 𝕜} (hA : IsUnit A) : IsUnit Aᴴ := by
  rw [isUnit_iff_isUnit_det, det_conjTranspose]
  exact ((isUnit_iff_isUnit_det A).1 hA).star

/-! ### 1. Frequency-Domain Structured Transfer Functions & Projection -/

section TransferAndProjection

section TransferDef

variable {F n m p 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜]

/-- Transfer function `H(s) = C(s) K(s)⁻¹ B(s)` of a structured linear frequency-domain system. -/
noncomputable def structuredTransfer (K : F → Matrix n n 𝕜) (B : F → Matrix n m 𝕜)
    (C : F → Matrix p n 𝕜) (s : F) : Matrix p m 𝕜 :=
  C s * (K s)⁻¹ * B s

/-- Definitional expansion of `structuredTransfer`. -/
theorem structuredTransfer_def (K : F → Matrix n n 𝕜) (B : F → Matrix n m 𝕜)
    (C : F → Matrix p n 𝕜) (s : F) :
    structuredTransfer K B C s = C s * (K s)⁻¹ * B s := (rfl)

/-- Entrywise formula for `structuredTransfer`. -/
@[simp, grind =]
theorem structuredTransfer_apply (K : F → Matrix n n 𝕜) (B : F → Matrix n m 𝕜)
    (C : F → Matrix p n 𝕜) (s : F) (i : p) (j : m) :
    structuredTransfer K B C s i j = (C s * (K s)⁻¹ * B s) i j := (rfl)

@[simp, grind =]
theorem structuredTransfer_zero_B (K : F → Matrix n n 𝕜) (C : F → Matrix p n 𝕜) (s : F) :
    structuredTransfer K (fun _ ↦ (0 : Matrix n m 𝕜)) C s = 0 := by
  simp [structuredTransfer]

@[simp, grind =]
theorem structuredTransfer_zero_C (K : F → Matrix n n 𝕜) (B : F → Matrix n m 𝕜) (s : F) :
    structuredTransfer K B (fun _ ↦ (0 : Matrix p n 𝕜)) s = 0 := by
  simp [structuredTransfer]

/-- Specialization of `structuredTransfer` to a first-order descriptor pencil `(E, A, B, C)`. -/
theorem structuredTransfer_pencil (E A : Matrix n n 𝕜) (B : Matrix n m 𝕜)
    (C : Matrix p n 𝕜) (s : 𝕜) :
    structuredTransfer (fun z ↦ z • E - A) (fun _ ↦ B) (fun _ ↦ C) s =
      pencilTransfer E A B C s := by
  rw [structuredTransfer_def, pencilTransfer_def]

end TransferDef

section ProjectionOps

variable {F n m p r 𝕜 : Type*} [Fintype n] [CommSemiring 𝕜]

/-- Petrov–Galerkin projected system matrix `K_hat(s) = Wᴴ * K(s) * V`. -/
def projectedK [StarRing 𝕜] (K : F → Matrix n n 𝕜) (V W : Matrix n r 𝕜) (s : F) :
    Matrix r r 𝕜 :=
  Wᴴ * K s * V

/-- Definitional expansion of `projectedK`. -/
theorem projectedK_def [StarRing 𝕜] (K : F → Matrix n n 𝕜) (V W : Matrix n r 𝕜) (s : F) :
    projectedK K V W s = Wᴴ * K s * V := (rfl)

/-- Entrywise formula for `projectedK`. -/
@[simp, grind =]
theorem projectedK_apply [StarRing 𝕜] (K : F → Matrix n n 𝕜) (V W : Matrix n r 𝕜) (s : F)
    (i j : r) :
    projectedK K V W s i j = (Wᴴ * K s * V) i j := (rfl)

/-- Petrov–Galerkin projected input matrix `B_hat(s) = Wᴴ * B(s)`. -/
def projectedB [StarRing 𝕜] (B : F → Matrix n m 𝕜) (W : Matrix n r 𝕜) (s : F) :
    Matrix r m 𝕜 :=
  Wᴴ * B s

/-- Definitional expansion of `projectedB`. -/
theorem projectedB_def [StarRing 𝕜] (B : F → Matrix n m 𝕜) (W : Matrix n r 𝕜) (s : F) :
    projectedB B W s = Wᴴ * B s := (rfl)

/-- Entrywise formula for `projectedB`. -/
@[simp, grind =]
theorem projectedB_apply [StarRing 𝕜] (B : F → Matrix n m 𝕜) (W : Matrix n r 𝕜) (s : F)
    (i : r) (j : m) :
    projectedB B W s i j = (Wᴴ * B s) i j := (rfl)

/-- Petrov–Galerkin projected output matrix `C_hat(s) = C(s) * V`. -/
def projectedC (C : F → Matrix p n 𝕜) (V : Matrix n r 𝕜) (s : F) : Matrix p r 𝕜 :=
  C s * V

/-- Definitional expansion of `projectedC`. -/
theorem projectedC_def (C : F → Matrix p n 𝕜) (V : Matrix n r 𝕜) (s : F) :
    projectedC C V s = C s * V := (rfl)

/-- Entrywise formula for `projectedC`. -/
@[simp, grind =]
theorem projectedC_apply (C : F → Matrix p n 𝕜) (V : Matrix n r 𝕜) (s : F) (i : p) (j : r) :
    projectedC C V s i j = (C s * V) i j := (rfl)

end ProjectionOps

/-- Frequency-affine matrix combination `∑ j, g j s • M j`. -/
def freqAffineMatrix {ι F p q R : Type*} [Fintype ι] [CommSemiring R]
    (g : ι → F → R) (M : ι → Matrix p q R) (s : F) : Matrix p q R :=
  ∑ j : ι, g j s • M j

/-- Definitional expansion of `freqAffineMatrix`. -/
theorem freqAffineMatrix_def {ι F p q R : Type*} [Fintype ι] [CommSemiring R]
    (g : ι → F → R) (M : ι → Matrix p q R) (s : F) :
    freqAffineMatrix g M s = ∑ j : ι, g j s • M j := (rfl)

/-- Entrywise formula for `freqAffineMatrix`. -/
@[simp, grind =]
theorem freqAffineMatrix_apply {ι F p q R : Type*} [Fintype ι] [CommSemiring R]
    (g : ι → F → R) (M : ι → Matrix p q R) (s : F) (a : p) (b : q) :
    freqAffineMatrix g M s a b = ∑ j : ι, g j s * M j a b := by
  simp [freqAffineMatrix, Matrix.sum_apply, smul_eq_mul]

/-- Projection preserves the frequency-affine decomposition of `K(s)` with identical scalar
coefficient functions `g j`. -/
theorem projectedK_freqAffineMatrix {ι F n r 𝕜 : Type*} [Fintype ι] [Fintype n]
    [CommSemiring 𝕜] [StarRing 𝕜]
    (g : ι → F → 𝕜) (M : ι → Matrix n n 𝕜) (V W : Matrix n r 𝕜) (s : F) :
    projectedK (freqAffineMatrix g M) V W s =
      freqAffineMatrix g (fun j ↦ Wᴴ * M j * V) s := by
  simp only [projectedK_def, freqAffineMatrix_def, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul]

/-- Projection preserves the frequency-affine decomposition of `B(s)`. -/
theorem projectedB_freqAffineMatrix {ι F n m r 𝕜 : Type*} [Fintype ι] [Fintype n]
    [CommSemiring 𝕜] [StarRing 𝕜]
    (g : ι → F → 𝕜) (M : ι → Matrix n m 𝕜) (W : Matrix n r 𝕜) (s : F) :
    projectedB (freqAffineMatrix g M) W s = freqAffineMatrix g (fun j ↦ Wᴴ * M j) s := by
  simp only [projectedB_def, freqAffineMatrix_def, Matrix.mul_sum, Matrix.mul_smul]

/-- Projection preserves the frequency-affine decomposition of `C(s)`. -/
theorem projectedC_freqAffineMatrix {ι F n p r 𝕜 : Type*} [Fintype ι] [Fintype n]
    [CommSemiring 𝕜]
    (g : ι → F → 𝕜) (M : ι → Matrix p n 𝕜) (V : Matrix n r 𝕜) (s : F) :
    projectedC (freqAffineMatrix g M) V s = freqAffineMatrix g (fun j ↦ M j * V) s := by
  simp only [projectedC_def, freqAffineMatrix_def, Matrix.sum_mul, Matrix.smul_mul]

end TransferAndProjection

/-! ### 2. Algebraic Structured Subspace & Tangential Interpolation and Gauge Invariance -/

section AlgebraicProp1

variable {F n m p r 𝕜 : Type*} [Fintype n] [Fintype r] [DecidableEq r] [CommRing 𝕜] [StarRing 𝕜]

/-- Right resolvent recovery under column-space containment `range (K(σ)⁻¹ B(σ)) ⊆ range V`. -/
theorem inv_mul_eq_projected_of_range_le [Fintype m] [DecidableEq n]
    (K : F → Matrix n n 𝕜) (B : F → Matrix n m 𝕜) (V W : Matrix n r 𝕜) (σ : F)
    (hK : IsUnit (K σ)) (hKr : IsUnit (projectedK K V W σ))
    (hrange : LinearMap.range ((K σ)⁻¹ * B σ).mulVecLin ≤ LinearMap.range V.mulVecLin) :
    (K σ)⁻¹ * B σ = V * ((projectedK K V W σ)⁻¹ * projectedB B W σ) := by
  obtain ⟨Z, hZ⟩ := exists_eq_mul_of_range_le hrange
  have hfull_eq : K σ * (V * Z) = B σ := by
    rw [← hZ, mul_inv_cancel_left' hK (B σ)]
  have hred_eq : projectedK K V W σ * Z = projectedB B W σ := by
    rw [projectedK_def, Matrix.mul_assoc, Matrix.mul_assoc, hfull_eq, projectedB_def]
  have hZ_eq : Z = (projectedK K V W σ)⁻¹ * projectedB B W σ := by
    rw [← hred_eq, inv_mul_cancel_left' hKr Z]
  rw [hZ, hZ_eq]

/-- **Proposition 1(a) (right subspace interpolation)**: if
`span(K(σ)⁻¹ B(σ)) ⊆ span(V)` and `K(σ)`, `Wᴴ K(σ) V` are invertible, then `H(σ) = H_hat(σ)`. -/
theorem structuredTransfer_eq_projected_right [Fintype m] [DecidableEq n]
    (K : F → Matrix n n 𝕜) (B : F → Matrix n m 𝕜) (C : F → Matrix p n 𝕜)
    (V W : Matrix n r 𝕜) (σ : F)
    (hK : IsUnit (K σ)) (hKr : IsUnit (projectedK K V W σ))
    (hrange : LinearMap.range ((K σ)⁻¹ * B σ).mulVecLin ≤ LinearMap.range V.mulVecLin) :
    structuredTransfer K B C σ =
      structuredTransfer (projectedK K V W) (projectedB B W) (projectedC C V) σ := by
  rw [structuredTransfer_def, structuredTransfer_def, Matrix.mul_assoc,
    inv_mul_eq_projected_of_range_le K B V W σ hK hKr hrange, projectedC_def]
  simp only [Matrix.mul_assoc]

/-- Left resolvent recovery under column-space containment `range (K(σ)⁻ᴴ C(σ)ᴴ) ⊆ range W`. -/
theorem mul_inv_eq_projected_of_range_le [Fintype p] [DecidableEq n]
    (K : F → Matrix n n 𝕜) (C : F → Matrix p n 𝕜) (V W : Matrix n r 𝕜) (σ : F)
    (hK : IsUnit (K σ)) (hKr : IsUnit (projectedK K V W σ))
    (hrange : LinearMap.range (((K σ)⁻¹)ᴴ * (C σ)ᴴ).mulVecLin ≤ LinearMap.range W.mulVecLin) :
    C σ * (K σ)⁻¹ = (projectedC C V σ * (projectedK K V W σ)⁻¹) * Wᴴ := by
  obtain ⟨Z, hZ⟩ := exists_eq_mul_of_range_le hrange
  have hKZ : (K σ)ᴴ * (W * Z) = (C σ)ᴴ := by
    rw [← hZ, conjTranspose_nonsing_inv, mul_inv_cancel_left' (isUnit_conjTranspose' hK)]
  have hKrH : IsUnit (projectedK K V W σ)ᴴ := isUnit_conjTranspose' hKr
  have hredH : (projectedK K V W σ)ᴴ * Z = (projectedC C V σ)ᴴ := by
    calc (projectedK K V W σ)ᴴ * Z
        = Vᴴ * ((K σ)ᴴ * (W * Z)) := by
          simp only [projectedK_def, conjTranspose_mul, conjTranspose_conjTranspose,
            Matrix.mul_assoc]
      _ = Vᴴ * (C σ)ᴴ := by rw [hKZ]
      _ = (projectedC C V σ)ᴴ := by simp only [projectedC_def, conjTranspose_mul]
  have hZ_eq : Z = ((projectedK K V W σ)ᴴ)⁻¹ * (projectedC C V σ)ᴴ := by
    rw [← hredH, inv_mul_cancel_left' hKrH Z]
  have hH_eq := congrArg Matrix.conjTranspose hZ
  have hH_left : (((K σ)⁻¹)ᴴ * (C σ)ᴴ)ᴴ = C σ * (K σ)⁻¹ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose]
  rw [hH_left, conjTranspose_mul, hZ_eq, conjTranspose_mul, ← conjTranspose_nonsing_inv,
    conjTranspose_conjTranspose, conjTranspose_conjTranspose] at hH_eq
  exact hH_eq

/-- **Proposition 1(b) (left subspace interpolation)**: if
`span(K(σ)⁻ᴴ C(σ)ᴴ) ⊆ span(W)` and `K(σ)`, `Wᴴ K(σ) V` are invertible, then `H(σ) = H_hat(σ)`. -/
theorem structuredTransfer_eq_projected_left [Fintype p] [DecidableEq n]
    (K : F → Matrix n n 𝕜) (B : F → Matrix n m 𝕜) (C : F → Matrix p n 𝕜)
    (V W : Matrix n r 𝕜) (σ : F)
    (hK : IsUnit (K σ)) (hKr : IsUnit (projectedK K V W σ))
    (hrange : LinearMap.range (((K σ)⁻¹)ᴴ * (C σ)ᴴ).mulVecLin ≤ LinearMap.range W.mulVecLin) :
    structuredTransfer K B C σ =
      structuredTransfer (projectedK K V W) (projectedB B W) (projectedC C V) σ := by
  rw [structuredTransfer_def, structuredTransfer_def,
    mul_inv_eq_projected_of_range_le K C V W σ hK hKr hrange, projectedB_def]
  simp only [Matrix.mul_assoc]

/-- **Basis-change gauge invariance of projected structured systems**: replacing `(V, W)` by
`(V * T_V, W * T_W)` with invertible `T_V, T_W : Matrix r r 𝕜` leaves the projected transfer
function unchanged at every regular frequency `s`. -/
theorem structuredTransfer_projected_basis_invariant
    (K : F → Matrix n n 𝕜) (B : F → Matrix n m 𝕜) (C : F → Matrix p n 𝕜)
    (V W : Matrix n r 𝕜) (T_V T_W : Matrix r r 𝕜)
    (hTV : IsUnit T_V) (hTW : IsUnit T_W) (s : F)
    (hKr : IsUnit (projectedK K V W s)) :
    structuredTransfer (projectedK K (V * T_V) (W * T_W)) (projectedB B (W * T_W))
        (projectedC C (V * T_V)) s =
      structuredTransfer (projectedK K V W) (projectedB B W) (projectedC C V) s := by
  have hTW_H : IsUnit T_Wᴴ := isUnit_conjTranspose' hTW
  have hKr_eq : projectedK K (V * T_V) (W * T_W) s = T_Wᴴ * projectedK K V W s * T_V := by
    simp only [projectedK_def, conjTranspose_mul, Matrix.mul_assoc]
  have hKr_det : IsUnit (projectedK K V W s).det := (isUnit_iff_isUnit_det _).1 hKr
  have hTV_det : IsUnit T_V.det := (isUnit_iff_isUnit_det _).1 hTV
  have hTWH_det : IsUnit T_Wᴴ.det := (isUnit_iff_isUnit_det _).1 hTW_H
  have hinv_eq :
      (T_Wᴴ * projectedK K V W s * T_V)⁻¹ =
        T_V⁻¹ * (projectedK K V W s)⁻¹ * (T_Wᴴ)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc (T_Wᴴ * projectedK K V W s * T_V) * (T_V⁻¹ * (projectedK K V W s)⁻¹ * (T_Wᴴ)⁻¹)
        = T_Wᴴ * projectedK K V W s *
            ((T_V * T_V⁻¹) * ((projectedK K V W s)⁻¹ * (T_Wᴴ)⁻¹)) := by
          simp only [Matrix.mul_assoc]
      _ = T_Wᴴ * (projectedK K V W s * (projectedK K V W s)⁻¹) * (T_Wᴴ)⁻¹ := by
          rw [Matrix.mul_nonsing_inv T_V hTV_det, Matrix.one_mul]
          simp only [Matrix.mul_assoc]
      _ = T_Wᴴ * (T_Wᴴ)⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hKr_det, Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv _ hTWH_det
  rw [structuredTransfer_def, structuredTransfer_def, hKr_eq, hinv_eq, projectedC_def,
    projectedB_def, projectedC_def, projectedB_def, conjTranspose_mul]
  calc (C s * (V * T_V)) * (T_V⁻¹ * (projectedK K V W s)⁻¹ * (T_Wᴴ)⁻¹) * (T_Wᴴ * Wᴴ * B s)
      = (C s * V) * (T_V * T_V⁻¹) * (projectedK K V W s)⁻¹ *
          ((T_Wᴴ)⁻¹ * T_Wᴴ) * (Wᴴ * B s) := by
        simp only [Matrix.mul_assoc]
    _ = (C s * V) * (projectedK K V W s)⁻¹ * (Wᴴ * B s) := by
        rw [Matrix.mul_nonsing_inv T_V hTV_det, Matrix.mul_one,
          Matrix.nonsing_inv_mul T_Wᴴ hTWH_det, Matrix.mul_one]

/-- Algebraic Hermite three-term derivative formula for `C * K⁻¹ * B` under both range
conditions: matching `C'`, `K'`, and `B'` produces identical tangent matrices. -/
theorem deriv_terms_structuredTransfer_eq_projected [Fintype m] [Fintype p] [DecidableEq n]
    (K K' : F → Matrix n n 𝕜) (B B' : F → Matrix n m 𝕜) (C C' : F → Matrix p n 𝕜)
    (V W : Matrix n r 𝕜) (σ : F)
    (hK : IsUnit (K σ)) (hKr : IsUnit (projectedK K V W σ))
    (hrangeR : LinearMap.range ((K σ)⁻¹ * B σ).mulVecLin ≤ LinearMap.range V.mulVecLin)
    (hrangeL : LinearMap.range (((K σ)⁻¹)ᴴ * (C σ)ᴴ).mulVecLin ≤ LinearMap.range W.mulVecLin) :
    C' σ * (K σ)⁻¹ * B σ - C σ * (K σ)⁻¹ * K' σ * (K σ)⁻¹ * B σ + C σ * (K σ)⁻¹ * B' σ =
      projectedC C' V σ * (projectedK K V W σ)⁻¹ * projectedB B W σ -
        projectedC C V σ * (projectedK K V W σ)⁻¹ * projectedK K' V W σ *
          (projectedK K V W σ)⁻¹ * projectedB B W σ +
        projectedC C V σ * (projectedK K V W σ)⁻¹ * projectedB B' W σ := by
  have hR := inv_mul_eq_projected_of_range_le K B V W σ hK hKr hrangeR
  have hL := mul_inv_eq_projected_of_range_le K C V W σ hK hKr hrangeL
  have h1 : projectedC C' V σ * (projectedK K V W σ)⁻¹ * projectedB B W σ =
      C' σ * (K σ)⁻¹ * B σ := by
    rw [projectedC_def, Matrix.mul_assoc, Matrix.mul_assoc, ← hR, ← Matrix.mul_assoc]
  have h2 : projectedC C V σ * (projectedK K V W σ)⁻¹ * projectedK K' V W σ *
      (projectedK K V W σ)⁻¹ * projectedB B W σ =
      C σ * (K σ)⁻¹ * K' σ * (K σ)⁻¹ * B σ := by
    calc projectedC C V σ * (projectedK K V W σ)⁻¹ * projectedK K' V W σ *
          (projectedK K V W σ)⁻¹ * projectedB B W σ
        = ((projectedC C V σ * (projectedK K V W σ)⁻¹) * Wᴴ) * K' σ *
            (V * ((projectedK K V W σ)⁻¹ * projectedB B W σ)) := by
          simp only [projectedK_def, Matrix.mul_assoc]
      _ = C σ * (K σ)⁻¹ * K' σ * (K σ)⁻¹ * B σ := by
          rw [← hL, ← hR]; simp only [Matrix.mul_assoc]
  have h3 : projectedC C V σ * (projectedK K V W σ)⁻¹ * projectedB B' W σ =
      C σ * (K σ)⁻¹ * B' σ := by
    rw [projectedB_def, ← Matrix.mul_assoc, ← hL]
  rw [h1, h2, h3]

/-- Tangential right resolvent recovery: if `K(σ)⁻¹ (B(σ) b) ∈ range V`, then
`K(σ)⁻¹ (B(σ) b) = V (K_hat(σ)⁻¹ (B_hat(σ) b))`. -/
theorem inv_mulVec_eq_projected_of_mem_range [Fintype m] [DecidableEq n]
    (K : F → Matrix n n 𝕜) (B : F → Matrix n m 𝕜) (V W : Matrix n r 𝕜)
    (σ : F) (b : m → 𝕜)
    (hK : IsUnit (K σ)) (hKr : IsUnit (projectedK K V W σ))
    (hrange : (K σ)⁻¹ *ᵥ (B σ *ᵥ b) ∈ LinearMap.range V.mulVecLin) :
    (K σ)⁻¹ *ᵥ (B σ *ᵥ b) =
      V *ᵥ ((projectedK K V W σ)⁻¹ *ᵥ (projectedB B W σ *ᵥ b)) := by
  obtain ⟨z, hz⟩ := hrange
  change V *ᵥ z = (K σ)⁻¹ *ᵥ (B σ *ᵥ b) at hz
  have hfull_eq : K σ *ᵥ (V *ᵥ z) = B σ *ᵥ b := by
    rw [hz, mulVec_inv_mulVec_cancel' hK]
  have hred_eq : projectedK K V W σ *ᵥ z = projectedB B W σ *ᵥ b := by
    calc projectedK K V W σ *ᵥ z
        = Wᴴ *ᵥ (K σ *ᵥ (V *ᵥ z)) := by
          simp only [projectedK_def, Matrix.mul_assoc, ← mulVec_mulVec]
      _ = Wᴴ *ᵥ (B σ *ᵥ b) := by rw [hfull_eq]
      _ = projectedB B W σ *ᵥ b := by rw [projectedB_def, mulVec_mulVec]
  have hz_eq : z = (projectedK K V W σ)⁻¹ *ᵥ (projectedB B W σ *ᵥ b) := by
    rw [← hred_eq, inv_mulVec_mulVec_cancel' hKr]
  rw [← hz, hz_eq]

/-- **Tangential right interpolation**: if `K(σ)⁻¹ (B(σ) b) ∈ range V`, then
`H(σ) b = H_hat(σ) b`. -/
theorem structuredTransfer_mulVec_eq_projected [Fintype m] [DecidableEq n]
    (K : F → Matrix n n 𝕜) (B : F → Matrix n m 𝕜) (C : F → Matrix p n 𝕜)
    (V W : Matrix n r 𝕜) (σ : F) (b : m → 𝕜)
    (hK : IsUnit (K σ)) (hKr : IsUnit (projectedK K V W σ))
    (hrange : (K σ)⁻¹ *ᵥ (B σ *ᵥ b) ∈ LinearMap.range V.mulVecLin) :
    structuredTransfer K B C σ *ᵥ b =
      structuredTransfer (projectedK K V W) (projectedB B W) (projectedC C V) σ *ᵥ b := by
  have hres := inv_mulVec_eq_projected_of_mem_range K B V W σ b hK hKr hrange
  rw [structuredTransfer_def, structuredTransfer_def]
  calc (C σ * (K σ)⁻¹ * B σ) *ᵥ b
      = C σ *ᵥ ((K σ)⁻¹ *ᵥ (B σ *ᵥ b)) := by
        simp only [Matrix.mul_assoc, mulVec_mulVec]
    _ = C σ *ᵥ (V *ᵥ ((projectedK K V W σ)⁻¹ *ᵥ (projectedB B W σ *ᵥ b))) := by rw [hres]
    _ = (projectedC C V σ * (projectedK K V W σ)⁻¹ * projectedB B W σ) *ᵥ b := by
        simp only [projectedC_def, Matrix.mul_assoc, mulVec_mulVec]

/-- Tangential left resolvent recovery: if `K(σ)⁻ᴴ (C(σ)ᴴ c) ∈ range W`, then
`K(σ)⁻ᴴ (C(σ)ᴴ c) = W (K_hat(σ)⁻ᴴ (C_hat(σ)ᴴ c))`. -/
theorem conjTranspose_inv_mulVec_eq_projected_of_mem_range [Fintype p] [DecidableEq n]
    (K : F → Matrix n n 𝕜) (C : F → Matrix p n 𝕜) (V W : Matrix n r 𝕜)
    (σ : F) (c : p → 𝕜)
    (hK : IsUnit (K σ)) (hKr : IsUnit (projectedK K V W σ))
    (hrange : ((K σ)⁻¹)ᴴ *ᵥ ((C σ)ᴴ *ᵥ c) ∈ LinearMap.range W.mulVecLin) :
    ((K σ)⁻¹)ᴴ *ᵥ ((C σ)ᴴ *ᵥ c) =
      W *ᵥ (((projectedK K V W σ)⁻¹)ᴴ *ᵥ ((projectedC C V σ)ᴴ *ᵥ c)) := by
  obtain ⟨z, hz⟩ := hrange
  change W *ᵥ z = ((K σ)⁻¹)ᴴ *ᵥ ((C σ)ᴴ *ᵥ c) at hz
  have hKH : IsUnit (K σ)ᴴ := isUnit_conjTranspose' hK
  have hKrH : IsUnit (projectedK K V W σ)ᴴ := isUnit_conjTranspose' hKr
  have hKZ : (K σ)ᴴ *ᵥ (W *ᵥ z) = (C σ)ᴴ *ᵥ c := by
    rw [hz, conjTranspose_nonsing_inv, mulVec_inv_mulVec_cancel' hKH]
  have hredH : (projectedK K V W σ)ᴴ *ᵥ z = (projectedC C V σ)ᴴ *ᵥ c := by
    calc (projectedK K V W σ)ᴴ *ᵥ z
        = Vᴴ *ᵥ ((K σ)ᴴ *ᵥ (W *ᵥ z)) := by
          simp only [projectedK_def, conjTranspose_mul, conjTranspose_conjTranspose,
            Matrix.mul_assoc, ← mulVec_mulVec]
      _ = Vᴴ *ᵥ ((C σ)ᴴ *ᵥ c) := by rw [hKZ]
      _ = (projectedC C V σ)ᴴ *ᵥ c := by
          simp only [projectedC_def, conjTranspose_mul, mulVec_mulVec]
  have hz_eq : z = ((projectedK K V W σ)⁻¹)ᴴ *ᵥ ((projectedC C V σ)ᴴ *ᵥ c) := by
    rw [conjTranspose_nonsing_inv, ← hredH, inv_mulVec_mulVec_cancel' hKrH]
  rw [← hz, hz_eq]

/-- Dual row-vector identity for `star c ᵥ* (C(σ) K(σ)⁻¹)` under left tangential range
containment `K(σ)⁻ᴴ (C(σ)ᴴ c) ∈ range W`. -/
theorem star_vecMul_mul_inv_eq_projected [Fintype p] [DecidableEq n]
    (K : F → Matrix n n 𝕜) (C : F → Matrix p n 𝕜) (V W : Matrix n r 𝕜)
    (σ : F) (c : p → 𝕜)
    (hK : IsUnit (K σ)) (hKr : IsUnit (projectedK K V W σ))
    (hrange : ((K σ)⁻¹)ᴴ *ᵥ ((C σ)ᴴ *ᵥ c) ∈ LinearMap.range W.mulVecLin) :
    star c ᵥ* (C σ * (K σ)⁻¹) =
      (star c ᵥ* (projectedC C V σ * (projectedK K V W σ)⁻¹)) ᵥ* Wᴴ := by
  have hres := congrArg star
    (conjTranspose_inv_mulVec_eq_projected_of_mem_range K C V W σ c hK hKr hrange)
  have hL : star (((K σ)⁻¹)ᴴ *ᵥ ((C σ)ᴴ *ᵥ c)) = star c ᵥ* (C σ * (K σ)⁻¹) := by
    rw [mulVec_mulVec, ← conjTranspose_mul (C σ) (K σ)⁻¹, mulVec_conjTranspose, star_star]
  have hR : star (W *ᵥ (((projectedK K V W σ)⁻¹)ᴴ *ᵥ ((projectedC C V σ)ᴴ *ᵥ c))) =
      (star c ᵥ* (projectedC C V σ * (projectedK K V W σ)⁻¹)) ᵥ* Wᴴ := by
    rw [Matrix.star_mulVec, mulVec_mulVec,
      ← conjTranspose_mul (projectedC C V σ) (projectedK K V W σ)⁻¹,
      mulVec_conjTranspose, star_star]
  rwa [hL, hR] at hres

/-- **Tangential left interpolation**: if `K(σ)⁻ᴴ (C(σ)ᴴ c) ∈ range W`, then
`cᴴ H(σ) = cᴴ H_hat(σ)`. -/
theorem vecMul_structuredTransfer_eq_projected [Fintype p] [DecidableEq n]
    (K : F → Matrix n n 𝕜) (B : F → Matrix n m 𝕜) (C : F → Matrix p n 𝕜)
    (V W : Matrix n r 𝕜) (σ : F) (c : p → 𝕜)
    (hK : IsUnit (K σ)) (hKr : IsUnit (projectedK K V W σ))
    (hrange : ((K σ)⁻¹)ᴴ *ᵥ ((C σ)ᴴ *ᵥ c) ∈ LinearMap.range W.mulVecLin) :
    star c ᵥ* structuredTransfer K B C σ =
      star c ᵥ* structuredTransfer (projectedK K V W) (projectedB B W) (projectedC C V) σ := by
  have hrow := star_vecMul_mul_inv_eq_projected K C V W σ c hK hKr hrange
  rw [structuredTransfer_def, structuredTransfer_def]
  calc star c ᵥ* (C σ * (K σ)⁻¹ * B σ)
      = (star c ᵥ* (C σ * (K σ)⁻¹)) ᵥ* B σ := (vecMul_vecMul _ _ _).symm
    _ = ((star c ᵥ* (projectedC C V σ * (projectedK K V W σ)⁻¹)) ᵥ* Wᴴ) ᵥ* B σ := by
        rw [hrow]
    _ = star c ᵥ* (projectedC C V σ * (projectedK K V W σ)⁻¹ * projectedB B W σ) := by
        rw [vecMul_vecMul, vecMul_vecMul, projectedB_def]

/-- Algebraic bitangential Hermite three-term identity for `cᴴ H'(σ) b` under tangential
range conditions `K(σ)⁻¹ (B(σ) b) ∈ range V` and `K(σ)⁻ᴴ (C(σ)ᴴ c) ∈ range W`. -/
theorem dotProduct_deriv_terms_structuredTransfer_mulVec_eq_projected
    [Fintype m] [Fintype p] [DecidableEq n]
    (K K' : F → Matrix n n 𝕜) (B B' : F → Matrix n m 𝕜) (C C' : F → Matrix p n 𝕜)
    (V W : Matrix n r 𝕜) (σ : F) (b : m → 𝕜) (c : p → 𝕜)
    (hK : IsUnit (K σ)) (hKr : IsUnit (projectedK K V W σ))
    (hrangeR : (K σ)⁻¹ *ᵥ (B σ *ᵥ b) ∈ LinearMap.range V.mulVecLin)
    (hrangeL : ((K σ)⁻¹)ᴴ *ᵥ ((C σ)ᴴ *ᵥ c) ∈ LinearMap.range W.mulVecLin) :
    star c ⬝ᵥ
        ((C' σ * (K σ)⁻¹ * B σ - C σ * (K σ)⁻¹ * K' σ * (K σ)⁻¹ * B σ +
          C σ * (K σ)⁻¹ * B' σ) *ᵥ b) =
      star c ⬝ᵥ
        ((projectedC C' V σ * (projectedK K V W σ)⁻¹ * projectedB B W σ -
          projectedC C V σ * (projectedK K V W σ)⁻¹ * projectedK K' V W σ *
            (projectedK K V W σ)⁻¹ * projectedB B W σ +
          projectedC C V σ * (projectedK K V W σ)⁻¹ * projectedB B' W σ) *ᵥ b) := by
  have hR := inv_mulVec_eq_projected_of_mem_range K B V W σ b hK hKr hrangeR
  have hL := star_vecMul_mul_inv_eq_projected K C V W σ c hK hKr hrangeL
  have h1 : star c ⬝ᵥ ((C' σ * (K σ)⁻¹ * B σ) *ᵥ b) =
      star c ⬝ᵥ ((projectedC C' V σ * (projectedK K V W σ)⁻¹ * projectedB B W σ) *ᵥ b) := by
    calc star c ⬝ᵥ ((C' σ * (K σ)⁻¹ * B σ) *ᵥ b)
        = star c ⬝ᵥ (C' σ *ᵥ ((K σ)⁻¹ *ᵥ (B σ *ᵥ b))) := by
          simp only [Matrix.mul_assoc, mulVec_mulVec]
      _ = star c ⬝ᵥ
            (C' σ *ᵥ (V *ᵥ ((projectedK K V W σ)⁻¹ *ᵥ (projectedB B W σ *ᵥ b)))) := by
          rw [hR]
      _ = star c ⬝ᵥ
            ((projectedC C' V σ * (projectedK K V W σ)⁻¹ * projectedB B W σ) *ᵥ b) := by
          simp only [projectedC_def, Matrix.mul_assoc, mulVec_mulVec]
  have h2 : star c ⬝ᵥ ((C σ * (K σ)⁻¹ * K' σ * (K σ)⁻¹ * B σ) *ᵥ b) =
      star c ⬝ᵥ ((projectedC C V σ * (projectedK K V W σ)⁻¹ * projectedK K' V W σ *
        (projectedK K V W σ)⁻¹ * projectedB B W σ) *ᵥ b) := by
    calc star c ⬝ᵥ ((C σ * (K σ)⁻¹ * K' σ * (K σ)⁻¹ * B σ) *ᵥ b)
        = star c ⬝ᵥ ((C σ * (K σ)⁻¹) *ᵥ (K' σ *ᵥ ((K σ)⁻¹ *ᵥ (B σ *ᵥ b)))) := by
          simp only [Matrix.mul_assoc, mulVec_mulVec]
      _ = (star c ᵥ* (C σ * (K σ)⁻¹)) ⬝ᵥ (K' σ *ᵥ ((K σ)⁻¹ *ᵥ (B σ *ᵥ b))) := by
          rw [dotProduct_mulVec]
      _ = ((star c ᵥ* (projectedC C V σ * (projectedK K V W σ)⁻¹)) ᵥ* Wᴴ) ⬝ᵥ
            (K' σ *ᵥ (V *ᵥ ((projectedK K V W σ)⁻¹ *ᵥ (projectedB B W σ *ᵥ b)))) := by
          rw [hL, hR]
      _ = star c ⬝ᵥ ((projectedC C V σ * (projectedK K V W σ)⁻¹ * projectedK K' V W σ *
            (projectedK K V W σ)⁻¹ * projectedB B W σ) *ᵥ b) := by
          rw [← dotProduct_mulVec, ← dotProduct_mulVec]
          simp only [projectedK_def, Matrix.mul_assoc, mulVec_mulVec]
  have h3 : star c ⬝ᵥ ((C σ * (K σ)⁻¹ * B' σ) *ᵥ b) =
      star c ⬝ᵥ ((projectedC C V σ * (projectedK K V W σ)⁻¹ * projectedB B' W σ) *ᵥ b) := by
    calc star c ⬝ᵥ ((C σ * (K σ)⁻¹ * B' σ) *ᵥ b)
        = (star c ᵥ* (C σ * (K σ)⁻¹)) ⬝ᵥ (B' σ *ᵥ b) := by
          rw [← mulVec_mulVec, dotProduct_mulVec]
      _ = ((star c ᵥ* (projectedC C V σ * (projectedK K V W σ)⁻¹)) ᵥ* Wᴴ) ⬝ᵥ (B' σ *ᵥ b) := by
          rw [hL]
      _ = star c ⬝ᵥ ((projectedC C V σ * (projectedK K V W σ)⁻¹ * projectedB B' W σ) *ᵥ b) := by
          rw [← dotProduct_mulVec, ← dotProduct_mulVec]
          simp only [projectedB_def, Matrix.mul_assoc, mulVec_mulVec]
  simp only [add_mulVec, sub_mulVec, dotProduct_add, dotProduct_sub, h1, h2, h3]

end AlgebraicProp1

/-! ### 3. Complex Analyticity and Derivative Matching (Proposition 1(c)) -/

section ComplexProp1

private noncomputable def mulCLM (a b c : Type*) [Fintype a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] : Matrix a b ℂ →L[ℂ] Matrix b c ℂ →L[ℂ] Matrix a c ℂ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (· * ·) Matrix.add_mul Matrix.smul_mul Matrix.mul_add
      (fun s A B ↦ Matrix.mul_smul A s B))
    1 (fun A B ↦ by simpa only [LinearMap.mk₂_apply, one_mul] using! Matrix.l2_opNorm_mul A B)

private noncomputable def projKCLM {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] (V W : Matrix n r ℂ) :
    Matrix n n ℂ →L[ℂ] Matrix r r ℂ :=
  ((mulCLM r n r).flip V).comp ((mulCLM r n n) Wᴴ)

private noncomputable def projBCLM {n m r : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype r] (W : Matrix n r ℂ) :
    Matrix n m ℂ →L[ℂ] Matrix r m ℂ :=
  (mulCLM r n m) Wᴴ

private noncomputable def projCCLM {n p r : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [Fintype r] [DecidableEq r] (V : Matrix n r ℂ) :
    Matrix p n ℂ →L[ℂ] Matrix p r ℂ :=
  (mulCLM p n r).flip V

private lemma analyticAt_matrix_mul {a b c : Type*} [Fintype a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] {X : ℂ → Matrix a b ℂ} {Y : ℂ → Matrix b c ℂ} {σ : ℂ}
    (hX : AnalyticAt ℂ X σ) (hY : AnalyticAt ℂ Y σ) :
    AnalyticAt ℂ (fun s ↦ X s * Y s) σ :=
  ((mulCLM a b c).analyticAt_bilinear (X σ, Y σ)).comp₂ hX hY

private lemma hasDerivAt_matrix_mul' {a b c : Type*} [Finite a] [Fintype b] [Finite c]
    {X : ℂ → Matrix a b ℂ} {Y : ℂ → Matrix b c ℂ}
    {X' : Matrix a b ℂ} {Y' : Matrix b c ℂ} {σ : ℂ}
    (hX : HasDerivAt X X' σ) (hY : HasDerivAt Y Y' σ) :
    HasDerivAt (fun s ↦ X s * Y s) (X σ * Y' + X' * Y σ) σ := by
  have _ : Fintype a := Fintype.ofFinite a
  have _ : Fintype c := Fintype.ofFinite c
  classical
  have hMX := ((mulCLM a b c).hasFDerivAt (x := X σ)).comp_hasDerivAt σ hX
  simpa only [mulCLM, LinearMap.mkContinuous₂_apply, LinearMap.mk₂_apply, add_comm] using!
    hMX.clm_apply hY

private lemma isUnit_inv_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : IsUnit M) : IsUnit M⁻¹ := by
  have hdet : IsUnit M.det := (isUnit_iff_isUnit_det M).1 hM
  exact isUnit_iff_exists_inv.2 ⟨M, Matrix.nonsing_inv_mul M hdet⟩

/-- If `M` is analytic at `σ` and `M σ` is invertible, then `s ↦ (M s)⁻¹` is analytic at `σ`. -/
theorem analyticAt_matrix_inv {n : Type*} [Fintype n] [DecidableEq n]
    {M : ℂ → Matrix n n ℂ} {σ : ℂ} (hM : IsUnit (M σ)) (hMa : AnalyticAt ℂ M σ) :
    AnalyticAt ℂ (fun s ↦ (M s)⁻¹) σ := by
  obtain ⟨u, hu⟩ := hM
  have hfun : (fun s ↦ (M s)⁻¹) = Ring.inverse ∘ M :=
    funext fun s ↦ Matrix.nonsing_inv_eq_ringInverse (M s)
  rw [hfun]
  exact (analyticAt_inverse (𝕜 := ℂ) u).comp_of_eq hMa hu.symm

private lemma hasDerivAt_inv_of_hasDerivAt {n : Type*} [Fintype n] [DecidableEq n]
    {M : ℂ → Matrix n n ℂ} {M' : Matrix n n ℂ} {σ : ℂ}
    (hM : IsUnit (M σ)) (hMd : HasDerivAt M M' σ) :
    HasDerivAt (fun s ↦ (M s)⁻¹) (-((M σ)⁻¹ * M' * (M σ)⁻¹)) σ := by
  obtain ⟨u, hu⟩ := hM
  have hcomp := (hasFDerivAt_ringInverse (𝕜 := ℂ) u).comp_hasDerivAt_of_eq σ hMd hu
  have hfun : (Ring.inverse ∘ M) = fun s ↦ (M s)⁻¹ :=
    funext fun s ↦ (Matrix.nonsing_inv_eq_ringInverse (M s)).symm
  have huinv : ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = (M σ)⁻¹ := by
    rw [← Ring.inverse_unit u, hu, ← Matrix.nonsing_inv_eq_ringInverse]
  rw [hfun] at hcomp
  simpa only [huinv, ContinuousLinearMap.mulLeftRight_apply] using! hcomp

private lemma hasDerivAt_inv_recover {n : Type*} [Fintype n] [DecidableEq n]
    {M : ℂ → Matrix n n ℂ} {σ : ℂ} (hM : IsUnit (M σ))
    (hMinv : AnalyticAt ℂ (fun s ↦ (M s)⁻¹) σ) :
    ∃ M' : Matrix n n ℂ, HasDerivAt M M' σ ∧
      HasDerivAt (fun s ↦ (M s)⁻¹) (-((M σ)⁻¹ * M' * (M σ)⁻¹)) σ := by
  by_cases hn : IsEmpty n
  · refine ⟨0, ?_, ?_⟩
    · have hsub : M = fun _ ↦ M σ := funext fun _ ↦ Subsingleton.elim _ _
      rw [hsub]; exact hasDerivAt_const σ _
    · have hsub : (fun s ↦ (M s)⁻¹) = fun _ ↦ 0 := funext fun _ ↦ Subsingleton.elim _ _
      rw [hsub, show -((M σ)⁻¹ * (0 : Matrix n n ℂ) * (M σ)⁻¹) = 0 by simp]
      exact hasDerivAt_const σ _
  · have hnonempty : Nonempty n := not_isEmpty_iff.1 hn
    let R : ℂ → Matrix n n ℂ := fun s ↦ (M s)⁻¹
    have hRu : IsUnit (R σ) := isUnit_inv_of_isUnit hM
    obtain ⟨uR, huR⟩ := hRu
    have huR_inv : ((uR⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = M σ := by
      have hmul : M σ * R σ = 1 :=
        Matrix.mul_nonsing_inv (M σ) ((isUnit_iff_isUnit_det (M σ)).1 hM)
      calc ((uR⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)
          = (M σ * R σ) * (uR⁻¹ : (Matrix n n ℂ)ˣ) := by rw [hmul, Matrix.one_mul]
        _ = M σ * ((uR : Matrix n n ℂ) * (uR⁻¹ : (Matrix n n ℂ)ˣ)) := by
            rw [huR, Matrix.mul_assoc]
        _ = M σ := by rw [Units.mul_inv, Matrix.mul_one]
    have hR_deriv : HasDerivAt R (deriv R σ) σ := hMinv.differentiableAt.hasDerivAt
    have hRingInv : HasDerivAt (fun s ↦ Ring.inverse (R s))
        (-(M σ * deriv R σ * M σ)) σ := by
      have hcomp := (hasFDerivAt_ringInverse (𝕜 := ℂ) uR).comp_hasDerivAt_of_eq σ hR_deriv huR
      simpa only [huR_inv, ContinuousLinearMap.mulLeftRight_apply] using! hcomp
    have hev_unit : ∀ᶠ s in nhds σ, IsUnit (R s) :=
      hMinv.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds ⟨uR, huR⟩)
    have hev_eq : M =ᶠ[nhds σ] fun s ↦ Ring.inverse (R s) := by
      filter_upwards [hev_unit] with s hs
      have hdet : IsUnit (M s).det := by
        by_contra hnot
        have hzero : R s = 0 := Matrix.nonsing_inv_apply_not_isUnit (M s) hnot
        rw [hzero] at hs
        obtain ⟨v, hv⟩ := hs.exists_right_inv
        obtain ⟨i₀⟩ := hnonempty
        have h01 := congrFun (congrFun hv i₀) i₀
        simp at h01
      have hmul : M s * R s = 1 := Matrix.mul_nonsing_inv (M s) hdet
      calc M s
          = M s * (R s * Ring.inverse (R s)) := by
            rw [Ring.mul_inverse_cancel _ hs, Matrix.mul_one]
        _ = (M s * R s) * Ring.inverse (R s) := (Matrix.mul_assoc _ _ _).symm
        _ = Ring.inverse (R s) := by rw [hmul, Matrix.one_mul]
    have hM_deriv : HasDerivAt M (-(M σ * deriv R σ * M σ)) σ :=
      hRingInv.congr_of_eventuallyEq hev_eq
    refine ⟨-(M σ * deriv R σ * M σ), hM_deriv, ?_⟩
    have hcancel : -((M σ)⁻¹ * -(M σ * deriv R σ * M σ) * (M σ)⁻¹) = deriv R σ := by
      calc -((M σ)⁻¹ * -(M σ * deriv R σ * M σ) * (M σ)⁻¹)
          = (M σ)⁻¹ * (M σ * (deriv R σ * (M σ * (M σ)⁻¹))) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
        _ = deriv R σ := by
            rw [Matrix.mul_nonsing_inv (M σ) ((isUnit_iff_isUnit_det (M σ)).1 hM),
              Matrix.mul_one, inv_mul_cancel_left' hM]
    rwa [hcancel]

/-- **Complex analyticity of structured transfer functions**: if `K(σ)` is invertible and
`K⁻¹`, `B`, `C` are analytic at `σ`, then `H(s) = C(s) K(s)⁻¹ B(s)` is analytic at `σ`. -/
theorem structuredTransfer_analyticAt {n m p : Type*}
    [Fintype n] [Fintype m] [Fintype p] [DecidableEq n] [DecidableEq m]
    {K : ℂ → Matrix n n ℂ} {B : ℂ → Matrix n m ℂ} {C : ℂ → Matrix p n ℂ} {σ : ℂ}
    (_hK : IsUnit (K σ)) (hKinv : AnalyticAt ℂ (fun s ↦ (K s)⁻¹) σ)
    (hB : AnalyticAt ℂ B σ) (hC : AnalyticAt ℂ C σ) :
    AnalyticAt ℂ (structuredTransfer K B C) σ := by
  have hfun : structuredTransfer K B C = fun s ↦ (C s * (K s)⁻¹) * B s :=
    funext fun s ↦ structuredTransfer_def K B C s
  rw [hfun]
  exact analyticAt_matrix_mul (analyticAt_matrix_mul hC hKinv) hB

/-- **Derivative formula for structured transfer functions (explicit `HasDerivAt K`)**:
given `IsUnit (K σ)` and derivatives `K'`, `B'`, `C'` at `σ`, `H(s) = C(s) K(s)⁻¹ B(s)` has
derivative `C' K(σ)⁻¹ B(σ) - C(σ) K(σ)⁻¹ K' K(σ)⁻¹ B(σ) + C(σ) K(σ)⁻¹ B'` at `σ`. -/
theorem hasDerivAt_structuredTransfer_of_hasDerivAt {n m p : Type*}
    [Fintype n] [DecidableEq n] [Finite m] [Finite p]
    {K : ℂ → Matrix n n ℂ} {B : ℂ → Matrix n m ℂ} {C : ℂ → Matrix p n ℂ}
    {K' : Matrix n n ℂ} {B' : Matrix n m ℂ} {C' : Matrix p n ℂ} {σ : ℂ}
    (hK : IsUnit (K σ)) (hKd : HasDerivAt K K' σ)
    (hB : HasDerivAt B B' σ) (hC : HasDerivAt C C' σ) :
    HasDerivAt (structuredTransfer K B C)
      (C' * (K σ)⁻¹ * B σ - C σ * (K σ)⁻¹ * K' * (K σ)⁻¹ * B σ + C σ * (K σ)⁻¹ * B') σ := by
  have hKinvd := hasDerivAt_inv_of_hasDerivAt hK hKd
  have hCKd := hasDerivAt_matrix_mul' hC hKinvd
  have hCKBd := hasDerivAt_matrix_mul' hCKd hB
  have hfun : (fun s ↦ C s * (K s)⁻¹ * B s) = structuredTransfer K B C :=
    funext fun s ↦ (structuredTransfer_def K B C s).symm
  have hder :
      (C σ * (K σ)⁻¹) * B' +
        (C σ * -((K σ)⁻¹ * K' * (K σ)⁻¹) + C' * (K σ)⁻¹) * B σ =
      C' * (K σ)⁻¹ * B σ - C σ * (K σ)⁻¹ * K' * (K σ)⁻¹ * B σ + C σ * (K σ)⁻¹ * B' := by
    simp only [Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    abel
  rw [hfun, hder] at hCKBd
  exact hCKBd

/-- **Derivative formula for structured transfer functions**: under `IsUnit (K σ)`,
`AnalyticAt ℂ (fun s ↦ (K s)⁻¹) σ`, `HasDerivAt B B' σ`, and `HasDerivAt C C' σ`, there exists
`K'` with `HasDerivAt K K' σ` and `HasDerivAt (structuredTransfer K B C)
(C' * (K σ)⁻¹ * B σ - C σ * (K σ)⁻¹ * K' * (K σ)⁻¹ * B σ + C σ * (K σ)⁻¹ * B') σ`. -/
theorem hasDerivAt_structuredTransfer {n m p : Type*}
    [Fintype n] [DecidableEq n] [Finite m] [Finite p]
    {K : ℂ → Matrix n n ℂ} {B : ℂ → Matrix n m ℂ} {C : ℂ → Matrix p n ℂ}
    {B' : Matrix n m ℂ} {C' : Matrix p n ℂ} {σ : ℂ}
    (hK : IsUnit (K σ)) (hKinv : AnalyticAt ℂ (fun s ↦ (K s)⁻¹) σ)
    (hB : HasDerivAt B B' σ) (hC : HasDerivAt C C' σ) :
    ∃ K' : Matrix n n ℂ, HasDerivAt K K' σ ∧
      HasDerivAt (structuredTransfer K B C)
        (C' * (K σ)⁻¹ * B σ - C σ * (K σ)⁻¹ * K' * (K σ)⁻¹ * B σ +
          C σ * (K σ)⁻¹ * B') σ := by
  obtain ⟨K', hKd, _⟩ := hasDerivAt_inv_recover hK hKinv
  exact ⟨K', hKd, hasDerivAt_structuredTransfer_of_hasDerivAt hK hKd hB hC⟩

private lemma hasDerivAt_full_and_projected {n m p r : Type*}
    [Fintype n] [Fintype m] [Fintype p] [Fintype r]
    [DecidableEq n] [DecidableEq m] [DecidableEq r]
    {K : ℂ → Matrix n n ℂ} {B : ℂ → Matrix n m ℂ} {C : ℂ → Matrix p n ℂ}
    {V W : Matrix n r ℂ} {σ : ℂ}
    (hK : IsUnit (K σ)) (hKr : IsUnit (projectedK K V W σ))
    (hKinv : AnalyticAt ℂ (fun s ↦ (K s)⁻¹) σ)
    (hKrinv : AnalyticAt ℂ (fun s ↦ (projectedK K V W s)⁻¹) σ)
    (hB : AnalyticAt ℂ B σ) (hC : AnalyticAt ℂ C σ) :
    ∃ K' : Matrix n n ℂ,
      HasDerivAt (structuredTransfer K B C)
        (deriv C σ * (K σ)⁻¹ * B σ - C σ * (K σ)⁻¹ * K' * (K σ)⁻¹ * B σ +
          C σ * (K σ)⁻¹ * deriv B σ) σ ∧
      HasDerivAt
        (structuredTransfer (projectedK K V W) (projectedB B W) (projectedC C V))
        (projectedC (fun _ ↦ deriv C σ) V σ * (projectedK K V W σ)⁻¹ * projectedB B W σ -
          projectedC C V σ * (projectedK K V W σ)⁻¹ * projectedK (fun _ ↦ K') V W σ *
            (projectedK K V W σ)⁻¹ * projectedB B W σ +
          projectedC C V σ * (projectedK K V W σ)⁻¹ *
            projectedB (fun _ ↦ deriv B σ) W σ) σ := by
  have hBd : HasDerivAt B (deriv B σ) σ := hB.differentiableAt.hasDerivAt
  have hCd : HasDerivAt C (deriv C σ) σ := hC.differentiableAt.hasDerivAt
  obtain ⟨K', hKd, hH⟩ := hasDerivAt_structuredTransfer hK hKinv hBd hCd
  have hKproj_from_K : HasDerivAt (projectedK K V W) (projectedK (fun _ ↦ K') V W σ) σ := by
    have hcomp := (projKCLM V W).hasFDerivAt.comp_hasDerivAt σ hKd
    have hfun : (projKCLM V W ∘ K) = projectedK K V W := by
      funext s; simp [projKCLM, mulCLM, projectedK_def]
    have hder : projKCLM V W K' = projectedK (fun _ ↦ K') V W σ := by
      simp [projKCLM, mulCLM, projectedK_def]
    rwa [hfun, hder] at hcomp
  have hBproj : HasDerivAt (projectedB B W) (projectedB (fun _ ↦ deriv B σ) W σ) σ := by
    have hcomp := (projBCLM (m := m) W).hasFDerivAt.comp_hasDerivAt σ hBd
    have hfun : (projBCLM (m := m) W ∘ B) = projectedB B W := by
      funext s; simp [projBCLM, mulCLM, projectedB_def]
    have hder : projBCLM (m := m) W (deriv B σ) = projectedB (fun _ ↦ deriv B σ) W σ := by
      simp [projBCLM, mulCLM, projectedB_def]
    rwa [hfun, hder] at hcomp
  have hCproj : HasDerivAt (projectedC C V) (projectedC (fun _ ↦ deriv C σ) V σ) σ := by
    have hcomp := (projCCLM (p := p) V).hasFDerivAt.comp_hasDerivAt σ hCd
    have hfun : (projCCLM (p := p) V ∘ C) = projectedC C V := by
      funext s; simp [projCCLM, mulCLM, projectedC_def]
    have hder : projCCLM (p := p) V (deriv C σ) = projectedC (fun _ ↦ deriv C σ) V σ := by
      simp [projCCLM, mulCLM, projectedC_def]
    rwa [hfun, hder] at hcomp
  obtain ⟨Kr', hKrd, hHhat⟩ := hasDerivAt_structuredTransfer hKr hKrinv hBproj hCproj
  have hKr_eq : Kr' = projectedK (fun _ ↦ K') V W σ := hKrd.unique hKproj_from_K
  rw [hKr_eq] at hHhat
  exact ⟨K', hH, hHhat⟩

/-- **Proposition 1(c) (Hermite interpolation)**: if `K(σ)` and `Wᴴ K(σ) V` are invertible,
`K⁻¹`, `K_hat⁻¹`, `B`, `C` are analytic at `σ`, and both resolvent range inclusions hold
(`range (K(σ)⁻¹ B(σ)) ⊆ range V` and `range (K(σ)⁻ᴴ C(σ)ᴴ) ⊆ range W`), then both the transfer
functions and their complex derivatives match at `σ`. -/
theorem structuredTransfer_hermite_interp_of_ranges {n m p r : Type*}
    [Fintype n] [Fintype m] [Fintype p] [Fintype r]
    [DecidableEq n] [DecidableEq m] [DecidableEq r]
    (K : ℂ → Matrix n n ℂ) (B : ℂ → Matrix n m ℂ) (C : ℂ → Matrix p n ℂ)
    (V W : Matrix n r ℂ) (σ : ℂ)
    (hK : IsUnit (K σ)) (hKr : IsUnit (projectedK K V W σ))
    (hKinv : AnalyticAt ℂ (fun s ↦ (K s)⁻¹) σ)
    (hKrinv : AnalyticAt ℂ (fun s ↦ (projectedK K V W s)⁻¹) σ)
    (hB : AnalyticAt ℂ B σ) (hC : AnalyticAt ℂ C σ)
    (hrangeR : LinearMap.range ((K σ)⁻¹ * B σ).mulVecLin ≤ LinearMap.range V.mulVecLin)
    (hrangeL : LinearMap.range (((K σ)⁻¹)ᴴ * (C σ)ᴴ).mulVecLin ≤ LinearMap.range W.mulVecLin) :
    structuredTransfer K B C σ =
      structuredTransfer (projectedK K V W) (projectedB B W) (projectedC C V) σ ∧
    deriv (structuredTransfer K B C) σ =
      deriv (structuredTransfer (projectedK K V W) (projectedB B W) (projectedC C V)) σ := by
  refine ⟨structuredTransfer_eq_projected_right K B C V W σ hK hKr hrangeR, ?_⟩
  obtain ⟨K', hH, hHhat⟩ := hasDerivAt_full_and_projected hK hKr hKinv hKrinv hB hC
  rw [hH.deriv, hHhat.deriv]
  exact deriv_terms_structuredTransfer_eq_projected K (fun _ ↦ K') B (fun _ ↦ deriv B σ)
    C (fun _ ↦ deriv C σ) V W σ hK hKr hrangeR hrangeL

/-- **Bitangential Hermite derivative interpolation**: if `K(σ)` and `Wᴴ K(σ) V` are
invertible, `K⁻¹`, `K_hat⁻¹`, `B`, `C` are analytic at `σ`, and the tangential resolvent
conditions `K(σ)⁻¹ (B(σ) b) ∈ range V` and `K(σ)⁻ᴴ (C(σ)ᴴ c) ∈ range W` hold, then
`cᴴ H'(σ) b = cᴴ H_hat'(σ) b`. -/
theorem dotProduct_deriv_structuredTransfer_mulVec_eq_projected {n m p r : Type*}
    [Fintype n] [Fintype m] [Fintype p] [Fintype r]
    [DecidableEq n] [DecidableEq m] [DecidableEq r]
    (K : ℂ → Matrix n n ℂ) (B : ℂ → Matrix n m ℂ) (C : ℂ → Matrix p n ℂ)
    (V W : Matrix n r ℂ) (σ : ℂ) (b : m → ℂ) (c : p → ℂ)
    (hK : IsUnit (K σ)) (hKr : IsUnit (projectedK K V W σ))
    (hKinv : AnalyticAt ℂ (fun s ↦ (K s)⁻¹) σ)
    (hKrinv : AnalyticAt ℂ (fun s ↦ (projectedK K V W s)⁻¹) σ)
    (hB : AnalyticAt ℂ B σ) (hC : AnalyticAt ℂ C σ)
    (hrangeR : (K σ)⁻¹ *ᵥ (B σ *ᵥ b) ∈ LinearMap.range V.mulVecLin)
    (hrangeL : ((K σ)⁻¹)ᴴ *ᵥ ((C σ)ᴴ *ᵥ c) ∈ LinearMap.range W.mulVecLin) :
    star c ⬝ᵥ (deriv (structuredTransfer K B C) σ *ᵥ b) =
      star c ⬝ᵥ
        (deriv (structuredTransfer (projectedK K V W) (projectedB B W) (projectedC C V)) σ *ᵥ
          b) := by
  obtain ⟨K', hH, hHhat⟩ := hasDerivAt_full_and_projected hK hKr hKinv hKrinv hB hC
  rw [hH.deriv, hHhat.deriv]
  exact dotProduct_deriv_terms_structuredTransfer_mulVec_eq_projected K (fun _ ↦ K')
    B (fun _ ↦ deriv B σ) C (fun _ ↦ deriv C σ) V W σ b c hK hKr hrangeR hrangeL

end ComplexProp1

/-! ### 4. Concrete `Fin 2` Positive and Negative Sharpness Witnesses -/

section Witnesses

private lemma isUnit_diagonal_fin_two_c {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsUnit (diagonal ![a, b]) := by
  rw [isUnit_iff_isUnit_det, det_diagonal, Fin.prod_univ_two]
  exact (mul_ne_zero ha hb).isUnit

private lemma inv_diagonal_fin_two_c {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (diagonal ![a, b])⁻¹ = diagonal ![a⁻¹, b⁻¹] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, ha, hb]

/-- **Positive `Fin 2` witness** (reduced order `Fin 1`): for the quadratic non-first-order
structured system `K(s) = s ^ 2 • diag(2, 1) + diag(1, 4)`, `B(s) = (s + 1) e₀`,
`C(s) = (s + 1) [3, 5]` with oblique projection bases `V = e₀`, `W = [1, 1]ᵀ`, and `σ = 1`:
1. `K` is genuinely nonlinear (`K 2 - K 1 ≠ K 1 - K 0`).
2. `K(σ)`, `K_hat(σ)` are units and `K⁻¹`, `K_hat⁻¹` are complex analytic at `σ`.
3. Both `H(σ) = H_hat(σ)` and `H'(σ) = H_hat'(σ)` hold via
   `structuredTransfer_hermite_interp_of_ranges`.
4. Non-degeneracy: `H(σ) ≠ 0` and `H'(σ) ≠ 0`. -/
theorem structuredProjection_witness_fin_two :
    let K : ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun s ↦ s ^ 2 • diagonal ![2, 1] + diagonal ![1, 4]
    let B : ℂ → Matrix (Fin 2) (Fin 1) ℂ :=
      fun s ↦ (s + 1) • Matrix.of fun i _ ↦ if i = 0 then (1 : ℂ) else 0
    let C : ℂ → Matrix (Fin 1) (Fin 2) ℂ :=
      fun s ↦ (s + 1) • Matrix.of fun _ j ↦ if j = 0 then (3 : ℂ) else 5
    let V : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let W : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
    let σ : ℂ := 1
    K 2 - K 1 ≠ K 1 - K 0 ∧
      IsUnit (K σ) ∧ IsUnit (projectedK K V W σ) ∧
      AnalyticAt ℂ (fun s ↦ (K s)⁻¹) σ ∧
      AnalyticAt ℂ (fun s ↦ (projectedK K V W s)⁻¹) σ ∧
      structuredTransfer K B C σ =
        structuredTransfer (projectedK K V W) (projectedB B W) (projectedC C V) σ ∧
      deriv (structuredTransfer K B C) σ =
        deriv (structuredTransfer (projectedK K V W) (projectedB B W) (projectedC C V)) σ ∧
      structuredTransfer K B C σ ≠ 0 ∧
      deriv (structuredTransfer K B C) σ ≠ 0 := by
  intro K B C V W σ
  have hnonlin : K 2 - K 1 ≠ K 1 - K 0 := by
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    simp [K] at h00
    norm_num at h00
  have hK1_eq : K σ = diagonal ![(3 : ℂ), 5] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [K, σ] <;> norm_num
  have hK : IsUnit (K σ) := by
    rw [hK1_eq]; exact isUnit_diagonal_fin_two_c (by norm_num) (by norm_num)
  have hKinv_val : (K σ)⁻¹ = diagonal ![(3 : ℂ)⁻¹, 5⁻¹] := by
    rw [hK1_eq]; exact inv_diagonal_fin_two_c (by norm_num) (by norm_num)
  have hKr_eq : projectedK K V W =
      fun s ↦ (2 * s ^ 2 + 1) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    funext s; ext i j; fin_cases i; fin_cases j
    simp [K, V, W, Matrix.mul_apply]
    ring
  have hKr : IsUnit (projectedK K V W σ) := by
    rw [hKr_eq, isUnit_iff_isUnit_det]
    simp [σ]
    norm_num
  have hKa : AnalyticAt ℂ K σ :=
    ((analyticAt_id.pow 2).smul analyticAt_const).add analyticAt_const
  have hKra : AnalyticAt ℂ (projectedK K V W) σ := by
    rw [hKr_eq]
    exact (((analyticAt_const.mul (analyticAt_id.pow 2)).add analyticAt_const).smul
      analyticAt_const)
  have hKinv : AnalyticAt ℂ (fun s ↦ (K s)⁻¹) σ := analyticAt_matrix_inv hK hKa
  have hKrinv : AnalyticAt ℂ (fun s ↦ (projectedK K V W s)⁻¹) σ :=
    analyticAt_matrix_inv hKr hKra
  have hBa : AnalyticAt ℂ B σ := (analyticAt_id.add analyticAt_const).smul analyticAt_const
  have hCa : AnalyticAt ℂ C σ := (analyticAt_id.add analyticAt_const).smul analyticAt_const
  have hrangeR : LinearMap.range ((K σ)⁻¹ * B σ).mulVecLin ≤ LinearMap.range V.mulVecLin := by
    rintro _ ⟨u, rfl⟩
    refine ⟨![2 * (3 : ℂ)⁻¹ * u 0], ?_⟩
    rw [hKinv_val]
    ext i; fin_cases i <;> simp [B, V, σ, mulVec, dotProduct]; ring
  have hrangeL :
      LinearMap.range (((K σ)⁻¹)ᴴ * (C σ)ᴴ).mulVecLin ≤ LinearMap.range W.mulVecLin := by
    rintro _ ⟨u, rfl⟩
    refine ⟨![2 * u 0], ?_⟩
    rw [hKinv_val]
    ext i; fin_cases i <;>
      simp [C, W, σ, mulVec, dotProduct, Complex.conj_ofNat] <;> ring
  obtain ⟨hval, hderiv⟩ :=
    structuredTransfer_hermite_interp_of_ranges K B C V W σ hK hKr hKinv hKrinv hBa hCa
      hrangeR hrangeL
  have hval_ne : structuredTransfer K B C σ ≠ 0 := by
    intro hzero
    have h00 := congrFun (congrFun hzero 0) 0
    rw [structuredTransfer_def, hKinv_val] at h00
    simp [B, C, σ, Matrix.mul_apply] at h00
  have hKd : HasDerivAt K ((2 : ℂ) • diagonal ![(2 : ℂ), 1]) σ := by
    have hpow : HasDerivAt (fun s : ℂ ↦ s ^ 2) (2 : ℂ) σ := by
      simpa [σ] using hasDerivAt_pow 2 σ
    simpa [K] using (hpow.smul_const (diagonal ![(2 : ℂ), 1])).add_const
      (diagonal ![(1 : ℂ), 4])
  let B₀ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℂ) else 0
  let C₀ : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ j ↦ if j = 0 then (3 : ℂ) else 5
  have hBd : HasDerivAt B B₀ σ := by
    simpa [B, B₀] using (((hasDerivAt_id σ).add_const (1 : ℂ)).smul_const B₀)
  have hCd : HasDerivAt C C₀ σ := by
    simpa [C, C₀] using (((hasDerivAt_id σ).add_const (1 : ℂ)).smul_const C₀)
  have hHderiv := (hasDerivAt_structuredTransfer_of_hasDerivAt hK hKd hBd hCd).deriv
  have hderiv_ne : deriv (structuredTransfer K B C) σ ≠ 0 := by
    intro hzero
    have h00 := congrFun (congrFun (hHderiv.symm.trans hzero) 0) 0
    rw [hKinv_val] at h00
    simp [B, C, B₀, C₀, σ, Matrix.mul_apply, diagonal] at h00
    norm_num at h00
  exact ⟨hnonlin, hK, hKr, hKinv, hKrinv, hval, hderiv, hval_ne, hderiv_ne⟩

/-- **Negative `Fin 2` sharpness witness**: for `K(s) = s ^ 2 • diag(2, 1) + diag(1, 4)`,
`V = W = e₀`, `B = e₁`, `C = e₁ᵀ`, and `σ = 1`, both `K(σ)` and `K_hat(σ)` are units, yet
`K(σ)⁻¹ (B(σ) b) ∉ range V` and both tangential and matrix interpolation fail. -/
theorem not_structuredProjection_witness_fin_two :
    let K : ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun s ↦ s ^ 2 • diagonal ![2, 1] + diagonal ![1, 4]
    let B : ℂ → Matrix (Fin 2) (Fin 1) ℂ :=
      fun _ ↦ Matrix.of fun i _ ↦ if i = 1 then 1 else 0
    let C : ℂ → Matrix (Fin 1) (Fin 2) ℂ :=
      fun _ ↦ Matrix.of fun _ j ↦ if j = 1 then 1 else 0
    let V : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let W : Matrix (Fin 2) (Fin 1) ℂ := V
    let σ : ℂ := 1
    let b : Fin 1 → ℂ := ![1]
    IsUnit (K σ) ∧ IsUnit (projectedK K V W σ) ∧
      (K σ)⁻¹ *ᵥ (B σ *ᵥ b) ∉ LinearMap.range V.mulVecLin ∧
      ¬ LinearMap.range ((K σ)⁻¹ * B σ).mulVecLin ≤ LinearMap.range V.mulVecLin ∧
      structuredTransfer K B C σ *ᵥ b ≠
        structuredTransfer (projectedK K V W) (projectedB B W) (projectedC C V) σ *ᵥ b ∧
      structuredTransfer K B C σ ≠
        structuredTransfer (projectedK K V W) (projectedB B W) (projectedC C V) σ := by
  intro K B C V W σ b
  have hK1_eq : K σ = diagonal ![(3 : ℂ), 5] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [K, σ] <;> norm_num
  have hK : IsUnit (K σ) := by
    rw [hK1_eq]; exact isUnit_diagonal_fin_two_c (by norm_num) (by norm_num)
  have hKinv_val : (K σ)⁻¹ = diagonal ![(3 : ℂ)⁻¹, 5⁻¹] := by
    rw [hK1_eq]; exact inv_diagonal_fin_two_c (by norm_num) (by norm_num)
  have hKr : IsUnit (projectedK K V W σ) := by
    have hEq : projectedK K V W σ = (3 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext i j; fin_cases i; fin_cases j; simp [K, V, W, σ, Matrix.mul_apply]
      norm_num
    rw [hEq, isUnit_iff_isUnit_det]
    simp
  have hnot_mem : (K σ)⁻¹ *ᵥ (B σ *ᵥ b) ∉ LinearMap.range V.mulVecLin := by
    rintro ⟨u, hu⟩
    have h1 := congrFun hu 1
    rw [hKinv_val] at h1
    simp [V, B, b, mulVec, dotProduct] at h1
  have hnot_range :
      ¬ LinearMap.range ((K σ)⁻¹ * B σ).mulVecLin ≤ LinearMap.range V.mulVecLin := by
    intro hle
    apply hnot_mem
    rw [mulVec_mulVec]
    exact hle ⟨b, rfl⟩
  have hWB : projectedB B W σ = 0 := by
    ext i j; fin_cases i; fin_cases j; simp [W, V, B, Matrix.mul_apply]
  have hneq_vec : structuredTransfer K B C σ *ᵥ b ≠
      structuredTransfer (projectedK K V W) (projectedB B W) (projectedC C V) σ *ᵥ b := by
    intro heq
    have h0 := congrFun heq 0
    rw [structuredTransfer_def, structuredTransfer_def, hWB, hKinv_val] at h0
    simp [C, B, b, Matrix.mul_apply, mulVec, dotProduct] at h0
  have hneq_mat : structuredTransfer K B C σ ≠
      structuredTransfer (projectedK K V W) (projectedB B W) (projectedC C V) σ := by
    intro heq
    apply hneq_vec
    rw [heq]
  exact ⟨hK, hKr, hnot_mem, hnot_range, hneq_vec, hneq_mat⟩

end Witnesses

end Papers.arxiv_2305_10806
