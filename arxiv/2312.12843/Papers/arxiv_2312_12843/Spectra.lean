module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishal Sonar, Ravi Srivastava, "On spectrum
   of corona product of duplication signed graph and its application", arXiv:2312.12843,
   https://arxiv.org/abs/2312.12843. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_12843.Basic
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Spectra of the Duplication Add-Vertex Corona Product

Spectral theory of the duplication add-vertex corona product $\Gamma_1 \circledast \Gamma_2$ from
Sonar and Srivastava (`arXiv:2312.12843`, Section 3.2):
- Marking vectors (`markingVec`), diagonal $\varphi$-matrices (`phiMatrix`), and corona cross blocks
  (`coronaCrossCol`).
- Signed $M$-coronals over rational functions (`matrixCoronalAt`, `matrixCoronal`,
  `signedAdjCoronal`, `signedLapCoronal`, `signedSignlessLapCoronal`, and canonical versions),
  adjugate polynomial representations (`coronalNumPoly`), denominator divisibility, and Kronecker
  coronal identities.
- Master Hermitian block-determinant factorization (`det_coronaBlock_eq_prod`).
- $A$-spectra of $\Gamma_1 \circledast \Gamma_2$, specializations to balanced $\Gamma_1$,
  $(r, k)$-co-regular signed graphs, and signed stars `starGraph`, and $A$-cospectrality.
- $L$-spectra and $Q$-spectra of $\Gamma_1 \circledast \Gamma_2$ for regular $\Gamma_1$, together
  with $L$-cospectrality and $Q$-cospectrality.
-/

@[expose] public section

open Finset SimpleGraph
open scoped Kronecker Matrix Polynomial RatFunc

namespace Papers.arxiv_2312_12843

/-! ### 1. Marking Vectors, $\varphi$-Matrices, and Corona Cross Blocks -/

section MarkingVectors
variable {V : Type*}

/-- The vertex-marking vector `μ(Γ) : V → R` of a marking `μ : V → ℤˣ`. -/
def markingVec (μ : V → ℤˣ) (R : Type*) [Ring R] : V → R := fun v ↦ ((μ v : ℤ) : R)
theorem markingVec_def (μ : V → ℤˣ) (R : Type*) [Ring R] :
    markingVec μ R = fun v ↦ ((μ v : ℤ) : R) := rfl
@[simp, grind =] theorem markingVec_apply (μ : V → ℤˣ) (R : Type*) [Ring R] (v : V) :
    markingVec μ R v = ((μ v : ℤ) : R) := rfl
private lemma int_unit_cast_mul_self (u : ℤˣ) (R : Type*) [Ring R] :
    ((u : ℤ) : R) * ((u : ℤ) : R) = 1 := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp
theorem markingVec_mul_self (μ : V → ℤˣ) (R : Type*) [Ring R] (v : V) :
    markingVec μ R v * markingVec μ R v = 1 := int_unit_cast_mul_self (μ v) R
@[simp] theorem dotProduct_markingVec_self [Fintype V] (μ : V → ℤˣ) (R : Type*) [Ring R] :
    markingVec μ R ⬝ᵥ markingVec μ R = (Fintype.card V : R) := by
  simp [dotProduct, int_unit_cast_mul_self]
theorem markingVec_map (μ : V → ℤˣ) {R S : Type*} [Ring R] [Ring S] (f : R →+* S) :
    f ∘ markingVec μ R = markingVec μ S := by ext v; simp
/-- The diagonal matrix `φ(Γ) = diag[μ(Γ)]` over a ring `R`. -/
def phiMatrix [DecidableEq V] (μ : V → ℤˣ) (R : Type*) [Ring R] : Matrix V V R :=
  Matrix.diagonal (markingVec μ R)
theorem phiMatrix_def [DecidableEq V] (μ : V → ℤˣ) (R : Type*) [Ring R] :
    phiMatrix μ R = Matrix.diagonal (markingVec μ R) := rfl
@[simp, grind =] theorem phiMatrix_apply [DecidableEq V] (μ : V → ℤˣ) (R : Type*) [Ring R]
    (u v : V) : phiMatrix μ R u v = if u = v then ((μ u : ℤ) : R) else 0 := by
  simp [phiMatrix_def, Matrix.diagonal_apply]
@[simp] theorem phiMatrix_transpose [DecidableEq V] (μ : V → ℤˣ) (R : Type*) [Ring R] :
    (phiMatrix μ R)ᵀ = phiMatrix μ R := by simp [phiMatrix_def]
@[simp] theorem phiMatrix_mul_self [Fintype V] [DecidableEq V] (μ : V → ℤˣ) (R : Type*) [Ring R] :
    phiMatrix μ R * phiMatrix μ R = 1 := by
  rw [phiMatrix_def, Matrix.diagonal_mul_diagonal]
  ext u v; by_cases huv : u = v <;> simp [huv, Matrix.one_apply, int_unit_cast_mul_self]
theorem phiMatrix_map [DecidableEq V] (μ : V → ℤˣ) {R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) : (phiMatrix μ R).map f = phiMatrix μ S := by
  ext u v; by_cases huv : u = v <;> simp [huv]
/-- Row vector `μ(Γ)^T` indexed by `Unit × V`. -/
def rowVec (μ : V → ℤˣ) (R : Type*) [Ring R] : Matrix Unit V R :=
  Matrix.replicateRow Unit (markingVec μ R)
/-- Column vector `μ(Γ)` indexed by `V × Unit`. -/
def colVec (μ : V → ℤˣ) (R : Type*) [Ring R] : Matrix V Unit R :=
  Matrix.replicateCol Unit (markingVec μ R)
theorem rowVec_def (μ : V → ℤˣ) (R : Type*) [Ring R] :
    rowVec μ R = Matrix.replicateRow Unit (markingVec μ R) := rfl
theorem colVec_def (μ : V → ℤˣ) (R : Type*) [Ring R] :
    colVec μ R = Matrix.replicateCol Unit (markingVec μ R) := rfl
@[simp, grind =] theorem rowVec_apply (μ : V → ℤˣ) (R : Type*) [Ring R] (u : Unit) (v : V) :
    rowVec μ R u v = ((μ v : ℤ) : R) := rfl
@[simp, grind =] theorem colVec_apply (μ : V → ℤˣ) (R : Type*) [Ring R] (v : V) (u : Unit) :
    colVec μ R v u = ((μ v : ℤ) : R) := rfl
@[simp] theorem transpose_rowVec (μ : V → ℤˣ) (R : Type*) [Ring R] :
    (rowVec μ R)ᵀ = colVec μ R := rfl
@[simp] theorem transpose_colVec (μ : V → ℤˣ) (R : Type*) [Ring R] :
    (colVec μ R)ᵀ = rowVec μ R := rfl
/-- The `(V₂ × V₁) × V₁` cross-block `μ(Γ₂) ⊗ φ(Γ₁)` in the corona adjacency matrix. -/
def coronaCrossCol {V₁ V₂ : Type*} [DecidableEq V₁] (μ₁ : V₁ → ℤˣ) (μ₂ : V₂ → ℤˣ)
    (R : Type*) [Ring R] : Matrix (V₂ × V₁) V₁ R :=
  Matrix.of fun p a ↦ if p.2 = a then ((μ₂ p.1 : ℤ) : R) * ((μ₁ a : ℤ) : R) else 0
theorem coronaCrossCol_def {V₁ V₂ : Type*} [DecidableEq V₁] (μ₁ : V₁ → ℤˣ) (μ₂ : V₂ → ℤˣ)
    (R : Type*) [Ring R] : coronaCrossCol μ₁ μ₂ R = Matrix.of fun p a ↦
      if p.2 = a then ((μ₂ p.1 : ℤ) : R) * ((μ₁ a : ℤ) : R) else 0 := rfl
@[simp, grind =] theorem coronaCrossCol_apply {V₁ V₂ : Type*} [DecidableEq V₁]
    (μ₁ : V₁ → ℤˣ) (μ₂ : V₂ → ℤˣ) (R : Type*) [Ring R] (p : V₂ × V₁) (a : V₁) :
    coronaCrossCol μ₁ μ₂ R p a =
      if p.2 = a then ((μ₂ p.1 : ℤ) : R) * ((μ₁ a : ℤ) : R) else 0 := rfl
theorem coronaCrossCol_eq_reindex {V₁ V₂ : Type*} [DecidableEq V₁] (μ₁ : V₁ → ℤˣ)
    (μ₂ : V₂ → ℤˣ) (R : Type*) [Ring R] : coronaCrossCol μ₁ μ₂ R =
      Matrix.reindex (Equiv.refl _) (Equiv.punitProd V₁) (colVec μ₂ R ⊗ₖ phiMatrix μ₁ R) := by
  ext ⟨j, i⟩ a; by_cases hia : i = a <;> simp [hia]
theorem transpose_coronaCrossCol_eq_reindex {V₁ V₂ : Type*} [DecidableEq V₁] (μ₁ : V₁ → ℤˣ)
    (μ₂ : V₂ → ℤˣ) (R : Type*) [Ring R] : (coronaCrossCol μ₁ μ₂ R)ᵀ =
      Matrix.reindex (Equiv.punitProd V₁) (Equiv.refl _) (rowVec μ₂ R ⊗ₖ phiMatrix μ₁ R) := by
  ext a ⟨j, i⟩; by_cases hai : a = i <;> simp [hai, eq_comm]
theorem coronaCrossCol_map {V₁ V₂ : Type*} [DecidableEq V₁] (μ₁ : V₁ → ℤˣ) (μ₂ : V₂ → ℤˣ)
    {R S : Type*} [Ring R] [Ring S] (f : R →+* S) :
    (coronaCrossCol μ₁ μ₂ R).map f = coronaCrossCol μ₁ μ₂ S := by
  ext ⟨j, i⟩ a; by_cases hia : i = a <;> simp [hia]

end MarkingVectors

/-! ### 2. Signed $M$-Coronal, Adjugate Polynomial Form, and Kronecker Identities -/

/-- The numerator polynomial `vᵀ adj(X I - M) v` of the `M`-coronal. -/
noncomputable def coronalNumPoly {K V : Type*} [CommRing K] [Fintype V] [DecidableEq V]
    (M : Matrix V V K) (v : V → K) : K[X] :=
  (fun i ↦ Polynomial.C (v i)) ⬝ᵥ (M.charmatrix.adjugate *ᵥ fun i ↦ Polynomial.C (v i))
theorem coronalNumPoly_def {K V : Type*} [CommRing K] [Fintype V] [DecidableEq V]
    (M : Matrix V V K) (v : V → K) : coronalNumPoly M v =
      (fun i ↦ Polynomial.C (v i)) ⬝ᵥ (M.charmatrix.adjugate *ᵥ fun i ↦ Polynomial.C (v i)) := rfl

section Coronal
variable {K V : Type*} [Field K] [Fintype V] [DecidableEq V]

private lemma map_charmatrix_comp_X_sub_C (M : Matrix V V K) (c : K) :
    M.charmatrix.map (Polynomial.compRingHom (Polynomial.X - Polynomial.C c)) =
      (Polynomial.X - Polynomial.C c) • (1 : Matrix V V K[X]) - M.map Polynomial.C := by
  ext i j; by_cases hij : i = j <;> simp [hij, Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne]
omit [Fintype V] in
private lemma map_sub_C_ratFunc (M : Matrix V V K) (c : K) :
    ((Polynomial.X - Polynomial.C c) • (1 : Matrix V V K[X]) - M.map Polynomial.C).map
        (algebraMap K[X] K⟮X⟯) =
      (RatFunc.X - RatFunc.C c) • (1 : Matrix V V K⟮X⟯) - M.map RatFunc.C := by
  ext i j; by_cases hij : i = j <;> simp [hij]
/-- Determinant of `(RatFunc.X - RatFunc.C c) • 1 - M.map RatFunc.C` in `K⟮X⟯`. -/
theorem det_sub_map_C_eq_charpoly_comp (M : Matrix V V K) (c : K) :
    ((RatFunc.X - RatFunc.C c) • (1 : Matrix V V K⟮X⟯) - M.map RatFunc.C).det =
      algebraMap K[X] K⟮X⟯ (M.charpoly.comp (Polynomial.X - Polynomial.C c)) := by
  rw [← map_sub_C_ratFunc, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    ← map_charmatrix_comp_X_sub_C, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    ← Matrix.charpoly]; rfl
/-- Over `K⟮X⟯`, `z • 1 - M.map RatFunc.C` at `z = X - C c` has invertible determinant. -/
theorem isUnit_det_sub_map_C (M : Matrix V V K) {z : K⟮X⟯} (c : K)
    (hz : z = RatFunc.X - RatFunc.C c) :
    IsUnit ((z • (1 : Matrix V V K⟮X⟯) - M.map RatFunc.C).det) := by
  subst hz; rw [det_sub_map_C_eq_charpoly_comp]
  have hdeg : (Polynomial.X - Polynomial.C c).natDegree ≠ 0 := by
    rw [Polynomial.natDegree_X_sub_C]; exact one_ne_zero
  exact (RatFunc.algebraMap_ne_zero
    ((Matrix.charpoly_monic M).comp (Polynomial.monic_X_sub_C c) hdeg).ne_zero).isUnit
/-- Invertibility of `z • 1 - M.map RatFunc.C` over `K⟮X⟯` when `z = X - C c`. -/
theorem isUnit_sub_map_C (M : Matrix V V K) {z : K⟮X⟯} (c : K)
    (hz : z = RatFunc.X - RatFunc.C c) : IsUnit (z • (1 : Matrix V V K⟮X⟯) - M.map RatFunc.C) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_sub_map_C M c hz)
/-- The shifted `M`-coronal `vᵀ (z I - M)⁻¹ v` evaluated at `z : K⟮X⟯`. -/
noncomputable def matrixCoronalAt (M : Matrix V V K) (v : V → K) (z : K⟮X⟯) : K⟮X⟯ :=
  (fun i ↦ RatFunc.C (v i)) ⬝ᵥ
    ((z • (1 : Matrix V V K⟮X⟯) - M.map RatFunc.C)⁻¹ *ᵥ fun i ↦ RatFunc.C (v i))
theorem matrixCoronalAt_def (M : Matrix V V K) (v : V → K) (z : K⟮X⟯) :
    matrixCoronalAt M v z = (fun i ↦ RatFunc.C (v i)) ⬝ᵥ
      ((z • (1 : Matrix V V K⟮X⟯) - M.map RatFunc.C)⁻¹ *ᵥ fun i ↦ RatFunc.C (v i)) := rfl
/-- The `M`-coronal `χ_M(X) = vᵀ (X I - M)⁻¹ v` over `K⟮X⟯`. -/
noncomputable def matrixCoronal (M : Matrix V V K) (v : V → K) : K⟮X⟯ :=
  matrixCoronalAt M v RatFunc.X
theorem matrixCoronal_def (M : Matrix V V K) (v : V → K) :
    matrixCoronal M v = matrixCoronalAt M v RatFunc.X := rfl
/-- Shifted adjugate ratio formula for `matrixCoronalAt` at `z = RatFunc.X - RatFunc.C c`. -/
theorem matrixCoronalAt_eq_div_charpoly_comp (M : Matrix V V K) (v : V → K) (c : K) :
    matrixCoronalAt M v (RatFunc.X - RatFunc.C c) =
      algebraMap K[X] K⟮X⟯ ((coronalNumPoly M v).comp (Polynomial.X - Polynomial.C c)) /
        algebraMap K[X] K⟮X⟯ (M.charpoly.comp (Polynomial.X - Polynomial.C c)) := by
  let A : Matrix V V K⟮X⟯ := (RatFunc.X - RatFunc.C c) • 1 - M.map RatFunc.C
  let w : V → K⟮X⟯ := fun i ↦ RatFunc.C (v i)
  let f := Polynomial.compRingHom (Polynomial.X - Polynomial.C c)
  have hadj₁ : (M.charmatrix.map f).adjugate = M.charmatrix.adjugate.map f :=
    (RingHom.map_adjugate f M.charmatrix).symm
  have hadj₂ : A.adjugate = (M.charmatrix.map f).adjugate.map (algebraMap K[X] K⟮X⟯) := by
    rw [show A = (M.charmatrix.map f).map (algebraMap K[X] K⟮X⟯) by
      rw [map_charmatrix_comp_X_sub_C, map_sub_C_ratFunc]]
    exact (RingHom.map_adjugate (algebraMap K[X] K⟮X⟯) (M.charmatrix.map f)).symm
  change w ⬝ᵥ (A⁻¹ *ᵥ w) = _; rw [Matrix.inv_def, congrFun Ring.inverse_eq_inv' A.det,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, inv_mul_eq_div,
    show w ⬝ᵥ (A.adjugate *ᵥ w) =
        algebraMap K[X] K⟮X⟯ ((coronalNumPoly M v).comp (Polynomial.X - Polynomial.C c)) by
      change _ = algebraMap K[X] K⟮X⟯ (f (coronalNumPoly M v))
      simp only [coronalNumPoly_def, dotProduct, Matrix.mulVec, map_sum, map_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [w, f, Polynomial.coe_compRingHom_apply, Polynomial.C_comp, RatFunc.algebraMap_C]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hadj₂, Matrix.map_apply, hadj₁, Matrix.map_apply, Polynomial.coe_compRingHom_apply],
    det_sub_map_C_eq_charpoly_comp]
/-- Adjugate polynomial ratio formula for `matrixCoronal`. -/
theorem matrixCoronal_eq_coronalNumPoly_div_charpoly (M : Matrix V V K) (v : V → K) :
    matrixCoronal M v =
      algebraMap K[X] K⟮X⟯ (coronalNumPoly M v) / algebraMap K[X] K⟮X⟯ M.charpoly := by
  simpa [matrixCoronal_def] using matrixCoronalAt_eq_div_charpoly_comp M v 0
/-- The denominator of `matrixCoronalAt M v (X - C c)` divides `M.charpoly.comp (X - C c)`. -/
theorem denom_matrixCoronalAt_dvd_charpoly_comp (M : Matrix V V K) (v : V → K) (c : K) :
    RatFunc.denom (matrixCoronalAt M v (RatFunc.X - RatFunc.C c)) ∣
      M.charpoly.comp (Polynomial.X - Polynomial.C c) := by
  rw [matrixCoronalAt_eq_div_charpoly_comp]; exact RatFunc.denom_div_dvd _ _
/-- The denominator of `matrixCoronal M v` divides `M.charpoly`. -/
theorem denom_matrixCoronal_dvd_charpoly (M : Matrix V V K) (v : V → K) :
    RatFunc.denom (matrixCoronal M v) ∣ M.charpoly := by
  simpa [matrixCoronal_def] using denom_matrixCoronalAt_dvd_charpoly_comp M v 0
theorem matrixCoronalAt_eq_of_matrixCoronal_eq {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {M₁ : Matrix V₁ V₁ K} {M₂ : Matrix V₂ V₂ K}
    {v₁ : V₁ → K} {v₂ : V₂ → K} (h : matrixCoronal M₁ v₁ = matrixCoronal M₂ v₂) (c : K) :
    matrixCoronalAt M₁ v₁ (RatFunc.X - RatFunc.C c) =
      matrixCoronalAt M₂ v₂ (RatFunc.X - RatFunc.C c) := by
  rw [matrixCoronal_eq_coronalNumPoly_div_charpoly, matrixCoronal_eq_coronalNumPoly_div_charpoly,
    div_eq_div_iff (RatFunc.algebraMap_ne_zero (Matrix.charpoly_monic M₁).ne_zero)
      (RatFunc.algebraMap_ne_zero (Matrix.charpoly_monic M₂).ne_zero), ← map_mul, ← map_mul] at h
  have hpoly := congrArg (·.comp (Polynomial.X - Polynomial.C c)) (RatFunc.algebraMap_injective K h)
  rw [Polynomial.mul_comp, Polynomial.mul_comp] at hpoly
  have hdeg : (Polynomial.X - Polynomial.C c).natDegree ≠ 0 := by
    rw [Polynomial.natDegree_X_sub_C]; exact one_ne_zero
  rw [matrixCoronalAt_eq_div_charpoly_comp, matrixCoronalAt_eq_div_charpoly_comp,
    div_eq_div_iff (RatFunc.algebraMap_ne_zero ((Matrix.charpoly_monic M₁).comp
      (Polynomial.monic_X_sub_C c) hdeg).ne_zero) (RatFunc.algebraMap_ne_zero
      ((Matrix.charpoly_monic M₂).comp (Polynomial.monic_X_sub_C c) hdeg).ne_zero),
    ← map_mul, ← map_mul, hpoly]
/-- Eigenvector coronal formula: if `M *ᵥ v = k • v`, then
`matrixCoronalAt M v z = (v ⬝ᵥ v) / (z - C k)`. -/
theorem matrixCoronalAt_of_mulVec_eq_smul (M : Matrix V V K) {v : V → K} {k : K}
    (hv : M *ᵥ v = k • v) {z : K⟮X⟯} (c : K) (hz : z = RatFunc.X - RatFunc.C c) :
    matrixCoronalAt M v z = RatFunc.C (v ⬝ᵥ v) / (z - RatFunc.C k) := by
  let A : Matrix V V K⟮X⟯ := z • 1 - M.map RatFunc.C; let w : V → K⟮X⟯ := fun i ↦ RatFunc.C (v i)
  have hzk : z - RatFunc.C k ≠ 0 := by
    subst hz; rw [sub_sub, ← map_add, ← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
    exact RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero (c + k))
  have hMw : M.map RatFunc.C *ᵥ w = RatFunc.C k • w := by
    ext i; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, w, ← map_mul, ← map_sum]
    have hi := congrFun hv i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
    rw [hi, Pi.smul_apply, smul_eq_mul, map_mul]
  have hinv : A⁻¹ *ᵥ w = (z - RatFunc.C k)⁻¹ • w := by
    have h1 := congrArg (A⁻¹ *ᵥ ·) (show A *ᵥ w = (z - RatFunc.C k) • w by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hMw, sub_smul])
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A (isUnit_det_sub_map_C M c hz),
      Matrix.one_mulVec, Matrix.mulVec_smul] at h1
    have h2 := congrArg ((z - RatFunc.C k)⁻¹ • ·) h1
    rw [smul_smul, inv_mul_cancel₀ hzk, one_smul] at h2; exact h2.symm
  rw [matrixCoronalAt_def]; change w ⬝ᵥ (A⁻¹ *ᵥ w) = _
  rw [hinv, dotProduct_smul, smul_eq_mul, inv_mul_eq_div]; congr 1; simp [w, dotProduct]
/-- Kronecker coronal identity indexed on `Unit × V₁` and reindexed via `Equiv.punitProd V₁`. -/
theorem kronecker_coronal_identity {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
    [DecidableEq V₂] (M₂ : Matrix V₂ V₂ K) (μ₁ : V₁ → ℤˣ) (μ₂ : V₂ → ℤˣ) (z : K⟮X⟯) :
    Matrix.reindex (Equiv.punitProd V₁) (Equiv.punitProd V₁)
        ((rowVec μ₂ K⟮X⟯ ⊗ₖ phiMatrix μ₁ K⟮X⟯) *
          ((z • (1 : Matrix V₂ V₂ K⟮X⟯) - M₂.map RatFunc.C)⁻¹ ⊗ₖ (1 : Matrix V₁ V₁ K⟮X⟯)) *
          (colVec μ₂ K⟮X⟯ ⊗ₖ phiMatrix μ₁ K⟮X⟯)) =
      matrixCoronalAt M₂ (markingVec μ₂ K) z • (1 : Matrix V₁ V₁ K⟮X⟯) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, phiMatrix_mul_self]
  ext a b
  have hdot : (rowVec μ₂ K⟮X⟯ * (z • 1 - M₂.map RatFunc.C)⁻¹ * colVec μ₂ K⟮X⟯) () () =
      matrixCoronalAt M₂ (markingVec μ₂ K) z := by
    simp only [Matrix.mul_apply, rowVec_apply, colVec_apply, matrixCoronalAt_def, dotProduct,
      Matrix.mulVec, markingVec_apply, map_intCast]
    simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.punitProd_symm_apply,
    Equiv.punitProd_symm_apply, Matrix.kronecker_apply, hdot]
  by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
/-- `V₁`-indexed Kronecker coronal identity for `coronaCrossCol μ₁ μ₂`. -/
theorem coronaCrossCol_mul_inv_kronecker {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
    [DecidableEq V₂] (M₂ : Matrix V₂ V₂ K) (μ₁ : V₁ → ℤˣ) (μ₂ : V₂ → ℤˣ) (z : K⟮X⟯) :
    (coronaCrossCol μ₁ μ₂ K⟮X⟯)ᵀ *
        ((z • (1 : Matrix V₂ V₂ K⟮X⟯) - M₂.map RatFunc.C)⁻¹ ⊗ₖ (1 : Matrix V₁ V₁ K⟮X⟯)) *
        coronaCrossCol μ₁ μ₂ K⟮X⟯ =
      matrixCoronalAt M₂ (markingVec μ₂ K) z • (1 : Matrix V₁ V₁ K⟮X⟯) := by
  rw [transpose_coronaCrossCol_eq_reindex, coronaCrossCol_eq_reindex]
  exact (show Matrix.reindex (Equiv.punitProd V₁) (Equiv.refl (V₂ × V₁))
      (rowVec μ₂ K⟮X⟯ ⊗ₖ phiMatrix μ₁ K⟮X⟯) *
      ((z • 1 - M₂.map RatFunc.C)⁻¹ ⊗ₖ (1 : Matrix V₁ V₁ K⟮X⟯)) *
      Matrix.reindex (Equiv.refl (V₂ × V₁)) (Equiv.punitProd V₁)
        (colVec μ₂ K⟮X⟯ ⊗ₖ phiMatrix μ₁ K⟮X⟯) =
      Matrix.reindex (Equiv.punitProd V₁) (Equiv.punitProd V₁)
        ((rowVec μ₂ K⟮X⟯ ⊗ₖ phiMatrix μ₁ K⟮X⟯) *
          ((z • 1 - M₂.map RatFunc.C)⁻¹ ⊗ₖ (1 : Matrix V₁ V₁ K⟮X⟯)) *
          (colVec μ₂ K⟮X⟯ ⊗ₖ phiMatrix μ₁ K⟮X⟯)) by
    ext a b; simp [Matrix.mul_apply, Matrix.reindex_apply]).trans
      (kronecker_coronal_identity M₂ μ₁ μ₂ z)

end Coronal

section SignedCoronals
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Signed `A`-coronal of `(G, σ, μ)` over `ℝ⟮X⟯`. -/
noncomputable def signedAdjCoronal (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) (μ : V → ℤˣ) : ℝ⟮X⟯ :=
  matrixCoronal (signedAdjMatrix G σ ℝ) (markingVec μ ℝ)
/-- Signed `L`-coronal of `(G, σ, μ)` over `ℝ⟮X⟯`. -/
noncomputable def signedLapCoronal (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) (μ : V → ℤˣ) : ℝ⟮X⟯ :=
  matrixCoronal (signedLapMatrix G σ ℝ) (markingVec μ ℝ)
/-- Signed `Q`-coronal of `(G, σ, μ)` over `ℝ⟮X⟯`. -/
noncomputable def signedSignlessLapCoronal (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) (μ : V → ℤˣ) : ℝ⟮X⟯ :=
  matrixCoronal (signedSignlessLapMatrix G σ ℝ) (markingVec μ ℝ)
/-- Canonical signed `A`-coronal of `(G, σ)` over `ℝ⟮X⟯`. -/
noncomputable def canonicalAdjCoronal (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) : ℝ⟮X⟯ := signedAdjCoronal G σ (canonicalMarking G σ)
/-- Canonical signed `L`-coronal of `(G, σ)` over `ℝ⟮X⟯`. -/
noncomputable def canonicalLapCoronal (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) : ℝ⟮X⟯ := signedLapCoronal G σ (canonicalMarking G σ)
/-- Canonical signed `Q`-coronal of `(G, σ)` over `ℝ⟮X⟯`. -/
noncomputable def canonicalSignlessLapCoronal (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) : ℝ⟮X⟯ := signedSignlessLapCoronal G σ (canonicalMarking G σ)
theorem signedAdjCoronal_def (G : SimpleGraph V) [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ)
    (μ : V → ℤˣ) :
    signedAdjCoronal G σ μ = matrixCoronal (signedAdjMatrix G σ ℝ) (markingVec μ ℝ) := rfl
theorem signedLapCoronal_def (G : SimpleGraph V) [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ)
    (μ : V → ℤˣ) :
    signedLapCoronal G σ μ = matrixCoronal (signedLapMatrix G σ ℝ) (markingVec μ ℝ) := rfl
theorem signedSignlessLapCoronal_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) (μ : V → ℤˣ) : signedSignlessLapCoronal G σ μ =
    matrixCoronal (signedSignlessLapMatrix G σ ℝ) (markingVec μ ℝ) := rfl
theorem canonicalAdjCoronal_def (G : SimpleGraph V) [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) :
    canonicalAdjCoronal G σ = signedAdjCoronal G σ (canonicalMarking G σ) := rfl
theorem canonicalLapCoronal_def (G : SimpleGraph V) [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) :
    canonicalLapCoronal G σ = signedLapCoronal G σ (canonicalMarking G σ) := rfl
theorem canonicalSignlessLapCoronal_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) :
    canonicalSignlessLapCoronal G σ = signedSignlessLapCoronal G σ (canonicalMarking G σ) := rfl

end SignedCoronals

/-! ### 3. Master Block-Determinant Factorization and Spectral Helpers -/

section MasterBlockDet
variable {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]

private lemma det_smul_one_sub_sq_map_C {H : Matrix V₁ V₁ ℝ} (hH : H.IsHermitian) (t : ℝ⟮X⟯) :
    (t • (1 : Matrix V₁ V₁ ℝ⟮X⟯) - (H ^ 2).map RatFunc.C).det =
      ∏ i : Fin (Fintype.card V₁), (t - RatFunc.C ((hH.eigenvalues₀ i) ^ 2)) := by
  let U : Matrix V₁ V₁ ℝ := hH.eigenvectorUnitary; let D := Matrix.diagonal hH.eigenvalues
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hUstarU : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hH2 : H ^ 2 = U * Matrix.diagonal (fun v ↦ (hH.eigenvalues v) ^ 2) * star U := by
    have hspec : H = U * D * star U := by
      simpa [U, D, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
    conv_lhs => rw [pow_two, hspec]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U, hUstarU, Matrix.one_mul, ← Matrix.mul_assoc D,
      Matrix.diagonal_mul_diagonal]; simp_rw [← pow_two]
  let UC : Matrix V₁ V₁ ℝ⟮X⟯ := U.map RatFunc.C; let UstarC := (star U).map RatFunc.C
  have hUC_mul : UC * UstarC = 1 := by
    dsimp [UC, UstarC]
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, hUU, map_one]
  rw [show t • (1 : Matrix V₁ V₁ ℝ⟮X⟯) - (H ^ 2).map RatFunc.C =
      UC * Matrix.diagonal (fun v ↦ t - RatFunc.C ((hH.eigenvalues v) ^ 2)) * UstarC by
    rw [show Matrix.diagonal (fun v ↦ t - RatFunc.C ((hH.eigenvalues v) ^ 2)) =
        t • 1 - Matrix.diagonal (fun v ↦ RatFunc.C ((hH.eigenvalues v) ^ 2)) by
      ext i j; by_cases hij : i = j <;> simp [hij],
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      hUC_mul, hH2, ← RingHom.mapMatrix_apply, map_mul, map_mul]
    congr 1; ext i j; by_cases hij : i = j <;> simp [hij, UC, UstarC],
    Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hUC_mul, Matrix.det_one,
    one_mul, Matrix.det_diagonal]
  exact Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V₁))).symm
    _ _ fun _ ↦ rfl
/-- Master block-determinant factorization over `ℝ⟮X⟯` for the corona-type `(V₁ ⊕ V₁) ⊕ (V₂ × V₁)`
characteristic matrix with Hermitian `H : Matrix V₁ V₁ ℝ`. -/
theorem det_coronaBlock_eq_prod {H : Matrix V₁ V₁ ℝ} (hH : H.IsHermitian) (M₂ : Matrix V₂ V₂ ℝ)
    (μ₁ : V₁ → ℤˣ) (μ₂ : V₂ → ℤˣ) (a b s₁ s₂ : ℝ⟮X⟯) (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1)
    {z : ℝ⟮X⟯} (c : ℝ) (hz : z = RatFunc.X - RatFunc.C c) : (Matrix.fromBlocks
      (Matrix.fromBlocks (a • 1) (s₁ • H.map RatFunc.C) (s₁ • H.map RatFunc.C) (b • 1))
      (Matrix.fromRows 0 (s₂ • (coronaCrossCol μ₁ μ₂ ℝ⟮X⟯)ᵀ))
      (Matrix.fromCols 0 (s₂ • coronaCrossCol μ₁ μ₂ ℝ⟮X⟯))
      ((z • 1 - M₂.map RatFunc.C) ⊗ₖ (1 : Matrix V₁ V₁ ℝ⟮X⟯))).det =
      (z • (1 : Matrix V₂ V₂ ℝ⟮X⟯) - M₂.map RatFunc.C).det ^ Fintype.card V₁ *
        ∏ i : Fin (Fintype.card V₁), (a * (b - matrixCoronalAt M₂ (markingVec μ₂ ℝ) z) -
          RatFunc.C ((hH.eigenvalues₀ i) ^ 2)) := by
  let D₂ : Matrix V₂ V₂ ℝ⟮X⟯ := z • 1 - M₂.map RatFunc.C
  let B₂₂ : Matrix (V₂ × V₁) (V₂ × V₁) ℝ⟮X⟯ := D₂ ⊗ₖ 1
  have hD₂ : IsUnit D₂.det := isUnit_det_sub_map_C M₂ c hz
  let invB₂₂ : Invertible B₂₂ := ⟨D₂⁻¹ ⊗ₖ 1,
    by rw [← Matrix.mul_kronecker_mul, Matrix.nonsing_inv_mul D₂ hD₂, Matrix.mul_one,
      Matrix.one_kronecker_one],
    by rw [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv D₂ hD₂, Matrix.mul_one,
      Matrix.one_kronecker_one]⟩
  rw [Matrix.det_fromBlocks₂₂, show B₂₂.det = D₂.det ^ Fintype.card V₁ by
      simp [B₂₂, Matrix.det_kronecker],
    show ⅟B₂₂ = D₂⁻¹ ⊗ₖ (1 : Matrix V₁ V₁ ℝ⟮X⟯) from rfl,
    show Matrix.fromRows (0 : Matrix V₁ (V₂ × V₁) ℝ⟮X⟯) (s₂ • (coronaCrossCol μ₁ μ₂ ℝ⟮X⟯)ᵀ) *
        (D₂⁻¹ ⊗ₖ (1 : Matrix V₁ V₁ ℝ⟮X⟯)) *
      Matrix.fromCols (0 : Matrix (V₂ × V₁) V₁ ℝ⟮X⟯) (s₂ • coronaCrossCol μ₁ μ₂ ℝ⟮X⟯) =
      Matrix.fromBlocks 0 0 0
        (matrixCoronalAt M₂ (markingVec μ₂ ℝ) z • (1 : Matrix V₁ V₁ ℝ⟮X⟯)) by
      rw [Matrix.fromRows_mul, Matrix.zero_mul, Matrix.fromRows_mul_fromCols]
      simp only [Matrix.mul_zero, Matrix.zero_mul]; congr 1
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two, hs₂, one_smul]
      exact coronaCrossCol_mul_inv_kronecker M₂ μ₁ μ₂ z,
    show Matrix.fromBlocks (a • 1) (s₁ • H.map RatFunc.C) (s₁ • H.map RatFunc.C) (b • 1) -
        Matrix.fromBlocks 0 0 0
          (matrixCoronalAt M₂ (markingVec μ₂ ℝ) z • (1 : Matrix V₁ V₁ ℝ⟮X⟯)) =
      Matrix.fromBlocks (a • 1) (s₁ • H.map RatFunc.C) (s₁ • H.map RatFunc.C)
        ((b - matrixCoronalAt M₂ (markingVec μ₂ ℝ) z) • 1) by
      ext (i | i) (j | j) <;> simp [sub_smul],
    Matrix.det_fromBlocks_of_commute_bottom]
  · congr 1; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ← pow_two, hs₁, one_smul, ← RingHom.mapMatrix_apply,
      ← map_mul, ← pow_two H, RingHom.mapMatrix_apply]
    exact det_smul_one_sub_sq_map_C hH _
  · rw [Commute, SemiconjBy, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]
private lemma algebraMap_charpoly_eq {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) :
    algebraMap ℝ[X] ℝ⟮X⟯ M.charpoly =
      ((RatFunc.X : ℝ⟮X⟯) • (1 : Matrix V V ℝ⟮X⟯) - M.map RatFunc.C).det := by
  simpa only [map_zero, sub_zero, Polynomial.comp_X] using
    (det_sub_map_C_eq_charpoly_comp M (0 : ℝ)).symm
private lemma charpoly_eq_fin_prod {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) :
    M.charpoly = ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (hM.eigenvalues₀ i)) := by
  rw [hM.charpoly_eq]
  exact Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
    _ _ fun _ ↦ rfl
private lemma algebraMap_charpoly_eq_prod_eigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) : algebraMap ℝ[X] ℝ⟮X⟯ M.charpoly =
      ∏ i : Fin (Fintype.card V), (RatFunc.X - RatFunc.C (hM.eigenvalues₀ i)) := by
  rw [charpoly_eq_fin_prod hM, map_prod]; exact Finset.prod_congr rfl fun i _ ↦ by simp
/-- Two Hermitian real matrices with the same characteristic polynomial have the same dimension and
ordered eigenvalue tuple. -/
theorem eigenvalues₀_eq_of_charpoly_eq {A₁ : Matrix V₁ V₁ ℝ} {A₂ : Matrix V₂ V₂ ℝ}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) (h : A₁.charpoly = A₂.charpoly) :
    ∃ hcard : Fintype.card V₁ = Fintype.card V₂,
      ∀ i : Fin (Fintype.card V₁), hA₁.eigenvalues₀ i = hA₂.eigenvalues₀ (finCongr hcard i) := by
  have hcard : Fintype.card V₁ = Fintype.card V₂ := by
    rw [← Matrix.charpoly_natDegree_eq_dim A₁, h, Matrix.charpoly_natDegree_eq_dim A₂]
  refine ⟨hcard, fun i ↦ ?_⟩
  have hget := congrArg (fun l : List ℝ ↦ l[i.val]?)
    (show List.ofFn hA₁.eigenvalues₀ = List.ofFn hA₂.eigenvalues₀ by
      rw [← hA₁.sort_roots_charpoly_eq_eigenvalues₀, ← hA₂.sort_roots_charpoly_eq_eigenvalues₀, h])
  have hi₂ : i.val < Fintype.card V₂ := hcard ▸ i.isLt
  simp only [List.getElem?_ofFn, i.isLt, hi₂, ↓reduceDIte, Option.some.injEq] at hget; exact hget
private lemma signedAdjEigenvalues_muSignature_eq_of_isBalanced (G : SimpleGraph V₁)
    [DecidableRel G.Adj] {σ : G.EdgeLabeling ℤˣ} (hbal : IsBalanced σ) (μ : V₁ → ℤˣ)
    (i : Fin (Fintype.card V₁)) :
    signedAdjEigenvalues G (muSignature G μ) i = signedAdjEigenvalues G σ i := by
  obtain ⟨_, h⟩ := eigenvalues₀_eq_of_charpoly_eq
    (isHermitian_signedAdjMatrix G (muSignature G μ) ℝ) (isHermitian_signedAdjMatrix G σ ℝ)
    ((areACospectral_def _ _ _ _).mp (areACospectral_muSignature_of_isBalanced μ hbal)).symm
  exact h i

end MasterBlockDet

/-! ### 4. $A$-Spectra of $\Gamma_1 \circledast \Gamma_2$ -/

section ASpectra
variable {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]

omit [Fintype V₁] [Fintype V₂] [DecidableEq V₂] in
/-- Block decomposition of `signedAdjMatrix (dupAddVertexCoronaGraph G₁ G₂)`. -/
theorem signedAdjMatrix_dupAddVertexCorona (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj]
    (μ₁ : V₁ → ℤˣ) (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] (σ₂ : G₂.EdgeLabeling ℤˣ)
    (μ₂ : V₂ → ℤˣ) (R : Type*) [Ring R] : signedAdjMatrix (dupAddVertexCoronaGraph G₁ G₂)
      (dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂) R = Matrix.fromBlocks
      (Matrix.fromBlocks 0 (signedAdjMatrix G₁ (muSignature G₁ μ₁) R)
        (signedAdjMatrix G₁ (muSignature G₁ μ₁) R) 0)
      (Matrix.fromRows 0 (coronaCrossCol μ₁ μ₂ R)ᵀ) (Matrix.fromCols 0 (coronaCrossCol μ₁ μ₂ R))
      (signedAdjMatrix G₂ σ₂ R ⊗ₖ (1 : Matrix V₁ V₁ R)) := by
  ext ((u | a) | ⟨j₁, i₁⟩) ((v | b) | ⟨j₂, i₂⟩)
  · simp [signedAdjMatrix_apply]
  · by_cases h : G₁.Adj u b
    · simp only [signedAdjMatrix_apply, h, ↓reduceDIte, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, dupAddVertexCoronaGraph_adj_inl_inl, duplicationGraph_inl_inr,
        dupAddVertexCoronaSig_get_inl_inl]; erw [duplicationSignature_get_inl_inr]
    · simp [signedAdjMatrix_apply, h]
  · simp [signedAdjMatrix_apply]
  · by_cases h : G₁.Adj a v
    · simp only [signedAdjMatrix_apply, h, ↓reduceDIte, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₂₁, dupAddVertexCoronaGraph_adj_inl_inl, duplicationGraph_inr_inl,
        dupAddVertexCoronaSig_get_inl_inl]; erw [duplicationSignature_get_inr_inl]
    · simp [signedAdjMatrix_apply, h]
  · simp [signedAdjMatrix_apply]
  · by_cases h : a = i₂
    · subst h; simp only [signedAdjMatrix_apply, dupAddVertexCoronaGraph_adj_inl_inr_inr,
        ↓reduceDIte, dupAddVertexCoronaSig_get_inl_inr_inr, Units.val_mul, Int.cast_mul,
        Matrix.fromBlocks_apply₁₂, Matrix.fromRows_apply_inr, Matrix.transpose_apply,
        coronaCrossCol_apply, ↓reduceIte]
      rw [← Int.cast_mul, mul_comm ((μ₁ a : ℤ)) ((μ₂ j₂ : ℤ)), Int.cast_mul]
    · simp [signedAdjMatrix_apply, h, ne_comm]
  · simp [signedAdjMatrix_apply]
  · by_cases h : i₁ = b <;> simp [signedAdjMatrix_apply, h]
  · by_cases hi : i₁ = i₂ <;> by_cases hj : G₂.Adj j₁ j₂ <;> simp [signedAdjMatrix_apply, hi, hj]
/-- Adjacency characteristic polynomial of `Γ₁ ⊛ Γ₂` over `ℝ⟮X⟯` in terms of `charpoly Γ₂` and
the `A`-coronal `χ_{A(Γ₂)}(X)`. -/
theorem charpoly_signedAdjMatrix_dupAddVertexCorona (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj]
    (μ₁ : V₁ → ℤˣ) (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] (σ₂ : G₂.EdgeLabeling ℤˣ)
    (μ₂ : V₂ → ℤˣ) : algebraMap ℝ[X] ℝ⟮X⟯ (signedAdjMatrix (dupAddVertexCoronaGraph G₁ G₂)
      (dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂) ℝ).charpoly =
      (algebraMap ℝ[X] ℝ⟮X⟯ (signedAdjMatrix G₂ σ₂ ℝ).charpoly) ^ Fintype.card V₁ *
        ∏ i : Fin (Fintype.card V₁), (RatFunc.X ^ 2 - RatFunc.X * signedAdjCoronal G₂ σ₂ μ₂ -
          RatFunc.C ((signedAdjEigenvalues G₁ (muSignature G₁ μ₁) i) ^ 2)) := by
  let H := signedAdjMatrix G₁ (muSignature G₁ μ₁) ℝ; let M₂ := signedAdjMatrix G₂ σ₂ ℝ
  have hH : H.IsHermitian := isHermitian_signedAdjMatrix G₁ (muSignature G₁ μ₁) ℝ
  rw [algebraMap_charpoly_eq, signedAdjMatrix_dupAddVertexCorona,
    show (RatFunc.X : ℝ⟮X⟯) • (1 : Matrix (CoronaVertex V₁ V₂) (CoronaVertex V₁ V₂) ℝ⟮X⟯) -
        (Matrix.fromBlocks (Matrix.fromBlocks 0 H H 0)
          (Matrix.fromRows 0 (coronaCrossCol μ₁ μ₂ ℝ)ᵀ)
          (Matrix.fromCols 0 (coronaCrossCol μ₁ μ₂ ℝ))
          (M₂ ⊗ₖ (1 : Matrix V₁ V₁ ℝ))).map RatFunc.C =
        Matrix.fromBlocks (Matrix.fromBlocks ((RatFunc.X : ℝ⟮X⟯) • 1)
            ((-1 : ℝ⟮X⟯) • H.map RatFunc.C) ((-1 : ℝ⟮X⟯) • H.map RatFunc.C)
            ((RatFunc.X : ℝ⟮X⟯) • 1))
          (Matrix.fromRows 0 ((-1 : ℝ⟮X⟯) • (coronaCrossCol μ₁ μ₂ ℝ⟮X⟯)ᵀ))
          (Matrix.fromCols 0 ((-1 : ℝ⟮X⟯) • coronaCrossCol μ₁ μ₂ ℝ⟮X⟯))
          (((RatFunc.X : ℝ⟮X⟯) • 1 - M₂.map RatFunc.C) ⊗ₖ (1 : Matrix V₁ V₁ ℝ⟮X⟯)) by
      ext ((u | a) | ⟨j₁, i₁⟩) ((v | b) | ⟨j₂, i₂⟩) <;>
        simp [Matrix.one_apply] <;> split_ifs <;> simp_all,
    det_coronaBlock_eq_prod hH M₂ μ₁ μ₂ RatFunc.X RatFunc.X (-1) (-1) (by norm_num) (by norm_num) 0
      (by simp), ← algebraMap_charpoly_eq M₂]
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [signedAdjCoronal_def, matrixCoronal_def, signedAdjEigenvalues_def]; ring
/-- Eigenvalue-product form of the adjacency characteristic polynomial of `Γ₁ ⊛ Γ₂` over `ℝ⟮X⟯`.
-/
theorem charpoly_signedAdjMatrix_dupAddVertexCorona_eigenvalues (G₁ : SimpleGraph V₁)
    [DecidableRel G₁.Adj] (μ₁ : V₁ → ℤˣ) (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj]
    (σ₂ : G₂.EdgeLabeling ℤˣ) (μ₂ : V₂ → ℤˣ) : algebraMap ℝ[X] ℝ⟮X⟯
      (signedAdjMatrix (dupAddVertexCoronaGraph G₁ G₂)
        (dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂) ℝ).charpoly =
      (∏ j : Fin (Fintype.card V₂),
          (RatFunc.X - RatFunc.C (signedAdjEigenvalues G₂ σ₂ j)) ^ Fintype.card V₁) *
        ∏ i : Fin (Fintype.card V₁), (RatFunc.X ^ 2 - RatFunc.X * signedAdjCoronal G₂ σ₂ μ₂ -
          RatFunc.C ((signedAdjEigenvalues G₁ (muSignature G₁ μ₁) i) ^ 2)) := by
  rw [charpoly_signedAdjMatrix_dupAddVertexCorona,
    algebraMap_charpoly_eq_prod_eigenvalues (isHermitian_signedAdjMatrix G₂ σ₂ ℝ),
    Finset.prod_pow]; rfl
/-- Cleared-denominator polynomial form of the adjacency characteristic polynomial of `Γ₁ ⊛ Γ₂` in
`ℝ[X]`. -/
theorem charpoly_signedAdjMatrix_dupAddVertexCorona_poly (G₁ : SimpleGraph V₁)
    [DecidableRel G₁.Adj] (μ₁ : V₁ → ℤˣ) (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj]
    (σ₂ : G₂.EdgeLabeling ℤˣ) (μ₂ : V₂ → ℤˣ) : (signedAdjMatrix (dupAddVertexCoronaGraph G₁ G₂)
      (dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂) ℝ).charpoly = ∏ i : Fin (Fintype.card V₁),
      (Polynomial.X ^ 2 * (signedAdjMatrix G₂ σ₂ ℝ).charpoly -
        Polynomial.X * coronalNumPoly (signedAdjMatrix G₂ σ₂ ℝ) (markingVec μ₂ ℝ) -
        Polynomial.C ((signedAdjEigenvalues G₁ (muSignature G₁ μ₁) i) ^ 2) *
          (signedAdjMatrix G₂ σ₂ ℝ).charpoly) := by
  apply RatFunc.algebraMap_injective ℝ
  rw [charpoly_signedAdjMatrix_dupAddVertexCorona, map_prod]
  let D : ℝ⟮X⟯ := algebraMap ℝ[X] ℝ⟮X⟯ (signedAdjMatrix G₂ σ₂ ℝ).charpoly
  have hD : D ≠ 0 := RatFunc.algebraMap_ne_zero (Matrix.charpoly_monic _).ne_zero
  rw [show algebraMap ℝ[X] ℝ⟮X⟯ (signedAdjMatrix G₂ σ₂ ℝ).charpoly = D from rfl,
    show D ^ Fintype.card V₁ = ∏ _i : Fin (Fintype.card V₁), D by simp, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [signedAdjCoronal_def, matrixCoronal_eq_coronalNumPoly_div_charpoly]
  simp only [map_sub, map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  change D * (RatFunc.X ^ 2 - RatFunc.X * (_ / D) - _) = _; field_simp [hD]; ring
/-- Specialization of `charpoly_signedAdjMatrix_dupAddVertexCorona` when `(G₁, σ₁)` is balanced,
using the eigenvalues of `(G₁, σ₁)`. -/
theorem charpoly_signedAdjMatrix_dupAddVertexCorona_of_isBalanced (G₁ : SimpleGraph V₁)
    [DecidableRel G₁.Adj] {σ₁ : G₁.EdgeLabeling ℤˣ} (hbal : IsBalanced σ₁) (μ₁ : V₁ → ℤˣ)
    (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] (σ₂ : G₂.EdgeLabeling ℤˣ) (μ₂ : V₂ → ℤˣ) :
    algebraMap ℝ[X] ℝ⟮X⟯ (signedAdjMatrix (dupAddVertexCoronaGraph G₁ G₂)
      (dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂) ℝ).charpoly =
      (algebraMap ℝ[X] ℝ⟮X⟯ (signedAdjMatrix G₂ σ₂ ℝ).charpoly) ^ Fintype.card V₁ *
        ∏ i : Fin (Fintype.card V₁), (RatFunc.X ^ 2 - RatFunc.X * signedAdjCoronal G₂ σ₂ μ₂ -
          RatFunc.C ((signedAdjEigenvalues G₁ σ₁ i) ^ 2)) := by
  rw [charpoly_signedAdjMatrix_dupAddVertexCorona]; congr 1
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [signedAdjEigenvalues_muSignature_eq_of_isBalanced G₁ hbal μ₁ i]
/-- Polynomial form of `charpoly_signedAdjMatrix_dupAddVertexCorona` when `(G₁, σ₁)` is balanced.
-/
theorem charpoly_signedAdjMatrix_dupAddVertexCorona_poly_of_isBalanced (G₁ : SimpleGraph V₁)
    [DecidableRel G₁.Adj] {σ₁ : G₁.EdgeLabeling ℤˣ} (hbal : IsBalanced σ₁) (μ₁ : V₁ → ℤˣ)
    (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] (σ₂ : G₂.EdgeLabeling ℤˣ) (μ₂ : V₂ → ℤˣ) :
    (signedAdjMatrix (dupAddVertexCoronaGraph G₁ G₂)
      (dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂) ℝ).charpoly = ∏ i : Fin (Fintype.card V₁),
      (Polynomial.X ^ 2 * (signedAdjMatrix G₂ σ₂ ℝ).charpoly -
        Polynomial.X * coronalNumPoly (signedAdjMatrix G₂ σ₂ ℝ) (markingVec μ₂ ℝ) -
        Polynomial.C ((signedAdjEigenvalues G₁ σ₁ i) ^ 2) *
          (signedAdjMatrix G₂ σ₂ ℝ).charpoly) := by
  rw [charpoly_signedAdjMatrix_dupAddVertexCorona_poly]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [signedAdjEigenvalues_muSignature_eq_of_isBalanced G₁ hbal μ₁ i]

section CoRegular
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- On an `(r, k)`-co-regular signed graph, the canonical marking is constant and equals
`(-1) ^ ((r - k).toNat / 2)`. -/
theorem canonicalMarking_eq_of_isCoRegular {G : SimpleGraph V} [DecidableRel G.Adj]
    {σ : G.EdgeLabeling ℤˣ} {r : ℕ} {k : ℤ} (hco : IsCoRegular G σ r k) (u : V) :
    canonicalMarking G σ u = (-1 : ℤˣ) ^ ((r - k).toNat / 2) := by
  classical
  let s := (G.neighborFinset u).attach
  let f : {v // v ∈ G.neighborFinset u} → ℤˣ :=
    fun v ↦ σ.get u v.1 ((G.mem_neighborFinset u v.1).mp v.2)
  have hflt : s.filter (fun v ↦ ¬ f v = 1) = s.filter (fun v ↦ f v = -1) := by
    ext v; rcases Int.units_eq_one_or (f v) with h | h <;> simp [f, h]
  have hdeg : (s.filter fun v ↦ f v = 1).card + (s.filter fun v ↦ f v = -1).card = r := by
    have h1 := Finset.card_filter_add_card_filter_not (s := s) (p := fun v ↦ f v = 1)
    rw [hflt] at h1
    exact h1.trans (by rw [Finset.card_attach, G.card_neighborFinset_eq_degree]; exact hco.1 u)
  have hsdeg : ((s.filter fun v ↦ f v = 1).card : ℤ) - (s.filter fun v ↦ f v = -1).card = k := by
    have h := signedDegree_eq_pos_sub_neg G σ u; rw [hco.2 u] at h; exact h.symm
  have hdNeg : (s.filter fun v ↦ f v = -1).card = (r - k).toNat / 2 := by omega
  rw [canonicalMarking_def, ← Finset.prod_filter_mul_prod_filter_not s (fun v ↦ f v = 1), hflt,
    Finset.prod_eq_one fun v hv ↦ (Finset.mem_filter.mp hv).2, one_mul,
    show ∏ v ∈ s.filter (fun v ↦ f v = -1), f v =
        (-1 : ℤˣ) ^ (s.filter fun v ↦ f v = -1).card by
      rw [← Finset.prod_const]; exact Finset.prod_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2,
    hdNeg]
omit [DecidableEq V] in
theorem signedAdjMatrix_mulVec_markingVec_of_isNetRegular_of_const {G : SimpleGraph V}
    [DecidableRel G.Adj] {σ : G.EdgeLabeling ℤˣ} {k : ℤ} (hnet : IsNetRegular G σ k)
    {μ : V → ℤˣ} (hconst : ∀ u v : V, μ u = μ v) :
    signedAdjMatrix G σ ℝ *ᵥ markingVec μ ℝ = (k : ℝ) • markingVec μ ℝ := by
  ext u; simp only [Matrix.mulVec, dotProduct, markingVec_apply, Pi.smul_apply, smul_eq_mul]
  calc ∑ v : V, signedAdjMatrix G σ ℝ u v * ((μ v : ℤ) : ℝ)
      = (∑ v : V, signedAdjMatrix G σ ℝ u v) * ((μ u : ℤ) : ℝ) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun v _ ↦ by rw [hconst v u]
    _ = (k : ℝ) * ((μ u : ℤ) : ℝ) := by rw [← signedDegree_eq_sum_signedAdjMatrix, hnet u]
theorem signedAdjCoronal_of_isNetRegular_of_const {G : SimpleGraph V} [DecidableRel G.Adj]
    {σ : G.EdgeLabeling ℤˣ} {k : ℤ} (hnet : IsNetRegular G σ k) {μ : V → ℤˣ}
    (hconst : ∀ u v : V, μ u = μ v) :
    signedAdjCoronal G σ μ = RatFunc.C (Fintype.card V : ℝ) / (RatFunc.X - RatFunc.C (k : ℝ)) := by
  rw [signedAdjCoronal_def, matrixCoronal_def, matrixCoronalAt_of_mulVec_eq_smul
    (signedAdjMatrix G σ ℝ) (signedAdjMatrix_mulVec_markingVec_of_isNetRegular_of_const hnet hconst)
    0 (by simp), dotProduct_markingVec_self]
/-- Signed `A`-coronal of an `(r, k)`-co-regular signed graph with canonical marking. -/
theorem canonicalAdjCoronal_of_isCoRegular {G : SimpleGraph V} [DecidableRel G.Adj]
    {σ : G.EdgeLabeling ℤˣ} {r : ℕ} {k : ℤ} (hco : IsCoRegular G σ r k) :
    canonicalAdjCoronal G σ = RatFunc.C (Fintype.card V : ℝ) / (RatFunc.X - RatFunc.C (k : ℝ)) :=
  signedAdjCoronal_of_isNetRegular_of_const hco.2 fun u v ↦ by
    rw [canonicalMarking_eq_of_isCoRegular hco u, canonicalMarking_eq_of_isCoRegular hco v]
/-- If `(G, σ)` is nonempty and `(r, k)`-co-regular, then `X - C k` divides `charpoly A(G, σ)`. -/
theorem X_sub_C_dvd_charpoly_signedAdjMatrix_of_isCoRegular [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {σ : G.EdgeLabeling ℤˣ} {r : ℕ} {k : ℤ} (hco : IsCoRegular G σ r k) :
    Polynomial.X - Polynomial.C (k : ℝ) ∣ (signedAdjMatrix G σ ℝ).charpoly := by
  rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Matrix.eval_charpoly]
  obtain ⟨u₀⟩ := ‹Nonempty V›; let w := markingVec (canonicalMarking G σ) ℝ
  have hmul : (Matrix.scalar V (k : ℝ) - signedAdjMatrix G σ ℝ) *ᵥ w = 0 := by
    rw [show Matrix.scalar V (k : ℝ) - signedAdjMatrix G σ ℝ =
        (k : ℝ) • (1 : Matrix V V ℝ) - signedAdjMatrix G σ ℝ by
      rw [Matrix.scalar_apply]; ext i j; by_cases hij : i = j <;> simp [hij],
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      signedAdjMatrix_mulVec_markingVec_of_isNetRegular_of_const hco.2 fun u v ↦ by
        rw [canonicalMarking_eq_of_isCoRegular hco u, canonicalMarking_eq_of_isCoRegular hco v],
      sub_self]
  have hwne : w u₀ ∈ nonZeroDivisors ℝ := by
    rw [mem_nonZeroDivisors_iff_ne_zero]; change ((canonicalMarking G σ u₀ : ℤ) : ℝ) ≠ 0
    rcases Int.units_eq_one_or (canonicalMarking G σ u₀) with h | h <;> simp [h]
  exact Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hmul hwne

end CoRegular

private lemma coRegCubic_monic (k c lam2 : ℝ) :
    (Polynomial.X ^ 3 - Polynomial.C k * Polynomial.X ^ 2 -
      Polynomial.C (c + lam2) * Polynomial.X + Polynomial.C (k * lam2)).Monic := by
  let tail : ℝ[X] := Polynomial.C k * Polynomial.X ^ 2 + Polynomial.C (c + lam2) * Polynomial.X -
    Polynomial.C (k * lam2)
  rw [show Polynomial.X ^ 3 - Polynomial.C k * Polynomial.X ^ 2 -
      Polynomial.C (c + lam2) * Polynomial.X + Polynomial.C (k * lam2) = Polynomial.X ^ 3 - tail by
    simp only [tail]; ring]
  exact Polynomial.monic_X_pow_sub (by dsimp [tail]; compute_degree! : tail.degree < (3 : ℕ))
/-- Cleared `(X - C k)^|V₁|` polynomial factorization of `charpoly A(Γ₁ ⊛ Γ₂)` when `Γ₂` is
`(r, k)`-co-regular with canonical marking. -/
theorem charpoly_signedAdjMatrix_dupAddVertexCorona_coRegular (G₁ : SimpleGraph V₁)
    [DecidableRel G₁.Adj] (μ₁ : V₁ → ℤˣ) (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj]
    (σ₂ : G₂.EdgeLabeling ℤˣ) {r : ℕ} {k : ℤ} (hco : IsCoRegular G₂ σ₂ r k) :
    (Polynomial.X - Polynomial.C (k : ℝ)) ^ Fintype.card V₁ *
        (signedAdjMatrix (dupAddVertexCoronaGraph G₁ G₂)
          (dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ (canonicalMarking G₂ σ₂)) ℝ).charpoly =
      (signedAdjMatrix G₂ σ₂ ℝ).charpoly ^ Fintype.card V₁ * ∏ i : Fin (Fintype.card V₁),
        (Polynomial.X ^ 3 - Polynomial.C (k : ℝ) * Polynomial.X ^ 2 - Polynomial.C
          ((Fintype.card V₂ : ℝ) + (signedAdjEigenvalues G₁ (muSignature G₁ μ₁) i) ^ 2) *
          Polynomial.X + Polynomial.C ((k : ℝ) *
            (signedAdjEigenvalues G₁ (muSignature G₁ μ₁) i) ^ 2)) := by
  apply RatFunc.algebraMap_injective ℝ
  rw [map_mul, map_pow, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
    charpoly_signedAdjMatrix_dupAddVertexCorona, map_mul, map_pow, map_prod]
  have hχ := canonicalAdjCoronal_of_isCoRegular hco
  have hxk : (RatFunc.X - RatFunc.C (k : ℝ) : ℝ⟮X⟯) ≠ 0 := by
    rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
    exact RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero _)
  rw [mul_left_comm, show (RatFunc.X - RatFunc.C (k : ℝ) : ℝ⟮X⟯) ^ Fintype.card V₁ =
      ∏ _i : Fin (Fintype.card V₁), (RatFunc.X - RatFunc.C (k : ℝ)) by simp,
    ← Finset.prod_mul_distrib]
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [canonicalAdjCoronal_def] at hχ; rw [hχ]
  simp only [map_add, map_sub, map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  field_simp [hxk]; ring
/-- Exact polynomial factorization of `charpoly A(Γ₁ ⊛ Γ₂)` when `Γ₂` is nonempty and
`(r, k)`-co-regular with canonical marking. -/
theorem charpoly_signedAdjMatrix_dupAddVertexCorona_coRegular_div [Nonempty V₂]
    (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] (μ₁ : V₁ → ℤˣ) (G₂ : SimpleGraph V₂)
    [DecidableRel G₂.Adj] (σ₂ : G₂.EdgeLabeling ℤˣ) {r : ℕ} {k : ℤ}
    (hco : IsCoRegular G₂ σ₂ r k) : (signedAdjMatrix (dupAddVertexCoronaGraph G₁ G₂)
      (dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ (canonicalMarking G₂ σ₂)) ℝ).charpoly =
      ((signedAdjMatrix G₂ σ₂ ℝ).charpoly / (Polynomial.X - Polynomial.C (k : ℝ))) ^
          Fintype.card V₁ * ∏ i : Fin (Fintype.card V₁),
        (Polynomial.X ^ 3 - Polynomial.C (k : ℝ) * Polynomial.X ^ 2 - Polynomial.C
          ((Fintype.card V₂ : ℝ) + (signedAdjEigenvalues G₁ (muSignature G₁ μ₁) i) ^ 2) *
          Polynomial.X + Polynomial.C ((k : ℝ) *
            (signedAdjEigenvalues G₁ (muSignature G₁ μ₁) i) ^ 2)) := by
  obtain ⟨q, hq⟩ := X_sub_C_dvd_charpoly_signedAdjMatrix_of_isCoRegular hco
  have hxk : (Polynomial.X - Polynomial.C (k : ℝ)) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  rw [show (signedAdjMatrix G₂ σ₂ ℝ).charpoly / (Polynomial.X - Polynomial.C (k : ℝ)) = q by
    rw [hq, mul_div_cancel_left₀ _ hxk]]
  have h := charpoly_signedAdjMatrix_dupAddVertexCorona_coRegular G₁ μ₁ G₂ σ₂ hco
  rw [hq, mul_pow, mul_assoc] at h; exact mul_left_cancel₀ (pow_ne_zero _ hxk) h
/-- Multiset of real eigenvalues of `Γ₁ ⊛ Γ₂` when `Γ₂` is nonempty and `(r, k)`-co-regular with
canonical marking, removing one copy of `k` from the spectrum of `Γ₂`. -/
theorem roots_charpoly_dupAddVertexCorona_coRegular [Nonempty V₂] (G₁ : SimpleGraph V₁)
    [DecidableRel G₁.Adj] (μ₁ : V₁ → ℤˣ) (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj]
    (σ₂ : G₂.EdgeLabeling ℤˣ) {r : ℕ} {k : ℤ} (hco : IsCoRegular G₂ σ₂ r k) :
    (signedAdjMatrix (dupAddVertexCoronaGraph G₁ G₂)
        (dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ (canonicalMarking G₂ σ₂)) ℝ).charpoly.roots =
      Fintype.card V₁ • ((signedAdjMatrix G₂ σ₂ ℝ).charpoly.roots.erase (k : ℝ)) +
        Finset.univ.val.bind fun i : Fin (Fintype.card V₁) ↦
          (Polynomial.X ^ 3 - Polynomial.C (k : ℝ) * Polynomial.X ^ 2 - Polynomial.C
            ((Fintype.card V₂ : ℝ) + (signedAdjEigenvalues G₁ (muSignature G₁ μ₁) i) ^ 2) *
            Polynomial.X + Polynomial.C ((k : ℝ) *
              (signedAdjEigenvalues G₁ (muSignature G₁ μ₁) i) ^ 2)).roots := by
  obtain ⟨q, hq⟩ := X_sub_C_dvd_charpoly_signedAdjMatrix_of_isCoRegular hco
  have hxk : (Polynomial.X - Polynomial.C (k : ℝ)) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have hqne : q ≠ 0 := fun h0 ↦ by
    have h := (Matrix.charpoly_monic (signedAdjMatrix G₂ σ₂ ℝ)).ne_zero; rw [hq, h0, mul_zero] at h
    exact h rfl
  let p : Fin (Fintype.card V₁) → ℝ[X] := fun i ↦ Polynomial.X ^ 3 -
    Polynomial.C (k : ℝ) * Polynomial.X ^ 2 - Polynomial.C ((Fintype.card V₂ : ℝ) +
      (signedAdjEigenvalues G₁ (muSignature G₁ μ₁) i) ^ 2) * Polynomial.X +
    Polynomial.C ((k : ℝ) * (signedAdjEigenvalues G₁ (muSignature G₁ μ₁) i) ^ 2)
  have hprod_ne : ∏ i : Fin (Fintype.card V₁), p i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ (coRegCubic_monic _ _ _).ne_zero
  rw [charpoly_signedAdjMatrix_dupAddVertexCorona_coRegular_div G₁ μ₁ G₂ σ₂ hco,
    show (signedAdjMatrix G₂ σ₂ ℝ).charpoly / (Polynomial.X - Polynomial.C (k : ℝ)) = q by
      rw [hq, mul_div_cancel_left₀ _ hxk],
    Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ hqne) hprod_ne), Polynomial.roots_pow,
    show (signedAdjMatrix G₂ σ₂ ℝ).charpoly.roots.erase (k : ℝ) = q.roots by
      rw [hq, Polynomial.roots_mul (mul_ne_zero hxk hqne), Polynomial.roots_X_sub_C,
        Multiset.singleton_add, Multiset.erase_cons_head],
    Polynomial.roots_prod p Finset.univ hprod_ne]

section Star
variable {V : Type*}

/-- Every edge signature on a star graph `starGraph c` is balanced. -/
theorem isBalanced_starGraph (c : V) (σ : (starGraph c).EdgeLabeling ℤˣ) : IsBalanced σ := by
  classical
  refine (isBalanced_iff_exists_marking σ).mpr
    ⟨fun v ↦ if h : v = c then 1 else σ.get c v (starGraph_center_adj (Ne.symm h)),
      fun u v hadj ↦ ?_⟩
  rw [starGraph_adj] at hadj; rcases hadj with ⟨hne, rfl | rfl⟩
  · simp [hne.symm]
  · rw [EdgeLabeling.get_comm]; simp [hne]

variable [Fintype V] [DecidableEq V]

private lemma ratfunc_X_sq_sub_natCast_ne_zero (n : ℕ) :
    (RatFunc.X ^ 2 - RatFunc.C (n : ℝ) : ℝ⟮X⟯) ≠ 0 := by
  rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_pow, ← map_sub]
  exact RatFunc.algebraMap_ne_zero (Polynomial.monic_X_pow_sub (n := 2)
    (by compute_degree! : (Polynomial.C (n : ℝ)).degree < 2)).ne_zero
/-- Characteristic polynomial of the signed adjacency matrix of any signed star on `n₂ + 1 ≥ 2`
vertices (`n₂ = Fintype.card V - 1`). -/
theorem charpoly_signedAdjMatrix_starGraph (c : V) (σ : (starGraph c).EdgeLabeling ℤˣ)
    (hcard : 2 ≤ Fintype.card V) : (signedAdjMatrix (starGraph c) σ ℝ).charpoly =
      Polynomial.X ^ (Fintype.card V - 2) *
        (Polynomial.X ^ 2 - Polynomial.C ((Fintype.card V - 1 : ℕ) : ℝ)) := by
  have hsw := (isBalanced_iff_isSwitchingEquiv_allPositive σ).mp (isBalanced_starGraph c σ)
  rw [← charpoly_signedAdjMatrix_eq_of_isSwitchingEquiv hsw ℝ, signedAdjMatrix_allPositive]
  apply RatFunc.algebraMap_injective ℝ
  let e : {v : V // v = c} ⊕ {v : V // v ≠ c} ≃ V := Equiv.sumCompl (· = c)
  have hcard1 : Fintype.card {v : V // v = c} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨c, rfl⟩, fun ⟨v, hv⟩ ↦ Subtype.ext hv⟩
  have hcard2 : Fintype.card {v : V // v ≠ c} = Fintype.card V - 1 := by
    have hsum : Fintype.card {v : V // v = c} + Fintype.card {v : V // v ≠ c} =
        Fintype.card V := by simpa using Fintype.card_congr e
    omega
  let R₁ : Matrix {v : V // v = c} {v : V // v ≠ c} ℝ⟮X⟯ := Matrix.of fun _ _ ↦ 1
  let C₁ : Matrix {v : V // v ≠ c} {v : V // v = c} ℝ⟮X⟯ := Matrix.of fun _ _ ↦ 1
  let _ : Unique {v : V // v = c} := ⟨⟨⟨c, rfl⟩⟩, fun ⟨_, hv⟩ ↦ Subtype.ext hv⟩
  let Dinv : Matrix {v : V // v ≠ c} {v : V // v ≠ c} ℝ⟮X⟯ := (RatFunc.X : ℝ⟮X⟯)⁻¹ • 1
  let invD : Invertible
      ((RatFunc.X : ℝ⟮X⟯) • (1 : Matrix {v : V // v ≠ c} {v : V // v ≠ c} ℝ⟮X⟯)) :=
    ⟨Dinv, by dsimp [Dinv]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      inv_mul_cancel₀ (RatFunc.X_ne_zero (K := ℝ)), one_smul, Matrix.one_mul],
      by dsimp [Dinv]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        mul_inv_cancel₀ (RatFunc.X_ne_zero (K := ℝ)), one_smul, Matrix.one_mul]⟩
  rw [← Matrix.charpoly_reindex e.symm _, algebraMap_charpoly_eq, Matrix.reindex_apply,
    Equiv.symm_symm, show (RatFunc.X : ℝ⟮X⟯) • 1 -
        (((starGraph c).adjMatrix ℝ).submatrix e e).map RatFunc.C =
        Matrix.fromBlocks ((RatFunc.X : ℝ⟮X⟯) • 1) (-R₁) (-C₁) ((RatFunc.X : ℝ⟮X⟯) • 1) by
      ext (⟨u, hu⟩ | ⟨u, hu⟩) (⟨v, hv⟩ | ⟨v, hv⟩)
      · simp [e, hu.trans hv.symm, R₁, C₁]
      · simp [e, hu, hv, Ne.symm hv, R₁, C₁, adjMatrix_apply]
      · simp [e, hu, hv, C₁, R₁, adjMatrix_apply]
      · by_cases huv : u = v <;> simp [e, hu, hv, huv, adjMatrix_apply],
    Matrix.det_fromBlocks₂₂, show ⅟((RatFunc.X : ℝ⟮X⟯) •
      (1 : Matrix {v : V // v ≠ c} {v : V // v ≠ c} ℝ⟮X⟯)) = Dinv from rfl,
    Matrix.det_smul, Matrix.det_one, mul_one, hcard2, show ((RatFunc.X : ℝ⟮X⟯) •
      (1 : Matrix {v : V // v = c} {v : V // v = c} ℝ⟮X⟯) - (-R₁) * Dinv * (-C₁)).det =
        RatFunc.X - ((Fintype.card V - 1 : ℕ) : ℝ⟮X⟯) * RatFunc.X⁻¹ by
      rw [Matrix.det_unique]; simp [R₁, C₁, Dinv, Matrix.mul_apply, hcard2],
    map_mul, map_pow, map_sub, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
    show Fintype.card V - 1 = (Fintype.card V - 2) + 1 by omega, pow_succ]
  field_simp [RatFunc.X_ne_zero (K := ℝ)]; simp [map_natCast]
/-- Signed `A`-coronal of any signed star `(starGraph c, σ)` with canonical marking. -/
theorem canonicalAdjCoronal_starGraph (c : V) (σ : (starGraph c).EdgeLabeling ℤˣ) :
    canonicalAdjCoronal (starGraph c) σ =
      (RatFunc.C ((Fintype.card V - 1 + 1 : ℕ) : ℝ) * RatFunc.X +
          RatFunc.C ((2 * ((Fintype.card V - 1 : ℕ) : ℤ) *
            (canonicalMarking (starGraph c) σ c : ℤ) : ℤ) : ℝ)) /
        (RatFunc.X ^ 2 - RatFunc.C ((Fintype.card V - 1 : ℕ) : ℝ)) := by
  let μ := canonicalMarking (starGraph c) σ; let A₂ := signedAdjMatrix (starGraph c) σ ℝ
  let n₂ : ℕ := Fintype.card V - 1
  have hμ_ne : ∀ {v : V} (hv : v ≠ c), μ v = σ.get c v (starGraph_center_adj hv.symm) := by
    intro v hv
    have hnbr : (starGraph c).neighborFinset v = {c} := by
      ext w; simp only [SimpleGraph.mem_neighborFinset, starGraph_adj, Finset.mem_singleton]
      exact ⟨fun ⟨_, h⟩ ↦ h.resolve_left hv, fun hw ↦ ⟨hw ▸ hv, Or.inr hw⟩⟩
    dsimp only [μ]; rw [canonicalMarking_def, show ((starGraph c).neighborFinset v).attach =
        {⟨c, by rw [hnbr]; exact Finset.mem_singleton_self c⟩} by
      ext ⟨w, hw⟩; simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.ext_iff, true_iff]
      rw [hnbr, Finset.mem_singleton] at hw; exact hw, Finset.prod_singleton, EdgeLabeling.get_comm]
  let ec : V → ℝ⟮X⟯ := Pi.single c 1
  let u : V → ℝ⟮X⟯ := fun v ↦ if v = c then 0 else ((μ v : ℤ) : ℝ⟮X⟯)
  have hAec : A₂.map RatFunc.C *ᵥ ec = u := by
    ext x; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, ec, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, u]
    by_cases hx : x = c
    · subst hx; simp [A₂]
    · simp only [hx, ↓reduceIte]; dsimp only [A₂]
      rw [signedAdjMatrix_apply_of_adj _ _ (starGraph_center_adj' (Ne.symm hx)), hμ_ne hx,
        EdgeLabeling.get_comm]; simp
  have hAu : A₂.map RatFunc.C *ᵥ u = (n₂ : ℝ⟮X⟯) • ec := by
    ext x; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      ec, Pi.single_apply]
    by_cases hx : x = c
    · subst hx; simp only [↓reduceIte, mul_one, u]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
      simp only [↓reduceIte, mul_zero, zero_add]
      rw [show ∑ y ∈ Finset.univ.erase x,
          RatFunc.C (A₂ x y) * (if y = x then 0 else ((μ y : ℤ) : ℝ⟮X⟯)) =
          ∑ _y ∈ Finset.univ.erase x, (1 : ℝ⟮X⟯) from Finset.sum_congr rfl fun y hy ↦ by
        have hyc : y ≠ x := (Finset.mem_erase.mp hy).1; dsimp only [A₂]; simp only [hyc, ↓reduceIte]
        rw [signedAdjMatrix_apply_of_adj _ _ (starGraph_center_adj hyc.symm), hμ_ne hyc,
          map_intCast]; exact int_unit_cast_mul_self _ _]
      simp [n₂, Finset.card_erase_of_mem (Finset.mem_univ x)]
    · simp only [hx, ↓reduceIte, mul_zero]; refine Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hy : y = c
      · subst hy; simp [u]
      · dsimp only [A₂]; rw [signedAdjMatrix_apply_of_not_adj _ _ (by simp [starGraph_adj, hx, hy]),
          map_zero, zero_mul]
  let w : V → ℝ⟮X⟯ := fun v ↦ RatFunc.C ((markingVec μ ℝ) v); let μc : ℝ⟮X⟯ := ((μ c : ℤ) : ℝ⟮X⟯)
  have hw : w = μc • ec + u := by ext v; by_cases hv : v = c <;> simp [w, ec, u, μc, hv]
  have hdenom := ratfunc_X_sq_sub_natCast_ne_zero n₂
  let denom : ℝ⟮X⟯ := RatFunc.X ^ 2 - RatFunc.C (n₂ : ℝ)
  let α : ℝ⟮X⟯ := (μc * RatFunc.X + RatFunc.C (n₂ : ℝ)) / denom
  let β : ℝ⟮X⟯ := (RatFunc.X + μc) / denom; have hμc2 : μc * μc = 1 := int_unit_cast_mul_self _ _
  have hAinv : ((RatFunc.X : ℝ⟮X⟯) • (1 : Matrix V V ℝ⟮X⟯) - A₂.map RatFunc.C)⁻¹ *ᵥ w =
      α • ec + β • u := by
    have h := congrArg (((RatFunc.X : ℝ⟮X⟯) • (1 : Matrix V V ℝ⟮X⟯) - A₂.map RatFunc.C)⁻¹ *ᵥ ·)
      (show ((RatFunc.X : ℝ⟮X⟯) • (1 : Matrix V V ℝ⟮X⟯) - A₂.map RatFunc.C) *ᵥ
          (α • ec + β • u) = w by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
        simp only [smul_add, Matrix.mulVec_add, Matrix.mulVec_smul, hAec, hAu]
        rw [show (RatFunc.X : ℝ⟮X⟯) • (α • ec) + (RatFunc.X : ℝ⟮X⟯) • (β • u) -
            (α • u + β • ((n₂ : ℝ⟮X⟯) • ec)) =
            (α * RatFunc.X - β * (n₂ : ℝ⟮X⟯)) • ec + (β * RatFunc.X - α) • u by
          ext v; simp [smul_eq_mul]; ring,
          show α * RatFunc.X - β * (n₂ : ℝ⟮X⟯) = μc by
            dsimp [α, β, denom]; rw [← map_natCast (RatFunc.C (K := ℝ))]; field_simp [hdenom]; ring,
          show β * RatFunc.X - α = 1 by dsimp [α, β, denom]; field_simp [hdenom]; ring,
          one_smul, hw])
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_det_sub_map_C A₂ (0 : ℝ) (by simp)),
      Matrix.one_mulVec] at h; exact h.symm
  have hu_u : u ⬝ᵥ u = (n₂ : ℝ⟮X⟯) := by
    simp only [dotProduct, u]; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c)]
    simp only [↓reduceIte, mul_zero, zero_add]
    rw [show ∑ x ∈ Finset.univ.erase c, (if x = c then (0 : ℝ⟮X⟯) else ((μ x : ℤ) : ℝ⟮X⟯)) *
        (if x = c then (0 : ℝ⟮X⟯) else ((μ x : ℤ) : ℝ⟮X⟯)) =
        ∑ _x ∈ Finset.univ.erase c, (1 : ℝ⟮X⟯) from Finset.sum_congr rfl fun x hx ↦ by
      simp only [(Finset.mem_erase.mp hx).1, ↓reduceIte]; exact int_unit_cast_mul_self _ _]
    simp [n₂, Finset.card_erase_of_mem (Finset.mem_univ c)]
  have hdenom' : (RatFunc.X ^ 2 - ((Fintype.card V - 1 : ℕ) : ℝ⟮X⟯)) ≠ 0 := by
    simpa only [map_natCast] using hdenom
  rw [canonicalAdjCoronal_def, signedAdjCoronal_def, matrixCoronal_def, matrixCoronalAt_def]
  change w ⬝ᵥ (((RatFunc.X : ℝ⟮X⟯) • 1 - A₂.map RatFunc.C)⁻¹ *ᵥ w) = _
  rw [hAinv, hw]; simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, ec,
    dotProduct_single, single_dotProduct, hu_u, smul_eq_mul, Pi.add_apply, Pi.smul_apply,
    Pi.single_eq_same, show u c = 0 by simp [u], mul_one, add_zero, mul_zero, zero_add]
  dsimp [α, β, denom, n₂]; simp only [map_natCast, map_intCast, map_add, map_mul, map_ofNat,
    map_one, Nat.cast_add, Nat.cast_one, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
  field_simp [hdenom']; linear_combination RatFunc.X * hμc2

end Star

/-- Polynomial factorization of `charpoly A(Γ₁ ⊛ (starGraph c, σ₂))` for `2 ≤ |V₂|` and
canonical star marking. -/
theorem charpoly_signedAdjMatrix_dupAddVertexCorona_star (G₁ : SimpleGraph V₁)
    [DecidableRel G₁.Adj] (μ₁ : V₁ → ℤˣ) (c : V₂) (σ₂ : (starGraph c).EdgeLabeling ℤˣ)
    (hcard : 2 ≤ Fintype.card V₂) : (signedAdjMatrix (dupAddVertexCoronaGraph G₁ (starGraph c))
      (dupAddVertexCoronaSig G₁ μ₁ (starGraph c) σ₂
        (canonicalMarking (starGraph c) σ₂)) ℝ).charpoly =
      Polynomial.X ^ (Fintype.card V₁ * (Fintype.card V₂ - 2)) * ∏ i : Fin (Fintype.card V₁),
        (Polynomial.X ^ 4 - Polynomial.C (2 * ((Fintype.card V₂ - 1 : ℕ) : ℝ) + 1 +
            (signedAdjEigenvalues G₁ (muSignature G₁ μ₁) i) ^ 2) * Polynomial.X ^ 2 -
          Polynomial.C (2 * ((Fintype.card V₂ - 1 : ℕ) : ℝ) *
            ((canonicalMarking (starGraph c) σ₂ c : ℤ) : ℝ)) * Polynomial.X +
          Polynomial.C (((Fintype.card V₂ - 1 : ℕ) : ℝ) *
            (signedAdjEigenvalues G₁ (muSignature G₁ μ₁) i) ^ 2)) := by
  apply RatFunc.algebraMap_injective ℝ
  have hden := ratfunc_X_sq_sub_natCast_ne_zero (Fintype.card V₂ - 1)
  rw [charpoly_signedAdjMatrix_dupAddVertexCorona, charpoly_signedAdjMatrix_starGraph c σ₂ hcard,
    map_mul, map_mul, map_pow, map_pow, mul_pow, ← pow_mul,
    mul_comm (Fintype.card V₂ - 2) (Fintype.card V₁)]
  simp only [map_sub, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  rw [show (RatFunc.X ^ 2 - RatFunc.C ((Fintype.card V₂ - 1 : ℕ) : ℝ) : ℝ⟮X⟯) ^
      Fintype.card V₁ = ∏ _i : Fin (Fintype.card V₁),
        (RatFunc.X ^ 2 - RatFunc.C ((Fintype.card V₂ - 1 : ℕ) : ℝ)) by simp,
    mul_assoc, ← Finset.prod_mul_distrib]
  simp only [map_mul, map_pow, map_prod]; congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hcor := canonicalAdjCoronal_starGraph c σ₂
  rw [canonicalAdjCoronal_def] at hcor; rw [hcor]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C, Nat.cast_add, Nat.cast_one, Int.cast_mul, Int.cast_natCast,
    Int.cast_ofNat]
  field_simp [hden]; ring
/-- Specialization of `charpoly_signedAdjMatrix_dupAddVertexCorona_star` when `(G₁, σ₁)` is
balanced, using the eigenvalues of `(G₁, σ₁)`. -/
theorem charpoly_signedAdjMatrix_dupAddVertexCorona_star_of_isBalanced (G₁ : SimpleGraph V₁)
    [DecidableRel G₁.Adj] {σ₁ : G₁.EdgeLabeling ℤˣ} (hbal : IsBalanced σ₁) (μ₁ : V₁ → ℤˣ)
    (c : V₂) (σ₂ : (starGraph c).EdgeLabeling ℤˣ) (hcard : 2 ≤ Fintype.card V₂) :
    (signedAdjMatrix (dupAddVertexCoronaGraph G₁ (starGraph c))
      (dupAddVertexCoronaSig G₁ μ₁ (starGraph c) σ₂
        (canonicalMarking (starGraph c) σ₂)) ℝ).charpoly =
      Polynomial.X ^ (Fintype.card V₁ * (Fintype.card V₂ - 2)) * ∏ i : Fin (Fintype.card V₁),
        (Polynomial.X ^ 4 - Polynomial.C (2 * ((Fintype.card V₂ - 1 : ℕ) : ℝ) + 1 +
            (signedAdjEigenvalues G₁ σ₁ i) ^ 2) * Polynomial.X ^ 2 -
          Polynomial.C (2 * ((Fintype.card V₂ - 1 : ℕ) : ℝ) *
            ((canonicalMarking (starGraph c) σ₂ c : ℤ) : ℝ)) * Polynomial.X +
          Polynomial.C (((Fintype.card V₂ - 1 : ℕ) : ℝ) *
            (signedAdjEigenvalues G₁ σ₁ i) ^ 2)) := by
  rw [charpoly_signedAdjMatrix_dupAddVertexCorona_star G₁ μ₁ c σ₂ hcard]
  congr 1; exact Finset.prod_congr rfl fun i _ ↦ by
    rw [signedAdjEigenvalues_muSignature_eq_of_isBalanced G₁ hbal μ₁ i]
/-- `A`-cospectrality of `Γ₁ ⊛ Γ` and `Γ₂ ⊛ Γ` from `A`-cospectrality of `Γ_{1μ}` and `Γ_{2μ}`. -/
theorem areACospectral_dupAddVertexCorona_left {V₁' : Type*} [Fintype V₁'] [DecidableEq V₁']
    (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] (μ₁ : V₁ → ℤˣ)
    (G₂ : SimpleGraph V₁') [DecidableRel G₂.Adj] (μ₂ : V₁' → ℤˣ)
    (G : SimpleGraph V₂) [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ) (μ : V₂ → ℤˣ)
    (hco : AreACospectral G₁ (muSignature G₁ μ₁) G₂ (muSignature G₂ μ₂)) :
    AreACospectral (dupAddVertexCoronaGraph G₁ G) (dupAddVertexCoronaSig G₁ μ₁ G σ μ)
      (dupAddVertexCoronaGraph G₂ G) (dupAddVertexCoronaSig G₂ μ₂ G σ μ) := by
  obtain ⟨hcard, heig⟩ := eigenvalues₀_eq_of_charpoly_eq
    (isHermitian_signedAdjMatrix G₁ (muSignature G₁ μ₁) ℝ)
    (isHermitian_signedAdjMatrix G₂ (muSignature G₂ μ₂) ℝ) ((areACospectral_def _ _ _ _).mp hco)
  rw [areACospectral_def]; apply RatFunc.algebraMap_injective ℝ
  rw [charpoly_signedAdjMatrix_dupAddVertexCorona, charpoly_signedAdjMatrix_dupAddVertexCorona,
    congrArg ((algebraMap ℝ[X] ℝ⟮X⟯ (signedAdjMatrix G σ ℝ).charpoly) ^ ·) hcard]
  congr 1; exact Fintype.prod_equiv (finCongr hcard) _ _ fun i ↦ by
    simp only [signedAdjEigenvalues_def, heig i]
/-- Canonical-marking `A`-cospectrality of `Γ₁ ⊛ Γ` and `Γ₂ ⊛ Γ`. -/
theorem areACospectral_canonicalDupAddVertexCorona_left {V₁' : Type*} [Fintype V₁']
    [DecidableEq V₁'] (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] (σ₁ : G₁.EdgeLabeling ℤˣ)
    (G₂ : SimpleGraph V₁') [DecidableRel G₂.Adj] (σ₂ : G₂.EdgeLabeling ℤˣ)
    (G : SimpleGraph V₂) [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ)
    (hco : AreACospectral G₁ (canonicalMuSignature G₁ σ₁) G₂ (canonicalMuSignature G₂ σ₂)) :
    AreACospectral (dupAddVertexCoronaGraph G₁ G) (canonicalDupAddVertexCoronaSig G₁ σ₁ G σ)
      (dupAddVertexCoronaGraph G₂ G) (canonicalDupAddVertexCoronaSig G₂ σ₂ G σ) :=
  areACospectral_dupAddVertexCorona_left G₁ (canonicalMarking G₁ σ₁) G₂ (canonicalMarking G₂ σ₂)
    G σ (canonicalMarking G σ) hco
/-- `A`-cospectrality of `Γ ⊛ Γ₁` and `Γ ⊛ Γ₂` when `Γ₁` and `Γ₂` are `A`-cospectral with equal
signed `A`-coronals. -/
theorem areACospectral_dupAddVertexCorona_right {V₂' : Type*} [Fintype V₂'] [DecidableEq V₂']
    (G : SimpleGraph V₁) [DecidableRel G.Adj] (μ : V₁ → ℤˣ)
    (G₁ : SimpleGraph V₂) [DecidableRel G₁.Adj] (σ₁ : G₁.EdgeLabeling ℤˣ) (μ₁ : V₂ → ℤˣ)
    (G₂ : SimpleGraph V₂') [DecidableRel G₂.Adj] (σ₂ : G₂.EdgeLabeling ℤˣ) (μ₂ : V₂' → ℤˣ)
    (hco : AreACospectral G₁ σ₁ G₂ σ₂)
    (hcor : signedAdjCoronal G₁ σ₁ μ₁ = signedAdjCoronal G₂ σ₂ μ₂) :
    AreACospectral (dupAddVertexCoronaGraph G G₁) (dupAddVertexCoronaSig G μ G₁ σ₁ μ₁)
      (dupAddVertexCoronaGraph G G₂) (dupAddVertexCoronaSig G μ G₂ σ₂ μ₂) := by
  rw [areACospectral_def]; apply RatFunc.algebraMap_injective ℝ
  rw [charpoly_signedAdjMatrix_dupAddVertexCorona, charpoly_signedAdjMatrix_dupAddVertexCorona,
    (areACospectral_def _ _ _ _).mp hco, hcor]
/-- Canonical-marking `A`-cospectrality of `Γ ⊛ Γ₁` and `Γ ⊛ Γ₂`. -/
theorem areACospectral_canonicalDupAddVertexCorona_right {V₂' : Type*} [Fintype V₂']
    [DecidableEq V₂'] (G : SimpleGraph V₁) [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ)
    (G₁ : SimpleGraph V₂) [DecidableRel G₁.Adj] (σ₁ : G₁.EdgeLabeling ℤˣ)
    (G₂ : SimpleGraph V₂') [DecidableRel G₂.Adj] (σ₂ : G₂.EdgeLabeling ℤˣ)
    (hco : AreACospectral G₁ σ₁ G₂ σ₂)
    (hcor : canonicalAdjCoronal G₁ σ₁ = canonicalAdjCoronal G₂ σ₂) :
    AreACospectral (dupAddVertexCoronaGraph G G₁) (canonicalDupAddVertexCoronaSig G σ G₁ σ₁)
      (dupAddVertexCoronaGraph G G₂) (canonicalDupAddVertexCoronaSig G σ G₂ σ₂) :=
  areACospectral_dupAddVertexCorona_right G (canonicalMarking G σ) G₁ σ₁
    (canonicalMarking G₁ σ₁) G₂ σ₂ (canonicalMarking G₂ σ₂) hco hcor

end ASpectra

/-! ### 5. $L$-Spectra and $Q$-Spectra of $\Gamma_1 \circledast \Gamma_2$ -/

section LQSpectra
variable {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]

omit [DecidableEq V₂] in
private lemma dupAddVertexCoronaGraph_degree_inl_inl (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj]
    (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] (u : V₁) :
    (dupAddVertexCoronaGraph G₁ G₂).degree (.inl (.inl u)) = G₁.degree u := by
  classical
  simp only [← SimpleGraph.card_neighborFinset_eq_degree]
  let f : V₁ ↪ CoronaVertex V₁ V₂ := ⟨fun v ↦ .inl (.inr v), fun _ _ h ↦ by simpa using h⟩
  rw [show (dupAddVertexCoronaGraph G₁ G₂).neighborFinset (.inl (.inl u)) =
      (G₁.neighborFinset u).map f by
    ext ((v | v) | ⟨j, i⟩)
    · simp only [mem_neighborFinset, Finset.mem_map, dupAddVertexCoronaGraph_adj_inl_inl,
        not_duplicationGraph_inl_inl, false_iff, not_exists, not_and]
      intro w _ h; dsimp [f] at h; cases h
    · simp only [mem_neighborFinset, Finset.mem_map, dupAddVertexCoronaGraph_adj_inl_inl,
        duplicationGraph_inl_inr]
      exact ⟨fun h ↦ ⟨v, h, rfl⟩, fun ⟨w, hw, hw'⟩ ↦ (f.injective hw') ▸ hw⟩
    · simp only [mem_neighborFinset, Finset.mem_map, dupAddVertexCoronaGraph_adj_inl_inl_inr,
        false_iff, not_exists, not_and]; intro w _ h; dsimp [f] at h; (cases h),
    Finset.card_map _]
omit [DecidableEq V₂] in
private lemma dupAddVertexCoronaGraph_degree_inl_inr (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj]
    (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] (a : V₁) :
    (dupAddVertexCoronaGraph G₁ G₂).degree (.inl (.inr a)) = G₁.degree a + Fintype.card V₂ := by
  classical
  simp only [← SimpleGraph.card_neighborFinset_eq_degree]
  let f₁ : V₁ ↪ CoronaVertex V₁ V₂ := ⟨fun u ↦ .inl (.inl u), fun _ _ h ↦ by simpa using h⟩
  let f₂ : V₂ ↪ CoronaVertex V₁ V₂ := ⟨fun j ↦ .inr (j, a), fun _ _ h ↦ by simpa using h⟩
  rw [show (dupAddVertexCoronaGraph G₁ G₂).neighborFinset (.inl (.inr a)) =
      (G₁.neighborFinset a).map f₁ ∪ Finset.univ.map f₂ by
    ext ((u | u') | ⟨j, i⟩)
    · simp only [mem_neighborFinset, Finset.mem_union, Finset.mem_map, Finset.mem_univ]
      refine ⟨fun h ↦ Or.inl ⟨u, (duplicationGraph_inr_inl G₁ a u).mp h, rfl⟩, ?_⟩
      rintro (⟨w, hw, hw'⟩ | ⟨_, _, h⟩)
      · exact (f₁.injective hw') ▸ (duplicationGraph_inr_inl G₁ a w).mpr hw
      · dsimp [f₂] at h; cases h
    · simp only [mem_neighborFinset, Finset.mem_union, Finset.mem_map, Finset.mem_univ,
        dupAddVertexCoronaGraph_adj_inl_inl]
      refine ⟨fun h ↦ absurd h (not_duplicationGraph_inr_inr G₁ a u'), ?_⟩
      rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> [dsimp [f₁] at h; dsimp [f₂] at h] <;> cases h
    · simp only [mem_neighborFinset, Finset.mem_union, Finset.mem_map, Finset.mem_univ,
        dupAddVertexCoronaGraph_adj_inl_inr_inr]
      refine ⟨fun h ↦ Or.inr ⟨j, trivial, by subst h; rfl⟩, ?_⟩
      rintro (⟨_, _, h⟩ | ⟨k, _, h⟩)
      · dsimp [f₁] at h; cases h
      · dsimp [f₂] at h; exact (Prod.mk.inj (Sum.inr.inj h)).2,
    Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx hy ↦ by
      simp only [Finset.mem_map] at hx hy; rcases hx with ⟨u, _, rfl⟩
      rcases hy with ⟨j, _, h⟩; simp [f₁, f₂] at h),
    Finset.card_map, Finset.card_map, Finset.card_univ]
omit [DecidableEq V₂] in
private lemma dupAddVertexCoronaGraph_degree_inr (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj]
    (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] (j : V₂) (i : V₁) :
    (dupAddVertexCoronaGraph G₁ G₂).degree (.inr (j, i)) = G₂.degree j + 1 := by
  classical
  simp only [← SimpleGraph.card_neighborFinset_eq_degree]
  let f : V₂ ↪ CoronaVertex V₁ V₂ := ⟨fun j' ↦ .inr (j', i), fun _ _ h ↦ by simpa using h⟩
  rw [show (dupAddVertexCoronaGraph G₁ G₂).neighborFinset (.inr (j, i)) =
      insert (.inl (.inr i)) ((G₂.neighborFinset j).map f) by
    ext ((u | a) | ⟨j', i'⟩)
    · simp [mem_neighborFinset, f]
    · simp [mem_neighborFinset, f, eq_comm]
    · simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_map,
        dupAddVertexCoronaGraph_adj_inr_inr]
      refine ⟨fun ⟨hi, hj⟩ ↦ Or.inr ⟨j', hj, by subst hi; rfl⟩, ?_⟩
      rintro (h | ⟨k, hk, h⟩)
      · simp at h
      · dsimp [f] at h; rcases Prod.mk.inj (Sum.inr.inj h) with ⟨rfl, rfl⟩; exact ⟨rfl, hk⟩,
    Finset.card_insert_of_notMem (fun h ↦ by
      simp only [Finset.mem_map] at h; rcases h with ⟨k, _, h⟩; simp [f] at h), Finset.card_map]
private lemma degMatrix_dupAddVertexCorona_of_isRegular (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj]
    {r₁ : ℕ} (hreg : G₁.IsRegularOfDegree r₁) (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj]
    (R : Type*) [Ring R] : (dupAddVertexCoronaGraph G₁ G₂).degMatrix R = Matrix.fromBlocks
      (Matrix.fromBlocks ((r₁ : R) • 1) 0 0 (((r₁ + Fintype.card V₂ : ℕ) : R) • 1))
      0 0 ((G₂.degMatrix R + 1) ⊗ₖ (1 : Matrix V₁ V₁ R)) := by
  ext ((u | a) | ⟨j₁, i₁⟩) ((v | b) | ⟨j₂, i₂⟩) <;>
    simp only [SimpleGraph.degMatrix, Matrix.diagonal_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.kronecker_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
  · by_cases huv : u = v <;> simp [huv, dupAddVertexCoronaGraph_degree_inl_inl, hreg u]
  · by_cases hab : a = b <;> simp [hab, dupAddVertexCoronaGraph_degree_inl_inr, hreg a]
  · by_cases hj : j₁ = j₂ <;> by_cases hi : i₁ = i₂ <;>
      simp [hj, hi, dupAddVertexCoronaGraph_degree_inr]
private lemma algebraMap_charpoly_comp_sub_one_eq {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) : algebraMap ℝ[X] ℝ⟮X⟯ (M.charpoly.comp (Polynomial.X - 1)) =
      (((RatFunc.X : ℝ⟮X⟯) - 1) • (1 : Matrix V V ℝ⟮X⟯) - M.map RatFunc.C).det := by
  simpa only [map_one] using (det_sub_map_C_eq_charpoly_comp M (1 : ℝ)).symm
private lemma algebraMap_charpoly_comp_sub_one_eq_prod {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) :
    algebraMap ℝ[X] ℝ⟮X⟯ (M.charpoly.comp (Polynomial.X - 1)) =
      ∏ j : Fin (Fintype.card V), (RatFunc.X - 1 - RatFunc.C (hM.eigenvalues₀ j)) := by
  rw [charpoly_eq_fin_prod hM, ← Polynomial.coe_compRingHom_apply, map_prod, map_prod]
  exact Finset.prod_congr rfl fun j _ ↦ by simp
private lemma charpoly_deg_add_smul_signedAdj_dupAddVertexCorona (G₁ : SimpleGraph V₁)
    [DecidableRel G₁.Adj] {r₁ : ℕ} (hreg : G₁.IsRegularOfDegree r₁) (μ₁ : V₁ → ℤˣ)
    (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] (σ₂ : G₂.EdgeLabeling ℤˣ) (μ₂ : V₂ → ℤˣ)
    {s : ℝ} (hs : s ^ 2 = 1) (M₂ : Matrix V₂ V₂ ℝ) (hM₂ : M₂.IsHermitian)
    (hM₂_eq : M₂ = G₂.degMatrix ℝ + s • signedAdjMatrix G₂ σ₂ ℝ) : algebraMap ℝ[X] ℝ⟮X⟯
      ((dupAddVertexCoronaGraph G₁ G₂).degMatrix ℝ + s • signedAdjMatrix
        (dupAddVertexCoronaGraph G₁ G₂) (dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂) ℝ).charpoly =
      (∏ j : Fin (Fintype.card V₂),
          (RatFunc.X - 1 - RatFunc.C (hM₂.eigenvalues₀ j)) ^ Fintype.card V₁) *
        ∏ i : Fin (Fintype.card V₁), ((RatFunc.X - RatFunc.C (r₁ : ℝ) -
            RatFunc.C (Fintype.card V₂ : ℝ) -
            matrixCoronalAt M₂ (markingVec μ₂ ℝ) (RatFunc.X - 1)) *
          (RatFunc.X - RatFunc.C (r₁ : ℝ)) -
          RatFunc.C ((signedAdjEigenvalues G₁ (muSignature G₁ μ₁) i) ^ 2)) := by
  let H := signedAdjMatrix G₁ (muSignature G₁ μ₁) ℝ
  have hH : H.IsHermitian := isHermitian_signedAdjMatrix G₁ (muSignature G₁ μ₁) ℝ
  have hsC : (-RatFunc.C s) ^ 2 = 1 := by rw [neg_sq, ← map_pow, hs, map_one]
  rw [algebraMap_charpoly_eq, degMatrix_dupAddVertexCorona_of_isRegular G₁ hreg,
    signedAdjMatrix_dupAddVertexCorona]
  have hmat : (RatFunc.X : ℝ⟮X⟯) • (1 : Matrix (CoronaVertex V₁ V₂) (CoronaVertex V₁ V₂) ℝ⟮X⟯) -
      (Matrix.fromBlocks (Matrix.fromBlocks ((r₁ : ℝ) • 1) 0 0
          (((r₁ + Fintype.card V₂ : ℕ) : ℝ) • 1)) 0 0
          ((G₂.degMatrix ℝ + 1) ⊗ₖ (1 : Matrix V₁ V₁ ℝ)) +
        s • Matrix.fromBlocks (Matrix.fromBlocks 0 H H 0)
          (Matrix.fromRows 0 (coronaCrossCol μ₁ μ₂ ℝ)ᵀ)
          (Matrix.fromCols 0 (coronaCrossCol μ₁ μ₂ ℝ))
          (signedAdjMatrix G₂ σ₂ ℝ ⊗ₖ (1 : Matrix V₁ V₁ ℝ))).map RatFunc.C =
      Matrix.fromBlocks (Matrix.fromBlocks ((RatFunc.X - RatFunc.C (r₁ : ℝ)) • 1)
          ((-RatFunc.C s) • H.map RatFunc.C) ((-RatFunc.C s) • H.map RatFunc.C)
          ((RatFunc.X - RatFunc.C (r₁ : ℝ) - RatFunc.C (Fintype.card V₂ : ℝ)) • 1))
        (Matrix.fromRows 0 ((-RatFunc.C s) • (coronaCrossCol μ₁ μ₂ ℝ⟮X⟯)ᵀ))
        (Matrix.fromCols 0 ((-RatFunc.C s) • coronaCrossCol μ₁ μ₂ ℝ⟮X⟯))
        ((((RatFunc.X : ℝ⟮X⟯) - 1) • 1 - M₂.map RatFunc.C) ⊗ₖ (1 : Matrix V₁ V₁ ℝ⟮X⟯)) := by
    ext ((u | a) | ⟨j₁, i₁⟩) ((v | b) | ⟨j₂, i₂⟩) <;>
      simp [Matrix.one_apply, hM₂_eq] <;> split_ifs <;> simp_all <;> ring
  rw [hmat, det_coronaBlock_eq_prod hH M₂ μ₁ μ₂ (RatFunc.X - RatFunc.C (r₁ : ℝ))
    (RatFunc.X - RatFunc.C (r₁ : ℝ) - RatFunc.C (Fintype.card V₂ : ℝ))
    (-RatFunc.C s) (-RatFunc.C s) hsC hsC 1 (by simp), ← algebraMap_charpoly_comp_sub_one_eq M₂,
    algebraMap_charpoly_comp_sub_one_eq_prod hM₂, Finset.prod_pow]
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [signedAdjEigenvalues_def]; ring
private lemma charpoly_deg_add_smul_signedAdj_dupAddVertexCorona_poly (G₁ : SimpleGraph V₁)
    [DecidableRel G₁.Adj] {r₁ : ℕ} (hreg : G₁.IsRegularOfDegree r₁) (μ₁ : V₁ → ℤˣ)
    (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] (σ₂ : G₂.EdgeLabeling ℤˣ) (μ₂ : V₂ → ℤˣ)
    {s : ℝ} (hs : s ^ 2 = 1) (M₂ : Matrix V₂ V₂ ℝ) (hM₂ : M₂.IsHermitian)
    (hM₂_eq : M₂ = G₂.degMatrix ℝ + s • signedAdjMatrix G₂ σ₂ ℝ) :
    ((dupAddVertexCoronaGraph G₁ G₂).degMatrix ℝ + s • signedAdjMatrix
      (dupAddVertexCoronaGraph G₁ G₂) (dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂) ℝ).charpoly =
      ∏ i : Fin (Fintype.card V₁),
        (((Polynomial.X - Polynomial.C (r₁ : ℝ) - Polynomial.C (Fintype.card V₂ : ℝ)) *
            (M₂.charpoly.comp (Polynomial.X - 1)) -
            (coronalNumPoly M₂ (markingVec μ₂ ℝ)).comp (Polynomial.X - 1)) *
          (Polynomial.X - Polynomial.C (r₁ : ℝ)) - Polynomial.C
            ((signedAdjEigenvalues G₁ (muSignature G₁ μ₁) i) ^ 2) *
            (M₂.charpoly.comp (Polynomial.X - 1))) := by
  apply RatFunc.algebraMap_injective ℝ
  let D : ℝ⟮X⟯ := algebraMap ℝ[X] ℝ⟮X⟯ (M₂.charpoly.comp (Polynomial.X - 1))
  have hdeg : (Polynomial.X - (1 : ℝ[X])).natDegree ≠ 0 := by
    rw [show (1 : ℝ[X]) = Polynomial.C 1 from (map_one _).symm, Polynomial.natDegree_X_sub_C]
    exact one_ne_zero
  have hD : D ≠ 0 := RatFunc.algebraMap_ne_zero
    ((Matrix.charpoly_monic M₂).comp (Polynomial.monic_X_sub_C 1) hdeg).ne_zero
  rw [charpoly_deg_add_smul_signedAdj_dupAddVertexCorona G₁ hreg μ₁ G₂ σ₂ μ₂ hs M₂ hM₂ hM₂_eq,
    show (∏ j : Fin (Fintype.card V₂),
        (RatFunc.X - 1 - RatFunc.C (hM₂.eigenvalues₀ j)) ^ Fintype.card V₁) =
      (∏ j : Fin (Fintype.card V₂),
        (RatFunc.X - 1 - RatFunc.C (hM₂.eigenvalues₀ j))) ^ Fintype.card V₁ by
      rw [Finset.prod_pow], ← algebraMap_charpoly_comp_sub_one_eq_prod hM₂,
    show D ^ Fintype.card V₁ = ∏ _i : Fin (Fintype.card V₁), D by simp,
    ← Finset.prod_mul_distrib, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hcor := matrixCoronalAt_eq_div_charpoly_comp M₂ (markingVec μ₂ ℝ) (1 : ℝ)
  simp only [map_one] at hcor; rw [hcor]
  simp only [map_sub, map_mul, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  change D * ((_ - _ / D) * _ - _) = _; field_simp [hD]; ring
/-- Laplacian characteristic polynomial of `Γ₁ ⊛ Γ₂` over `ℝ⟮X⟯` when `G₁` is `r₁`-regular. -/
theorem charpoly_signedLapMatrix_dupAddVertexCorona (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj]
    {r₁ : ℕ} (hreg : G₁.IsRegularOfDegree r₁) (μ₁ : V₁ → ℤˣ) (G₂ : SimpleGraph V₂)
    [DecidableRel G₂.Adj] (σ₂ : G₂.EdgeLabeling ℤˣ) (μ₂ : V₂ → ℤˣ) : algebraMap ℝ[X] ℝ⟮X⟯
      (signedLapMatrix (dupAddVertexCoronaGraph G₁ G₂)
        (dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂) ℝ).charpoly =
      (∏ j : Fin (Fintype.card V₂),
          (RatFunc.X - 1 - RatFunc.C (signedLapEigenvalues G₂ σ₂ j)) ^ Fintype.card V₁) *
        ∏ i : Fin (Fintype.card V₁), ((RatFunc.X - RatFunc.C (r₁ : ℝ) -
            RatFunc.C (Fintype.card V₂ : ℝ) -
            matrixCoronalAt (signedLapMatrix G₂ σ₂ ℝ) (markingVec μ₂ ℝ) (RatFunc.X - 1)) *
          (RatFunc.X - RatFunc.C (r₁ : ℝ)) -
          RatFunc.C ((signedAdjEigenvalues G₁ (muSignature G₁ μ₁) i) ^ 2)) := by
  simpa only [signedLapMatrix_def, sub_eq_add_neg, neg_one_smul, signedLapEigenvalues_def] using
    charpoly_deg_add_smul_signedAdj_dupAddVertexCorona G₁ hreg μ₁ G₂ σ₂ μ₂ (s := -1) (by norm_num)
      (signedLapMatrix G₂ σ₂ ℝ) (isHermitian_signedLapMatrix G₂ σ₂ ℝ)
      (by simp [signedLapMatrix_def, sub_eq_add_neg])
/-- Cleared-denominator polynomial form of `charpoly_signedLapMatrix_dupAddVertexCorona` in `ℝ[X]`.
-/
theorem charpoly_signedLapMatrix_dupAddVertexCorona_poly (G₁ : SimpleGraph V₁)
    [DecidableRel G₁.Adj] {r₁ : ℕ} (hreg : G₁.IsRegularOfDegree r₁) (μ₁ : V₁ → ℤˣ)
    (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] (σ₂ : G₂.EdgeLabeling ℤˣ) (μ₂ : V₂ → ℤˣ) :
    (signedLapMatrix (dupAddVertexCoronaGraph G₁ G₂)
      (dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂) ℝ).charpoly = ∏ i : Fin (Fintype.card V₁),
      (((Polynomial.X - Polynomial.C (r₁ : ℝ) - Polynomial.C (Fintype.card V₂ : ℝ)) *
          ((signedLapMatrix G₂ σ₂ ℝ).charpoly.comp (Polynomial.X - 1)) -
          (coronalNumPoly (signedLapMatrix G₂ σ₂ ℝ) (markingVec μ₂ ℝ)).comp
            (Polynomial.X - 1)) *
        (Polynomial.X - Polynomial.C (r₁ : ℝ)) - Polynomial.C
          ((signedAdjEigenvalues G₁ (muSignature G₁ μ₁) i) ^ 2) *
          ((signedLapMatrix G₂ σ₂ ℝ).charpoly.comp (Polynomial.X - 1))) := by
  simpa only [signedLapMatrix_def, sub_eq_add_neg, neg_one_smul] using
    charpoly_deg_add_smul_signedAdj_dupAddVertexCorona_poly G₁ hreg μ₁ G₂ σ₂ μ₂ (s := -1)
      (by norm_num) (signedLapMatrix G₂ σ₂ ℝ) (isHermitian_signedLapMatrix G₂ σ₂ ℝ)
      (by simp [signedLapMatrix_def, sub_eq_add_neg])
/-- Signless Laplacian characteristic polynomial of `Γ₁ ⊛ Γ₂` over `ℝ⟮X⟯` when `G₁` is
`r₁`-regular. -/
theorem charpoly_signedSignlessLapMatrix_dupAddVertexCorona (G₁ : SimpleGraph V₁)
    [DecidableRel G₁.Adj] {r₁ : ℕ} (hreg : G₁.IsRegularOfDegree r₁) (μ₁ : V₁ → ℤˣ)
    (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] (σ₂ : G₂.EdgeLabeling ℤˣ) (μ₂ : V₂ → ℤˣ) :
    algebraMap ℝ[X] ℝ⟮X⟯ (signedSignlessLapMatrix (dupAddVertexCoronaGraph G₁ G₂)
      (dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂) ℝ).charpoly =
      (∏ j : Fin (Fintype.card V₂),
          (RatFunc.X - 1 - RatFunc.C (signedSignlessLapEigenvalues G₂ σ₂ j)) ^ Fintype.card V₁) *
        ∏ i : Fin (Fintype.card V₁), ((RatFunc.X - RatFunc.C (r₁ : ℝ) -
            RatFunc.C (Fintype.card V₂ : ℝ) -
            matrixCoronalAt (signedSignlessLapMatrix G₂ σ₂ ℝ) (markingVec μ₂ ℝ)
              (RatFunc.X - 1)) * (RatFunc.X - RatFunc.C (r₁ : ℝ)) -
          RatFunc.C ((signedAdjEigenvalues G₁ (muSignature G₁ μ₁) i) ^ 2)) := by
  simpa only [signedSignlessLapMatrix_def, one_smul, signedSignlessLapEigenvalues_def] using
    charpoly_deg_add_smul_signedAdj_dupAddVertexCorona G₁ hreg μ₁ G₂ σ₂ μ₂ (s := 1) (by norm_num)
      (signedSignlessLapMatrix G₂ σ₂ ℝ) (isHermitian_signedSignlessLapMatrix G₂ σ₂ ℝ)
      (by simp [signedSignlessLapMatrix_def])
/-- Cleared-denominator polynomial form of `charpoly_signedSignlessLapMatrix_dupAddVertexCorona` in
`ℝ[X]`. -/
theorem charpoly_signedSignlessLapMatrix_dupAddVertexCorona_poly (G₁ : SimpleGraph V₁)
    [DecidableRel G₁.Adj] {r₁ : ℕ} (hreg : G₁.IsRegularOfDegree r₁) (μ₁ : V₁ → ℤˣ)
    (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] (σ₂ : G₂.EdgeLabeling ℤˣ) (μ₂ : V₂ → ℤˣ) :
    (signedSignlessLapMatrix (dupAddVertexCoronaGraph G₁ G₂)
      (dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂) ℝ).charpoly = ∏ i : Fin (Fintype.card V₁),
      (((Polynomial.X - Polynomial.C (r₁ : ℝ) - Polynomial.C (Fintype.card V₂ : ℝ)) *
          ((signedSignlessLapMatrix G₂ σ₂ ℝ).charpoly.comp (Polynomial.X - 1)) -
          (coronalNumPoly (signedSignlessLapMatrix G₂ σ₂ ℝ) (markingVec μ₂ ℝ)).comp
            (Polynomial.X - 1)) *
        (Polynomial.X - Polynomial.C (r₁ : ℝ)) - Polynomial.C
          ((signedAdjEigenvalues G₁ (muSignature G₁ μ₁) i) ^ 2) *
          ((signedSignlessLapMatrix G₂ σ₂ ℝ).charpoly.comp (Polynomial.X - 1))) := by
  simpa only [signedSignlessLapMatrix_def, one_smul] using
    charpoly_deg_add_smul_signedAdj_dupAddVertexCorona_poly G₁ hreg μ₁ G₂ σ₂ μ₂ (s := 1)
      (by norm_num) (signedSignlessLapMatrix G₂ σ₂ ℝ)
      (isHermitian_signedSignlessLapMatrix G₂ σ₂ ℝ) (by simp [signedSignlessLapMatrix_def])

section RegularCospectral
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- Trace of the square of the real signed adjacency matrix equals the sum of vertex degrees. -/
theorem trace_sq_signedAdjMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) :
    (signedAdjMatrix G σ ℝ * signedAdjMatrix G σ ℝ).trace = ∑ u : V, (G.degree u : ℝ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply,
    ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [show ∑ v : V, signedAdjMatrix G σ ℝ u v * signedAdjMatrix G σ ℝ v u =
      ∑ _v ∈ G.neighborFinset u, (1 : ℝ) by
    rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset u)) fun v _ hv ↦ ?_]
    · refine Finset.sum_congr rfl fun v hv ↦ ?_; rw [mem_neighborFinset] at hv
      rw [signedAdjMatrix_apply_of_adj _ _ hv, signedAdjMatrix_apply_of_adj _ _ hv.symm,
        EdgeLabeling.get_comm]; exact int_unit_cast_mul_self _ ℝ
    · rw [mem_neighborFinset] at hv; rw [signedAdjMatrix_apply_of_not_adj _ _ hv, zero_mul],
    Finset.sum_const, nsmul_eq_mul, mul_one]
/-- Trace of the square of the real signed adjacency matrix equals the sum of squared eigenvalues.
-/
theorem trace_sq_signedAdjMatrix_eq_sum_sq_eigenvalues (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) : (signedAdjMatrix G σ ℝ * signedAdjMatrix G σ ℝ).trace =
      ∑ i : Fin (Fintype.card V), (signedAdjEigenvalues G σ i) ^ 2 := by
  let hA := isHermitian_signedAdjMatrix G σ ℝ
  let U : Matrix V V ℝ := hA.eigenvectorUnitary; let D := Matrix.diagonal hA.eigenvalues
  have hspec : signedAdjMatrix G σ ℝ = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  rw [show signedAdjMatrix G σ ℝ * signedAdjMatrix G σ ℝ = U * (D * D) * star U by
      rw [hspec]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (star U) U, hU, Matrix.one_mul],
    Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  simp_rw [← pow_two]
  exact Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
    _ _ fun _ ↦ rfl
/-- `A`-cospectrality of regular signed graphs implies equal order and (when nonempty) equal
degree. -/
theorem card_eq_and_degree_eq_of_areACospectral_of_isRegular {V' : Type*} [Fintype V']
    [DecidableEq V'] {G₁ : SimpleGraph V} [DecidableRel G₁.Adj] {σ₁ : G₁.EdgeLabeling ℤˣ}
    {r₁ : ℕ} (hreg₁ : G₁.IsRegularOfDegree r₁) {G₂ : SimpleGraph V'} [DecidableRel G₂.Adj]
    {σ₂ : G₂.EdgeLabeling ℤˣ} {r₂ : ℕ} (hreg₂ : G₂.IsRegularOfDegree r₂)
    (hco : AreACospectral G₁ σ₁ G₂ σ₂) :
    Fintype.card V = Fintype.card V' ∧ (Nonempty V → r₁ = r₂) := by
  obtain ⟨hcard, heig⟩ := eigenvalues₀_eq_of_charpoly_eq
    (isHermitian_signedAdjMatrix G₁ σ₁ ℝ) (isHermitian_signedAdjMatrix G₂ σ₂ ℝ)
    ((areACospectral_def _ _ _ _).mp hco)
  refine ⟨hcard, fun _ ↦ ?_⟩
  have hsum : ∑ i : Fin (Fintype.card V), (signedAdjEigenvalues G₁ σ₁ i) ^ 2 =
      ∑ i : Fin (Fintype.card V'), (signedAdjEigenvalues G₂ σ₂ i) ^ 2 :=
    Fintype.sum_equiv (finCongr hcard) _ _ fun i ↦ by simp only [signedAdjEigenvalues_def, heig i]
  rw [← trace_sq_signedAdjMatrix_eq_sum_sq_eigenvalues,
    ← trace_sq_signedAdjMatrix_eq_sum_sq_eigenvalues,
    show (signedAdjMatrix G₁ σ₁ ℝ * signedAdjMatrix G₁ σ₁ ℝ).trace =
      (Fintype.card V : ℝ) * (r₁ : ℝ) by rw [trace_sq_signedAdjMatrix]; simp [hreg₁ _],
    show (signedAdjMatrix G₂ σ₂ ℝ * signedAdjMatrix G₂ σ₂ ℝ).trace =
      (Fintype.card V' : ℝ) * (r₂ : ℝ) by rw [trace_sq_signedAdjMatrix]; simp [hreg₂ _],
    hcard] at hsum
  exact Nat.cast_injective (mul_left_cancel₀
    (Nat.cast_ne_zero.mpr (hcard ▸ Fintype.card_ne_zero)) hsum)
end RegularCospectral

private lemma coronaVertex_isEmpty_of_left {V₁ : Type*} (h : IsEmpty V₁) (V₂ : Type*) :
    IsEmpty (CoronaVertex V₁ V₂) :=
  ⟨fun x ↦ by rcases x with (u | a) | ⟨_, i⟩ <;> exact h.false (by assumption)⟩
private lemma areCospectral_deg_add_smul_left {V₁' : Type*} [Fintype V₁'] [DecidableEq V₁']
    (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] {r₁ : ℕ} (hreg₁ : G₁.IsRegularOfDegree r₁)
    (μ₁ : V₁ → ℤˣ) (G₂ : SimpleGraph V₁') [DecidableRel G₂.Adj] {r₂ : ℕ}
    (hreg₂ : G₂.IsRegularOfDegree r₂) (μ₂ : V₁' → ℤˣ) (G : SimpleGraph V₂) [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) (μ : V₂ → ℤˣ) {s : ℝ} (hs : s ^ 2 = 1) (M : Matrix V₂ V₂ ℝ)
    (hM : M.IsHermitian) (hM_eq : M = G.degMatrix ℝ + s • signedAdjMatrix G σ ℝ)
    (hco : AreACospectral G₁ (muSignature G₁ μ₁) G₂ (muSignature G₂ μ₂)) :
    ((dupAddVertexCoronaGraph G₁ G).degMatrix ℝ + s • signedAdjMatrix
        (dupAddVertexCoronaGraph G₁ G) (dupAddVertexCoronaSig G₁ μ₁ G σ μ) ℝ).charpoly =
      ((dupAddVertexCoronaGraph G₂ G).degMatrix ℝ + s • signedAdjMatrix
        (dupAddVertexCoronaGraph G₂ G) (dupAddVertexCoronaSig G₂ μ₂ G σ μ) ℝ).charpoly := by
  obtain ⟨hcard, hr⟩ := card_eq_and_degree_eq_of_areACospectral_of_isRegular hreg₁ hreg₂ hco
  by_cases hne : Nonempty V₁
  · obtain rfl := hr hne
    obtain ⟨_, heig⟩ := eigenvalues₀_eq_of_charpoly_eq
      (isHermitian_signedAdjMatrix G₁ (muSignature G₁ μ₁) ℝ)
      (isHermitian_signedAdjMatrix G₂ (muSignature G₂ μ₂) ℝ) ((areACospectral_def _ _ _ _).mp hco)
    apply RatFunc.algebraMap_injective ℝ
    rw [charpoly_deg_add_smul_signedAdj_dupAddVertexCorona G₁ hreg₁ μ₁ G σ μ hs M hM hM_eq,
      charpoly_deg_add_smul_signedAdj_dupAddVertexCorona G₂ hreg₂ μ₂ G σ μ hs M hM hM_eq,
      show (∏ j : Fin (Fintype.card V₂), (RatFunc.X - 1 - RatFunc.C (hM.eigenvalues₀ j)) ^
          Fintype.card V₁) = ∏ j : Fin (Fintype.card V₂),
          (RatFunc.X - 1 - RatFunc.C (hM.eigenvalues₀ j)) ^ Fintype.card V₁' from
        Finset.prod_congr rfl fun j _ ↦ congrArg _ hcard]
    congr 1; exact Fintype.prod_equiv (finCongr hcard) _ _ fun i ↦ by
      simp only [signedAdjEigenvalues_def, heig i]
  · have hE₁ := coronaVertex_isEmpty_of_left (not_nonempty_iff.mp hne) V₂
    have hE₂ := coronaVertex_isEmpty_of_left (Fintype.card_eq_zero_iff.mp
      (hcard.symm.trans (Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)))) V₂
    exact (@Matrix.charpoly_isEmpty _ _ _ _ _ hE₁ _).trans
      (@Matrix.charpoly_isEmpty _ _ _ _ _ hE₂ _).symm
private lemma areCospectral_deg_add_smul_right {V₂' : Type*} [Fintype V₂'] [DecidableEq V₂']
    (G : SimpleGraph V₁) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (μ : V₁ → ℤˣ) (G₁ : SimpleGraph V₂) [DecidableRel G₁.Adj] (σ₁ : G₁.EdgeLabeling ℤˣ)
    (μ₁ : V₂ → ℤˣ) (G₂ : SimpleGraph V₂') [DecidableRel G₂.Adj] (σ₂ : G₂.EdgeLabeling ℤˣ)
    (μ₂ : V₂' → ℤˣ) {s : ℝ} (hs : s ^ 2 = 1) (M₁ : Matrix V₂ V₂ ℝ) (hM₁ : M₁.IsHermitian)
    (hM₁_eq : M₁ = G₁.degMatrix ℝ + s • signedAdjMatrix G₁ σ₁ ℝ) (M₂ : Matrix V₂' V₂' ℝ)
    (hM₂ : M₂.IsHermitian) (hM₂_eq : M₂ = G₂.degMatrix ℝ + s • signedAdjMatrix G₂ σ₂ ℝ)
    (hco : M₁.charpoly = M₂.charpoly)
    (hcor : matrixCoronal M₁ (markingVec μ₁ ℝ) = matrixCoronal M₂ (markingVec μ₂ ℝ)) :
    ((dupAddVertexCoronaGraph G G₁).degMatrix ℝ + s • signedAdjMatrix
        (dupAddVertexCoronaGraph G G₁) (dupAddVertexCoronaSig G μ G₁ σ₁ μ₁) ℝ).charpoly =
      ((dupAddVertexCoronaGraph G G₂).degMatrix ℝ + s • signedAdjMatrix
        (dupAddVertexCoronaGraph G G₂) (dupAddVertexCoronaSig G μ G₂ σ₂ μ₂) ℝ).charpoly := by
  obtain ⟨hcard, heig⟩ := eigenvalues₀_eq_of_charpoly_eq hM₁ hM₂ hco
  have hcor1 := matrixCoronalAt_eq_of_matrixCoronal_eq hcor 1; simp only [map_one] at hcor1
  apply RatFunc.algebraMap_injective ℝ
  rw [charpoly_deg_add_smul_signedAdj_dupAddVertexCorona G hreg μ G₁ σ₁ μ₁ hs M₁ hM₁ hM₁_eq,
    charpoly_deg_add_smul_signedAdj_dupAddVertexCorona G hreg μ G₂ σ₂ μ₂ hs M₂ hM₂ hM₂_eq, hcor1,
    show ∏ i : Fin (Fintype.card V₁), ((RatFunc.X - RatFunc.C (r : ℝ) -
        RatFunc.C (Fintype.card V₂ : ℝ) -
        matrixCoronalAt M₂ (markingVec μ₂ ℝ) (RatFunc.X - 1)) * (RatFunc.X - RatFunc.C (r : ℝ)) -
        RatFunc.C ((signedAdjEigenvalues G (muSignature G μ) i) ^ 2)) =
      ∏ i : Fin (Fintype.card V₁), ((RatFunc.X - RatFunc.C (r : ℝ) -
        RatFunc.C (Fintype.card V₂' : ℝ) -
        matrixCoronalAt M₂ (markingVec μ₂ ℝ) (RatFunc.X - 1)) * (RatFunc.X - RatFunc.C (r : ℝ)) -
        RatFunc.C ((signedAdjEigenvalues G (muSignature G μ) i) ^ 2)) from
      Finset.prod_congr rfl fun i _ ↦ by rw [hcard]]
  congr 1; exact Fintype.prod_equiv (finCongr hcard) _ _ fun j ↦ by simp [heig j]
/-- `L`-cospectrality of `Γ₁ ⊛ Γ` and `Γ₂ ⊛ Γ` when `Γ₁, Γ₂` are regular and `Γ_{1μ}, Γ_{2μ}`
are `A`-cospectral. -/
theorem areLCospectral_dupAddVertexCorona_left {V₁' : Type*} [Fintype V₁'] [DecidableEq V₁']
    (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] {r₁ : ℕ} (hreg₁ : G₁.IsRegularOfDegree r₁)
    (μ₁ : V₁ → ℤˣ) (G₂ : SimpleGraph V₁') [DecidableRel G₂.Adj] {r₂ : ℕ}
    (hreg₂ : G₂.IsRegularOfDegree r₂) (μ₂ : V₁' → ℤˣ) (G : SimpleGraph V₂) [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) (μ : V₂ → ℤˣ)
    (hco : AreACospectral G₁ (muSignature G₁ μ₁) G₂ (muSignature G₂ μ₂)) :
    AreLCospectral (dupAddVertexCoronaGraph G₁ G) (dupAddVertexCoronaSig G₁ μ₁ G σ μ)
      (dupAddVertexCoronaGraph G₂ G) (dupAddVertexCoronaSig G₂ μ₂ G σ μ) := by
  simpa only [areLCospectral_def, signedLapMatrix_def, sub_eq_add_neg, neg_one_smul] using
    areCospectral_deg_add_smul_left G₁ hreg₁ μ₁ G₂ hreg₂ μ₂ G σ μ (s := -1) (by norm_num)
      (signedLapMatrix G σ ℝ) (isHermitian_signedLapMatrix G σ ℝ)
      (by simp [signedLapMatrix_def, sub_eq_add_neg]) hco
/-- Canonical-marking `L`-cospectrality of `Γ₁ ⊛ Γ` and `Γ₂ ⊛ Γ`. -/
theorem areLCospectral_canonicalDupAddVertexCorona_left {V₁' : Type*} [Fintype V₁']
    [DecidableEq V₁'] (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] {r₁ : ℕ}
    (hreg₁ : G₁.IsRegularOfDegree r₁) (σ₁ : G₁.EdgeLabeling ℤˣ) (G₂ : SimpleGraph V₁')
    [DecidableRel G₂.Adj] {r₂ : ℕ} (hreg₂ : G₂.IsRegularOfDegree r₂) (σ₂ : G₂.EdgeLabeling ℤˣ)
    (G : SimpleGraph V₂) [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ)
    (hco : AreACospectral G₁ (canonicalMuSignature G₁ σ₁) G₂ (canonicalMuSignature G₂ σ₂)) :
    AreLCospectral (dupAddVertexCoronaGraph G₁ G) (canonicalDupAddVertexCoronaSig G₁ σ₁ G σ)
      (dupAddVertexCoronaGraph G₂ G) (canonicalDupAddVertexCoronaSig G₂ σ₂ G σ) :=
  areLCospectral_dupAddVertexCorona_left G₁ hreg₁ (canonicalMarking G₁ σ₁) G₂ hreg₂
    (canonicalMarking G₂ σ₂) G σ (canonicalMarking G σ) hco
/-- `L`-cospectrality of `Γ ⊛ Γ₁` and `Γ ⊛ Γ₂` when `Γ` is regular and `Γ₁, Γ₂` are
`L`-cospectral with equal signed `L`-coronals. -/
theorem areLCospectral_dupAddVertexCorona_right {V₂' : Type*} [Fintype V₂'] [DecidableEq V₂']
    (G : SimpleGraph V₁) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (μ : V₁ → ℤˣ) (G₁ : SimpleGraph V₂) [DecidableRel G₁.Adj] (σ₁ : G₁.EdgeLabeling ℤˣ)
    (μ₁ : V₂ → ℤˣ) (G₂ : SimpleGraph V₂') [DecidableRel G₂.Adj] (σ₂ : G₂.EdgeLabeling ℤˣ)
    (μ₂ : V₂' → ℤˣ) (hco : AreLCospectral G₁ σ₁ G₂ σ₂)
    (hcor : signedLapCoronal G₁ σ₁ μ₁ = signedLapCoronal G₂ σ₂ μ₂) :
    AreLCospectral (dupAddVertexCoronaGraph G G₁) (dupAddVertexCoronaSig G μ G₁ σ₁ μ₁)
      (dupAddVertexCoronaGraph G G₂) (dupAddVertexCoronaSig G μ G₂ σ₂ μ₂) := by
  simpa only [areLCospectral_def, signedLapMatrix_def, sub_eq_add_neg, neg_one_smul] using
    areCospectral_deg_add_smul_right G hreg μ G₁ σ₁ μ₁ G₂ σ₂ μ₂ (s := -1) (by norm_num)
      (signedLapMatrix G₁ σ₁ ℝ) (isHermitian_signedLapMatrix G₁ σ₁ ℝ)
      (by simp [signedLapMatrix_def, sub_eq_add_neg])
      (signedLapMatrix G₂ σ₂ ℝ) (isHermitian_signedLapMatrix G₂ σ₂ ℝ)
      (by simp [signedLapMatrix_def, sub_eq_add_neg]) ((areLCospectral_def _ _ _ _).mp hco) hcor
/-- Canonical-marking `L`-cospectrality of `Γ ⊛ Γ₁` and `Γ ⊛ Γ₂`. -/
theorem areLCospectral_canonicalDupAddVertexCorona_right {V₂' : Type*} [Fintype V₂']
    [DecidableEq V₂'] (G : SimpleGraph V₁) [DecidableRel G.Adj] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (σ : G.EdgeLabeling ℤˣ) (G₁ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] (σ₁ : G₁.EdgeLabeling ℤˣ) (G₂ : SimpleGraph V₂') [DecidableRel G₂.Adj]
    (σ₂ : G₂.EdgeLabeling ℤˣ) (hco : AreLCospectral G₁ σ₁ G₂ σ₂)
    (hcor : canonicalLapCoronal G₁ σ₁ = canonicalLapCoronal G₂ σ₂) :
    AreLCospectral (dupAddVertexCoronaGraph G G₁) (canonicalDupAddVertexCoronaSig G σ G₁ σ₁)
      (dupAddVertexCoronaGraph G G₂) (canonicalDupAddVertexCoronaSig G σ G₂ σ₂) :=
  areLCospectral_dupAddVertexCorona_right G hreg (canonicalMarking G σ) G₁ σ₁
    (canonicalMarking G₁ σ₁) G₂ σ₂ (canonicalMarking G₂ σ₂) hco hcor
/-- `Q`-cospectrality of `Γ₁ ⊛ Γ` and `Γ₂ ⊛ Γ` when `Γ₁, Γ₂` are regular and `Γ_{1μ}, Γ_{2μ}`
are `A`-cospectral. -/
theorem areQCospectral_dupAddVertexCorona_left {V₁' : Type*} [Fintype V₁'] [DecidableEq V₁']
    (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] {r₁ : ℕ} (hreg₁ : G₁.IsRegularOfDegree r₁)
    (μ₁ : V₁ → ℤˣ) (G₂ : SimpleGraph V₁') [DecidableRel G₂.Adj] {r₂ : ℕ}
    (hreg₂ : G₂.IsRegularOfDegree r₂) (μ₂ : V₁' → ℤˣ) (G : SimpleGraph V₂) [DecidableRel G.Adj]
    (σ : G.EdgeLabeling ℤˣ) (μ : V₂ → ℤˣ)
    (hco : AreACospectral G₁ (muSignature G₁ μ₁) G₂ (muSignature G₂ μ₂)) :
    AreQCospectral (dupAddVertexCoronaGraph G₁ G) (dupAddVertexCoronaSig G₁ μ₁ G σ μ)
      (dupAddVertexCoronaGraph G₂ G) (dupAddVertexCoronaSig G₂ μ₂ G σ μ) := by
  simpa only [areQCospectral_def, signedSignlessLapMatrix_def, one_smul] using
    areCospectral_deg_add_smul_left G₁ hreg₁ μ₁ G₂ hreg₂ μ₂ G σ μ (s := 1) (by norm_num)
      (signedSignlessLapMatrix G σ ℝ) (isHermitian_signedSignlessLapMatrix G σ ℝ)
      (by simp [signedSignlessLapMatrix_def]) hco
/-- Canonical-marking `Q`-cospectrality of `Γ₁ ⊛ Γ` and `Γ₂ ⊛ Γ`. -/
theorem areQCospectral_canonicalDupAddVertexCorona_left {V₁' : Type*} [Fintype V₁']
    [DecidableEq V₁'] (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] {r₁ : ℕ}
    (hreg₁ : G₁.IsRegularOfDegree r₁) (σ₁ : G₁.EdgeLabeling ℤˣ) (G₂ : SimpleGraph V₁')
    [DecidableRel G₂.Adj] {r₂ : ℕ} (hreg₂ : G₂.IsRegularOfDegree r₂) (σ₂ : G₂.EdgeLabeling ℤˣ)
    (G : SimpleGraph V₂) [DecidableRel G.Adj] (σ : G.EdgeLabeling ℤˣ)
    (hco : AreACospectral G₁ (canonicalMuSignature G₁ σ₁) G₂ (canonicalMuSignature G₂ σ₂)) :
    AreQCospectral (dupAddVertexCoronaGraph G₁ G) (canonicalDupAddVertexCoronaSig G₁ σ₁ G σ)
      (dupAddVertexCoronaGraph G₂ G) (canonicalDupAddVertexCoronaSig G₂ σ₂ G σ) :=
  areQCospectral_dupAddVertexCorona_left G₁ hreg₁ (canonicalMarking G₁ σ₁) G₂ hreg₂
    (canonicalMarking G₂ σ₂) G σ (canonicalMarking G σ) hco
/-- `Q`-cospectrality of `Γ ⊛ Γ₁` and `Γ ⊛ Γ₂` when `Γ` is regular and `Γ₁, Γ₂` are
`Q`-cospectral with equal signed `Q`-coronals. -/
theorem areQCospectral_dupAddVertexCorona_right {V₂' : Type*} [Fintype V₂'] [DecidableEq V₂']
    (G : SimpleGraph V₁) [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r)
    (μ : V₁ → ℤˣ) (G₁ : SimpleGraph V₂) [DecidableRel G₁.Adj] (σ₁ : G₁.EdgeLabeling ℤˣ)
    (μ₁ : V₂ → ℤˣ) (G₂ : SimpleGraph V₂') [DecidableRel G₂.Adj] (σ₂ : G₂.EdgeLabeling ℤˣ)
    (μ₂ : V₂' → ℤˣ) (hco : AreQCospectral G₁ σ₁ G₂ σ₂)
    (hcor : signedSignlessLapCoronal G₁ σ₁ μ₁ = signedSignlessLapCoronal G₂ σ₂ μ₂) :
    AreQCospectral (dupAddVertexCoronaGraph G G₁) (dupAddVertexCoronaSig G μ G₁ σ₁ μ₁)
      (dupAddVertexCoronaGraph G G₂) (dupAddVertexCoronaSig G μ G₂ σ₂ μ₂) := by
  simpa only [areQCospectral_def, signedSignlessLapMatrix_def, one_smul] using
    areCospectral_deg_add_smul_right G hreg μ G₁ σ₁ μ₁ G₂ σ₂ μ₂ (s := 1) (by norm_num)
      (signedSignlessLapMatrix G₁ σ₁ ℝ) (isHermitian_signedSignlessLapMatrix G₁ σ₁ ℝ)
      (by simp [signedSignlessLapMatrix_def])
      (signedSignlessLapMatrix G₂ σ₂ ℝ) (isHermitian_signedSignlessLapMatrix G₂ σ₂ ℝ)
      (by simp [signedSignlessLapMatrix_def]) ((areQCospectral_def _ _ _ _).mp hco) hcor
/-- Canonical-marking `Q`-cospectrality of `Γ ⊛ Γ₁` and `Γ ⊛ Γ₂`. -/
theorem areQCospectral_canonicalDupAddVertexCorona_right {V₂' : Type*} [Fintype V₂']
    [DecidableEq V₂'] (G : SimpleGraph V₁) [DecidableRel G.Adj] {r : ℕ}
    (hreg : G.IsRegularOfDegree r) (σ : G.EdgeLabeling ℤˣ) (G₁ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] (σ₁ : G₁.EdgeLabeling ℤˣ) (G₂ : SimpleGraph V₂') [DecidableRel G₂.Adj]
    (σ₂ : G₂.EdgeLabeling ℤˣ) (hco : AreQCospectral G₁ σ₁ G₂ σ₂)
    (hcor : canonicalSignlessLapCoronal G₁ σ₁ = canonicalSignlessLapCoronal G₂ σ₂) :
    AreQCospectral (dupAddVertexCoronaGraph G G₁) (canonicalDupAddVertexCoronaSig G σ G₁ σ₁)
      (dupAddVertexCoronaGraph G G₂) (canonicalDupAddVertexCoronaSig G σ G₂ σ₂) :=
  areQCospectral_dupAddVertexCorona_right G hreg (canonicalMarking G σ) G₁ σ₁
    (canonicalMarking G₁ σ₁) G₂ σ₂ (canonicalMarking G₂ σ₂) hco hcor
end LQSpectra

end Papers.arxiv_2312_12843
