/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted from: Shikui Shang, "The unimodular equivalence of sublattices in an n-dimensional
   lattice", arXiv:2310.12519 (2023-10-19), https://arxiv.org/abs/2310.12519. Copyright (c)
   2023 Shikui Shang (retained under CC BY 4.0), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original author is implied.
-/

public import PaperLib.NumberTheory.GeometryOfNumbers.LLLReduction
public import Mathlib.Algebra.Module.ZLattice.Covolume

import TauCeti.LinearAlgebra.FreeModule.CardQuotient
import TauCeti.LinearAlgebra.FreeModule.Int
import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Existence
import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Unique
import TauCeti.LinearAlgebra.Matrix.Range

/-!
# Foundations for Unimodular Equivalence of Sublattices

Foundational definitions and structural bijections for sublattices of a full Euclidean lattice
$\Lambda$ in a finite-dimensional real normed or inner product space $E$:

1. **Row-style upper Hermite normal form and Smith normal form**: `Matrix.IsRowHNF`,
   `Matrix.rowLattice`, `Matrix.HNFSet`, existence and uniqueness of row-HNF representatives for
   finite-index submodules of $\mathbb{Z}^n$, together with `Matrix.IsSNF` and `Matrix.SNFSet`.
2. **Sublattices, index, and covolume**: `ZLattice.Sublattice`, its finite index
   `ZLattice.Sublattice.index`, the covolume identity
   $\mathrm{covolume}(\Lambda^*) = [\Lambda : \Lambda^*] \cdot \mathrm{covolume}(\Lambda)$, and
   coordinate transfer `ZLattice.Sublattice.equivOfBasis`.
3. **Unimodular equivalence**: `ZLattice.Sublattice.UnimodularEquiv`, proving that every
   $\mathbb{R}$-linear automorphism preserving $\Lambda$ restricts to a $\mathbb{Z}$-linear
   automorphism of $\Lambda$, giving setoids on sublattices and fixed-index sublattices, index
   invariance, and equivalence with two-sided $\mathrm{GL}_n(\mathbb{Z})$ matrix equivalence.
4. **Partitions, counting functions, Baake's formula, Siegel's bound, and co-cyclicity**:
   `ZLattice.PartitionTuple`, `ZLattice.partitionTupleCount`, `ZLattice.sublatticeEquivHNF`,
   `ZLattice.sublatticeCount`, `ZLattice.unimodularClassCount`, Baake's formula `(1.1)`,
   Siegel's bound $f_n(m) \le m^{n^2}$, and `ZLattice.Sublattice.IsCocyclic`.

## Main declarations

* `Matrix.IsRowHNF`, `Matrix.isRowHNF_def`, `Matrix.isRowHNF_iff`, `Matrix.rowLattice`,
  `Matrix.rowLattice_def`, `Matrix.mem_rowLattice_iff`, `Matrix.rowLattice_eq_span_rows`,
  `Matrix.rowLattice_gl_mul`, `Matrix.HNFSet`, `Matrix.hnfSetEquivSubmodule`, `Matrix.IsSNF`,
  `Matrix.isSNF_def`, `Matrix.isSNF_iff`, `Matrix.SNFSet`.
* `ZLattice.Sublattice`, `ZLattice.Sublattice.index`, `ZLattice.Sublattice.index_pos`,
  `ZLattice.Sublattice.finite_quotient`, `ZLattice.Sublattice.index_eq_card`,
  `ZLattice.Sublattice.index_eq_relIndex`, `ZLattice.Sublattice.covolume_eq_index_mul_covolume`,
  `ZLattice.Sublattice.equivOfBasis`.
* `ZLattice.Sublattice.UnimodularEquiv`, `ZLattice.Sublattice.unimodularEquiv_def`,
  `ZLattice.Sublattice.linearEquivOfMapEq`, `ZLattice.Sublattice.restrictEquivOfMapEq`,
  `ZLattice.Sublattice.equivalence_unimodularEquiv`, `ZLattice.unimodularSetoid`,
  `ZLattice.Sublattice.UnimodularEquiv.index_eq`,
  `ZLattice.Sublattice.unimodularEquiv_iff_exists_gl_mul_mul`.
* `ZLattice.PartitionTuple`, `ZLattice.partitionTupleCount`, `ZLattice.sublatticeEquivHNF`,
  `ZLattice.sublatticeCount`, `ZLattice.unimodularClassCount`, `ZLattice.intSublatticeCount`,
  `ZLattice.sublatticeCount_eq_intSublatticeCount`, `ZLattice.divisorTuples`,
  `ZLattice.intSublatticeCount_eq_sum_divisorTuples`,
  `ZLattice.sublatticeCount_eq_sum_divisorTuples`, `ZLattice.intSublatticeCount_le_pow_sq`,
  `ZLattice.sublatticeCount_le_pow_sq`, `ZLattice.Sublattice.IsCocyclic`,
  `ZLattice.Sublattice.isCocyclic_iff_exists_add`.

## Source correspondence

Corresponds to `main.tex`:
* Section 1: `ZLattice.Sublattice`, `ZLattice.Sublattice.index`,
  `ZLattice.Sublattice.covolume_eq_index_mul_covolume`, `ZLattice.Sublattice.UnimodularEquiv`,
  `ZLattice.sublatticeCount`, `ZLattice.unimodularClassCount`,
  `ZLattice.sublatticeCount_le_pow_sq`, `ZLattice.sublatticeCount_eq_sum_divisorTuples`,
  `ZLattice.PartitionTuple`, `ZLattice.partitionTupleCount`, `ZLattice.Sublattice.IsCocyclic`,
  `ZLattice.Sublattice.isCocyclic_iff_exists_add`.
* Section 2.2: `Matrix.IsRowHNF`, `Matrix.rowLattice`, `Matrix.HNFSet`,
  `ZLattice.sublatticeEquivHNF`, `Matrix.IsSNF`, `Matrix.SNFSet`.
-/

@[expose] public section

namespace Papers.arxiv_2310_12519

open Finset
open scoped _root_.Matrix

namespace Matrix
open _root_.Matrix

/-! ## Row-Style Upper Hermite Normal Form and Row Lattices -/

section RowHNF

variable {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ}

/-- A square integer matrix `H` is in *row-style upper Hermite normal form* if its transpose is
in lower-triangular column Hermite normal form. -/
def IsRowHNF (H : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  Hᵀ.IsLowerHermiteNormalForm

/-- Definitional equation unfolding `Matrix.IsRowHNF`. -/
theorem isRowHNF_def (H : Matrix (Fin n) (Fin n) ℤ) :
    (Matrix.IsRowHNF H) = Hᵀ.IsLowerHermiteNormalForm :=
  rfl

/-- Characterization of row-style upper Hermite normal form in terms of entries. -/
@[simp, grind =]
theorem isRowHNF_iff (H : Matrix (Fin n) (Fin n) ℤ) :
    (Matrix.IsRowHNF H) ↔
      H.IsUpperTriangular ∧ (∀ i, 0 < H i i) ∧ (∀ i j, i < j → 0 ≤ H i j) ∧
        ∀ i j, i < j → H i j < H j j := by
  rw [isRowHNF_def, isLowerHermiteNormalForm_iff]
  exact ⟨fun ⟨htri, hdiag, hnonneg, hlt⟩ ↦ ⟨fun i j hij ↦ htri (OrderDual.toDual_lt_toDual.mpr hij),
      hdiag, fun i j hij ↦ hnonneg j i hij, fun i j hij ↦ hlt j i hij⟩,
    fun ⟨htri, hdiag, hnonneg, hlt⟩ ↦ ⟨fun i j hij ↦ htri (OrderDual.toDual_lt_toDual.mp hij),
      hdiag, fun i j hij ↦ hnonneg j i hij, fun i j hij ↦ hlt j i hij⟩⟩

namespace IsRowHNF

/-- The identity matrix is in row-style upper Hermite normal form. -/
theorem one : (Matrix.IsRowHNF (1 : Matrix (Fin n) (Fin n) ℤ)) := by
  rw [isRowHNF_def, Matrix.transpose_one]
  exact IsLowerHermiteNormalForm.one

/-- A row-style upper HNF matrix is upper triangular. -/
theorem isUpperTriangular (hH : (Matrix.IsRowHNF H)) : H.IsUpperTriangular :=
  (isRowHNF_iff H).mp hH |>.1

/-- Diagonal entries of a row-style upper HNF matrix are strictly positive. -/
theorem diag_pos (hH : (Matrix.IsRowHNF H)) (i : Fin n) : 0 < H i i :=
  (isRowHNF_iff H).mp hH |>.2.1 i

/-- Strictly upper-triangular entries of a row-style upper HNF matrix are nonnegative. -/
theorem nonneg_of_lt (hH : (Matrix.IsRowHNF H)) {i j : Fin n} (hij : i < j) : 0 ≤ H i j :=
  (isRowHNF_iff H).mp hH |>.2.2.1 i j hij

/-- Strictly upper-triangular entries of a row-style upper HNF matrix are bounded by their column
diagonal. -/
theorem lt_diag_of_lt (hH : (Matrix.IsRowHNF H)) {i j : Fin n} (hij : i < j) : H i j < H j j :=
  (isRowHNF_iff H).mp hH |>.2.2.2 i j hij

/-- The determinant of a row-style upper HNF matrix equals the product of its diagonal entries. -/
theorem det_eq_prod_diag (hH : (Matrix.IsRowHNF H)) : H.det = ∏ i, H i i :=
  det_of_isUpperTriangular (Matrix.IsRowHNF.isUpperTriangular hH)

/-- Every row-style upper HNF matrix has strictly positive determinant. -/
theorem det_pos (hH : (Matrix.IsRowHNF H)) : 0 < H.det :=
  (Matrix.IsRowHNF.det_eq_prod_diag hH) ▸ Finset.prod_pos fun i _ ↦ (Matrix.IsRowHNF.diag_pos hH) i

/-- Every row-style upper HNF matrix has nonzero determinant. -/
theorem det_ne_zero (hH : (Matrix.IsRowHNF H)) : H.det ≠ 0 :=
  (Matrix.IsRowHNF.det_pos hH).ne'

/-- Every entry of a row-style upper HNF matrix is nonnegative. -/
theorem entry_nonneg (hH : (Matrix.IsRowHNF H)) (i j : Fin n) : 0 ≤ H i j := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact (Matrix.IsRowHNF.nonneg_of_lt hH) hij
  · exact ((Matrix.IsRowHNF.diag_pos hH) i).le
  · rw [(Matrix.IsRowHNF.isUpperTriangular hH) hij]

/-- Each diagonal entry of a row-style upper HNF matrix is at most its determinant. -/
theorem diag_le_det (hH : (Matrix.IsRowHNF H)) (i : Fin n) : H i i ≤ H.det := by
  rw [(Matrix.IsRowHNF.det_eq_prod_diag hH),
    ← Finset.mul_prod_erase Finset.univ (fun k ↦ H k k) (Finset.mem_univ i)]
  have hpos : 1 ≤ ∏ k ∈ Finset.univ.erase i, H k k := by
    have : 0 < ∏ k ∈ Finset.univ.erase i, H k k :=
      Finset.prod_pos fun k _ ↦ (Matrix.IsRowHNF.diag_pos hH) k
    omega
  exact le_mul_of_one_le_right ((Matrix.IsRowHNF.diag_pos hH) i).le hpos

/-- Every entry of a row-style upper HNF matrix is at most its determinant. -/
theorem entry_le_det (hH : (Matrix.IsRowHNF H)) (i j : Fin n) : H i j ≤ H.det := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact ((Matrix.IsRowHNF.lt_diag_of_lt hH) hij).le.trans ((Matrix.IsRowHNF.diag_le_det hH) j)
  · exact (Matrix.IsRowHNF.diag_le_det hH) i
  · rw [(Matrix.IsRowHNF.isUpperTriangular hH) hij]; exact (Matrix.IsRowHNF.det_pos hH).le
end IsRowHNF
end RowHNF

section RowLattice

variable {m n : ℕ}

/-- The `ℤ`-submodule of `Fin n → ℤ` generated by the rows of `H : Matrix (Fin m) (Fin n) ℤ`. -/
def rowLattice (H : Matrix (Fin m) (Fin n) ℤ) : Submodule ℤ (Fin n → ℤ) :=
  LinearMap.range Hᵀ.mulVecLin

/-- Definitional equation unfolding `Matrix.rowLattice`. -/
theorem rowLattice_def (H : Matrix (Fin m) (Fin n) ℤ) :
    (Matrix.rowLattice H) = LinearMap.range Hᵀ.mulVecLin :=
  rfl

/-- An integer vector lies in `H.rowLattice` iff it is a `ℤ`-combination of the rows of `H`. -/
@[simp, grind =]
theorem mem_rowLattice_iff (H : Matrix (Fin m) (Fin n) ℤ) (v : Fin n → ℤ) :
    v ∈ (Matrix.rowLattice H) ↔ ∃ c : Fin m → ℤ, c ᵥ* H = v := by
  simp [rowLattice_def]

/-- Membership in `H.rowLattice` written via `Hᵀ *ᵥ c`. -/
theorem mem_rowLattice_iff_mulVec (H : Matrix (Fin m) (Fin n) ℤ) (v : Fin n → ℤ) :
    v ∈ (Matrix.rowLattice H) ↔ ∃ c : Fin m → ℤ, Hᵀ *ᵥ c = v := by
  simp only [rowLattice_def, LinearMap.mem_range, mulVecLin_apply]

/-- `H.rowLattice` is the `ℤ`-span of the rows of `H`. -/
theorem rowLattice_eq_span_rows (H : Matrix (Fin m) (Fin n) ℤ) :
    (Matrix.rowLattice H) = Submodule.span ℤ (Set.range H.row) := by
  rw [rowLattice_def, Matrix.range_mulVecLin, Matrix.col_transpose]

/-- Left multiplication by a unimodular matrix preserves `Matrix.rowLattice`. -/
@[simp]
theorem rowLattice_gl_mul (U : GL (Fin m) ℤ) (H : Matrix (Fin m) (Fin n) ℤ) :
    (Matrix.rowLattice ((U : Matrix (Fin m) (Fin m) ℤ) * H)) = (Matrix.rowLattice H) := by
  ext v
  simp only [mem_rowLattice_iff]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c ᵥ* (U : Matrix (Fin m) (Fin m) ℤ), by rwa [vecMul_vecMul]⟩,
    fun ⟨c, hc⟩ ↦ ⟨c ᵥ* (↑U⁻¹ : Matrix (Fin m) (Fin m) ℤ), ?_⟩⟩
  rw [vecMul_vecMul, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.one_mul, hc]

/-- The row lattice of the identity matrix is `⊤`. -/
@[simp]
theorem rowLattice_one : (Matrix.rowLattice (1 : Matrix (Fin n) (Fin n) ℤ)) = ⊤ := by
  simp [rowLattice_def]

/-- Right multiplication by `V ∈ GL_n(ℤ)` pushes forward `H.rowLattice` by `Vᵀ.mulVecLin`. -/
theorem rowLattice_mul_gl_eq_map (H : Matrix (Fin m) (Fin n) ℤ) (V : GL (Fin n) ℤ) :
    (Matrix.rowLattice (H * (V : Matrix (Fin n) (Fin n) ℤ))) =
      (Matrix.rowLattice H).map (V : Matrix (Fin n) (Fin n) ℤ)ᵀ.mulVecLin := by
  ext v
  simp only [rowLattice_def, LinearMap.mem_range, mulVecLin_apply, transpose_mul,
    ← mulVec_mulVec, Submodule.mem_map, exists_exists_eq_and]

/-- The subgroup index of `H.rowLattice` in `Fin n → ℤ` equals `|det H|` when `det H ≠ 0`. -/
theorem index_rowLattice_eq_natAbs_det {H : Matrix (Fin n) (Fin n) ℤ} (hH : H.det ≠ 0) :
    (Matrix.rowLattice H).toAddSubgroup.index = H.det.natAbs := by
  let _ := hH
  rw [rowLattice_def,
    LinearMap.index_range_eq_natAbs_det_toMatrix (Pi.basisFun ℤ (Fin n))
      (Pi.basisFun ℤ (Fin n)) Hᵀ.mulVecLin]
  have hmat : LinearMap.toMatrix (Pi.basisFun ℤ (Fin n)) (Pi.basisFun ℤ (Fin n)) Hᵀ.mulVecLin =
      Hᵀ := by ext i j; simp
  rw [hmat, det_transpose]

/-- A square integer matrix of nonzero determinant generates a finite-index row lattice. -/
theorem finiteIndex_rowLattice_of_det_ne_zero {H : Matrix (Fin n) (Fin n) ℤ} (hH : H.det ≠ 0) :
    (Matrix.rowLattice H).toAddSubgroup.FiniteIndex :=
  ⟨by rw [index_rowLattice_eq_natAbs_det hH]; exact Int.natAbs_ne_zero.mpr hH⟩

/-- If `H.rowLattice` has finite index in `Fin n → ℤ`, then `H.det ≠ 0`. -/
theorem det_ne_zero_of_finiteIndex_rowLattice {H : Matrix (Fin n) (Fin n) ℤ}
    (hfin : (Matrix.rowLattice H).toAddSubgroup.FiniteIndex) : H.det ≠ 0 := fun h0 ↦ by
  have hfin_q : Finite ((Fin n → ℤ) ⧸ (Matrix.rowLattice H)) :=
    AddSubgroup.finite_quotient_of_finiteIndex (H := (Matrix.rowLattice H).toAddSubgroup)
  have hinf : Infinite ((Fin n → ℤ) ⧸ (Matrix.rowLattice H)) :=
    LinearMap.infinite_quotient_range_of_det_eq_zero (f := Hᵀ.mulVecLin) (by
      rw [← Matrix.toLin'_apply', LinearMap.det_toLin', det_transpose]
      exact h0)
  exact @not_finite _ hinf hfin_q

/-- Two nonsingular square integer matrices with the same row lattice lie in the same left
`GL_n(ℤ)`-orbit. -/
theorem exists_gl_mul_eq_of_rowLattice_eq {A B : Matrix (Fin n) (Fin n) ℤ}
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) (hAB : (Matrix.rowLattice A) = (Matrix.rowLattice B)) :
    ∃ U : GL (Fin n) ℤ, (U : Matrix (Fin n) (Fin n) ℤ) * A = B := by
  obtain ⟨W, hW⟩ := exists_mul_eq_of_range_le fun j : Fin n ↦ by
    rw [← rowLattice_def, hAB, rowLattice_def]; exact Bᵀ.col_mem_range_mulVecLin j
  obtain ⟨W', hW'⟩ := exists_mul_eq_of_range_le fun j : Fin n ↦ by
    rw [← rowLattice_def, ← hAB, rowLattice_def]; exact Aᵀ.col_mem_range_mulVecLin j
  have inj_of {M : Matrix (Fin n) (Fin n) ℤ} (hM : M.det ≠ 0) : Function.Injective Mᵀ.mulVec :=
    fun x₁ x₂ h ↦ sub_eq_zero.mp <| eq_zero_of_mulVec_eq_zero (by simpa using hM)
      ((mulVec_sub Mᵀ x₁ x₂).trans (sub_eq_zero.mpr h))
  have hWW' : W * W' = 1 :=
    mul_left_cancel_of_mulVec_injective (inj_of hA)
      (by rw [← Matrix.mul_assoc, hW, hW', Matrix.mul_one])
  have hW'W : W' * W = 1 :=
    mul_left_cancel_of_mulVec_injective (inj_of hB)
      (by rw [← Matrix.mul_assoc, hW', hW, Matrix.mul_one])
  refine ⟨⟨Wᵀ, W'ᵀ, by rw [← transpose_mul, hW'W, transpose_one],
    by rw [← transpose_mul, hWW', transpose_one]⟩, ?_⟩
  change Wᵀ * A = B
  rw [← transpose_transpose (Wᵀ * A), transpose_mul, transpose_transpose, hW, transpose_transpose]
end RowLattice

/-! ### Existence and Uniqueness of Row-Style Upper HNF -/

section RowHNFExistenceUnique

private noncomputable def revLinearEquiv (n : ℕ) : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) :=
  LinearEquiv.funCongrLeft ℤ ℤ Fin.revPerm

private lemma range_mulVecLin_submatrix_rev {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) :
    LinearMap.range (Hᵀ.submatrix Fin.rev Fin.rev).mulVecLin =
      (Matrix.rowLattice H).map (revLinearEquiv n : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ)) := by
  have hsum (c : Fin n → ℤ) (i : Fin n) :
      ∑ j, H j.rev i.rev * c j = ∑ j, H j i.rev * c j.rev := by
    simpa [Fin.revPerm_apply] using
      (Equiv.sum_comp Fin.revPerm (fun j ↦ H j i.rev * c j.rev))
  ext v
  simp only [LinearMap.mem_range, mulVecLin_apply, Submodule.mem_map, mem_rowLattice_iff_mulVec,
    LinearEquiv.coe_coe, revLinearEquiv]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨Hᵀ *ᵥ (c ∘ Fin.rev), ⟨c ∘ Fin.rev, rfl⟩, ?_⟩
    ext i
    simp only [LinearEquiv.funCongrLeft_apply, mulVec, dotProduct, submatrix_apply, transpose_apply]
    exact (hsum c i).symm
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    refine ⟨c ∘ Fin.rev, ?_⟩
    ext i
    simp only [LinearEquiv.funCongrLeft_apply, mulVec, dotProduct, submatrix_apply, transpose_apply,
      Function.comp_apply]
    refine (hsum (c ∘ Fin.rev) i).trans ?_
    simp [mulVec, dotProduct]

/-- **Uniqueness of row-style upper HNF.** Two row-HNF matrices with equal row lattices are equal.
-/
theorem IsRowHNF.eq_of_rowLattice_eq {n : ℕ} {H₁ H₂ : Matrix (Fin n) (Fin n) ℤ}
    (h₁ : (Matrix.IsRowHNF H₁)) (h₂ : (Matrix.IsRowHNF H₂)) (hrow : (Matrix.rowLattice H₁) =
      (Matrix.rowLattice H₂)) :
    H₁ = H₂ := by
  have hc₁ := (isLowerHermiteNormalForm_iff_submatrix_rev H₁ᵀ).mp h₁
  have hc₂ := (isLowerHermiteNormalForm_iff_submatrix_rev H₂ᵀ).mp h₂
  have hsub := hc₁.eq_of_range_mulVecLin_eq hc₂ (by
    rw [range_mulVecLin_submatrix_rev, range_mulVecLin_submatrix_rev, hrow])
  ext i j; simpa using congrArg (fun M : Matrix (Fin n) (Fin n) ℤ ↦ M j.rev i.rev) hsub

/-- **Existence of row-style upper HNF** for every finite-index submodule of `Fin n → ℤ`. -/
theorem exists_isRowHNF_rowLattice_eq {n : ℕ} (L : Submodule ℤ (Fin n → ℤ))
    [L.toAddSubgroup.FiniteIndex] :
    ∃ H : Matrix (Fin n) (Fin n) ℤ, (Matrix.IsRowHNF H) ∧ (Matrix.rowLattice H) = L := by
  let L' : Submodule ℤ (Fin n → ℤ) :=
    L.map (revLinearEquiv n : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ))
  have hfinL : Finite ((Fin n → ℤ) ⧸ L) :=
    AddSubgroup.finite_quotient_of_finiteIndex (H := L.toAddSubgroup)
  have hfinL' : Finite ((Fin n → ℤ) ⧸ L') :=
    Finite.of_equiv ((Fin n → ℤ) ⧸ L)
      (Submodule.Quotient.equiv L L' (revLinearEquiv n) rfl).toEquiv
  have hrank : Module.finrank ℤ L' = n := by
    simpa [Module.finrank_pi] using (Submodule.finiteQuotient_iff L').mp hfinL'
  obtain ⟨k, H₀, hH₀, hrange⟩ := exists_isHermiteNormalForm_range_mulVecLin_eq L'
  have hk : k = n := by
    have hk' : Module.finrank ℤ (LinearMap.range H₀.mulVecLin) = k := by
      rw [← rank]; exact hH₀.rank_eq
    rw [hrange, hrank] at hk'; exact hk'.symm
  subst k
  let H : Matrix (Fin n) (Fin n) ℤ := (H₀.submatrix Fin.rev Fin.rev)ᵀ
  have hrev : Hᵀ.submatrix Fin.rev Fin.rev = H₀ := by ext i j; simp [H]
  refine ⟨H, ?_, ?_⟩
  · rw [isRowHNF_def, isLowerHermiteNormalForm_iff_submatrix_rev, hrev]; exact hH₀
  · apply Submodule.map_injective_of_injective (revLinearEquiv n).injective
    rw [← range_mulVecLin_submatrix_rev, hrev, hrange]

/-- **Existence and uniqueness of row-style upper HNF** for every finite-index submodule of
`Fin n → ℤ`. -/
theorem existsUnique_isRowHNF_rowLattice_eq {n : ℕ} (L : Submodule ℤ (Fin n → ℤ))
    [L.toAddSubgroup.FiniteIndex] :
    ∃! H : Matrix (Fin n) (Fin n) ℤ, (Matrix.IsRowHNF H) ∧ (Matrix.rowLattice H) = L := by
  obtain ⟨H, hH, hHL⟩ := exists_isRowHNF_rowLattice_eq L
  exact ⟨H, ⟨hH, hHL⟩, fun H' ⟨hH', hH'L⟩ ↦ hH'.eq_of_rowLattice_eq hH (hH'L.trans hHL.symm)⟩

/-- The unique matrix in row-style upper Hermite normal form whose row lattice is `L`. -/
noncomputable def rowHNF {n : ℕ} (L : Submodule ℤ (Fin n → ℤ)) [L.toAddSubgroup.FiniteIndex] :
    Matrix (Fin n) (Fin n) ℤ :=
  (exists_isRowHNF_rowLattice_eq L).choose

/-- Definitional equation unfolding `Matrix.rowHNF`. -/
theorem rowHNF_def {n : ℕ} (L : Submodule ℤ (Fin n → ℤ)) [L.toAddSubgroup.FiniteIndex] :
    rowHNF L = (exists_isRowHNF_rowLattice_eq L).choose := rfl

/-- `Matrix.rowHNF L` is in row-style upper Hermite normal form. -/
theorem isRowHNF_rowHNF {n : ℕ} (L : Submodule ℤ (Fin n → ℤ)) [L.toAddSubgroup.FiniteIndex] :
    (Matrix.IsRowHNF (rowHNF L)) :=
  (exists_isRowHNF_rowLattice_eq L).choose_spec.1

/-- The row lattice of `Matrix.rowHNF L` is `L`. -/
@[simp]
theorem rowLattice_rowHNF {n : ℕ} (L : Submodule ℤ (Fin n → ℤ)) [L.toAddSubgroup.FiniteIndex] :
    (Matrix.rowLattice (rowHNF L)) = L :=
  (exists_isRowHNF_rowLattice_eq L).choose_spec.2

/-- Any row-style upper HNF matrix with row lattice `L` equals `Matrix.rowHNF L`. -/
theorem IsRowHNF.eq_rowHNF {n : ℕ} {L : Submodule ℤ (Fin n → ℤ)} [L.toAddSubgroup.FiniteIndex]
    {H : Matrix (Fin n) (Fin n) ℤ} (hH : (Matrix.IsRowHNF H)) (hHL : (Matrix.rowLattice H) = L) :
    H = rowHNF L :=
  hH.eq_of_rowLattice_eq (isRowHNF_rowHNF L) (hHL.trans (rowLattice_rowHNF L).symm)

/-- The determinant of `Matrix.rowHNF L` equals the index of `L`. -/
theorem det_rowHNF_eq_index {n : ℕ} (L : Submodule ℤ (Fin n → ℤ)) [L.toAddSubgroup.FiniteIndex] :
    (rowHNF L).det = L.toAddSubgroup.index := by
  have hpos := (Matrix.IsRowHNF.det_pos (isRowHNF_rowHNF L))
  have hidx := index_rowLattice_eq_natAbs_det (Matrix.IsRowHNF.det_ne_zero (isRowHNF_rowHNF L))
  rw [rowLattice_rowHNF] at hidx
  rw [hidx, Int.natAbs_of_nonneg hpos.le]
end RowHNFExistenceUnique

/-! ### The Finite Set `HNFSet` -/

section HNFSet

/-- The set of `n × n` integer matrices in row-style upper HNF with determinant `m`. -/
def HNFSet (n m : ℕ) : Type :=
  {H : Matrix (Fin n) (Fin n) ℤ // (Matrix.IsRowHNF H) ∧ H.det = m}

namespace HNFSet

/-- Definitional equation unfolding `Matrix.HNFSet`. -/
theorem def_eq (n m : ℕ) :
    HNFSet n m = {H : Matrix (Fin n) (Fin n) ℤ // (Matrix.IsRowHNF H) ∧ H.det = m} := rfl

@[ext]
theorem ext {n m : ℕ} {H₁ H₂ : HNFSet n m} (h : H₁.1 = H₂.1) : H₁ = H₂ := Subtype.ext h

/-- The underlying matrix of an element of `Matrix.HNFSet` is in row-style upper HNF. -/
theorem isRowHNF {n m : ℕ} (H : HNFSet n m) : (Matrix.IsRowHNF H.1) := H.2.1

/-- The determinant of an element of `Matrix.HNFSet n m` equals `m`. -/
theorem det_eq {n m : ℕ} (H : HNFSet n m) : H.1.det = m := H.2.2

/-- Every entry of `H ∈ HNFSet n m` lies in `[0, m]`. -/
theorem entry_mem_Icc {n m : ℕ} (H : HNFSet n m) (i j : Fin n) :
    0 ≤ H.1 i j ∧ H.1 i j ≤ m :=
  ⟨(Matrix.IsRowHNF.entry_nonneg H.isRowHNF) i j,
    ((Matrix.IsRowHNF.entry_le_det H.isRowHNF) i j).trans_eq H.det_eq⟩

/-- `HNFSet n 0` is empty. -/
instance isEmpty_zero (n : ℕ) : IsEmpty (HNFSet n 0) :=
  ⟨fun H ↦ by have hpos := (Matrix.IsRowHNF.det_pos H.isRowHNF); have hdet := H.det_eq; omega⟩

/-- Decidable equality for `Matrix.HNFSet n m`. -/
instance (n m : ℕ) : DecidableEq (HNFSet n m) :=
  inferInstanceAs (DecidableEq {H : Matrix (Fin n) (Fin n) ℤ // (Matrix.IsRowHNF H) ∧ H.det = m})

/-- Finiteness of `Matrix.HNFSet n m`. -/
noncomputable instance (n m : ℕ) : Fintype (HNFSet n m) := by
  refine Fintype.ofInjective
    (fun H : HNFSet n m ↦ (fun i j ↦ ⟨(H.1 i j).toNat, by
      have ⟨h0, hm⟩ := H.entry_mem_Icc i j; omega⟩ : Fin n → Fin n → Fin (m + 1)))
    fun H₁ H₂ h ↦ Subtype.ext <| Matrix.ext fun i j ↦ ?_
  have h1 := (H₁.entry_mem_Icc i j).1
  have h2 := (H₂.entry_mem_Icc i j).1
  have hij : (H₁.1 i j).toNat = (H₂.1 i j).toNat := congrArg Fin.val (congrFun (congrFun h i) j)
  omega
end HNFSet

/-- For `m > 0`, `Matrix.HNFSet n m` is in bijection with index-`m` submodules of `Fin n → ℤ`. -/
noncomputable def hnfSetEquivSubmodule (n : ℕ) {m : ℕ} (hm : 0 < m) :
    HNFSet n m ≃ {L : Submodule ℤ (Fin n → ℤ) // L.toAddSubgroup.index = m} where
  toFun H := ⟨(Matrix.rowLattice H.1), by
    rw [index_rowLattice_eq_natAbs_det (Matrix.IsRowHNF.det_ne_zero H.isRowHNF), H.det_eq,
      Int.natAbs_natCast]⟩
  invFun L :=
    let _ : L.1.toAddSubgroup.FiniteIndex := ⟨by rw [L.2]; exact hm.ne'⟩
    ⟨rowHNF L.1, isRowHNF_rowHNF L.1, by rw [det_rowHNF_eq_index, L.2]⟩
  left_inv H := HNFSet.ext <| by
    let _ : (Matrix.rowLattice H.1).toAddSubgroup.FiniteIndex :=
      finiteIndex_rowLattice_of_det_ne_zero (Matrix.IsRowHNF.det_ne_zero H.isRowHNF)
    exact (H.isRowHNF.eq_rowHNF rfl).symm
  right_inv L :=
    let _ : L.1.toAddSubgroup.FiniteIndex := ⟨by rw [L.2]; exact hm.ne'⟩
    Subtype.ext (rowLattice_rowHNF L.1)

@[simp]
theorem hnfSetEquivSubmodule_apply (n : ℕ) {m : ℕ} (hm : 0 < m) (H : HNFSet n m) :
    (hnfSetEquivSubmodule n hm H).1 = (Matrix.rowLattice H.1) := rfl
end HNFSet

/-! ## Smith Normal Form and `SNFSet` -/

section SNF

/-- A square integer matrix `S` is in *Smith normal form* if it is diagonal with strictly positive
diagonal entries forming a divisibility chain `S i i ∣ S j j` for `i ≤ j`. -/
structure IsSNF {n : ℕ} (S : Matrix (Fin n) (Fin n) ℤ) : Prop where
  /-- Off-diagonal entries vanish. -/
  off_diag_zero {i j : Fin n} : i ≠ j → S i j = 0
  /-- Every diagonal entry is strictly positive. -/
  diag_pos (i : Fin n) : 0 < S i i
  /-- Diagonal entries form a divisibility chain. -/
  diag_dvd {i j : Fin n} : i ≤ j → S i i ∣ S j j

/-- Definitional equation unfolding `Matrix.IsSNF`. -/
theorem isSNF_def {n : ℕ} (S : Matrix (Fin n) (Fin n) ℤ) :
    (Matrix.IsSNF S) =
      ((∀ i j, i ≠ j → S i j = 0) ∧ (∀ i, 0 < S i i) ∧
        ∀ i j : Fin n, i ≤ j → S i i ∣ S j j) :=
  propext ⟨fun h ↦ ⟨fun _ _ hij ↦ h.1 hij, h.2, fun _ _ hij ↦ h.3 hij⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨fun hij ↦ h1 _ _ hij, h2, fun hij ↦ h3 _ _ hij⟩⟩

/-- Entrywise characterization of `Matrix.IsSNF`. -/
@[simp, grind =]
theorem isSNF_iff {n : ℕ} (S : Matrix (Fin n) (Fin n) ℤ) :
    (Matrix.IsSNF S) ↔
      (∀ i j, i ≠ j → S i j = 0) ∧ (∀ i, 0 < S i i) ∧
        ∀ i j : Fin n, i ≤ j → S i i ∣ S j j :=
  ⟨fun h ↦ ⟨fun _ _ hij ↦ h.1 hij, h.2, fun _ _ hij ↦ h.3 hij⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨fun hij ↦ h1 _ _ hij, h2, fun hij ↦ h3 _ _ hij⟩⟩

theorem isSNF_iff_exists_diagonal {n : ℕ} (S : Matrix (Fin n) (Fin n) ℤ) :
    (Matrix.IsSNF S) ↔
      ∃ d : Fin n → ℤ, S = diagonal d ∧ (∀ i, 0 < d i) ∧ ∀ ⦃i j : Fin n⦄, i ≤ j → d i ∣ d j := by
  refine ⟨fun h ↦ ⟨fun i ↦ S i i, ?_, h.diag_pos, fun _ _ hij ↦ h.diag_dvd hij⟩,
    ?_⟩
  · ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [hij, h.off_diag_zero hij]
  · rintro ⟨d, rfl, hpos, hdvd⟩
    exact ⟨fun hij ↦ diagonal_apply_ne d hij, fun i ↦ by simpa using hpos i,
      fun hij ↦ by simpa using hdvd hij⟩

theorem isSNF_diagonal_iff {n : ℕ} (d : Fin n → ℤ) :
    (Matrix.IsSNF (diagonal d)) ↔ (∀ i, 0 < d i) ∧ ∀ ⦃i j : Fin n⦄, i ≤ j → d i ∣ d j := by
  simp only [isSNF_iff]
  refine ⟨fun ⟨_, h1, h2⟩ ↦ ⟨fun i ↦ by simpa using h1 i, fun i j hij ↦ by simpa using h2 i j hij⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun _ _ hij ↦ diagonal_apply_ne d hij, fun i ↦ by simpa using h1 i,
      fun i j hij ↦ by simpa using h2 hij⟩⟩

namespace IsSNF

variable {n : ℕ} {S : Matrix (Fin n) (Fin n) ℤ}

/-- A matrix in Smith normal form equals the diagonal matrix of its diagonal entries. -/
theorem eq_diagonal (hS : (Matrix.IsSNF S)) : S = diagonal (fun i ↦ S i i) := by
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · simp [hij, hS.off_diag_zero hij]

/-- The determinant of a Smith normal form matrix is the product of its diagonal entries. -/
theorem det_eq_prod_diag (hS : (Matrix.IsSNF S)) : S.det = ∏ i, S i i := by
  conv_lhs => rw [hS.eq_diagonal]
  rw [det_diagonal]

/-- Every Smith normal form matrix has strictly positive determinant. -/
theorem det_pos (hS : (Matrix.IsSNF S)) : 0 < S.det :=
  (IsSNF.det_eq_prod_diag hS) ▸ Finset.prod_pos fun i _ ↦ hS.diag_pos i

/-- Every Smith normal form matrix has nonzero determinant. -/
theorem det_ne_zero (hS : (Matrix.IsSNF S)) : S.det ≠ 0 := (IsSNF.det_pos hS).ne'

/-- The identity matrix is in Smith normal form. -/
theorem one : (Matrix.IsSNF (1 : Matrix (Fin n) (Fin n) ℤ)) := by
  simpa [← diagonal_one] using
    (isSNF_diagonal_iff (n := n) 1).mpr ⟨fun _ ↦ one_pos, fun _ _ _ ↦ dvd_rfl⟩
end IsSNF

/-- The set of `n × n` integer matrices in Smith normal form with determinant `m`. -/
def SNFSet (n m : ℕ) : Type :=
  {S : Matrix (Fin n) (Fin n) ℤ // (Matrix.IsSNF S) ∧ S.det = m}

namespace SNFSet

/-- Definitional equation unfolding `Matrix.SNFSet`. -/
theorem def_eq (n m : ℕ) :
    SNFSet n m = {S : Matrix (Fin n) (Fin n) ℤ // (Matrix.IsSNF S) ∧ S.det = m} := rfl

@[ext]
theorem ext {n m : ℕ} {S₁ S₂ : SNFSet n m} (h : S₁.1 = S₂.1) : S₁ = S₂ := Subtype.ext h

/-- The underlying matrix of an element of `Matrix.SNFSet` is in Smith normal form. -/
theorem isSNF {n m : ℕ} (S : SNFSet n m) : (Matrix.IsSNF S.1) := S.2.1

/-- The determinant of an element of `Matrix.SNFSet n m` equals `m`. -/
theorem det_eq {n m : ℕ} (S : SNFSet n m) : S.1.det = m := S.2.2

/-- Every diagonal entry of `S ∈ SNFSet n m` lies in `[1, m]`. -/
theorem diag_mem_Icc {n m : ℕ} (S : SNFSet n m) (i : Fin n) : 1 ≤ S.1 i i ∧ S.1 i i ≤ m := by
  have hpos := (Matrix.IsSNF.diag_pos S.isSNF) i
  have hdet : ∏ k, S.1 k k = (m : ℤ) := (Matrix.IsSNF.det_eq_prod_diag S.isSNF).symm.trans S.det_eq
  rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ S.1 k k) (Finset.mem_univ i)] at hdet
  have hrest : 1 ≤ ∏ k ∈ Finset.univ.erase i, S.1 k k := by
    have : 0 < ∏ k ∈ Finset.univ.erase i, S.1 k k :=
      Finset.prod_pos fun k _ ↦ (Matrix.IsSNF.diag_pos S.isSNF) k
    omega
  exact ⟨hpos, (le_mul_of_one_le_right hpos.le hrest).trans_eq hdet⟩

/-- `SNFSet n 0` is empty. -/
instance isEmpty_zero (n : ℕ) : IsEmpty (SNFSet n 0) :=
  ⟨fun S ↦ by have hpos := (Matrix.IsSNF.det_pos S.isSNF); have hdet := S.det_eq; omega⟩

/-- Decidable equality for `Matrix.SNFSet n m`. -/
instance (n m : ℕ) : DecidableEq (SNFSet n m) :=
  inferInstanceAs (DecidableEq {S : Matrix (Fin n) (Fin n) ℤ // (Matrix.IsSNF S) ∧ S.det = m})

/-- Finiteness of `Matrix.SNFSet n m`. -/
noncomputable instance (n m : ℕ) : Fintype (SNFSet n m) := by
  refine Fintype.ofInjective
    (fun S : SNFSet n m ↦ (fun i ↦ ⟨(S.1 i i).toNat, by
      have ⟨h1, hm⟩ := S.diag_mem_Icc i; omega⟩ : Fin n → Fin (m + 1)))
    fun S₁ S₂ h ↦ Subtype.ext ?_
  rw [S₁.isSNF.eq_diagonal, S₂.isSNF.eq_diagonal]
  congr 1; ext i
  have h1 := (S₁.diag_mem_Icc i).1
  have h2 := (S₂.diag_mem_Icc i).1
  have hi : (S₁.1 i i).toNat = (S₂.1 i i).toNat := congrArg Fin.val (congrFun h i)
  omega
end SNFSet
end SNF
end Matrix

/-! ## Euclidean Sublattices, Unimodular Equivalence, Partitions, and Counting -/

namespace ZLattice
open _root_.ZLattice

/-! ### Sublattices of a Full Lattice -/

section SublatticeCarrier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A *sublattice* of a full lattice `Λ` in a real normed space `E` is a `ℤ`-submodule of `Λ`
which is itself a full `ℤ`-lattice in `E`. Discreteness is inherited from `Λ`. -/
@[ext]
structure Sublattice (Λ : Submodule ℤ E) [DiscreteTopology Λ] where
  /-- The underlying `ℤ`-submodule of `E`. -/
  toSubmodule : Submodule ℤ E
  /-- Containment in the ambient lattice `Λ`. -/
  le_ambient : toSubmodule ≤ Λ
  /-- Full-rank spanning property of the sublattice. -/
  isZLattice :
    let _ : DiscreteTopology toSubmodule :=
      DiscreteTopology.of_continuous_injective (f := Submodule.inclusion le_ambient)
        (continuous_induced_rng.mpr continuous_subtype_val)
        (Submodule.inclusion_injective le_ambient)
    IsZLattice ℝ toSubmodule

namespace Sublattice

variable {Λ : Submodule ℤ E} [DiscreteTopology Λ]

/-- `SetLike` instance viewing a sublattice via its underlying subset of `E`. -/
instance instSetLike : SetLike (Sublattice Λ) E where
  coe S := S.toSubmodule
  coe_injective _ _ h := Sublattice.ext (SetLike.coe_injective h)

/-- Inclusion order on sublattices of `Λ`. -/
instance instPartialOrder : PartialOrder (Sublattice Λ) :=
  .ofSetLike (Sublattice Λ)

/-- Coercion from a sublattice to its underlying `ℤ`-submodule of `E`. -/
instance instCoeSubmodule : CoeOut (Sublattice Λ) (Submodule ℤ E) :=
  ⟨Sublattice.toSubmodule⟩

/-- A sublattice inherits the discrete topology from the ambient lattice `Λ`. -/
instance instDiscreteTopology (S : Sublattice Λ) : DiscreteTopology S.toSubmodule :=
  DiscreteTopology.of_continuous_injective (f := Submodule.inclusion S.le_ambient)
    (continuous_induced_rng.mpr continuous_subtype_val) (Submodule.inclusion_injective S.le_ambient)

/-- Every sublattice satisfies `IsZLattice ℝ`. -/
instance instIsZLattice (S : Sublattice Λ) : IsZLattice ℝ S.toSubmodule :=
  S.isZLattice

theorem mem_coe {S : Sublattice Λ} {x : E} : x ∈ (S : Set E) ↔ x ∈ S := Iff.rfl

@[simp]
theorem mem_toSubmodule {S : Sublattice Λ} {x : E} : x ∈ S.toSubmodule ↔ x ∈ S := Iff.rfl

/-- Inclusion of sublattices agrees with inclusion of underlying submodules. -/
theorem le_def {S₁ S₂ : Sublattice Λ} : S₁ ≤ S₂ ↔ S₁.toSubmodule ≤ S₂.toSubmodule := Iff.rfl

/-- The ambient lattice `Λ` regarded as a sublattice of itself. -/
instance instTop [IsZLattice ℝ Λ] : Top (Sublattice Λ) :=
  ⟨⟨Λ, le_rfl, inferInstance⟩⟩

@[simp]
theorem toSubmodule_top [IsZLattice ℝ Λ] : (⊤ : Sublattice Λ).toSubmodule = Λ := rfl

/-- The index `[Λ : Λ*]` of a sublattice `Λ*` inside the ambient lattice `Λ`. -/
noncomputable def index (S : Sublattice Λ) : ℕ :=
  (S.toSubmodule.comap Λ.subtype).toAddSubgroup.index

/-- Definitional equation unfolding `ZLattice.Sublattice.index`. -/
theorem index_def (S : Sublattice Λ) :
    S.index = (S.toSubmodule.comap Λ.subtype).toAddSubgroup.index := rfl

/-- The index of `S` equals the cardinality of the quotient `Λ / S`. -/
theorem index_eq_card (S : Sublattice Λ) :
    S.index = Nat.card (Λ ⧸ S.toSubmodule.comap Λ.subtype) := by
  change S.index = Nat.card (↥Λ ⧸ (S.toSubmodule.comap Λ.subtype).toAddSubgroup)
  exact AddSubgroup.index_eq_card (S.toSubmodule.comap Λ.subtype).toAddSubgroup

/-- The index of `S` equals its relative subgroup index inside `Λ`. -/
theorem index_eq_relIndex (S : Sublattice Λ) :
    S.index = S.toSubmodule.toAddSubgroup.relIndex Λ.toAddSubgroup := rfl

section FiniteDim

variable [FiniteDimensional ℝ E] [IsZLattice ℝ Λ]

/-- The quotient of `Λ` by any sublattice `S` is finite. -/
theorem finite_quotient (S : Sublattice Λ) : Finite (Λ ⧸ S.toSubmodule.comap Λ.subtype) := by
  have := ZLattice.module_finite ℝ Λ
  have := ZLattice.module_free ℝ Λ
  refine Submodule.finiteQuotientOfFreeOfRankEq (S.toSubmodule.comap Λ.subtype) ?_
  rw [(Submodule.comapSubtypeEquivOfLe S.le_ambient).finrank_eq,
    ZLattice.rank ℝ S.toSubmodule, ZLattice.rank ℝ Λ]

/-- Finiteness of the quotient `Λ / S`. -/
instance instFiniteQuotient (S : Sublattice Λ) : Finite (Λ ⧸ S.toSubmodule.comap Λ.subtype) :=
  S.finite_quotient

/-- Every sublattice `S` of `Λ` has finite index as an additive subgroup of `Λ`. -/
instance instFiniteIndex (S : Sublattice Λ) :
    (S.toSubmodule.comap Λ.subtype).toAddSubgroup.FiniteIndex :=
  @AddSubgroup.finiteIndex_of_finite_quotient _ _ _ S.finite_quotient

/-- Every sublattice has strictly positive index in `Λ`. -/
theorem index_pos (S : Sublattice Λ) : 0 < S.index := AddSubgroup.index_pos

/-- No sublattice has index zero in `Λ`. -/
theorem index_ne_zero (S : Sublattice Λ) : S.index ≠ 0 := S.index_pos.ne'

/-- The type of index-`0` sublattices is empty. -/
instance isEmpty_index_zero : IsEmpty {S : Sublattice Λ // S.index = 0} :=
  ⟨fun S ↦ S.1.index_ne_zero S.2⟩
end FiniteDim

section BasisTransfer

variable [IsZLattice ℝ Λ]

/-- In a fixed `ℤ`-basis of `Λ` of dimension `n`, sublattices of index `m > 0` are in bijection
with submodules of `Fin n → ℤ` of index `m`. -/
noncomputable def equivOfBasis {n : ℕ} (b : Module.Basis (Fin n) ℤ Λ) {m : ℕ} (hm : 0 < m) :
    {S : Sublattice Λ // S.index = m} ≃
      {L : Submodule ℤ (Fin n → ℤ) // L.toAddSubgroup.index = m} where
  toFun S :=
    ⟨(S.1.toSubmodule.comap Λ.subtype).map (b.equivFun : Λ →ₗ[ℤ] (Fin n → ℤ)), by
      have hcard := Nat.card_congr
        (Submodule.Quotient.equiv (S.1.toSubmodule.comap Λ.subtype)
          ((S.1.toSubmodule.comap Λ.subtype).map (b.equivFun : Λ →ₗ[ℤ] (Fin n → ℤ)))
          b.equivFun rfl).toEquiv
      have hidx := AddSubgroup.index_eq_card ((S.1.toSubmodule.comap Λ.subtype).map
        (b.equivFun : Λ →ₗ[ℤ] (Fin n → ℤ))).toAddSubgroup
      exact hidx.trans (hcard.symm.trans (S.1.index_eq_card.symm.trans S.2))⟩
  invFun L :=
    let S' : Submodule ℤ E := (L.1.comap (b.equivFun : Λ →ₗ[ℤ] (Fin n → ℤ))).map Λ.subtype
    have hle : S' ≤ Λ := by rintro _ ⟨y, _, rfl⟩; exact y.2
    let _ : DiscreteTopology S' :=
      DiscreteTopology.of_continuous_injective (f := Submodule.inclusion hle)
        (continuous_induced_rng.mpr continuous_subtype_val) (Submodule.inclusion_injective hle)
    have hlat : IsZLattice ℝ S' := ⟨by
      refine top_unique ?_
      rw [← IsZLattice.span_top (K := ℝ) (L := Λ), Submodule.span_le]
      intro x hx
      have hns := L.1.toAddSubgroup.nsmul_index_mem (b.equivFun ⟨x, hx⟩)
      rw [L.2] at hns
      have hm_mem : (m : ℤ) • x ∈ S' := by
        refine ⟨m • ⟨x, hx⟩, ?_, by simp⟩
        simp only [SetLike.mem_coe, Submodule.mem_comap, LinearEquiv.coe_coe, map_nsmul]
        exact (Submodule.mem_toAddSubgroup L.1).mp hns
      have hm_span : ((m : ℝ) • x) ∈ Submodule.span ℝ (S' : Set E) := by
        have hcast : (m : ℝ) • x = (m : ℤ) • x := by norm_cast
        exact hcast ▸ Submodule.subset_span hm_mem
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      simpa [hm0] using Submodule.smul_mem _ (m : ℝ)⁻¹ hm_span⟩
    ⟨⟨S', hle, hlat⟩, by
      have hcomap : S'.comap Λ.subtype = L.1.comap (b.equivFun : Λ →ₗ[ℤ] (Fin n → ℤ)) :=
        Submodule.comap_map_eq_of_injective Λ.injective_subtype _
      have hcard := Nat.card_congr
        (Submodule.Quotient.equiv (S'.comap Λ.subtype) L.1 b.equivFun (by
          rw [hcomap, Submodule.map_comap_eq_self]
          exact fun y _ ↦ ⟨b.equivFun.symm y, b.equivFun.apply_symm_apply y⟩)).toEquiv
      have hLcard : Nat.card ((Fin n → ℤ) ⧸ L.1) = m :=
        (AddSubgroup.index_eq_card L.1.toAddSubgroup).symm.trans L.2
      exact (index_eq_card ⟨S', hle, hlat⟩).trans (hcard.trans hLcard)⟩
  left_inv S := Subtype.ext <| Sublattice.ext <| by
    dsimp only
    rw [Submodule.comap_map_eq_of_injective b.equivFun.injective,
      Submodule.map_comap_eq_of_le (Λ.range_subtype.symm ▸ S.1.le_ambient)]
  right_inv L := Subtype.ext <| by
    dsimp only
    rw [Submodule.comap_map_eq_of_injective Λ.injective_subtype, Submodule.map_comap_eq_self]
    exact fun y _ ↦ ⟨b.equivFun.symm y, b.equivFun.apply_symm_apply y⟩

@[simp]
theorem equivOfBasis_apply {n : ℕ} (b : Module.Basis (Fin n) ℤ Λ) {m : ℕ} (hm : 0 < m)
    (S : {S : Sublattice Λ // S.index = m}) :
    (equivOfBasis b hm S).1 =
      (S.1.toSubmodule.comap Λ.subtype).map (b.equivFun : Λ →ₗ[ℤ] (Fin n → ℤ)) := rfl

@[simp]
theorem equivOfBasis_symm_apply {n : ℕ} (b : Module.Basis (Fin n) ℤ Λ) {m : ℕ} (hm : 0 < m)
    (L : {L : Submodule ℤ (Fin n → ℤ) // L.toAddSubgroup.index = m}) :
    ((equivOfBasis b hm).symm L).1.toSubmodule =
      (L.1.comap (b.equivFun : Λ →ₗ[ℤ] (Fin n → ℤ))).map Λ.subtype := rfl
end BasisTransfer
end Sublattice
end SublatticeCarrier

section Covolume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Λ : Submodule ℤ E} [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- The covolume of a sublattice `S` equals its index times the covolume of `Λ`. -/
theorem Sublattice.covolume_eq_index_mul_covolume (S : Sublattice Λ) :
    ZLattice.covolume S.toSubmodule = (S.index : ℝ) * ZLattice.covolume Λ := by
  have hdiv := ZLattice.covolume_div_covolume_eq_relIndex' S.toSubmodule Λ S.le_ambient
  rw [← S.index_eq_relIndex] at hdiv
  exact (div_eq_iff (ZLattice.covolume_pos Λ).ne').mp hdiv
end Covolume

/-! ### Unimodular Equivalence of Sublattices -/

section UnimodularEquiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Λ : Submodule ℤ E} [DiscreteTopology Λ]

namespace Sublattice

/-- Two sublattices `S₁` and `S₂` of `Λ` are *unimodular equivalent* if there exists an
`ℝ`-linear transformation `σ : E →ₗ[ℝ] E` fixing `Λ` setwise and mapping `S₁` onto `S₂`. -/
def UnimodularEquiv (S₁ S₂ : Sublattice Λ) : Prop :=
  ∃ σ : E →ₗ[ℝ] E,
    Submodule.map (σ.restrictScalars ℤ) Λ = Λ ∧
      Submodule.map (σ.restrictScalars ℤ) S₁.toSubmodule = S₂.toSubmodule

/-- Definitional equation unfolding `ZLattice.Sublattice.UnimodularEquiv`. -/
theorem unimodularEquiv_def (S₁ S₂ : Sublattice Λ) :
    S₁.UnimodularEquiv S₂ =
      ∃ σ : E →ₗ[ℝ] E,
        Submodule.map (σ.restrictScalars ℤ) Λ = Λ ∧
          Submodule.map (σ.restrictScalars ℤ) S₁.toSubmodule = S₂.toSubmodule := rfl

/-- Unimodular equivalence is reflexive. -/
theorem UnimodularEquiv.refl (S : Sublattice Λ) : S.UnimodularEquiv S :=
  ⟨LinearMap.id, by simp, by simp⟩

/-- Unimodular equivalence is transitive. -/
theorem UnimodularEquiv.trans {S₁ S₂ S₃ : Sublattice Λ}
    (h₁₂ : S₁.UnimodularEquiv S₂) (h₂₃ : S₂.UnimodularEquiv S₃) :
    S₁.UnimodularEquiv S₃ := by
  obtain ⟨σ₁, hΛ₁, hS₁⟩ := h₁₂
  obtain ⟨σ₂, hΛ₂, hS₂⟩ := h₂₃
  refine ⟨σ₂ ∘ₗ σ₁, ?_, ?_⟩
  · change Submodule.map ((σ₂.restrictScalars ℤ) ∘ₗ (σ₁.restrictScalars ℤ)) Λ = Λ
    rw [Submodule.map_comp, hΛ₁, hΛ₂]
  · change Submodule.map ((σ₂.restrictScalars ℤ) ∘ₗ (σ₁.restrictScalars ℤ)) S₁.toSubmodule =
      S₃.toSubmodule
    rw [Submodule.map_comp, hS₁, hS₂]

section Automorphism

variable [FiniteDimensional ℝ E] [IsZLattice ℝ Λ]

/-- Any `ℝ`-linear endomorphism `σ : E →ₗ[ℝ] E` mapping `Λ` onto `Λ` restricts to a
`ℤ`-linear automorphism `Λ ≃ₗ[ℤ] Λ`. -/
noncomputable def restrictEquivOfMapEq (σ : E →ₗ[ℝ] E)
    (hΛ : Submodule.map (σ.restrictScalars ℤ) Λ = Λ) : Λ ≃ₗ[ℤ] Λ :=
  have := ZLattice.module_finite ℝ Λ
  let σ_Λ : Λ →ₗ[ℤ] Λ :=
    (σ.restrictScalars ℤ).restrict fun _ hx ↦ hΛ ▸ Submodule.mem_map_of_mem hx
  have hsurj : Function.Surjective σ_Λ := fun ⟨y, hy⟩ ↦ by
    obtain ⟨x, hx, hxy⟩ : y ∈ Submodule.map (σ.restrictScalars ℤ) Λ := hΛ.symm ▸ hy
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  LinearEquiv.ofBijective σ_Λ (IsNoetherian.bijective_of_surjective_endomorphism σ_Λ hsurj)

@[simp]
theorem coe_restrictEquivOfMapEq_apply (σ : E →ₗ[ℝ] E)
    (hΛ : Submodule.map (σ.restrictScalars ℤ) Λ = Λ) (x : Λ) :
    (restrictEquivOfMapEq σ hΛ x : E) = σ (x : E) := rfl

/-- An `ℝ`-linear endomorphism `σ : E →ₗ[ℝ] E` mapping `Λ` onto `Λ` is bijective. -/
theorem bijective_of_map_eq (σ : E →ₗ[ℝ] E)
    (hΛ : Submodule.map (σ.restrictScalars ℤ) Λ = Λ) : Function.Bijective σ := by
  have hsurj : Function.Surjective σ := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← IsZLattice.span_top (K := ℝ) (L := Λ),
      Submodule.span_le]
    intro y hy
    obtain ⟨x, _, rfl⟩ : y ∈ Submodule.map (σ.restrictScalars ℤ) Λ := hΛ.symm ▸ hy
    exact ⟨x, rfl⟩
  exact IsNoetherian.bijective_of_surjective_endomorphism σ hsurj

/-- The `ℝ`-linear automorphism `E ≃ₗ[ℝ] E` associated to `σ : E →ₗ[ℝ] E` with `σ(Λ) = Λ`. -/
noncomputable def linearEquivOfMapEq (σ : E →ₗ[ℝ] E)
    (hΛ : Submodule.map (σ.restrictScalars ℤ) Λ = Λ) : E ≃ₗ[ℝ] E :=
  LinearEquiv.ofBijective σ (bijective_of_map_eq σ hΛ)

@[simp]
theorem coe_linearEquivOfMapEq (σ : E →ₗ[ℝ] E)
    (hΛ : Submodule.map (σ.restrictScalars ℤ) Λ = Λ) :
    (linearEquivOfMapEq σ hΛ : E →ₗ[ℝ] E) = σ := rfl

private lemma map_restrictScalars_symm_eq {σ : E →ₗ[ℝ] E}
    (hΛ : Submodule.map (σ.restrictScalars ℤ) Λ = Λ) {S₁ S₂ : Submodule ℤ E}
    (hS : Submodule.map (σ.restrictScalars ℤ) S₁ = S₂) :
    Submodule.map ((linearEquivOfMapEq σ hΛ).symm.toLinearMap.restrictScalars ℤ) S₂ = S₁ := by
  let e := linearEquivOfMapEq σ hΛ
  have he : (e.symm.toLinearMap.restrictScalars ℤ) ∘ₗ (e.toLinearMap.restrictScalars ℤ) =
      LinearMap.id := by
    ext x; exact e.symm_apply_apply x
  rw [← hS, ← Submodule.map_comp]
  have hσ : (σ.restrictScalars ℤ) = e.toLinearMap.restrictScalars ℤ := rfl
  rw [hσ, he, Submodule.map_id]

/-- Unimodular equivalence is symmetric. -/
theorem UnimodularEquiv.symm {S₁ S₂ : Sublattice Λ} (h : S₁.UnimodularEquiv S₂) :
    S₂.UnimodularEquiv S₁ := by
  obtain ⟨σ, hΛ, hS⟩ := h
  exact ⟨(linearEquivOfMapEq σ hΛ).symm.toLinearMap,
    map_restrictScalars_symm_eq hΛ hΛ, map_restrictScalars_symm_eq hΛ hS⟩

/-- Unimodular equivalence is an equivalence relation on `Sublattice Λ`. -/
theorem equivalence_unimodularEquiv : Equivalence (UnimodularEquiv (Λ := Λ)) :=
  ⟨UnimodularEquiv.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

private lemma map_restrictEquiv_comap_eq {σ : E →ₗ[ℝ] E}
    (hΛ : Submodule.map (σ.restrictScalars ℤ) Λ = Λ) {S₁ S₂ : Sublattice Λ}
    (hS : Submodule.map (σ.restrictScalars ℤ) S₁.toSubmodule = S₂.toSubmodule) :
    (S₁.toSubmodule.comap Λ.subtype).map (restrictEquivOfMapEq σ hΛ : Λ →ₗ[ℤ] Λ) =
      S₂.toSubmodule.comap Λ.subtype := by
  have hinj : Function.Injective σ := (bijective_of_map_eq σ hΛ).1
  let eΛ := restrictEquivOfMapEq σ hΛ
  ext ⟨y, hy⟩
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨⟨x, hx⟩, hx₁, hxy⟩
    have hxyE : σ x = y := congrArg Subtype.val hxy
    have hmem : y ∈ Submodule.map (σ.restrictScalars ℤ) S₁.toSubmodule := ⟨x, hx₁, hxyE⟩
    exact hS ▸ hmem
  · intro hy₂
    obtain ⟨⟨x, hx⟩, hxy⟩ := eΛ.surjective ⟨y, hy⟩
    have hxyE : σ x = y := congrArg Subtype.val hxy
    have hx₁ : x ∈ S₁.toSubmodule := by
      obtain ⟨z, hz, hzx⟩ : σ x ∈ Submodule.map (σ.restrictScalars ℤ) S₁.toSubmodule := by
        rw [hS, hxyE]; exact hy₂
      exact hinj hzx ▸ hz
    exact ⟨⟨x, hx⟩, hx₁, hxy⟩

/-- Unimodular equivalence induces an additive isomorphism between `Λ / S₁` and `Λ / S₂`. -/
theorem UnimodularEquiv.quotientAddEquiv {S₁ S₂ : Sublattice Λ} (h : S₁.UnimodularEquiv S₂) :
    Nonempty ((Λ ⧸ S₁.toSubmodule.comap Λ.subtype) ≃+ (Λ ⧸ S₂.toSubmodule.comap Λ.subtype)) := by
  obtain ⟨σ, hΛ, hS⟩ := h
  exact ⟨(Submodule.Quotient.equiv _ _ (restrictEquivOfMapEq σ hΛ)
    (map_restrictEquiv_comap_eq hΛ hS)).toAddEquiv⟩

/-- Unimodular equivalence preserves sublattice index. -/
theorem UnimodularEquiv.index_eq {S₁ S₂ : Sublattice Λ} (h : S₁.UnimodularEquiv S₂) :
    S₁.index = S₂.index := by
  obtain ⟨e⟩ := h.quotientAddEquiv
  rw [index_eq_card, index_eq_card]
  exact Nat.card_congr e.toEquiv
end Automorphism
end Sublattice
end UnimodularEquiv

section Setoids

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The setoid of unimodular equivalence on all sublattices of `Λ`. -/
def unimodularEquivSetoid (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    Setoid (Sublattice Λ) where
  r := Sublattice.UnimodularEquiv
  iseqv := Sublattice.equivalence_unimodularEquiv

/-- The setoid of unimodular equivalence on sublattices of `Λ` of fixed index `m`. -/
def unimodularSetoid (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (m : ℕ) :
    Setoid {S : Sublattice Λ // S.index = m} where
  r S₁ S₂ := S₁.1.UnimodularEquiv S₂.1
  iseqv :=
    ⟨fun _ ↦ Sublattice.UnimodularEquiv.refl _,
     fun h ↦ h.symm,
     fun h₁ h₂ ↦ h₁.trans h₂⟩
end Setoids

section MatrixAction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Λ : Submodule ℤ E} [DiscreteTopology Λ] [IsZLattice ℝ Λ]

private noncomputable def linearEquiv_of_gl_transpose {n : ℕ} (V : GL (Fin n) ℤ) :
    (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) :=
  LinearEquiv.ofLinearMap ((V : Matrix (Fin n) (Fin n) ℤ)ᵀ).mulVecLin
    ((↑V⁻¹ : Matrix (Fin n) (Fin n) ℤ)ᵀ).mulVecLin
    (by
      ext v i
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        ← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.transpose_one, Matrix.one_mulVec, LinearMap.id_apply])
    (by
      ext v i
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        ← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.transpose_one, Matrix.one_mulVec, LinearMap.id_apply])

private lemma exists_real_linearMap_of_int_equiv {n : ℕ} (b : Module.Basis (Fin n) ℤ Λ)
    (eΛ : Λ ≃ₗ[ℤ] Λ) :
    ∃ σ : E →ₗ[ℝ] E,
      Submodule.map (σ.restrictScalars ℤ) Λ = Λ ∧ ∀ x : Λ, σ (x : E) = (eΛ x : E) := by
  let bE := b.ofZLatticeBasis ℝ Λ
  let σ : E →ₗ[ℝ] E := bE.constr ℝ fun i ↦ (eΛ (b i) : E)
  have hσ_basis (i : Fin n) : σ (b i : E) = (eΛ (b i) : E) := by
    rw [← b.ofZLatticeBasis_apply ℝ Λ i]
    exact bE.constr_basis ℝ (fun i ↦ (eΛ (b i) : E)) i
  have hσ_mem (x : Λ) : σ (x : E) = (eΛ x : E) := by
    have hfun : (σ.restrictScalars ℤ) ∘ₗ Λ.subtype = Λ.subtype ∘ₗ (eΛ : Λ →ₗ[ℤ] Λ) :=
      b.ext fun i ↦ by simp [hσ_basis]
    exact LinearMap.congr_fun hfun x
  refine ⟨σ, le_antisymm ?_ ?_, hσ_mem⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [show (σ.restrictScalars ℤ) x = σ (⟨x, hx⟩ : Λ) from rfl, hσ_mem]
    exact (eΛ ⟨x, hx⟩).2
  · intro y hy
    obtain ⟨x, hxy⟩ := eΛ.surjective ⟨y, hy⟩
    exact ⟨x.1, x.2, by rw [show (σ.restrictScalars ℤ) x.1 = σ (x : E) from rfl, hσ_mem, hxy]⟩

/-- In a fixed `ℤ`-basis `b` of `Λ`, two sublattices corresponding to `H₁.rowLattice` and
`H₂.rowLattice` are unimodular equivalent if and only if `U * H₁ * V = H₂` for some
`U, V ∈ GL_n(ℤ)`. -/
theorem Sublattice.unimodularEquiv_iff_exists_gl_mul_mul {n : ℕ} (b : Module.Basis (Fin n) ℤ Λ)
    {S₁ S₂ : Sublattice Λ} {H₁ H₂ : Matrix (Fin n) (Fin n) ℤ}
    (hS₁ : (S₁.toSubmodule.comap Λ.subtype).map (b.equivFun : Λ →ₗ[ℤ] (Fin n → ℤ)) =
      (Matrix.rowLattice H₁))
    (hS₂ : (S₂.toSubmodule.comap Λ.subtype).map (b.equivFun : Λ →ₗ[ℤ] (Fin n → ℤ)) =
      (Matrix.rowLattice H₂)) :
    S₁.UnimodularEquiv S₂ ↔
      ∃ U V : GL (Fin n) ℤ,
        (U : Matrix (Fin n) (Fin n) ℤ) * H₁ * (V : Matrix (Fin n) (Fin n) ℤ) = H₂ := by
  have finIdx_of {S : Sublattice Λ} {H : Matrix (Fin n) (Fin n) ℤ}
      (hS : (S.toSubmodule.comap Λ.subtype).map (b.equivFun : Λ →ₗ[ℤ] (Fin n → ℤ)) =
        (Matrix.rowLattice H)) : (Matrix.rowLattice H).toAddSubgroup.FiniteIndex := by
    rw [← hS]
    let M := Submodule.map (b.equivFun : Λ →ₗ[ℤ] (Fin n → ℤ)) (S.toSubmodule.comap Λ.subtype)
    have hfinM : Finite ((Fin n → ℤ) ⧸ M.toAddSubgroup) :=
      Finite.of_equiv (Λ ⧸ S.toSubmodule.comap Λ.subtype)
        (Submodule.Quotient.equiv _ _ b.equivFun rfl).toEquiv
    exact @AddSubgroup.finiteIndex_of_finite_quotient _ _ _ hfinM
  have hH₁ : H₁.det ≠ 0 := Matrix.det_ne_zero_of_finiteIndex_rowLattice (finIdx_of hS₁)
  have hH₂ : H₂.det ≠ 0 := Matrix.det_ne_zero_of_finiteIndex_rowLattice (finIdx_of hS₂)
  constructor
  · rintro ⟨σ, hΛ, hS⟩
    let eΛ := Sublattice.restrictEquivOfMapEq σ hΛ
    let eZ : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) := b.equivFun.symm.trans (eΛ.trans b.equivFun)
    let M : Matrix (Fin n) (Fin n) ℤ :=
      LinearMap.toMatrix (Pi.basisFun ℤ (Fin n)) (Pi.basisFun ℤ (Fin n)) (eZ : _ →ₗ[ℤ] _)
    let Minv : Matrix (Fin n) (Fin n) ℤ :=
      LinearMap.toMatrix (Pi.basisFun ℤ (Fin n)) (Pi.basisFun ℤ (Fin n)) (eZ.symm : _ →ₗ[ℤ] _)
    have hMM : M * Minv = 1 := by
      have hcomp : (eZ : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ)) ∘ₗ (eZ.symm : _ →ₗ[ℤ] _) = LinearMap.id :=
        LinearMap.ext fun x ↦ by simp
      rw [← LinearMap.toMatrix_comp, hcomp, LinearMap.toMatrix_id]
    have hM'M : Minv * M = 1 := by
      have hcomp : (eZ.symm : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ)) ∘ₗ (eZ : _ →ₗ[ℤ] _) = LinearMap.id :=
        LinearMap.ext fun x ↦ by simp
      rw [← LinearMap.toMatrix_comp, hcomp, LinearMap.toMatrix_id]
    let V : GL (Fin n) ℤ :=
      ⟨Mᵀ, Minvᵀ, by rw [← Matrix.transpose_mul, hM'M, Matrix.transpose_one],
        by rw [← Matrix.transpose_mul, hMM, Matrix.transpose_one]⟩
    have hV_lin : (V : Matrix (Fin n) (Fin n) ℤ)ᵀ.mulVecLin = (eZ : (Fin n → ℤ) →ₗ[ℤ] _) := by
      change M.mulVecLin = (eZ : (Fin n → ℤ) →ₗ[ℤ] _)
      rw [← Matrix.toLin'_apply', show M = LinearMap.toMatrix' (eZ : _ →ₗ[ℤ] _) from rfl,
        Matrix.toLin'_toMatrix']
    have hrow_eq : (Matrix.rowLattice (H₁ * (V : Matrix (Fin n) (Fin
      n) ℤ))) = (Matrix.rowLattice H₂) := by
      rw [Matrix.rowLattice_mul_gl_eq_map, hV_lin, ← hS₁, ← hS₂, ← Submodule.map_comp]
      have hcomp : ((eZ : _ →ₗ[ℤ] _) ∘ₗ (b.equivFun : Λ →ₗ[ℤ] (Fin n → ℤ))) =
          ((b.equivFun : Λ →ₗ[ℤ] (Fin n → ℤ)) ∘ₗ (eΛ : Λ →ₗ[ℤ] Λ)) :=
        LinearMap.ext fun x ↦ by simp [eZ]
      rw [hcomp, Submodule.map_comp, Sublattice.map_restrictEquiv_comap_eq hΛ hS]
    have hVdet : (V : Matrix (Fin n) (Fin n) ℤ).det ≠ 0 :=
      (Matrix.isUnit_det_of_left_inverse
        (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])).ne_zero
    obtain ⟨U, hU⟩ := Matrix.exists_gl_mul_eq_of_rowLattice_eq
      (by rw [Matrix.det_mul]; exact mul_ne_zero hH₁ hVdet) hH₂ hrow_eq
    exact ⟨U, V, by simpa [Matrix.mul_assoc] using hU⟩
  · rintro ⟨U, V, hUV⟩
    let eZ := linearEquiv_of_gl_transpose V
    let eΛ : Λ ≃ₗ[ℤ] Λ := b.equivFun.trans (eZ.trans b.equivFun.symm)
    obtain ⟨σ, hΛ, hσ⟩ := exists_real_linearMap_of_int_equiv b eΛ
    refine ⟨σ, hΛ, ?_⟩
    have hrow : (Matrix.rowLattice H₁).map (eZ : (Fin n → ℤ) →ₗ[ℤ] (Fin
      n → ℤ)) = (Matrix.rowLattice H₂) := by
      have h1 := (Matrix.rowLattice_mul_gl_eq_map H₁ V).symm
      have h2 := (Matrix.rowLattice_gl_mul U (H₁ * (V : Matrix (Fin n) (Fin n) ℤ))).symm
      change (Matrix.rowLattice H₁).map ((V : Matrix (Fin n) (Fin n) ℤ)ᵀ).mulVecLin
        = (Matrix.rowLattice H₂)
      rw [h1, h2, ← Matrix.mul_assoc, hUV]
    have hcomap : (S₁.toSubmodule.comap Λ.subtype).map (eΛ : Λ →ₗ[ℤ] Λ) =
        S₂.toSubmodule.comap Λ.subtype := by
      apply Submodule.map_injective_of_injective b.equivFun.injective
      rw [← Submodule.map_comp]
      have hcomp : ((b.equivFun : Λ →ₗ[ℤ] (Fin n → ℤ)) ∘ₗ (eΛ : Λ →ₗ[ℤ] Λ)) =
          ((eZ : _ →ₗ[ℤ] _) ∘ₗ (b.equivFun : Λ →ₗ[ℤ] (Fin n → ℤ))) :=
        LinearMap.ext fun x ↦ by
          change b.equivFun (b.equivFun.symm (eZ (b.equivFun x))) = eZ (b.equivFun x)
          exact b.equivFun.apply_symm_apply _
      rw [hcomp, Submodule.map_comp, hS₁, hrow, ← hS₂]
    have hmap_sub : Submodule.map (σ.restrictScalars ℤ) S₁.toSubmodule =
        ((S₁.toSubmodule.comap Λ.subtype).map (eΛ : Λ →ₗ[ℤ] Λ)).map Λ.subtype := by
      ext y
      simp only [Submodule.mem_map, LinearEquiv.coe_coe, Submodule.coe_subtype,
        Submodule.mem_comap, LinearMap.coe_restrictScalars]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨eΛ ⟨x, S₁.le_ambient hx⟩, ⟨⟨x, S₁.le_ambient hx⟩, hx, rfl⟩,
          by rw [← hσ ⟨x, S₁.le_ambient hx⟩, hxy]⟩,
        fun ⟨_, ⟨⟨x, hxΛ⟩, hx, rfl⟩, hxy⟩ ↦ ⟨x, hx, by rw [hσ ⟨x, hxΛ⟩, hxy]⟩⟩
    rw [hmap_sub, hcomap, Submodule.map_comap_eq_of_le (Λ.range_subtype.symm ▸ S₂.le_ambient)]
end MatrixAction

/-! ### Partitions `𝒫(n, k)` and `p_n(k)` -/

section Partitions

/-- The set of partitions of `k` into `n` nonnegative nondecreasing parts `α₀ ≤ ⋯ ≤ α_{n-1}`
summing to `k`. -/
def PartitionTuple (n k : ℕ) : Type :=
  {α : Fin n → ℕ // Monotone α ∧ ∑ i, α i = k}

namespace PartitionTuple

/-- Definitional equation unfolding `ZLattice.PartitionTuple`. -/
theorem def_eq (n k : ℕ) :
    PartitionTuple n k = {α : Fin n → ℕ // Monotone α ∧ ∑ i, α i = k} := rfl

@[ext]
theorem ext {n k : ℕ} {α β : PartitionTuple n k} (h : ∀ i, α.1 i = β.1 i) : α = β :=
  Subtype.ext (funext h)

/-- Function coercion for `ZLattice.PartitionTuple`. -/
instance {n k : ℕ} : CoeFun (PartitionTuple n k) (fun _ ↦ Fin n → ℕ) := ⟨fun α ↦ α.1⟩

/-- Every partition tuple is monotone nondecreasing. -/
theorem monotone {n k : ℕ} (α : PartitionTuple n k) : Monotone α := α.2.1

/-- The parts of `α : PartitionTuple n k` sum to `k`. -/
theorem sum_eq {n k : ℕ} (α : PartitionTuple n k) : ∑ i, α i = k := α.2.2

/-- Each part of `α : PartitionTuple n k` is at most `k`. -/
theorem apply_le {n k : ℕ} (α : PartitionTuple n k) (i : Fin n) : α i ≤ k :=
  (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq α.sum_eq

/-- Decidable equality for `ZLattice.PartitionTuple n k`. -/
instance (n k : ℕ) : DecidableEq (PartitionTuple n k) :=
  inferInstanceAs (DecidableEq {α : Fin n → ℕ // Monotone α ∧ ∑ i, α i = k})

/-- Finiteness of `ZLattice.PartitionTuple n k`. -/
noncomputable instance (n k : ℕ) : Fintype (PartitionTuple n k) :=
  Fintype.ofInjective
    (fun α : PartitionTuple n k ↦ (fun i ↦ ⟨α i, Nat.lt_succ_of_le (α.apply_le i)⟩ :
      Fin n → Fin (k + 1)))
    fun _ _ h ↦ PartitionTuple.ext fun i ↦ congrArg Fin.val (congrFun h i)
end PartitionTuple

/-- The number `p_n(k)` of partitions of `k` into `n` nonnegative parts. -/
noncomputable def partitionTupleCount (n k : ℕ) : ℕ :=
  Fintype.card (PartitionTuple n k)

/-- Definitional equation unfolding `ZLattice.partitionTupleCount`. -/
theorem partitionTupleCount_def (n k : ℕ) :
    partitionTupleCount n k = Fintype.card (PartitionTuple n k) := rfl
end Partitions

/-! ### HNF Bijection, Counting Functions, Baake's Formula, and Siegel's Bound -/

section Counting

/-- The number `f_n(m)` of sublattices of `Λ` of index `m`. -/
noncomputable def sublatticeCount {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] (m : ℕ) : ℕ :=
  Nat.card {S : Sublattice Λ // S.index = m}

/-- Definitional equation unfolding `ZLattice.sublatticeCount`. -/
theorem sublatticeCount_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] (m : ℕ) :
    sublatticeCount Λ m = Nat.card {S : Sublattice Λ // S.index = m} := rfl

/-- The number `g_n(m)` of unimodular equivalence classes of sublattices of `Λ` of index `m`. -/
noncomputable def unimodularClassCount {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (m : ℕ) : ℕ :=
  Nat.card (Quotient (unimodularSetoid Λ m))

/-- Definitional equation unfolding `ZLattice.unimodularClassCount`. -/
theorem unimodularClassCount_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (m : ℕ) :
    unimodularClassCount Λ m = Nat.card (Quotient (unimodularSetoid Λ m)) := rfl

/-- The number of `n × n` row-HNF matrices of determinant `m`, counting index-`m` sublattices
of `ℤⁿ`. -/
noncomputable def intSublatticeCount (n m : ℕ) : ℕ :=
  Fintype.card (Matrix.HNFSet n m)

/-- Definitional equation unfolding `ZLattice.intSublatticeCount`. -/
theorem intSublatticeCount_def (n m : ℕ) :
    intSublatticeCount n m = Fintype.card (Matrix.HNFSet n m) := rfl

section BasisHNF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Λ : Submodule ℤ E} [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- In a fixed `ℤ`-basis `b` of `Λ`, sublattices of `Λ` of index `m` are in bijection with
`Matrix.HNFSet n m`. -/
noncomputable def sublatticeEquivHNF {n : ℕ} (b : Module.Basis (Fin n) ℤ Λ) (m : ℕ) :
    {S : Sublattice Λ // S.index = m} ≃ Matrix.HNFSet n m :=
  if hm : 0 < m then
    (Sublattice.equivOfBasis b hm).trans (Matrix.hnfSetEquivSubmodule n hm).symm
  else
    let _ : IsEmpty {S : Sublattice Λ // S.index = m} :=
      ⟨fun S ↦ S.1.index_ne_zero (by omega)⟩
    let _ : IsEmpty (Matrix.HNFSet n m) :=
      ⟨fun H ↦ by have := (Matrix.IsRowHNF.det_pos H.isRowHNF); have := H.det_eq; omega⟩
    @Equiv.equivOfIsEmpty {S : Sublattice Λ // S.index = m} (Matrix.HNFSet n m) _ _

/-- The row lattice of the HNF matrix associated to `S` is the coordinate image of `S` in `b`. -/
theorem rowLattice_sublatticeEquivHNF {n : ℕ} (b : Module.Basis (Fin n) ℤ Λ) (m : ℕ)
    (S : {S : Sublattice Λ // S.index = m}) :
    (Matrix.rowLattice ((sublatticeEquivHNF b m S).1)) =
      (S.1.toSubmodule.comap Λ.subtype).map (b.equivFun : Λ →ₗ[ℤ] (Fin n → ℤ)) := by
  have hm : 0 < m := S.2 ▸ S.1.index_pos
  simp only [sublatticeEquivHNF, hm, ↓reduceDIte, Equiv.trans_apply]
  exact congrArg (fun L : {L : Submodule ℤ (Fin n → ℤ) // L.toAddSubgroup.index = m} ↦ L.1)
    ((Matrix.hnfSetEquivSubmodule n hm).apply_symm_apply (Sublattice.equivOfBasis b hm S))

/-- There are only finitely many sublattices of `Λ` of any fixed index `m`. -/
theorem finite_sublattice_index_eq (m : ℕ) : Finite {S : Sublattice Λ // S.index = m} := by
  have := ZLattice.module_free ℝ Λ
  have hrank : Fintype.card (Module.Free.ChooseBasisIndex ℤ Λ) =
      Fintype.card (Fin (Module.finrank ℝ E)) := by
    rw [Fintype.card_fin, ← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ Λ]
  let b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ Λ :=
    (Module.Free.chooseBasis ℤ Λ).reindex (Fintype.equivOfCardEq hrank)
  exact Finite.of_equiv (Matrix.HNFSet (Module.finrank ℝ E) m) (sublatticeEquivHNF b m).symm

/-- Finiteness of `{S : Sublattice Λ // S.index = m}`. -/
instance instFiniteSublatticeIndexEq (m : ℕ) : Finite {S : Sublattice Λ // S.index = m} :=
  finite_sublattice_index_eq m

/-- `sublatticeCount Λ m` equals `Fintype.card (Matrix.HNFSet n m)` for any `Fin n`-basis of `Λ`.
-/
theorem sublatticeCount_eq_card_hnfSet {n : ℕ} (b : Module.Basis (Fin n) ℤ Λ) (m : ℕ) :
    sublatticeCount Λ m = Fintype.card (Matrix.HNFSet n m) := by
  rw [sublatticeCount_def, Nat.card_congr (sublatticeEquivHNF b m), Nat.card_eq_fintype_card]
end BasisHNF

/-- `sublatticeCount Λ m` equals `intSublatticeCount (Module.finrank ℝ E) m`. -/
theorem sublatticeCount_eq_intSublatticeCount {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (m : ℕ) :
    sublatticeCount Λ m = intSublatticeCount (Module.finrank ℝ E) m := by
  have := ZLattice.module_free ℝ Λ
  have hrank : Fintype.card (Module.Free.ChooseBasisIndex ℤ Λ) =
      Fintype.card (Fin (Module.finrank ℝ E)) := by
    rw [Fintype.card_fin, ← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ Λ]
  let b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ Λ :=
    (Module.Free.chooseBasis ℤ Λ).reindex (Fintype.equivOfCardEq hrank)
  exact sublatticeCount_eq_card_hnfSet b m

/-! ### Baake's Formula (1.1) and Siegel's Bound -/

/-- The finite set of `n`-tuples of positive divisors `(d₀, …, d_{n-1})` with `∏ i, d i = m`. -/
def divisorTuples (n m : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ m.divisors).filter fun d ↦ ∏ j, d j = m

theorem divisorTuples_def (n m : ℕ) :
    divisorTuples n m =
      (Fintype.piFinset fun _ : Fin n ↦ m.divisors).filter fun d ↦ ∏ j, d j = m := rfl

@[simp]
theorem mem_divisorTuples {n m : ℕ} {d : Fin n → ℕ} :
    d ∈ divisorTuples n m ↔ (∀ j, d j ∈ m.divisors) ∧ ∏ j, d j = m := by
  simp [divisorTuples_def, Fintype.mem_piFinset]

theorem mem_divisorTuples_iff {n m : ℕ} (hm : 0 < m) {d : Fin n → ℕ} :
    d ∈ divisorTuples n m ↔ (∀ j, 0 < d j) ∧ ∏ j, d j = m := by
  rw [mem_divisorTuples]
  refine ⟨fun ⟨hd, hprod⟩ ↦ ⟨fun j ↦ Nat.pos_of_mem_divisors (hd j), hprod⟩,
    fun ⟨hpos, hprod⟩ ↦ ⟨fun j ↦ Nat.mem_divisors.mpr ?_, hprod⟩⟩
  exact ⟨hprod ▸ Finset.dvd_prod_of_mem d (Finset.mem_univ j), hm.ne'⟩

/-- Equivalence decomposing `Matrix.HNFSet n m` as a sigma type over diagonal factor tuples
`d ∈ divisorTuples n m` and reduced off-diagonal entries `Fin (j : ℕ) → Fin (d j)`. -/
def hnfSetEquivSigma (n m : ℕ) :
    Matrix.HNFSet n m ≃ Σ d : divisorTuples n m, ∀ j : Fin n, Fin (j : ℕ) → Fin (d.1 j) where
  toFun H :=
    ⟨⟨fun j ↦ (H.1 j j).toNat, by
      have hm : 0 < m := by have := (Matrix.IsRowHNF.det_pos H.isRowHNF); have := H.det_eq; omega
      rw [mem_divisorTuples_iff hm]
      refine ⟨fun j ↦ by have := (Matrix.IsRowHNF.diag_pos H.isRowHNF) j; omega, Int.ofNat.inj ?_⟩
      calc ((∏ j, (H.1 j j).toNat : ℕ) : ℤ)
          = ∏ j, ((H.1 j j).toNat : ℤ) := by push_cast; rfl
        _ = ∏ j, H.1 j j := Finset.prod_congr rfl fun j _ ↦
            Int.toNat_of_nonneg ((Matrix.IsRowHNF.diag_pos H.isRowHNF) j).le
        _ = H.1.det := (Matrix.IsRowHNF.det_eq_prod_diag H.isRowHNF).symm
        _ = (m : ℤ) := H.det_eq⟩,
      fun j i ↦ ⟨(H.1 ⟨i.1, i.2.trans j.isLt⟩ j).toNat, by
        have hij : (⟨i.1, i.2.trans j.isLt⟩ : Fin n) < j := i.2
        have h0 := (Matrix.IsRowHNF.nonneg_of_lt H.isRowHNF) hij
        have hlt := (Matrix.IsRowHNF.lt_diag_of_lt H.isRowHNF) hij
        have hdiag := (Matrix.IsRowHNF.diag_pos H.isRowHNF) j
        zify; rw [Int.toNat_of_nonneg h0, Int.toNat_of_nonneg hdiag.le]; exact hlt⟩⟩
  invFun p :=
    ⟨Matrix.of fun i j ↦
      if h : i < j then ((p.2 j ⟨i.1, h⟩ : Fin (p.1.1 j)) : ℤ)
      else if i = j then (p.1.1 j : ℤ)
      else 0, by
      have hd_mem := mem_divisorTuples.mp p.1.2
      have hpos (j : Fin n) : 0 < p.1.1 j := Nat.pos_of_mem_divisors (hd_mem.1 j)
      have htri : (Matrix.of fun i j : Fin n ↦
          if h : i < j then ((p.2 j ⟨i.1, h⟩ : Fin (p.1.1 j)) : ℤ)
          else if i = j then (p.1.1 j : ℤ) else 0).IsUpperTriangular := fun i j hij ↦ by
        have hji : j < i := OrderDual.toDual_lt_toDual.mp hij
        simp [Matrix.of_apply, not_lt.mpr hji.le, hji.ne']
      refine ⟨?_, ?_⟩
      · rw [Matrix.isRowHNF_iff]
        refine ⟨htri, fun i ↦ by simp [Matrix.of_apply, hpos i],
          fun i j hij ↦ by simp [Matrix.of_apply, hij], fun i j hij ↦ ?_⟩
        simp only [Matrix.of_apply, hij, ↓reduceDIte, lt_self_iff_false, ↓reduceIte]
        exact_mod_cast (p.2 j ⟨i.1, hij⟩).isLt
      · rw [Matrix.det_of_isUpperTriangular htri]
        calc ∏ i : Fin n, (if h : i < i then ((p.2 i ⟨i.1, h⟩ : Fin (p.1.1 i)) : ℤ)
              else if i = i then (p.1.1 i : ℤ) else 0)
            = ∏ i : Fin n, (p.1.1 i : ℤ) := Finset.prod_congr rfl fun i _ ↦ by simp
          _ = ((∏ i : Fin n, p.1.1 i : ℕ) : ℤ) := by push_cast; rfl
          _ = (m : ℤ) := by rw [hd_mem.2]⟩
  left_inv H := Matrix.HNFSet.ext <| Matrix.ext fun i j ↦ by
    simp only [Matrix.of_apply]
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp only [hij, ↓reduceDIte]
      exact Int.toNat_of_nonneg ((Matrix.IsRowHNF.nonneg_of_lt H.isRowHNF) hij)
    · simp only [lt_self_iff_false, ↓reduceDIte, ↓reduceIte]
      exact Int.toNat_of_nonneg ((Matrix.IsRowHNF.diag_pos H.isRowHNF) i).le
    · simp only [hij.not_gt, ↓reduceDIte, hij.ne', ↓reduceIte]
      exact ((Matrix.IsRowHNF.isUpperTriangular H.isRowHNF) hij).symm
  right_inv p := by
    rcases p with ⟨⟨d, hd⟩, f⟩
    refine Sigma.ext (Subtype.ext (funext fun j ↦ by simp)) ?_
    refine Function.hfunext rfl fun j j' hj ↦ ?_
    subst hj
    refine Function.hfunext rfl fun i i' hi ↦ ?_
    subst hi
    refine (Fin.heq_ext_iff (by simp)).mpr ?_
    have hij : (⟨i.1, i.2.trans j.isLt⟩ : Fin n) < j := i.2
    simp only [Matrix.of_apply, hij, ↓reduceDIte]
    simp

/-- **Baake's formula (1.1)** for `intSublatticeCount n m`. -/
theorem intSublatticeCount_eq_sum_divisorTuples (n m : ℕ) :
    intSublatticeCount n m = ∑ d ∈ divisorTuples n m, ∏ j : Fin n, d j ^ (j : ℕ) := by
  rw [intSublatticeCount_def, Fintype.card_congr (hnfSetEquivSigma n m), Fintype.card_sigma]
  have hcard (d : divisorTuples n m) :
      Fintype.card (∀ j : Fin n, Fin (j : ℕ) → Fin (d.1 j)) = ∏ j : Fin n, d.1 j ^ (j : ℕ) := by
    rw [Fintype.card_pi]
    simp
  simp_rw [hcard]
  exact Finset.sum_coe_sort (divisorTuples n m) fun d ↦ ∏ j : Fin n, d j ^ (j : ℕ)

/-- **Baake's formula (1.1)** for the sublattice counting function `f_n(m)`. -/
theorem sublatticeCount_eq_sum_divisorTuples {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (m : ℕ) :
    sublatticeCount Λ m =
      ∑ d ∈ divisorTuples (Module.finrank ℝ E) m,
        ∏ j : Fin (Module.finrank ℝ E), d j ^ (j : ℕ) := by
  rw [sublatticeCount_eq_intSublatticeCount Λ m, intSublatticeCount_eq_sum_divisorTuples]

/-- **Siegel's bound** for `intSublatticeCount n m`: `f_n(m) ≤ m ^ (n ^ 2)`. -/
theorem intSublatticeCount_le_pow_sq (n m : ℕ) :
    intSublatticeCount n m ≤ m ^ (n ^ 2) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [intSublatticeCount_def]
  rw [intSublatticeCount_def]
  let f : Matrix.HNFSet n m → (Fin n → Fin n → Fin m) := fun H i j ↦
    if hij_eq : i = j then ⟨(H.1 i j).toNat - 1, by
      have h1 := (Matrix.IsRowHNF.diag_pos H.isRowHNF) i
      have h2 := H.det_eq ▸ (Matrix.IsRowHNF.diag_le_det H.isRowHNF) i
      subst hij_eq; omega⟩
    else if hij : i < j then ⟨(H.1 i j).toNat, by
      have h0 := (Matrix.IsRowHNF.nonneg_of_lt H.isRowHNF) hij
      have h1 := (Matrix.IsRowHNF.lt_diag_of_lt H.isRowHNF) hij
      have h2 := H.det_eq ▸ (Matrix.IsRowHNF.diag_le_det H.isRowHNF) j
      omega⟩
    else ⟨0, hm⟩
  have hf_diag (H : Matrix.HNFSet n m) (i : Fin n) : (f H i i).1 = (H.1 i i).toNat - 1 := by
    simp [f]
  have hf_lt (H : Matrix.HNFSet n m) {i j : Fin n} (hij : i < j) :
      (f H i j).1 = (H.1 i j).toNat := by
    simp [f, hij.ne, hij]
  have hf : Function.Injective f := fun H₁ H₂ h ↦ Matrix.HNFSet.ext <| Matrix.ext fun i j ↦ by
    have hij := congrArg (fun g : Fin n → Fin n → Fin m ↦ (g i j).1) h
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · rw [hf_lt H₁ hlt, hf_lt H₂ hlt] at hij
      have h0₁ := (Matrix.IsRowHNF.nonneg_of_lt H₁.isRowHNF) hlt
      have h0₂ := (Matrix.IsRowHNF.nonneg_of_lt H₂.isRowHNF) hlt
      omega
    · rw [hf_diag H₁ i, hf_diag H₂ i] at hij
      have h1 := (Matrix.IsRowHNF.diag_pos H₁.isRowHNF) i
      have h2 := (Matrix.IsRowHNF.diag_pos H₂.isRowHNF) i
      omega
    · rw [(Matrix.IsRowHNF.isUpperTriangular H₁.isRowHNF) hgt,
      (Matrix.IsRowHNF.isUpperTriangular H₂.isRowHNF) hgt]
  calc Fintype.card (Matrix.HNFSet n m)
      ≤ Fintype.card (Fin n → Fin n → Fin m) := Fintype.card_le_of_injective f hf
    _ = m ^ (n ^ 2) := by simp [pow_mul, sq]

/-- **Siegel's bound** for the sublattice counting function: `f_n(m) ≤ m ^ (n ^ 2)`. -/
theorem sublatticeCount_le_pow_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (m : ℕ) :
    sublatticeCount Λ m ≤ m ^ (Module.finrank ℝ E ^ 2) := by
  rw [sublatticeCount_eq_intSublatticeCount Λ m]
  exact intSublatticeCount_le_pow_sq (Module.finrank ℝ E) m
end Counting

/-! ### Co-cyclic Sublattices -/

section Cocyclic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Λ : Submodule ℤ E} [DiscreteTopology Λ]

/-- A sublattice `S` of `Λ` is *co-cyclic* if the quotient group `Λ / S` is cyclic. -/
def Sublattice.IsCocyclic (S : Sublattice Λ) : Prop :=
  IsAddCyclic (Λ ⧸ S.toSubmodule.comap Λ.subtype)

/-- Definitional equation unfolding `ZLattice.Sublattice.IsCocyclic`. -/
theorem Sublattice.isCocyclic_def (S : Sublattice Λ) :
    S.IsCocyclic = IsAddCyclic (Λ ⧸ S.toSubmodule.comap Λ.subtype) := rfl

/-- A sublattice `S` of `Λ` is co-cyclic if and only if `Λ = S + ℤ b` for some `b ∈ Λ`. -/
theorem Sublattice.isCocyclic_iff_exists_add (S : Sublattice Λ) :
    S.IsCocyclic ↔ ∃ b ∈ Λ, S.toSubmodule ⊔ Submodule.span ℤ {b} = Λ := by
  rw [isCocyclic_def, isAddCyclic_iff_exists_zmultiples_eq_top]
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨⟨b, hb⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine ⟨b, hb, le_antisymm (sup_le S.le_ambient (Submodule.span_le.mpr (by simpa))) ?_⟩
    intro x hx
    have hx_top : Submodule.Quotient.mk (⟨x, hx⟩ : Λ) ∈
        AddSubgroup.zmultiples (Submodule.Quotient.mk (⟨b, hb⟩ : Λ) :
          Λ ⧸ S.toSubmodule.comap Λ.subtype) := by rw [hq]; trivial
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hx_top
    have hk' : (Submodule.Quotient.mk (k • (⟨b, hb⟩ : Λ)) : Λ ⧸ S.toSubmodule.comap Λ.subtype) =
        Submodule.Quotient.mk ⟨x, hx⟩ := by
      rw [Submodule.Quotient.mk_smul]
      exact hk
    have hmem : x - k • b ∈ S.toSubmodule :=
      (Submodule.Quotient.eq (S.toSubmodule.comap Λ.subtype)).mp hk'.symm
    rw [show x = (x - k • b) + k • b by abel]
    exact Submodule.add_mem_sup hmem
      (Submodule.smul_mem (Submodule.span ℤ {b}) k (Submodule.subset_span rfl))
  · rintro ⟨b, hb, hsup⟩
    refine ⟨Submodule.Quotient.mk ⟨b, hb⟩, eq_top_iff.mpr fun q _ ↦ ?_⟩
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨s, hs, t, ht, hst⟩ := Submodule.mem_sup.mp (hsup.symm ▸ hx)
    obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp ht
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨k, (Submodule.Quotient.eq _).mpr ?_⟩
    change k • b - x ∈ S.toSubmodule
    rw [show k • b - x = -s by rw [← hst]; abel]
    exact S.toSubmodule.neg_mem hs

/-- Co-cyclicity is invariant under unimodular equivalence. -/
theorem Sublattice.UnimodularEquiv.isCocyclic_iff [FiniteDimensional ℝ E] [IsZLattice ℝ Λ]
    {S₁ S₂ : Sublattice Λ} (h : S₁.UnimodularEquiv S₂) :
    S₁.IsCocyclic ↔ S₂.IsCocyclic := by
  obtain ⟨e⟩ := h.quotientAddEquiv
  simp only [Sublattice.isCocyclic_def, isAddCyclic_iff_exists_zmultiples_eq_top]
  constructor <;> rintro ⟨q, hq⟩
  · refine ⟨e q, ?_⟩
    change AddSubgroup.zmultiples (e.toAddMonoidHom q) = ⊤
    rw [← AddMonoidHom.map_zmultiples, hq, ← AddMonoidHom.range_eq_map]
    exact AddMonoidHom.range_eq_top.mpr e.surjective
  · refine ⟨e.symm q, ?_⟩
    change AddSubgroup.zmultiples (e.symm.toAddMonoidHom q) = ⊤
    rw [← AddMonoidHom.map_zmultiples, hq, ← AddMonoidHom.range_eq_map]
    exact AddMonoidHom.range_eq_top.mpr e.symm.surjective
end Cocyclic
end ZLattice
end Papers.arxiv_2310_12519
