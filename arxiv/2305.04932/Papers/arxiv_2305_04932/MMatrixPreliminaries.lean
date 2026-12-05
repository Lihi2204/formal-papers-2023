module

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.LinearAlgebra.Matrix.GroupInverse
public import PaperLib.LinearAlgebra.Matrix.MMatrix

import PaperLib.LinearAlgebra.Endomorphism.AscentDescent
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Preliminaries on Group Inverses, Invertible M-Matrices, and Singular Irreducible M-Matrices

This module formalizes Section 1 (Introduction) of A. M. Encinas, Samir Mondal, and K. C. Sivakumar,
"On an Analogue of a Property of Singular $M$-matrices, for the Lyapunov and the Stein Operators"
(`arXiv:2305.04932v1`) under standard Lean axioms:

1. **Matrix group inverse characterizations**: unit specialization (`drazinInverse A = A⁻¹`),
   four-way equivalence of `IsGroupInvertible A` with range stabilization
   `R(A^2) = R(A)`, kernel stabilization `N(A^2) = N(A)`, and subspace complementarity
   `R(A) ⊕ N(A) = ℝ^n`, group invertibility of real symmetric matrices, non-existence of the group
   inverse for nonzero nilpotent matrices, and self-group-invertibility of idempotent matrices.
2. **Positive stability, monotonicity, and inverse positivity**: `Matrix.IsPositiveStable` (with
   eigenpair, Hurwitz negation, and complex-spectrum equivalences), `Matrix.IsMonotoneMatrix`,
   `Matrix.IsInverseNonneg`, and `Matrix.IsInversePos`.
3. **Characterizations of nonsingular $M$-matrices**: the seven-way equivalence for real
   $Z$-matrices among nonsingular $M$-matrices, strictly positive strict sub-invariance
   (`∃ x > 0, A x > 0`), positive-cone surjectivity (`∀ q > 0, ∃ x > 0, A x = q`), monotonicity,
   inverse nonnegativity, the $P$-matrix property, and positive stability; the spectral-shift
   characterization `perronRoot B < s` under `A = s • 1 - B` (`B ≥ 0`, `perronRoot B ≤ s`) along
   with a `2 × 2` counterexample to the reversed inequality printed in item (h); and the
   equivalence with `Matrix.IsInversePos` under block irreducibility.
4. **Singular irreducible $M$-matrices and range monotonicity**: `Matrix.IsAlmostMonotone`,
   singular irreducible $M$-matrix properties (`rank = card - 1`, strictly positive nullvector,
   group invertibility and nonnegativity of `drazinInverse A` on `Set.range A.mulVec`, nonsingular
   $M$-matrix proper principal submatrices, and almost monotonicity), `Matrix.IsRangeMonotone` with
   Plemmons' characterization via `drazinInverse A`, `Matrix.IsTriviallyRangeMonotone` with the
   `2 × 2` Laplacian verification, and trivial range monotonicity of singular irreducible
   $M$-matrices.

## Main declarations

* `Matrix.drazinInverse_eq_inv_of_isUnit`,
  `Matrix.isGroupInvertible_and_drazinInverse_eq_inv_of_isUnit`, `Matrix.isGroupInvertible_tfae`,
  `Matrix.isGroupInvertible_iff_range_sq_eq`, `Matrix.isGroupInvertible_iff_ker_sq_eq`,
  `Matrix.isGroupInvertible_iff_isCompl_ker_range`, `Matrix.IsSymm.isGroupInvertible`,
  `Matrix.not_isGroupInvertible_of_isNilpotent`,
  `Matrix.isGroupInvertible_and_drazinInverse_eq_self_of_sq_eq_self`.
* `Matrix.IsPositiveStable`, `Matrix.isPositiveStable_def`, `Matrix.isPositiveStable_iff`,
  `Matrix.isPositiveStable_iff_forall_eigenvector`,
  `Matrix.isPositiveStable_iff_neg_isHurwitzStable`,
  `Matrix.isPositiveStable_iff_forall_mem_spectrum`, `Matrix.IsMonotoneMatrix`,
  `Matrix.isMonotoneMatrix_def`, `Matrix.isMonotoneMatrix_iff`, `Matrix.IsInverseNonneg`,
  `Matrix.isInverseNonneg_def`, `Matrix.isInverseNonneg_iff`,
  `Matrix.isMonotoneMatrix_iff_isInverseNonneg`, `Matrix.IsInversePos`, `Matrix.isInversePos_def`,
  `Matrix.isInversePos_iff`.
* `Matrix.IsZMatrix.nonsingularMMatrix_tfae`,
  `Matrix.IsZMatrix.isNonsingularMMatrix_iff_exists_pos_mulVec_pos`,
  `Matrix.IsZMatrix.isNonsingularMMatrix_iff_forall_pos_exists_pos_mulVec_eq`,
  `Matrix.IsZMatrix.isNonsingularMMatrix_iff_isMonotoneMatrix`,
  `Matrix.IsZMatrix.isNonsingularMMatrix_iff_isInverseNonneg`,
  `Matrix.IsZMatrix.isNonsingularMMatrix_iff_isPMatrix`,
  `Matrix.IsZMatrix.isNonsingularMMatrix_iff_isPositiveStable`,
  `Matrix.isNonsingularMMatrix_iff_perronRoot_lt`,
  `Matrix.exists_nonsingularMMatrix_not_lt_perronRoot_fin_two`,
  `Matrix.IsZMatrix.isNonsingularMMatrix_iff_isInversePos_of_isBlockIrreducible`.
* `Matrix.IsAlmostMonotone`, `Matrix.isAlmostMonotone_def`, `Matrix.isAlmostMonotone_iff`,
  `Matrix.IsSingularMMatrix.isAlmostNonsingularMMatrix_of_isBlockIrreducible`,
  `Matrix.IsSingularMMatrix.rank_eq_card_sub_one_of_isBlockIrreducible`,
  `Matrix.IsSingularMMatrix.exists_pos_mulVec_eq_zero_of_isBlockIrreducible`,
  `Matrix.IsSingularMMatrix.isGroupInvertible_of_isBlockIrreducible`,
  `Matrix.IsSingularMMatrix.isGroupInvertible_and_drazinInverse_nonneg_on_range`,
  `Matrix.IsSingularMMatrix.submatrix_isNonsingularMMatrix_of_isBlockIrreducible`,
  `Matrix.IsSingularMMatrix.isAlmostMonotone_of_isBlockIrreducible`,
  `Matrix.IsSingularMMatrix.singularIrreducible_properties`.
* `Matrix.IsRangeMonotone`, `Matrix.isRangeMonotone_def`, `Matrix.isRangeMonotone_iff`,
  `Matrix.isRangeMonotone_iff_sq`,
  `Matrix.IsGroupInvertible.forall_drazinInverse_mulVec_nonneg_iff_isRangeMonotone`,
  `Matrix.IsRangeMonotone.isGroupInvertible`,
  `Matrix.isGroupInvertible_and_drazinInverse_nonneg_on_range_iff_isRangeMonotone`,
  `Matrix.IsTriviallyRangeMonotone`, `Matrix.isTriviallyRangeMonotone_def`,
  `Matrix.isTriviallyRangeMonotone_iff`, `Matrix.IsTriviallyRangeMonotone.isRangeMonotone`,
  `Matrix.isTriviallyRangeMonotone_iff_sq`, `Matrix.isTriviallyRangeMonotone_fin_two_laplacian`,
  `Matrix.IsSingularMMatrix.isTriviallyRangeMonotone_of_isBlockIrreducible`.

## Source correspondence

Corresponds to `main.tex`, Section 1 (lines 247–349) of
`arXiv:2305.04932v1`:
* Introductory reducibility and group-inverse remarks (lines 254–268): `Matrix.IsBlockReducible`,
  `Matrix.isBlockReducible_iff_exists_equiv_fromBlocks`, `Matrix.IsBlockIrreducible`,
  `Matrix.isGroupInvertible_iff_exists_mul_and_comm`, `Matrix.drazinInverse_eq_inv_of_isUnit`,
  `Matrix.isGroupInvertible_and_drazinInverse_eq_inv_of_isUnit`, `Matrix.isGroupInvertible_tfae`,
  `Matrix.isGroupInvertible_iff_range_sq_eq`, `Matrix.isGroupInvertible_iff_ker_sq_eq`,
  `Matrix.isGroupInvertible_iff_isCompl_ker_range`, `Matrix.IsSymm.isGroupInvertible`,
  `Matrix.not_isGroupInvertible_of_isNilpotent`,
  `Matrix.isGroupInvertible_and_drazinInverse_eq_self_of_sq_eq_self`.
* Definition 1.1 and M-matrix classes (lines 273–280): `Matrix.IsZMatrix`, `Matrix.IsMMatrix`,
  `Matrix.IsNonsingularMMatrix`, `Matrix.IsSingularMMatrix`.
* Theorem 1.2 (`\label{matrixcase}`, lines 284–299): `Matrix.IsPositiveStable`,
  `Matrix.IsMonotoneMatrix`, `Matrix.IsInverseNonneg`, `Matrix.IsInversePos`,
  `Matrix.IsZMatrix.nonsingularMMatrix_tfae`,
  `Matrix.IsZMatrix.isNonsingularMMatrix_iff_exists_pos_mulVec_pos`,
  `Matrix.IsZMatrix.isNonsingularMMatrix_iff_forall_pos_exists_pos_mulVec_eq`,
  `Matrix.IsZMatrix.isNonsingularMMatrix_iff_isMonotoneMatrix`,
  `Matrix.IsZMatrix.isNonsingularMMatrix_iff_isInverseNonneg`,
  `Matrix.IsZMatrix.isNonsingularMMatrix_iff_isPMatrix`,
  `Matrix.IsZMatrix.isNonsingularMMatrix_iff_isPositiveStable`,
  `Matrix.isNonsingularMMatrix_iff_perronRoot_lt`,
  `Matrix.exists_nonsingularMMatrix_not_lt_perronRoot_fin_two`,
  `Matrix.IsZMatrix.isNonsingularMMatrix_iff_isInversePos_of_isBlockIrreducible`.
* Theorem 1.3 (`\label{berplthm}`, lines 308–315): `Matrix.IsAlmostMonotone`,
  `Matrix.IsSingularMMatrix.rank_eq_card_sub_one_of_isBlockIrreducible`,
  `Matrix.IsSingularMMatrix.exists_pos_mulVec_eq_zero_of_isBlockIrreducible`,
  `Matrix.IsSingularMMatrix.isGroupInvertible_of_isBlockIrreducible`,
  `Matrix.IsSingularMMatrix.isGroupInvertible_and_drazinInverse_nonneg_on_range`,
  `Matrix.IsSingularMMatrix.submatrix_isNonsingularMMatrix_of_isBlockIrreducible`,
  `Matrix.IsSingularMMatrix.isAlmostMonotone_of_isBlockIrreducible`,
  `Matrix.IsSingularMMatrix.singularIrreducible_properties`.
* Definition 1.4 and Plemmons' remark (lines 321–326): `Matrix.IsRangeMonotone`,
  `Matrix.isRangeMonotone_iff_sq`,
  `Matrix.IsGroupInvertible.forall_drazinInverse_mulVec_nonneg_iff_isRangeMonotone`,
  `Matrix.isGroupInvertible_and_drazinInverse_nonneg_on_range_iff_isRangeMonotone`.
* Definition 1.5 and `2 × 2` example (lines 331–339): `Matrix.IsTriviallyRangeMonotone`,
  `Matrix.isTriviallyRangeMonotone_iff_sq`, `Matrix.isTriviallyRangeMonotone_fin_two_laplacian`.
* Theorem 1.6 (`\label{trivrangemon}`, lines 341–346):
  `Matrix.IsSingularMMatrix.isTriviallyRangeMonotone_of_isBlockIrreducible`.
-/

@[expose] public section

namespace Papers.arxiv_2305_04932

open scoped Matrix
open Polynomial

namespace Matrix

open _root_.Matrix

/-! ### 1. Introductory group-inverse characterizations for matrices -/

section GroupInversePreliminaries

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For an invertible real square matrix `A`, the group (Drazin) inverse coincides with the
ordinary matrix inverse `A⁻¹`. -/
theorem drazinInverse_eq_inv_of_isUnit {A : Matrix ι ι ℝ} (hA : IsUnit A) :
    drazinInverse A = A⁻¹ := by
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA
  refine (eq_drazinInverse_of_group_inverse ?_ ?_ ?_).symm
  · rw [mul_nonsing_inv A hdet, Matrix.one_mul]
  · rw [nonsing_inv_mul A hdet, Matrix.one_mul]
  · rw [mul_nonsing_inv A hdet, nonsing_inv_mul A hdet]

/-- Every invertible real square matrix `A` is group invertible and satisfies
`drazinInverse A = A⁻¹`. -/
theorem isGroupInvertible_and_drazinInverse_eq_inv_of_isUnit {A : Matrix ι ι ℝ} (hA : IsUnit A) :
    IsGroupInvertible A ∧ drazinInverse A = A⁻¹ :=
  ⟨hA.isGroupInvertible, drazinInverse_eq_inv_of_isUnit hA⟩

/-- Four-way characterization of group invertibility for a finite real square matrix `A`:
`IsGroupInvertible A`, range stabilization `range (A ^ 2) = range A`, kernel stabilization
`ker (A ^ 2) = ker A`, and subspace complementarity `IsCompl (ker A) (range A)`. -/
theorem isGroupInvertible_tfae (A : Matrix ι ι ℝ) :
    List.TFAE
      [ IsGroupInvertible A,
        LinearMap.range (A ^ 2).mulVecLin = LinearMap.range A.mulVecLin,
        LinearMap.ker (A ^ 2).mulVecLin = LinearMap.ker A.mulVecLin,
        IsCompl (LinearMap.ker A.mulVecLin) (LinearMap.range A.mulVecLin) ] := by
  let e : Matrix ι ι ℝ ≃ₐ[ℝ] Module.End ℝ (ι → ℝ) := Matrix.toLinAlgEquiv'
  have heA : e A = A.mulVecLin := rfl
  have heSq : (A ^ 2).mulVecLin = (A.mulVecLin : Module.End ℝ (ι → ℝ)) ^ 2 := map_pow e A 2
  have hEnd : IsGroupInvertible A ↔ IsGroupInvertible (A.mulVecLin : Module.End ℝ (ι → ℝ)) := by
    rw [← heA]
    exact ⟨fun h ↦ h.map e.toRingEquiv, fun h ↦ by simpa using h.map e.symm.toRingEquiv⟩
  tfae_have 1 ↔ 4 := hEnd.trans Module.End.isGroupInvertible_iff_isCompl_ker_range
  tfae_have 1 → 2 := fun h ↦ by
    rw [heSq]; exact (Module.End.isGroupInvertible_iff_ker_sq_eq_and_range_sq_eq.mp (hEnd.mp h)).2
  tfae_have 2 → 1 := fun hr ↦ by
    rw [isGroupInvertible_iff_rank_eq_rank_pow_two]
    change Module.finrank ℝ (LinearMap.range A.mulVecLin) =
      Module.finrank ℝ (LinearMap.range (A ^ 2).mulVecLin)
    rw [hr]
  tfae_have 1 → 3 := fun h ↦ by
    rw [heSq]; exact (Module.End.isGroupInvertible_iff_ker_sq_eq_and_range_sq_eq.mp (hEnd.mp h)).1
  tfae_have 3 → 1 := fun hk ↦ by
    rw [isGroupInvertible_iff_rank_eq_rank_pow_two]
    have hnull1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    have hnull2 := LinearMap.finrank_range_add_finrank_ker (A ^ 2).mulVecLin
    rw [hk] at hnull2
    change Module.finrank ℝ (LinearMap.range A.mulVecLin) =
      Module.finrank ℝ (LinearMap.range (A ^ 2).mulVecLin)
    omega
  tfae_finish

/-- A real square matrix `A` is group invertible iff `A ^ 2` and `A` have the same column space. -/
theorem isGroupInvertible_iff_range_sq_eq {A : Matrix ι ι ℝ} :
    IsGroupInvertible A ↔ LinearMap.range (A ^ 2).mulVecLin = LinearMap.range A.mulVecLin :=
  (isGroupInvertible_tfae A).out 1 2

/-- A real square matrix `A` is group invertible iff `A ^ 2` and `A` have the same null space. -/
theorem isGroupInvertible_iff_ker_sq_eq {A : Matrix ι ι ℝ} :
    IsGroupInvertible A ↔ LinearMap.ker (A ^ 2).mulVecLin = LinearMap.ker A.mulVecLin :=
  (isGroupInvertible_tfae A).out 1 3

/-- A real square matrix `A` is group invertible iff `ker A` and `range A` are complementary. -/
theorem isGroupInvertible_iff_isCompl_ker_range {A : Matrix ι ι ℝ} :
    IsGroupInvertible A ↔ IsCompl (LinearMap.ker A.mulVecLin) (LinearMap.range A.mulVecLin) :=
  (isGroupInvertible_tfae A).out 1 4

/-- Every real symmetric square matrix is group invertible. -/
theorem IsSymm.isGroupInvertible {A : Matrix ι ι ℝ} (hA : A.IsSymm) : IsGroupInvertible A :=
  (isHermitian_iff_isSymm.mpr hA).isGroupInvertible

/-- Every nonzero nilpotent real square matrix fails to be group invertible. -/
theorem not_isGroupInvertible_of_isNilpotent {A : Matrix ι ι ℝ} (hA : IsNilpotent A)
    (hne : A ≠ 0) : ¬ IsGroupInvertible A := fun hG ↦ by
  have hmul := IsGroupInvertible.mul_drazinInverse_mul hG
  rw [drazinInverse_of_isNilpotent hA, Matrix.mul_zero, Matrix.zero_mul] at hmul
  exact hne hmul.symm

/-- Every idempotent real matrix (`A ^ 2 = A`) is group invertible with `drazinInverse A = A`. -/
theorem isGroupInvertible_and_drazinInverse_eq_self_of_sq_eq_self {A : Matrix ι ι ℝ}
    (hA : A ^ 2 = A) : IsGroupInvertible A ∧ drazinInverse A = A := by
  have hidem : IsIdempotentElem A := by rwa [IsIdempotentElem, ← sq]
  exact ⟨hidem.isGroupInvertible, hidem.drazinInverse_eq_self⟩

end GroupInversePreliminaries

/-! ### 2. Positive stability, monotonicity, and inverse nonnegativity / positivity -/

section PositiveStability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real square matrix `A : Matrix ι ι ℝ` is **positive stable** if every complex root of its
characteristic polynomial has strictly positive real part. -/
def IsPositiveStable (A : Matrix ι ι ℝ) : Prop := ∀ z : ℂ, aeval z A.charpoly = 0 → 0 < z.re
/-- Definitional expansion of `Matrix.IsPositiveStable`. -/
theorem isPositiveStable_def (A : Matrix ι ι ℝ) :
    IsPositiveStable A ↔ ∀ z : ℂ, aeval z A.charpoly = 0 → 0 < z.re := Iff.rfl
@[simp, grind =] theorem isPositiveStable_iff {A : Matrix ι ι ℝ} :
    IsPositiveStable A ↔ ∀ z : ℂ, aeval z A.charpoly = 0 → 0 < z.re := Iff.rfl

private lemma aeval_charpoly_eq_zero_iff_exists_eigenvector (A : Matrix ι ι ℝ) (z : ℂ) :
    aeval z A.charpoly = 0 ↔
      ∃ v : ι → ℂ, v ≠ 0 ∧ (A.map Complex.ofRealHom) *ᵥ v = z • v := by
  have haeval : aeval z A.charpoly = (A.map (algebraMap ℝ ℂ)).charpoly.eval z := by
    rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  rw [haeval, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  have hmap : A.map (algebraMap ℝ ℂ) = A.map Complex.ofRealHom := rfl
  rw [hmap]
  simp [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero, eq_comm]

/-- Eigenvector characterization of positive stability: `IsPositiveStable A` holds if and only if
every complex eigenpair `(z, v)` (`v ≠ 0`) of `A` satisfies `0 < z.re`. -/
theorem isPositiveStable_iff_forall_eigenvector {A : Matrix ι ι ℝ} :
    IsPositiveStable A ↔
      ∀ (z : ℂ) (v : ι → ℂ), v ≠ 0 → (A.map Complex.ofRealHom) *ᵥ v = z • v → 0 < z.re := by
  rw [isPositiveStable_iff]
  exact ⟨fun hA z v hv hmv ↦ hA z ((aeval_charpoly_eq_zero_iff_exists_eigenvector A z).mpr
      ⟨v, hv, hmv⟩),
    fun heig z hz ↦ let ⟨v, hv, hmv⟩ := (aeval_charpoly_eq_zero_iff_exists_eigenvector A z).mp hz
      heig z v hv hmv⟩

/-- A real square matrix `A` is positive stable if and only if `-A` is Hurwitz stable. -/
theorem isPositiveStable_iff_neg_isHurwitzStable {A : Matrix ι ι ℝ} :
    IsPositiveStable A ↔ (-A).IsHurwitzStable := by
  rw [isPositiveStable_iff_forall_eigenvector, isHurwitzStable_iff_forall_eigenvector]
  have hmap : (-A).map (algebraMap ℝ ℂ) = -(A.map Complex.ofRealHom) := by ext i j; simp
  rw [hmap]
  refine ⟨fun h z v hv hmv ↦ ?_, fun h z v hv hmv ↦ ?_⟩
  · rw [neg_mulVec, neg_eq_iff_eq_neg, ← neg_smul] at hmv
    simpa using h (-z) v hv hmv
  · have hmv' : -(A.map Complex.ofRealHom) *ᵥ v = (-z) • v := by rw [neg_mulVec, hmv, neg_smul]
    simpa using h (-z) v hv hmv'

/-- Spectral characterization of positive stability: `IsPositiveStable A` holds if and only if
every `μ ∈ spectrum ℂ (A.map Complex.ofRealHom)` has strictly positive real part. -/
theorem isPositiveStable_iff_forall_mem_spectrum {A : Matrix ι ι ℝ} :
    IsPositiveStable A ↔ ∀ μ ∈ spectrum ℂ (A.map Complex.ofRealHom), 0 < μ.re := by
  rw [isPositiveStable_iff_forall_eigenvector]
  have hcoe : (A.map Complex.ofRealHom : Matrix ι ι ℂ) = A.map Complex.ofReal := by ext i j; rfl
  refine ⟨fun h μ hμ ↦ ?_, fun h μ v hv hmv ↦ h μ ?_⟩
  · rw [hcoe, mem_spectrum_iff_exists_mulVec_eq_smul] at hμ
    obtain ⟨v, hv, hmv⟩ := hμ
    exact h μ v hv (hcoe.symm ▸ hmv)
  · rw [hcoe, mem_spectrum_iff_exists_mulVec_eq_smul]
    exact ⟨v, hv, hcoe ▸ hmv⟩

end PositiveStability

section MonotoneMatrixDef
variable {ι : Type*} [Fintype ι]

/-- A real square matrix `A : Matrix ι ι ℝ` is **monotone** (Collatz–Ostrowski inverse-monotone)
if `0 ≤ A *ᵥ x` entrywise implies `0 ≤ x` entrywise for every `x : ι → ℝ`. -/
def IsMonotoneMatrix (A : Matrix ι ι ℝ) : Prop := ∀ x : ι → ℝ, 0 ≤ A *ᵥ x → 0 ≤ x
/-- Definitional expansion of `Matrix.IsMonotoneMatrix`. -/
theorem isMonotoneMatrix_def (A : Matrix ι ι ℝ) :
    IsMonotoneMatrix A ↔ ∀ x : ι → ℝ, 0 ≤ A *ᵥ x → 0 ≤ x := Iff.rfl
@[simp, grind =] theorem isMonotoneMatrix_iff {A : Matrix ι ι ℝ} :
    IsMonotoneMatrix A ↔ ∀ x : ι → ℝ, 0 ≤ A *ᵥ x → 0 ≤ x := Iff.rfl
end MonotoneMatrixDef

section InverseNonnegPos
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real square matrix `A : Matrix ι ι ℝ` is **inverse-nonnegative** if `A` is invertible
(`IsUnit A`) and `A⁻¹` is entrywise nonnegative. -/
def IsInverseNonneg (A : Matrix ι ι ℝ) : Prop := IsUnit A ∧ A⁻¹.IsEntrywiseNonneg
/-- Definitional expansion of `Matrix.IsInverseNonneg`. -/
theorem isInverseNonneg_def (A : Matrix ι ι ℝ) :
    IsInverseNonneg A ↔ IsUnit A ∧ A⁻¹.IsEntrywiseNonneg := Iff.rfl
@[simp, grind =] theorem isInverseNonneg_iff {A : Matrix ι ι ℝ} :
    IsInverseNonneg A ↔ IsUnit A ∧ A⁻¹.IsEntrywiseNonneg := Iff.rfl

/-- A real square matrix `A : Matrix ι ι ℝ` is **inverse-positive** if `A` is invertible
(`IsUnit A`) and every entry of `A⁻¹` is strictly positive. -/
def IsInversePos (A : Matrix ι ι ℝ) : Prop := IsUnit A ∧ ∀ i j : ι, 0 < A⁻¹ i j
/-- Definitional expansion of `Matrix.IsInversePos`. -/
theorem isInversePos_def (A : Matrix ι ι ℝ) :
    IsInversePos A ↔ IsUnit A ∧ ∀ i j : ι, 0 < A⁻¹ i j := Iff.rfl
@[simp, grind =] theorem isInversePos_iff {A : Matrix ι ι ℝ} :
    IsInversePos A ↔ IsUnit A ∧ ∀ i j : ι, 0 < A⁻¹ i j := Iff.rfl

/-- Collatz's equivalence for arbitrary finite real square matrices: `A` is monotone
(`0 ≤ A *ᵥ x → 0 ≤ x`) if and only if `A` is invertible and `A⁻¹` is entrywise nonnegative. -/
theorem isMonotoneMatrix_iff_isInverseNonneg {A : Matrix ι ι ℝ} :
    IsMonotoneMatrix A ↔ IsInverseNonneg A := by
  rw [isMonotoneMatrix_iff, isInverseNonneg_iff]
  constructor
  · intro hMono
    have hinj : Function.Injective A.mulVec := fun u v huv ↦
      le_antisymm (sub_nonneg.mp (hMono (v - u) (by rw [mulVec_sub, huv, sub_self])))
        (sub_nonneg.mp (hMono (u - v) (by rw [mulVec_sub, huv, sub_self])))
    have hunit : IsUnit A := mulVec_injective_iff_isUnit.mp hinj
    have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hunit
    refine ⟨hunit, isEntrywiseNonneg_iff.mpr fun i j ↦ ?_⟩
    let w : ι → ℝ := A⁻¹ *ᵥ Pi.single j 1
    have hAw : A *ᵥ w = Pi.single j 1 := by
      rw [mulVec_mulVec, mul_nonsing_inv A hdet, one_mulVec]
    have hAw_nn : 0 ≤ A *ᵥ w := by
      rw [hAw]
      intro k
      rcases eq_or_ne k j with rfl | hkj <;> simp [*]
    simpa [w] using hMono w hAw_nn i
  · rintro ⟨hunit, hnn⟩ x hAx
    have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hunit
    have hx : x = A⁻¹ *ᵥ (A *ᵥ x) := by rw [mulVec_mulVec, nonsing_inv_mul A hdet, one_mulVec]
    rw [hx]; intro i; exact hnn.mulVec_nonneg hAx i

end InverseNonnegPos

/-! ### 3. Characterizations of nonsingular M-matrices -/

private lemma exists_shift_nonneg_of_isZMatrix {κ : Type*} [Finite κ] [DecidableEq κ]
    {A : Matrix κ κ ℝ} (hZ : A.IsZMatrix) :
    ∃ α : ℝ, 0 < α ∧ (∀ i, A i i < α) ∧ (α • (1 : Matrix κ κ ℝ) - A).IsEntrywiseNonneg := by
  let _ := Fintype.ofFinite κ
  let α : ℝ := 1 + ∑ i : κ, max (A i i) 0
  have hα_pos : 0 < α := by
    have hsum : 0 ≤ ∑ i : κ, max (A i i) 0 := Finset.sum_nonneg fun i _ ↦ le_max_right _ _
    linarith
  have hα_gt : ∀ i : κ, A i i < α := fun i ↦ by
    have hle : A i i ≤ ∑ j : κ, max (A j j) 0 :=
      (le_max_left (A i i) 0).trans <|
        Finset.single_le_sum (fun j _ ↦ le_max_right (A j j) 0) (Finset.mem_univ i)
    linarith
  refine ⟨α, hα_pos, hα_gt, isEntrywiseNonneg_iff.mpr fun i j ↦ ?_⟩
  change 0 ≤ α * (1 : Matrix κ κ ℝ) i j - A i j
  by_cases hij : i = j
  · subst hij; rw [one_apply_eq, mul_one]; exact (sub_pos.mpr (hα_gt i)).le
  · rw [one_apply_ne hij, mul_zero, zero_sub, neg_nonneg]; exact hZ.offDiag_nonpos hij

section NonsingularMMatrixCharacterizations

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma isMonotoneMatrix_of_isZMatrix_of_isPMatrix {A : Matrix ι ι ℝ}
    (hZ : A.IsZMatrix) (hP : A.IsPMatrix) : IsMonotoneMatrix A := by
  rw [isMonotoneMatrix_iff]
  intro x hAx
  let z : ι → ℝ := fun i ↦ max (x i) 0
  let y : ι → ℝ := fun i ↦ max (-x i) 0
  have hz0 : ∀ i, 0 ≤ z i := fun i ↦ le_max_right _ _
  have hy0 : ∀ i, 0 ≤ y i := fun i ↦ le_max_right _ _
  have hdecomp : x = z - y := by
    ext i
    simp only [z, y, Pi.sub_apply]
    rcases le_total 0 (x i) with hxi | hxi
    · rw [max_eq_left hxi, max_eq_right (neg_nonpos.mpr hxi), sub_zero]
    · rw [max_eq_right hxi, max_eq_left (neg_nonneg.mpr hxi), zero_sub, neg_neg]
  have hy_eq_zero : y = 0 := by
    by_contra hy_ne
    obtain ⟨i, hi⟩ := hP.exists_mul_mulVec_pos hy_ne
    have hyi_pos : 0 < y i := by
      rcases eq_or_lt_of_le (hy0 i) with h0 | hpos
      · rw [← h0, zero_mul] at hi; exact (lt_irrefl 0 hi).elim
      · exact hpos
    have hxi_neg : x i < 0 := by
      by_contra hge
      push Not at hge
      have hyi0 : y i = 0 := max_eq_right (neg_nonpos.mpr hge)
      linarith
    have hzi0 : z i = 0 := max_eq_right hxi_neg.le
    have hAz_nonpos : (A *ᵥ z) i ≤ 0 := by
      rw [mulVec, dotProduct]
      refine Finset.sum_nonpos fun j _ ↦ ?_
      rcases eq_or_ne j i with rfl | hji
      · rw [hzi0, mul_zero]
      · exact mul_nonpos_of_nonpos_of_nonneg (hZ.offDiag_nonpos hji.symm) (hz0 j)
    have hAy_eq : (A *ᵥ y) i = (A *ᵥ z) i - (A *ᵥ x) i := by
      have hsub : A *ᵥ x = A *ᵥ z - A *ᵥ y := by rw [hdecomp, mulVec_sub]
      have hsub_i := congrFun hsub i
      simp only [Pi.sub_apply] at hsub_i
      linarith
    have hAxi : 0 ≤ (A *ᵥ x) i := hAx i
    have hAy_nonpos : (A *ᵥ y) i ≤ 0 := by linarith
    have hprod_nonpos : y i * (A *ᵥ y) i ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hyi_pos.le hAy_nonpos
    linarith
  intro i
  change 0 ≤ x i
  have hyi : max (-x i) 0 = 0 := congrFun hy_eq_zero i
  have hle : -x i ≤ 0 := hyi ▸ le_max_left (-x i) 0
  linarith

private lemma forall_pos_exists_pos_mulVec_eq_of_isInverseNonneg {A : Matrix ι ι ℝ}
    (hInv : IsInverseNonneg A) :
    ∀ q : ι → ℝ, (∀ i, 0 < q i) → ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ A *ᵥ x = q := by
  obtain ⟨hunit, hnn⟩ := isInverseNonneg_iff.mp hInv
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hunit
  intro q hq
  refine ⟨A⁻¹ *ᵥ q, fun i ↦ ?_, by rw [mulVec_mulVec, mul_nonsing_inv A hdet, one_mulVec]⟩
  have hrow_ne : ∃ j : ι, A⁻¹ i j ≠ 0 := by
    by_contra hall
    push Not at hall
    have hii : (A⁻¹ * A) i i = 1 := by rw [nonsing_inv_mul A hdet, one_apply_eq]
    rw [Matrix.mul_apply] at hii
    have hsum0 : ∑ j : ι, A⁻¹ i j * A j i = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hall j, zero_mul]
    linarith
  obtain ⟨j₀, hj₀⟩ := hrow_ne
  have hj₀_pos : 0 < A⁻¹ i j₀ := lt_of_le_of_ne (hnn.apply i j₀) hj₀.symm
  rw [mulVec, dotProduct]
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hnn.apply i j) (hq j).le)
    ⟨j₀, Finset.mem_univ j₀, mul_pos hj₀_pos (hq j₀)⟩

private lemma isPMatrix_of_isZMatrix_of_exists_pos_mulVec_pos {A : Matrix ι ι ℝ}
    (hZ : A.IsZMatrix) (hex : ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ ∀ i, 0 < (A *ᵥ x) i) :
    A.IsPMatrix := by
  obtain ⟨x, hx, hAx⟩ := hex
  let B : Matrix ι ι ℝ := A * diagonal x
  rw [← isPMatrix_mul_diagonal_iff hx]
  have hBrow : ∀ i : ι, B.offDiagRowSum i < B i i := fun i ↦ by
    have hBij_nonpos : ∀ j ≠ i, B i j ≤ 0 := fun j hji ↦ by
      change (A * diagonal x) i j ≤ 0
      rw [mul_diagonal]
      exact mul_nonpos_of_nonpos_of_nonneg (hZ.offDiag_nonpos hji.symm) (hx j).le
    have hoff : B.offDiagRowSum i = -∑ j ∈ Finset.univ.erase i, B i j := by
      rw [offDiagRowSum_def, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonpos (hBij_nonpos j (Finset.mem_erase.mp hj).1)]
    have hsplit : (A *ᵥ x) i = B i i + ∑ j ∈ Finset.univ.erase i, B i j := by
      have hsum : (A *ᵥ x) i = ∑ j : ι, B i j := by
        simp only [mulVec, dotProduct, B, mul_diagonal]
      rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    linarith [hAx i]
  have hBdiag : ∀ i : ι, 0 < B i i := fun i ↦
    (B.offDiagRowSum_nonneg i).trans_lt (hBrow i)
  have hBdom : B.IsStrictlyRowDiagDominant := by
    rw [isStrictlyRowDiagDominant_iff]
    intro i
    rw [Real.norm_eq_abs, abs_of_pos (hBdiag i)]
    exact hBrow i
  exact isPMatrix_of_isStrictlyRowDiagDominant_of_diag_pos hBdom hBdiag

private lemma isPositiveStable_of_isNonsingularMMatrix {A : Matrix ι ι ℝ}
    (hA : A.IsNonsingularMMatrix) : IsPositiveStable A := by
  obtain ⟨α, N, _, _, hρ, rfl⟩ := isNonsingularMMatrix_iff.mp hA
  rw [isPositiveStable_iff_forall_eigenvector]
  intro z v hv hmv
  have hNv : (N.map Complex.ofReal) *ᵥ v = ((α : ℂ) - z) • v := by
    have hmap : (α • (1 : Matrix ι ι ℝ) - N).map Complex.ofRealHom =
        (α : ℂ) • (1 : Matrix ι ι ℂ) - N.map Complex.ofReal := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hmap, sub_mulVec, smul_mulVec, one_mulVec] at hmv
    ext i
    have hi := congrFun hmv i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linear_combination -hi
  have hmem : (α : ℂ) - z ∈ spectrum ℂ (N.map Complex.ofReal) :=
    mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, hNv⟩
  have hle : (‖(α : ℂ) - z‖₊ : ENNReal) ≤ spectralRadius ℂ (N.map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂_of_le ((α : ℂ) - z) hmem le_rfl
  rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot N, ← ENNReal.ofReal_coe_nnreal,
    coe_nnNorm] at hle
  have hnorm : ‖(α : ℂ) - z‖ ≤ perronRoot N :=
    (ENNReal.ofReal_le_ofReal_iff (perronRoot_nonneg N)).mp hle
  have hre : α - z.re ≤ ‖(α : ℂ) - z‖ := by
    simpa [Complex.sub_re, Complex.ofReal_re] using Complex.re_le_norm ((α : ℂ) - z)
  linarith

private lemma isNonsingularMMatrix_of_isZMatrix_of_isPositiveStable {A : Matrix ι ι ℝ}
    (hZ : A.IsZMatrix) (hPos : IsPositiveStable A) : A.IsNonsingularMMatrix := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · exact isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
      ⟨hZ, isPMatrix_iff.mpr fun s ⟨i, _⟩ ↦ isEmptyElim i⟩
  · obtain ⟨α, hα_pos, _, hN⟩ := exists_shift_nonneg_of_isZMatrix hZ
    let N : Matrix ι ι ℝ := α • (1 : Matrix ι ι ℝ) - A
    obtain ⟨r, hr0, hspec, v, _, hvne, hNv⟩ :=
      exists_mulVec_eq_smul_of_nonneg (fun i j ↦ hN.apply i j)
    have hρeq : perronRoot N = r := by rw [perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
    have hAv : A *ᵥ v = (α - r) • v := by
      have hAN : A = α • (1 : Matrix ι ι ℝ) - N := by simp [N]
      rw [hAN, sub_mulVec, smul_mulVec, one_mulVec, hNv, sub_smul]
    let vc : ι → ℂ := fun i ↦ (v i : ℂ)
    have hvc_ne : vc ≠ 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hvne
      exact Function.ne_iff.mpr ⟨i, by simpa [vc] using hi⟩
    have hAvc : (A.map Complex.ofRealHom) *ᵥ vc = ((α - r : ℝ) : ℂ) • vc := by
      ext i; simpa [vc, mulVec, dotProduct] using congrArg Complex.ofReal (congrFun hAv i)
    have hre_pos :=
      (isPositiveStable_iff_forall_eigenvector.mp hPos) ((α - r : ℝ) : ℂ) vc hvc_ne hAvc
    simp only [Complex.ofReal_re] at hre_pos
    exact isNonsingularMMatrix_iff.mpr ⟨α, N, hα_pos.le, hN, by linarith, by simp [N]⟩

/-- **Seven-way characterization of nonsingular $M$-matrices** among real $Z$-matrices:
for any real $Z$-matrix `A : Matrix ι ι ℝ`, the following conditions are equivalent:
1. `A.IsNonsingularMMatrix`;
2. there exists a strictly positive vector `x` such that `A *ᵥ x` is strictly positive;
3. for every strictly positive `q`, there exists a strictly positive `x` with `A *ᵥ x = q`;
4. `IsMonotoneMatrix A` (`0 ≤ A *ᵥ x → 0 ≤ x`);
5. `IsInverseNonneg A` (`IsUnit A ∧ A⁻¹.IsEntrywiseNonneg`);
6. `A.IsPMatrix` (every nonempty principal minor of `A` is positive);
7. `IsPositiveStable A` (every complex eigenvalue of `A` has positive real part). -/
theorem IsZMatrix.nonsingularMMatrix_tfae {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix) :
    List.TFAE
      [ A.IsNonsingularMMatrix,
        ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ ∀ i, 0 < (A *ᵥ x) i,
        ∀ q : ι → ℝ, (∀ i, 0 < q i) → ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ A *ᵥ x = q,
        IsMonotoneMatrix A,
        IsInverseNonneg A,
        A.IsPMatrix,
        IsPositiveStable A ] := by
  tfae_have 1 ↔ 6 :=
    isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.trans (and_iff_right hZ)
  tfae_have 6 → 4 := isMonotoneMatrix_of_isZMatrix_of_isPMatrix hZ
  tfae_have 4 ↔ 5 := isMonotoneMatrix_iff_isInverseNonneg
  tfae_have 5 → 3 := forall_pos_exists_pos_mulVec_eq_of_isInverseNonneg
  tfae_have 3 → 2 := fun h3 ↦ by
    obtain ⟨x, hx, hAx⟩ := h3 (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
    exact ⟨x, hx, fun i ↦ by rw [hAx]; exact zero_lt_one⟩
  tfae_have 2 → 6 := isPMatrix_of_isZMatrix_of_exists_pos_mulVec_pos hZ
  tfae_have 1 → 7 := isPositiveStable_of_isNonsingularMMatrix
  tfae_have 7 → 1 := isNonsingularMMatrix_of_isZMatrix_of_isPositiveStable hZ
  tfae_finish

/-- A real $Z$-matrix `A` is a nonsingular $M$-matrix iff `∃ x > 0, A *ᵥ x > 0`. -/
theorem IsZMatrix.isNonsingularMMatrix_iff_exists_pos_mulVec_pos {A : Matrix ι ι ℝ}
    (hZ : A.IsZMatrix) :
    A.IsNonsingularMMatrix ↔ ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ ∀ i, 0 < (A *ᵥ x) i :=
  (IsZMatrix.nonsingularMMatrix_tfae hZ).out 1 2

/-- A real $Z$-matrix `A` is a nonsingular $M$-matrix iff every `q > 0` equals `A *ᵥ x` (`x > 0`).
-/
theorem IsZMatrix.isNonsingularMMatrix_iff_forall_pos_exists_pos_mulVec_eq {A : Matrix ι ι ℝ}
    (hZ : A.IsZMatrix) :
    A.IsNonsingularMMatrix ↔
      ∀ q : ι → ℝ, (∀ i, 0 < q i) → ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ A *ᵥ x = q :=
  (IsZMatrix.nonsingularMMatrix_tfae hZ).out 1 3

/-- A real $Z$-matrix `A` is a nonsingular $M$-matrix iff `A` is monotone (`0 ≤ A *ᵥ x → 0 ≤ x`). -/
theorem IsZMatrix.isNonsingularMMatrix_iff_isMonotoneMatrix {A : Matrix ι ι ℝ}
    (hZ : A.IsZMatrix) : A.IsNonsingularMMatrix ↔ IsMonotoneMatrix A :=
  (IsZMatrix.nonsingularMMatrix_tfae hZ).out 1 4

/-- A real $Z$-matrix `A` is a nonsingular $M$-matrix iff `A` is inverse-nonnegative. -/
theorem IsZMatrix.isNonsingularMMatrix_iff_isInverseNonneg {A : Matrix ι ι ℝ}
    (hZ : A.IsZMatrix) : A.IsNonsingularMMatrix ↔ IsInverseNonneg A :=
  (IsZMatrix.nonsingularMMatrix_tfae hZ).out 1 5

/-- A real $Z$-matrix `A` is a nonsingular $M$-matrix iff `A` is a $P$-matrix. -/
theorem IsZMatrix.isNonsingularMMatrix_iff_isPMatrix {A : Matrix ι ι ℝ}
    (hZ : A.IsZMatrix) : A.IsNonsingularMMatrix ↔ A.IsPMatrix :=
  (IsZMatrix.nonsingularMMatrix_tfae hZ).out 1 6

/-- A real $Z$-matrix `A` is a nonsingular $M$-matrix iff `A` is positive stable. -/
theorem IsZMatrix.isNonsingularMMatrix_iff_isPositiveStable {A : Matrix ι ι ℝ}
    (hZ : A.IsZMatrix) : A.IsNonsingularMMatrix ↔ IsPositiveStable A :=
  (IsZMatrix.nonsingularMMatrix_tfae hZ).out 1 7

/-- **Spectral-shift characterization of nonsingular $M$-matrices**: on a nonempty finite index
type, if `A = s • 1 - B` for an entrywise nonnegative matrix `B` and scalar `s ≥ perronRoot B`,
then `A` is a nonsingular $M$-matrix if and only if `perronRoot B < s`. -/
theorem isNonsingularMMatrix_iff_perronRoot_lt [Nonempty ι] {A B : Matrix ι ι ℝ} {s : ℝ}
    (hB : B.IsEntrywiseNonneg) (hs : perronRoot B ≤ s) (hA : A = s • 1 - B) :
    A.IsNonsingularMMatrix ↔ perronRoot B < s := by
  refine ⟨fun hns ↦ lt_of_le_of_ne hs fun hEq ↦ ?_, fun hlt ↦
    isNonsingularMMatrix_iff.mpr ⟨s, B, (perronRoot_nonneg B).trans hlt.le, hB, hlt, hA⟩⟩
  obtain ⟨r, hr0, hspec, v, _, hvne, hBv⟩ :=
    exists_mulVec_eq_smul_of_nonneg (fun i j ↦ hB.apply i j)
  have hρr : perronRoot B = r := by rw [perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
  have hAv : A *ᵥ v = 0 := by
    rw [hA, sub_mulVec, smul_mulVec, one_mulVec, hBv, hρr.symm.trans hEq, sub_self]
  exact hns.det_ne_zero (exists_mulVec_eq_zero_iff.mp ⟨v, hvne, hAv⟩)

/-- Concrete `2 × 2` counterexample to the reversed inequality `s < perronRoot B` under
`A = s • 1 - B`, `B ≥ 0`, `perronRoot B ≤ s`: taking `A = 1`, `s = 1`, and `B = 0` yields a
nonsingular $M$-matrix for which `s < perronRoot B` fails (`perronRoot 0 = 0 < 1`). -/
theorem exists_nonsingularMMatrix_not_lt_perronRoot_fin_two :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ),
      A.IsZMatrix ∧ A.IsNonsingularMMatrix ∧ B.IsEntrywiseNonneg ∧
        perronRoot B ≤ s ∧ A = s • 1 - B ∧ ¬ (s < perronRoot B) := by
  have hlt : perronRoot (0 : Matrix (Fin 2) (Fin 2) ℝ) ^ 1 < (1 : ℝ) / 2 :=
    perronRoot_lt_of_pow_rowSum_lt (A := (0 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ _ ↦ le_rfl)
      Nat.one_pos fun i ↦ by rw [pow_one]; norm_num
  have hZ1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsZMatrix := by
    simpa [diagonal_one] using isZMatrix_diagonal (fun _ : Fin 2 ↦ (1 : ℝ))
  refine ⟨1, 0, 1, hZ1, isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr ⟨hZ1, isPMatrix_one⟩,
    isEntrywiseNonneg_zero, by linarith, by simp, by linarith⟩

/-- **Irreducible inverse-positivity characterization**: a block-irreducible real $Z$-matrix `A`
is a nonsingular $M$-matrix if and only if `A` is invertible and `A⁻¹` has strictly positive
entries everywhere (`IsInversePos A`). -/
theorem IsZMatrix.isNonsingularMMatrix_iff_isInversePos_of_isBlockIrreducible {A : Matrix ι ι ℝ}
    (hZ : A.IsZMatrix) (hIrr : A.IsBlockIrreducible) :
    A.IsNonsingularMMatrix ↔ IsInversePos A := by
  rw [IsZMatrix.isNonsingularMMatrix_iff_isInverseNonneg hZ, isInverseNonneg_iff, isInversePos_iff]
  constructor
  · rintro ⟨hunit, hnn⟩
    refine ⟨hunit, fun i₀ j₀ ↦ ?_⟩
    have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hunit
    refine lt_of_le_of_ne (hnn.apply i₀ j₀) fun hzero0 ↦ ?_
    let v : ι → ℝ := A⁻¹ *ᵥ Pi.single j₀ 1
    have hv_eq : ∀ k : ι, v k = A⁻¹ k j₀ := fun k ↦ by simp [v]
    have hv_nn : ∀ k : ι, 0 ≤ v k := fun k ↦ (hv_eq k).symm ▸ hnn.apply k j₀
    have hvi₀ : v i₀ = 0 := (hv_eq i₀).trans hzero0.symm
    have hAv : A *ᵥ v = Pi.single j₀ 1 := by
      rw [mulVec_mulVec, mul_nonsing_inv A hdet, one_mulVec]
    let t : Finset ι := Finset.univ.filter fun k ↦ v k ≠ 0
    have ht_ne : t.Nonempty := by
      by_contra hEmpty
      have hall : ∀ k : ι, v k = 0 := fun k ↦ by
        by_contra hne
        exact Finset.notMem_empty k (Finset.not_nonempty_iff_eq_empty.mp hEmpty ▸
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
      have hv0 : v = 0 := funext hall
      have h1 : (0 : ℝ) = 1 := by simpa [hv0] using congrFun hAv j₀
      norm_num at h1
    have ht_nu : t ≠ Finset.univ := fun huniv ↦ by
      have hmem : i₀ ∈ t := huniv ▸ Finset.mem_univ i₀
      exact (Finset.mem_filter.mp hmem).2 hvi₀
    have hred : A.IsBlockReducible := isBlockReducible_iff.mpr ⟨t, ht_ne, ht_nu, fun i hi j hj ↦ by
      have hvi : v i = 0 := by
        by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      have hvj_pos : 0 < v j := lt_of_le_of_ne (hv_nn j) (Finset.mem_filter.mp hj).2.symm
      have hAvi_nn : 0 ≤ (A *ᵥ v) i := by rw [hAv]; by_cases hij₀ : i = j₀ <;> simp [hij₀]
      have hterm_nonpos : ∀ k : ι, A i k * v k ≤ 0 := fun k ↦ by
        rcases eq_or_ne k i with rfl | hki
        · rw [hvi, mul_zero]
        · exact mul_nonpos_of_nonpos_of_nonneg (hZ.offDiag_nonpos hki.symm) (hv_nn k)
      have hsum_nonpos : (A *ᵥ v) i ≤ 0 := by
        rw [mulVec, dotProduct]; exact Finset.sum_nonpos fun k _ ↦ hterm_nonpos k
      have hsum_zero : ∑ k : ι, -(A i k * v k) = 0 := by
        rw [Finset.sum_neg_distrib, neg_eq_zero]; exact le_antisymm hsum_nonpos hAvi_nn
      have hj_zero := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        neg_nonneg.mpr (hterm_nonpos k)).mp hsum_zero j (Finset.mem_univ j)
      exact (mul_eq_zero.mp (neg_eq_zero.mp hj_zero)).resolve_right hvj_pos.ne'⟩
    exact hIrr.not_isBlockReducible hred
  · exact fun ⟨hunit, hpos⟩ ↦ ⟨hunit, isEntrywiseNonneg_iff.mpr fun i j ↦ (hpos i j).le⟩

end NonsingularMMatrixCharacterizations

/-! ### 4. Singular irreducible M-matrices and almost monotonicity -/

section AlmostMonotoneDef
variable {ι : Type*} [Fintype ι]

/-- A real square matrix `A : Matrix ι ι ℝ` is **almost monotone** if every vector `x : ι → ℝ`
with `0 ≤ A *ᵥ x` entrywise satisfies `A *ᵥ x = 0`. -/
def IsAlmostMonotone (A : Matrix ι ι ℝ) : Prop := ∀ x : ι → ℝ, 0 ≤ A *ᵥ x → A *ᵥ x = 0
/-- Definitional expansion of `Matrix.IsAlmostMonotone`. -/
theorem isAlmostMonotone_def (A : Matrix ι ι ℝ) :
    IsAlmostMonotone A ↔ ∀ x : ι → ℝ, 0 ≤ A *ᵥ x → A *ᵥ x = 0 := Iff.rfl
@[simp, grind =] theorem isAlmostMonotone_iff {A : Matrix ι ι ℝ} :
    IsAlmostMonotone A ↔ ∀ x : ι → ℝ, 0 ≤ A *ᵥ x → A *ᵥ x = 0 := Iff.rfl
end AlmostMonotoneDef

section SingularIrreducibleMMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma isSingularMMatrix_transpose {A : Matrix ι ι ℝ} (hSing : A.IsSingularMMatrix) :
    Aᵀ.IsSingularMMatrix := by
  obtain ⟨hM, hdet⟩ := isSingularMMatrix_iff.mp hSing
  rw [isSingularMMatrix_iff]
  refine ⟨?_, by rw [det_transpose, hdet]⟩
  rw [isMMatrix_iff_isZMatrix_and_forall_add_smul_one]
  refine ⟨hSing.isZMatrix.transpose, fun ε hε ↦ ?_⟩
  have hshift := (isMMatrix_iff_isZMatrix_and_forall_add_smul_one.mp hM).2 ε hε
  have hT : Aᵀ + ε • (1 : Matrix ι ι ℝ) = (A + ε • 1)ᵀ := by
    rw [transpose_add, transpose_smul, transpose_one]
  rw [hT, isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix]
  exact ⟨hshift.isZMatrix.transpose, hshift.isPMatrix.transpose⟩

/-- Every block-irreducible singular $M$-matrix admits a strictly positive right nullvector
`x > 0` with `A *ᵥ x = 0`. -/
theorem IsSingularMMatrix.exists_pos_mulVec_eq_zero_of_isBlockIrreducible {A : Matrix ι ι ℝ}
    (hSing : A.IsSingularMMatrix) (hIrr : A.IsBlockIrreducible) :
    ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ A *ᵥ x = 0 := by
  obtain ⟨hM, hdet⟩ := isSingularMMatrix_iff.mp hSing
  have hZ : A.IsZMatrix := hSing.isZMatrix
  have _ : Nonempty ι := hIrr.nonempty
  obtain ⟨i₀⟩ := hIrr.nonempty
  obtain ⟨α, hα_pos, hα_gt, hBnn⟩ := exists_shift_nonneg_of_isZMatrix hZ
  let B : Matrix ι ι ℝ := α • (1 : Matrix ι ι ℝ) - A
  have hBirr : B.IsIrreducible := hIrr.isIrreducible_smul_one_sub hZ hα_gt
  obtain ⟨ρ, hρ_pos, x, hx, hBx⟩ := hBirr.exists_mulVec_eq_smul
  have hρ_eq : perronRoot B = ρ := perronRoot_eq_of_isIrreducible_mulVec hBirr hρ_pos.le hx hBx
  have hρ_le : ρ ≤ α := by
    by_contra hgt; push Not at hgt
    have hP : (A + ((ρ - α) / 2) • (1 : Matrix ι ι ℝ)).IsPMatrix :=
      ((isMMatrix_iff_isZMatrix_and_forall_add_smul_one.mp hM).2
        ((ρ - α) / 2) (by linarith)).isPMatrix
    obtain ⟨i, hi⟩ := hP.exists_mul_mulVec_pos (Function.ne_iff.mpr ⟨i₀, (hx i₀).ne'⟩)
    have hAx : (A + ((ρ - α) / 2) • (1 : Matrix ι ι ℝ)) *ᵥ x = (α + (ρ - α) / 2 - ρ) • x := by
      have hAB : A = α • (1 : Matrix ι ι ℝ) - B := by simp [B]
      rw [hAB, add_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, hBx]; ext j; simp; ring
    rw [hAx, Pi.smul_apply, smul_eq_mul] at hi
    have hle0 : (α + (ρ - α) / 2 - ρ) * (x i * x i) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (mul_self_nonneg (x i))
    linarith
  have hα_le : α ≤ ρ := by
    by_contra hlt; push Not at hlt
    exact (isNonsingularMMatrix_iff.mpr
      ⟨α, B, hα_pos.le, hBnn, hρ_eq ▸ hlt, by simp [B]⟩).det_ne_zero hdet
  refine ⟨x, hx, ?_⟩
  have hAB : A = α • (1 : Matrix ι ι ℝ) - B := by simp [B]
  rw [hAB, sub_mulVec, smul_mulVec, one_mulVec, hBx, le_antisymm hρ_le hα_le, sub_self]

/-- Every block-irreducible singular $M$-matrix is an almost non-singular $M$-matrix. -/
theorem IsSingularMMatrix.isAlmostNonsingularMMatrix_of_isBlockIrreducible {A : Matrix ι ι ℝ}
    (hSing : A.IsSingularMMatrix) (hIrr : A.IsBlockIrreducible) :
    A.IsAlmostNonsingularMMatrix :=
  ((hSing.isZMatrix.isAlmostNonsingularMMatrix_and_det_eq_zero_iff).mpr
    ⟨hIrr, IsSingularMMatrix.exists_pos_mulVec_eq_zero_of_isBlockIrreducible hSing hIrr⟩).1

/-- Every block-irreducible singular $M$-matrix `A : Matrix ι ι ℝ` has rank `Fintype.card ι - 1`. -/
theorem IsSingularMMatrix.rank_eq_card_sub_one_of_isBlockIrreducible {A : Matrix ι ι ℝ}
    (hSing : A.IsSingularMMatrix) (hIrr : A.IsBlockIrreducible) :
    A.rank = Fintype.card ι - 1 := by
  obtain ⟨x, hx, hAx⟩ :=
    IsSingularMMatrix.exists_pos_mulVec_eq_zero_of_isBlockIrreducible hSing hIrr
  exact hSing.isZMatrix.rank_of_isBlockIrreducible_of_mulVec_eq_zero hIrr hx hAx

/-- Every proper principal submatrix (`s ≠ Finset.univ`, including every proper nonempty principal
submatrix) of a block-irreducible singular $M$-matrix is a nonsingular $M$-matrix. -/
theorem IsSingularMMatrix.submatrix_isNonsingularMMatrix_of_isBlockIrreducible {A : Matrix ι ι ℝ}
    (hSing : A.IsSingularMMatrix) (hIrr : A.IsBlockIrreducible)
    {s : Finset ι} (hs_ne : s ≠ Finset.univ) :
    (A.submatrix (Subtype.val : s → ι) Subtype.val).IsNonsingularMMatrix := by
  have hAlmost := IsSingularMMatrix.isAlmostNonsingularMMatrix_of_isBlockIrreducible hSing hIrr
  rw [isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix]
  refine ⟨hSing.isZMatrix.submatrix_of_injective Subtype.val_injective, isPMatrix_iff.mpr ?_⟩
  intro u hu
  let emb : s ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  change 0 < (A.submatrix emb emb).principalMinor u
  rw [principalMinor_submatrix A emb u]
  have hsub : u.map emb ⊆ s := fun k hk ↦ by rcases Finset.mem_map.mp hk with ⟨y, _, rfl⟩; exact y.2
  have hnu : u.map emb ≠ Finset.univ := fun huniv ↦
    hs_ne (Finset.eq_univ_of_forall fun k ↦ hsub (huniv ▸ Finset.mem_univ k))
  exact hAlmost.principalMinor_pos hu.map hnu

/-- Every block-irreducible singular $M$-matrix is almost monotone (`0 ≤ A *ᵥ x → A *ᵥ x = 0`). -/
theorem IsSingularMMatrix.isAlmostMonotone_of_isBlockIrreducible {A : Matrix ι ι ℝ}
    (hSing : A.IsSingularMMatrix) (hIrr : A.IsBlockIrreducible) : IsAlmostMonotone A := by
  obtain ⟨y, hy, hATy⟩ := IsSingularMMatrix.exists_pos_mulVec_eq_zero_of_isBlockIrreducible
    (isSingularMMatrix_transpose hSing) (isBlockIrreducible_transpose_iff.mpr hIrr)
  rw [isAlmostMonotone_iff]; intro x hAx
  have hdot : y ⬝ᵥ (A *ᵥ x) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hATy, zero_dotProduct]
  ext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    mul_nonneg (hy j).le (hAx j)).mp hdot i (Finset.mem_univ i)
  exact (mul_eq_zero.mp hi).resolve_left (hy i).ne'

/-- Every block-irreducible singular $M$-matrix is group invertible (`IsGroupInvertible A`). -/
theorem IsSingularMMatrix.isGroupInvertible_of_isBlockIrreducible {A : Matrix ι ι ℝ}
    (hSing : A.IsSingularMMatrix) (hIrr : A.IsBlockIrreducible) : IsGroupInvertible A := by
  obtain ⟨r, hr, hAr⟩ :=
    IsSingularMMatrix.exists_pos_mulVec_eq_zero_of_isBlockIrreducible hSing hIrr
  obtain ⟨y, hy, hATy⟩ := IsSingularMMatrix.exists_pos_mulVec_eq_zero_of_isBlockIrreducible
    (isSingularMMatrix_transpose hSing) (isBlockIrreducible_transpose_iff.mpr hIrr)
  have _ : Nonempty ι := hIrr.nonempty
  rw [isGroupInvertible_iff_ker_sq_eq]
  refine le_antisymm (fun z hz ↦ ?_) fun z hz ↦ by
    rw [LinearMap.mem_ker, mulVecLin_apply, sq, ← mulVec_mulVec]
    rw [LinearMap.mem_ker, mulVecLin_apply] at hz; rw [hz, mulVec_zero]
  rw [LinearMap.mem_ker, mulVecLin_apply, sq, ← mulVec_mulVec] at hz
  obtain ⟨c, hc⟩ := (hSing.isZMatrix.mulVec_eq_zero_iff_exists_smul_of_isBlockIrreducible
    hIrr hr hAr (A *ᵥ z)).mp hz
  have hdot0 : y ⬝ᵥ (A *ᵥ z) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hATy, zero_dotProduct]
  rw [hc, dotProduct_smul, smul_eq_mul] at hdot0
  have hyr_pos : 0 < y ⬝ᵥ r :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hy i) (hr i)) Finset.univ_nonempty
  rw [LinearMap.mem_ker, mulVecLin_apply, hc,
    (mul_eq_zero.mp hdot0).resolve_right hyr_pos.ne', zero_smul]

/-- For a block-irreducible singular $M$-matrix `A`, the group inverse `drazinInverse A` exists and
is nonnegative on the column space `Set.range A.mulVec`. -/
theorem IsSingularMMatrix.isGroupInvertible_and_drazinInverse_nonneg_on_range {A : Matrix ι ι ℝ}
    (hSing : A.IsSingularMMatrix) (hIrr : A.IsBlockIrreducible) :
    IsGroupInvertible A ∧
      ∀ x : ι → ℝ, 0 ≤ x → x ∈ Set.range A.mulVec → 0 ≤ drazinInverse A *ᵥ x := by
  refine ⟨IsSingularMMatrix.isGroupInvertible_of_isBlockIrreducible hSing hIrr, ?_⟩
  rintro _ hx0 ⟨z, rfl⟩
  have hAz0 : A *ᵥ z = 0 := isAlmostMonotone_iff.mp
    (IsSingularMMatrix.isAlmostMonotone_of_isBlockIrreducible hSing hIrr) z hx0
  rw [hAz0, mulVec_zero]

/-- **Berman–Plemmons five-part theorem for singular irreducible $M$-matrices**: for every
block-irreducible singular $M$-matrix `A : Matrix ι ι ℝ`:
1. `A.rank = Fintype.card ι - 1`;
2. there exists a strictly positive vector `x` with `A *ᵥ x = 0`;
3. `A` is group invertible and `drazinInverse A` is nonnegative on `Set.range A.mulVec`;
4. every proper nonempty principal submatrix of `A` is a nonsingular $M$-matrix;
5. `A` is almost monotone (`0 ≤ A *ᵥ x → A *ᵥ x = 0`). -/
theorem IsSingularMMatrix.singularIrreducible_properties {A : Matrix ι ι ℝ}
    (hSing : A.IsSingularMMatrix) (hIrr : A.IsBlockIrreducible) :
    A.rank = Fintype.card ι - 1 ∧
      (∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ A *ᵥ x = 0) ∧
      (IsGroupInvertible A ∧
        ∀ x : ι → ℝ, 0 ≤ x → x ∈ Set.range A.mulVec → 0 ≤ drazinInverse A *ᵥ x) ∧
      (∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ →
        (A.submatrix (Subtype.val : s → ι) Subtype.val).IsNonsingularMMatrix) ∧
      IsAlmostMonotone A :=
  ⟨IsSingularMMatrix.rank_eq_card_sub_one_of_isBlockIrreducible hSing hIrr,
    IsSingularMMatrix.exists_pos_mulVec_eq_zero_of_isBlockIrreducible hSing hIrr,
    IsSingularMMatrix.isGroupInvertible_and_drazinInverse_nonneg_on_range hSing hIrr,
    fun _ _ hs_ne ↦
      IsSingularMMatrix.submatrix_isNonsingularMMatrix_of_isBlockIrreducible hSing hIrr hs_ne,
    IsSingularMMatrix.isAlmostMonotone_of_isBlockIrreducible hSing hIrr⟩

end SingularIrreducibleMMatrix

/-! ### 5. Range monotonicity, trivial range monotonicity, and singular irreducible M-matrices -/

section RangeMonotoneDefs
variable {ι : Type*} [Fintype ι]

/-- A real square matrix `A : Matrix ι ι ℝ` is **range monotone** if every vector
`x ∈ Set.range A.mulVec` with `0 ≤ A *ᵥ x` entrywise satisfies `0 ≤ x`. -/
def IsRangeMonotone (A : Matrix ι ι ℝ) : Prop :=
  ∀ x : ι → ℝ, 0 ≤ A *ᵥ x → x ∈ Set.range A.mulVec → 0 ≤ x
/-- Definitional expansion of `Matrix.IsRangeMonotone`. -/
theorem isRangeMonotone_def (A : Matrix ι ι ℝ) :
    IsRangeMonotone A ↔ ∀ x : ι → ℝ, 0 ≤ A *ᵥ x → x ∈ Set.range A.mulVec → 0 ≤ x := Iff.rfl
@[simp, grind =] theorem isRangeMonotone_iff {A : Matrix ι ι ℝ} :
    IsRangeMonotone A ↔ ∀ x : ι → ℝ, 0 ≤ A *ᵥ x → x ∈ Set.range A.mulVec → 0 ≤ x := Iff.rfl

/-- A real square matrix `A : Matrix ι ι ℝ` is **trivially range monotone** if every vector
`x ∈ Set.range A.mulVec` with `0 ≤ A *ᵥ x` entrywise satisfies `x = 0`. -/
def IsTriviallyRangeMonotone (A : Matrix ι ι ℝ) : Prop :=
  ∀ x : ι → ℝ, 0 ≤ A *ᵥ x → x ∈ Set.range A.mulVec → x = 0
/-- Definitional expansion of `Matrix.IsTriviallyRangeMonotone`. -/
theorem isTriviallyRangeMonotone_def (A : Matrix ι ι ℝ) :
    IsTriviallyRangeMonotone A ↔
      ∀ x : ι → ℝ, 0 ≤ A *ᵥ x → x ∈ Set.range A.mulVec → x = 0 := Iff.rfl
@[simp, grind =] theorem isTriviallyRangeMonotone_iff {A : Matrix ι ι ℝ} :
    IsTriviallyRangeMonotone A ↔
      ∀ x : ι → ℝ, 0 ≤ A *ᵥ x → x ∈ Set.range A.mulVec → x = 0 := Iff.rfl

/-- Every trivially range monotone matrix is range monotone. -/
theorem IsTriviallyRangeMonotone.isRangeMonotone {A : Matrix ι ι ℝ}
    (hA : IsTriviallyRangeMonotone A) : IsRangeMonotone A := by
  rw [isRangeMonotone_iff]; intro x hAx hx
  rw [isTriviallyRangeMonotone_iff.mp hA x hAx hx]
end RangeMonotoneDefs

section RangeMonotoneCharacterizations
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Range monotonicity of `A` is equivalent to the implication
`0 ≤ (A ^ 2) *ᵥ x → 0 ≤ A *ᵥ x` for all `x : ι → ℝ`. -/
theorem isRangeMonotone_iff_sq {A : Matrix ι ι ℝ} :
    IsRangeMonotone A ↔ ∀ x : ι → ℝ, 0 ≤ (A ^ 2) *ᵥ x → 0 ≤ A *ᵥ x := by
  rw [isRangeMonotone_iff]
  refine ⟨fun h x hx2 ↦ ?_, ?_⟩
  · rw [sq, ← mulVec_mulVec] at hx2; exact h (A *ᵥ x) hx2 ⟨x, rfl⟩
  · rintro h _ hAx ⟨y, rfl⟩; apply h y; rwa [sq, ← mulVec_mulVec]

/-- **Plemmons' characterization of range monotonicity (for group-invertible matrices)**:
when `IsGroupInvertible A`, `drazinInverse A` maps nonnegative vectors in `Set.range A.mulVec` to
nonnegative vectors if and only if `A` is range monotone. -/
theorem IsGroupInvertible.forall_drazinInverse_mulVec_nonneg_iff_isRangeMonotone
    {A : Matrix ι ι ℝ} (hG : IsGroupInvertible A) :
    (∀ x : ι → ℝ, 0 ≤ x → x ∈ Set.range A.mulVec → 0 ≤ drazinInverse A *ᵥ x) ↔
      IsRangeMonotone A := by
  rw [isRangeMonotone_iff]
  constructor
  · intro h x hAx hx
    have hdx : 0 ≤ drazinInverse A *ᵥ (A *ᵥ x) := h (A *ᵥ x) hAx ⟨x, rfl⟩
    have heq : drazinInverse A *ᵥ (A *ᵥ x) = x := by
      rw [mulVec_mulVec, ← (commute_drazinInverse A).eq]
      exact (IsGroupInvertible.mul_drazinInverse_mulVec_eq_self_iff hG).mpr hx
    rwa [heq] at hdx
  · intro hRM y hy0 hy
    have hAy : 0 ≤ A *ᵥ (drazinInverse A *ᵥ y) := by
      rwa [IsGroupInvertible.mulVec_drazinInverse_mulVec_of_mem_range hG hy]
    have hmem : drazinInverse A *ᵥ y ∈ Set.range A.mulVec := by
      refine ⟨(drazinInverse A * drazinInverse A) *ᵥ y, ?_⟩
      rw [mulVec_mulVec, ← Matrix.mul_assoc, (commute_drazinInverse A).eq, drazinInverse_mul_self]
    exact hRM (drazinInverse A *ᵥ y) hAy hmem

/-- Every range monotone real square matrix is group invertible. -/
theorem IsRangeMonotone.isGroupInvertible {A : Matrix ι ι ℝ} (hRM : IsRangeMonotone A) :
    IsGroupInvertible A := by
  have hsq := isRangeMonotone_iff_sq.mp hRM
  rw [isGroupInvertible_iff_ker_sq_eq]
  refine le_antisymm (fun z hz ↦ ?_) fun z hz ↦ by
    rw [LinearMap.mem_ker, mulVecLin_apply, sq, ← mulVec_mulVec]
    rw [LinearMap.mem_ker, mulVecLin_apply] at hz
    rw [hz, mulVec_zero]
  rw [LinearMap.mem_ker, mulVecLin_apply] at hz ⊢
  have h1 : 0 ≤ A *ᵥ z := hsq z (by rw [hz])
  have h2 : 0 ≤ A *ᵥ (-z) := hsq (-z) (by rw [mulVec_neg, hz, neg_zero])
  rw [mulVec_neg] at h2
  exact le_antisymm (neg_nonneg.mp h2) h1

/-- **Unconditional Plemmons equivalence**: for any real square matrix `A`, the group inverse of
`A` exists and is nonnegative on `Set.range A.mulVec` if and only if `A` is range monotone. -/
theorem isGroupInvertible_and_drazinInverse_nonneg_on_range_iff_isRangeMonotone
    {A : Matrix ι ι ℝ} :
    (IsGroupInvertible A ∧
      ∀ x : ι → ℝ, 0 ≤ x → x ∈ Set.range A.mulVec → 0 ≤ drazinInverse A *ᵥ x) ↔
      IsRangeMonotone A :=
  ⟨fun ⟨hG, h⟩ ↦ (IsGroupInvertible.forall_drazinInverse_mulVec_nonneg_iff_isRangeMonotone hG).mp h,
    fun hRM ↦ ⟨IsRangeMonotone.isGroupInvertible hRM,
      (IsGroupInvertible.forall_drazinInverse_mulVec_nonneg_iff_isRangeMonotone
        (IsRangeMonotone.isGroupInvertible hRM)).mpr hRM⟩⟩

/-- Trivial range monotonicity of `A` is equivalent to the implication
`0 ≤ (A ^ 2) *ᵥ x → A *ᵥ x = 0` for all `x : ι → ℝ`. -/
theorem isTriviallyRangeMonotone_iff_sq {A : Matrix ι ι ℝ} :
    IsTriviallyRangeMonotone A ↔ ∀ x : ι → ℝ, 0 ≤ (A ^ 2) *ᵥ x → A *ᵥ x = 0 := by
  rw [isTriviallyRangeMonotone_iff]
  refine ⟨fun h x hx2 ↦ ?_, ?_⟩
  · rw [sq, ← mulVec_mulVec] at hx2; exact h (A *ᵥ x) hx2 ⟨x, rfl⟩
  · rintro h _ hAx ⟨y, rfl⟩; apply h y; rwa [sq, ← mulVec_mulVec]

/-- Concrete verification that the `2 × 2` Laplacian matrix `![![1, -1], ![-1, 1]]` is trivially
range monotone. -/
theorem isTriviallyRangeMonotone_fin_two_laplacian :
    IsTriviallyRangeMonotone (Matrix.of ![![(1 : ℝ), -1], ![-1, 1]]) := by
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![-1, 1]]
  rw [isTriviallyRangeMonotone_iff_sq]
  intro x hx2
  have hx20 : 0 ≤ ((A ^ 2) *ᵥ x) 0 := hx2 0
  have hx21 : 0 ≤ ((A ^ 2) *ᵥ x) 1 := hx2 1
  have h0 : ((A ^ 2) *ᵥ x) 0 = 2 * (x 0 - x 1) := by
    simp only [A, sq, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two, of_apply,
      cons_val_zero, cons_val_one, cons_val_fin_one]
    ring
  have h1 : ((A ^ 2) *ᵥ x) 1 = -2 * (x 0 - x 1) := by
    simp only [A, sq, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two, of_apply,
      cons_val_zero, cons_val_one, cons_val_fin_one]
    ring
  have hdiff : x 0 - x 1 = 0 := by linarith
  have ha0 : (A *ᵥ x) 0 = 0 := by
    simp only [A, mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one,
      cons_val_fin_one]; linarith
  have ha1 : (A *ᵥ x) 1 = 0 := by
    simp only [A, mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one,
      cons_val_fin_one]; linarith
  ext i; fin_cases i
  · exact ha0
  · exact ha1

/-- **Trivial range monotonicity of singular irreducible $M$-matrices**: if `A : Matrix ι ι ℝ` is a
block-irreducible singular $M$-matrix, then `A` is trivially range monotone (`0 ≤ A *ᵥ x` and
`x ∈ Set.range A.mulVec` imply `x = 0`). -/
theorem IsSingularMMatrix.isTriviallyRangeMonotone_of_isBlockIrreducible {A : Matrix ι ι ℝ}
    (hSing : A.IsSingularMMatrix) (hIrr : A.IsBlockIrreducible) :
    IsTriviallyRangeMonotone A := by
  have hAM := isAlmostMonotone_iff.mp
    (IsSingularMMatrix.isAlmostMonotone_of_isBlockIrreducible hSing hIrr)
  have hCompl := isGroupInvertible_iff_isCompl_ker_range.mp
    (IsSingularMMatrix.isGroupInvertible_of_isBlockIrreducible hSing hIrr)
  rw [isTriviallyRangeMonotone_iff]
  intro x hAx hx
  have hker : x ∈ LinearMap.ker A.mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply]; exact hAM x hAx
  exact Submodule.disjoint_def.mp hCompl.disjoint x hker hx

end RangeMonotoneCharacterizations

end Matrix

end Papers.arxiv_2305_04932
