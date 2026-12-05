module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Xiao, Haiye Huo, Xiang-Gen Xia, "Robust
   Multidimentional Chinese Remainder Theorem for Integer Vector Reconstruction",
   arXiv:2311.11804 (v1), https://arxiv.org/abs/2311.11804v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_11804/README.md.
-/

public import PaperLib.Analysis.Normed.SubmultiplicativeRay
public import PaperLib.LinearAlgebra.Matrix.IntegerLattice
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Lattices, Vector Norms, SVP/CVP, Parallelepipeds, and Modular Division

This module establishes the foundational carriers and preliminary properties for multidimensional
Chinese remainder reconstruction over integer and real lattices in `Fin D → ℤ` and `Fin D → ℝ`:

1. **Vector and matrix coercions and unimodular matrices**: `intVecToReal`, `intMatToReal`,
   algebraic compatibility with matrix-vector multiplication, determinants, adjugates, and
   inverses, and the characterization `IsUnit U.det ↔ |U.det| = 1` of unimodular integer matrices.
2. **Real and integer matrix lattices**: `realLattice M`, comparison with
   `Matrix.intLatticeSubgroup`, right-multiplication monotonicity and unimodular invariance, the
   column basis `colBasis M hM` for nonsingular `M`, identification with `ℤ`-spans, and finiteness
   of bounded lattice intersections.
3. **Vector norms and the shortest vector problem (SVP)**: concrete `ℓ_p` and Euclidean `ℓ_2`
   seminorms (`lpSeminorm`, `l2Seminorm`), minimum lattice distance `latticeMinDist ν M`,
   equivalence between the nonzero-vector and pairwise-distinct formulations, attainment, strict
   positivity, sublattice antitonicity, and unimodular invariance.
4. **The closest vector problem (CVP)**: `IsClosestLatticePoint`,
   `IsUniqueClosestLatticePoint`, existence and choice (`closestLatticePoint`) for definite
   seminorms and nonsingular generators, lattice-translation equivariance, nonzero-competitor
   extraction when `0` is not uniquely closest, and half/quarter-minimum-distance uniqueness
   criteria.
5. **Fundamental parallelepipeds, division representation, and modular congruence**:
   `fundamentalParallelepiped`, `realFoldingVec`, `realRemainder`, volume `|det M|`, unique real
   division decomposition, `intParallelepiped`, `foldingVec`, `intRemainder`, quotient bijection
   and cardinality `|det M|`, modular congruence `ModCongr`, and the exact integer adjugate
   remainder formula via `flooredMod`.

## Main declarations

* `Papers.arxiv_2311_11804.intVecToReal`, `Papers.arxiv_2311_11804.intMatToReal`,
  `Papers.arxiv_2311_11804.isUnit_det_iff_abs_eq_one`: integer-to-real casts and unimodular
  matrix properties.
* `Papers.arxiv_2311_11804.realLattice`, `Papers.arxiv_2311_11804.colBasis`,
  `Papers.arxiv_2311_11804.zspan_colBasis_toAddSubgroup`,
  `Papers.arxiv_2311_11804.setFinite_inter_realLattice`: real matrix lattices and `ℤ`-lattice
  bridges.
* `Papers.arxiv_2311_11804.lpSeminorm`, `Papers.arxiv_2311_11804.l2Seminorm`,
  `Papers.arxiv_2311_11804.latticeMinDist`,
  `Papers.arxiv_2311_11804.latticeMinDist_eq_sInf_dist`,
  `Papers.arxiv_2311_11804.exists_mem_realLattice_ne_zero_eq_latticeMinDist`,
  `Papers.arxiv_2311_11804.latticeMinDist_pos`: concrete vector norms and SVP minimum distance.
* `Papers.arxiv_2311_11804.IsClosestLatticePoint`,
  `Papers.arxiv_2311_11804.IsUniqueClosestLatticePoint`,
  `Papers.arxiv_2311_11804.closestLatticePoint`,
  `Papers.arxiv_2311_11804.exists_ne_zero_isClosestLatticePoint_of_not_isUnique_zero`,
  `Papers.arxiv_2311_11804.isUniqueClosestLatticePoint_zero_of_lt_half`,
  `Papers.arxiv_2311_11804.isUniqueClosestLatticePoint_zero_of_sub_of_le_tau`: CVP predicates,
  existence, necessity witness extraction, and uniqueness bounds.
* `Papers.arxiv_2311_11804.fundamentalParallelepiped`,
  `Papers.arxiv_2311_11804.realFoldingVec`, `Papers.arxiv_2311_11804.realRemainder`,
  `Papers.arxiv_2311_11804.intParallelepiped`, `Papers.arxiv_2311_11804.foldingVec`,
  `Papers.arxiv_2311_11804.intRemainder`, `Papers.arxiv_2311_11804.natCard_intParallelepiped`,
  `Papers.arxiv_2311_11804.ModCongr`, `Papers.arxiv_2311_11804.flooredMod`,
  `Papers.arxiv_2311_11804.intRemainder_eq_adjugate_flooredMod`: fundamental parallelepipeds,
  unique division representations, modular congruence, and exact adjugate remainder computation.

## Source correspondence

Corresponds to `two-column.tex`:
* Section `\label{sec2}`, item 1 (Eq. 1): `realLattice`, `mem_realLattice_intMatToReal_iff`,
  `realLattice_mul_intMatToReal_le`, `realLattice_mul_intMatToReal_of_isUnit_det`, `colBasis`,
  `zspan_colBasis_toAddSubgroup`.
* Section `\label{sec2}`, item 2 (`\label{svp}`, Eq. 2) and Remark: `lpSeminorm`, `l2Seminorm`,
  `latticeMinDist`, `latticeMinDist_eq_sInf_dist`,
  `exists_mem_realLattice_ne_zero_eq_latticeMinDist`, `latticeMinDist_pos`.
* Section `\label{sec2}`, item 3 (`\label{cvp}`, Eq. 3): `IsClosestLatticePoint`,
  `IsUniqueClosestLatticePoint`, `exists_isClosestLatticePoint`, `closestLatticePoint`,
  `exists_ne_zero_isClosestLatticePoint_of_not_isUnique_zero`,
  `isUniqueClosestLatticePoint_zero_of_lt_half`,
  `isUniqueClosestLatticePoint_zero_of_sub_of_le_tau`.
* Section `\label{sec2}`, items 4–5 and Remark (`\label{remaindercal}`, Eqs. 4–6):
  `intParallelepiped`, `natCard_intParallelepiped`, `foldingVec`, `intRemainder`,
  `eq_foldingVec_and_intRemainder_of_mem`, `ModCongr`, `flooredMod`,
  `foldingVec_apply_eq_floor_adjugate_div`, `det_dvd_mulVec_flooredMod_adjugate`,
  `intRemainder_eq_adjugate_flooredMod`.
* Section `\label{sec2}`, item 6: `isUnit_det_iff_abs_eq_one`, `nonsing_inv_mul_of_isUnit_det`,
  `mul_nonsing_inv_of_isUnit_det`, `isUnit_det_inv_of_isUnit_det`,
  `det_smul_inv_eq_adjugate_of_isUnit_det`, `intMatToReal_inv_of_isUnit_det`.
* Section `\label{sec5}` (`\label{bbb}`, Eqs. 31–32): `fundamentalParallelepiped`,
  `volume_fundamentalParallelepiped`, `fundamentalParallelepiped_inter_realLattice`,
  `realFoldingVec`, `realRemainder`, `eq_realFoldingVec_and_realRemainder_of_mem`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_11804

open MeasureTheory Metric Module Set
open scoped ENNReal Matrix NNReal

/-! ### Section 1: Integer-to-real casts and unimodular integer matrices -/

/-- Coordinatewise coercion of an integer vector in `Fin D → ℤ` to a real vector in `Fin D → ℝ`. -/
def intVecToReal {D : ℕ} (v : Fin D → ℤ) : Fin D → ℝ := fun i ↦ (v i : ℝ)

/-- Definitional equation for `intVecToReal`. -/
theorem intVecToReal_def {D : ℕ} (v : Fin D → ℤ) : intVecToReal v = fun i ↦ (v i : ℝ) := by rfl

/-- Coordinate evaluation of `intVecToReal`. -/
@[simp, grind =]
theorem intVecToReal_apply {D : ℕ} (v : Fin D → ℤ) (i : Fin D) :
    intVecToReal v i = (v i : ℝ) := by rfl

/-- `intVecToReal` sends the zero vector to the zero vector. -/
@[simp]
theorem intVecToReal_zero {D : ℕ} : intVecToReal (0 : Fin D → ℤ) = 0 := by ext i; simp

/-- `intVecToReal` preserves vector addition. -/
@[simp]
theorem intVecToReal_add {D : ℕ} (u v : Fin D → ℤ) :
    intVecToReal (u + v) = intVecToReal u + intVecToReal v := by ext i; simp

/-- `intVecToReal` preserves vector subtraction. -/
@[simp]
theorem intVecToReal_sub {D : ℕ} (u v : Fin D → ℤ) :
    intVecToReal (u - v) = intVecToReal u - intVecToReal v := by ext i; simp

/-- `intVecToReal` preserves vector negation. -/
@[simp]
theorem intVecToReal_neg {D : ℕ} (v : Fin D → ℤ) :
    intVecToReal (-v) = -intVecToReal v := by ext i; simp

/-- `intVecToReal` intertwines integer scalar multiplication with real scalar multiplication. -/
theorem intVecToReal_smul {D : ℕ} (c : ℤ) (v : Fin D → ℤ) :
    intVecToReal (c • v) = (c : ℝ) • intVecToReal v := by ext i; simp

/-- `intVecToReal` commutes with finite sums. -/
@[simp]
theorem intVecToReal_sum {D : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin D → ℤ) :
    intVecToReal (∑ k ∈ s, f k) = ∑ k ∈ s, intVecToReal (f k) := by ext i; simp

/-- `intVecToReal` sends standard basis multiples to standard basis multiples. -/
theorem intVecToReal_single {D : ℕ} (i : Fin D) (z : ℤ) :
    intVecToReal (Pi.single i z) = Pi.single i (z : ℝ) := by
  ext j; by_cases h : j = i <;> simp [h]

/-- `intVecToReal` is injective. -/
theorem intVecToReal_injective {D : ℕ} : Function.Injective (intVecToReal (D := D)) :=
  fun _ _ huv ↦ funext fun i ↦ Int.cast_injective (congrFun huv i)

/-- Injectivity characterization for `intVecToReal`. -/
@[simp]
theorem intVecToReal_inj {D : ℕ} {u v : Fin D → ℤ} :
    intVecToReal u = intVecToReal v ↔ u = v :=
  intVecToReal_injective.eq_iff

/-- `intVecToReal v = 0` holds if and only if `v = 0`. -/
@[simp]
theorem intVecToReal_eq_zero {D : ℕ} {v : Fin D → ℤ} : intVecToReal v = 0 ↔ v = 0 := by
  rw [← intVecToReal_zero, intVecToReal_inj]

/-- Entrywise coercion of a square integer matrix in `Matrix (Fin D) (Fin D) ℤ` to a real matrix
in `Matrix (Fin D) (Fin D) ℝ`. -/
def intMatToReal {D : ℕ} (M : Matrix (Fin D) (Fin D) ℤ) : Matrix (Fin D) (Fin D) ℝ :=
  M.map (Int.castRingHom ℝ)

/-- Definitional equation for `intMatToReal`. -/
theorem intMatToReal_def {D : ℕ} (M : Matrix (Fin D) (Fin D) ℤ) :
    intMatToReal M = M.map (Int.castRingHom ℝ) := by rfl

/-- Entrywise evaluation of `intMatToReal`. -/
@[simp, grind =]
theorem intMatToReal_apply {D : ℕ} (M : Matrix (Fin D) (Fin D) ℤ) (i j : Fin D) :
    intMatToReal M i j = (M i j : ℝ) := by rfl

/-- `intMatToReal` preserves the zero matrix. -/
@[simp]
theorem intMatToReal_zero {D : ℕ} : intMatToReal (0 : Matrix (Fin D) (Fin D) ℤ) = 0 := by
  ext i j; simp

/-- `intMatToReal` preserves the identity matrix. -/
@[simp]
theorem intMatToReal_one {D : ℕ} : intMatToReal (1 : Matrix (Fin D) (Fin D) ℤ) = 1 :=
  Matrix.map_one (Int.castRingHom ℝ) (map_zero _) (map_one _)

/-- `intMatToReal` preserves matrix addition. -/
@[simp]
theorem intMatToReal_add {D : ℕ} (A B : Matrix (Fin D) (Fin D) ℤ) :
    intMatToReal (A + B) = intMatToReal A + intMatToReal B := by ext i j; simp

/-- `intMatToReal` preserves matrix subtraction. -/
@[simp]
theorem intMatToReal_sub {D : ℕ} (A B : Matrix (Fin D) (Fin D) ℤ) :
    intMatToReal (A - B) = intMatToReal A - intMatToReal B := by ext i j; simp

/-- `intMatToReal` preserves matrix negation. -/
@[simp]
theorem intMatToReal_neg {D : ℕ} (M : Matrix (Fin D) (Fin D) ℤ) :
    intMatToReal (-M) = -intMatToReal M := by ext i j; simp

/-- `intMatToReal` preserves matrix multiplication. -/
@[simp]
theorem intMatToReal_mul {D : ℕ} (A B : Matrix (Fin D) (Fin D) ℤ) :
    intMatToReal (A * B) = intMatToReal A * intMatToReal B :=
  Matrix.map_mul

/-- `intMatToReal` intertwines integer scalar multiplication with real scalar multiplication. -/
theorem intMatToReal_smul {D : ℕ} (c : ℤ) (M : Matrix (Fin D) (Fin D) ℤ) :
    intMatToReal (c • M) = (c : ℝ) • intMatToReal M := by
  ext i j
  rw [intMatToReal_apply, Matrix.smul_apply, Matrix.smul_apply, intMatToReal_apply,
    zsmul_eq_mul, smul_eq_mul, Int.cast_mul, Int.cast_id]

/-- `intMatToReal` commutes with matrix transposition. -/
@[simp]
theorem intMatToReal_transpose {D : ℕ} (M : Matrix (Fin D) (Fin D) ℤ) :
    intMatToReal Mᵀ = (intMatToReal M)ᵀ := by ext i j; rfl

/-- `intMatToReal` commutes with taking the determinant. -/
@[simp]
theorem intMatToReal_det {D : ℕ} (M : Matrix (Fin D) (Fin D) ℤ) :
    (intMatToReal M).det = (M.det : ℝ) := by
  simpa [intMatToReal, RingHom.mapMatrix_apply] using (RingHom.map_det (Int.castRingHom ℝ) M).symm

/-- Nonsingularity over `ℝ` agrees with nonsingularity over `ℤ`. -/
theorem intMatToReal_det_ne_zero_iff {D : ℕ} {M : Matrix (Fin D) (Fin D) ℤ} :
    (intMatToReal M).det ≠ 0 ↔ M.det ≠ 0 := by
  rw [intMatToReal_det, Int.cast_ne_zero]

/-- `intMatToReal` commutes with taking the adjugate matrix. -/
@[simp]
theorem intMatToReal_adjugate {D : ℕ} (M : Matrix (Fin D) (Fin D) ℤ) :
    intMatToReal M.adjugate = (intMatToReal M).adjugate := by
  simpa [intMatToReal, RingHom.mapMatrix_apply] using
    RingHom.map_adjugate (Int.castRingHom ℝ) M

/-- `intMatToReal` is injective. -/
theorem intMatToReal_injective {D : ℕ} : Function.Injective (intMatToReal (D := D)) :=
  fun _ _ hAB ↦ Matrix.ext fun i j ↦ Int.cast_injective (congr_fun₂ hAB i j)

/-- Injectivity characterization for `intMatToReal`. -/
@[simp]
theorem intMatToReal_inj {D : ℕ} {A B : Matrix (Fin D) (Fin D) ℤ} :
    intMatToReal A = intMatToReal B ↔ A = B :=
  intMatToReal_injective.eq_iff

/-- `intMatToReal` and `intVecToReal` intertwine matrix-vector multiplication. -/
@[simp]
theorem intMatToReal_mulVec_intVecToReal {D : ℕ} (M : Matrix (Fin D) (Fin D) ℤ)
    (v : Fin D → ℤ) : intMatToReal M *ᵥ intVecToReal v = intVecToReal (M *ᵥ v) := by
  ext i; simp [Matrix.mulVec, dotProduct]

/-- For a nonsingular integer matrix `M`, the real inverse `(intMatToReal M)⁻¹` equals
`(M.det : ℝ)⁻¹ • intMatToReal M.adjugate`. -/
theorem intMatToReal_inv_eq_inv_det_smul_adjugate {D : ℕ} {M : Matrix (Fin D) (Fin D) ℤ}
    (hM : M.det ≠ 0) :
    (intMatToReal M)⁻¹ = (M.det : ℝ)⁻¹ • intMatToReal M.adjugate := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_smul, ← intMatToReal_mul, Matrix.mul_adjugate, intMatToReal_smul,
    intMatToReal_one, smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.mpr hM), one_smul]

/-- A square integer matrix `U` has unit determinant over `ℤ` if and only if `|U.det| = 1`. -/
theorem isUnit_det_iff_abs_eq_one {D : ℕ} (U : Matrix (Fin D) (Fin D) ℤ) :
    IsUnit U.det ↔ |U.det| = 1 :=
  Int.isUnit_iff_abs_eq

/-- Left inverse identity `U⁻¹ * U = 1` for a unimodular integer matrix `U`. -/
theorem nonsing_inv_mul_of_isUnit_det {D : ℕ} {U : Matrix (Fin D) (Fin D) ℤ} (hU : IsUnit U.det) :
    U⁻¹ * U = 1 :=
  Matrix.nonsing_inv_mul U hU

/-- Right inverse identity `U * U⁻¹ = 1` for a unimodular integer matrix `U`. -/
theorem mul_nonsing_inv_of_isUnit_det {D : ℕ} {U : Matrix (Fin D) (Fin D) ℤ} (hU : IsUnit U.det) :
    U * U⁻¹ = 1 :=
  Matrix.mul_nonsing_inv U hU

/-- The integer inverse `U⁻¹` of a unimodular integer matrix `U` is again unimodular. -/
theorem isUnit_det_inv_of_isUnit_det {D : ℕ} {U : Matrix (Fin D) (Fin D) ℤ} (hU : IsUnit U.det) :
    IsUnit U⁻¹.det :=
  IsUnit.of_mul_eq_one U.det <| by
    rw [← Matrix.det_mul, nonsing_inv_mul_of_isUnit_det hU, Matrix.det_one]

/-- Adjugate relation `U.det • U⁻¹ = U.adjugate` for a unimodular integer matrix `U`. -/
theorem det_smul_inv_eq_adjugate_of_isUnit_det {D : ℕ} {U : Matrix (Fin D) (Fin D) ℤ}
    (hU : IsUnit U.det) : U.det • U⁻¹ = U.adjugate := by
  rw [Matrix.inv_def, smul_smul, Ring.mul_inverse_cancel U.det hU, one_smul]

/-- Entrywise coercion to `ℝ` commutes with matrix inversion for unimodular integer matrices. -/
theorem intMatToReal_inv_of_isUnit_det {D : ℕ} {U : Matrix (Fin D) (Fin D) ℤ}
    (hU : IsUnit U.det) : intMatToReal U⁻¹ = (intMatToReal U)⁻¹ := by
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [← intMatToReal_mul, mul_nonsing_inv_of_isUnit_det hU, intMatToReal_one]

/-! ### Section 2: Real and integer matrix lattices -/

/-- The additive subgroup of `Fin D → ℝ` generated by the columns of `M : Matrix (Fin D) (Fin D) ℝ`,
consisting of all vectors `M *ᵥ intVecToReal n` with `n : Fin D → ℤ`. -/
def realLattice {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ) : AddSubgroup (Fin D → ℝ) where
  carrier := {v | ∃ n : Fin D → ℤ, M *ᵥ intVecToReal n = v}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨n₁, rfl⟩ ⟨n₂, rfl⟩; exact ⟨n₁ + n₂, by rw [intVecToReal_add, Matrix.mulVec_add]⟩
  neg_mem' := by
    rintro _ ⟨n, rfl⟩; exact ⟨-n, by rw [intVecToReal_neg, Matrix.mulVec_neg]⟩

/-- Underlying carrier set of `realLattice M`. -/
theorem realLattice_def {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ) :
    (realLattice M : Set (Fin D → ℝ)) = {v | ∃ n : Fin D → ℤ, M *ᵥ intVecToReal n = v} := by rfl

/-- Membership characterization for `realLattice M`. -/
@[simp, grind =]
theorem mem_realLattice_iff {D : ℕ} {M : Matrix (Fin D) (Fin D) ℝ} {v : Fin D → ℝ} :
    v ∈ realLattice M ↔ ∃ n : Fin D → ℤ, M *ᵥ intVecToReal n = v :=
  Iff.rfl

/-- Every integer-combination vector `M *ᵥ intVecToReal n` belongs to `realLattice M`. -/
theorem mulVec_intVecToReal_mem_realLattice {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ)
    (n : Fin D → ℤ) : M *ᵥ intVecToReal n ∈ realLattice M :=
  ⟨n, rfl⟩

/-- For an integer matrix `M`, `intVecToReal n` lies in `realLattice (intMatToReal M)` if and only
if `n` lies in `M.intLatticeSubgroup`. -/
theorem mem_realLattice_intMatToReal_iff {D : ℕ} {M : Matrix (Fin D) (Fin D) ℤ} {n : Fin D → ℤ} :
    intVecToReal n ∈ realLattice (intMatToReal M) ↔ n ∈ M.intLatticeSubgroup := by
  simp only [mem_realLattice_iff, intMatToReal_mulVec_intVecToReal, intVecToReal_inj,
    Matrix.mem_intLatticeSubgroup_iff]

/-- A real vector belongs to `realLattice (intMatToReal M)` if and only if it is the real cast of
an element of `M.intLatticeSubgroup`. -/
theorem mem_realLattice_intMatToReal_iff_exists {D : ℕ} {M : Matrix (Fin D) (Fin D) ℤ}
    {v : Fin D → ℝ} :
    v ∈ realLattice (intMatToReal M) ↔ ∃ k ∈ M.intLatticeSubgroup, intVecToReal k = v := by
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨M *ᵥ n, ⟨n, rfl⟩, (intMatToReal_mulVec_intVecToReal M n).symm⟩
  · rintro ⟨k, hk, rfl⟩
    rcases Matrix.mem_intLatticeSubgroup_iff.mp hk with ⟨n, rfl⟩
    exact ⟨n, intMatToReal_mulVec_intVecToReal M n⟩

/-- Right multiplication by an integer matrix shrinks the generated real lattice. -/
theorem realLattice_mul_intMatToReal_le {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ)
    (P : Matrix (Fin D) (Fin D) ℤ) : realLattice (A * intMatToReal P) ≤ realLattice A := by
  rintro v ⟨n, rfl⟩
  exact ⟨P *ᵥ n, by rw [← intMatToReal_mulVec_intVecToReal, Matrix.mulVec_mulVec]⟩

/-- Right multiplication by a unimodular integer matrix preserves `realLattice`. -/
theorem realLattice_mul_intMatToReal_of_isUnit_det {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ)
    {U : Matrix (Fin D) (Fin D) ℤ} (hU : IsUnit U.det) :
    realLattice (A * intMatToReal U) = realLattice A := by
  refine le_antisymm (realLattice_mul_intMatToReal_le A U) ?_
  have h := realLattice_mul_intMatToReal_le (A * intMatToReal U) U⁻¹
  rwa [Matrix.mul_assoc, ← intMatToReal_mul, mul_nonsing_inv_of_isUnit_det hU, intMatToReal_one,
    Matrix.mul_one] at h

/-- The basis of `Fin D → ℝ` formed by the columns of a nonsingular real matrix `M`. -/
noncomputable def colBasis {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ) (hM : M.det ≠ 0) :
    Module.Basis (Fin D) ℝ (Fin D → ℝ) :=
  (Pi.basisFun ℝ (Fin D)).map (M.toLinearEquiv (Pi.basisFun ℝ (Fin D)) hM.isUnit)

/-- Definitional equation for `colBasis`. -/
theorem colBasis_def {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ) (hM : M.det ≠ 0) :
    colBasis M hM =
      (Pi.basisFun ℝ (Fin D)).map (M.toLinearEquiv (Pi.basisFun ℝ (Fin D)) hM.isUnit) := by rfl

/-- The `i`-th basis vector of `colBasis M hM` is the `i`-th column `M.col i`. -/
@[simp, grind =]
theorem colBasis_apply {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ) (hM : M.det ≠ 0) (i : Fin D) :
    colBasis M hM i = M.col i := by
  rw [colBasis_def, Module.Basis.map_apply, Pi.basisFun_apply,
    Matrix.toLinearEquiv_basisFun_apply, Matrix.mulVec_single_one]

/-- Coordinates in `colBasis M hM` are computed via left multiplication by `M⁻¹`. -/
@[simp, grind =]
theorem colBasis_repr_apply {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ) (hM : M.det ≠ 0)
    (v : Fin D → ℝ) (i : Fin D) : (colBasis M hM).repr v i = (M⁻¹ *ᵥ v) i := by
  rw [colBasis_def, Module.Basis.map_repr, LinearEquiv.trans_apply,
    Matrix.toLinearEquiv_basisFun_symm_apply, Pi.basisFun_repr]

/-- For a nonsingular real matrix `M`, the additive subgroup underlying the `ℤ`-span of
`colBasis M hM` equals `realLattice M`. -/
theorem zspan_colBasis_toAddSubgroup {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ) (hM : M.det ≠ 0) :
    (Submodule.span ℤ (Set.range (colBasis M hM))).toAddSubgroup = realLattice M := by
  ext v
  rw [Submodule.mem_toAddSubgroup]
  constructor
  · intro hv
    refine Submodule.span_induction ?_ (realLattice M).zero_mem
      (fun _ _ _ _ ↦ (realLattice M).add_mem)
      (fun z _ _ hx ↦ (realLattice M).zsmul_mem hx z) hv
    rintro _ ⟨i, rfl⟩
    rw [colBasis_apply]
    exact ⟨Pi.single i 1, by rw [intVecToReal_single, Int.cast_one, Matrix.mulVec_single_one]⟩
  · rintro ⟨n, rfl⟩
    have hexp : M *ᵥ intVecToReal n = ∑ i : Fin D, n i • colBasis M hM i := by
      ext j; simp [Matrix.mulVec, dotProduct, Matrix.col, mul_comm, zsmul_eq_mul]
    rw [hexp]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ (n i) (Submodule.subset_span (Set.mem_range_self i))

/-- Every bounded subset of `Fin D → ℝ` meets `realLattice M` in a finite set when `M.det ≠ 0`. -/
theorem setFinite_inter_realLattice {D : ℕ} {M : Matrix (Fin D) (Fin D) ℝ} (hM : M.det ≠ 0)
    {s : Set (Fin D → ℝ)} (hs : Bornology.IsBounded s) :
    Set.Finite (s ∩ (realLattice M : Set (Fin D → ℝ))) := by
  rw [← zspan_colBasis_toAddSubgroup M hM, Submodule.coe_toAddSubgroup]
  exact ZSpan.setFinite_inter (colBasis M hM) hs

/-! ### Section 3: Concrete vector norms and the shortest vector problem (SVP) -/

/-- The `ℓ_p` norm (`1 ≤ p ≤ ∞`) packaged as a real `Seminorm` on `Fin D → ℝ`. -/
noncomputable def lpSeminorm (p : ℝ≥0∞) [Fact (1 ≤ p)] (D : ℕ) : Seminorm ℝ (Fin D → ℝ) :=
  (normSeminorm ℝ (PiLp p fun _ : Fin D ↦ ℝ)).comp
    (WithLp.linearEquiv p ℝ (Fin D → ℝ)).symm.toLinearMap

/-- Definitional equation for `lpSeminorm`. -/
theorem lpSeminorm_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (D : ℕ) :
    lpSeminorm p D =
      (normSeminorm ℝ (PiLp p fun _ : Fin D ↦ ℝ)).comp
        (WithLp.linearEquiv p ℝ (Fin D → ℝ)).symm.toLinearMap := by rfl

/-- Pointwise evaluation of `lpSeminorm p D`. -/
@[simp, grind =]
theorem lpSeminorm_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (D : ℕ) (v : Fin D → ℝ) :
    lpSeminorm p D v = ‖(WithLp.linearEquiv p ℝ (Fin D → ℝ)).symm v‖ := by rfl

/-- Every `lpSeminorm p D` (`1 ≤ p`) is definite. -/
theorem isDefinite_lpSeminorm (p : ℝ≥0∞) [Fact (1 ≤ p)] (D : ℕ) :
    (lpSeminorm p D).IsDefinite := fun _ hv ↦
  (WithLp.linearEquiv p ℝ (Fin D → ℝ)).symm.injective
    ((norm_eq_zero.mp (lpSeminorm_apply p D _ ▸ hv)).trans (map_zero _).symm)

/-- Pointwise formula for the `ℓ_1` seminorm on `Fin D → ℝ`. -/
theorem lpSeminorm_one_apply {D : ℕ} (v : Fin D → ℝ) :
    lpSeminorm 1 D v = ∑ i : Fin D, |v i| := by
  rw [lpSeminorm_apply, PiLp.norm_eq_sum (by norm_num)]; simp

/-- The `ℓ_∞` seminorm on `Fin D → ℝ` agrees with the ambient sup norm. -/
theorem lpSeminorm_top_apply {D : ℕ} (v : Fin D → ℝ) : lpSeminorm ⊤ D v = ‖v‖ := by
  rw [lpSeminorm_apply]; exact PiLp.norm_toLp v

/-- The Euclidean `ℓ_2` norm packaged as a real `Seminorm` on `Fin D → ℝ`. -/
noncomputable def l2Seminorm (D : ℕ) : Seminorm ℝ (Fin D → ℝ) := lpSeminorm 2 D

/-- Definitional equation for `l2Seminorm`. -/
theorem l2Seminorm_def (D : ℕ) : l2Seminorm D = lpSeminorm 2 D := by rfl

/-- Pointwise Euclidean norm formula `l2Seminorm D v = √(∑ i, v i ^ 2)`. -/
@[simp, grind =]
theorem l2Seminorm_apply {D : ℕ} (v : Fin D → ℝ) :
    l2Seminorm D v = Real.sqrt (∑ i : Fin D, v i ^ 2) := by
  rw [l2Seminorm_def, lpSeminorm_apply, PiLp.norm_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]

/-- Squared Euclidean norm formula `l2Seminorm D v ^ 2 = ∑ i, v i ^ 2`. -/
theorem l2Seminorm_sq {D : ℕ} (v : Fin D → ℝ) : l2Seminorm D v ^ 2 = ∑ i : Fin D, v i ^ 2 := by
  rw [l2Seminorm_apply, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

/-- The Euclidean seminorm `l2Seminorm D` is definite. -/
theorem isDefinite_l2Seminorm (D : ℕ) : (l2Seminorm D).IsDefinite := isDefinite_lpSeminorm 2 D

/-- The minimum distance `λ_{L(M)}` of `realLattice M` with respect to a vector seminorm `ν`,
defined as the infimum of `ν v` over nonzero lattice vectors `v ∈ realLattice M`. -/
noncomputable def latticeMinDist {D : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (M : Matrix (Fin D) (Fin D) ℝ) : ℝ :=
  sInf {r : ℝ | ∃ v ∈ realLattice M, v ≠ 0 ∧ r = ν v}

/-- Definitional equation for `latticeMinDist`. -/
theorem latticeMinDist_def {D : ℕ} (ν : Seminorm ℝ (Fin D → ℝ)) (M : Matrix (Fin D) (Fin D) ℝ) :
    latticeMinDist ν M = sInf {r : ℝ | ∃ v ∈ realLattice M, v ≠ 0 ∧ r = ν v} := by rfl

/-- Equivalence between the shortest-nonzero-vector definition of `latticeMinDist` and the
minimum-pairwise-distance formulation over distinct lattice vectors. -/
theorem latticeMinDist_eq_sInf_dist {D : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (M : Matrix (Fin D) (Fin D) ℝ) :
    latticeMinDist ν M =
      sInf {r : ℝ | ∃ w ∈ realLattice M, ∃ v ∈ realLattice M, w ≠ v ∧ r = ν (w - v)} := by
  refine congrArg sInf (Set.ext fun r ↦ ⟨?_, ?_⟩)
  · rintro ⟨v, hv, hne, rfl⟩
    exact ⟨v, hv, 0, (realLattice M).zero_mem, hne, by rw [sub_zero]⟩
  · rintro ⟨w, hw, v, hv, hne, rfl⟩
    exact ⟨w - v, (realLattice M).sub_mem hw hv, sub_ne_zero.mpr hne, rfl⟩

/-- `latticeMinDist ν M` is always nonnegative. -/
theorem latticeMinDist_nonneg {D : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (M : Matrix (Fin D) (Fin D) ℝ) : 0 ≤ latticeMinDist ν M :=
  Real.sInf_nonneg fun _ ⟨v, _, _, hr⟩ ↦ hr ▸ apply_nonneg ν v

/-- Every nonzero lattice vector `v ∈ realLattice M` has seminorm at least `latticeMinDist ν M`. -/
theorem latticeMinDist_le_of_mem_ne_zero {D : ℕ} {ν : Seminorm ℝ (Fin D → ℝ)}
    {M : Matrix (Fin D) (Fin D) ℝ} {v : Fin D → ℝ} (hv : v ∈ realLattice M) (hne : v ≠ 0) :
    latticeMinDist ν M ≤ ν v :=
  csInf_le ⟨0, fun _ ⟨u, _, _, hr⟩ ↦ hr ▸ apply_nonneg ν u⟩ ⟨v, hv, hne, rfl⟩

/-- Any two distinct lattice vectors `w, v ∈ realLattice M` are separated by at least
`latticeMinDist ν M`. -/
theorem latticeMinDist_le_sub_of_mem_ne {D : ℕ} {ν : Seminorm ℝ (Fin D → ℝ)}
    {M : Matrix (Fin D) (Fin D) ℝ} {w v : Fin D → ℝ} (hw : w ∈ realLattice M)
    (hv : v ∈ realLattice M) (hne : w ≠ v) : latticeMinDist ν M ≤ ν (w - v) :=
  latticeMinDist_le_of_mem_ne_zero ((realLattice M).sub_mem hw hv) (sub_ne_zero.mpr hne)

private lemma mulVec_eq_zero_iff_of_det_ne_zero {D : ℕ} {M : Matrix (Fin D) (Fin D) ℝ}
    (hM : M.det ≠ 0) (x : Fin D → ℝ) : M *ᵥ x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [hx, Matrix.mulVec_zero]⟩
  have hinv := congrArg (M⁻¹ *ᵥ ·) hx
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM.isUnit, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hinv

private lemma mulVec_injective_of_det_ne_zero {D : ℕ} {M : Matrix (Fin D) (Fin D) ℝ}
    (hM : M.det ≠ 0) : Function.Injective M.mulVec := fun x y hxy ↦
  sub_eq_zero.mp ((mulVec_eq_zero_iff_of_det_ne_zero hM (x - y)).mp
    (by rw [Matrix.mulVec_sub, hxy, sub_self]))

/-- In positive dimension, for any definite seminorm `ν` and nonsingular matrix `M`, the infimum
`latticeMinDist ν M` is attained at a nonzero vector in `realLattice M`. -/
theorem exists_mem_realLattice_ne_zero_eq_latticeMinDist {D : ℕ} [NeZero D]
    {ν : Seminorm ℝ (Fin D → ℝ)} (hν : ν.IsDefinite) {M : Matrix (Fin D) (Fin D) ℝ}
    (hM : M.det ≠ 0) : ∃ v ∈ realLattice M, v ≠ 0 ∧ ν v = latticeMinDist ν M := by
  classical
  let v₀ : Fin D → ℝ := M *ᵥ intVecToReal (Pi.single 0 1)
  have hv₀_mem : v₀ ∈ realLattice M := mulVec_intVecToReal_mem_realLattice M _
  have hv₀_ne : v₀ ≠ 0 := by
    dsimp only [v₀]
    rw [ne_eq, mulVec_eq_zero_iff_of_det_ne_zero hM, intVecToReal_eq_zero]
    intro h0; have h1 := congrFun h0 0; simp at h1
  obtain ⟨_, C, _, hC, hle⟩ :=
    Seminorm.exists_pos_le_le hν (Seminorm.isDefinite_normSeminorm ℝ (Fin D → ℝ))
  let B : Set (Fin D → ℝ) := {x | ν x ≤ ν v₀}
  have hB_bdd : Bornology.IsBounded B := isBounded_iff_forall_norm_le.mpr
    ⟨C * ν v₀, fun x hx ↦ (hle x).2.trans (mul_le_mul_of_nonneg_left hx hC.le)⟩
  have hfin : Set.Finite ((B ∩ (realLattice M : Set (Fin D → ℝ))) \ {0}) :=
    (setFinite_inter_realLattice hM hB_bdd).sdiff
  have hv₀_in : v₀ ∈ hfin.toFinset :=
    hfin.mem_toFinset.mpr ⟨⟨Set.mem_ofPred.mpr le_rfl, hv₀_mem⟩, hv₀_ne⟩
  obtain ⟨v, hv_in, hv_min⟩ := Finset.exists_min_image hfin.toFinset ν ⟨v₀, hv₀_in⟩
  rcases hfin.mem_toFinset.mp hv_in with ⟨⟨_, hv_lat⟩, hv_ne⟩
  have hv_le : ∀ u ∈ realLattice M, u ≠ 0 → ν v ≤ ν u := fun u hu hu_ne ↦
    if hbu : ν u ≤ ν v₀ then hv_min u (hfin.mem_toFinset.mpr ⟨⟨hbu, hu⟩, hu_ne⟩)
    else (hv_min v₀ hv₀_in).trans (le_of_not_ge hbu)
  refine ⟨v, hv_lat, hv_ne, le_antisymm ?_ (latticeMinDist_le_of_mem_ne_zero hv_lat hv_ne)⟩
  exact le_csInf ⟨ν v₀, v₀, hv₀_mem, hv₀_ne, rfl⟩ fun _ ⟨u, hu, hu_ne, hr⟩ ↦ hr ▸ hv_le u hu hu_ne

/-- In positive dimension, `latticeMinDist ν M` is strictly positive for any definite seminorm `ν`
and nonsingular matrix `M`. -/
theorem latticeMinDist_pos {D : ℕ} [NeZero D] {ν : Seminorm ℝ (Fin D → ℝ)} (hν : ν.IsDefinite)
    {M : Matrix (Fin D) (Fin D) ℝ} (hM : M.det ≠ 0) : 0 < latticeMinDist ν M := by
  obtain ⟨v, _, hv_ne, hv_eq⟩ := exists_mem_realLattice_ne_zero_eq_latticeMinDist hν hM
  exact hv_eq ▸ hν.pos_of_ne_zero hv_ne

/-- Sublattice antitonicity of minimum distance: if `M₁.det ≠ 0` in positive dimension and
`realLattice M₁ ≤ realLattice M₂`, then `latticeMinDist ν M₂ ≤ latticeMinDist ν M₁`. -/
theorem latticeMinDist_le_of_realLattice_le {D : ℕ} [NeZero D] {ν : Seminorm ℝ (Fin D → ℝ)}
    {M₁ M₂ : Matrix (Fin D) (Fin D) ℝ} (hM₁ : M₁.det ≠ 0)
    (hle : realLattice M₁ ≤ realLattice M₂) : latticeMinDist ν M₂ ≤ latticeMinDist ν M₁ := by
  let v₀ : Fin D → ℝ := M₁ *ᵥ intVecToReal (Pi.single 0 1)
  have hv₀_ne : v₀ ≠ 0 := by
    dsimp only [v₀]
    rw [ne_eq, mulVec_eq_zero_iff_of_det_ne_zero hM₁, intVecToReal_eq_zero]
    intro h0; have h1 := congrFun h0 0; simp at h1
  refine le_csInf ⟨ν v₀, v₀, mulVec_intVecToReal_mem_realLattice M₁ _, hv₀_ne, rfl⟩ ?_
  rintro _ ⟨v, hv, hv_ne, rfl⟩
  exact latticeMinDist_le_of_mem_ne_zero (hle hv) hv_ne

/-- Right multiplication by a nonsingular integer matrix `P` increases or preserves minimum
distance when `A.det ≠ 0` in positive dimension. -/
theorem latticeMinDist_le_mul_intMatToReal {D : ℕ} [NeZero D] {ν : Seminorm ℝ (Fin D → ℝ)}
    {A : Matrix (Fin D) (Fin D) ℝ} {P : Matrix (Fin D) (Fin D) ℤ} (hA : A.det ≠ 0)
    (hP : P.det ≠ 0) : latticeMinDist ν A ≤ latticeMinDist ν (A * intMatToReal P) := by
  have hAP : (A * intMatToReal P).det ≠ 0 := by
    rw [Matrix.det_mul, intMatToReal_det]; exact mul_ne_zero hA (Int.cast_ne_zero.mpr hP)
  exact latticeMinDist_le_of_realLattice_le hAP (realLattice_mul_intMatToReal_le A P)

/-- Lattices with equal underlying additive subgroups have equal `latticeMinDist`. -/
theorem latticeMinDist_eq_of_realLattice_eq {D : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    {M₁ M₂ : Matrix (Fin D) (Fin D) ℝ} (heq : realLattice M₁ = realLattice M₂) :
    latticeMinDist ν M₁ = latticeMinDist ν M₂ := by
  simp only [latticeMinDist_def, heq]

/-- Right multiplication by a unimodular integer matrix preserves `latticeMinDist`. -/
theorem latticeMinDist_mul_intMatToReal_of_isUnit_det {D : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (M : Matrix (Fin D) (Fin D) ℝ) {U : Matrix (Fin D) (Fin D) ℤ} (hU : IsUnit U.det) :
    latticeMinDist ν (M * intMatToReal U) = latticeMinDist ν M :=
  latticeMinDist_eq_of_realLattice_eq ν (realLattice_mul_intMatToReal_of_isUnit_det M hU)

/-! ### Section 4: The closest vector problem (CVP) and strict uniqueness bounds -/

/-- `p` is a closest lattice point in `realLattice M` to `w` under the seminorm `ν`. -/
def IsClosestLatticePoint {D : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (M : Matrix (Fin D) (Fin D) ℝ) (w p : Fin D → ℝ) : Prop :=
  p ∈ realLattice M ∧ ∀ v ∈ realLattice M, ν (p - w) ≤ ν (v - w)

/-- Definitional equation for `IsClosestLatticePoint`. -/
theorem isClosestLatticePoint_def {D : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (M : Matrix (Fin D) (Fin D) ℝ) (w p : Fin D → ℝ) :
    IsClosestLatticePoint ν M w p =
      (p ∈ realLattice M ∧ ∀ v ∈ realLattice M, ν (p - w) ≤ ν (v - w)) := by rfl

/-- Unfolding equivalence for `IsClosestLatticePoint`. -/
@[simp, grind =]
theorem isClosestLatticePoint_iff {D : ℕ} {ν : Seminorm ℝ (Fin D → ℝ)}
    {M : Matrix (Fin D) (Fin D) ℝ} {w p : Fin D → ℝ} :
    IsClosestLatticePoint ν M w p ↔
      p ∈ realLattice M ∧ ∀ v ∈ realLattice M, ν (p - w) ≤ ν (v - w) :=
  Iff.rfl

/-- `p` is the unique closest lattice point in `realLattice M` to `w` under `ν`, meaning every
other lattice vector `v ≠ p` satisfies the strict inequality `ν (p - w) < ν (v - w)`. -/
def IsUniqueClosestLatticePoint {D : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (M : Matrix (Fin D) (Fin D) ℝ) (w p : Fin D → ℝ) : Prop :=
  p ∈ realLattice M ∧ ∀ v ∈ realLattice M, v ≠ p → ν (p - w) < ν (v - w)

/-- Definitional equation for `IsUniqueClosestLatticePoint`. -/
theorem isUniqueClosestLatticePoint_def {D : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (M : Matrix (Fin D) (Fin D) ℝ) (w p : Fin D → ℝ) :
    IsUniqueClosestLatticePoint ν M w p =
      (p ∈ realLattice M ∧ ∀ v ∈ realLattice M, v ≠ p → ν (p - w) < ν (v - w)) := by rfl

/-- Unfolding equivalence for `IsUniqueClosestLatticePoint`. -/
@[simp, grind =]
theorem isUniqueClosestLatticePoint_iff {D : ℕ} {ν : Seminorm ℝ (Fin D → ℝ)}
    {M : Matrix (Fin D) (Fin D) ℝ} {w p : Fin D → ℝ} :
    IsUniqueClosestLatticePoint ν M w p ↔
      p ∈ realLattice M ∧ ∀ v ∈ realLattice M, v ≠ p → ν (p - w) < ν (v - w) :=
  Iff.rfl

/-- A unique closest lattice point is in particular a closest lattice point. -/
theorem IsUniqueClosestLatticePoint.isClosestLatticePoint {D : ℕ} {ν : Seminorm ℝ (Fin D → ℝ)}
    {M : Matrix (Fin D) (Fin D) ℝ} {w p : Fin D → ℝ}
    (hp : IsUniqueClosestLatticePoint ν M w p) : IsClosestLatticePoint ν M w p :=
  ⟨hp.1, fun v hv ↦ if hvp : v = p then hvp ▸ le_rfl else (hp.2 v hv hvp).le⟩

/-- Any closest lattice point `q` must coincide with a unique closest lattice point `p`. -/
theorem IsUniqueClosestLatticePoint.eq_of_isClosestLatticePoint {D : ℕ}
    {ν : Seminorm ℝ (Fin D → ℝ)} {M : Matrix (Fin D) (Fin D) ℝ} {w p q : Fin D → ℝ}
    (hp : IsUniqueClosestLatticePoint ν M w p) (hq : IsClosestLatticePoint ν M w q) :
    q = p := by
  by_contra hqp
  exact (hp.2 q hq.1 hqp).not_ge (hq.2 p hp.1)

/-- `IsUniqueClosestLatticePoint ν M w p` holds if and only if `p` is a closest lattice point and
every closest lattice point equals `p`. -/
theorem isUniqueClosestLatticePoint_iff_isClosest_and_eq {D : ℕ} {ν : Seminorm ℝ (Fin D → ℝ)}
    {M : Matrix (Fin D) (Fin D) ℝ} {w p : Fin D → ℝ} :
    IsUniqueClosestLatticePoint ν M w p ↔
      IsClosestLatticePoint ν M w p ∧ ∀ q, IsClosestLatticePoint ν M w q → q = p := by
  refine ⟨fun hp ↦ ⟨hp.isClosestLatticePoint, fun _ hq ↦ hp.eq_of_isClosestLatticePoint hq⟩, ?_⟩
  rintro ⟨hp, huniq⟩
  refine ⟨hp.1, fun v hv hvp ↦ lt_of_le_of_ne (hp.2 v hv) fun heq ↦ hvp ?_⟩
  exact huniq v ⟨hv, fun u hu ↦ heq ▸ hp.2 u hu⟩

/-- For any definite seminorm `ν`, nonsingular matrix `M`, and target `w : Fin D → ℝ`, there
exists a closest lattice point `p ∈ realLattice M` to `w`. -/
theorem exists_isClosestLatticePoint {D : ℕ} {ν : Seminorm ℝ (Fin D → ℝ)} (hν : ν.IsDefinite)
    {M : Matrix (Fin D) (Fin D) ℝ} (hM : M.det ≠ 0) (w : Fin D → ℝ) :
    ∃ p : Fin D → ℝ, IsClosestLatticePoint ν M w p := by
  classical
  obtain ⟨_, C, _, hC, hle⟩ :=
    Seminorm.exists_pos_le_le hν (Seminorm.isDefinite_normSeminorm ℝ (Fin D → ℝ))
  let B : Set (Fin D → ℝ) := {v | ν (v - w) ≤ ν (0 - w)}
  have hB_bdd : Bornology.IsBounded B := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨C * ν (0 - w) + ‖w‖, fun v hv ↦ ?_⟩
    have hvw : ‖v - w‖ ≤ C * ν (0 - w) :=
      (hle (v - w)).2.trans (mul_le_mul_of_nonneg_left hv hC.le)
    calc ‖v‖ = ‖(v - w) + w‖ := by rw [sub_add_cancel]
      _ ≤ ‖v - w‖ + ‖w‖ := norm_add_le _ _
      _ ≤ C * ν (0 - w) + ‖w‖ := add_le_add_left hvw _
  have hfin : Set.Finite (B ∩ (realLattice M : Set (Fin D → ℝ))) :=
    setFinite_inter_realLattice hM hB_bdd
  have h0_in : (0 : Fin D → ℝ) ∈ hfin.toFinset :=
    hfin.mem_toFinset.mpr ⟨Set.mem_ofPred.mpr le_rfl, (realLattice M).zero_mem⟩
  obtain ⟨p, hp_in, hp_min⟩ :=
    Finset.exists_min_image hfin.toFinset (fun v ↦ ν (v - w)) ⟨0, h0_in⟩
  rcases hfin.mem_toFinset.mp hp_in with ⟨_, hp_lat⟩
  refine ⟨p, hp_lat, fun v hv ↦ ?_⟩
  by_cases hbv : ν (v - w) ≤ ν (0 - w)
  · exact hp_min v (hfin.mem_toFinset.mpr ⟨hbv, hv⟩)
  · exact (hp_min 0 h0_in).trans (le_of_not_ge hbv)

/-- A chosen closest lattice point in `realLattice M` to `w` under `ν` when `ν` is definite and
`M.det ≠ 0` (returning `0` outside that domain). -/
noncomputable def closestLatticePoint {D : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (M : Matrix (Fin D) (Fin D) ℝ) (w : Fin D → ℝ) : Fin D → ℝ :=
  let _ := Classical.propDecidable (ν.IsDefinite ∧ M.det ≠ 0)
  if h : ν.IsDefinite ∧ M.det ≠ 0 then (exists_isClosestLatticePoint h.1 h.2 w).choose else 0

/-- `closestLatticePoint ν M w` always lies in `realLattice M`. -/
theorem closestLatticePoint_mem_realLattice {D : ℕ} (ν : Seminorm ℝ (Fin D → ℝ))
    (M : Matrix (Fin D) (Fin D) ℝ) (w : Fin D → ℝ) :
    closestLatticePoint ν M w ∈ realLattice M := by
  rw [closestLatticePoint]
  split_ifs with h
  · exact (exists_isClosestLatticePoint h.1 h.2 w).choose_spec.1
  · exact (realLattice M).zero_mem

/-- When `ν` is definite and `M.det ≠ 0`, `closestLatticePoint ν M w` solves CVP for `w`. -/
theorem closestLatticePoint_spec {D : ℕ} {ν : Seminorm ℝ (Fin D → ℝ)} (hν : ν.IsDefinite)
    {M : Matrix (Fin D) (Fin D) ℝ} (hM : M.det ≠ 0) (w : Fin D → ℝ) :
    IsClosestLatticePoint ν M w (closestLatticePoint ν M w) := by
  rw [closestLatticePoint]
  split_ifs with h
  · exact (exists_isClosestLatticePoint h.1 h.2 w).choose_spec
  · exact False.elim (h ⟨hν, hM⟩)

/-- When `p` is the unique closest lattice point to `w` under definite `ν` and nonsingular `M`,
`closestLatticePoint ν M w = p`. -/
theorem IsUniqueClosestLatticePoint.closestLatticePoint_eq {D : ℕ} {ν : Seminorm ℝ (Fin D → ℝ)}
    (hν : ν.IsDefinite) {M : Matrix (Fin D) (Fin D) ℝ} (hM : M.det ≠ 0) {w p : Fin D → ℝ}
    (hp : IsUniqueClosestLatticePoint ν M w p) : closestLatticePoint ν M w = p :=
  hp.eq_of_isClosestLatticePoint (closestLatticePoint_spec hν hM w)

/-- Lattice-translation equivariance of `IsClosestLatticePoint` on the left. -/
theorem isClosestLatticePoint_add_iff {D : ℕ} {ν : Seminorm ℝ (Fin D → ℝ)}
    {M : Matrix (Fin D) (Fin D) ℝ} {u : Fin D → ℝ} (hu : u ∈ realLattice M)
    (w p : Fin D → ℝ) :
    IsClosestLatticePoint ν M (u + w) (u + p) ↔ IsClosestLatticePoint ν M w p := by
  simp only [isClosestLatticePoint_iff, (realLattice M).add_mem_cancel_left hu,
    add_sub_add_left_eq_sub]
  refine and_congr_right fun _ ↦ ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩
  · simpa [add_sub_add_left_eq_sub] using h (u + v) ((realLattice M).add_mem hu hv)
  · have hle := h (v - u) ((realLattice M).sub_mem hv hu)
    have hsub : v - u - w = v - (u + w) := by abel
    rwa [hsub] at hle

/-- Lattice-translation equivariance of `IsClosestLatticePoint` under subtraction. -/
theorem isClosestLatticePoint_sub_iff {D : ℕ} {ν : Seminorm ℝ (Fin D → ℝ)}
    {M : Matrix (Fin D) (Fin D) ℝ} {u : Fin D → ℝ} (hu : u ∈ realLattice M)
    (w p : Fin D → ℝ) :
    IsClosestLatticePoint ν M (w - u) (p - u) ↔ IsClosestLatticePoint ν M w p := by
  simpa [sub_eq_add_neg, add_comm] using
    isClosestLatticePoint_add_iff ((realLattice M).neg_mem hu) w p

/-- Lattice-translation equivariance of `IsUniqueClosestLatticePoint` on the left. -/
theorem isUniqueClosestLatticePoint_add_iff {D : ℕ} {ν : Seminorm ℝ (Fin D → ℝ)}
    {M : Matrix (Fin D) (Fin D) ℝ} {u : Fin D → ℝ} (hu : u ∈ realLattice M)
    (w p : Fin D → ℝ) :
    IsUniqueClosestLatticePoint ν M (u + w) (u + p) ↔ IsUniqueClosestLatticePoint ν M w p := by
  simp only [isUniqueClosestLatticePoint_iff, (realLattice M).add_mem_cancel_left hu,
    add_sub_add_left_eq_sub]
  refine and_congr_right fun _ ↦ ⟨fun h v hv hvp ↦ ?_, fun h v hv hvu ↦ ?_⟩
  · have huv : u + v ≠ u + p := fun heq ↦ hvp (add_left_cancel heq)
    simpa [add_sub_add_left_eq_sub] using h (u + v) ((realLattice M).add_mem hu hv) huv
  · have hvu_mem : v - u ∈ realLattice M := (realLattice M).sub_mem hv hu
    have hvu_ne : v - u ≠ p := fun heq ↦ hvu (by rw [← heq, add_sub_cancel])
    have hlt := h (v - u) hvu_mem hvu_ne
    have hsub : v - u - w = v - (u + w) := by abel
    rwa [hsub] at hlt

/-- Recovering `u ∈ realLattice M` as the unique closest lattice point to a perturbed vector
`u + e` is equivalent to `0` being the unique closest lattice point to the error `e`. -/
theorem isUniqueClosestLatticePoint_add_zero_iff {D : ℕ} {ν : Seminorm ℝ (Fin D → ℝ)}
    {M : Matrix (Fin D) (Fin D) ℝ} {u : Fin D → ℝ} (hu : u ∈ realLattice M) (e : Fin D → ℝ) :
    IsUniqueClosestLatticePoint ν M (u + e) u ↔ IsUniqueClosestLatticePoint ν M e 0 := by
  simpa using isUniqueClosestLatticePoint_add_iff hu e 0

/-- If `0` is not the unique closest lattice point in `realLattice M` to `w` (for definite `ν`
and nonsingular `M`), then there exists a nonzero closest lattice point `h ≠ 0` to `w`. -/
theorem exists_ne_zero_isClosestLatticePoint_of_not_isUnique_zero {D : ℕ}
    {ν : Seminorm ℝ (Fin D → ℝ)} (hν : ν.IsDefinite) {M : Matrix (Fin D) (Fin D) ℝ}
    (hM : M.det ≠ 0) {w : Fin D → ℝ} (hnot : ¬ IsUniqueClosestLatticePoint ν M w 0) :
    ∃ h : Fin D → ℝ, h ≠ 0 ∧ IsClosestLatticePoint ν M w h := by
  obtain ⟨p, hp⟩ := exists_isClosestLatticePoint hν hM w
  by_cases hp0 : p = 0
  · subst hp0
    rw [isUniqueClosestLatticePoint_iff] at hnot
    push Not at hnot
    obtain ⟨u, hu_mem, hu_ne, hu_le⟩ := hnot (realLattice M).zero_mem
    exact ⟨u, hu_ne, hu_mem, fun v hv ↦ hu_le.trans (hp.2 v hv)⟩
  · exact ⟨p, hp0, hp⟩

/-- Half-minimum-distance uniqueness bound: if `ν w < latticeMinDist ν M / 2`, then `0` is the
unique closest lattice point in `realLattice M` to `w`. -/
theorem isUniqueClosestLatticePoint_zero_of_lt_half {D : ℕ} {ν : Seminorm ℝ (Fin D → ℝ)}
    {M : Matrix (Fin D) (Fin D) ℝ} {w : Fin D → ℝ} (hw : ν w < latticeMinDist ν M / 2) :
    IsUniqueClosestLatticePoint ν M w 0 := by
  refine ⟨(realLattice M).zero_mem, fun v hv hv0 ↦ ?_⟩
  have hmin : latticeMinDist ν M ≤ ν v := latticeMinDist_le_of_mem_ne_zero hv hv0
  have htri : ν v ≤ ν (v - w) + ν w := by simpa [sub_add_cancel] using map_add_le_add ν (v - w) w
  have h0 : ν (0 - w) = ν w := by rw [zero_sub, map_neg_eq_map]
  linarith

/-- Quarter-minimum-distance differential error bound: if `ν e₁ ≤ τ`, `ν e₂ ≤ τ`, and
`τ < latticeMinDist ν M / 4`, then `0` is the unique closest lattice point in `realLattice M`
to `e₂ - e₁`. -/
theorem isUniqueClosestLatticePoint_zero_of_sub_of_le_tau {D : ℕ} {ν : Seminorm ℝ (Fin D → ℝ)}
    {M : Matrix (Fin D) (Fin D) ℝ} {e₁ e₂ : Fin D → ℝ} {τ : ℝ}
    (he₁ : ν e₁ ≤ τ) (he₂ : ν e₂ ≤ τ) (hτ : τ < latticeMinDist ν M / 4) :
    IsUniqueClosestLatticePoint ν M (e₂ - e₁) 0 := by
  refine isUniqueClosestLatticePoint_zero_of_lt_half ?_
  have hsub : ν (e₂ - e₁) ≤ ν e₂ + ν e₁ := by simpa [sub_eq_add_neg] using map_add_le_add ν e₂ (-e₁)
  linarith

/-! ### Section 5: Fundamental parallelepipeds, division representation, and adjugate formula -/

/-- The half-open fundamental parallelepiped `F(M) = {M *ᵥ x | x ∈ [0, 1)^D}` of a real matrix
`M : Matrix (Fin D) (Fin D) ℝ`. -/
def fundamentalParallelepiped {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ) : Set (Fin D → ℝ) :=
  {v | ∃ x : Fin D → ℝ, (∀ i, x i ∈ Set.Ico (0 : ℝ) 1) ∧ M *ᵥ x = v}

/-- Definitional equation for `fundamentalParallelepiped`. -/
theorem fundamentalParallelepiped_def {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ) :
    fundamentalParallelepiped M =
      {v | ∃ x : Fin D → ℝ, (∀ i, x i ∈ Set.Ico (0 : ℝ) 1) ∧ M *ᵥ x = v} := by rfl

/-- Membership characterization for `fundamentalParallelepiped M`. -/
@[simp, grind =]
theorem mem_fundamentalParallelepiped_iff {D : ℕ} {M : Matrix (Fin D) (Fin D) ℝ}
    {v : Fin D → ℝ} :
    v ∈ fundamentalParallelepiped M ↔
      ∃ x : Fin D → ℝ, (∀ i, x i ∈ Set.Ico (0 : ℝ) 1) ∧ M *ᵥ x = v :=
  Iff.rfl

/-- The origin `0` always belongs to `fundamentalParallelepiped M`. -/
theorem zero_mem_fundamentalParallelepiped {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ) :
    (0 : Fin D → ℝ) ∈ fundamentalParallelepiped M :=
  ⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩, Matrix.mulVec_zero M⟩

/-- Inverse-coordinate characterization of `fundamentalParallelepiped M` when `M.det ≠ 0`. -/
theorem mem_fundamentalParallelepiped_iff_inv_mulVec {D : ℕ} {M : Matrix (Fin D) (Fin D) ℝ}
    (hM : M.det ≠ 0) {v : Fin D → ℝ} :
    v ∈ fundamentalParallelepiped M ↔ ∀ i, (M⁻¹ *ᵥ v) i ∈ Set.Ico (0 : ℝ) 1 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM.isUnit, Matrix.one_mulVec]
  · intro hv
    exact ⟨M⁻¹ *ᵥ v, hv, by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM.isUnit, Matrix.one_mulVec]⟩

/-- Left multiplication by a nonsingular real matrix `M` maps `fundamentalParallelepiped B` onto
`fundamentalParallelepiped (M * B)`. -/
theorem mulVec_mem_fundamentalParallelepiped_mul_iff {D : ℕ} {M B : Matrix (Fin D) (Fin D) ℝ}
    (hM : M.det ≠ 0) {v : Fin D → ℝ} :
    M *ᵥ v ∈ fundamentalParallelepiped (M * B) ↔ v ∈ fundamentalParallelepiped B := by
  simp only [mem_fundamentalParallelepiped_iff, ← Matrix.mulVec_mulVec]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ (mulVec_injective_of_det_ne_zero hM).eq_iff

/-- For nonsingular `M`, `fundamentalParallelepiped M` coincides with
`ZSpan.fundamentalDomain (colBasis M hM)`. -/
theorem fundamentalParallelepiped_eq_zspan_fundamentalDomain {D : ℕ}
    {M : Matrix (Fin D) (Fin D) ℝ} (hM : M.det ≠ 0) :
    fundamentalParallelepiped M = ZSpan.fundamentalDomain (colBasis M hM) := by
  ext v; simp [mem_fundamentalParallelepiped_iff_inv_mulVec hM, ZSpan.mem_fundamentalDomain]

/-- Lebesgue volume of `fundamentalParallelepiped M` equals `|det M|` when `M.det ≠ 0`. -/
theorem volume_fundamentalParallelepiped {D : ℕ} {M : Matrix (Fin D) (Fin D) ℝ}
    (hM : M.det ≠ 0) : volume (fundamentalParallelepiped M) = ENNReal.ofReal |M.det| := by
  rw [fundamentalParallelepiped_eq_zspan_fundamentalDomain hM, ZSpan.volume_fundamentalDomain]
  have hof : Matrix.of (colBasis M hM) = Mᵀ := by ext i j; simp [Matrix.col]
  rw [hof, Matrix.det_transpose]

/-- The fundamental parallelepiped of a nonsingular matrix `M` contains no nonzero lattice points
of `realLattice M`. -/
theorem fundamentalParallelepiped_inter_realLattice {D : ℕ} {M : Matrix (Fin D) (Fin D) ℝ}
    (hM : M.det ≠ 0) :
    fundamentalParallelepiped M ∩ (realLattice M : Set (Fin D → ℝ)) = {0} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr
    ⟨zero_mem_fundamentalParallelepiped M, (realLattice M).zero_mem⟩)
  rintro v ⟨hvF, n, rfl⟩
  rw [mem_fundamentalParallelepiped_iff_inv_mulVec hM, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul M hM.isUnit, Matrix.one_mulVec] at hvF
  have hn0 : n = 0 := by
    ext i
    rcases hvF i with ⟨h0, h1⟩
    rw [intVecToReal_apply] at h0 h1
    have hz0 : 0 ≤ n i := by exact_mod_cast h0
    have hz1 : n i < 1 := by exact_mod_cast h1
    rw [Pi.zero_apply]; omega
  rw [hn0, intVecToReal_zero, Matrix.mulVec_zero]
  exact Set.mem_singleton 0

/-- Real folding vector `⌊M⁻¹ *ᵥ m⌋` of `m : Fin D → ℝ` with respect to `M`. -/
noncomputable def realFoldingVec {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ)
    (m : Fin D → ℝ) : Fin D → ℤ := fun i ↦ ⌊(M⁻¹ *ᵥ m) i⌋

/-- Definitional equation for `realFoldingVec`. -/
theorem realFoldingVec_def {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ) (m : Fin D → ℝ) :
    realFoldingVec M m = fun i ↦ ⌊(M⁻¹ *ᵥ m) i⌋ := by rfl

/-- Coordinate evaluation of `realFoldingVec`. -/
@[simp, grind =]
theorem realFoldingVec_apply {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ) (m : Fin D → ℝ) (i : Fin D) :
    realFoldingVec M m i = ⌊(M⁻¹ *ᵥ m) i⌋ := by rfl

/-- Real remainder `m - M *ᵥ intVecToReal (realFoldingVec M m)` of `m` with respect to `M`. -/
noncomputable def realRemainder {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ)
    (m : Fin D → ℝ) : Fin D → ℝ :=
  m - M *ᵥ intVecToReal (realFoldingVec M m)

/-- Definitional equation for `realRemainder`. -/
theorem realRemainder_def {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ) (m : Fin D → ℝ) :
    realRemainder M m = m - M *ᵥ intVecToReal (realFoldingVec M m) := by rfl

/-- Real division decomposition `M *ᵥ intVecToReal (realFoldingVec M m) + realRemainder M m = m`. -/
theorem mulVec_realFoldingVec_add_realRemainder {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ)
    (m : Fin D → ℝ) : M *ᵥ intVecToReal (realFoldingVec M m) + realRemainder M m = m :=
  add_sub_cancel _ _

/-- For nonsingular `M`, `realRemainder M m` belongs to `fundamentalParallelepiped M`. -/
theorem realRemainder_mem_fundamentalParallelepiped {D : ℕ} {M : Matrix (Fin D) (Fin D) ℝ}
    (hM : M.det ≠ 0) (m : Fin D → ℝ) : realRemainder M m ∈ fundamentalParallelepiped M := by
  rw [mem_fundamentalParallelepiped_iff_inv_mulVec hM, realRemainder_def, Matrix.mulVec_sub,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM.isUnit, Matrix.one_mulVec]
  intro i
  rw [Pi.sub_apply, intVecToReal_apply, realFoldingVec_apply]
  exact ⟨Int.fract_nonneg ((M⁻¹ *ᵥ m) i), Int.fract_lt_one ((M⁻¹ *ᵥ m) i)⟩

/-- Uniqueness of the real division representation `m = M *ᵥ intVecToReal n + r` with
`r ∈ fundamentalParallelepiped M` when `M.det ≠ 0`. -/
theorem eq_realFoldingVec_and_realRemainder_of_mem {D : ℕ} {M : Matrix (Fin D) (Fin D) ℝ}
    (hM : M.det ≠ 0) {m : Fin D → ℝ} {n : Fin D → ℤ} {r : Fin D → ℝ}
    (hr : r ∈ fundamentalParallelepiped M) (hm : m = M *ᵥ intVecToReal n + r) :
    n = realFoldingVec M m ∧ r = realRemainder M m := by
  have hr_inv := (mem_fundamentalParallelepiped_iff_inv_mulVec hM).mp hr
  have hn : n = realFoldingVec M m := by
    ext i
    have hmul : (M⁻¹ *ᵥ m) i = (n i : ℝ) + (M⁻¹ *ᵥ r) i := by
      have hvec := congrArg (M⁻¹ *ᵥ ·) hm
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM.isUnit,
        Matrix.one_mulVec] at hvec
      exact congrFun hvec i
    rw [realFoldingVec_apply, hmul]
    rcases hr_inv i with ⟨h0, h1⟩
    exact (Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩).symm
  exact ⟨hn, by rw [realRemainder_def, ← hn, hm, add_sub_cancel_left]⟩

/-- Factorization of `realFoldingVec (M * B) m` when `M` and `B` are nonsingular real matrices. -/
theorem realFoldingVec_mul {D : ℕ} {M B : Matrix (Fin D) (Fin D) ℝ}
    (hM : M.det ≠ 0) (hB : B.det ≠ 0) (m : Fin D → ℝ) :
    realFoldingVec (M * B) m = realFoldingVec B (M⁻¹ *ᵥ m) := by
  have hinv : (M * B)⁻¹ = B⁻¹ * M⁻¹ := Matrix.inv_eq_right_inv <| by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, Matrix.mul_nonsing_inv B hB.isUnit,
      Matrix.one_mul, Matrix.mul_nonsing_inv M hM.isUnit]
  ext i; rw [realFoldingVec_apply, hinv, ← Matrix.mulVec_mulVec, realFoldingVec_apply]

/-- The integer fundamental parallelepiped `N(M) = {k ∈ ℤ^D | k = M x, x ∈ [0, 1)^D}` of a
square integer matrix `M`. -/
def intParallelepiped {D : ℕ} (M : Matrix (Fin D) (Fin D) ℤ) : Set (Fin D → ℤ) :=
  {k | intVecToReal k ∈ fundamentalParallelepiped (intMatToReal M)}

/-- Definitional equation for `intParallelepiped`. -/
theorem intParallelepiped_def {D : ℕ} (M : Matrix (Fin D) (Fin D) ℤ) :
    intParallelepiped M = {k | intVecToReal k ∈ fundamentalParallelepiped (intMatToReal M)} := by
  rfl

/-- Membership characterization for `intParallelepiped M`. -/
@[simp, grind =]
theorem mem_intParallelepiped_iff {D : ℕ} {M : Matrix (Fin D) (Fin D) ℤ} {k : Fin D → ℤ} :
    k ∈ intParallelepiped M ↔ intVecToReal k ∈ fundamentalParallelepiped (intMatToReal M) :=
  Iff.rfl

/-- Explicit `[0, 1)^D` coordinate characterization of `intParallelepiped M`. -/
theorem mem_intParallelepiped_iff_exists {D : ℕ} {M : Matrix (Fin D) (Fin D) ℤ} {k : Fin D → ℤ} :
    k ∈ intParallelepiped M ↔
      ∃ x : Fin D → ℝ, (∀ i, x i ∈ Set.Ico (0 : ℝ) 1) ∧ intMatToReal M *ᵥ x = intVecToReal k :=
  Iff.rfl

/-- The zero integer vector belongs to `intParallelepiped M`. -/
theorem zero_mem_intParallelepiped {D : ℕ} (M : Matrix (Fin D) (Fin D) ℤ) :
    (0 : Fin D → ℤ) ∈ intParallelepiped M := by
  rw [mem_intParallelepiped_iff, intVecToReal_zero]
  exact zero_mem_fundamentalParallelepiped (intMatToReal M)

/-- Left multiplication by a nonsingular integer matrix `G` maps `intParallelepiped K` bijectively
onto the `G`-multiples in `intParallelepiped (G * K)`. -/
theorem mulVec_mem_intParallelepiped_mul_iff {D : ℕ} {G K : Matrix (Fin D) (Fin D) ℤ}
    (hG : G.det ≠ 0) {k : Fin D → ℤ} :
    G *ᵥ k ∈ intParallelepiped (G * K) ↔ k ∈ intParallelepiped K := by
  rw [mem_intParallelepiped_iff, ← intMatToReal_mulVec_intVecToReal, intMatToReal_mul,
    mulVec_mem_fundamentalParallelepiped_mul_iff (intMatToReal_det_ne_zero_iff.mpr hG),
    mem_intParallelepiped_iff]

/-- The integer parallelepiped `intParallelepiped M` meets `M.intLatticeSubgroup` only at `0`
when `M.det ≠ 0`. -/
theorem intParallelepiped_inter_intLatticeSubgroup {D : ℕ} {M : Matrix (Fin D) (Fin D) ℤ}
    (hM : M.det ≠ 0) : intParallelepiped M ∩ (M.intLatticeSubgroup : Set (Fin D → ℤ)) = {0} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr
    ⟨zero_mem_intParallelepiped M, M.intLatticeSubgroup.zero_mem⟩)
  rintro k ⟨hkP, hkL⟩
  have hreal : intVecToReal k ∈
      fundamentalParallelepiped (intMatToReal M) ∩
        (realLattice (intMatToReal M) : Set (Fin D → ℝ)) :=
    ⟨hkP, (mem_realLattice_intMatToReal_iff (M := M)).mpr hkL⟩
  rw [fundamentalParallelepiped_inter_realLattice (intMatToReal_det_ne_zero_iff.mpr hM),
    Set.mem_singleton_iff, intVecToReal_eq_zero] at hreal
  exact Set.mem_singleton_iff.mpr hreal

/-- Integer folding vector `⌊M⁻¹ m⌋` of `m : Fin D → ℤ` with respect to an integer matrix `M`. -/
noncomputable def foldingVec {D : ℕ} (M : Matrix (Fin D) (Fin D) ℤ)
    (m : Fin D → ℤ) : Fin D → ℤ :=
  realFoldingVec (intMatToReal M) (intVecToReal m)

/-- Definitional equation for `foldingVec`. -/
theorem foldingVec_def {D : ℕ} (M : Matrix (Fin D) (Fin D) ℤ) (m : Fin D → ℤ) :
    foldingVec M m = realFoldingVec (intMatToReal M) (intVecToReal m) := by rfl

/-- Coordinate evaluation of `foldingVec`. -/
@[simp, grind =]
theorem foldingVec_apply {D : ℕ} (M : Matrix (Fin D) (Fin D) ℤ) (m : Fin D → ℤ) (i : Fin D) :
    foldingVec M m i = ⌊((intMatToReal M)⁻¹ *ᵥ intVecToReal m) i⌋ := by rfl

/-- Integer remainder `m - M *ᵥ foldingVec M m` of `m : Fin D → ℤ` modulo `M`. -/
noncomputable def intRemainder {D : ℕ} (M : Matrix (Fin D) (Fin D) ℤ)
    (m : Fin D → ℤ) : Fin D → ℤ :=
  m - M *ᵥ foldingVec M m

/-- Definitional equation for `intRemainder`. -/
theorem intRemainder_def {D : ℕ} (M : Matrix (Fin D) (Fin D) ℤ) (m : Fin D → ℤ) :
    intRemainder M m = m - M *ᵥ foldingVec M m := by rfl

/-- `intVecToReal` intertwines `intRemainder` with `realRemainder`. -/
theorem intVecToReal_intRemainder {D : ℕ} (M : Matrix (Fin D) (Fin D) ℤ) (m : Fin D → ℤ) :
    intVecToReal (intRemainder M m) = realRemainder (intMatToReal M) (intVecToReal m) := by
  rw [intRemainder_def, intVecToReal_sub, ← intMatToReal_mulVec_intVecToReal, realRemainder_def,
    foldingVec_def]

/-- Integer division identity `M *ᵥ foldingVec M m + intRemainder M m = m`. -/
theorem mulVec_foldingVec_add_intRemainder {D : ℕ} (M : Matrix (Fin D) (Fin D) ℤ)
    (m : Fin D → ℤ) : M *ᵥ foldingVec M m + intRemainder M m = m :=
  add_sub_cancel _ _

/-- For nonsingular `M`, `intRemainder M m` belongs to `intParallelepiped M`. -/
theorem intRemainder_mem_intParallelepiped {D : ℕ} {M : Matrix (Fin D) (Fin D) ℤ}
    (hM : M.det ≠ 0) (m : Fin D → ℤ) : intRemainder M m ∈ intParallelepiped M := by
  rw [mem_intParallelepiped_iff, intVecToReal_intRemainder]
  exact realRemainder_mem_fundamentalParallelepiped (intMatToReal_det_ne_zero_iff.mpr hM) _

/-- Uniqueness of the integer division representation `m = M *ᵥ n + r` with
`r ∈ intParallelepiped M` when `M.det ≠ 0`. -/
theorem eq_foldingVec_and_intRemainder_of_mem {D : ℕ} {M : Matrix (Fin D) (Fin D) ℤ}
    (hM : M.det ≠ 0) {m n r : Fin D → ℤ} (hr : r ∈ intParallelepiped M)
    (hm : m = M *ᵥ n + r) : n = foldingVec M m ∧ r = intRemainder M m := by
  have hm_real : intVecToReal m = intMatToReal M *ᵥ intVecToReal n + intVecToReal r := by
    rw [hm, intVecToReal_add, intMatToReal_mulVec_intVecToReal]
  obtain ⟨hn, hrem⟩ :=
    eq_realFoldingVec_and_realRemainder_of_mem (intMatToReal_det_ne_zero_iff.mpr hM) hr hm_real
  exact ⟨hn, intVecToReal_injective (by rw [intVecToReal_intRemainder, hrem])⟩

/-- For nonsingular `M`, `intRemainder M r = r` holds if and only if `r ∈ intParallelepiped M`. -/
theorem intRemainder_eq_self_iff {D : ℕ} {M : Matrix (Fin D) (Fin D) ℤ} (hM : M.det ≠ 0)
    {r : Fin D → ℤ} : intRemainder M r = r ↔ r ∈ intParallelepiped M :=
  ⟨fun h ↦ h ▸ intRemainder_mem_intParallelepiped hM r, fun hr ↦
    (eq_foldingVec_and_intRemainder_of_mem hM hr (by simp : r = M *ᵥ 0 + r)).2.symm⟩

/-- For nonsingular `M`, `foldingVec M r = 0` holds if and only if `r ∈ intParallelepiped M`. -/
theorem foldingVec_eq_zero_iff {D : ℕ} {M : Matrix (Fin D) (Fin D) ℤ} (hM : M.det ≠ 0)
    {r : Fin D → ℤ} : foldingVec M r = 0 ↔ r ∈ intParallelepiped M :=
  ⟨fun h ↦ (intRemainder_eq_self_iff hM).mp (by simp [intRemainder_def, h]), fun hr ↦
    (eq_foldingVec_and_intRemainder_of_mem hM hr (by simp : r = M *ᵥ 0 + r)).1.symm⟩

/-- Idempotence of `intRemainder M` for nonsingular `M`. -/
@[simp]
theorem intRemainder_intRemainder {D : ℕ} {M : Matrix (Fin D) (Fin D) ℤ} (hM : M.det ≠ 0)
    (m : Fin D → ℤ) : intRemainder M (intRemainder M m) = intRemainder M m :=
  (intRemainder_eq_self_iff hM).mpr (intRemainder_mem_intParallelepiped hM m)

/-- Remainder of `0` modulo a nonsingular integer matrix `M` is `0`. -/
@[simp]
theorem intRemainder_zero {D : ℕ} {M : Matrix (Fin D) (Fin D) ℤ} (hM : M.det ≠ 0) :
    intRemainder M 0 = 0 :=
  (intRemainder_eq_self_iff hM).mpr (zero_mem_intParallelepiped M)

/-- Compatibility of `foldingVec` and `intRemainder` under left multiplication by a nonsingular
integer matrix `G`. -/
theorem foldingVec_and_intRemainder_mul_mulVec {D : ℕ} {G K : Matrix (Fin D) (Fin D) ℤ}
    (hG : G.det ≠ 0) (hK : K.det ≠ 0) (m : Fin D → ℤ) :
    foldingVec (G * K) (G *ᵥ m) = foldingVec K m ∧
      intRemainder (G * K) (G *ᵥ m) = G *ᵥ intRemainder K m := by
  have hGK : (G * K).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hG hK
  have hmem : G *ᵥ intRemainder K m ∈ intParallelepiped (G * K) :=
    (mulVec_mem_intParallelepiped_mul_iff hG).mpr (intRemainder_mem_intParallelepiped hK m)
  have hdec : G *ᵥ m = (G * K) *ᵥ foldingVec K m + G *ᵥ intRemainder K m := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_add, mulVec_foldingVec_add_intRemainder]
  obtain ⟨hf, hr⟩ := eq_foldingVec_and_intRemainder_of_mem hGK hmem hdec
  exact ⟨hf.symm, hr.symm⟩

/-- Modular congruence `a ≡ b (mod M)` of integer vectors, meaning
`a - b ∈ M.intLatticeSubgroup`. -/
def ModCongr {D : ℕ} (M : Matrix (Fin D) (Fin D) ℤ) (a b : Fin D → ℤ) : Prop :=
  a - b ∈ M.intLatticeSubgroup

/-- Definitional equation for `ModCongr`. -/
theorem modCongr_def {D : ℕ} (M : Matrix (Fin D) (Fin D) ℤ) (a b : Fin D → ℤ) :
    ModCongr M a b = (a - b ∈ M.intLatticeSubgroup) := by rfl

/-- Unfolding equivalence for `ModCongr`. -/
@[simp, grind =]
theorem modCongr_iff {D : ℕ} {M : Matrix (Fin D) (Fin D) ℤ} {a b : Fin D → ℤ} :
    ModCongr M a b ↔ a - b ∈ M.intLatticeSubgroup :=
  Iff.rfl

/-- Reflexivity of `ModCongr M`. -/
@[refl]
theorem ModCongr.refl {D : ℕ} (M : Matrix (Fin D) (Fin D) ℤ) (a : Fin D → ℤ) :
    ModCongr M a a := by
  rw [modCongr_iff, sub_self]; exact M.intLatticeSubgroup.zero_mem

/-- Symmetry of `ModCongr M`. -/
@[symm]
theorem ModCongr.symm {D : ℕ} {M : Matrix (Fin D) (Fin D) ℤ} {a b : Fin D → ℤ}
    (h : ModCongr M a b) : ModCongr M b a := by
  rw [modCongr_iff, ← neg_sub]; exact M.intLatticeSubgroup.neg_mem h

/-- Transitivity of `ModCongr M`. -/
@[trans]
theorem ModCongr.trans {D : ℕ} {M : Matrix (Fin D) (Fin D) ℤ} {a b c : Fin D → ℤ}
    (hab : ModCongr M a b) (hbc : ModCongr M b c) : ModCongr M a c := by
  rw [modCongr_iff, show a - c = (a - b) + (b - c) by abel]
  exact M.intLatticeSubgroup.add_mem hab hbc

/-- `ModCongr M` is preserved under addition. -/
theorem ModCongr.add {D : ℕ} {M : Matrix (Fin D) (Fin D) ℤ} {a₁ b₁ a₂ b₂ : Fin D → ℤ}
    (h₁ : ModCongr M a₁ b₁) (h₂ : ModCongr M a₂ b₂) : ModCongr M (a₁ + a₂) (b₁ + b₂) := by
  rw [modCongr_iff, show (a₁ + a₂) - (b₁ + b₂) = (a₁ - b₁) + (a₂ - b₂) by abel]
  exact M.intLatticeSubgroup.add_mem h₁ h₂

/-- `ModCongr M` is preserved under subtraction. -/
theorem ModCongr.sub {D : ℕ} {M : Matrix (Fin D) (Fin D) ℤ} {a₁ b₁ a₂ b₂ : Fin D → ℤ}
    (h₁ : ModCongr M a₁ b₁) (h₂ : ModCongr M a₂ b₂) : ModCongr M (a₁ - a₂) (b₁ - b₂) := by
  rw [modCongr_iff, show (a₁ - a₂) - (b₁ - b₂) = (a₁ - b₁) - (a₂ - b₂) by abel]
  exact M.intLatticeSubgroup.sub_mem h₁ h₂

/-- `ModCongr M` is preserved under negation. -/
theorem ModCongr.neg {D : ℕ} {M : Matrix (Fin D) (Fin D) ℤ} {a b : Fin D → ℤ}
    (h : ModCongr M a b) : ModCongr M (-a) (-b) := by
  rw [modCongr_iff, show -a - -b = -(a - b) by abel]
  exact M.intLatticeSubgroup.neg_mem h

/-- `ModCongr M a 0` holds if and only if `a ∈ M.intLatticeSubgroup`. -/
theorem modCongr_zero_iff {D : ℕ} {M : Matrix (Fin D) (Fin D) ℤ} {a : Fin D → ℤ} :
    ModCongr M a 0 ↔ a ∈ M.intLatticeSubgroup := by
  rw [modCongr_iff, sub_zero]

/-- Monotonicity of `ModCongr` along lattice subgroup inclusions. -/
theorem ModCongr.of_intLatticeSubgroup_le {D : ℕ} {M₁ M₂ : Matrix (Fin D) (Fin D) ℤ}
    (hle : M₁.intLatticeSubgroup ≤ M₂.intLatticeSubgroup) {a b : Fin D → ℤ}
    (h : ModCongr M₁ a b) : ModCongr M₂ a b :=
  hle h

/-- Cancellation of a nonsingular left matrix factor `G` in `ModCongr (G * K) (G *ᵥ a) (G *ᵥ b)`. -/
theorem modCongr_mul_mulVec_iff {D : ℕ} {G K : Matrix (Fin D) (Fin D) ℤ} (hG : G.det ≠ 0)
    {a b : Fin D → ℤ} : ModCongr (G * K) (G *ᵥ a) (G *ᵥ b) ↔ ModCongr K a b := by
  simp only [modCongr_iff, Matrix.mem_intLatticeSubgroup_iff, ← Matrix.mulVec_sub,
    ← Matrix.mulVec_mulVec]
  refine exists_congr fun x ↦ ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hreal := congrArg intVecToReal h
  rw [← intMatToReal_mulVec_intVecToReal G (K *ᵥ x),
    ← intMatToReal_mulVec_intVecToReal G (a - b)] at hreal
  exact intVecToReal_injective
    (mulVec_injective_of_det_ne_zero (intMatToReal_det_ne_zero_iff.mpr hG) hreal)

/-- Every integer vector `m` is congruent modulo `M` to its remainder `intRemainder M m`. -/
theorem modCongr_intRemainder_self {D : ℕ} (M : Matrix (Fin D) (Fin D) ℤ) (m : Fin D → ℤ) :
    ModCongr M m (intRemainder M m) := by
  rw [modCongr_iff, Matrix.mem_intLatticeSubgroup_iff]
  exact ⟨foldingVec M m, by rw [intRemainder_def, sub_sub_cancel]⟩

/-- For nonsingular `M`, `ModCongr M a b` holds if and only if
`intRemainder M a = intRemainder M b`. -/
theorem modCongr_iff_intRemainder_eq {D : ℕ} {M : Matrix (Fin D) (Fin D) ℤ} (hM : M.det ≠ 0)
    {a b : Fin D → ℤ} : ModCongr M a b ↔ intRemainder M a = intRemainder M b := by
  rw [modCongr_iff, Matrix.mem_intLatticeSubgroup_iff]
  constructor
  · rintro ⟨k, hk⟩
    have ha : a = M *ᵥ (k + foldingVec M b) + intRemainder M b := by
      calc a = (a - b) + b := (sub_add_cancel a b).symm
        _ = M *ᵥ k + (M *ᵥ foldingVec M b + intRemainder M b) := by
            rw [← hk, mulVec_foldingVec_add_intRemainder]
        _ = M *ᵥ (k + foldingVec M b) + intRemainder M b := by rw [Matrix.mulVec_add, add_assoc]
    exact (eq_foldingVec_and_intRemainder_of_mem hM
      (intRemainder_mem_intParallelepiped hM b) ha).2.symm
  · intro heq
    refine ⟨foldingVec M a - foldingVec M b, ?_⟩
    calc M *ᵥ (foldingVec M a - foldingVec M b)
        = (M *ᵥ foldingVec M a + intRemainder M a) -
            (M *ᵥ foldingVec M b + intRemainder M b) := by rw [Matrix.mulVec_sub, heq]; abel
      _ = a - b := by rw [mulVec_foldingVec_add_intRemainder, mulVec_foldingVec_add_intRemainder]

/-- Canonical bijection between `intParallelepiped M` and the quotient
`(Fin D → ℤ) ⧸ M.intLatticeSubgroup` when `M.det ≠ 0`. -/
noncomputable def intParallelepipedEquivQuotient {D : ℕ} {M : Matrix (Fin D) (Fin D) ℤ}
    (hM : M.det ≠ 0) : intParallelepiped M ≃ ((Fin D → ℤ) ⧸ M.intLatticeSubgroup) := by
  refine Equiv.ofBijective (fun r ↦ (r.1 : (Fin D → ℤ) ⧸ M.intLatticeSubgroup)) ⟨?_, ?_⟩
  · rintro ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ heq
    rw [QuotientAddGroup.eq] at heq
    have hmod : ModCongr M r₁ r₂ := by
      rw [modCongr_iff, show r₁ - r₂ = -(-r₁ + r₂) by abel]
      exact M.intLatticeSubgroup.neg_mem heq
    rw [modCongr_iff_intRemainder_eq hM, (intRemainder_eq_self_iff hM).mpr hr₁,
      (intRemainder_eq_self_iff hM).mpr hr₂] at hmod
    exact Subtype.ext hmod
  · intro q
    refine Quotient.inductionOn' q fun m ↦
      ⟨⟨intRemainder M m, intRemainder_mem_intParallelepiped hM m⟩, ?_⟩
    change ((intRemainder M m : Fin D → ℤ) : (Fin D → ℤ) ⧸ M.intLatticeSubgroup) =
      (m : (Fin D → ℤ) ⧸ M.intLatticeSubgroup)
    rw [QuotientAddGroup.eq, show -intRemainder M m + m = m - intRemainder M m by abel]
    exact modCongr_intRemainder_self M m

/-- Action of `intParallelepipedEquivQuotient` on elements of `intParallelepiped M`. -/
@[simp]
theorem intParallelepipedEquivQuotient_apply {D : ℕ} {M : Matrix (Fin D) (Fin D) ℤ}
    (hM : M.det ≠ 0) (r : intParallelepiped M) :
    intParallelepipedEquivQuotient hM r = (r.1 : (Fin D → ℤ) ⧸ M.intLatticeSubgroup) := by rfl

/-- `intParallelepiped M` is finite whenever `M.det ≠ 0`. -/
theorem finite_intParallelepiped {D : ℕ} {M : Matrix (Fin D) (Fin D) ℤ} (hM : M.det ≠ 0) :
    Finite (intParallelepiped M) := by
  have := Matrix.finite_quotient_intLatticeSubgroup hM
  exact Finite.of_equiv _ (intParallelepipedEquivQuotient hM).symm

/-- The number of elements in `intParallelepiped M` equals `|det M|` whenever `M.det ≠ 0`. -/
theorem natCard_intParallelepiped {D : ℕ} {M : Matrix (Fin D) (Fin D) ℤ} (hM : M.det ≠ 0) :
    Nat.card (intParallelepiped M) = M.det.natAbs := by
  rw [Nat.card_congr (intParallelepipedEquivQuotient hM),
    Matrix.natCard_quotient_intLatticeSubgroup hM]

/-- Exact rational-floored modulo operation `a - d * ⌊(a : ℚ) / (d : ℚ)⌋`, matching floored
division for any nonzero integer modulus `d : ℤ`. -/
def flooredMod (a d : ℤ) : ℤ := a - d * ⌊(a : ℚ) / (d : ℚ)⌋

/-- Definitional equation for `flooredMod`. -/
theorem flooredMod_def (a d : ℤ) : flooredMod a d = a - d * ⌊(a : ℚ) / (d : ℚ)⌋ := by rfl

/-- For a positive modulus `0 < d`, `flooredMod a d` agrees with Euclidean `a % d`. -/
theorem flooredMod_eq_emod_of_pos {d : ℤ} (hd : 0 < d) (a : ℤ) : flooredMod a d = a % d := by
  have hd_q : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  have hdiv : ⌊(a : ℚ) / (d : ℚ)⌋ = a / d := by
    rw [Int.floor_eq_iff]
    have hrem0 : (0 : ℚ) ≤ (a % d : ℤ) := by exact_mod_cast Int.emod_nonneg a hd.ne'
    have hrem1 : ((a % d : ℤ) : ℚ) < (d : ℚ) := by exact_mod_cast Int.emod_lt_of_pos a hd
    have heq : (a : ℚ) = (d : ℚ) * (a / d : ℤ) + (a % d : ℤ) := by
      exact_mod_cast (Int.mul_ediv_add_emod a d).symm
    exact ⟨by rw [le_div_iff₀ hd_q, mul_comm, heq]; linarith,
      by rw [div_lt_iff₀ hd_q, heq]; linarith⟩
  rw [flooredMod_def, hdiv, Int.emod_def]

/-- Exact rational floor formula for `foldingVec M m` via the integer adjugate and determinant
when `M.det ≠ 0`. -/
theorem foldingVec_apply_eq_floor_adjugate_div {D : ℕ} {M : Matrix (Fin D) (Fin D) ℤ}
    (hM : M.det ≠ 0) (m : Fin D → ℤ) (i : Fin D) :
    foldingVec M m i = ⌊((M.adjugate *ᵥ m) i : ℚ) / (M.det : ℚ)⌋ := by
  rw [foldingVec_apply, intMatToReal_inv_eq_inv_det_smul_adjugate hM, Matrix.smul_mulVec,
    intMatToReal_mulVec_intVecToReal, Pi.smul_apply, intVecToReal_apply, smul_eq_mul,
    inv_mul_eq_div]
  have hcast : (((M.adjugate *ᵥ m) i : ℝ) / (M.det : ℝ)) =
      ((((M.adjugate *ᵥ m) i : ℚ) / (M.det : ℚ) : ℚ) : ℝ) := by push_cast; rfl
  rw [hcast, Rat.floor_cast]

/-- Exact vector identity `M *ᵥ (flooredMod (M.adjugate *ᵥ m) M.det) = M.det • intRemainder M m`
for nonsingular `M`. -/
theorem mulVec_flooredMod_adjugate_eq_det_smul_intRemainder {D : ℕ}
    {M : Matrix (Fin D) (Fin D) ℤ} (hM : M.det ≠ 0) (m : Fin D → ℤ) :
    (M *ᵥ fun i ↦ flooredMod ((M.adjugate *ᵥ m) i) M.det) = M.det • intRemainder M m := by
  have hu : (fun i ↦ flooredMod ((M.adjugate *ᵥ m) i) M.det) =
      M.adjugate *ᵥ m - M.det • foldingVec M m := by
    ext i
    rw [flooredMod_def, ← foldingVec_apply_eq_floor_adjugate_div hM m i, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
  rw [hu, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.mulVec_smul, ← smul_sub, ← intRemainder_def]

/-- Entrywise divisibility by `M.det` in the exact integer adjugate formula for `intRemainder`. -/
theorem det_dvd_mulVec_flooredMod_adjugate {D : ℕ} {M : Matrix (Fin D) (Fin D) ℤ}
    (hM : M.det ≠ 0) (m : Fin D → ℤ) (j : Fin D) :
    M.det ∣ (M *ᵥ fun i ↦ flooredMod ((M.adjugate *ᵥ m) i) M.det) j :=
  ⟨intRemainder M m j, by
    simpa [Pi.smul_apply, smul_eq_mul] using
      congrFun (mulVec_flooredMod_adjugate_eq_det_smul_intRemainder hM m) j⟩

/-- Exact integer adjugate formula computing `intRemainder M m` without floating-point inversion
when `M.det ≠ 0`. -/
theorem intRemainder_eq_adjugate_flooredMod {D : ℕ} {M : Matrix (Fin D) (Fin D) ℤ}
    (hM : M.det ≠ 0) (m : Fin D → ℤ) :
    intRemainder M m =
      fun j ↦ (M *ᵥ fun i ↦ flooredMod ((M.adjugate *ᵥ m) i) M.det) j / M.det := by
  ext j
  have h := congrFun (mulVec_flooredMod_adjugate_eq_det_smul_intRemainder hM m) j
  rw [h, Pi.smul_apply, smul_eq_mul, Int.mul_ediv_cancel_left _ hM]

end Papers.arxiv_2311_11804
