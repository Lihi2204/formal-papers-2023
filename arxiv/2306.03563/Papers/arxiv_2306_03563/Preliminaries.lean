module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bharat Kumar, Deepmala, A. K. Das, "New
   Relaxation Modulus Based Iterative Method for Large and Sparse Implicit Complementarity
   Problem", arXiv:2306.03563, https://arxiv.org/abs/2306.03563. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.HMatrix
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import PaperLib.Optimization.Complementarity.Basic

/-!
# Implicit Complementarity Preliminaries, `H_+`-Matrices, and Matrix Splittings

This module formalizes the problem formulation and Section 2 preliminaries of
`arXiv:2306.03563`:

1. **Implicit complementarity problem (`ICP(q, A, ζ)`)**: `IsICPSolution`, coordinatewise
   complementarity equivalence `isICPSolution_iff_mul_eq_zero`, reduction to
   `Complementarity.IsLCPSolution` when `ζ = 0` (`isICPSolution_zero_iff_isLCPSolution`), and the
   entrywise vector modulus `vecAbs`.
2. **Matrix classes and splittings**: inverse-positivity characterization of nonsingular
   `M`-matrices (`isNonsingularMMatrix_iff_isZMatrix_and_inv_nonneg`), `H_+`-matrices
   (`IsHPlusMatrix`) with inclusion in `P`-matrices (`IsHPlusMatrix.isPMatrix`), `M`-splittings
   (`IsMSplitting`), and `H`-splittings (`IsHSplitting`).
3. **Comparison, Perron–Frobenius, and `ℓ_∞` bounds**: monotone `Z`-matrix domination for
   nonsingular `M`-matrices (`isNonsingularMMatrix_of_isZMatrix_of_entrywise_le`), subinvariant
   positive-vector Perron-root upper bound (`perronRoot_le_of_exists_pos_mulVec_le`), matrix-power
   convergence (`tendsto_pow_atTop_nhds_zero_of_perronRoot_lt_one`), strictly diagonally dominant
   `ℓ_∞` inverse-product bound (`linfty_opNorm_inv_mul_le_of_isStrictlyRowDiagDominant`), positive
   diagonal strict diagonal-dominance scaling for nonsingular `M`-matrices
   (`exists_pos_mul_diagonal_isStrictlyRowDiagDominant_of_isNonsingularMMatrix`), and the repaired
   Hong–Li implicit modulus fixed-point equivalence (`hongLi_fixedPoint_of_isICPSolution`,
   `isICPSolution_of_hongLi_fixedPoint`).

## Main declarations

- `IsICPSolution`, `isICPSolution_iff_mul_eq_zero`, `isICPSolution_zero_iff_isLCPSolution`,
  `vecAbs`.
- `isNonsingularMMatrix_iff_isZMatrix_and_inv_nonneg`, `IsHPlusMatrix`, `IsHPlusMatrix.isPMatrix`,
  `IsMSplitting`, `IsHSplitting`.
- `isNonsingularMMatrix_of_isZMatrix_of_entrywise_le`, `perronRoot_le_of_exists_pos_mulVec_le`,
  `tendsto_pow_atTop_nhds_zero_of_perronRoot_lt_one`,
  `linfty_opNorm_inv_mul_le_of_isStrictlyRowDiagDominant`,
  `exists_pos_mul_diagonal_isStrictlyRowDiagDominant_of_isNonsingularMMatrix`.
- `hongLi_fixedPoint_of_isICPSolution`, `isICPSolution_of_hongLi_fixedPoint`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.03563`), Sections 1–2:
- Equation `\label{eq1}` (`main.tex:108–111`): `IsICPSolution`, `isICPSolution_iff_mul_eq_zero`,
  `isICPSolution_zero_iff_isLCPSolution`.
- Definition 2.1 (`main.tex:132–134`): `Matrix.comparisonMatrix` (from
  `PaperLib.LinearAlgebra.Matrix.HMatrix`).
- Definition 2.2, `\label{def1}` (`main.tex:136–138`): `Matrix.IsZMatrix`,
  `Matrix.IsNonsingularMMatrix`, `isNonsingularMMatrix_iff_isZMatrix_and_inv_nonneg`,
  `Matrix.IsHMatrix`, `IsHPlusMatrix`, `IsHPlusMatrix.isPMatrix`.
- Definition 2.3 (`main.tex:139–141`): `Matrix.IsPMatrix` (from
  `PaperLib.LinearAlgebra.Matrix.PMatrix`).
- Definition 2.4, `\label{def2}` (`main.tex:143–145`): `IsMSplitting`, `IsHSplitting`.
- Definition 2.5 (`main.tex:146–148`): `Matrix.IsStrictlyRowDiagDominant` (from
  `PaperLib.LinearAlgebra.Matrix.DiagDominant`).
- Lemma 2.1, `\label{lem1}` (`main.tex:149–156`):
  (1) `isNonsingularMMatrix_of_isZMatrix_of_entrywise_le`;
  (2) `Matrix.IsHMatrix.entrywiseAbs_inv_le` (from `PaperLib.LinearAlgebra.Matrix.HMatrix`);
  (3) `Matrix.perronRoot_le_of_entrywise_le` (from `PaperLib.LinearAlgebra.Matrix.SmallGain`).
- Lemma 2.2, `\label{lem4}` (`main.tex:158–160`): `perronRoot_le_of_exists_pos_mulVec_le` and
  `Matrix.perronRoot_lt_of_exists_pos_mulVec_lt`.
- Lemma 2.3, `\label{2.4}` (`main.tex:162–164`):
  `linfty_opNorm_inv_mul_le_of_isStrictlyRowDiagDominant`.
- Lemma 2.4 (`main.tex:165–167`):
  `exists_pos_mul_diagonal_isStrictlyRowDiagDominant_of_isNonsingularMMatrix`.
- Lemma 2.5, `\label{eq1'}` (`main.tex:172–180`): `hongLi_fixedPoint_of_isICPSolution`,
  `isICPSolution_of_hongLi_fixedPoint`.
-/

@[expose] public section

namespace Papers.arxiv_2306_03563

open Filter Matrix Complementarity
open scoped Topology

/-! ### Implicit complementarity problem and entrywise vector modulus -/

section ICP

variable {ι : Type*}

/-- A vector `z : ι → ℝ` solves the **implicit complementarity problem** `ICP(q, A, ζ)` if
`0 ≤ (A *ᵥ z + q) i`, `0 ≤ (z - ζ z) i`, and `(z - ζ z) ⬝ᵥ (A *ᵥ z + q) = 0`. -/
def IsICPSolution [Fintype ι] (A : Matrix ι ι ℝ) (q : ι → ℝ) (ζ : (ι → ℝ) → (ι → ℝ))
    (z : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ (A *ᵥ z + q) i) ∧ (∀ i, 0 ≤ (z - ζ z) i) ∧ (z - ζ z) ⬝ᵥ (A *ᵥ z + q) = 0

/-- Definitional expansion of `IsICPSolution`. -/
theorem isICPSolution_def [Fintype ι] (A : Matrix ι ι ℝ) (q : ι → ℝ)
    (ζ : (ι → ℝ) → (ι → ℝ)) (z : ι → ℝ) :
    IsICPSolution A q ζ z ↔
      (∀ i, 0 ≤ (A *ᵥ z + q) i) ∧ (∀ i, 0 ≤ (z - ζ z) i) ∧ (z - ζ z) ⬝ᵥ (A *ᵥ z + q) = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isICPSolution_iff [Fintype ι] {A : Matrix ι ι ℝ} {q : ι → ℝ}
    {ζ : (ι → ℝ) → (ι → ℝ)} {z : ι → ℝ} :
    IsICPSolution A q ζ z ↔
      (∀ i, 0 ≤ (A *ᵥ z + q) i) ∧ (∀ i, 0 ≤ (z - ζ z) i) ∧ (z - ζ z) ⬝ᵥ (A *ᵥ z + q) = 0 :=
  Iff.rfl

/-- Every coordinate of `A *ᵥ z + q` is nonnegative at an ICP solution `z`. -/
theorem IsICPSolution.add_nonneg [Fintype ι] {A : Matrix ι ι ℝ} {q : ι → ℝ}
    {ζ : (ι → ℝ) → (ι → ℝ)} {z : ι → ℝ} (hz : IsICPSolution A q ζ z) (i : ι) :
    0 ≤ (A *ᵥ z + q) i :=
  hz.1 i

/-- Every coordinate of `z - ζ z` is nonnegative at an ICP solution `z`. -/
theorem IsICPSolution.sub_nonneg [Fintype ι] {A : Matrix ι ι ℝ} {q : ι → ℝ}
    {ζ : (ι → ℝ) → (ι → ℝ)} {z : ι → ℝ} (hz : IsICPSolution A q ζ z) (i : ι) :
    0 ≤ (z - ζ z) i :=
  hz.2.1 i

/-- Inner-product orthogonality `(z - ζ z) ⬝ᵥ (A *ᵥ z + q) = 0` at an ICP solution `z`. -/
theorem IsICPSolution.dotProduct_eq_zero [Fintype ι] {A : Matrix ι ι ℝ} {q : ι → ℝ}
    {ζ : (ι → ℝ) → (ι → ℝ)} {z : ι → ℝ} (hz : IsICPSolution A q ζ z) :
    (z - ζ z) ⬝ᵥ (A *ᵥ z + q) = 0 :=
  hz.2.2

/-- Coordinatewise complementarity `(z - ζ z) i * (A *ᵥ z + q) i = 0` at an ICP solution `z`. -/
theorem IsICPSolution.mul_eq_zero [Fintype ι] {A : Matrix ι ι ℝ} {q : ι → ℝ}
    {ζ : (ι → ℝ) → (ι → ℝ)} {z : ι → ℝ} (hz : IsICPSolution A q ζ z) (i : ι) :
    (z - ζ z) i * (A *ᵥ z + q) i = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hz.2.1 j) (hz.1 j)).mp
    hz.2.2 i (Finset.mem_univ i)

/-- Coordinatewise complementarity characterization of `IsICPSolution`. -/
theorem isICPSolution_iff_mul_eq_zero [Fintype ι] {A : Matrix ι ι ℝ} {q : ι → ℝ}
    {ζ : (ι → ℝ) → (ι → ℝ)} {z : ι → ℝ} :
    IsICPSolution A q ζ z ↔
      (∀ i, 0 ≤ (A *ᵥ z + q) i) ∧ (∀ i, 0 ≤ (z - ζ z) i) ∧
        ∀ i, (z - ζ z) i * (A *ᵥ z + q) i = 0 := by
  refine ⟨fun hz ↦ ⟨hz.1, hz.2.1, hz.mul_eq_zero⟩, ?_⟩
  rintro ⟨hw, hu, hmul⟩
  exact ⟨hw, hu, Finset.sum_eq_zero fun i _ ↦ hmul i⟩

/-- When `ζ = 0`, the implicit complementarity problem `ICP(q, A, 0)` coincides with the linear
complementarity problem `LCP(A, q)`. -/
theorem isICPSolution_zero_iff_isLCPSolution [Fintype ι] {A : Matrix ι ι ℝ} {q z : ι → ℝ} :
    IsICPSolution A q 0 z ↔ IsLCPSolution A q z := by
  rw [isICPSolution_iff, isLCPSolution_iff_dotProduct_eq_zero]
  have hsub : z - (0 : (ι → ℝ) → (ι → ℝ)) z = z := sub_zero z
  rw [hsub]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, h3⟩⟩

/-- Entrywise absolute value `|x|` of a real vector `x : ι → ℝ`. -/
def vecAbs (x : ι → ℝ) : ι → ℝ := fun i ↦ |x i|

/-- Definitional expansion of `vecAbs`. -/
theorem vecAbs_def (x : ι → ℝ) : vecAbs x = fun i ↦ |x i| := rfl

@[simp, grind =]
theorem vecAbs_apply (x : ι → ℝ) (i : ι) : vecAbs x i = |x i| := rfl

@[simp]
theorem vecAbs_zero : vecAbs (0 : ι → ℝ) = 0 := by ext i; simp

@[simp]
theorem vecAbs_neg (x : ι → ℝ) : vecAbs (-x) = vecAbs x := by ext i; simp

/-- Every coordinate of `vecAbs x` is nonnegative. -/
theorem vecAbs_nonneg (x : ι → ℝ) (i : ι) : 0 ≤ vecAbs x i := abs_nonneg (x i)

/-- Coordinatewise reverse triangle inequality `||x i| - |y i|| ≤ |x i - y i|`. -/
theorem abs_vecAbs_sub_vecAbs_le (x y : ι → ℝ) (i : ι) :
    |(vecAbs x - vecAbs y) i| ≤ |(x - y) i| :=
  abs_abs_sub_abs_le_abs_sub (x i) (y i)

/-- Every coordinate of `|x| + x` is nonnegative. -/
theorem vecAbs_add_self_nonneg (x : ι → ℝ) (i : ι) : 0 ≤ (vecAbs x + x) i := by
  simp only [Pi.add_apply, vecAbs_apply]
  linarith [neg_abs_le (x i)]

/-- Every coordinate of `|x| - x` is nonnegative. -/
theorem vecAbs_sub_self_nonneg (x : ι → ℝ) (i : ι) : 0 ≤ (vecAbs x - x) i := by
  simp only [Pi.sub_apply, vecAbs_apply]
  linarith [le_abs_self (x i)]

/-- Complementarity identity `(|x| + x) i * (|x| - x) i = 0` at every coordinate `i`. -/
theorem vecAbs_add_self_mul_vecAbs_sub_self (x : ι → ℝ) (i : ι) :
    (vecAbs x + x) i * (vecAbs x - x) i = 0 := by
  simp only [Pi.add_apply, Pi.sub_apply, vecAbs_apply]
  have hsq : |x i| ^ 2 = x i ^ 2 := sq_abs (x i)
  linarith

/-- Orthogonal nonnegative components `a, b ≥ 0` with `a * b = 0` satisfy `|a - b| = a + b`. -/
theorem abs_sub_eq_add_of_nonneg_of_mul_eq_zero {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a * b = 0) : |a - b| = a + b := by
  rcases mul_eq_zero.mp hab with rfl | rfl
  · simp [abs_of_nonneg hb]
  · simp [abs_of_nonneg ha]

end ICP

/-! ### `M`-matrices, `H_+`-matrices, splittings, and comparison bounds -/

section MatrixClasses

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Inverse-positivity characterization of nonsingular `M`-matrices: a real square matrix is a
nonsingular `M`-matrix if and only if it is an invertible `Z`-matrix with entrywise nonnegative
inverse. -/
theorem isNonsingularMMatrix_iff_isZMatrix_and_inv_nonneg {A : Matrix ι ι ℝ} :
    A.IsNonsingularMMatrix ↔ A.IsZMatrix ∧ IsUnit A ∧ A⁻¹.IsEntrywiseNonneg := by
  constructor
  · intro hA
    have hcomp : A.comparisonMatrix = A :=
      comparisonMatrix_eq_self_of_isZMatrix hA.isZMatrix fun i ↦ (hA.isPMatrix.diag_pos i).le
    obtain ⟨hu, hinv⟩ := ((isHMatrix_tfae A).out 1 4).mp hA.isHMatrix
    rw [hcomp] at hu hinv
    exact ⟨hA.isZMatrix, hu, hinv⟩
  · rintro ⟨hZ, hu, hinv⟩
    have hdet : IsUnit A.det := (A.isUnit_iff_isUnit_det).mp hu
    have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
    have hdiag : ∀ i, 0 < A i i := fun i ↦ by
      by_contra hle
      push Not at hle
      have hrow : ∀ j, A i j ≤ 0 := fun j ↦ by
        by_cases hij : i = j
        · subst hij; exact hle
        · exact hZ.offDiag_nonpos hij
      have hprod_le : (A * A⁻¹) i i ≤ 0 :=
        Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonpos_of_nonneg (hrow j) (hinv j i)
      rw [hmul, Matrix.one_apply_eq] at hprod_le
      linarith
    have hcomp : A.comparisonMatrix = A :=
      comparisonMatrix_eq_self_of_isZMatrix hZ fun i ↦ (hdiag i).le
    have hH : A.IsHMatrix :=
      ((isHMatrix_tfae A).out 4 1).mp (by rw [hcomp]; exact ⟨hu, hinv⟩)
    rwa [isHMatrix_iff, hcomp] at hH

/-- A real square matrix `A` is an **`H_+`-matrix** if it is an `H`-matrix with strictly positive
diagonal entries. -/
def IsHPlusMatrix (A : Matrix ι ι ℝ) : Prop :=
  A.IsHMatrix ∧ ∀ i, 0 < A i i

/-- Definitional expansion of `IsHPlusMatrix`. -/
theorem isHPlusMatrix_def (A : Matrix ι ι ℝ) :
    IsHPlusMatrix A ↔ A.IsHMatrix ∧ ∀ i, 0 < A i i := Iff.rfl

@[simp, grind =]
theorem isHPlusMatrix_iff {A : Matrix ι ι ℝ} :
    IsHPlusMatrix A ↔ A.IsHMatrix ∧ ∀ i, 0 < A i i := Iff.rfl

/-- Every `H_+`-matrix is an `H`-matrix. -/
theorem IsHPlusMatrix.isHMatrix {A : Matrix ι ι ℝ} (hA : IsHPlusMatrix A) : A.IsHMatrix := hA.1

/-- Every diagonal entry of an `H_+`-matrix is strictly positive. -/
theorem IsHPlusMatrix.diag_pos {A : Matrix ι ι ℝ} (hA : IsHPlusMatrix A) (i : ι) : 0 < A i i :=
  hA.2 i

/-- Every `H_+`-matrix is invertible as a matrix unit. -/
theorem IsHPlusMatrix.isUnit {A : Matrix ι ι ℝ} (hA : IsHPlusMatrix A) : IsUnit A :=
  hA.isHMatrix.isUnit

/-- Principal submatrices of an `H_+`-matrix along injective maps are `H_+`-matrices. -/
theorem IsHPlusMatrix.submatrix_of_injective {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℝ} (hA : IsHPlusMatrix A) {f : κ → ι} (hf : Function.Injective f) :
    IsHPlusMatrix (A.submatrix f f) :=
  ⟨hA.isHMatrix.submatrix_of_injective hf, fun i ↦ hA.diag_pos (f i)⟩

/-- Every `H_+`-matrix is a `P`-matrix. -/
theorem IsHPlusMatrix.isPMatrix {A : Matrix ι ι ℝ} (hA : IsHPlusMatrix A) : A.IsPMatrix := by
  rw [isPMatrix_iff]
  intro s _
  rw [principalMinor_def]
  let B : Matrix s s ℝ := A.submatrix Subtype.val Subtype.val
  have hB : IsHPlusMatrix B := hA.submatrix_of_injective Subtype.val_injective
  let M : ℝ → Matrix s s ℝ := fun t ↦ (1 - t) • (1 : Matrix s s ℝ) + t • B
  have hcont : Continuous fun t : ℝ ↦ (M t).det :=
    (continuous_matrix fun _ _ ↦
      ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)).matrix_det
  have h0 : 0 < (M 0).det := by simp [M]
  have hM1 : M 1 = B := by ext i j; simp [M]
  have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, (M t).det ≠ 0 := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · exact h0.ne'
    · have hMt_comp : (M t).comparisonMatrix =
          t • B.comparisonMatrix + diagonal (fun _ : s ↦ 1 - t) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          have hBii : 0 < B i i := hB.diag_pos i
          have hMii : 0 < (1 - t) + t * B i i :=
            add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos ht_pos hBii)
          simp only [M, comparisonMatrix_apply_self, Matrix.add_apply, Matrix.smul_apply,
            Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.diagonal_apply_eq, Real.norm_eq_abs,
            abs_of_pos hMii, abs_of_pos hBii]
          ring
        · simp only [M, comparisonMatrix_apply_ne _ hij, Matrix.add_apply, Matrix.smul_apply,
            Matrix.one_apply_ne hij, smul_eq_mul, mul_zero, zero_add,
            Matrix.diagonal_apply_ne _ hij, add_zero, Real.norm_eq_abs, abs_mul, abs_of_pos ht_pos]
          ring
      have hMt_H : (M t).IsHMatrix := by
        rw [isHMatrix_iff, hMt_comp]
        have htB : (t • B.comparisonMatrix).IsNonsingularMMatrix := by
          rw [isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix]
          refine ⟨?_, hB.isHMatrix.isPMatrix_comparisonMatrix.smul ht_pos⟩
          rw [isZMatrix_iff]; intro i j hij
          exact mul_nonpos_of_nonneg_of_nonpos ht_pos.le
            (B.comparisonMatrix_isZMatrix.offDiag_nonpos hij)
        exact htB.add_diagonal fun _ ↦ sub_nonneg.mpr ht.2
      exact hMt_H.det_ne_zero
  by_contra hle
  push Not at hle
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hcont.continuousOn
    ⟨by rwa [hM1], h0.le⟩
  exact hne t ht ht0

/-- Right multiplication by a positive diagonal matrix preserves `IsHPlusMatrix`. -/
theorem IsHPlusMatrix.mul_diagonal {A : Matrix ι ι ℝ} (hA : IsHPlusMatrix A) {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) : IsHPlusMatrix (A * diagonal d) :=
  ⟨hA.isHMatrix.mul_diagonal fun i ↦ (hd i).ne', fun i ↦ by
    simpa using mul_pos (hA.diag_pos i) (hd i)⟩

/-- Left multiplication by a positive diagonal matrix preserves `IsHPlusMatrix`. -/
theorem IsHPlusMatrix.diagonal_mul {A : Matrix ι ι ℝ} (hA : IsHPlusMatrix A) {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) : IsHPlusMatrix (diagonal d * A) :=
  ⟨hA.isHMatrix.diagonal_mul fun i ↦ (hd i).ne', fun i ↦ by
    simpa using mul_pos (hd i) (hA.diag_pos i)⟩

/-- Every nonsingular `M`-matrix is an `H_+`-matrix. -/
theorem isHPlusMatrix_of_isNonsingularMMatrix {A : Matrix ι ι ℝ} (hA : A.IsNonsingularMMatrix) :
    IsHPlusMatrix A :=
  ⟨hA.isHMatrix, hA.isPMatrix.diag_pos⟩

/-- A decomposition `A = M - N` is an **`M`-splitting** if `M` is a nonsingular `M`-matrix and
`N` is entrywise nonnegative. -/
def IsMSplitting (A M N : Matrix ι ι ℝ) : Prop :=
  A = M - N ∧ M.IsNonsingularMMatrix ∧ N.IsEntrywiseNonneg

/-- Definitional expansion of `IsMSplitting`. -/
theorem isMSplitting_def (A M N : Matrix ι ι ℝ) :
    IsMSplitting A M N ↔ A = M - N ∧ M.IsNonsingularMMatrix ∧ N.IsEntrywiseNonneg := Iff.rfl

@[simp, grind =]
theorem isMSplitting_iff {A M N : Matrix ι ι ℝ} :
    IsMSplitting A M N ↔ A = M - N ∧ M.IsNonsingularMMatrix ∧ N.IsEntrywiseNonneg := Iff.rfl

/-- Splitting identity `A = M - N` for an `M`-splitting. -/
theorem IsMSplitting.eq_sub {A M N : Matrix ι ι ℝ} (h : IsMSplitting A M N) : A = M - N := h.1

/-- Nonsingular `M`-matrix property of `M` in an `M`-splitting. -/
theorem IsMSplitting.isNonsingularMMatrix {A M N : Matrix ι ι ℝ} (h : IsMSplitting A M N) :
    M.IsNonsingularMMatrix := h.2.1

/-- Entrywise nonnegativity of `N` in an `M`-splitting. -/
theorem IsMSplitting.isEntrywiseNonneg {A M N : Matrix ι ι ℝ} (h : IsMSplitting A M N) :
    N.IsEntrywiseNonneg := h.2.2

/-- Every `M`-splitting is a nonsingular matrix splitting (`Matrix.IsMatrixSplitting`). -/
theorem IsMSplitting.isMatrixSplitting {A M N : Matrix ι ι ℝ} (h : IsMSplitting A M N) :
    A.IsMatrixSplitting M N :=
  isMatrixSplitting_iff.mpr ⟨h.isNonsingularMMatrix.isUnit, h.eq_sub⟩

/-- A decomposition `A = M - N` is an **`H`-splitting** if `⟨M⟩ - |N|` is a nonsingular
`M`-matrix. -/
def IsHSplitting (A M N : Matrix ι ι ℝ) : Prop :=
  A = M - N ∧ (M.comparisonMatrix - N.entrywiseAbs).IsNonsingularMMatrix

/-- Definitional expansion of `IsHSplitting`. -/
theorem isHSplitting_def (A M N : Matrix ι ι ℝ) :
    IsHSplitting A M N ↔ A = M - N ∧ (M.comparisonMatrix - N.entrywiseAbs).IsNonsingularMMatrix :=
  Iff.rfl

@[simp, grind =]
theorem isHSplitting_iff {A M N : Matrix ι ι ℝ} :
    IsHSplitting A M N ↔ A = M - N ∧ (M.comparisonMatrix - N.entrywiseAbs).IsNonsingularMMatrix :=
  Iff.rfl

/-- Splitting identity `A = M - N` for an `H`-splitting. -/
theorem IsHSplitting.eq_sub {A M N : Matrix ι ι ℝ} (h : IsHSplitting A M N) : A = M - N := h.1

/-- Nonsingular `M`-matrix property of `⟨M⟩ - |N|` in an `H`-splitting. -/
theorem IsHSplitting.isNonsingularMMatrix {A M N : Matrix ι ι ℝ} (h : IsHSplitting A M N) :
    (M.comparisonMatrix - N.entrywiseAbs).IsNonsingularMMatrix := h.2

/-- **Monotone `Z`-matrix domination**: if `A` is a nonsingular `M`-matrix, `B` is a `Z`-matrix,
and `A ≤ B` entrywise, then `B` is a nonsingular `M`-matrix. -/
theorem isNonsingularMMatrix_of_isZMatrix_of_entrywise_le {A B : Matrix ι ι ℝ}
    (hA : A.IsNonsingularMMatrix) (hB : B.IsZMatrix) (hle : ∀ i j, A i j ≤ B i j) :
    B.IsNonsingularMMatrix := by
  have hBdiag : ∀ i, 0 < B i i := fun i ↦ (hA.isPMatrix.diag_pos i).trans_le (hle i i)
  have hAcomp : A.comparisonMatrix = A :=
    comparisonMatrix_eq_self_of_isZMatrix hA.isZMatrix fun i ↦ (hA.isPMatrix.diag_pos i).le
  have hBcomp : B.comparisonMatrix = B :=
    comparisonMatrix_eq_self_of_isZMatrix hB fun i ↦ (hBdiag i).le
  obtain ⟨v, hv, hAv⟩ :=
    (isHMatrix_iff_exists_pos_comparisonMatrix_mulVec_pos A).mp hA.isHMatrix
  rw [hAcomp] at hAv
  have hBH : B.IsHMatrix := by
    rw [isHMatrix_iff_exists_pos_comparisonMatrix_mulVec_pos, hBcomp]
    refine ⟨v, hv, fun i ↦ (hAv i).trans_le ?_⟩
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hle i j) (hv j).le
  rwa [isHMatrix_iff, hBcomp] at hBH

/-- In any `H`-splitting `A = M - N`, `M` itself is an `H`-matrix. -/
theorem IsHSplitting.isHMatrix_left {A M N : Matrix ι ι ℝ} (h : IsHSplitting A M N) :
    M.IsHMatrix := by
  rw [isHMatrix_iff]
  refine isNonsingularMMatrix_of_isZMatrix_of_entrywise_le h.isNonsingularMMatrix
    M.comparisonMatrix_isZMatrix fun i j ↦ ?_
  simp only [Matrix.sub_apply]
  linarith [N.entrywiseAbs_isEntrywiseNonneg i j]

/-- Every `H`-splitting is a nonsingular matrix splitting (`Matrix.IsMatrixSplitting`). -/
theorem IsHSplitting.isMatrixSplitting {A M N : Matrix ι ι ℝ} (h : IsHSplitting A M N) :
    A.IsMatrixSplitting M N :=
  isMatrixSplitting_iff.mpr ⟨h.isHMatrix_left.isUnit, h.eq_sub⟩

/-- **Positive diagonal strict diagonal-dominance scaling**: for every nonsingular `M`-matrix `A`,
there exists a positive vector `v > 0` such that `A * diagonal v` is strictly row diagonally
dominant. -/
theorem exists_pos_mul_diagonal_isStrictlyRowDiagDominant_of_isNonsingularMMatrix
    {A : Matrix ι ι ℝ} (hA : A.IsNonsingularMMatrix) :
    ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ (A * diagonal v).IsStrictlyRowDiagDominant :=
  (isHMatrix_iff_exists_pos_mul_diagonal_isStrictlyRowDiagDominant A).mp hA.isHMatrix

end MatrixClasses

/-- **Positive subinvariant Perron-root upper bound**: if `A` is entrywise nonnegative and admits
a strictly positive vector `u > 0` satisfying `A *ᵥ u ≤ α • u` for `0 ≤ α`, then
`perronRoot A ≤ α`. -/
theorem perronRoot_le_of_exists_pos_mulVec_le {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.IsEntrywiseNonneg) {α : ℝ} (hα : 0 ≤ α) {u : ι → ℝ} (hu : ∀ i, 0 < u i)
    (hAu : ∀ i, (A *ᵥ u) i ≤ α * u i) : perronRoot A ≤ α := by
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [perronRoot_eq_zero_of_isEmpty]; exact hα
  · refine (perronRoot_le_collatzQuotient hA hu).trans ?_
    rw [collatzQuotient_def, Finset.sup'_le_iff]
    intro i _
    exact (div_le_iff₀ (hu i)).mpr (hAu i)

/-- **Perron-root matrix power convergence**: if an entrywise nonnegative real square matrix `L`
satisfies `perronRoot L < 1`, then `L ^ k → 0` as `k → ∞`. -/
theorem tendsto_pow_atTop_nhds_zero_of_perronRoot_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Matrix ι ι ℝ} (_hL : L.IsEntrywiseNonneg) (hρ : perronRoot L < 1) :
    Tendsto (fun k : ℕ ↦ L ^ k) atTop (nhds 0) :=
  (hasSum_pow_inv_one_sub_of_perronRoot_lt_one hρ).summable.tendsto_atTop_zero

section LinftyBound

open scoped Matrix.Norms.Operator

/-- **Strictly diagonally dominant `ℓ_∞` inverse-product bound**: for any strictly row diagonally
dominant matrix `A : Matrix ι ι ℝ` on a nonempty finite index type and any `E : Matrix ι ι ℝ`,
`‖A⁻¹ * E‖ ≤ max_i ((|E| *ᵥ 1) i / (⟨A⟩ *ᵥ 1) i)` in the induced `ℓ_∞` operator norm. -/
theorem linfty_opNorm_inv_mul_le_of_isStrictlyRowDiagDominant {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsStrictlyRowDiagDominant)
    (E : Matrix ι ι ℝ) :
    ‖A⁻¹ * E‖ ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun i : ι ↦
        (E.entrywiseAbs *ᵥ fun _ ↦ (1 : ℝ)) i / (A.comparisonMatrix *ᵥ fun _ ↦ (1 : ℝ)) i) := by
  have hH : A.IsHMatrix := hA.isHMatrix
  have hm_pos : ∀ i : ι, 0 < (A.comparisonMatrix *ᵥ fun _ ↦ (1 : ℝ)) i :=
    isStrictlyRowDiagDominant_iff_comparisonMatrix_mulVec_pos.mp hA
  set c : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun i : ι ↦
      (E.entrywiseAbs *ᵥ fun _ ↦ (1 : ℝ)) i / (A.comparisonMatrix *ᵥ fun _ ↦ (1 : ℝ)) i)
  have hE_le : ∀ k : ι, (E.entrywiseAbs *ᵥ fun _ ↦ (1 : ℝ)) k ≤
      c * (A.comparisonMatrix *ᵥ fun _ ↦ (1 : ℝ)) k := fun k ↦
    (div_le_iff₀ (hm_pos k)).mp
      (Finset.le_sup' (f := fun i : ι ↦
        (E.entrywiseAbs *ᵥ fun _ ↦ (1 : ℝ)) i / (A.comparisonMatrix *ᵥ fun _ ↦ (1 : ℝ)) i)
        (Finset.mem_univ k))
  obtain ⟨huM, hinvM⟩ := ((isHMatrix_tfae A).out 1 4).mp hH
  have hdetM : IsUnit A.comparisonMatrix.det := (A.comparisonMatrix.isUnit_iff_isUnit_det).mp huM
  have hrow_le : ∀ i : ι, (∑ j : ι, ‖(A⁻¹ * E) i j‖) ≤ c := fun i ↦ by
    calc
      ∑ j : ι, ‖(A⁻¹ * E) i j‖
          = ((A⁻¹ * E).entrywiseAbs *ᵥ fun _ ↦ (1 : ℝ)) i := by
              simp [mulVec, dotProduct, entrywiseAbs_apply]
      _ ≤ ((A⁻¹.entrywiseAbs * E.entrywiseAbs) *ᵥ fun _ ↦ (1 : ℝ)) i := by
              simp only [mulVec, dotProduct, mul_one]
              exact Finset.sum_le_sum fun j _ ↦ entrywiseAbs_mul_le A⁻¹ E i j
      _ ≤ ((A.comparisonMatrix⁻¹ * E.entrywiseAbs) *ᵥ fun _ ↦ (1 : ℝ)) i := by
              simp only [mulVec, dotProduct, mul_one, Matrix.mul_apply]
              refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
              exact mul_le_mul_of_nonneg_right (hH.entrywiseAbs_inv_le i k)
                (E.entrywiseAbs_isEntrywiseNonneg k j)
      _ = (A.comparisonMatrix⁻¹ *ᵥ (E.entrywiseAbs *ᵥ fun _ ↦ (1 : ℝ))) i := by
              rw [Matrix.mulVec_mulVec]
      _ ≤ (A.comparisonMatrix⁻¹ *ᵥ (fun k ↦ c * (A.comparisonMatrix *ᵥ fun _ ↦ (1 : ℝ)) k)) i :=
              Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hE_le k) (hinvM i k)
      _ = c := by
              have hid : A.comparisonMatrix⁻¹ *ᵥ (A.comparisonMatrix *ᵥ fun _ ↦ (1 : ℝ)) =
                  fun _ ↦ (1 : ℝ) := by
                rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetM, Matrix.one_mulVec]
              have hsmul : (fun k ↦ c * (A.comparisonMatrix *ᵥ fun _ ↦ (1 : ℝ)) k) =
                  c • (A.comparisonMatrix *ᵥ fun _ ↦ (1 : ℝ)) := rfl
              rw [hsmul, mulVec_smul, hid, Pi.smul_apply, smul_eq_mul, mul_one]
  rw [linfty_opNorm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty]
  refine (Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty
    NNReal.toReal fun _ _ ↦ rfl).trans_le ?_
  rw [Finset.sup'_le_iff]
  intro i _
  simpa [NNReal.coe_sum] using hrow_le i

end LinftyBound

/-! ### Repaired Hong–Li implicit modulus fixed-point equivalence -/

section HongLi

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Hong–Li implicit modulus fixed-point reformulation (forward direction, repaired)**:
if `A = M - N`, `ω > 0`, `γ > 0`, `g : (ι → ℝ) ≃ (ι → ℝ)` satisfies `∀ v, g v = v - ζ v`, and
`z` solves `ICP(q, A, ζ)`, then `x := (γ / 2) • (z - ζ z - (diagonal ω)⁻¹ *ᵥ (A *ᵥ z + q))`
satisfies `z - ζ z = γ⁻¹ • (vecAbs x + x)`,
`A *ᵥ z + q = γ⁻¹ • (diagonal ω *ᵥ (vecAbs x - x))`, and the implicit fixed-point equation
`(diagonal ω + M) *ᵥ x = N *ᵥ x + (diagonal ω - A) *ᵥ vecAbs x - γ • q -
  γ • (A *ᵥ ζ (g.symm (γ⁻¹ • (vecAbs x + x))))`. -/
theorem hongLi_fixedPoint_of_isICPSolution {A M N : Matrix ι ι ℝ} (hsplit : A = M - N)
    {ω q : ι → ℝ} (hω : ∀ i, 0 < ω i) {γ : ℝ} (hγ : 0 < γ) {ζ : (ι → ℝ) → (ι → ℝ)}
    (g : (ι → ℝ) ≃ (ι → ℝ)) (hg : ∀ v, g v = v - ζ v) {z : ι → ℝ}
    (hz : IsICPSolution A q ζ z) :
    let x : ι → ℝ := (γ / 2) • (z - ζ z - (diagonal ω)⁻¹ *ᵥ (A *ᵥ z + q))
    z - ζ z = γ⁻¹ • (vecAbs x + x) ∧
      A *ᵥ z + q = γ⁻¹ • (diagonal ω *ᵥ (vecAbs x - x)) ∧
      (diagonal ω + M) *ᵥ x =
        N *ᵥ x + (diagonal ω - A) *ᵥ vecAbs x - γ • q -
          γ • (A *ᵥ ζ (g.symm (γ⁻¹ • (vecAbs x + x)))) := by
  intro x
  have hinv : (diagonal ω)⁻¹ = diagonal fun i ↦ (ω i)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simp [(hω i).ne']
    · simp [hij]
  have hx_apply : ∀ i, x i =
      (γ / 2) * (z - ζ z) i - (γ / 2) * ((ω i)⁻¹ * (A *ᵥ z + q) i) := fun i ↦ by
    simp only [x, hinv, Pi.smul_apply, Pi.sub_apply, mulVec_diagonal, smul_eq_mul]
    ring
  have habs_apply : ∀ i, vecAbs x i =
      (γ / 2) * (z - ζ z) i + (γ / 2) * ((ω i)⁻¹ * (A *ᵥ z + q) i) := fun i ↦ by
    rw [vecAbs_apply, hx_apply i]
    refine abs_sub_eq_add_of_nonneg_of_mul_eq_zero
      (mul_nonneg (by positivity) (hz.sub_nonneg i))
      (mul_nonneg (by positivity) (mul_nonneg (inv_nonneg.mpr (hω i).le) (hz.add_nonneg i))) ?_
    have hmul := hz.mul_eq_zero i
    calc
      ((γ / 2) * (z - ζ z) i) * ((γ / 2) * ((ω i)⁻¹ * (A *ᵥ z + q) i))
          = ((γ / 2) ^ 2 * (ω i)⁻¹) * ((z - ζ z) i * (A *ᵥ z + q) i) := by ring
      _ = 0 := by rw [hmul, mul_zero]
  have hu : z - ζ z = γ⁻¹ • (vecAbs x + x) := by
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, habs_apply i, hx_apply i]
    field_simp [hγ.ne']
    ring
  have hw : A *ᵥ z + q = γ⁻¹ • (diagonal ω *ᵥ (vecAbs x - x)) := by
    ext i
    have hωi : ω i ≠ 0 := (hω i).ne'
    simp only [Pi.smul_apply, mulVec_diagonal, Pi.sub_apply, smul_eq_mul, habs_apply i, hx_apply i]
    field_simp [hγ.ne', hωi]
    ring
  have hgsymm : g.symm (γ⁻¹ • (vecAbs x + x)) = z := by
    rw [← hu, ← hg z, g.symm_apply_apply]
  refine ⟨hu, hw, ?_⟩
  rw [hgsymm]
  have hz_eq : z = ζ z + γ⁻¹ • (vecAbs x + x) := by
    ext i
    have hi := congrFun hu i
    simp only [Pi.sub_apply] at hi
    simp only [Pi.add_apply]
    linarith
  have hAz : A *ᵥ z = A *ᵥ ζ z + γ⁻¹ • (A *ᵥ (vecAbs x + x)) := by
    conv_lhs => rw [hz_eq]
    rw [mulVec_add, mulVec_smul]
  ext i
  have hwi := congrFun hw i
  have hAzi := congrFun hAz i
  have hMNi : (M *ᵥ x) i - (N *ᵥ x) i = (A *ᵥ x) i := by
    rw [hsplit, sub_mulVec, Pi.sub_apply]
  simp only [add_mulVec, sub_mulVec, mulVec_add, mulVec_sub, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul] at hwi hAzi ⊢
  rw [hAzi] at hwi
  have hwi' : γ * (A *ᵥ ζ z) i + (A *ᵥ vecAbs x) i + (A *ᵥ x) i + γ * q i =
      (diagonal ω *ᵥ vecAbs x) i - (diagonal ω *ᵥ x) i := by
    have h1 := congrArg (γ * ·) hwi
    field_simp [hγ.ne'] at h1
    linarith
  linarith [hMNi, hwi']

/-- **Hong–Li implicit modulus fixed-point reformulation (converse direction)**:
if `A = M - N`, `ω > 0`, `γ > 0`, `g : (ι → ℝ) ≃ (ι → ℝ)` satisfies `∀ v, g v = v - ζ v`, and
`x : ι → ℝ` satisfies
`(diagonal ω + M) *ᵥ x = N *ᵥ x + (diagonal ω - A) *ᵥ vecAbs x - γ • q -
  γ • (A *ᵥ ζ (g.symm (γ⁻¹ • (vecAbs x + x))))`,
then `z := g.symm (γ⁻¹ • (vecAbs x + x))` satisfies `z - ζ z = γ⁻¹ • (vecAbs x + x)`,
`A *ᵥ z + q = γ⁻¹ • (diagonal ω *ᵥ (vecAbs x - x))`, and `IsICPSolution A q ζ z`. -/
theorem isICPSolution_of_hongLi_fixedPoint {A M N : Matrix ι ι ℝ} (hsplit : A = M - N)
    {ω q : ι → ℝ} (hω : ∀ i, 0 < ω i) {γ : ℝ} (hγ : 0 < γ) {ζ : (ι → ℝ) → (ι → ℝ)}
    (g : (ι → ℝ) ≃ (ι → ℝ)) (hg : ∀ v, g v = v - ζ v) {x : ι → ℝ}
    (hfp : (diagonal ω + M) *ᵥ x =
      N *ᵥ x + (diagonal ω - A) *ᵥ vecAbs x - γ • q -
        γ • (A *ᵥ ζ (g.symm (γ⁻¹ • (vecAbs x + x))))) :
    let z : ι → ℝ := g.symm (γ⁻¹ • (vecAbs x + x))
    z - ζ z = γ⁻¹ • (vecAbs x + x) ∧
      A *ᵥ z + q = γ⁻¹ • (diagonal ω *ᵥ (vecAbs x - x)) ∧
      IsICPSolution A q ζ z := by
  intro z
  have hu : z - ζ z = γ⁻¹ • (vecAbs x + x) := by
    rw [← hg z]; exact g.apply_symm_apply _
  have hz_eq : z = ζ z + γ⁻¹ • (vecAbs x + x) := by
    ext i
    have hi := congrFun hu i
    simp only [Pi.sub_apply] at hi
    simp only [Pi.add_apply]
    linarith
  have hAz : A *ᵥ z = A *ᵥ ζ z + γ⁻¹ • (A *ᵥ (vecAbs x + x)) := by
    conv_lhs => rw [hz_eq]
    rw [mulVec_add, mulVec_smul]
  have hw : A *ᵥ z + q = γ⁻¹ • (diagonal ω *ᵥ (vecAbs x - x)) := by
    ext i
    have hfpi := congrFun hfp i
    have hAzi := congrFun hAz i
    have hMNi : (M *ᵥ x) i - (N *ᵥ x) i = (A *ᵥ x) i := by
      rw [hsplit, sub_mulVec, Pi.sub_apply]
    change (A *ᵥ z + q) i = _ at *
    simp only [add_mulVec, sub_mulVec, mulVec_add, mulVec_sub, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul] at hfpi hAzi ⊢
    have hsum : γ * ((A *ᵥ z) i + q i) =
        (diagonal ω *ᵥ vecAbs x) i - (diagonal ω *ᵥ x) i := by
      have h1 : γ * (A *ᵥ z) i = γ * (A *ᵥ ζ z) i + ((A *ᵥ vecAbs x) i + (A *ᵥ x) i) := by
        have := congrArg (γ * ·) hAzi
        field_simp [hγ.ne'] at this
        linarith
      linarith [hfpi, hMNi, h1]
    exact (eq_inv_mul_iff_mul_eq₀ hγ.ne').mpr hsum
  refine ⟨hu, hw, isICPSolution_iff_mul_eq_zero.mpr ⟨?_, ?_, ?_⟩⟩
  · intro i
    rw [hw]
    simp only [Pi.smul_apply, mulVec_diagonal, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hγ.le)
      (mul_nonneg (hω i).le (vecAbs_sub_self_nonneg x i))
  · intro i
    rw [hu]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hγ.le) (vecAbs_add_self_nonneg x i)
  · intro i
    rw [hu, hw]
    simp only [Pi.smul_apply, mulVec_diagonal, smul_eq_mul]
    calc
      (γ⁻¹ * (vecAbs x + x) i) * (γ⁻¹ * (ω i * (vecAbs x - x) i))
          = (γ⁻¹ * γ⁻¹ * ω i) * ((vecAbs x + x) i * (vecAbs x - x) i) := by ring
      _ = 0 := by rw [vecAbs_add_self_mul_vecAbs_sub_self, mul_zero]

end HongLi

end Papers.arxiv_2306_03563
