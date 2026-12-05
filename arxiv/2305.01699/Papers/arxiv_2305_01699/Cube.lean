module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Len Bos, "On the Growth of Lebesgue
   Constants for Degree One Fekete Points in terms of the Dimension", arXiv:2305.01699,
   https://arxiv.org/abs/2305.01699. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.Hadamard
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Papers.arxiv_2305_01699.Basic

import Mathlib.Algebra.Order.Star.Int
import Mathlib.Analysis.Normed.Field.Instances

/-!
# Degree-One Fekete Points and Lebesgue Constants on the Unit Cube via Hadamard Matrices

This module formalizes Section 3 (*"The Case of `K = [-1, 1]^d` a Cube"*) of Len Bos,
*"On the Growth of Lebesgue Constants for Degree One Fekete Points in terms of the Dimension"*
(`arXiv:2305.01699`, `Degree1.tex:432-539`):

## Main declarations

* `unitCube` and `unitCube_norm_sq_le`: the `d`-dimensional unit cube `[-1, 1]^d` in
  `EuclideanSpace ℝ (Fin d)` and the Euclidean norm bound `‖x‖ ^ 2 ≤ d`.
* `realOfIntMatrix` and `isNormalizedHadamard_kronecker`: casting integer Hadamard matrices to
  real Hadamard matrices and closure of normalized integer Hadamard matrices under Kronecker
  products.
* `hadamardCubePoints`: the `d + 1` vertices of `[-1, 1]^d` obtained by deleting the first
  column of a normalized Hadamard matrix `H` of order `d + 1`.
* `vdmMatrix_hadamardCubePoints`, `lagrangePoly_hadamardCubePoints`, and
  `sum_sq_lagrangePoly_hadamardCubePoints`: exact Vandermonde, Lagrange polynomial, and
  sum-of-squares identities for `hadamardCubePoints H`.
* `isFejerSet_unitCube_hadamardCubePoints`, `isFeketeSet_unitCube_hadamardCubePoints`, and
  `lebesgueConstant_unitCube_hadamardCubePoints_le_sqrt`: Hadamard cube points form a Fejér
  (hence Fekete) set in `[-1, 1]^d` with `Λ_1(X; [-1, 1]^d) ≤ √(d + 1)`.
* `lebesgueConstant_unitCube_hadamardFour`: the explicit `d = 3` regular simplex example from
  `H_4` with `Λ_1(X_3; [-1, 1]^3) = 2`.
* `circumball`, `isFejerSet_circumball_hadamardCubePoints`, and
  `isFeketeSet_circumball_hadamardCubePoints`: Hadamard cube points also form a Fejér and Fekete
  set for the circumball `B_d = {x : ‖x‖ ≤ √d}`.
* `lebesgueConstant_unitCube_kronecker_eq_sqrt` and
  `exists_hadamardCubePoints_lebesgueConstant_eq_sqrt`: sharpness `Λ_1(X; [-1, 1]^d) = √(d + 1)`
  when `d + 1 = m ^ 2` and `H_{d+1} = H_m ⊗ H_m`.

## Source correspondence

`Degree1.tex`:
* `unitCube`, `hadamardCubePoints`, `vdmMatrix_hadamardCubePoints`,
  `lagrangePoly_hadamardCubePoints`, `sum_sq_lagrangePoly_hadamardCubePoints`,
  `isFejerSet_unitCube_hadamardCubePoints`, `isFeketeSet_unitCube_hadamardCubePoints`:
  Section 3 (`Degree1.tex:432-448, 471-488`).
* `hadamardCubePoints_hadamardFour_*` and `lebesgueConstant_unitCube_hadamardFour`:
  Example for `d = 3` (`Degree1.tex:450-463`).
* `circumball`, `isFejerSet_circumball_hadamardCubePoints`,
  `isFeketeSet_circumball_hadamardCubePoints`: Remark on `B_d` (`Degree1.tex:489`).
* `lebesgueConstant_unitCube_kronecker_eq_sqrt`: Proposition (`Degree1.tex:497-538`).
-/

public section

namespace Papers.arxiv_2305_01699

open Finset Matrix
open scoped BigOperators InnerProductSpace Kronecker

section UnitCube

/-- The `d`-dimensional unit cube `[-1, 1]^d` in `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc (-1 : ℝ) 1}

/-- Definitional unfolding of `unitCube`. -/
theorem unitCube_def (d : ℕ) :
    unitCube d = {x | ∀ i : Fin d, x i ∈ Set.Icc (-1 : ℝ) 1} := rfl

/-- Coordinate characterization of membership in `unitCube d`. -/
@[simp]
theorem mem_unitCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCube d ↔ ∀ i : Fin d, x i ∈ Set.Icc (-1 : ℝ) 1 := Iff.rfl

/-- The origin belongs to `unitCube d`. -/
theorem zero_mem_unitCube (d : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ unitCube d := by
  rw [mem_unitCube_iff]
  intro i
  simp

/-- Every point `x ∈ [-1, 1]^d` satisfies `‖x‖ ^ 2 ≤ d`. -/
theorem unitCube_norm_sq_le {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ unitCube d) :
    ‖x‖ ^ 2 ≤ (d : ℝ) := by
  rw [PiLp.norm_sq_eq_of_L2]
  have hcoord : ∀ i : Fin d, ‖x i‖ ^ 2 ≤ 1 := by
    intro i
    have hi := (mem_unitCube_iff.mp hx) i
    rw [Real.norm_eq_abs, sq_abs]
    nlinarith [hi.1, hi.2]
  calc
    ∑ i : Fin d, ‖x i‖ ^ 2 ≤ ∑ _ : Fin d, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (d : ℝ) := by simp

end UnitCube

section HadamardBridge

/-- Entrywise coercion of an integer matrix to a real matrix. -/
@[expose] def realOfIntMatrix {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℤ) :
    Matrix (Fin m) (Fin n) ℝ :=
  H.map (Int.castRingHom ℝ)

/-- Definitional unfolding of `realOfIntMatrix`. -/
theorem realOfIntMatrix_def {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℤ) :
    realOfIntMatrix H = H.map (Int.castRingHom ℝ) := rfl

/-- Entry evaluation of `realOfIntMatrix`. -/
@[simp]
theorem realOfIntMatrix_apply {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℤ) (i : Fin m) (j : Fin n) :
    realOfIntMatrix H i j = (H i j : ℝ) := rfl

/-- Every entry of an integer Hadamard matrix is `1` or `-1`. -/
theorem int_hadamard_entry_eq_one_or_neg_one {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ}
    (hH : H.IsHadamard) (i j : Fin n) :
    H i j = 1 ∨ H i j = -1 := by
  have hu : H i j * star (H i j) = 1 := (Unitary.mem_iff.mp (hH.apply_mem i j)).1
  rw [star_trivial] at hu
  have hfac : (H i j - 1) * (H i j + 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h2)

/-- Every entry of `realOfIntMatrix H` is `1` or `-1` when `H.IsHadamard`. -/
theorem realOfIntMatrix_entry_eq_one_or_neg_one {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ}
    (hH : H.IsHadamard) (i j : Fin n) :
    realOfIntMatrix H i j = 1 ∨ realOfIntMatrix H i j = -1 := by
  rw [realOfIntMatrix_apply]
  rcases int_hadamard_entry_eq_one_or_neg_one hH i j with h | h <;> simp [h]

/-- Every entry of `realOfIntMatrix H` lies in `unitary ℝ` when `H.IsHadamard`. -/
theorem realOfIntMatrix_entry_mem_unitary {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ}
    (hH : H.IsHadamard) (i j : Fin n) :
    realOfIntMatrix H i j ∈ unitary ℝ := by
  rw [Unitary.mem_iff]
  rcases realOfIntMatrix_entry_eq_one_or_neg_one hH i j with h | h <;> rw [h] <;> norm_num

/-- Row orthogonality `realOfIntMatrix H * (realOfIntMatrix H)ᴴ = n • 1` for an integer Hadamard
matrix `H`. -/
theorem realOfIntMatrix_mul_conjTranspose {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ}
    (hH : H.IsHadamard) :
    realOfIntMatrix H * (realOfIntMatrix H)ᴴ = (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  have hZ := congrFun (congrFun hH.mul_conjTranspose i) j
  have hR := congrArg (Int.cast : ℤ → ℝ) hZ
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hR

/-- Column orthogonality `(realOfIntMatrix H)ᴴ * realOfIntMatrix H = n • 1` for an integer
Hadamard matrix `H`. -/
theorem realOfIntMatrix_conjTranspose_mul {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ}
    (hH : H.IsHadamard) :
    (realOfIntMatrix H)ᴴ * realOfIntMatrix H = (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  have hZ := congrFun (congrFun hH.conjTranspose_mul i) j
  have hR := congrArg (Int.cast : ℤ → ℝ) hZ
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hR

/-- Casting an integer Hadamard matrix to `ℝ` yields a real Hadamard matrix. -/
theorem isHadamard_realOfIntMatrix {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ} (hH : H.IsHadamard) :
    (realOfIntMatrix H).IsHadamard where
  apply_mem := realOfIntMatrix_entry_mem_unitary hH
  mul_conjTranspose := by
    simpa [Fintype.card_fin] using realOfIntMatrix_mul_conjTranspose hH
  conjTranspose_mul := by
    simpa [Fintype.card_fin] using realOfIntMatrix_conjTranspose_mul hH

/-- The `0`-th row of `realOfIntMatrix H` is identically `1` when `H.IsNormalizedHadamard`. -/
theorem realOfIntMatrix_row_zero {d : ℕ} {H : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ}
    (hH : H.IsNormalizedHadamard) (j : Fin (d + 1)) :
    realOfIntMatrix H 0 j = 1 := by
  rw [realOfIntMatrix_apply, hH.row_zero j rfl, Int.cast_one]

/-- The `0`-th column of `realOfIntMatrix H` is identically `1` when `H.IsNormalizedHadamard`. -/
theorem realOfIntMatrix_col_zero {d : ℕ} {H : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ}
    (hH : H.IsNormalizedHadamard) (i : Fin (d + 1)) :
    realOfIntMatrix H i 0 = 1 := by
  rw [realOfIntMatrix_apply, hH.col_zero i rfl, Int.cast_one]

/-- Row orthogonality of `realOfIntMatrix H` at order `d + 1`. -/
theorem realOfIntMatrix_mul_conjTranspose_succ {d : ℕ} {H : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ}
    (hH : H.IsNormalizedHadamard) :
    realOfIntMatrix H * (realOfIntMatrix H)ᴴ =
      ((d + 1 : ℕ) : ℝ) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :=
  realOfIntMatrix_mul_conjTranspose hH.isHadamard

/-- The Kronecker product of two normalized integer Hadamard matrices, reindexed to
`Fin (m * n)`, is a normalized integer Hadamard matrix. -/
theorem isNormalizedHadamard_kronecker {m n : ℕ}
    {H₁ : Matrix (Fin m) (Fin m) ℤ} {H₂ : Matrix (Fin n) (Fin n) ℤ}
    (h₁ : H₁.IsNormalizedHadamard) (h₂ : H₂.IsNormalizedHadamard) :
    (Matrix.reindex finProdFinEquiv finProdFinEquiv (H₁ ⊗ₖ H₂)).IsNormalizedHadamard := by
  rw [Matrix.isNormalizedHadamard_iff]
  refine ⟨(h₁.isHadamard.kronecker h₂.isHadamard).reindex finProdFinEquiv finProdFinEquiv, ?_, ?_⟩
  · intro i j hi
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    have hi1 : (finProdFinEquiv.symm i).1.val = 0 := by
      simp [finProdFinEquiv_symm_apply, hi]
    have hi2 : (finProdFinEquiv.symm i).2.val = 0 := by
      simp [finProdFinEquiv_symm_apply, hi]
    rw [h₁.row_zero _ hi1, h₂.row_zero _ hi2, mul_one]
  · intro i j hj
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    have hj1 : (finProdFinEquiv.symm j).1.val = 0 := by
      simp [finProdFinEquiv_symm_apply, hj]
    have hj2 : (finProdFinEquiv.symm j).2.val = 0 := by
      simp [finProdFinEquiv_symm_apply, hj]
    rw [h₁.col_zero _ hj1, h₂.col_zero _ hj2, mul_one]

/-- Reindexing a normalized Hadamard matrix along `finCongr hk` preserves normalization. -/
theorem isNormalizedHadamard_finCongr {m k : ℕ} (hk : m = k)
    {H : Matrix (Fin m) (Fin m) ℤ} (hH : H.IsNormalizedHadamard) :
    (Matrix.reindex (finCongr hk) (finCongr hk) H).IsNormalizedHadamard := by
  rw [Matrix.isNormalizedHadamard_iff]
  refine ⟨hH.isHadamard.reindex (finCongr hk) (finCongr hk), ?_, ?_⟩
  · intro i j hi
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    exact hH.row_zero _ hi
  · intro i j hj
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    exact hH.col_zero _ hj

end HadamardBridge

section HadamardCubePoints

/-- The `d + 1` Hadamard points in `ℝ^d` obtained by deleting the first column of a Hadamard
matrix `H` of order `d + 1` (`Degree1.tex:445-448`). -/
@[expose] def hadamardCubePoints {d : ℕ} (H : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) :
    Fin (d + 1) → EuclideanSpace ℝ (Fin d) :=
  fun i ↦ WithLp.toLp 2 fun j : Fin d ↦ (H i j.succ : ℝ)

/-- Definitional unfolding of `hadamardCubePoints`. -/
theorem hadamardCubePoints_def {d : ℕ} (H : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) :
    hadamardCubePoints H = fun i ↦ WithLp.toLp 2 fun j : Fin d ↦ (H i j.succ : ℝ) := rfl

/-- Coordinate evaluation of `hadamardCubePoints H`. -/
@[simp]
theorem hadamardCubePoints_apply {d : ℕ} (H : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ)
    (i : Fin (d + 1)) (j : Fin d) :
    hadamardCubePoints H i j = (H i j.succ : ℝ) := rfl

/-- Every Hadamard cube point is a vertex of `[-1, 1]^d`, hence belongs to `unitCube d`. -/
theorem hadamardCubePoints_mem_unitCube {d : ℕ}
    {H : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ} (hH : H.IsHadamard) (i : Fin (d + 1)) :
    hadamardCubePoints H i ∈ unitCube d := by
  rw [mem_unitCube_iff]
  intro j
  rw [hadamardCubePoints_apply]
  rcases int_hadamard_entry_eq_one_or_neg_one hH i j.succ with h | h <;> simp [h]

/-- For a normalized Hadamard matrix `H` of order `d + 1`, the degree-one Vandermonde matrix of
`hadamardCubePoints H` equals `realOfIntMatrix H` (`V_d = H_{d+1}`, `Degree1.tex:445`). -/
theorem vdmMatrix_hadamardCubePoints {d : ℕ}
    {H : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ} (hH : H.IsNormalizedHadamard) :
    vdmMatrix (hadamardCubePoints H) = realOfIntMatrix H := by
  ext i j
  rw [vdmMatrix_apply]
  refine Fin.cases ?_ ?_ j
  · rw [augVec_zero, realOfIntMatrix_col_zero hH i]
  · intro k
    rw [augVec_succ, hadamardCubePoints_apply, realOfIntMatrix_apply]

/-- Row orthogonality `V(X) * V(X)ᴴ = (d + 1) • 1` for `X = hadamardCubePoints H`. -/
theorem vdmMatrix_hadamardCubePoints_mul_conjTranspose {d : ℕ}
    {H : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ} (hH : H.IsNormalizedHadamard) :
    vdmMatrix (hadamardCubePoints H) * (vdmMatrix (hadamardCubePoints H))ᴴ =
      ((d + 1 : ℕ) : ℝ) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) := by
  rw [vdmMatrix_hadamardCubePoints hH]
  exact realOfIntMatrix_mul_conjTranspose_succ hH

/-- Explicit formula for the fundamental Lagrange polynomials of `hadamardCubePoints H`
(`Degree1.tex:472-473`). -/
theorem lagrangePoly_hadamardCubePoints {d : ℕ}
    {H : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ} (hH : H.IsNormalizedHadamard)
    (i : Fin (d + 1)) (x : EuclideanSpace ℝ (Fin d)) :
    lagrangePoly (hadamardCubePoints H) i x =
      ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) * ∑ k : Fin (d + 1), augVec x k * (H i k : ℝ) := by
  rw [lagrangePoly_of_mul_conjTranspose (vdmMatrix_hadamardCubePoints_mul_conjTranspose hH) i x,
    vdmMatrix_hadamardCubePoints hH, one_div]
  simp only [star_trivial, realOfIntMatrix_apply]

/-- Exact sum-of-squares identity `∑ i, ℓ_i(x)^2 = (1 + ‖x‖^2) / (d + 1)` for
`hadamardCubePoints H` (`Degree1.tex:475-484`). -/
theorem sum_sq_lagrangePoly_hadamardCubePoints {d : ℕ}
    {H : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ} (hH : H.IsNormalizedHadamard)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin (d + 1), (lagrangePoly (hadamardCubePoints H) i x) ^ 2 =
      (1 + ‖x‖ ^ 2) / ((d + 1 : ℕ) : ℝ) := by
  have h := sum_sq_norm_lagrangePoly_of_mul_conjTranspose
    (vdmMatrix_hadamardCubePoints_mul_conjTranspose hH) x
  simpa only [Real.norm_eq_abs, sq_abs] using h

/-- For any normalized Hadamard matrix `H` of order `d + 1`, `hadamardCubePoints H` is a
degree-one Fejér set for `unitCube d` (`Degree1.tex:487`). -/
theorem isFejerSet_unitCube_hadamardCubePoints {d : ℕ}
    {H : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ} (hH : H.IsNormalizedHadamard) :
    IsFejerSet (unitCube d) (hadamardCubePoints H) := by
  rw [isFejerSet_iff_forall_sum_sq_le_one]
  refine ⟨fun i ↦ hadamardCubePoints_mem_unitCube hH.isHadamard i, ?_, ?_⟩
  · rw [vdmDet_def, vdmMatrix_hadamardCubePoints hH]
    exact (isHadamard_realOfIntMatrix hH.isHadamard).det_ne_zero (Nat.cast_ne_zero.mpr (by simp))
  · intro x hx
    simp only [Real.norm_eq_abs, sq_abs, sum_sq_lagrangePoly_hadamardCubePoints hH x]
    have hd_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos d)
    rw [div_le_one hd_pos]
    have hnorm := unitCube_norm_sq_le hx
    push_cast
    linarith

/-- For any normalized Hadamard matrix `H` of order `d + 1`, `hadamardCubePoints H` is a
degree-one Fekete set for `unitCube d` (`Degree1.tex:448, 487`). -/
theorem isFeketeSet_unitCube_hadamardCubePoints {d : ℕ}
    {H : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ} (hH : H.IsNormalizedHadamard) :
    IsFeketeSet (unitCube d) (hadamardCubePoints H) :=
  (isFejerSet_unitCube_hadamardCubePoints hH).isFeketeSet

/-- Uniform upper bound `Λ_1(X; [-1, 1]^d) ≤ √(d + 1)` for `X = hadamardCubePoints H`
(`Degree1.tex:491-492`). -/
theorem lebesgueConstant_unitCube_hadamardCubePoints_le_sqrt {d : ℕ}
    {H : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ} (hH : H.IsNormalizedHadamard) :
    lebesgueConstant (unitCube d) (hadamardCubePoints H) ≤ Real.sqrt ((d + 1 : ℕ) : ℝ) :=
  (isFejerSet_unitCube_hadamardCubePoints hH).lebesgueConstant_le_sqrt

end HadamardCubePoints

section DimensionThreeExample

private theorem hadamardFour_entries :
    (Matrix.hadamardFour 0 0 = 1 ∧ Matrix.hadamardFour 0 1 = 1 ∧
      Matrix.hadamardFour 0 2 = 1 ∧ Matrix.hadamardFour 0 3 = 1) ∧
    (Matrix.hadamardFour 1 0 = 1 ∧ Matrix.hadamardFour 1 1 = -1 ∧
      Matrix.hadamardFour 1 2 = 1 ∧ Matrix.hadamardFour 1 3 = -1) ∧
    (Matrix.hadamardFour 2 0 = 1 ∧ Matrix.hadamardFour 2 1 = 1 ∧
      Matrix.hadamardFour 2 2 = -1 ∧ Matrix.hadamardFour 2 3 = -1) ∧
    (Matrix.hadamardFour 3 0 = 1 ∧ Matrix.hadamardFour 3 1 = -1 ∧
      Matrix.hadamardFour 3 2 = -1 ∧ Matrix.hadamardFour 3 3 = 1) := by
  decide

/-- Row `0` of `hadamardCubePoints Matrix.hadamardFour` is `(1, 1, 1)` (`Degree1.tex:459`). -/
theorem hadamardCubePoints_hadamardFour_zero :
    hadamardCubePoints Matrix.hadamardFour 0 = WithLp.toLp 2 ![(1 : ℝ), 1, 1] := by
  ext j
  fin_cases j <;> simp [hadamardCubePoints_apply, hadamardFour_entries]

/-- Row `1` of `hadamardCubePoints Matrix.hadamardFour` is `(-1, 1, -1)` (`Degree1.tex:460`). -/
theorem hadamardCubePoints_hadamardFour_one :
    hadamardCubePoints Matrix.hadamardFour 1 = WithLp.toLp 2 ![(-1 : ℝ), 1, -1] := by
  ext j
  fin_cases j <;> simp [hadamardCubePoints_apply, hadamardFour_entries]

/-- Row `2` of `hadamardCubePoints Matrix.hadamardFour` is `(1, -1, -1)` (`Degree1.tex:461`). -/
theorem hadamardCubePoints_hadamardFour_two :
    hadamardCubePoints Matrix.hadamardFour 2 = WithLp.toLp 2 ![(1 : ℝ), -1, -1] := by
  ext j
  fin_cases j <;> simp [hadamardCubePoints_apply, hadamardFour_entries]

/-- Row `3` of `hadamardCubePoints Matrix.hadamardFour` is `(-1, -1, 1)` (`Degree1.tex:462`). -/
theorem hadamardCubePoints_hadamardFour_three :
    hadamardCubePoints Matrix.hadamardFour 3 = WithLp.toLp 2 ![(-1 : ℝ), -1, 1] := by
  ext j
  fin_cases j <;> simp [hadamardCubePoints_apply, hadamardFour_entries]

/-- The four Hadamard vertices in `[-1, 1]^3` form a Fejér set. -/
theorem isFejerSet_unitCube_hadamardFour :
    IsFejerSet (unitCube 3) (hadamardCubePoints Matrix.hadamardFour) :=
  isFejerSet_unitCube_hadamardCubePoints Matrix.isNormalizedHadamard_hadamardFour

/-- The four Hadamard vertices in `[-1, 1]^3` form a Fekete set (`Degree1.tex:458-463`). -/
theorem isFeketeSet_unitCube_hadamardFour :
    IsFeketeSet (unitCube 3) (hadamardCubePoints Matrix.hadamardFour) :=
  isFeketeSet_unitCube_hadamardCubePoints Matrix.isNormalizedHadamard_hadamardFour

/-- The Lebesgue constant of the four Hadamard Fekete points on `[-1, 1]^3` equals `2`. -/
theorem lebesgueConstant_unitCube_hadamardFour :
    lebesgueConstant (unitCube 3) (hadamardCubePoints Matrix.hadamardFour) = 2 := by
  have hnorm := Matrix.isNormalizedHadamard_hadamardFour
  have hsqrt : Real.sqrt ((3 + 1 : ℕ) : ℝ) = 2 := by
    rw [show ((3 + 1 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hle : lebesgueConstant (unitCube 3) (hadamardCubePoints Matrix.hadamardFour) ≤ 2 :=
    hsqrt ▸ lebesgueConstant_unitCube_hadamardCubePoints_le_sqrt hnorm
  let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(1 : ℝ), 1, -1]
  have hx₀ : x₀ ∈ unitCube 3 := by
    rw [mem_unitCube_iff]
    intro j
    fin_cases j <;> simp [x₀]
  have hbdd :
      BddAbove (lebesgueFunction (hadamardCubePoints Matrix.hadamardFour) '' unitCube 3) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [lebesgueFunction_def]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖lagrangePoly (hadamardCubePoints Matrix.hadamardFour) i y‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    have hsq :
        ∑ i : Fin 4, ‖lagrangePoly (hadamardCubePoints Matrix.hadamardFour) i y‖ ^ 2 ≤ 1 := by
      simp only [Real.norm_eq_abs, sq_abs, sum_sq_lagrangePoly_hadamardCubePoints hnorm y]
      have hyn := unitCube_norm_sq_le hy
      norm_num at hyn ⊢
      linarith
    have h4 : (∑ i : Fin 4, ‖lagrangePoly (hadamardCubePoints Matrix.hadamardFour) i y‖) ^ 2 ≤
        ((3 + 1 : ℕ) : ℝ) :=
      hcs.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hsq)
    exact hsqrt ▸ Real.le_sqrt_of_sq_le h4
  have haug_x₀ : augVec x₀ 1 = 1 ∧ augVec x₀ 2 = 1 ∧ augVec x₀ 3 = -1 :=
    ⟨by simpa [x₀] using augVec_succ x₀ 0, by simpa [x₀] using augVec_succ x₀ 1,
      by simpa [x₀] using augVec_succ x₀ 2⟩
  have hsum4 : ∀ f : Fin 4 → ℝ, (∑ k : Fin 4, f k) = f 0 + f 1 + f 2 + f 3 := Fin.sum_univ_four
  have hval : lebesgueFunction (hadamardCubePoints Matrix.hadamardFour) x₀ = 2 := by
    rw [lebesgueFunction_def, hsum4]
    simp only [lagrangePoly_hadamardCubePoints hnorm, hsum4, augVec_zero, haug_x₀,
      hadamardFour_entries, Int.cast_one, Int.cast_neg, Real.norm_eq_abs]
    norm_num
  exact le_antisymm hle (hval ▸ le_lebesgueConstant_of_mem hbdd hx₀)

end DimensionThreeExample

section Circumball

/-- The Euclidean circumball `B_d = {x ∈ ℝ^d : ‖x‖ ≤ √d}` of `[-1, 1]^d` (`Degree1.tex:489`). -/
@[expose] noncomputable def circumball (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Metric.closedBall 0 (Real.sqrt (d : ℝ))

/-- Definitional unfolding of `circumball`. -/
theorem circumball_def (d : ℕ) :
    circumball d = Metric.closedBall 0 (Real.sqrt (d : ℝ)) := rfl

/-- Norm characterization of membership in `circumball d`. -/
@[simp]
theorem mem_circumball_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ circumball d ↔ ‖x‖ ≤ Real.sqrt (d : ℝ) := by
  rw [circumball_def, Metric.mem_closedBall, dist_zero_right]

/-- The unit cube `[-1, 1]^d` is contained in its circumball `B_d`. -/
theorem unitCube_subset_circumball {d : ℕ} : unitCube d ⊆ circumball d := by
  intro x hx
  rw [mem_circumball_iff]
  exact Real.le_sqrt_of_sq_le (unitCube_norm_sq_le hx)

/-- Every Hadamard cube point belongs to the circumball `B_d`. -/
theorem hadamardCubePoints_mem_circumball {d : ℕ}
    {H : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ} (hH : H.IsHadamard) (i : Fin (d + 1)) :
    hadamardCubePoints H i ∈ circumball d :=
  unitCube_subset_circumball (hadamardCubePoints_mem_unitCube hH i)

/-- For any normalized Hadamard matrix `H` of order `d + 1`, `hadamardCubePoints H` is a
degree-one Fejér set for the circumball `B_d` (`Degree1.tex:489`). -/
theorem isFejerSet_circumball_hadamardCubePoints {d : ℕ}
    {H : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ} (hH : H.IsNormalizedHadamard) :
    IsFejerSet (circumball d) (hadamardCubePoints H) := by
  rw [isFejerSet_iff_forall_sum_sq_le_one]
  refine ⟨fun i ↦ hadamardCubePoints_mem_circumball hH.isHadamard i, ?_, ?_⟩
  · rw [vdmDet_def, vdmMatrix_hadamardCubePoints hH]
    exact (isHadamard_realOfIntMatrix hH.isHadamard).det_ne_zero (Nat.cast_ne_zero.mpr (by simp))
  · intro x hx
    simp only [Real.norm_eq_abs, sq_abs, sum_sq_lagrangePoly_hadamardCubePoints hH x]
    have hd_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos d)
    rw [div_le_one hd_pos]
    have hnx : ‖x‖ ≤ Real.sqrt (d : ℝ) := mem_circumball_iff.mp hx
    have hsq : ‖x‖ ^ 2 ≤ (d : ℝ) := by
      calc
        ‖x‖ ^ 2 ≤ Real.sqrt (d : ℝ) ^ 2 := by
          refine sq_le_sq.mpr ?_
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
          exact hnx
        _ = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
    push_cast
    linarith

/-- For any normalized Hadamard matrix `H` of order `d + 1`, `hadamardCubePoints H` is a
degree-one Fekete set for the circumball `B_d` (`Degree1.tex:489`). -/
theorem isFeketeSet_circumball_hadamardCubePoints {d : ℕ}
    {H : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ} (hH : H.IsNormalizedHadamard) :
    IsFeketeSet (circumball d) (hadamardCubePoints H) :=
  (isFejerSet_circumball_hadamardCubePoints hH).isFeketeSet

end Circumball

section KroneckerProposition

/-- **Proposition (`Degree1.tex:497-538`)**: When `d + 1 = m ^ 2` and `H_m` is a normalized
Hadamard matrix of order `m`, the Hadamard cube points from `H_{d+1} = H_m ⊗ H_m` attain the
sharp upper bound `Λ_1(X; [-1, 1]^d) = √(d + 1)`. -/
theorem lebesgueConstant_unitCube_kronecker_eq_sqrt {m d : ℕ} (hd : m * m = d + 1)
    {Hm : Matrix (Fin m) (Fin m) ℤ} (hHm : Hm.IsNormalizedHadamard) :
    lebesgueConstant (unitCube d)
      (hadamardCubePoints
        (Matrix.reindex (finProdFinEquiv.trans (finCongr hd))
          (finProdFinEquiv.trans (finCongr hd)) (Hm ⊗ₖ Hm))) =
      Real.sqrt ((d + 1 : ℕ) : ℝ) := by
  let e : Fin m × Fin m ≃ Fin (d + 1) := finProdFinEquiv.trans (finCongr hd)
  let H : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ := Matrix.reindex e e (Hm ⊗ₖ Hm)
  have hH_eq : H = Matrix.reindex (finCongr hd) (finCongr hd)
      (Matrix.reindex finProdFinEquiv finProdFinEquiv (Hm ⊗ₖ Hm)) := by
    ext i j
    rfl
  have hH : H.IsNormalizedHadamard := by
    rw [hH_eq]
    exact isNormalizedHadamard_finCongr hd (isNormalizedHadamard_kronecker hHm hHm)
  have hle : lebesgueConstant (unitCube d) (hadamardCubePoints H) ≤ Real.sqrt ((d + 1 : ℕ) : ℝ) :=
    lebesgueConstant_unitCube_hadamardCubePoints_le_sqrt hH
  have hm_pos : 0 < m := by
    by_contra hm0
    simp only [not_lt, Nat.le_zero] at hm0
    rw [hm0, zero_mul] at hd
    exact Nat.succ_ne_zero d hd.symm
  -- Column-stacked sign vector `ε ∈ {±1}^(d+1)` (`Degree1.tex:513-515`)
  let ε : Fin (d + 1) → ℝ := fun k ↦ (Hm (e.symm k).2 (e.symm k).1 : ℝ)
  have hε_pm : ∀ k : Fin (d + 1), ε k = 1 ∨ ε k = -1 := by
    intro k
    rcases int_hadamard_entry_eq_one_or_neg_one hHm.isHadamard (e.symm k).2 (e.symm k).1 with
      h | h <;> simp [ε, h]
  -- Product `w = Hᵀ *ᵥ ε` has entries `w (e (i₁, i₂)) = m * Hm i₂ i₁` (`Degree1.tex:524-529`)
  let w : Fin (d + 1) → ℝ := fun i ↦ ∑ k : Fin (d + 1), (H k i : ℝ) * ε k
  have hw_apply : ∀ (i₁ i₂ : Fin m), w (e (i₁, i₂)) = (m : ℝ) * (Hm i₂ i₁ : ℝ) := by
    intro i₁ i₂
    have horth := realOfIntMatrix_conjTranspose_mul hHm.isHadamard
    have horth_entry : ∀ j : Fin m,
        ∑ r : Fin m, (Hm r i₂ : ℝ) * (Hm r j : ℝ) = if i₂ = j then (m : ℝ) else 0 := by
      intro j
      have h := congrFun (congrFun horth i₂) j
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    calc
      w (e (i₁, i₂))
          = ∑ p : Fin m × Fin m, (H (e p) (e (i₁, i₂)) : ℝ) * ε (e p) := by
            simpa [w] using (Equiv.sum_comp e (fun k ↦ (H k (e (i₁, i₂)) : ℝ) * ε k)).symm
      _ = ∑ j : Fin m, ∑ r : Fin m,
            ((Hm j i₁ : ℝ) * (Hm r i₂ : ℝ)) * (Hm r j : ℝ) := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
            have hH_ent : H (e (j, r)) (e (i₁, i₂)) = Hm j i₁ * Hm r i₂ := by
              simp [H, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
            have hε_ent : ε (e (j, r)) = (Hm r j : ℝ) := by simp [ε]
            rw [hH_ent, hε_ent, Int.cast_mul]
      _ = ∑ j : Fin m, (Hm j i₁ : ℝ) * ∑ r : Fin m, (Hm r i₂ : ℝ) * (Hm r j : ℝ) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ by ring
      _ = ∑ j : Fin m, (Hm j i₁ : ℝ) * (if i₂ = j then (m : ℝ) else 0) := by
            simp_rw [horth_entry]
      _ = (m : ℝ) * (Hm i₂ i₁ : ℝ) := by
            simp [mul_comm]
  have hw_formula : ∀ l : Fin (d + 1),
      w l = (m : ℝ) * (Hm (e.symm l).2 (e.symm l).1 : ℝ) := by
    intro l
    have hl : e (e.symm l) = l := e.apply_symm_apply l
    simpa [hl] using hw_apply (e.symm l).1 (e.symm l).2
  -- Choice of vertex `x ∈ {-1, 1}^d` matching the signs of `Hᵀ ε` (`Degree1.tex:529-531`)
  let x : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun k : Fin d ↦ (Hm (e.symm k.succ).2 (e.symm k.succ).1 : ℝ)
  have hx_mem : x ∈ unitCube d := by
    rw [mem_unitCube_iff]
    intro k
    rcases int_hadamard_entry_eq_one_or_neg_one hHm.isHadamard (e.symm k.succ).2
        (e.symm k.succ).1 with h | h <;> simp [x, h]
  have haug_x : ∀ l : Fin (d + 1),
      augVec x l = (Hm (e.symm l).2 (e.symm l).1 : ℝ) := by
    intro l
    refine Fin.cases ?_ ?_ l
    · rw [augVec_zero]
      have h0_2 : (e.symm 0).2.val = 0 := by
        simp [e, finProdFinEquiv_symm_apply]
      rw [hHm.row_zero _ h0_2, Int.cast_one]
    · intro k
      rw [augVec_succ]
  have hprod_l : ∀ l : Fin (d + 1), augVec x l * w l = (m : ℝ) := by
    intro l
    rw [haug_x l, hw_formula l]
    rcases int_hadamard_entry_eq_one_or_neg_one hHm.isHadamard (e.symm l).2 (e.symm l).1 with
      h | h <;> simp [h]
  have hval : (m : ℝ) ≤ lebesgueFunction (hadamardCubePoints H) x := by
    rw [lebesgueFunction_def]
    have hterm : ∀ i : Fin (d + 1),
        ε i * lagrangePoly (hadamardCubePoints H) i x ≤
          ‖lagrangePoly (hadamardCubePoints H) i x‖ := by
      intro i
      rw [Real.norm_eq_abs]
      rcases hε_pm i with h1 | h2
      · rw [h1, one_mul]
        exact le_abs_self _
      · rw [h2, neg_one_mul]
        exact neg_le_abs _
    have hsum_ge :
        ∑ i : Fin (d + 1), ε i * lagrangePoly (hadamardCubePoints H) i x ≤
          ∑ i : Fin (d + 1), ‖lagrangePoly (hadamardCubePoints H) i x‖ :=
      Finset.sum_le_sum fun i _ ↦ hterm i
    have hd_ne : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
    have hsum_eq :
        (∑ i : Fin (d + 1), ε i * lagrangePoly (hadamardCubePoints H) i x) = (m : ℝ) := by
      calc
        ∑ i : Fin (d + 1), ε i * lagrangePoly (hadamardCubePoints H) i x
            = ∑ i : Fin (d + 1),
                ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) *
                  ∑ l : Fin (d + 1), augVec x l * ((H i l : ℝ) * ε i) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [lagrangePoly_hadamardCubePoints hH i x, Finset.mul_sum, Finset.mul_sum]
              conv_rhs => rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ ↦ by ring
        _ = ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) *
              ∑ l : Fin (d + 1), augVec x l * w l := by
              rw [← Finset.mul_sum, Finset.sum_comm]
              congr 1
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [Finset.mul_sum]
        _ = ((1 : ℝ) / ((d + 1 : ℕ) : ℝ)) * (((d + 1 : ℕ) : ℝ) * (m : ℝ)) := by
              simp [hprod_l]
        _ = (m : ℝ) := by field_simp [hd_ne]
    exact hsum_eq ▸ hsum_ge
  have hsqrt_eq : Real.sqrt ((d + 1 : ℕ) : ℝ) = (m : ℝ) := by
    have hcast : ((d + 1 : ℕ) : ℝ) = (m : ℝ) * (m : ℝ) := by
      exact_mod_cast hd.symm
    rw [hcast, ← sq, Real.sqrt_sq (Nat.cast_nonneg m)]
  have hbdd : BddAbove (lebesgueFunction (hadamardCubePoints H) '' unitCube d) := by
    refine ⟨Real.sqrt ((d + 1 : ℕ) : ℝ), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [lebesgueFunction_def]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (d + 1)))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖lagrangePoly (hadamardCubePoints H) i y‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    have hsq1 : ∑ i : Fin (d + 1), ‖lagrangePoly (hadamardCubePoints H) i y‖ ^ 2 ≤ 1 := by
      simp only [Real.norm_eq_abs, sq_abs, sum_sq_lagrangePoly_hadamardCubePoints hH y]
      have hd_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos d)
      rw [div_le_one hd_pos]
      have hyn := unitCube_norm_sq_le hy
      push_cast
      linarith
    have hsq : (∑ i : Fin (d + 1), ‖lagrangePoly (hadamardCubePoints H) i y‖) ^ 2 ≤
        ((d + 1 : ℕ) : ℝ) :=
      hcs.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hsq1)
    exact Real.le_sqrt_of_sq_le hsq
  have hge :
      Real.sqrt ((d + 1 : ℕ) : ℝ) ≤ lebesgueConstant (unitCube d) (hadamardCubePoints H) := by
    rw [hsqrt_eq]
    exact hval.trans (le_lebesgueConstant_of_mem hbdd hx_mem)
  exact le_antisymm hle hge

/-- Corollary (`Degree1.tex:497-499`): Starting from any integer Hadamard matrix `Hm` of order
`m ≥ 1`, normalizing `Hm` and forming `H_m ⊗ H_m` produces a degree-one Fejér and Fekete set in
`[-1, 1]^{m^2 - 1}` whose Lebesgue constant attains `√(d + 1) = m`. -/
theorem exists_hadamardCubePoints_lebesgueConstant_eq_sqrt {m d : ℕ} (hm : 1 ≤ m)
    (hd : m * m = d + 1) {Hm : Matrix (Fin m) (Fin m) ℤ} (hHm : Hm.IsHadamard) :
    ∃ X : Fin (d + 1) → EuclideanSpace ℝ (Fin d),
      IsFejerSet (unitCube d) X ∧
      IsFeketeSet (unitCube d) X ∧
      lebesgueConstant (unitCube d) X = Real.sqrt ((d + 1 : ℕ) : ℝ) := by
  let Hm' := Matrix.normalizeHadamard hm Hm
  have hHm' : Hm'.IsNormalizedHadamard := hHm.isNormalizedHadamard_normalizeHadamard hm
  let H := Matrix.reindex (finProdFinEquiv.trans (finCongr hd))
    (finProdFinEquiv.trans (finCongr hd)) (Hm' ⊗ₖ Hm')
  have hH_eq : H = Matrix.reindex (finCongr hd) (finCongr hd)
      (Matrix.reindex finProdFinEquiv finProdFinEquiv (Hm' ⊗ₖ Hm')) := by
    ext i j
    rfl
  have hH : H.IsNormalizedHadamard := by
    rw [hH_eq]
    exact isNormalizedHadamard_finCongr hd (isNormalizedHadamard_kronecker hHm' hHm')
  refine ⟨hadamardCubePoints H, ?_, ?_, ?_⟩
  · exact isFejerSet_unitCube_hadamardCubePoints hH
  · exact isFeketeSet_unitCube_hadamardCubePoints hH
  · exact lebesgueConstant_unitCube_kronecker_eq_sqrt hd hHm'

end KroneckerProposition

end Papers.arxiv_2305_01699
