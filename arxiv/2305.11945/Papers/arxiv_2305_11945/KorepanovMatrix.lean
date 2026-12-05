module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassily Olegovich Manturov, Zheyan Wan,
   "The photography method: solving pentagon equation", arXiv:2305.11945,
   https://arxiv.org/abs/2305.11945, DOI: https://doi.org/10.1142/S0218216523500748. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11945.Defs
public import Papers.arxiv_2305_11945.GammaRepresentation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Korepanov's Matrix Solution to the Pentagon Equation

Formalization of Section 3 of Manturov and Wan, *The photography method: solving pentagon
equation* (`arXiv:2305.11945`), constructing Korepanov's $2 \times 2$ and $3 \times 3$ matrices
for diagonal flips in triangulated polygons via the photography method with triangle-area data.

## Main declarations

- `areaFlipInvMatrix`, `det_areaFlipMatrix`, `areaFlipMatrix_mul_inv`,
  `exists_areaFlipMatrix_sq_ne_one`: inverse, determinant, and non-involution of `areaFlipMatrix`.
- `korepanovInvMatrix`, `korepanovMatrixUnit`, `exists_korepanovMatrix_sq_ne_one`,
  `not_exists_gamma4_hom_korepanov`: inverse, unit lift, non-involution, and `\Gamma_n^4`
  representation obstruction (`gamma-rep-8.tex:807-808`).
- `korepanovPentagonMat1`, `korepanovPentagonMat2`, `korepanovPentagonMat3Inv`,
  `korepanovPentagonMat4Inv`, `korepanovPentagonMat5Inv`, `korepanov_pentagon_eq_one`: lifted
  $3 \times 3$ flip matrices and matrix pentagon identity.
- `korepanov_pentagon_mulVec_areas`, `signedArea2D`, `korepanovMatrix_mulVec_signedArea2D`,
  `korepanovInvMatrix_mulVec_signedArea2D`, `korepanov_pentagon_mulVec_signedArea2D`,
  `exists_planar_pentagon_pos_areas`: 1D and genuine 2D planar triangle-area photography theorems.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2305_11945

open Matrix

@[expose] public section

/-! ### Area-splitting $2 \times 2$ flip matrices -/

/-- Each column of `areaFlipMatrix a b` sums to $1$. -/
theorem areaFlipMatrix_col_sum {K : Type*} [Field K] (a b : K) :
    (areaFlipMatrix a b 0 0 + areaFlipMatrix a b 1 0 = 1) ∧
    (areaFlipMatrix a b 0 1 + areaFlipMatrix a b 1 1 = 1) := by
  simp

/-- Sum of entries in column `j` of `areaFlipMatrix a b` equals $1$. -/
theorem areaFlipMatrix_sum_col {K : Type*} [Field K] (a b : K) (j : Fin 2) :
    ∑ i : Fin 2, areaFlipMatrix a b i j = 1 := by
  fin_cases j <;> simp [Fin.sum_univ_two]

/-- Multiplying any two-component area vector by `areaFlipMatrix a b` preserves the total area. -/
theorem areaFlipMatrix_mulVec_sum {K : Type*} [Field K] (a b : K) (v : Fin 2 → K) :
    (areaFlipMatrix a b *ᵥ v) 0 + (areaFlipMatrix a b *ᵥ v) 1 = v 0 + v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- When $a(A + C) + b(B + D) = A + B$, `areaFlipMatrix a b` maps the pre-flip pair of triangle
areas $(A + C, B + D)$ to the post-flip pair $(A + B, C + D)$. -/
theorem areaFlipMatrix_mulVec_areas {K : Type*} [Field K] {a b A B C D : K}
    (h : a * (A + C) + b * (B + D) = A + B) :
    areaFlipMatrix a b *ᵥ ![A + C, B + D] = ![A + B, C + D] := by
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h]
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, areaFlipMatrix_one_zero,
      areaFlipMatrix_one_one, Fin.mk_one]
    linear_combination -h

/-- The determinant of `areaFlipMatrix a b` is $a - b$. -/
theorem det_areaFlipMatrix {K : Type*} [Field K] (a b : K) :
    (areaFlipMatrix a b).det = a - b := by
  rw [Matrix.det_fin_two]
  simp only [areaFlipMatrix_zero_zero, areaFlipMatrix_one_one, areaFlipMatrix_zero_one,
    areaFlipMatrix_one_zero]
  ring

/-- The explicit inverse matrix associated to the reverse diagonal flip $d_{(1234)}^{-1}$. -/
def areaFlipInvMatrix {K : Type*} [Field K] (a b : K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j => match i, j with
    | 0, 0 => (1 - b) / (a - b) | 0, 1 => -b / (a - b)
    | 1, 0 => (a - 1) / (a - b) | 1, 1 => a / (a - b)

/-- Entry $(0, 0)$ of `areaFlipInvMatrix a b`. -/
@[simp]
theorem areaFlipInvMatrix_zero_zero {K : Type*} [Field K] (a b : K) :
    areaFlipInvMatrix a b 0 0 = (1 - b) / (a - b) := rfl

/-- Entry $(0, 1)$ of `areaFlipInvMatrix a b`. -/
@[simp]
theorem areaFlipInvMatrix_zero_one {K : Type*} [Field K] (a b : K) :
    areaFlipInvMatrix a b 0 1 = -b / (a - b) := rfl

/-- Entry $(1, 0)$ of `areaFlipInvMatrix a b`. -/
@[simp]
theorem areaFlipInvMatrix_one_zero {K : Type*} [Field K] (a b : K) :
    areaFlipInvMatrix a b 1 0 = (a - 1) / (a - b) := rfl

/-- Entry $(1, 1)$ of `areaFlipInvMatrix a b`. -/
@[simp]
theorem areaFlipInvMatrix_one_one {K : Type*} [Field K] (a b : K) :
    areaFlipInvMatrix a b 1 1 = a / (a - b) := rfl

/-- Right-inverse property `areaFlipMatrix a b * areaFlipInvMatrix a b = 1` when `a - b ≠ 0`. -/
theorem areaFlipMatrix_mul_inv {K : Type*} [Field K] {a b : K} (hab : a - b ≠ 0) :
    areaFlipMatrix a b * areaFlipInvMatrix a b = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hab] <;> ring

/-- Left-inverse property `areaFlipInvMatrix a b * areaFlipMatrix a b = 1` when `a - b ≠ 0`. -/
theorem areaFlipInvMatrix_mul {K : Type*} [Field K] {a b : K} (hab : a - b ≠ 0) :
    areaFlipInvMatrix a b * areaFlipMatrix a b = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hab] <;> ring

/-- Each column of `areaFlipInvMatrix a b` sums to $1$ whenever `a - b ≠ 0`. -/
theorem areaFlipInvMatrix_col_sum {K : Type*} [Field K] {a b : K} (hab : a - b ≠ 0) :
    (areaFlipInvMatrix a b 0 0 + areaFlipInvMatrix a b 1 0 = 1) ∧
    (areaFlipInvMatrix a b 0 1 + areaFlipInvMatrix a b 1 1 = 1) := by
  constructor <;> simp <;> field_simp [hab] <;> ring

/-- Over every field `K`, the area-splitting matrices `areaFlipMatrix a b` are not involutions
in general: there exist `a b : K` with `areaFlipMatrix a b ^ 2 ≠ 1`. -/
theorem exists_areaFlipMatrix_sq_ne_one {K : Type*} [Field K] :
    ∃ a b : K, areaFlipMatrix a b ^ 2 ≠ 1 := by
  refine ⟨0, 0, ?_⟩
  intro h
  have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 0) h
  simp [sq, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Over any field of characteristic different from $2$ and $3$, there exist invertible
area-splitting matrices (`a - b ≠ 0`) whose square is not the identity. -/
theorem exists_invertible_areaFlipMatrix_sq_ne_one {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    ∃ a b : K, a - b ≠ 0 ∧ areaFlipMatrix a b ^ 2 ≠ 1 := by
  refine ⟨1, -1, by ring_nf; exact h2, ?_⟩
  intro h
  have h01 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 1) h
  simp [sq, Matrix.mul_apply, Fin.sum_univ_two] at h01
  apply h3
  linear_combination -h01

/-! ### Korepanov's vertex-parameterized $2 \times 2$ flip matrix -/

/-- For `z4 ≠ z2`, `korepanovMatrix z1 z2 z3 z4` coincides with `areaFlipMatrix a b` for
`a = (z3 - z2) / (z4 - z2)` and `b = (z1 - z2) / (z4 - z2)`. -/
theorem korepanovMatrix_eq_areaFlipMatrix {K : Type*} [Field K] {z1 z2 z3 z4 : K}
    (h24 : z4 ≠ z2) :
    korepanovMatrix z1 z2 z3 z4 =
      areaFlipMatrix ((z3 - z2) / (z4 - z2)) ((z1 - z2) / (z4 - z2)) := by
  have hsub : z4 - z2 ≠ 0 := sub_ne_zero.mpr h24
  have hsub' : z2 - z4 ≠ 0 := sub_ne_zero.mpr h24.symm
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hsub, hsub'] <;> ring

/-- Each column of `korepanovMatrix z1 z2 z3 z4` sums to $1$ whenever `z4 ≠ z2`. -/
theorem korepanovMatrix_col_sum {K : Type*} [Field K] {z1 z2 z3 z4 : K} (h24 : z4 ≠ z2) :
    (korepanovMatrix z1 z2 z3 z4 0 0 + korepanovMatrix z1 z2 z3 z4 1 0 = 1) ∧
    (korepanovMatrix z1 z2 z3 z4 0 1 + korepanovMatrix z1 z2 z3 z4 1 1 = 1) := by
  rw [korepanovMatrix_eq_areaFlipMatrix h24]
  exact areaFlipMatrix_col_sum _ _

/-- The determinant of `korepanovMatrix z1 z2 z3 z4` is `(z3 - z1) / (z4 - z2)`. -/
theorem det_korepanovMatrix {K : Type*} [Field K] (z1 z2 z3 z4 : K) :
    (korepanovMatrix z1 z2 z3 z4).det = (z3 - z1) / (z4 - z2) := by
  by_cases h24 : z4 = z2
  · subst h24; rw [Matrix.det_fin_two]; simp
  · rw [korepanovMatrix_eq_areaFlipMatrix h24, det_areaFlipMatrix]
    field_simp [sub_ne_zero.mpr h24]; ring

/-- The inverse $2 \times 2$ flip matrix associated to $d_{(1234)}^{-1}$, obtained by swapping
the two rows of `korepanovMatrix z2 z3 z4 z1` so that the triangle basis order
$(\triangle 124, \triangle 234) \mapsto (\triangle 123, \triangle 134)$ is preserved. -/
def korepanovInvMatrix {K : Type*} [Field K] (z1 z2 z3 z4 : K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j => korepanovMatrix z2 z3 z4 z1 (1 - i) j

/-- Entrywise relation between `korepanovInvMatrix z1 z2 z3 z4` and the row-swapped matrix
`korepanovMatrix z2 z3 z4 z1`. -/
theorem korepanovInvMatrix_eq_rowSwap {K : Type*} [Field K] (z1 z2 z3 z4 : K) (i j : Fin 2) :
    korepanovInvMatrix z1 z2 z3 z4 i j = korepanovMatrix z2 z3 z4 z1 (1 - i) j := rfl

/-- When `z3 ≠ z1` and `z4 ≠ z2`, `korepanovInvMatrix z1 z2 z3 z4` equals `areaFlipInvMatrix`
evaluated at the entries of `korepanovMatrix z1 z2 z3 z4`. -/
theorem korepanovInvMatrix_eq_areaFlipInvMatrix {K : Type*} [Field K] {z1 z2 z3 z4 : K}
    (h13 : z3 ≠ z1) (h24 : z4 ≠ z2) :
    korepanovInvMatrix z1 z2 z3 z4 =
      areaFlipInvMatrix ((z3 - z2) / (z4 - z2)) ((z1 - z2) / (z4 - z2)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [korepanovInvMatrix] <;>
    field_simp [sub_ne_zero.mpr h13, sub_ne_zero.mpr h13.symm, sub_ne_zero.mpr h24] <;> ring

private theorem korepanov_entry_diff_ne_zero {K : Type*} [Field K] {z1 z2 z3 z4 : K}
    (h13 : z3 ≠ z1) (h24 : z4 ≠ z2) :
    (z3 - z2) / (z4 - z2) - (z1 - z2) / (z4 - z2) ≠ 0 := by
  have h24' : z4 - z2 ≠ 0 := sub_ne_zero.mpr h24
  have hdiff : (z3 - z2) / (z4 - z2) - (z1 - z2) / (z4 - z2) = (z3 - z1) / (z4 - z2) := by
    field_simp [h24']; ring
  rw [hdiff]
  exact div_ne_zero (sub_ne_zero.mpr h13) h24'

/-- Right-inverse identity `korepanovMatrix z1 z2 z3 z4 * korepanovInvMatrix z1 z2 z3 z4 = 1`. -/
theorem korepanovMatrix_mul_inv {K : Type*} [Field K] {z1 z2 z3 z4 : K}
    (h13 : z3 ≠ z1) (h24 : z4 ≠ z2) :
    korepanovMatrix z1 z2 z3 z4 * korepanovInvMatrix z1 z2 z3 z4 = 1 := by
  rw [korepanovMatrix_eq_areaFlipMatrix h24, korepanovInvMatrix_eq_areaFlipInvMatrix h13 h24]
  exact areaFlipMatrix_mul_inv (korepanov_entry_diff_ne_zero h13 h24)

/-- Left-inverse identity `korepanovInvMatrix z1 z2 z3 z4 * korepanovMatrix z1 z2 z3 z4 = 1`. -/
theorem korepanovMatrix_inv_mul {K : Type*} [Field K] {z1 z2 z3 z4 : K}
    (h13 : z3 ≠ z1) (h24 : z4 ≠ z2) :
    korepanovInvMatrix z1 z2 z3 z4 * korepanovMatrix z1 z2 z3 z4 = 1 := by
  rw [korepanovMatrix_eq_areaFlipMatrix h24, korepanovInvMatrix_eq_areaFlipInvMatrix h13 h24]
  exact areaFlipInvMatrix_mul (korepanov_entry_diff_ne_zero h13 h24)

/-- Over any field of characteristic different from $2$ and $3$, there exist pairwise distinct
vertex parameters `z1, z2, z3, z4 : K` (making `korepanovMatrix z1 z2 z3 z4` invertible) such
that `korepanovMatrix z1 z2 z3 z4 ^ 2 ≠ 1`. -/
theorem exists_korepanovMatrix_sq_ne_one {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    ∃ z1 z2 z3 z4 : K,
      z1 ≠ z2 ∧ z1 ≠ z3 ∧ z1 ≠ z4 ∧ z2 ≠ z3 ∧ z2 ≠ z4 ∧ z3 ≠ z4 ∧
      korepanovMatrix z1 z2 z3 z4 ^ 2 ≠ 1 := by
  refine ⟨0, 1, 2, 3, zero_ne_one, h2.symm, h3.symm,
    fun h => one_ne_zero (α := K) (by linear_combination -h),
    fun h => h2 (by linear_combination -h),
    fun h => one_ne_zero (α := K) (by linear_combination -h), ?_⟩
  intro h
  have h01 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 1) h
  simp only [sq, Matrix.mul_apply, Fin.sum_univ_two, korepanovMatrix_zero_zero,
    korepanovMatrix_zero_one, korepanovMatrix_one_one, Matrix.one_apply_ne Fin.zero_ne_one] at h01
  have h13 : (1 - 3 : K) ≠ 0 := fun h0 => h2 (by linear_combination -h0)
  have h31 : (3 - 1 : K) ≠ 0 := fun h0 => h2 (by linear_combination h0)
  have hdiv : ((2 - 1 : K) / (3 - 1)) * ((0 - 1) / (3 - 1)) +
      ((0 - 1) / (3 - 1)) * ((0 - 3) / (1 - 3)) = -1 := by
    field_simp [h13, h31]; ring
  rw [hdiv] at h01
  exact neg_ne_zero.mpr one_ne_zero h01

/-- Invertible Korepanov matrix packaged as an element of `(Matrix (Fin 2) (Fin 2) K)ˣ` when
`z3 ≠ z1` and `z4 ≠ z2`. -/
def korepanovMatrixUnit {K : Type*} [Field K] {z1 z2 z3 z4 : K}
    (h13 : z3 ≠ z1) (h24 : z4 ≠ z2) : (Matrix (Fin 2) (Fin 2) K)ˣ where
  val := korepanovMatrix z1 z2 z3 z4
  inv := korepanovInvMatrix z1 z2 z3 z4
  val_inv := korepanovMatrix_mul_inv h13 h24
  inv_val := korepanovMatrix_inv_mul h13 h24

/-- Underlying matrix of `korepanovMatrixUnit h13 h24`. -/
@[simp]
theorem korepanovMatrixUnit_val {K : Type*} [Field K] {z1 z2 z3 z4 : K}
    (h13 : z3 ≠ z1) (h24 : z4 ≠ z2) :
    (korepanovMatrixUnit h13 h24 : Matrix (Fin 2) (Fin 2) K) = korepanovMatrix z1 z2 z3 z4 :=
  rfl

/-- Obstruction to factoring Korepanov matrices through `\Gamma_n^4` (`gamma-rep-8.tex:807-808`):
for `4 ≤ n` and any `f : DistinctQuad n → (Matrix (Fin 2) (Fin 2) K)ˣ` whose value at
`DistinctQuad.stdQuad hn` is a Korepanov matrix `M` with `M ^ 2 ≠ 1`, no group homomorphism
`φ : Gamma4 n →* (Matrix (Fin 2) (Fin 2) K)ˣ` extends `f`. -/
theorem not_exists_gamma4_hom_korepanov {n : ℕ} {K : Type*} [Field K]
    (hn : 4 ≤ n) (f : DistinctQuad n → (Matrix (Fin 2) (Fin 2) K)ˣ)
    {z1 z2 z3 z4 : K}
    (hstd : (f (DistinctQuad.stdQuad hn) : Matrix (Fin 2) (Fin 2) K) =
      korepanovMatrix z1 z2 z3 z4)
    (hsq : korepanovMatrix z1 z2 z3 z4 ^ 2 ≠ 1) :
    ¬ ∃ φ : Gamma4 n →* (Matrix (Fin 2) (Fin 2) K)ˣ,
      ∀ q : DistinctQuad n, φ (dQuad q) = f q := by
  refine not_exists_gamma4_hom_of_non_involutive_map hn f ?_
  intro hunit
  apply hsq
  have hmat : ((f (DistinctQuad.stdQuad hn) ^ 2 : (Matrix (Fin 2) (Fin 2) K)ˣ) :
      Matrix (Fin 2) (Fin 2) K) = 1 := by rw [hunit]; rfl
  rwa [Units.val_pow_eq_pow_val, hstd] at hmat

/-- Non-vacuous obstruction witness: for `4 ≤ n` and any field with `(2 : K) ≠ 0`, `(3 : K) ≠ 0`,
pairwise distinct parameters `(z1, z2, z3, z4)` produce an invertible Korepanov matrix assignment
on `DistinctQuad n` that cannot extend to `Gamma4 n →* (Matrix (Fin 2) (Fin 2) K)ˣ`. -/
theorem exists_korepanov_map_not_gamma4_hom {n : ℕ} {K : Type*} [Field K]
    (hn : 4 ≤ n) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    ∃ (z1 z2 z3 z4 : K) (h13 : z3 ≠ z1) (h24 : z4 ≠ z2)
      (f : DistinctQuad n → (Matrix (Fin 2) (Fin 2) K)ˣ),
      z1 ≠ z2 ∧ z1 ≠ z3 ∧ z1 ≠ z4 ∧ z2 ≠ z3 ∧ z2 ≠ z4 ∧ z3 ≠ z4 ∧
      f (DistinctQuad.stdQuad hn) = korepanovMatrixUnit h13 h24 ∧
      ¬ ∃ φ : Gamma4 n →* (Matrix (Fin 2) (Fin 2) K)ˣ,
        ∀ q : DistinctQuad n, φ (dQuad q) = f q := by
  obtain ⟨z1, z2, z3, z4, h12, h13, h14, h23, h24, h34, hsq⟩ :=
    exists_korepanovMatrix_sq_ne_one h2 h3
  let f : DistinctQuad n → (Matrix (Fin 2) (Fin 2) K)ˣ :=
    fun _ => korepanovMatrixUnit h13.symm h24.symm
  exact ⟨z1, z2, z3, z4, h13.symm, h24.symm, f, h12, h13, h14, h23, h24, h34, rfl,
    not_exists_gamma4_hom_korepanov hn f (korepanovMatrixUnit_val h13.symm h24.symm) hsq⟩

/-- For any injective vertex labeling `z : Fin n → K` (`4 ≤ n`) whose standard quadruple matrix is
not an involution, the canonical Korepanov assignment `q ↦ korepanovMatrixUnit ...` cannot extend
to a group homomorphism `Gamma4 n →* (Matrix (Fin 2) (Fin 2) K)ˣ`. -/
theorem not_exists_gamma4_hom_korepanov_of_injective {n : ℕ} {K : Type*} [Field K]
    (hn : 4 ≤ n) (z : Fin n → K) (hz : Function.Injective z)
    (hsq : korepanovMatrix (z ⟨0, by omega⟩) (z ⟨1, by omega⟩)
      (z ⟨2, by omega⟩) (z ⟨3, by omega⟩) ^ 2 ≠ 1) :
    ¬ ∃ φ : Gamma4 n →* (Matrix (Fin 2) (Fin 2) K)ˣ,
      ∀ q : DistinctQuad n,
        φ (dQuad q) = korepanovMatrixUnit (hz.ne q.hik.symm) (hz.ne q.hjl.symm) :=
  not_exists_gamma4_hom_korepanov hn _ rfl hsq

/-! ### Lifted $3 \times 3$ flip matrices for the pentagon $12345$ -/

/-- Embed a $2 \times 2$ matrix on indices `(1, 2)` while fixing index `0`. -/
def lift12 {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K) :
    Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j => match i, j with
    | 0, 0 => 1 | 1, 1 => M 0 0 | 1, 2 => M 0 1
    | 2, 1 => M 1 0 | 2, 2 => M 1 1 | _, _ => 0

/-- Embed a $2 \times 2$ matrix on indices `(0, 1)` while fixing index `2`. -/
def lift01 {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K) :
    Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j => match i, j with
    | 0, 0 => M 0 0 | 0, 1 => M 0 1
    | 1, 0 => M 1 0 | 1, 1 => M 1 1 | 2, 2 => 1 | _, _ => 0

/-- Embed a $2 \times 2$ matrix on indices `(0, 2)` while fixing index `1`. -/
def lift02 {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K) :
    Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j => match i, j with
    | 0, 0 => M 0 0 | 0, 2 => M 0 1
    | 1, 1 => 1 | 2, 0 => M 1 0 | 2, 2 => M 1 1 | _, _ => 0

/-- The $3 \times 3$ matrix $a_{1345}$ fixing index `0` and acting as `korepanovMatrix z1 z3 z4 z5`
on indices `(1, 2)`. -/
def korepanovPentagonMat1 {K : Type*} [Field K] (z1 _z2 z3 z4 z5 : K) :
    Matrix (Fin 3) (Fin 3) K :=
  lift12 (korepanovMatrix z1 z3 z4 z5)

/-- The $3 \times 3$ matrix $a_{1235}$ fixing index `2` and acting as `korepanovMatrix z1 z2 z3 z5`
on indices `(0, 1)`. -/
def korepanovPentagonMat2 {K : Type*} [Field K] (z1 z2 z3 _z4 z5 : K) :
    Matrix (Fin 3) (Fin 3) K :=
  lift01 (korepanovMatrix z1 z2 z3 z5)

/-- The forward $3 \times 3$ matrix $a_{2345}$ fixing index `0` and acting as
`korepanovMatrix z2 z3 z4 z5` on indices `(1, 2)`. -/
def korepanovPentagonMat3 {K : Type*} [Field K] (_z1 z2 z3 z4 z5 : K) :
    Matrix (Fin 3) (Fin 3) K :=
  lift12 (korepanovMatrix z2 z3 z4 z5)

/-- The forward $3 \times 3$ matrix $a_{1245}$ fixing index `1` and acting as
`korepanovMatrix z1 z2 z4 z5` on indices `(0, 2)`. -/
def korepanovPentagonMat4 {K : Type*} [Field K] (z1 z2 _z3 z4 z5 : K) :
    Matrix (Fin 3) (Fin 3) K :=
  lift02 (korepanovMatrix z1 z2 z4 z5)

/-- The forward $3 \times 3$ matrix $a_{1234}$ fixing index `2` and acting as
`korepanovMatrix z1 z2 z3 z4` on indices `(0, 1)`. -/
def korepanovPentagonMat5 {K : Type*} [Field K] (z1 z2 z3 z4 _z5 : K) :
    Matrix (Fin 3) (Fin 3) K :=
  lift01 (korepanovMatrix z1 z2 z3 z4)

/-- The $3 \times 3$ inverse matrix $a_{2345}^{-1}$ fixing index `0` and acting on `(1, 2)` via
the row-swapped matrix `korepanovMatrix z3 z4 z5 z2` (`korepanovInvMatrix z2 z3 z4 z5`). -/
def korepanovPentagonMat3Inv {K : Type*} [Field K] (_z1 z2 z3 z4 z5 : K) :
    Matrix (Fin 3) (Fin 3) K :=
  lift12 (korepanovInvMatrix z2 z3 z4 z5)

/-- The $3 \times 3$ inverse matrix $a_{1245}^{-1}$ fixing index `1` and acting on `(0, 2)` via
the row-swapped matrix `korepanovMatrix z2 z4 z5 z1` (`korepanovInvMatrix z1 z2 z4 z5`). -/
def korepanovPentagonMat4Inv {K : Type*} [Field K] (z1 z2 _z3 z4 z5 : K) :
    Matrix (Fin 3) (Fin 3) K :=
  lift02 (korepanovInvMatrix z1 z2 z4 z5)

/-- The $3 \times 3$ inverse matrix $a_{1234}^{-1}$ fixing index `2` and acting on `(0, 1)` via
the row-swapped matrix `korepanovMatrix z2 z3 z4 z1` (`korepanovInvMatrix z1 z2 z3 z4`). -/
def korepanovPentagonMat5Inv {K : Type*} [Field K] (z1 z2 z3 z4 _z5 : K) :
    Matrix (Fin 3) (Fin 3) K :=
  lift01 (korepanovInvMatrix z1 z2 z3 z4)

private theorem lift12_mul {K : Type*} [Field K] (A B : Matrix (Fin 2) (Fin 2) K) :
    lift12 A * lift12 B = lift12 (A * B) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [lift12, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]

private theorem lift02_mul {K : Type*} [Field K] (A B : Matrix (Fin 2) (Fin 2) K) :
    lift02 A * lift02 B = lift02 (A * B) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [lift02, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]

private theorem lift01_mul {K : Type*} [Field K] (A B : Matrix (Fin 2) (Fin 2) K) :
    lift01 A * lift01 B = lift01 (A * B) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [lift01, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]

private theorem lift12_one {K : Type*} [Field K] : lift12 (1 : Matrix (Fin 2) (Fin 2) K) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lift12]

private theorem lift02_one {K : Type*} [Field K] : lift02 (1 : Matrix (Fin 2) (Fin 2) K) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lift02]

private theorem lift01_one {K : Type*} [Field K] : lift01 (1 : Matrix (Fin 2) (Fin 2) K) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lift01]

/-- `korepanovPentagonMat3Inv` is the right inverse of `korepanovPentagonMat3`. -/
theorem korepanovPentagonMat3_mul_inv {K : Type*} [Field K] {z1 z2 z3 z4 z5 : K}
    (h24 : z4 ≠ z2) (h35 : z5 ≠ z3) :
    korepanovPentagonMat3 z1 z2 z3 z4 z5 * korepanovPentagonMat3Inv z1 z2 z3 z4 z5 = 1 := by
  unfold korepanovPentagonMat3 korepanovPentagonMat3Inv
  rw [lift12_mul, korepanovMatrix_mul_inv h24 h35, lift12_one]

/-- `korepanovPentagonMat4Inv` is the right inverse of `korepanovPentagonMat4`. -/
theorem korepanovPentagonMat4_mul_inv {K : Type*} [Field K] {z1 z2 z3 z4 z5 : K}
    (h14 : z4 ≠ z1) (h25 : z5 ≠ z2) :
    korepanovPentagonMat4 z1 z2 z3 z4 z5 * korepanovPentagonMat4Inv z1 z2 z3 z4 z5 = 1 := by
  unfold korepanovPentagonMat4 korepanovPentagonMat4Inv
  rw [lift02_mul, korepanovMatrix_mul_inv h14 h25, lift02_one]

/-- `korepanovPentagonMat5Inv` is the right inverse of `korepanovPentagonMat5`. -/
theorem korepanovPentagonMat5_mul_inv {K : Type*} [Field K] {z1 z2 z3 z4 z5 : K}
    (h13 : z3 ≠ z1) (h24 : z4 ≠ z2) :
    korepanovPentagonMat5 z1 z2 z3 z4 z5 * korepanovPentagonMat5Inv z1 z2 z3 z4 z5 = 1 := by
  unfold korepanovPentagonMat5 korepanovPentagonMat5Inv
  rw [lift01_mul, korepanovMatrix_mul_inv h13 h24, lift01_one]

/-- Entry-by-entry formula for `korepanovPentagonMat1` ($a_{1345}$). -/
theorem korepanovPentagonMat1_entries {K : Type*} [Field K] (z1 z2 z3 z4 z5 : K) :
    korepanovPentagonMat1 z1 z2 z3 z4 z5 0 0 = 1 ∧
    korepanovPentagonMat1 z1 z2 z3 z4 z5 0 1 = 0 ∧
    korepanovPentagonMat1 z1 z2 z3 z4 z5 0 2 = 0 ∧
    korepanovPentagonMat1 z1 z2 z3 z4 z5 1 0 = 0 ∧
    korepanovPentagonMat1 z1 z2 z3 z4 z5 1 1 = (z4 - z3) / (z5 - z3) ∧
    korepanovPentagonMat1 z1 z2 z3 z4 z5 1 2 = (z1 - z3) / (z5 - z3) ∧
    korepanovPentagonMat1 z1 z2 z3 z4 z5 2 0 = 0 ∧
    korepanovPentagonMat1 z1 z2 z3 z4 z5 2 1 = (z4 - z5) / (z3 - z5) ∧
    korepanovPentagonMat1 z1 z2 z3 z4 z5 2 2 = (z1 - z5) / (z3 - z5) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Entry-by-entry formula for `korepanovPentagonMat2` ($a_{1235}$). -/
theorem korepanovPentagonMat2_entries {K : Type*} [Field K] (z1 z2 z3 z4 z5 : K) :
    korepanovPentagonMat2 z1 z2 z3 z4 z5 0 0 = (z3 - z2) / (z5 - z2) ∧
    korepanovPentagonMat2 z1 z2 z3 z4 z5 0 1 = (z1 - z2) / (z5 - z2) ∧
    korepanovPentagonMat2 z1 z2 z3 z4 z5 0 2 = 0 ∧
    korepanovPentagonMat2 z1 z2 z3 z4 z5 1 0 = (z3 - z5) / (z2 - z5) ∧
    korepanovPentagonMat2 z1 z2 z3 z4 z5 1 1 = (z1 - z5) / (z2 - z5) ∧
    korepanovPentagonMat2 z1 z2 z3 z4 z5 1 2 = 0 ∧
    korepanovPentagonMat2 z1 z2 z3 z4 z5 2 0 = 0 ∧
    korepanovPentagonMat2 z1 z2 z3 z4 z5 2 1 = 0 ∧
    korepanovPentagonMat2 z1 z2 z3 z4 z5 2 2 = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Entry-by-entry formula for `korepanovPentagonMat3Inv` ($a_{2345}^{-1}$). -/
theorem korepanovPentagonMat3Inv_entries {K : Type*} [Field K] (z1 z2 z3 z4 z5 : K) :
    korepanovPentagonMat3Inv z1 z2 z3 z4 z5 0 0 = 1 ∧
    korepanovPentagonMat3Inv z1 z2 z3 z4 z5 0 1 = 0 ∧
    korepanovPentagonMat3Inv z1 z2 z3 z4 z5 0 2 = 0 ∧
    korepanovPentagonMat3Inv z1 z2 z3 z4 z5 1 0 = 0 ∧
    korepanovPentagonMat3Inv z1 z2 z3 z4 z5 1 1 = (z5 - z2) / (z4 - z2) ∧
    korepanovPentagonMat3Inv z1 z2 z3 z4 z5 1 2 = (z3 - z2) / (z4 - z2) ∧
    korepanovPentagonMat3Inv z1 z2 z3 z4 z5 2 0 = 0 ∧
    korepanovPentagonMat3Inv z1 z2 z3 z4 z5 2 1 = (z4 - z5) / (z4 - z2) ∧
    korepanovPentagonMat3Inv z1 z2 z3 z4 z5 2 2 = (z4 - z3) / (z4 - z2) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · change (z5 - z4) / (z2 - z4) = (z4 - z5) / (z4 - z2)
    rw [← neg_sub z4 z5, ← neg_sub z4 z2, neg_div_neg_eq]
  · change (z3 - z4) / (z2 - z4) = (z4 - z3) / (z4 - z2)
    rw [← neg_sub z4 z3, ← neg_sub z4 z2, neg_div_neg_eq]

/-- Entry-by-entry formula for `korepanovPentagonMat4Inv` ($a_{1245}^{-1}$). -/
theorem korepanovPentagonMat4Inv_entries {K : Type*} [Field K] (z1 z2 z3 z4 z5 : K) :
    korepanovPentagonMat4Inv z1 z2 z3 z4 z5 0 0 = (z5 - z1) / (z4 - z1) ∧
    korepanovPentagonMat4Inv z1 z2 z3 z4 z5 0 1 = 0 ∧
    korepanovPentagonMat4Inv z1 z2 z3 z4 z5 0 2 = (z2 - z1) / (z4 - z1) ∧
    korepanovPentagonMat4Inv z1 z2 z3 z4 z5 1 0 = 0 ∧
    korepanovPentagonMat4Inv z1 z2 z3 z4 z5 1 1 = 1 ∧
    korepanovPentagonMat4Inv z1 z2 z3 z4 z5 1 2 = 0 ∧
    korepanovPentagonMat4Inv z1 z2 z3 z4 z5 2 0 = (z4 - z5) / (z4 - z1) ∧
    korepanovPentagonMat4Inv z1 z2 z3 z4 z5 2 1 = 0 ∧
    korepanovPentagonMat4Inv z1 z2 z3 z4 z5 2 2 = (z4 - z2) / (z4 - z1) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, ?_⟩
  · change (z5 - z4) / (z1 - z4) = (z4 - z5) / (z4 - z1)
    rw [← neg_sub z4 z5, ← neg_sub z4 z1, neg_div_neg_eq]
  · change (z2 - z4) / (z1 - z4) = (z4 - z2) / (z4 - z1)
    rw [← neg_sub z4 z2, ← neg_sub z4 z1, neg_div_neg_eq]

/-- Entry-by-entry formula for `korepanovPentagonMat5Inv` ($a_{1234}^{-1}$). -/
theorem korepanovPentagonMat5Inv_entries {K : Type*} [Field K] (z1 z2 z3 z4 z5 : K) :
    korepanovPentagonMat5Inv z1 z2 z3 z4 z5 0 0 = (z4 - z1) / (z3 - z1) ∧
    korepanovPentagonMat5Inv z1 z2 z3 z4 z5 0 1 = (z2 - z1) / (z3 - z1) ∧
    korepanovPentagonMat5Inv z1 z2 z3 z4 z5 0 2 = 0 ∧
    korepanovPentagonMat5Inv z1 z2 z3 z4 z5 1 0 = (z3 - z4) / (z3 - z1) ∧
    korepanovPentagonMat5Inv z1 z2 z3 z4 z5 1 1 = (z3 - z2) / (z3 - z1) ∧
    korepanovPentagonMat5Inv z1 z2 z3 z4 z5 1 2 = 0 ∧
    korepanovPentagonMat5Inv z1 z2 z3 z4 z5 2 0 = 0 ∧
    korepanovPentagonMat5Inv z1 z2 z3 z4 z5 2 1 = 0 ∧
    korepanovPentagonMat5Inv z1 z2 z3 z4 z5 2 2 = 1 := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · change (z4 - z3) / (z1 - z3) = (z3 - z4) / (z3 - z1)
    rw [← neg_sub z3 z4, ← neg_sub z3 z1, neg_div_neg_eq]
  · change (z2 - z3) / (z1 - z3) = (z3 - z2) / (z3 - z1)
    rw [← neg_sub z3 z2, ← neg_sub z3 z1, neg_div_neg_eq]

/-! ### Main Matrix Pentagon Identity -/

/-- Closed-form product of the first two pentagon flip matrices $a_{1345} a_{1235}$. -/
private def pentagonLeftProd {K : Type*} [Field K] (z1 z2 z3 z4 z5 : K) :
    Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j => match i, j with
    | 0, 0 => (z3 - z2) / (z5 - z2) | 0, 1 => (z1 - z2) / (z5 - z2) | 0, 2 => 0
    | 1, 0 => ((z4 - z3) * (z3 - z5)) / ((z5 - z3) * (z2 - z5))
    | 1, 1 => ((z4 - z3) * (z1 - z5)) / ((z5 - z3) * (z2 - z5))
    | 1, 2 => (z1 - z3) / (z5 - z3)
    | 2, 0 => ((z4 - z5) * (z3 - z5)) / ((z3 - z5) * (z2 - z5))
    | 2, 1 => ((z4 - z5) * (z1 - z5)) / ((z3 - z5) * (z2 - z5))
    | _, _ => (z1 - z5) / (z3 - z5)

private theorem korepanovPentagonMat1_mul_mat2 {K : Type*} [Field K] {z1 z2 z3 z4 z5 : K}
    (h25 : z5 ≠ z2) (h35 : z5 ≠ z3) :
    korepanovPentagonMat1 z1 z2 z3 z4 z5 * korepanovPentagonMat2 z1 z2 z3 z4 z5 =
      pentagonLeftProd z1 z2 z3 z4 z5 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, korepanovPentagonMat1, korepanovPentagonMat2,
      pentagonLeftProd, lift12, lift01] <;>
    field_simp [sub_ne_zero.mpr h25, sub_ne_zero.mpr h25.symm,
      sub_ne_zero.mpr h35, sub_ne_zero.mpr h35.symm]

/-- Closed-form product of the last two inverse flip matrices $a_{1245}^{-1} a_{1234}^{-1}$. -/
private def pentagonRightProd2 {K : Type*} [Field K] (z1 z2 z3 z4 z5 : K) :
    Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j => match i, j with
    | 0, 0 => (z5 - z1) / (z3 - z1)
    | 0, 1 => ((z5 - z1) * (z2 - z1)) / ((z4 - z1) * (z3 - z1))
    | 0, 2 => (z2 - z1) / (z4 - z1)
    | 1, 0 => (z3 - z4) / (z3 - z1) | 1, 1 => (z3 - z2) / (z3 - z1) | 1, 2 => 0
    | 2, 0 => (z4 - z5) / (z3 - z1)
    | 2, 1 => ((z4 - z5) * (z2 - z1)) / ((z4 - z1) * (z3 - z1))
    | _, _ => (z4 - z2) / (z4 - z1)

private theorem korepanovPentagonMat4Inv_mul_mat5Inv {K : Type*} [Field K] {z1 z2 z3 z4 z5 : K}
    (h13 : z3 ≠ z1) (h14 : z4 ≠ z1) :
    korepanovPentagonMat4Inv z1 z2 z3 z4 z5 * korepanovPentagonMat5Inv z1 z2 z3 z4 z5 =
      pentagonRightProd2 z1 z2 z3 z4 z5 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, korepanovPentagonMat4Inv, korepanovPentagonMat5Inv,
      pentagonRightProd2, lift02, lift01, korepanovInvMatrix] <;>
    field_simp [sub_ne_zero.mpr h13, sub_ne_zero.mpr h13.symm,
      sub_ne_zero.mpr h14, sub_ne_zero.mpr h14.symm] <;> ring

/-- **Korepanov's Matrix Pentagon Identity**: for vertex parameters satisfying $z_3 \neq z_1$,
$z_4 \neq z_1$, $z_4 \neq z_2$, $z_5 \neq z_2$, and $z_5 \neq z_3$,
$$a_{1345} a_{1235} a_{2345}^{-1} a_{1245}^{-1} a_{1234}^{-1} = I_3.$$ -/
theorem korepanov_pentagon_eq_one {K : Type*} [Field K] {z1 z2 z3 z4 z5 : K}
    (h13 : z3 ≠ z1) (h14 : z4 ≠ z1) (h24 : z4 ≠ z2) (h25 : z5 ≠ z2) (h35 : z5 ≠ z3) :
    korepanovPentagonMat1 z1 z2 z3 z4 z5 *
      korepanovPentagonMat2 z1 z2 z3 z4 z5 *
      korepanovPentagonMat3Inv z1 z2 z3 z4 z5 *
      korepanovPentagonMat4Inv z1 z2 z3 z4 z5 *
      korepanovPentagonMat5Inv z1 z2 z3 z4 z5 = 1 := by
  rw [Matrix.mul_assoc _ (korepanovPentagonMat4Inv z1 z2 z3 z4 z5),
    Matrix.mul_assoc (korepanovPentagonMat1 z1 z2 z3 z4 z5 * korepanovPentagonMat2 _ _ _ _ _),
    korepanovPentagonMat1_mul_mat2 h25 h35, korepanovPentagonMat4Inv_mul_mat5Inv h13 h14]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, pentagonLeftProd, korepanovPentagonMat3Inv,
      pentagonRightProd2, lift12, korepanovInvMatrix] <;>
    field_simp [sub_ne_zero.mpr h13, sub_ne_zero.mpr h13.symm, sub_ne_zero.mpr h14,
      sub_ne_zero.mpr h14.symm, sub_ne_zero.mpr h24, sub_ne_zero.mpr h24.symm,
      sub_ne_zero.mpr h25, sub_ne_zero.mpr h25.symm, sub_ne_zero.mpr h35,
      sub_ne_zero.mpr h35.symm] <;> ring

/-! ### Photography-method action on 1D projected triangle areas -/

/-- Step 1 of the 1D pentagon flip sequence: $a_{1234}^{-1}$ maps
$(z_3 - z_2, z_4 - z_3, z_5 - z_4)$ to $(z_4 - z_2, 0, z_5 - z_4)$. -/
theorem korepanovPentagonMat5Inv_mulVec_areas {K : Type*} [Field K] {z1 z2 z3 z4 z5 : K}
    (h13 : z3 ≠ z1) :
    korepanovPentagonMat5Inv z1 z2 z3 z4 z5 *ᵥ ![z3 - z2, z4 - z3, z5 - z4] =
      ![z4 - z2, 0, z5 - z4] := by
  ext i
  fin_cases i <;>
    simp [korepanovPentagonMat5Inv, lift01, korepanovInvMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] <;>
    field_simp [sub_ne_zero.mpr h13, sub_ne_zero.mpr h13.symm] <;> ring

/-- Step 2 of the 1D pentagon flip sequence: $a_{1245}^{-1}$ maps
$(z_4 - z_2, 0, z_5 - z_4)$ to $(z_5 - z_2, 0, 0)$. -/
theorem korepanovPentagonMat4Inv_mulVec_areas {K : Type*} [Field K] {z1 z2 z3 z4 z5 : K}
    (h14 : z4 ≠ z1) :
    korepanovPentagonMat4Inv z1 z2 z3 z4 z5 *ᵥ ![z4 - z2, 0, z5 - z4] =
      ![z5 - z2, 0, 0] := by
  ext i
  fin_cases i <;>
    simp [korepanovPentagonMat4Inv, lift02, korepanovInvMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] <;>
    field_simp [sub_ne_zero.mpr h14, sub_ne_zero.mpr h14.symm] <;> ring

/-- Step 3 of the 1D pentagon flip sequence: $a_{2345}^{-1}$ fixes $(z_5 - z_2, 0, 0)$. -/
theorem korepanovPentagonMat3Inv_mulVec_areas {K : Type*} [Field K] (z1 z2 z3 z4 z5 : K) :
    korepanovPentagonMat3Inv z1 z2 z3 z4 z5 *ᵥ ![z5 - z2, 0, 0] = ![z5 - z2, 0, 0] := by
  ext i
  fin_cases i <;>
    simp [korepanovPentagonMat3Inv, lift12, korepanovInvMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]

/-- Step 4 of the 1D pentagon flip sequence: $a_{1235}$ maps $(z_5 - z_2, 0, 0)$ to
$(z_3 - z_2, z_5 - z_3, 0)$. -/
theorem korepanovPentagonMat2_mulVec_areas {K : Type*} [Field K] {z1 z2 z3 z4 z5 : K}
    (h25 : z5 ≠ z2) :
    korepanovPentagonMat2 z1 z2 z3 z4 z5 *ᵥ ![z5 - z2, 0, 0] = ![z3 - z2, z5 - z3, 0] := by
  ext i
  fin_cases i <;>
    simp [korepanovPentagonMat2, lift01, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    field_simp [sub_ne_zero.mpr h25, sub_ne_zero.mpr h25.symm]; ring

/-- Step 5 of the 1D pentagon flip sequence: $a_{1345}$ maps $(z_3 - z_2, z_5 - z_3, 0)$ back to
$(z_3 - z_2, z_4 - z_3, z_5 - z_4)$. -/
theorem korepanovPentagonMat1_mulVec_areas {K : Type*} [Field K] {z1 z2 z3 z4 z5 : K}
    (h35 : z5 ≠ z3) :
    korepanovPentagonMat1 z1 z2 z3 z4 z5 *ᵥ ![z3 - z2, z5 - z3, 0] =
      ![z3 - z2, z4 - z3, z5 - z4] := by
  ext i
  fin_cases i <;>
    simp [korepanovPentagonMat1, lift12, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    field_simp [sub_ne_zero.mpr h35, sub_ne_zero.mpr h35.symm]; ring

/-- The pentagon product of Korepanov's five $3 \times 3$ flip matrices fixes the 1D projected
triangle area vector $(z_3 - z_2, z_4 - z_3, z_5 - z_4)$. -/
theorem korepanov_pentagon_mulVec_areas {K : Type*} [Field K] {z1 z2 z3 z4 z5 : K}
    (h13 : z3 ≠ z1) (h14 : z4 ≠ z1) (h25 : z5 ≠ z2) (h35 : z5 ≠ z3) :
    (korepanovPentagonMat1 z1 z2 z3 z4 z5 *
      korepanovPentagonMat2 z1 z2 z3 z4 z5 *
      korepanovPentagonMat3Inv z1 z2 z3 z4 z5 *
      korepanovPentagonMat4Inv z1 z2 z3 z4 z5 *
      korepanovPentagonMat5Inv z1 z2 z3 z4 z5) *ᵥ ![z3 - z2, z4 - z3, z5 - z4] =
      ![z3 - z2, z4 - z3, z5 - z4] := by
  simp only [← Matrix.mulVec_mulVec]
  rw [korepanovPentagonMat5Inv_mulVec_areas h13, korepanovPentagonMat4Inv_mulVec_areas h14,
    korepanovPentagonMat3Inv_mulVec_areas, korepanovPentagonMat2_mulVec_areas h25,
    korepanovPentagonMat1_mulVec_areas h35]

/-! ### Photography-method action on genuine 2D planar triangle areas -/

/-- Twice the signed area of the planar triangle with vertices `P, Q, R : K × K`. -/
def signedArea2D {K : Type*} [CommRing K] (P Q R : K × K) : K :=
  (Q.1 - P.1) * (R.2 - P.2) - (Q.2 - P.2) * (R.1 - P.1)

/-- Unfolding lemma for `signedArea2D`. -/
@[simp, grind =]
theorem signedArea2D_def {K : Type*} [CommRing K] (P Q R : K × K) :
    signedArea2D P Q R = (Q.1 - P.1) * (R.2 - P.2) - (Q.2 - P.2) * (R.1 - P.1) :=
  rfl

/-- Genuine 2D planar triangle-area transport under `korepanovMatrix`: for any four planar
points `P₁, P₂, P₃, P₄ : K × K` with `P₄.1 ≠ P₂.1`, `korepanovMatrix P₁.1 P₂.1 P₃.1 P₄.1`
maps `(signedArea2D P₁ P₂ P₄, signedArea2D P₂ P₃ P₄)` to
`(signedArea2D P₁ P₂ P₃, signedArea2D P₁ P₃ P₄)`. -/
theorem korepanovMatrix_mulVec_signedArea2D {K : Type*} [Field K]
    (P₁ P₂ P₃ P₄ : K × K) (h24 : P₄.1 ≠ P₂.1) :
    korepanovMatrix P₁.1 P₂.1 P₃.1 P₄.1 *ᵥ ![signedArea2D P₁ P₂ P₄, signedArea2D P₂ P₃ P₄] =
      ![signedArea2D P₁ P₂ P₃, signedArea2D P₁ P₃ P₄] := by
  ext i
  fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      korepanovMatrix_zero_zero, korepanovMatrix_zero_one, korepanovMatrix_one_zero,
      korepanovMatrix_one_one, signedArea2D_def] <;>
    field_simp [sub_ne_zero.mpr h24, sub_ne_zero.mpr h24.symm] <;> ring

/-- Genuine 2D planar triangle-area transport under `korepanovInvMatrix`: for any four planar
points `P₁, P₂, P₃, P₄ : K × K` with `P₃.1 ≠ P₁.1`, `korepanovInvMatrix P₁.1 P₂.1 P₃.1 P₄.1`
maps `(signedArea2D P₁ P₂ P₃, signedArea2D P₁ P₃ P₄)` to
`(signedArea2D P₁ P₂ P₄, signedArea2D P₂ P₃ P₄)`. -/
theorem korepanovInvMatrix_mulVec_signedArea2D {K : Type*} [Field K]
    (P₁ P₂ P₃ P₄ : K × K) (h13 : P₃.1 ≠ P₁.1) :
    korepanovInvMatrix P₁.1 P₂.1 P₃.1 P₄.1 *ᵥ
        ![signedArea2D P₁ P₂ P₃, signedArea2D P₁ P₃ P₄] =
      ![signedArea2D P₁ P₂ P₄, signedArea2D P₂ P₃ P₄] := by
  ext i
  fin_cases i <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      korepanovInvMatrix_eq_rowSwap, sub_zero, sub_self, korepanovMatrix_zero_zero,
      korepanovMatrix_zero_one, korepanovMatrix_one_zero, korepanovMatrix_one_one,
      signedArea2D_def] <;>
    field_simp [sub_ne_zero.mpr h13, sub_ne_zero.mpr h13.symm] <;> ring

private theorem lift01_mulVec {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K)
    (a b c : K) :
    lift01 M *ᵥ ![a, b, c] = ![(M *ᵥ ![a, b]) 0, (M *ᵥ ![a, b]) 1, c] := by
  ext i; fin_cases i <;> simp [lift01, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Fin.sum_univ_two]

private theorem lift02_mulVec {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K)
    (a b c : K) :
    lift02 M *ᵥ ![a, b, c] = ![(M *ᵥ ![a, c]) 0, b, (M *ᵥ ![a, c]) 1] := by
  ext i; fin_cases i <;> simp [lift02, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Fin.sum_univ_two]

private theorem lift12_mulVec {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K)
    (a b c : K) :
    lift12 M *ᵥ ![a, b, c] = ![a, (M *ᵥ ![b, c]) 0, (M *ᵥ ![b, c]) 1] := by
  ext i; fin_cases i <;> simp [lift12, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Fin.sum_univ_two]

/-- Step 1 of 2D planar area transport: `korepanovPentagonMat5Inv` maps
`(P₁P₂P₃, P₁P₃P₄, P₁P₄P₅)` to `(P₁P₂P₄, P₂P₃P₄, P₁P₄P₅)`. -/
theorem korepanovPentagonMat5Inv_mulVec_signedArea2D {K : Type*} [Field K]
    (P₁ P₂ P₃ P₄ P₅ : K × K) (h13 : P₃.1 ≠ P₁.1) :
    korepanovPentagonMat5Inv P₁.1 P₂.1 P₃.1 P₄.1 P₅.1 *ᵥ
        ![signedArea2D P₁ P₂ P₃, signedArea2D P₁ P₃ P₄, signedArea2D P₁ P₄ P₅] =
      ![signedArea2D P₁ P₂ P₄, signedArea2D P₂ P₃ P₄, signedArea2D P₁ P₄ P₅] := by
  rw [korepanovPentagonMat5Inv, lift01_mulVec,
    korepanovInvMatrix_mulVec_signedArea2D _ _ _ _ h13]; rfl

/-- Step 2 of 2D planar area transport: `korepanovPentagonMat4Inv` maps
`(P₁P₂P₄, P₂P₃P₄, P₁P₄P₅)` to `(P₁P₂P₅, P₂P₃P₄, P₂P₄P₅)`. -/
theorem korepanovPentagonMat4Inv_mulVec_signedArea2D {K : Type*} [Field K]
    (P₁ P₂ P₃ P₄ P₅ : K × K) (h14 : P₄.1 ≠ P₁.1) :
    korepanovPentagonMat4Inv P₁.1 P₂.1 P₃.1 P₄.1 P₅.1 *ᵥ
        ![signedArea2D P₁ P₂ P₄, signedArea2D P₂ P₃ P₄, signedArea2D P₁ P₄ P₅] =
      ![signedArea2D P₁ P₂ P₅, signedArea2D P₂ P₃ P₄, signedArea2D P₂ P₄ P₅] := by
  rw [korepanovPentagonMat4Inv, lift02_mulVec,
    korepanovInvMatrix_mulVec_signedArea2D _ _ _ _ h14]; rfl

/-- Step 3 of 2D planar area transport: `korepanovPentagonMat3Inv` maps
`(P₁P₂P₅, P₂P₃P₄, P₂P₄P₅)` to `(P₁P₂P₅, P₂P₃P₅, P₃P₄P₅)`. -/
theorem korepanovPentagonMat3Inv_mulVec_signedArea2D {K : Type*} [Field K]
    (P₁ P₂ P₃ P₄ P₅ : K × K) (h24 : P₄.1 ≠ P₂.1) :
    korepanovPentagonMat3Inv P₁.1 P₂.1 P₃.1 P₄.1 P₅.1 *ᵥ
        ![signedArea2D P₁ P₂ P₅, signedArea2D P₂ P₃ P₄, signedArea2D P₂ P₄ P₅] =
      ![signedArea2D P₁ P₂ P₅, signedArea2D P₂ P₃ P₅, signedArea2D P₃ P₄ P₅] := by
  rw [korepanovPentagonMat3Inv, lift12_mulVec,
    korepanovInvMatrix_mulVec_signedArea2D _ _ _ _ h24]; rfl

/-- Step 4 of 2D planar area transport: `korepanovPentagonMat2` maps
`(P₁P₂P₅, P₂P₃P₅, P₃P₄P₅)` to `(P₁P₂P₃, P₁P₃P₅, P₃P₄P₅)`. -/
theorem korepanovPentagonMat2_mulVec_signedArea2D {K : Type*} [Field K]
    (P₁ P₂ P₃ P₄ P₅ : K × K) (h25 : P₅.1 ≠ P₂.1) :
    korepanovPentagonMat2 P₁.1 P₂.1 P₃.1 P₄.1 P₅.1 *ᵥ
        ![signedArea2D P₁ P₂ P₅, signedArea2D P₂ P₃ P₅, signedArea2D P₃ P₄ P₅] =
      ![signedArea2D P₁ P₂ P₃, signedArea2D P₁ P₃ P₅, signedArea2D P₃ P₄ P₅] := by
  rw [korepanovPentagonMat2, lift01_mulVec, korepanovMatrix_mulVec_signedArea2D _ _ _ _ h25]; rfl

/-- Step 5 of 2D planar area transport: `korepanovPentagonMat1` maps
`(P₁P₂P₃, P₁P₃P₅, P₃P₄P₅)` back to `(P₁P₂P₃, P₁P₃P₄, P₁P₄P₅)`. -/
theorem korepanovPentagonMat1_mulVec_signedArea2D {K : Type*} [Field K]
    (P₁ P₂ P₃ P₄ P₅ : K × K) (h35 : P₅.1 ≠ P₃.1) :
    korepanovPentagonMat1 P₁.1 P₂.1 P₃.1 P₄.1 P₅.1 *ᵥ
        ![signedArea2D P₁ P₂ P₃, signedArea2D P₁ P₃ P₅, signedArea2D P₃ P₄ P₅] =
      ![signedArea2D P₁ P₂ P₃, signedArea2D P₁ P₃ P₄, signedArea2D P₁ P₄ P₅] := by
  rw [korepanovPentagonMat1, lift12_mulVec, korepanovMatrix_mulVec_signedArea2D _ _ _ _ h35]; rfl

/-- The five-fold product of Korepanov's $3 \times 3$ flip matrices fixes the genuine 2D planar
triangle area triple `(signedArea2D P₁ P₂ P₃, signedArea2D P₁ P₃ P₄, signedArea2D P₁ P₄ P₅)` by
transporting it across all five intermediate triangulations of `P₁ P₂ P₃ P₄ P₅`. -/
theorem korepanov_pentagon_mulVec_signedArea2D {K : Type*} [Field K]
    (P₁ P₂ P₃ P₄ P₅ : K × K)
    (h13 : P₃.1 ≠ P₁.1) (h14 : P₄.1 ≠ P₁.1) (h24 : P₄.1 ≠ P₂.1)
    (h25 : P₅.1 ≠ P₂.1) (h35 : P₅.1 ≠ P₃.1) :
    (korepanovPentagonMat1 P₁.1 P₂.1 P₃.1 P₄.1 P₅.1 *
      korepanovPentagonMat2 P₁.1 P₂.1 P₃.1 P₄.1 P₅.1 *
      korepanovPentagonMat3Inv P₁.1 P₂.1 P₃.1 P₄.1 P₅.1 *
      korepanovPentagonMat4Inv P₁.1 P₂.1 P₃.1 P₄.1 P₅.1 *
      korepanovPentagonMat5Inv P₁.1 P₂.1 P₃.1 P₄.1 P₅.1) *ᵥ
        ![signedArea2D P₁ P₂ P₃, signedArea2D P₁ P₃ P₄, signedArea2D P₁ P₄ P₅] =
      ![signedArea2D P₁ P₂ P₃, signedArea2D P₁ P₃ P₄, signedArea2D P₁ P₄ P₅] := by
  simp only [← Matrix.mulVec_mulVec]
  rw [korepanovPentagonMat5Inv_mulVec_signedArea2D P₁ P₂ P₃ P₄ P₅ h13,
    korepanovPentagonMat4Inv_mulVec_signedArea2D P₁ P₂ P₃ P₄ P₅ h14,
    korepanovPentagonMat3Inv_mulVec_signedArea2D P₁ P₂ P₃ P₄ P₅ h24,
    korepanovPentagonMat2_mulVec_signedArea2D P₁ P₂ P₃ P₄ P₅ h25,
    korepanovPentagonMat1_mulVec_signedArea2D P₁ P₂ P₃ P₄ P₅ h35]

/-- Non-degeneracy witness in `ℚ × ℚ`: `(0, 0), (2, 0), (3, 2), (1, 4), (-1, 2)` satisfies all
five distinct-x-coordinate conditions and has strictly positive signed triangle areas on every
triangle of all five intermediate triangulations. -/
theorem exists_planar_pentagon_pos_areas :
    ∃ P₁ P₂ P₃ P₄ P₅ : ℚ × ℚ,
      P₃.1 ≠ P₁.1 ∧ P₄.1 ≠ P₁.1 ∧ P₄.1 ≠ P₂.1 ∧ P₅.1 ≠ P₂.1 ∧ P₅.1 ≠ P₃.1 ∧
      0 < signedArea2D P₁ P₂ P₃ ∧ 0 < signedArea2D P₁ P₃ P₄ ∧ 0 < signedArea2D P₁ P₄ P₅ ∧
      0 < signedArea2D P₁ P₂ P₄ ∧ 0 < signedArea2D P₂ P₃ P₄ ∧
      0 < signedArea2D P₁ P₂ P₅ ∧ 0 < signedArea2D P₂ P₄ P₅ ∧
      0 < signedArea2D P₂ P₃ P₅ ∧ 0 < signedArea2D P₃ P₄ P₅ ∧
      0 < signedArea2D P₁ P₃ P₅ := by
  refine ⟨(0, 0), (2, 0), (3, 2), (1, 4), (-1, 2), ?_⟩
  simp [signedArea2D_def]
  norm_num

end

end Papers.arxiv_2305_11945
