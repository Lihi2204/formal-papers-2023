module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bharat Kumar, Deepmala, and A. K. Das, "More on Projected Type Iteration Method and Linear
Complementarity Problem", arXiv:2305.05341 (arXiv:2305.05341v1),
https://arxiv.org/abs/2305.05341. Original paper copyright (c) 2023 Bharat Kumar, Deepmala,
and A. K. Das, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.HMatrixSplitting

/-!
# Preliminaries for Projected-Type Iteration Methods and Linear Complementarity

This module formalizes the foundational inequalities, matrix classes, splitting notions, and
spectral lemmas used in the projected-type iteration framework on finite-dimensional real spaces,
building directly on `PaperLib.LinearAlgebra.Matrix.HMatrix` and
`PaperLib.LinearAlgebra.Matrix.HMatrixSplitting`:

1. **Entrywise absolute value and vector triangle inequalities**: `mat_abs_add_le`,
   `mat_abs_mul_le`, `vec_abs_add_le`, and `abs_vec_abs_sub_le`.
2. **Comparison matrices and nonsingular M-, H-, and H₊-matrix characterizations**:
   `isNonsingularMMatrix_iff_inverse`, `isNonsingularMMatrix_of_isZMatrix_of_le`, and
   `entrywiseAbs_inv_le_inv_comparisonMatrix_of_isHMatrix`.
3. **Complementarity-equivalence lemma**: `nonneg_and_mul_eq_zero_iff_add_eq_abs_sub` and
   `nonneg_and_dotProduct_eq_zero_iff_add_eq_abs_sub`.
4. **Spectral radius monotonicity, M-splittings, H-compatible splittings, and Collatz–Wielandt
   bounds**: `perronRoot_le_of_isEntrywiseNonneg_of_le`,
   `spectralRadius_le_of_isEntrywiseNonneg_of_le`, `perronRoot_inv_mul_lt_one_of_isMSplitting`,
   `spectralRadius_inv_mul_lt_one_of_isMSplitting`,
   `isHSplitting_of_isHMatrix_of_isHCompatibleSplitting`,
   `exists_isHSplitting_not_isHCompatibleSplitting`, `perronRoot_le_of_pos_mulVec_le`,
   `spectralRadius_le_of_pos_mulVec_le`, `perronRoot_lt_one_of_pos_mulVec_lt`, and
   `spectralRadius_lt_one_of_pos_mulVec_lt`.

## Main declarations

* `Papers.arxiv_2305_05341.mat_abs_add_le`,
  `Papers.arxiv_2305_05341.mat_abs_mul_le`,
  `Papers.arxiv_2305_05341.vec_abs_add_le`,
  `Papers.arxiv_2305_05341.abs_vec_abs_sub_le`.
* `Papers.arxiv_2305_05341.isNonsingularMMatrix_iff_inverse`,
  `Papers.arxiv_2305_05341.nonneg_and_mul_eq_zero_iff_add_eq_abs_sub`,
  `Papers.arxiv_2305_05341.nonneg_and_dotProduct_eq_zero_iff_add_eq_abs_sub`.
* `Papers.arxiv_2305_05341.isNonsingularMMatrix_of_isZMatrix_of_le`,
  `Papers.arxiv_2305_05341.entrywiseAbs_inv_le_inv_comparisonMatrix_of_isHMatrix`,
  `Papers.arxiv_2305_05341.perronRoot_le_of_isEntrywiseNonneg_of_le`,
  `Papers.arxiv_2305_05341.spectralRadius_le_of_isEntrywiseNonneg_of_le`.
* `Papers.arxiv_2305_05341.perronRoot_inv_mul_lt_one_of_isMSplitting`,
  `Papers.arxiv_2305_05341.spectralRadius_inv_mul_lt_one_of_isMSplitting`,
  `Papers.arxiv_2305_05341.isHSplitting_of_isHMatrix_of_isHCompatibleSplitting`,
  `Papers.arxiv_2305_05341.exists_isHSplitting_not_isHCompatibleSplitting`.
* `Papers.arxiv_2305_05341.perronRoot_le_of_pos_mulVec_le`,
  `Papers.arxiv_2305_05341.spectralRadius_le_of_pos_mulVec_le`,
  `Papers.arxiv_2305_05341.perronRoot_lt_one_of_pos_mulVec_lt`,
  `Papers.arxiv_2305_05341.spectralRadius_lt_one_of_pos_mulVec_lt`.

## Source correspondence

Corresponds to Section 2 of `main.tex`
(`arXiv:2305.05341v1`):
* Lines 94–97 (Entrywise order, `|A|`, nonnegativity): `Matrix.IsEntrywiseNonneg`,
  `Matrix.entrywiseAbs`, `Matrix.entrywiseAbs_nonneg`,
  `Matrix.entrywiseAbs_eq_self_iff_isEntrywiseNonneg`.
* `\label{defn0}` (lines 99–101): `mat_abs_add_le`, `mat_abs_mul_le`, `vec_abs_add_le`,
  `abs_vec_abs_sub_le`.
* Lines 103–108 (`P`-matrices and comparison matrices): `Matrix.IsPMatrix`,
  `Matrix.comparisonMatrix`.
* `\label{def1}` (lines 110–113): `Matrix.IsZMatrix`, `Matrix.IsNonsingularMMatrix`,
  `isNonsingularMMatrix_iff_inverse`, `Matrix.IsHMatrix`, `Matrix.IsHPlusMatrix`.
* `\label{def2}` (lines 114–116): `Matrix.IsMSplitting`, `Matrix.IsHSplitting`,
  `Matrix.IsHCompatibleSplitting`.
* `\label{lem0}` (lines 117–119): `nonneg_and_dotProduct_eq_zero_iff_add_eq_abs_sub`.
* `\label{lem1}` (lines 120–124): `isNonsingularMMatrix_of_isZMatrix_of_le`,
  `entrywiseAbs_inv_le_inv_comparisonMatrix_of_isHMatrix`,
  `perronRoot_le_of_isEntrywiseNonneg_of_le` (with `A.IsEntrywiseNonneg` repair).
* `\label{lem2}` (lines 125–127): `perronRoot_inv_mul_lt_one_of_isMSplitting`,
  `spectralRadius_inv_mul_lt_one_of_isMSplitting`.
* `\label{lem3}` (lines 128–129): `isHSplitting_of_isHMatrix_of_isHCompatibleSplitting`,
  `exists_isHSplitting_not_isHCompatibleSplitting`.
* `\label{lem4}` (lines 130–132): `perronRoot_le_of_pos_mulVec_le`,
  `perronRoot_lt_one_of_pos_mulVec_lt`, `spectralRadius_le_of_pos_mulVec_le`,
  `spectralRadius_lt_one_of_pos_mulVec_lt`.

## Formalization Notes

* Line 123 (`\label{lem1}` part 3) states `A ≤ B → ρ(A) ≤ ρ(B)` without requiring entrywise
  nonnegativity `A ≥ 0` (or `|A| ≤ B`). The repaired lemma here requires `A.IsEntrywiseNonneg`;
  the counterexample on symmetric nonsingular M-matrices is formalized in
  `Papers/arxiv_2305_05341/Errata.lean`.
-/

public section

namespace Papers.arxiv_2305_05341

open Matrix
open scoped ENNReal

/-! ### 1. Matrix and vector absolute-value inequalities -/

section AbsInequalities

variable {m n p : Type*}

/-- Entrywise matrix triangle inequality `|A + B| ≤ |A| + |B|`. -/
theorem mat_abs_add_le (A B : Matrix m n ℝ) (i : m) (j : n) :
    (A + B).entrywiseAbs i j ≤ (A.entrywiseAbs + B.entrywiseAbs) i j :=
  Matrix.entrywiseAbs_add_le A B i j

/-- Entrywise matrix submultiplicativity `|A * B| ≤ |A| * |B|`. -/
theorem mat_abs_mul_le [Fintype n] (A : Matrix m n ℝ) (B : Matrix n p ℝ) (i : m) (j : p) :
    (A * B).entrywiseAbs i j ≤ (A.entrywiseAbs * B.entrywiseAbs) i j :=
  Matrix.entrywiseAbs_mul_le A B i j

/-- Coordinatewise vector triangle inequality `|x + y| ≤ |x| + |y|`. -/
theorem vec_abs_add_le {ι : Type*} (x y : ι → ℝ) (i : ι) :
    |x + y| i ≤ (|x| + |y|) i :=
  abs_add_le (x i) (y i)

/-- Coordinatewise reverse vector triangle inequality `||x| - |y|| ≤ |x - y|`. -/
theorem abs_vec_abs_sub_le {ι : Type*} (x y : ι → ℝ) (i : ι) :
    |(|x| - |y|)| i ≤ |x - y| i :=
  abs_abs_sub_abs_le_abs_sub (x i) (y i)

end AbsInequalities

/-! ### 2. Scalar and vector complementarity characterization -/

section ComplementarityChar

/-- Scalar complementarity equivalence: `0 ≤ a`, `0 ≤ b`, and `a * b = 0` hold if and only if
`a + b = |a - b|`. -/
theorem nonneg_and_mul_eq_zero_iff_add_eq_abs_sub {a b : ℝ} :
    (0 ≤ a ∧ 0 ≤ b ∧ a * b = 0) ↔ a + b = |a - b| := by
  constructor
  · rintro ⟨ha, hb, hab⟩
    rcases mul_eq_zero.mp hab with rfl | rfl
    · simp [abs_of_nonneg hb]
    · simp [abs_of_nonneg ha]
  · intro heq
    have h1 : a - b ≤ a + b := heq ▸ le_abs_self (a - b)
    have h2 : -(a - b) ≤ a + b := heq ▸ neg_le_abs (a - b)
    have ha : 0 ≤ a := by linarith
    have hb : 0 ≤ b := by linarith
    have hsq : (a + b) ^ 2 = (a - b) ^ 2 := by
      calc
        (a + b) ^ 2 = |a - b| ^ 2 := by rw [heq]
        _ = (a - b) ^ 2 := sq_abs (a - b)
    have hab : a * b = 0 := by linarith
    exact ⟨ha, hb, hab⟩

/-- Vector complementarity equivalence on a finite index type: `x ≥ 0`, `y ≥ 0`, and `x ⬝ᵥ y = 0`
hold if and only if `x + y = |x - y|`. -/
theorem nonneg_and_dotProduct_eq_zero_iff_add_eq_abs_sub {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    ((∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ y i) ∧ x ⬝ᵥ y = 0) ↔ x + y = |x - y| := by
  constructor
  · rintro ⟨hx, hy, hdot⟩
    have hterm : ∀ i : ι, x i * y i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hx j) (hy j)).mp hdot i
        (Finset.mem_univ i)
    ext i
    exact (nonneg_and_mul_eq_zero_iff_add_eq_abs_sub).mp ⟨hx i, hy i, hterm i⟩
  · intro heq
    have hcoord : ∀ i : ι, 0 ≤ x i ∧ 0 ≤ y i ∧ x i * y i = 0 := fun i ↦
      (nonneg_and_mul_eq_zero_iff_add_eq_abs_sub).mpr (by simpa [Pi.abs_apply] using congrFun heq i)
    refine ⟨fun i ↦ (hcoord i).1, fun i ↦ (hcoord i).2.1, ?_⟩
    exact Finset.sum_eq_zero fun i _ ↦ (hcoord i).2.2

end ComplementarityChar

/-! ### 3. Comparison matrices, domination, and spectral-radius lemmas -/

section ComparisonAndSpectral

section Decidable

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Nonsingular M-matrix characterization: `A` is a nonsingular M-matrix iff it is an invertible
Z-matrix with entrywise nonnegative inverse `A⁻¹ ≥ 0`. -/
theorem isNonsingularMMatrix_iff_inverse {A : Matrix ι ι ℝ} :
    A.IsNonsingularMMatrix ↔ A.IsZMatrix ∧ IsUnit A ∧ A⁻¹.IsEntrywiseNonneg :=
  Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isUnit_and_inv_nonneg

/-- Z-matrix domination: if `A` is a nonsingular M-matrix, `B` is a Z-matrix, and `A ≤ B`
entrywise, then `B` is a nonsingular M-matrix. -/
theorem isNonsingularMMatrix_of_isZMatrix_of_le {A B : Matrix ι ι ℝ}
    (hA : A.IsNonsingularMMatrix) (hB : B.IsZMatrix) (hAB : ∀ i j, A i j ≤ B i j) :
    B.IsNonsingularMMatrix :=
  hA.of_isZMatrix_of_le hB hAB

/-- Ostrowski's inverse comparison inequality: if `A` is an H-matrix, then `|A⁻¹| ≤ ⟨A⟩⁻¹`
entrywise. -/
theorem entrywiseAbs_inv_le_inv_comparisonMatrix_of_isHMatrix {A : Matrix ι ι ℝ} (hA : A.IsHMatrix)
    (i j : ι) : A⁻¹.entrywiseAbs i j ≤ A.comparisonMatrix⁻¹ i j :=
  hA.entrywiseAbs_inv_le i j

/-- If `A` is a nonsingular M-matrix and `A = M - N` is an M-splitting, then
`perronRoot (M⁻¹ * N) < 1`. -/
theorem perronRoot_inv_mul_lt_one_of_isMSplitting {A M N : Matrix ι ι ℝ}
    (hA : A.IsNonsingularMMatrix) (hsplit : A.IsMSplitting M N) :
    perronRoot (M⁻¹ * N) < 1 :=
  hA.perronRoot_inv_mul_lt_one_of_isMSplitting hsplit

/-- Complex spectral-radius form of M-splitting convergence: `spectralRadius ℂ ((M⁻¹ * N).map
Complex.ofReal) < 1`. -/
theorem spectralRadius_inv_mul_lt_one_of_isMSplitting {A M N : Matrix ι ι ℝ}
    (hA : A.IsNonsingularMMatrix) (hsplit : A.IsMSplitting M N) :
    spectralRadius ℂ ((M⁻¹ * N).map Complex.ofReal) < 1 := by
  rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot]
  exact ENNReal.ofReal_lt_one.mpr (perronRoot_inv_mul_lt_one_of_isMSplitting hA hsplit)

/-- Every H-compatible splitting of an H-matrix is an H-splitting. -/
theorem isHSplitting_of_isHMatrix_of_isHCompatibleSplitting {A M N : Matrix ι ι ℝ}
    (hA : A.IsHMatrix) (hcompat : A.IsHCompatibleSplitting M N) : A.IsHSplitting M N :=
  hA.isHSplitting_of_isHCompatibleSplitting hcompat

/-- The converse of H-compatible-implies-H-splitting fails: there exist `2 × 2` real matrices with
an H-splitting of an H₊-matrix that is not H-compatible. -/
theorem exists_isHSplitting_not_isHCompatibleSplitting :
    ∃ A M N : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsHPlusMatrix ∧ A.IsHSplitting M N ∧ ¬ A.IsHCompatibleSplitting M N :=
  Matrix.exists_isHSplitting_not_isHCompatibleSplitting_finTwo

end Decidable

section SpectralOrder

variable {ι : Type*} [Fintype ι]

/-- Repaired spectral-radius monotonicity: if `A` is entrywise nonnegative and `A ≤ B` entrywise,
then `perronRoot A ≤ perronRoot B`. -/
theorem perronRoot_le_of_isEntrywiseNonneg_of_le {A B : Matrix ι ι ℝ} (hA : A.IsEntrywiseNonneg)
    (hAB : ∀ i j, A i j ≤ B i j) : perronRoot A ≤ perronRoot B :=
  Matrix.perronRoot_le_of_entrywise_le hA hAB

/-- Complex spectral-radius form of entrywise nonnegative monotonicity: if `A` is entrywise
nonnegative and `A ≤ B` entrywise, then
`spectralRadius ℂ (A.map Complex.ofReal) ≤ spectralRadius ℂ (B.map Complex.ofReal)`. -/
theorem spectralRadius_le_of_isEntrywiseNonneg_of_le {A B : Matrix ι ι ℝ}
    (hA : A.IsEntrywiseNonneg) (hAB : ∀ i j, A i j ≤ B i j) :
    spectralRadius ℂ (A.map Complex.ofReal) ≤ spectralRadius ℂ (B.map Complex.ofReal) := by
  rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot,
    ← spectralRadius_map_ofReal_eq_ofReal_perronRoot]
  exact ENNReal.ofReal_le_ofReal (perronRoot_le_of_isEntrywiseNonneg_of_le hA hAB)

/-- Positive-vector spectral-radius upper bound: if `L ≥ 0`, `v > 0`, `α₁ > 0`, and
`L *ᵥ v ≤ α₁ • v`, then `perronRoot L ≤ α₁`. -/
theorem perronRoot_le_of_pos_mulVec_le {L : Matrix ι ι ℝ} (hL : L.IsEntrywiseNonneg)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) {α₁ : ℝ} (hα : 0 < α₁)
    (hLv : ∀ i, (L *ᵥ v) i ≤ α₁ * v i) : perronRoot L ≤ α₁ :=
  Matrix.perronRoot_le_of_exists_pos_mulVec_le hL hv hα hLv

/-- Complex spectral-radius form of positive-vector domination:
`spectralRadius ℂ (L.map Complex.ofReal) ≤ ENNReal.ofReal α₁`. -/
theorem spectralRadius_le_of_pos_mulVec_le {L : Matrix ι ι ℝ} (hL : L.IsEntrywiseNonneg)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) {α₁ : ℝ} (hα : 0 < α₁)
    (hLv : ∀ i, (L *ᵥ v) i ≤ α₁ * v i) :
    spectralRadius ℂ (L.map Complex.ofReal) ≤ ENNReal.ofReal α₁ := by
  rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot]
  exact ENNReal.ofReal_le_ofReal (perronRoot_le_of_pos_mulVec_le hL hv hα hLv)

/-- Strict positive-vector spectral-radius bound: if `L ≥ 0`, `v > 0`, and `L *ᵥ v < v`, then
`perronRoot L < 1`. -/
theorem perronRoot_lt_one_of_pos_mulVec_lt {L : Matrix ι ι ℝ} (hL : L.IsEntrywiseNonneg)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) (hLv : ∀ i, (L *ᵥ v) i < v i) : perronRoot L < 1 :=
  Matrix.perronRoot_lt_one_of_exists_pos_mulVec_lt hL hv hLv

/-- Complex spectral-radius form of strict positive-vector domination:
`spectralRadius ℂ (L.map Complex.ofReal) < 1`. -/
theorem spectralRadius_lt_one_of_pos_mulVec_lt {L : Matrix ι ι ℝ} (hL : L.IsEntrywiseNonneg)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) (hLv : ∀ i, (L *ᵥ v) i < v i) :
    spectralRadius ℂ (L.map Complex.ofReal) < 1 := by
  rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot]
  exact ENNReal.ofReal_lt_one.mpr (perronRoot_lt_one_of_pos_mulVec_lt hL hv hLv)

end SpectralOrder

end ComparisonAndSpectral

end Papers.arxiv_2305_05341
