module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amrita Mandal, Bibhas Adhikari, "A
   characterization of orthogonal permutative matrices of order 4", arXiv:2303.06467v1,
   https://arxiv.org/abs/2303.06467v1, DOI: https://doi.org/10.1016/j.laa.2022.08.032. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06467.Defs
public import PaperLib.LinearAlgebra.Matrix.Permutative.Grover

/-!
# Symbolic Reduction, Polynomial Varieties, and Soundness for Order-4 OPMs

Reduced Latin-square four-permutation patterns, commutative-ring backward soundness for all twelve
parametric subfamilies `𝒳_j, 𝒴_j, 𝒵_j` and full families `𝒳, 𝒴, 𝒵`, polynomial variety
characterizations over integral domains of characteristic not `2`, and repeated-entry row
multiplicity reductions over characteristic-zero fields for Mandal and Adhikari, *A
characterization of orthogonal permutative matrices of order 4* (`arXiv:2303.06467`, Section 2),
all proved under standard Lean axioms.

## Main declarations

- Reduced four-permutation matrix patterns and conjugation bridges:
  `matPatternK`, `matPatternK_def`, `matPatternK_eq`,
  `matPatternX`, `matPatternX_def`, `matPatternX_eq`,
  `matPatternY`, `matPatternY_def`, `matPatternY_eq`,
  `matPatternZ`, `matPatternZ_def`, `matPatternZ_eq`,
  `matPatternY_eq_conj_matPatternX`, `matPatternZ_eq_conj_matPatternX`,
  `opmMatMPlus_eq_matPatternX`, `opmMatMMinus_eq_matPatternX`,
  `opmMatNPlus_eq_matPatternX`, `opmMatNMinus_eq_matPatternX`.
- Commutative-ring backward soundness:
  `isOrthogonalPermutative_of_mem_opmFourX₁`, `isOrthogonalPermutative_of_mem_opmFourX₂`,
  `isOrthogonalPermutative_of_mem_opmFourX₃`, `isOrthogonalPermutative_of_mem_opmFourX₄`,
  `isOrthogonalPermutative_of_mem_opmFourXSub`, `isOrthogonalPermutative_of_mem_opmFourYSub`,
  `isOrthogonalPermutative_of_mem_opmFourZSub`, `isOrthogonalPermutative_of_mem_opmFourX`,
  `isOrthogonalPermutative_of_mem_opmFourY`, `isOrthogonalPermutative_of_mem_opmFourZ`.
- Polynomial varieties and orthogonality equivalences:
  `varietyX_iff`, `varietyY_iff`, `varietyZ_iff`, `exists_varietyX_of_mem_opmFourXSub`,
  `matPatternX_mem_opmFourXSub_of_variety`, `matPatternY_mem_opmFourYSub_of_variety`,
  `matPatternZ_mem_opmFourZSub_of_variety`,
  `matPatternX_mem_orthogonalGroup_iff_variety`, `matPatternY_mem_orthogonalGroup_iff_variety`,
  `matPatternZ_mem_orthogonalGroup_iff_variety`,
  `matPatternX_mem_orthogonalGroup_iff_mem_opmFourXSub`,
  `matPatternY_mem_orthogonalGroup_iff_mem_opmFourYSub`,
  `matPatternZ_mem_orthogonalGroup_iff_mem_opmFourZSub`,
  `matPatternK_mem_opmFourX_of_orthogonal`, `mem_opmFourXYZ_of_sum_disjoint_perm`.
- Marginal column-sum identities and repeated-entry row reductions over `[Field K] [CharZero K]`:
  `col_sum_sq_of_isOrthogonalPermutative`, `col_sum_eq_row_sum_of_isOrthogonalPermutative`,
  `not_isOrthogonalPermutative_of_row_zero_const`, `sum_disjoint_of_row_three_one`,
  `not_isOrthogonalPermutative_of_row_two_two`, `sum_disjoint_of_row_two_one_one`,
  `exists_sum_disjoint_perm_of_not_injective_row_zero`.

## Source correspondence

Corresponds to `main.tex`, Section 2 (lines 247–335):
- `\label{eqn:matrix x,y,z}`: `matPatternK`, `matPatternX`, `matPatternY`, `matPatternZ`, and
  their explicit `4 × 4` entry formulas.
- `\label{eqn:variety x}`, `\label{eqn:x1to4}`: `varietyX_iff`,
  `matPatternX_mem_orthogonalGroup_iff_variety`,
  `matPatternX_mem_orthogonalGroup_iff_mem_opmFourXSub`,
  `isOrthogonalPermutative_of_mem_opmFourXSub`, `isOrthogonalPermutative_of_mem_opmFourX`.
- `\label{eqn:variety y}`, `\label{eqn:y1to4}`: `varietyY_iff`,
  `matPatternY_mem_orthogonalGroup_iff_variety`,
  `matPatternY_mem_orthogonalGroup_iff_mem_opmFourYSub`,
  `isOrthogonalPermutative_of_mem_opmFourYSub`, `isOrthogonalPermutative_of_mem_opmFourY`.
- `\label{eqn:variety z}`, `\label{eqn:z1to4}`: `varietyZ_iff`,
  `matPatternZ_mem_orthogonalGroup_iff_variety`,
  `matPatternZ_mem_orthogonalGroup_iff_mem_opmFourZSub`,
  `isOrthogonalPermutative_of_mem_opmFourZSub`, `isOrthogonalPermutative_of_mem_opmFourZ`.
- Repeated-entry column/row cases in the proof of `\label{thm1}` (lines 332–335):
  `not_isOrthogonalPermutative_of_row_zero_const`, `sum_disjoint_of_row_three_one`,
  `not_isOrthogonalPermutative_of_row_two_two`, `sum_disjoint_of_row_two_one_one`,
  `exists_sum_disjoint_perm_of_not_injective_row_zero`.
-/

public section

namespace Papers.arxiv_2303_06467

open Matrix

/-! ### 1. Reduced Latin-square four-permutation patterns -/

section SemiringPatterns

variable {R : Type*} [Semiring R]

/-- Reduced Klein four-group matrix pattern
`x • 1 + y • P_{(12)(34)} + z • P_{(13)(24)} + w • P_{(14)(23)}`. -/
def matPatternK (x y z w : R) : Matrix (Fin 4) (Fin 4) R :=
  x • (1 : Matrix (Fin 4) (Fin 4) R) + y • permFour12_34.permMatrix R +
    z • permFour13_24.permMatrix R + w • permFour14_23.permMatrix R

/-- Reduced Latin-square matrix pattern
`x • P_{(34)} + y • P_{(12)} + z • P_{(13)(24)} + w • P_{(14)(23)}`. -/
def matPatternX (x y z w : R) : Matrix (Fin 4) (Fin 4) R :=
  x • permFour34.permMatrix R + y • permFour12.permMatrix R +
    z • permFour13_24.permMatrix R + w • permFour14_23.permMatrix R

/-- Reduced Latin-square matrix pattern
`x • P_{(24)} + y • P_{(12)(34)} + z • P_{(13)} + w • P_{(14)(23)}`. -/
def matPatternY (x y z w : R) : Matrix (Fin 4) (Fin 4) R :=
  x • permFour24.permMatrix R + y • permFour12_34.permMatrix R +
    z • permFour13.permMatrix R + w • permFour14_23.permMatrix R

/-- Reduced Latin-square matrix pattern
`x • P_{(23)} + y • P_{(12)(34)} + z • P_{(13)(24)} + w • P_{(14)}`. -/
def matPatternZ (x y z w : R) : Matrix (Fin 4) (Fin 4) R :=
  x • permFour23.permMatrix R + y • permFour12_34.permMatrix R +
    z • permFour13_24.permMatrix R + w • permFour14.permMatrix R

theorem matPatternK_def (x y z w : R) :
    matPatternK x y z w = x • (1 : Matrix (Fin 4) (Fin 4) R) + y • permFour12_34.permMatrix R +
      z • permFour13_24.permMatrix R + w • permFour14_23.permMatrix R := by rfl

theorem matPatternX_def (x y z w : R) :
    matPatternX x y z w = x • permFour34.permMatrix R + y • permFour12.permMatrix R +
      z • permFour13_24.permMatrix R + w • permFour14_23.permMatrix R := by rfl

theorem matPatternY_def (x y z w : R) :
    matPatternY x y z w = x • permFour24.permMatrix R + y • permFour12_34.permMatrix R +
      z • permFour13.permMatrix R + w • permFour14_23.permMatrix R := by rfl

theorem matPatternZ_def (x y z w : R) :
    matPatternZ x y z w = x • permFour23.permMatrix R + y • permFour12_34.permMatrix R +
      z • permFour13_24.permMatrix R + w • permFour14.permMatrix R := by rfl

/-- Explicit `4 × 4` entry representation of `matPatternK x y z w`. -/
theorem matPatternK_eq (x y z w : R) :
    matPatternK x y z w =
      Matrix.of ![![x, y, z, w], ![y, x, w, z], ![z, w, x, y], ![w, z, y, x]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matPatternK]

/-- Explicit `4 × 4` entry representation of `matPatternX x y z w`. -/
theorem matPatternX_eq (x y z w : R) :
    matPatternX x y z w =
      Matrix.of ![![x, y, z, w], ![y, x, w, z], ![z, w, y, x], ![w, z, x, y]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matPatternX]

/-- Explicit `4 × 4` entry representation of `matPatternY x y z w`. -/
theorem matPatternY_eq (x y z w : R) :
    matPatternY x y z w =
      Matrix.of ![![x, y, z, w], ![y, z, w, x], ![z, w, x, y], ![w, x, y, z]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matPatternY]

/-- Explicit `4 × 4` entry representation of `matPatternZ x y z w`. -/
theorem matPatternZ_eq (x y z w : R) :
    matPatternZ x y z w =
      Matrix.of ![![x, y, z, w], ![y, w, x, z], ![z, x, w, y], ![w, z, y, x]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matPatternZ]

/-- Conjugation relation `matPatternY x y z w = P_{(23)} (matPatternX x z y w) P_{(23)}`. -/
theorem matPatternY_eq_conj_matPatternX (x y z w : R) :
    matPatternY x y z w =
      permFour23.permMatrix R * matPatternX x z y w * permFour23.permMatrix R := by
  ext i j
  rw [mul_permMatrix_apply, permMatrix_mul_apply, permFour23_symm]
  fin_cases i <;> fin_cases j <;> simp [matPatternY_eq, matPatternX_eq]

/-- Conjugation relation `matPatternZ x y z w = P_{(24)} (matPatternX x w z y) P_{(24)}`. -/
theorem matPatternZ_eq_conj_matPatternX (x y z w : R) :
    matPatternZ x y z w =
      permFour24.permMatrix R * matPatternX x w z y * permFour24.permMatrix R := by
  ext i j
  rw [mul_permMatrix_apply, permMatrix_mul_apply, permFour24_symm]
  fin_cases i <;> fin_cases j <;> simp [matPatternZ_eq, matPatternX_eq]

private lemma permFour23_mul_self : permFour23 * permFour23 = (1 : Equiv.Perm (Fin 4)) := by
  ext i; fin_cases i <;> simp

private lemma permFour24_mul_self : permFour24 * permFour24 = (1 : Equiv.Perm (Fin 4)) := by
  ext i; fin_cases i <;> simp

private lemma permFour34_mul_self : permFour34 * permFour34 = (1 : Equiv.Perm (Fin 4)) := by
  ext i; fin_cases i <;> simp

/-- Involutivity of `P_{(23)}` as a `4 × 4` permutation matrix. -/
theorem permFour23_permMatrix_mul_self :
    permFour23.permMatrix R * permFour23.permMatrix R = 1 := by
  rw [← permMatrix_mul, permFour23_mul_self, permMatrix_one]

/-- Involutivity of `P_{(24)}` as a `4 × 4` permutation matrix. -/
theorem permFour24_permMatrix_mul_self :
    permFour24.permMatrix R * permFour24.permMatrix R = 1 := by
  rw [← permMatrix_mul, permFour24_mul_self, permMatrix_one]

/-- Involutivity of `P_{(34)}` as a `4 × 4` permutation matrix. -/
theorem permFour34_permMatrix_mul_self :
    permFour34.permMatrix R * permFour34.permMatrix R = 1 := by
  rw [← permMatrix_mul, permFour34_mul_self, permMatrix_one]

/-- Every matrix of the form `matPatternX x y z w` is permutative. -/
theorem isPermutative_matPatternX (x y z w : R) : (matPatternX x y z w).IsPermutative := by
  rw [isPermutative_iff_row_zero]; intro i; fin_cases i
  · exact ⟨1, fun _ ↦ rfl⟩
  · exact ⟨permFour12_34, fun j ↦ by fin_cases j <;> simp [matPatternX_eq]⟩
  · exact ⟨permFour1324, fun j ↦ by fin_cases j <;> simp [matPatternX_eq]⟩
  · exact ⟨permFour1423, fun j ↦ by fin_cases j <;> simp [matPatternX_eq]⟩

/-- Every matrix of the form `matPatternY x y z w` is permutative. -/
theorem isPermutative_matPatternY (x y z w : R) : (matPatternY x y z w).IsPermutative := by
  rw [matPatternY_eq_conj_matPatternX]
  exact ((isPermutative_matPatternX x z y w).permMatrix_mul permFour23).mul_permMatrix permFour23

/-- Every matrix of the form `matPatternZ x y z w` is permutative. -/
theorem isPermutative_matPatternZ (x y z w : R) : (matPatternZ x y z w).IsPermutative := by
  rw [matPatternZ_eq_conj_matPatternX]
  exact ((isPermutative_matPatternX x w z y).permMatrix_mul permFour24).mul_permMatrix permFour24

/-- Symmetry `(matPatternX x y z w)ᵀ = matPatternX x y z w`. -/
@[simp]
theorem matPatternX_transpose (x y z w : R) :
    (matPatternX x y z w)ᵀ = matPatternX x y z w := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matPatternX_eq]

/-- Symmetry `(matPatternY x y z w)ᵀ = matPatternY x y z w`. -/
@[simp]
theorem matPatternY_transpose (x y z w : R) :
    (matPatternY x y z w)ᵀ = matPatternY x y z w := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matPatternY_eq]

/-- Symmetry `(matPatternZ x y z w)ᵀ = matPatternZ x y z w`. -/
@[simp]
theorem matPatternZ_transpose (x y z w : R) :
    (matPatternZ x y z w)ᵀ = matPatternZ x y z w := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matPatternZ_eq]

end SemiringPatterns

/-! ### 2. Backward soundness over `[CommRing R]` -/

section CommRingSoundness

variable {R : Type*} [CommRing R]

/-- `opmMatMPlus x z` is `matPatternX x (-x) z (1 - z)`. -/
theorem opmMatMPlus_eq_matPatternX (x z : R) :
    opmMatMPlus x z = matPatternX x (-x) z (1 - z) := by rw [opmMatMPlus_eq, matPatternX_eq]

/-- `opmMatMMinus x z` is `matPatternX x (-x) z (-1 - z)`. -/
theorem opmMatMMinus_eq_matPatternX (x z : R) :
    opmMatMMinus x z = matPatternX x (-x) z (-1 - z) := by rw [opmMatMMinus_eq, matPatternX_eq]

/-- `opmMatNPlus x z` is `matPatternX x (1 - x) z (-z)`. -/
theorem opmMatNPlus_eq_matPatternX (x z : R) :
    opmMatNPlus x z = matPatternX x (1 - x) z (-z) := by rw [opmMatNPlus_eq, matPatternX_eq]

/-- `opmMatNMinus x z` is `matPatternX x (-1 - x) z (-z)`. -/
theorem opmMatNMinus_eq_matPatternX (x z : R) :
    opmMatNMinus x z = matPatternX x (-1 - x) z (-z) := by rw [opmMatNMinus_eq, matPatternX_eq]

private lemma fin_four_eq_cases : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide

private lemma isOrthogonalPermutative_matPatternX_of_eqns {x y z w : R}
    (hsq : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1) (hxy : x * y + z * w = 0)
    (hprod : (x + y) * (z + w) = 0) : (matPatternX x y z w).IsOrthogonalPermutative := by
  refine (isOrthogonalPermutative_iff _).mpr ⟨?_, isPermutative_matPatternX x y z w⟩
  rw [mem_orthogonalGroup_iff, matPatternX_transpose]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  rcases fin_four_eq_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin_four_eq_cases j with rfl | rfl | rfl | rfl <;>
    simp only [matPatternX_eq, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.one_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq]
  all_goals first | linear_combination hsq | linear_combination 2 * hxy | linear_combination hprod

/-- Every matrix in `opmFourX₁ R` is an orthogonal permutative matrix. -/
theorem isOrthogonalPermutative_of_mem_opmFourX₁ {A : Matrix (Fin 4) (Fin 4) R}
    (hA : A ∈ opmFourX₁ R) : A.IsOrthogonalPermutative := by
  obtain ⟨x, z, h, rfl⟩ := (mem_opmFourX₁_iff R).mp hA
  rw [opmMatMPlus_eq_matPatternX]
  exact isOrthogonalPermutative_matPatternX_of_eqns
    (by linear_combination 2 * h) (by linear_combination -h) (by ring)

/-- Every matrix in `opmFourX₂ R` is an orthogonal permutative matrix. -/
theorem isOrthogonalPermutative_of_mem_opmFourX₂ {A : Matrix (Fin 4) (Fin 4) R}
    (hA : A ∈ opmFourX₂ R) : A.IsOrthogonalPermutative := by
  obtain ⟨x, z, h, rfl⟩ := (mem_opmFourX₂_iff R).mp hA
  rw [opmMatMMinus_eq_matPatternX]
  exact isOrthogonalPermutative_matPatternX_of_eqns
    (by linear_combination 2 * h) (by linear_combination -h) (by ring)

/-- Every matrix in `opmFourX₃ R` is an orthogonal permutative matrix. -/
theorem isOrthogonalPermutative_of_mem_opmFourX₃ {A : Matrix (Fin 4) (Fin 4) R}
    (hA : A ∈ opmFourX₃ R) : A.IsOrthogonalPermutative := by
  obtain ⟨x, z, h, rfl⟩ := (mem_opmFourX₃_iff R).mp hA
  rw [opmMatNPlus_eq_matPatternX]
  exact isOrthogonalPermutative_matPatternX_of_eqns
    (by linear_combination 2 * h) (by linear_combination -h) (by ring)

/-- Every matrix in `opmFourX₄ R` is an orthogonal permutative matrix. -/
theorem isOrthogonalPermutative_of_mem_opmFourX₄ {A : Matrix (Fin 4) (Fin 4) R}
    (hA : A ∈ opmFourX₄ R) : A.IsOrthogonalPermutative := by
  obtain ⟨x, z, h, rfl⟩ := (mem_opmFourX₄_iff R).mp hA
  rw [opmMatNMinus_eq_matPatternX]
  exact isOrthogonalPermutative_matPatternX_of_eqns
    (by linear_combination 2 * h) (by linear_combination -h) (by ring)

/-- Every matrix in `opmFourXSub R j` (`j : Fin 4`) is an orthogonal permutative matrix. -/
theorem isOrthogonalPermutative_of_mem_opmFourXSub {j : Fin 4} {A : Matrix (Fin 4) (Fin 4) R}
    (hA : A ∈ opmFourXSub R j) : A.IsOrthogonalPermutative := by
  rcases fin_four_eq_cases j with rfl | rfl | rfl | rfl
  · rw [opmFourXSub_zero] at hA; exact isOrthogonalPermutative_of_mem_opmFourX₁ hA
  · rw [opmFourXSub_one] at hA; exact isOrthogonalPermutative_of_mem_opmFourX₂ hA
  · rw [opmFourXSub_two] at hA; exact isOrthogonalPermutative_of_mem_opmFourX₃ hA
  · rw [opmFourXSub_three] at hA; exact isOrthogonalPermutative_of_mem_opmFourX₄ hA

/-- Conjugation characterization of `opmFourYSub R j` in terms of `opmFourXSub R j` via
`P_{(23)}`. -/
theorem mem_opmFourYSub_iff_conj_opmFourXSub (j : Fin 4) {A : Matrix (Fin 4) (Fin 4) R} :
    A ∈ opmFourYSub R j ↔
      ∃ B ∈ opmFourXSub R j, A = permFour23.permMatrix R * B * permFour23.permMatrix R := by
  rcases fin_four_eq_cases j with rfl | rfl | rfl | rfl
  · simp only [opmFourYSub_zero, opmFourXSub_zero, mem_opmFourY₁_iff, mem_opmFourX₁_iff]
    exact ⟨fun ⟨x, y, h, hA⟩ ↦ ⟨_, ⟨x, y, h, rfl⟩, hA⟩,
      fun ⟨_, ⟨x, y, h, rfl⟩, hA⟩ ↦ ⟨x, y, h, hA⟩⟩
  · simp only [opmFourYSub_one, opmFourXSub_one, mem_opmFourY₂_iff, mem_opmFourX₂_iff]
    exact ⟨fun ⟨x, y, h, hA⟩ ↦ ⟨_, ⟨x, y, h, rfl⟩, hA⟩,
      fun ⟨_, ⟨x, y, h, rfl⟩, hA⟩ ↦ ⟨x, y, h, hA⟩⟩
  · simp only [opmFourYSub_two, opmFourXSub_two, mem_opmFourY₃_iff, mem_opmFourX₃_iff]
    exact ⟨fun ⟨x, y, h, hA⟩ ↦ ⟨_, ⟨x, y, h, rfl⟩, hA⟩,
      fun ⟨_, ⟨x, y, h, rfl⟩, hA⟩ ↦ ⟨x, y, h, hA⟩⟩
  · simp only [opmFourYSub_three, opmFourXSub_three, mem_opmFourY₄_iff, mem_opmFourX₄_iff]
    exact ⟨fun ⟨x, y, h, hA⟩ ↦ ⟨_, ⟨x, y, h, rfl⟩, hA⟩,
      fun ⟨_, ⟨x, y, h, rfl⟩, hA⟩ ↦ ⟨x, y, h, hA⟩⟩

/-- Conjugation characterization of `opmFourZSub R j` in terms of `opmFourXSub R j` via
`P_{(24)}`. -/
theorem mem_opmFourZSub_iff_conj_opmFourXSub (j : Fin 4) {A : Matrix (Fin 4) (Fin 4) R} :
    A ∈ opmFourZSub R j ↔
      ∃ B ∈ opmFourXSub R j, A = permFour24.permMatrix R * B * permFour24.permMatrix R := by
  rcases fin_four_eq_cases j with rfl | rfl | rfl | rfl
  · simp only [opmFourZSub_zero, opmFourXSub_zero, mem_opmFourZ₁_iff, mem_opmFourX₁_iff]
    exact ⟨fun ⟨x, y, h, hA⟩ ↦ ⟨_, ⟨x, y, h, rfl⟩, hA⟩,
      fun ⟨_, ⟨x, y, h, rfl⟩, hA⟩ ↦ ⟨x, y, h, hA⟩⟩
  · simp only [opmFourZSub_one, opmFourXSub_one, mem_opmFourZ₂_iff, mem_opmFourX₂_iff]
    exact ⟨fun ⟨x, y, h, hA⟩ ↦ ⟨_, ⟨x, y, h, rfl⟩, hA⟩,
      fun ⟨_, ⟨x, y, h, rfl⟩, hA⟩ ↦ ⟨x, y, h, hA⟩⟩
  · simp only [opmFourZSub_two, opmFourXSub_two, mem_opmFourZ₃_iff, mem_opmFourX₃_iff]
    exact ⟨fun ⟨x, y, h, hA⟩ ↦ ⟨_, ⟨x, y, h, rfl⟩, hA⟩,
      fun ⟨_, ⟨x, y, h, rfl⟩, hA⟩ ↦ ⟨x, y, h, hA⟩⟩
  · simp only [opmFourZSub_three, opmFourXSub_three, mem_opmFourZ₄_iff, mem_opmFourX₄_iff]
    exact ⟨fun ⟨x, y, h, hA⟩ ↦ ⟨_, ⟨x, y, h, rfl⟩, hA⟩,
      fun ⟨_, ⟨x, y, h, rfl⟩, hA⟩ ↦ ⟨x, y, h, hA⟩⟩

/-- Every matrix in `opmFourYSub R j` (`j : Fin 4`) is an orthogonal permutative matrix. -/
theorem isOrthogonalPermutative_of_mem_opmFourYSub {j : Fin 4} {A : Matrix (Fin 4) (Fin 4) R}
    (hA : A ∈ opmFourYSub R j) : A.IsOrthogonalPermutative := by
  obtain ⟨B, hB, rfl⟩ := (mem_opmFourYSub_iff_conj_opmFourXSub j).mp hA
  exact ((isOrthogonalPermutative_of_mem_opmFourXSub hB).permMatrix_mul permFour23).mul_permMatrix _

/-- Every matrix in `opmFourZSub R j` (`j : Fin 4`) is an orthogonal permutative matrix. -/
theorem isOrthogonalPermutative_of_mem_opmFourZSub {j : Fin 4} {A : Matrix (Fin 4) (Fin 4) R}
    (hA : A ∈ opmFourZSub R j) : A.IsOrthogonalPermutative := by
  obtain ⟨B, hB, rfl⟩ := (mem_opmFourZSub_iff_conj_opmFourXSub j).mp hA
  exact ((isOrthogonalPermutative_of_mem_opmFourXSub hB).permMatrix_mul permFour24).mul_permMatrix _

/-- Every matrix in `opmFourX R` is an orthogonal permutative matrix. -/
theorem isOrthogonalPermutative_of_mem_opmFourX {A : Matrix (Fin 4) (Fin 4) R}
    (hA : A ∈ opmFourX R) : A.IsOrthogonalPermutative := by
  obtain ⟨P, hP, _, B, hB, rfl⟩ := opmFourX_eq_onePlusPermThree_mul_opmFourXSub R ▸ hA
  obtain ⟨σ, _, rfl⟩ := mem_onePlusPermThree_iff_exists_perm_fix_zero.mp hP
  exact (isOrthogonalPermutative_of_mem_opmFourXSub hB).permMatrix_mul σ

/-- Every matrix in `opmFourY R` is an orthogonal permutative matrix. -/
theorem isOrthogonalPermutative_of_mem_opmFourY {A : Matrix (Fin 4) (Fin 4) R}
    (hA : A ∈ opmFourY R) : A.IsOrthogonalPermutative := by
  obtain ⟨P, hP, _, B, hB, rfl⟩ := opmFourY_eq_onePlusPermThree_mul_opmFourYSub R ▸ hA
  obtain ⟨σ, _, rfl⟩ := mem_onePlusPermThree_iff_exists_perm_fix_zero.mp hP
  exact (isOrthogonalPermutative_of_mem_opmFourYSub hB).permMatrix_mul σ

/-- Every matrix in `opmFourZ R` is an orthogonal permutative matrix. -/
theorem isOrthogonalPermutative_of_mem_opmFourZ {A : Matrix (Fin 4) (Fin 4) R}
    (hA : A ∈ opmFourZ R) : A.IsOrthogonalPermutative := by
  obtain ⟨P, hP, _, B, hB, rfl⟩ := opmFourZ_eq_onePlusPermThree_mul_opmFourZSub R ▸ hA
  obtain ⟨σ, _, rfl⟩ := mem_onePlusPermThree_iff_exists_perm_fix_zero.mp hP
  exact (isOrthogonalPermutative_of_mem_opmFourZSub hB).permMatrix_mul σ

/-- Orthogonality relation `Pᵀ * P = 1` for `P ∈ onePlusPermThree R`. -/
theorem transpose_mul_self_of_mem_onePlusPermThree {P : Matrix (Fin 4) (Fin 4) R}
    (hP : P ∈ onePlusPermThree R) : Pᵀ * P = 1 := by
  obtain ⟨σ, _, rfl⟩ := mem_onePlusPermThree_iff_exists_perm_fix_zero.mp hP
  exact (mem_orthogonalGroup_iff' (Fin 4) R).mp (permMatrix_mem_orthogonalGroup R σ)

/-- Orthogonality relation `P * Pᵀ = 1` for `P ∈ onePlusPermThree R`. -/
theorem self_mul_transpose_of_mem_onePlusPermThree {P : Matrix (Fin 4) (Fin 4) R}
    (hP : P ∈ onePlusPermThree R) : P * Pᵀ = 1 := by
  obtain ⟨σ, _, rfl⟩ := mem_onePlusPermThree_iff_exists_perm_fix_zero.mp hP
  exact (mem_orthogonalGroup_iff (Fin 4) R).mp (permMatrix_mem_orthogonalGroup R σ)

/-- Every matrix in `opmFourXSub R j` arises as `matPatternX x y z w` for `(x, y, z, w)` solving
the polynomial variety of `X`. -/
theorem exists_varietyX_of_mem_opmFourXSub {j : Fin 4} {B : Matrix (Fin 4) (Fin 4) R}
    (hB : B ∈ opmFourXSub R j) :
    ∃ x y z w : R,
      ((x + y + z + w = 1 ∨ x + y + z + w = -1) ∧
        x * y + z * w = 0 ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1) ∧
      B = matPatternX x y z w := by
  rcases fin_four_eq_cases j with rfl | rfl | rfl | rfl
  · obtain ⟨x, z, h, rfl⟩ := (mem_opmFourX₁_iff R).mp (opmFourXSub_zero R ▸ hB)
    exact ⟨x, -x, z, 1 - z, ⟨Or.inl (by ring), by linear_combination -h,
      by linear_combination 2 * h⟩, opmMatMPlus_eq_matPatternX x z⟩
  · obtain ⟨x, z, h, rfl⟩ := (mem_opmFourX₂_iff R).mp (opmFourXSub_one R ▸ hB)
    exact ⟨x, -x, z, -1 - z, ⟨Or.inr (by ring), by linear_combination -h,
      by linear_combination 2 * h⟩, opmMatMMinus_eq_matPatternX x z⟩
  · obtain ⟨x, z, h, rfl⟩ := (mem_opmFourX₃_iff R).mp (opmFourXSub_two R ▸ hB)
    exact ⟨x, 1 - x, z, -z, ⟨Or.inl (by ring), by linear_combination -h,
      by linear_combination 2 * h⟩, opmMatNPlus_eq_matPatternX x z⟩
  · obtain ⟨x, z, h, rfl⟩ := (mem_opmFourX₄_iff R).mp (opmFourXSub_three R ▸ hB)
    exact ⟨x, -1 - x, z, -z, ⟨Or.inr (by ring), by linear_combination -h,
      by linear_combination 2 * h⟩, opmMatNMinus_eq_matPatternX x z⟩

private lemma orth_conj_involution {B M : Matrix (Fin 4) (Fin 4) R} (σ : Equiv.Perm (Fin 4))
    (hinv : σ.permMatrix R * σ.permMatrix R = 1) (hB : B ∈ Matrix.orthogonalGroup (Fin 4) R)
    (heq : B = σ.permMatrix R * M * σ.permMatrix R) : M ∈ Matrix.orthogonalGroup (Fin 4) R := by
  have hM : σ.permMatrix R * B * σ.permMatrix R = M := calc
    σ.permMatrix R * B * σ.permMatrix R
        = (σ.permMatrix R * σ.permMatrix R) * M * (σ.permMatrix R * σ.permMatrix R) := by
            rw [heq]; simp only [Matrix.mul_assoc]
    _ = M := by rw [hinv, Matrix.one_mul, Matrix.mul_one]
  rw [← hM]
  exact Submonoid.mul_mem _
    (Submonoid.mul_mem _ (permMatrix_mem_orthogonalGroup R σ) hB)
    (permMatrix_mem_orthogonalGroup R σ)

end CommRingSoundness

/-! ### 3. Polynomial varieties and reduced Latin-square classification over domains -/

section DomainVarieties

variable {R : Type*} [CommRing R] [IsDomain R] [NeZero (2 : R)]

/-- Explicit four-branch decomposition of the polynomial variety associated with `matPatternX`
over any integral domain with `2 ≠ 0`. -/
theorem varietyX_iff {x y z w : R} :
    ((x + y + z + w = 1 ∨ x + y + z + w = -1) ∧
      x * y + z * w = 0 ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1) ↔
    ((x + y = 0 ∧
        ((x ^ 2 + z ^ 2 - z = 0 ∧ z + w - 1 = 0) ∨
          (x ^ 2 + z ^ 2 + z = 0 ∧ z + w + 1 = 0))) ∨
      (z + w = 0 ∧
        ((x ^ 2 + z ^ 2 - x = 0 ∧ x + y - 1 = 0) ∨
          (x ^ 2 + z ^ 2 + x = 0 ∧ x + y + 1 = 0)))) := by
  constructor
  · rintro ⟨hsum, hxy, hsq⟩
    have hsum_sq : (x + y + z + w) ^ 2 = 1 := sq_eq_one_iff.mpr hsum
    have hprod2 : (2 : R) * ((x + y) * (z + w)) = 0 := by
      linear_combination hsum_sq - hsq - 2 * hxy
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hprod2).resolve_left (NeZero.ne 2)) with hxy0 | hzw0
    · refine Or.inl ⟨hxy0, ?_⟩
      rcases hsum with hs1 | hsm1
      · have hzw1 : z + w - 1 = 0 := by linear_combination hs1 - hxy0
        exact Or.inl ⟨by linear_combination x * hxy0 + z * hzw1 - hxy, hzw1⟩
      · have hzw1 : z + w + 1 = 0 := by linear_combination hsm1 - hxy0
        exact Or.inr ⟨by linear_combination x * hxy0 + z * hzw1 - hxy, hzw1⟩
    · refine Or.inr ⟨hzw0, ?_⟩
      rcases hsum with hs1 | hsm1
      · have hxy1 : x + y - 1 = 0 := by linear_combination hs1 - hzw0
        exact Or.inl ⟨by linear_combination x * hxy1 + z * hzw0 - hxy, hxy1⟩
      · have hxy1 : x + y + 1 = 0 := by linear_combination hsm1 - hzw0
        exact Or.inr ⟨by linear_combination x * hxy1 + z * hzw0 - hxy, hxy1⟩
  · rintro (⟨hxy0, ⟨hpar, hzw1⟩ | ⟨hpar, hzw1⟩⟩ | ⟨hzw0, ⟨hpar, hxy1⟩ | ⟨hpar, hxy1⟩⟩)
    · exact ⟨Or.inl (by linear_combination hxy0 + hzw1),
        by linear_combination x * hxy0 + z * hzw1 - hpar,
        by linear_combination 2 * hpar + (y - x) * hxy0 + (w + 1 - z) * hzw1⟩
    · exact ⟨Or.inr (by linear_combination hxy0 + hzw1),
        by linear_combination x * hxy0 + z * hzw1 - hpar,
        by linear_combination 2 * hpar + (y - x) * hxy0 + (w - 1 - z) * hzw1⟩
    · exact ⟨Or.inl (by linear_combination hxy1 + hzw0),
        by linear_combination x * hxy1 + z * hzw0 - hpar,
        by linear_combination 2 * hpar + (w - z) * hzw0 + (y + 1 - x) * hxy1⟩
    · exact ⟨Or.inr (by linear_combination hxy1 + hzw0),
        by linear_combination x * hxy1 + z * hzw0 - hpar,
        by linear_combination 2 * hpar + (w - z) * hzw0 + (y - 1 - x) * hxy1⟩

/-- Explicit four-branch decomposition of the polynomial variety associated with `matPatternY`
over any integral domain with `2 ≠ 0`. -/
theorem varietyY_iff {x y z w : R} :
    ((x + y + z + w = 1 ∨ x + y + z + w = -1) ∧
      x * z + y * w = 0 ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1) ↔
    ((x + z = 0 ∧
        ((x ^ 2 + y ^ 2 - y = 0 ∧ y + w - 1 = 0) ∨
          (x ^ 2 + y ^ 2 + y = 0 ∧ y + w + 1 = 0))) ∨
      (y + w = 0 ∧
        ((x ^ 2 + y ^ 2 - x = 0 ∧ x + z - 1 = 0) ∨
          (x ^ 2 + y ^ 2 + x = 0 ∧ x + z + 1 = 0)))) := by
  have hsum_eq : x + y + z + w = x + z + y + w := by ring
  have hsq_eq : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = x ^ 2 + z ^ 2 + y ^ 2 + w ^ 2 := by ring
  rw [hsum_eq, hsq_eq]
  exact varietyX_iff (x := x) (y := z) (z := y) (w := w)

/-- Explicit four-branch decomposition of the polynomial variety associated with `matPatternZ`
over any integral domain with `2 ≠ 0`. -/
theorem varietyZ_iff {x y z w : R} :
    ((x + y + z + w = 1 ∨ x + y + z + w = -1) ∧
      x * w + y * z = 0 ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1) ↔
    ((x + w = 0 ∧
        ((x ^ 2 + y ^ 2 - y = 0 ∧ y + z - 1 = 0) ∨
          (x ^ 2 + y ^ 2 + y = 0 ∧ y + z + 1 = 0))) ∨
      (y + z = 0 ∧
        ((x ^ 2 + y ^ 2 - x = 0 ∧ x + w - 1 = 0) ∨
          (x ^ 2 + y ^ 2 + x = 0 ∧ x + w + 1 = 0)))) := by
  have hsum_eq : x + y + z + w = x + w + y + z := by ring
  have hsq_eq : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = x ^ 2 + w ^ 2 + y ^ 2 + z ^ 2 := by ring
  rw [hsum_eq, hsq_eq]
  exact varietyX_iff (x := x) (y := w) (z := y) (w := z)

/-- Over an integral domain with `2 ≠ 0`, any solution `(x, y, z, w)` of the `X`-variety places
`matPatternX x y z w` in `opmFourXSub R j` for some `j : Fin 4`. -/
theorem matPatternX_mem_opmFourXSub_of_variety {x y z w : R}
    (hsum : x + y + z + w = 1 ∨ x + y + z + w = -1)
    (hxy : x * y + z * w = 0) (hsq : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1) :
    ∃ j : Fin 4, matPatternX x y z w ∈ opmFourXSub R j := by
  rcases varietyX_iff.mp ⟨hsum, hxy, hsq⟩ with
    ⟨hxy0, ⟨hpar, hzw1⟩ | ⟨hpar, hzw1⟩⟩ | ⟨hzw0, ⟨hpar, hxy1⟩ | ⟨hpar, hxy1⟩⟩
  · refine ⟨0, (opmFourXSub_zero R).symm ▸ (mem_opmFourX₁_iff R).mpr ⟨x, z, hpar, ?_⟩⟩
    rw [opmMatMPlus_eq_matPatternX, show y = -x by linear_combination hxy0,
      show w = 1 - z by linear_combination hzw1]
  · refine ⟨1, (opmFourXSub_one R).symm ▸ (mem_opmFourX₂_iff R).mpr ⟨x, z, hpar, ?_⟩⟩
    rw [opmMatMMinus_eq_matPatternX, show y = -x by linear_combination hxy0,
      show w = -1 - z by linear_combination hzw1]
  · refine ⟨2, (opmFourXSub_two R).symm ▸ (mem_opmFourX₃_iff R).mpr ⟨x, z, hpar, ?_⟩⟩
    rw [opmMatNPlus_eq_matPatternX, show y = 1 - x by linear_combination hxy1,
      show w = -z by linear_combination hzw0]
  · refine ⟨3, (opmFourXSub_three R).symm ▸ (mem_opmFourX₄_iff R).mpr ⟨x, z, hpar, ?_⟩⟩
    rw [opmMatNMinus_eq_matPatternX, show y = -1 - x by linear_combination hxy1,
      show w = -z by linear_combination hzw0]

/-- Over an integral domain with `2 ≠ 0`, any solution `(x, y, z, w)` of the `Y`-variety places
`matPatternY x y z w` in `opmFourYSub R j` for some `j : Fin 4`. -/
theorem matPatternY_mem_opmFourYSub_of_variety {x y z w : R}
    (hsum : x + y + z + w = 1 ∨ x + y + z + w = -1)
    (hxz : x * z + y * w = 0) (hsq : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1) :
    ∃ j : Fin 4, matPatternY x y z w ∈ opmFourYSub R j := by
  have hs' : x + z + y + w = 1 ∨ x + z + y + w = -1 :=
    hsum.imp (fun h ↦ by linear_combination h) (fun h ↦ by linear_combination h)
  obtain ⟨j, hj⟩ := matPatternX_mem_opmFourXSub_of_variety hs' hxz (by linear_combination hsq)
  exact ⟨j, (mem_opmFourYSub_iff_conj_opmFourXSub j).mpr
    ⟨matPatternX x z y w, hj, matPatternY_eq_conj_matPatternX x y z w⟩⟩

/-- Over an integral domain with `2 ≠ 0`, any solution `(x, y, z, w)` of the `Z`-variety places
`matPatternZ x y z w` in `opmFourZSub R j` for some `j : Fin 4`. -/
theorem matPatternZ_mem_opmFourZSub_of_variety {x y z w : R}
    (hsum : x + y + z + w = 1 ∨ x + y + z + w = -1)
    (hxw : x * w + y * z = 0) (hsq : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1) :
    ∃ j : Fin 4, matPatternZ x y z w ∈ opmFourZSub R j := by
  have hs' : x + w + z + y = 1 ∨ x + w + z + y = -1 :=
    hsum.imp (fun h ↦ by linear_combination h) (fun h ↦ by linear_combination h)
  obtain ⟨j, hj⟩ := matPatternX_mem_opmFourXSub_of_variety hs'
    (by linear_combination hxw) (by linear_combination hsq)
  exact ⟨j, (mem_opmFourZSub_iff_conj_opmFourXSub j).mpr
    ⟨matPatternX x w z y, hj, matPatternZ_eq_conj_matPatternX x y z w⟩⟩

/-- Orthogonality of `matPatternX x y z w` is equivalent to the polynomial variety of `X`. -/
theorem matPatternX_mem_orthogonalGroup_iff_variety {x y z w : R} :
    matPatternX x y z w ∈ Matrix.orthogonalGroup (Fin 4) R ↔
      (x + y + z + w = 1 ∨ x + y + z + w = -1) ∧
        x * y + z * w = 0 ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1 := by
  constructor
  · intro hO
    have hMM := (mem_orthogonalGroup_iff (Fin 4) R).mp hO
    rw [matPatternX_transpose] at hMM
    have h00 := congrFun (congrFun hMM 0) 0
    have h01 := congrFun (congrFun hMM 0) 1
    have h02 := congrFun (congrFun hMM 0) 2
    simp only [Matrix.mul_apply, Fin.sum_univ_four, matPatternX_eq, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.one_apply, ↓reduceIte,
      Fin.isValue, Fin.reduceEq] at h00 h01 h02
    have hsq : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1 := by linear_combination h00
    have hxy2 : (2 : R) * (x * y + z * w) = 0 := by linear_combination h01
    have hxy : x * y + z * w = 0 := (mul_eq_zero.mp hxy2).resolve_left (NeZero.ne 2)
    have hprod : (x + y) * (z + w) = 0 := by linear_combination h02
    have hsum_sq : (x + y + z + w) ^ 2 = 1 := by linear_combination hsq + 2 * hxy + 2 * hprod
    exact ⟨sq_eq_one_iff.mp hsum_sq, hxy, hsq⟩
  · rintro ⟨hsum, hxy, hsq⟩
    obtain ⟨j, hj⟩ := matPatternX_mem_opmFourXSub_of_variety hsum hxy hsq
    exact (isOrthogonalPermutative_of_mem_opmFourXSub hj).mem_orthogonalGroup

/-- Orthogonality of `matPatternX x y z w` is equivalent to membership in `opmFourXSub R j` for
some `j : Fin 4`. -/
theorem matPatternX_mem_orthogonalGroup_iff_mem_opmFourXSub {x y z w : R} :
    matPatternX x y z w ∈ Matrix.orthogonalGroup (Fin 4) R ↔
      ∃ j : Fin 4, matPatternX x y z w ∈ opmFourXSub R j := by
  refine ⟨fun hO ↦ ?_, fun ⟨_, hj⟩ ↦
    (isOrthogonalPermutative_of_mem_opmFourXSub hj).mem_orthogonalGroup⟩
  obtain ⟨hsum, hxy, hsq⟩ := matPatternX_mem_orthogonalGroup_iff_variety.mp hO
  exact matPatternX_mem_opmFourXSub_of_variety hsum hxy hsq

/-- Orthogonality of `matPatternY x y z w` is equivalent to the polynomial variety of `Y`. -/
theorem matPatternY_mem_orthogonalGroup_iff_variety {x y z w : R} :
    matPatternY x y z w ∈ Matrix.orthogonalGroup (Fin 4) R ↔
      (x + y + z + w = 1 ∨ x + y + z + w = -1) ∧
        x * z + y * w = 0 ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1 := by
  constructor
  · intro hO
    have hXO := orth_conj_involution permFour23 permFour23_permMatrix_mul_self hO
      (matPatternY_eq_conj_matPatternX x y z w)
    obtain ⟨hs, hxz, hsq⟩ := matPatternX_mem_orthogonalGroup_iff_variety.mp hXO
    exact ⟨hs.imp (fun h ↦ by linear_combination h) (fun h ↦ by linear_combination h), hxz,
      by linear_combination hsq⟩
  · rintro ⟨hsum, hxz, hsq⟩
    obtain ⟨j, hj⟩ := matPatternY_mem_opmFourYSub_of_variety hsum hxz hsq
    exact (isOrthogonalPermutative_of_mem_opmFourYSub hj).mem_orthogonalGroup

/-- Orthogonality of `matPatternY x y z w` is equivalent to membership in `opmFourYSub R j` for
some `j : Fin 4`. -/
theorem matPatternY_mem_orthogonalGroup_iff_mem_opmFourYSub {x y z w : R} :
    matPatternY x y z w ∈ Matrix.orthogonalGroup (Fin 4) R ↔
      ∃ j : Fin 4, matPatternY x y z w ∈ opmFourYSub R j := by
  refine ⟨fun hO ↦ ?_, fun ⟨_, hj⟩ ↦
    (isOrthogonalPermutative_of_mem_opmFourYSub hj).mem_orthogonalGroup⟩
  obtain ⟨hsum, hxz, hsq⟩ := matPatternY_mem_orthogonalGroup_iff_variety.mp hO
  exact matPatternY_mem_opmFourYSub_of_variety hsum hxz hsq

/-- Orthogonality of `matPatternZ x y z w` is equivalent to the polynomial variety of `Z`. -/
theorem matPatternZ_mem_orthogonalGroup_iff_variety {x y z w : R} :
    matPatternZ x y z w ∈ Matrix.orthogonalGroup (Fin 4) R ↔
      (x + y + z + w = 1 ∨ x + y + z + w = -1) ∧
        x * w + y * z = 0 ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 1 := by
  constructor
  · intro hO
    have hXO := orth_conj_involution permFour24 permFour24_permMatrix_mul_self hO
      (matPatternZ_eq_conj_matPatternX x y z w)
    obtain ⟨hs, hxw, hsq⟩ := matPatternX_mem_orthogonalGroup_iff_variety.mp hXO
    exact ⟨hs.imp (fun h ↦ by linear_combination h) (fun h ↦ by linear_combination h),
      by linear_combination hxw, by linear_combination hsq⟩
  · rintro ⟨hsum, hxw, hsq⟩
    obtain ⟨j, hj⟩ := matPatternZ_mem_opmFourZSub_of_variety hsum hxw hsq
    exact (isOrthogonalPermutative_of_mem_opmFourZSub hj).mem_orthogonalGroup

/-- Orthogonality of `matPatternZ x y z w` is equivalent to membership in `opmFourZSub R j` for
some `j : Fin 4`. -/
theorem matPatternZ_mem_orthogonalGroup_iff_mem_opmFourZSub {x y z w : R} :
    matPatternZ x y z w ∈ Matrix.orthogonalGroup (Fin 4) R ↔
      ∃ j : Fin 4, matPatternZ x y z w ∈ opmFourZSub R j := by
  refine ⟨fun hO ↦ ?_, fun ⟨_, hj⟩ ↦
    (isOrthogonalPermutative_of_mem_opmFourZSub hj).mem_orthogonalGroup⟩
  obtain ⟨hsum, hxw, hsq⟩ := matPatternZ_mem_orthogonalGroup_iff_variety.mp hO
  exact matPatternZ_mem_opmFourZSub_of_variety hsum hxw hsq

/-- Any orthogonal matrix following the Klein four-group pattern `matPatternK x y z w` over an
integral domain with `2 ≠ 0` belongs to `opmFourX R`. -/
theorem matPatternK_mem_opmFourX_of_orthogonal {x y z w : R}
    (hO : matPatternK x y z w ∈ Matrix.orthogonalGroup (Fin 4) R) :
    matPatternK x y z w ∈ opmFourX R := by
  have hMM := (mem_orthogonalGroup_iff (Fin 4) R).mp hO
  have h02 := congrFun (congrFun hMM 0) 2
  have h03 := congrFun (congrFun hMM 0) 3
  simp only [Matrix.mul_apply, Fin.sum_univ_four, transpose_apply, matPatternK_eq,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.one_apply,
    ↓reduceIte, Fin.isValue, Fin.reduceEq] at h02 h03
  have hdiff2 : (2 : R) * ((x - y) * (z - w)) = 0 := by linear_combination h02 - h03
  rw [opmFourX_eq_onePlusPermThree_mul_opmFourXSub]
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hdiff2).resolve_left (NeZero.ne 2)) with hxy | hzw
  · have hy : x = y := sub_eq_zero.mp hxy; subst hy
    have heq : matPatternK x x z w = matPatternX x x z w := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [matPatternK_eq, matPatternX_eq]
    rw [heq] at hO ⊢
    obtain ⟨j, hj⟩ := matPatternX_mem_orthogonalGroup_iff_mem_opmFourXSub.mp hO
    exact ⟨1, one_mem_onePlusPermThree, j, _, hj, (Matrix.one_mul _).symm⟩
  · have hw : z = w := sub_eq_zero.mp hzw; subst hw
    have heq : matPatternK x y z z = permFour34.permMatrix R * matPatternX x y z z := by
      ext i j; rw [permMatrix_mul_apply]
      fin_cases i <;> fin_cases j <;> simp [matPatternK_eq, matPatternX_eq]
    have hO' : matPatternX x y z z ∈ Matrix.orthogonalGroup (Fin 4) R := by
      have hmul : permFour34.permMatrix R * matPatternK x y z z = matPatternX x y z z := by
        rw [heq, ← Matrix.mul_assoc, permFour34_permMatrix_mul_self, Matrix.one_mul]
      rw [← hmul]
      exact Submonoid.mul_mem _ (permMatrix_mem_orthogonalGroup R permFour34) hO
    obtain ⟨j, hj⟩ := matPatternX_mem_orthogonalGroup_iff_mem_opmFourXSub.mp hO'
    exact ⟨permFour34.permMatrix R,
      mem_onePlusPermThree_iff_exists_perm_fix_zero.mpr ⟨permFour34, by simp, rfl⟩, j, _, hj, heq⟩

/-- Exhaustive enumeration of the six permutations in `Equiv.Perm (Fin 4)` fixing `0`. -/
theorem perm_fix_zero_cases (σ : Equiv.Perm (Fin 4)) (hσ : σ 0 = 0) :
    σ = 1 ∨ σ = permFour34 ∨ σ = permFour24 ∨ σ = permFour23 ∨
      σ = permFour234 ∨ σ = permFour243 := by
  simp only [permFour34_def, permFour24_def, permFour23_def, permFour234_def, permFour243_def]
  revert hσ σ
  decide

private lemma reduced_latin_four_cases {μ : Fin 4 → Equiv.Perm (Fin 4)}
    (hp0 : ∀ p : Fin 4, μ p 0 = p) (hpp : ∀ p : Fin 4, μ p p = 0)
    (hdisj : ∀ p q : Fin 4, p ≠ q → ∀ i : Fin 4, μ p i ≠ μ q i) :
    (μ 0 = 1 ∧ μ 1 = permFour12_34 ∧ μ 2 = permFour13_24 ∧ μ 3 = permFour14_23) ∨
    (μ 0 = permFour34 ∧ μ 1 = permFour12 ∧ μ 2 = permFour13_24 ∧ μ 3 = permFour14_23) ∨
    (μ 0 = permFour24 ∧ μ 1 = permFour12_34 ∧ μ 2 = permFour13 ∧ μ 3 = permFour14_23) ∨
    (μ 0 = permFour23 ∧ μ 1 = permFour12_34 ∧ μ 2 = permFour13_24 ∧ μ 3 = permFour14) := by
  have p10 := hp0 1; have p11 := hpp 1; have p20 := hp0 2; have p22 := hpp 2
  have p30 := hp0 3; have p33 := hpp 3
  have hd10 := hdisj 1 0 (by decide); have hd20 := hdisj 2 0 (by decide)
  have hd21 := hdisj 2 1 (by decide); have hd30 := hdisj 3 0 (by decide)
  have hd31 := hdisj 3 1 (by decide); have hd32 := hdisj 3 2 (by decide)
  rcases perm_fix_zero_cases (μ 0) (hp0 0) with h0 | h0 | h0 | h0 | h0 | h0
  · rw [h0] at hd10 hd20 hd30
    have h1 : μ 1 = permFour12_34 := by
      rw [permFour12_34_def]; generalize μ 1 = τ at p10 p11 hd10 ⊢; revert τ; decide
    rw [h1, permFour12_34_def] at hd21 hd31
    refine Or.inl ⟨h0, h1, ?_, ?_⟩
    · rw [permFour13_24_def]; generalize μ 2 = τ at p20 p22 hd20 hd21 ⊢; revert τ; decide
    · rw [permFour14_23_def]; generalize μ 3 = τ at p30 p33 hd30 hd31 ⊢; revert τ; decide
  · rw [h0, permFour34_def] at hd10 hd20
    have h1 : μ 1 = permFour12 := by
      rw [permFour12_def]; generalize μ 1 = τ at p10 p11 hd10 ⊢; revert τ; decide
    rw [h1, permFour12_def] at hd31
    refine Or.inr (Or.inl ⟨h0, h1, ?_, ?_⟩)
    · rw [permFour13_24_def]; generalize μ 2 = τ at p20 p22 hd20 ⊢; revert τ; decide
    · rw [permFour14_23_def]; generalize μ 3 = τ at p30 p33 hd31 ⊢; revert τ; decide
  · rw [h0, permFour24_def] at hd10 hd20
    have h1 : μ 1 = permFour12_34 := by
      rw [permFour12_34_def]; generalize μ 1 = τ at p10 p11 hd10 ⊢; revert τ; decide
    have h2 : μ 2 = permFour13 := by
      rw [permFour13_def]; generalize μ 2 = τ at p20 p22 hd20 ⊢; revert τ; decide
    rw [h2, permFour13_def] at hd32
    refine Or.inr (Or.inr (Or.inl ⟨h0, h1, h2, ?_⟩))
    rw [permFour14_23_def]; generalize μ 3 = τ at p30 p33 hd32 ⊢; revert τ; decide
  · rw [h0, permFour23_def] at hd10 hd20 hd30
    refine Or.inr (Or.inr (Or.inr ⟨h0, ?_, ?_, ?_⟩))
    · rw [permFour12_34_def]; generalize μ 1 = τ at p10 p11 hd10 ⊢; revert τ; decide
    · rw [permFour13_24_def]; generalize μ 2 = τ at p20 p22 hd20 ⊢; revert τ; decide
    · rw [permFour14_def]; generalize μ 3 = τ at p30 p33 hd30 ⊢; revert τ; decide
  · rw [h0, permFour234_def] at hd10 hd20
    have h1 : μ 1 = permFour12 := by
      rw [permFour12_def]; generalize μ 1 = τ at p10 p11 hd10 ⊢; revert τ; decide
    rw [h1, permFour12_def] at hd21
    exact False.elim (by generalize μ 2 = τ at p20 p22 hd20 hd21; revert τ; decide)
  · rw [h0, permFour243_def] at hd10 hd30
    have h1 : μ 1 = permFour12 := by
      rw [permFour12_def]; generalize μ 1 = τ at p10 p11 hd10 ⊢; revert τ; decide
    rw [h1, permFour12_def] at hd31
    exact False.elim (by generalize μ 3 = τ at p30 p33 hd30 hd31; revert τ; decide)

/-- Over an integral domain with `2 ≠ 0`, any `4 × 4` orthogonal matrix expressible as a linear
combination of four permutation matrices with pairwise disjoint graphs belongs to
`opmFourX R ∪ opmFourY R ∪ opmFourZ R`. -/
theorem mem_opmFourXYZ_of_sum_disjoint_perm {A : Matrix (Fin 4) (Fin 4) R}
    (hO : A ∈ Matrix.orthogonalGroup (Fin 4) R) {c : Fin 4 → R} {τ : Fin 4 → Equiv.Perm (Fin 4)}
    (hdisj : ∀ p q : Fin 4, p ≠ q → ∀ i : Fin 4, τ p i ≠ τ q i)
    (hsum : A = ∑ p : Fin 4, c p • (τ p).permMatrix R) :
    A ∈ opmFourX R ∪ opmFourY R ∪ opmFourZ R := by
  have hinj0 : Function.Injective (fun p : Fin 4 ↦ τ p 0) := fun p q heq ↦ by
    by_contra hne; exact hdisj p q hne 0 heq
  let π : Equiv.Perm (Fin 4) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj0)
  let τ' : Fin 4 → Equiv.Perm (Fin 4) := fun p ↦ τ (π.symm p)
  let c' : Fin 4 → R := fun p ↦ c (π.symm p)
  have hτ'0 : ∀ p : Fin 4, τ' p 0 = p := fun p ↦ π.apply_symm_apply p
  have hdisj' : ∀ p q : Fin 4, p ≠ q → ∀ i : Fin 4, τ' p i ≠ τ' q i :=
    fun p q hne ↦ hdisj _ _ (fun h ↦ hne (π.symm.injective h))
  have hsum' : A = ∑ p : Fin 4, c' p • (τ' p).permMatrix R :=
    hsum.trans (Equiv.sum_comp π.symm (fun p ↦ c p • (τ p).permMatrix R)).symm
  have hinj_col0 : Function.Injective (fun p : Fin 4 ↦ (τ' p).symm 0) := fun p q heq ↦ by
    by_contra hne
    have hp : τ' p ((τ' p).symm 0) = 0 := (τ' p).apply_symm_apply 0
    have hq : τ' q ((τ' p).symm 0) = 0 := by
      rw [show (τ' p).symm 0 = (τ' q).symm 0 from heq]; exact (τ' q).apply_symm_apply 0
    exact hdisj' p q hne _ (hp.trans hq.symm)
  let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj_col0)
  have hσ0 : σ 0 = 0 := (τ' 0).symm_apply_eq.mpr (hτ'0 0).symm
  let P : Matrix (Fin 4) (Fin 4) R := (σ⁻¹).permMatrix R
  have hP : P ∈ onePlusPermThree R :=
    mem_onePlusPermThree_iff_exists_perm_fix_zero.mpr ⟨σ⁻¹, σ.symm_apply_eq.mpr hσ0.symm, rfl⟩
  let B : Matrix (Fin 4) (Fin 4) R := σ.permMatrix R * A
  have hAB : A = P * B := by
    dsimp only [P, B]
    rw [← Matrix.mul_assoc, ← permMatrix_mul, mul_inv_cancel, permMatrix_one, Matrix.one_mul]
  have hBO : B ∈ Matrix.orthogonalGroup (Fin 4) R :=
    Submonoid.mul_mem _ (permMatrix_mem_orthogonalGroup R σ) hO
  let μ : Fin 4 → Equiv.Perm (Fin 4) := fun p ↦ σ.trans (τ' p)
  have hBsum : B = ∑ p : Fin 4, c' p • (μ p).permMatrix R := by
    dsimp only [B]; rw [hsum', Matrix.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [Matrix.mul_smul, ← permMatrix_mul]; rfl
  have hμp0 : ∀ p : Fin 4, μ p 0 = p := fun p ↦ by change τ' p (σ 0) = p; rw [hσ0, hτ'0]
  have hμpp : ∀ p : Fin 4, μ p p = 0 := fun p ↦ (τ' p).apply_symm_apply 0
  have hμdisj : ∀ p q : Fin 4, p ≠ q → ∀ i : Fin 4, μ p i ≠ μ q i :=
    fun p q hne i ↦ hdisj' p q hne (σ i)
  have hB4 : B = c' 0 • (μ 0).permMatrix R + c' 1 • (μ 1).permMatrix R +
      c' 2 • (μ 2).permMatrix R + c' 3 • (μ 3).permMatrix R := by
    rw [hBsum, Fin.sum_univ_four]
  rcases reduced_latin_four_cases hμp0 hμpp hμdisj with
    ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
  · rw [h0, h1, h2, h3, permMatrix_one, ← matPatternK_def] at hB4
    rw [hB4] at hBO
    have hK := matPatternK_mem_opmFourX_of_orthogonal hBO
    rw [opmFourX_eq_onePlusPermThree_mul_opmFourXSub] at hK
    obtain ⟨Q, hQ, j, M, hM, hKM⟩ := hK
    refine Or.inl (Or.inl ?_)
    rw [opmFourX_eq_onePlusPermThree_mul_opmFourXSub]
    exact ⟨P * Q, mul_mem_onePlusPermThree hP hQ, j, M, hM, by rw [hAB, hB4, hKM, Matrix.mul_assoc]⟩
  · rw [h0, h1, h2, h3, ← matPatternX_def] at hB4
    rw [hB4] at hBO
    obtain ⟨j, hj⟩ := matPatternX_mem_orthogonalGroup_iff_mem_opmFourXSub.mp hBO
    refine Or.inl (Or.inl ?_)
    rw [opmFourX_eq_onePlusPermThree_mul_opmFourXSub]
    exact ⟨P, hP, j, B, hB4 ▸ hj, hAB⟩
  · rw [h0, h1, h2, h3, ← matPatternY_def] at hB4
    rw [hB4] at hBO
    obtain ⟨j, hj⟩ := matPatternY_mem_orthogonalGroup_iff_mem_opmFourYSub.mp hBO
    refine Or.inl (Or.inr ?_)
    rw [opmFourY_eq_onePlusPermThree_mul_opmFourYSub]
    exact ⟨P, hP, j, B, hB4 ▸ hj, hAB⟩
  · rw [h0, h1, h2, h3, ← matPatternZ_def] at hB4
    rw [hB4] at hBO
    obtain ⟨j, hj⟩ := matPatternZ_mem_orthogonalGroup_iff_mem_opmFourZSub.mp hBO
    refine Or.inr ?_
    rw [opmFourZ_eq_onePlusPermThree_mul_opmFourZSub]
    exact ⟨P, hP, j, B, hB4 ▸ hj, hAB⟩

end DomainVarieties

/-! ### 4. Repeated-entry row reductions over characteristic-zero fields -/

section RepeatedRowReductions

/-- Entrywise criterion writing a `4 × 4` matrix as a linear combination of four pairwise
graph-disjoint permutation matrices. -/
theorem eq_sum_disjoint_perm_of_apply {R : Type*} [Semiring R]
    {A : Matrix (Fin 4) (Fin 4) R} {c : Fin 4 → R} {τ : Fin 4 → Equiv.Perm (Fin 4)}
    (hdisj : ∀ p q : Fin 4, p ≠ q → ∀ i : Fin 4, τ p i ≠ τ q i)
    (hval : ∀ p i : Fin 4, A i (τ p i) = c p) :
    A = ∑ p : Fin 4, c p • (τ p).permMatrix R := by
  ext i j
  have hbij_i : Function.Bijective (fun p : Fin 4 ↦ τ p i) :=
    Finite.injective_iff_bijective.mp fun p q hpq ↦ by
      by_contra hne; exact hdisj p q hne i hpq
  obtain ⟨p, rfl⟩ := hbij_i.2 j
  rw [Matrix.sum_apply, Finset.sum_eq_single p]
  · simp [hval p i]
  · intro q _ hqp; simp [hdisj q p hqp i]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Row inner-product identity for `A ∈ Matrix.orthogonalGroup (Fin 4) R`. -/
theorem row_dot_row_of_orthogonal {R : Type*} [CommRing R] {A : Matrix (Fin 4) (Fin 4) R}
    (hO : A ∈ Matrix.orthogonalGroup (Fin 4) R) (i k : Fin 4) :
    ∑ j : Fin 4, A i j * A k j = if i = k then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply] using
    congrFun (congrFun ((mem_orthogonalGroup_iff (Fin 4) R).mp hO) i) k

/-- Column inner-product identity for `A ∈ Matrix.orthogonalGroup (Fin 4) R`. -/
theorem col_dot_col_of_orthogonal {R : Type*} [CommRing R] {A : Matrix (Fin 4) (Fin 4) R}
    (hO : A ∈ Matrix.orthogonalGroup (Fin 4) R) (j l : Fin 4) :
    ∑ i : Fin 4, A i j * A i l = if j = l then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply] using
    congrFun (congrFun ((mem_orthogonalGroup_iff' (Fin 4) R).mp hO) j) l

/-- Distinct rows of an orthogonal `4 × 4` matrix over a nontrivial commutative ring are distinct
vectors. -/
theorem row_ne_of_ne_of_orthogonal {R : Type*} [CommRing R] [Nontrivial R]
    {A : Matrix (Fin 4) (Fin 4) R} (hO : A ∈ Matrix.orthogonalGroup (Fin 4) R)
    {i k : Fin 4} (hik : i ≠ k) : A i ≠ A k := fun heq ↦ by
  have h0 := row_dot_row_of_orthogonal hO i k
  have h1 := row_dot_row_of_orthogonal hO i i
  simp only [hik, ↓reduceIte] at h0 h1
  rw [heq] at h0 h1
  exact one_ne_zero (h1.symm.trans h0)

/-- For any two distinct indices `j₁ ≠ j₂` in `Fin 4`, some permutation maps `0 ↦ j₁` and
`1 ↦ j₂`. -/
theorem exists_perm_map_zero_one {j₁ j₂ : Fin 4} (hne : j₁ ≠ j₂) :
    ∃ π : Equiv.Perm (Fin 4), π 0 = j₁ ∧ π 1 = j₂ := by
  let π₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 j₁
  have hne0 : π₁ j₂ ≠ 0 := fun h0 ↦ hne (by
    have h' := congrArg π₁ h0
    simpa [π₁, Equiv.swap_apply_self, Equiv.swap_apply_left] using h'.symm)
  refine ⟨π₁ * Equiv.swap 1 (π₁ j₂), ?_, ?_⟩
  · change π₁ (Equiv.swap 1 (π₁ j₂) 0) = j₁
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) hne0.symm, Equiv.swap_apply_left]
  · change π₁ (Equiv.swap 1 (π₁ j₂) 1) = j₂
    rw [Equiv.swap_apply_left]
    exact Equiv.swap_apply_self 0 j₁ j₂

private lemma derangement_fin_four_cases : ∀ ρ : Equiv.Perm (Fin 4),
    (∀ i : Fin 4, ρ i ≠ i) →
      ρ = permFour12_34 ∨ ρ = permFour13_24 ∨ ρ = permFour14_23 ∨
        ((∀ i, (ρ * ρ) i ≠ i) ∧ (∀ i, (ρ * ρ * ρ) i ≠ i) ∧
          (∀ i, (ρ * ρ) i ≠ ρ i) ∧ (∀ i, (ρ * ρ * ρ) i ≠ ρ i) ∧
          (∀ i, (ρ * ρ) i ≠ (ρ * ρ * ρ) i)) := by
  simp only [permFour12_34_def, permFour13_24_def, permFour14_23_def]
  decide

private lemma exists_compl_disjoint_perm_fin_four {σ₁ σ₂ : Equiv.Perm (Fin 4)}
    (hdisj : ∀ i : Fin 4, σ₁ i ≠ σ₂ i) :
    ∃ σ₃ σ₄ : Equiv.Perm (Fin 4),
      (∀ i, σ₃ i ≠ σ₁ i) ∧ (∀ i, σ₄ i ≠ σ₁ i) ∧
      (∀ i, σ₃ i ≠ σ₂ i) ∧ (∀ i, σ₄ i ≠ σ₂ i) ∧ (∀ i, σ₃ i ≠ σ₄ i) := by
  let ρ : Equiv.Perm (Fin 4) := σ₁⁻¹ * σ₂
  have hσ₁ρ : ∀ i : Fin 4, σ₁ (ρ i) = σ₂ i := fun i ↦ σ₁.apply_symm_apply (σ₂ i)
  have hρ : ∀ i : Fin 4, ρ i ≠ i := fun i heq ↦ hdisj i ((congrArg σ₁ heq).symm.trans (hσ₁ρ i))
  suffices hex : ∃ α β : Equiv.Perm (Fin 4),
      (∀ i, α i ≠ i) ∧ (∀ i, β i ≠ i) ∧ (∀ i, α i ≠ ρ i) ∧ (∀ i, β i ≠ ρ i) ∧ (∀ i, α i ≠ β i) by
    obtain ⟨α, β, hα1, hβ1, hαρ, hβρ, hαβ⟩ := hex
    refine ⟨σ₁ * α, σ₁ * β, fun i h ↦ hα1 i (σ₁.injective h), fun i h ↦ hβ1 i (σ₁.injective h),
      fun i h ↦ hαρ i (σ₁.injective (h.trans (hσ₁ρ i).symm)),
      fun i h ↦ hβρ i (σ₁.injective (h.trans (hσ₁ρ i).symm)), fun i h ↦ hαβ i (σ₁.injective h)⟩
  rcases derangement_fin_four_cases ρ hρ with h | h | h | ⟨h1, h2, h3, h4, h5⟩
  · rw [h]
    refine ⟨permFour13_24, permFour14_23, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro i; fin_cases i <;> simp)
  · rw [h]
    refine ⟨permFour12_34, permFour14_23, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro i; fin_cases i <;> simp)
  · rw [h]
    refine ⟨permFour12_34, permFour13_24, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro i; fin_cases i <;> simp)
  · exact ⟨ρ * ρ, ρ * ρ * ρ, h1, h2, h3, h4, h5⟩

private lemma row_sum_eq_of_isPermutative {R : Type*} [AddCommMonoid R]
    {A : Matrix (Fin 4) (Fin 4) R} (hP : A.IsPermutative) (i : Fin 4) :
    ∑ j : Fin 4, A i j = ∑ j : Fin 4, A 0 j := by
  obtain ⟨σ, hσ⟩ := (isPermutative_iff_row_zero A).mp hP i
  simp_rw [hσ]
  exact Equiv.sum_comp σ (A 0)

private lemma two_two_perm_cases : ∀ σ : Equiv.Perm (Fin 4),
    (σ 0 < 2 ∧ σ 1 < 2 ∧ 2 ≤ σ 2 ∧ 2 ≤ σ 3) ∨
    (2 ≤ σ 0 ∧ 2 ≤ σ 1 ∧ σ 2 < 2 ∧ σ 3 < 2) ∨
    ((σ 0 < 2 ↔ ¬ σ 1 < 2) ∧ (σ 2 < 2 ↔ ¬ σ 3 < 2)) := by decide

private lemma pullback_sum_disjoint_mul_permMatrix {R : Type*} [Semiring R]
    {A : Matrix (Fin 4) (Fin 4) R} (σ : Equiv.Perm (Fin 4))
    (h : ∃ (c : Fin 4 → R) (τ : Fin 4 → Equiv.Perm (Fin 4)),
      (∀ p q : Fin 4, p ≠ q → ∀ i : Fin 4, τ p i ≠ τ q i) ∧
      A * σ.permMatrix R = ∑ p : Fin 4, c p • (τ p).permMatrix R) :
    ∃ (c : Fin 4 → R) (τ : Fin 4 → Equiv.Perm (Fin 4)),
      (∀ p q : Fin 4, p ≠ q → ∀ i : Fin 4, τ p i ≠ τ q i) ∧
      A = ∑ p : Fin 4, c p • (τ p).permMatrix R := by
  obtain ⟨c, τ, hdisj, hsum⟩ := h
  refine ⟨c, fun p ↦ σ⁻¹ * τ p, fun p q hne i heq ↦ hdisj p q hne i (σ⁻¹.injective heq), ?_⟩
  have hA : A = (A * σ.permMatrix R) * (σ⁻¹).permMatrix R := by
    rw [Matrix.mul_assoc, ← permMatrix_mul, inv_mul_cancel, permMatrix_one, Matrix.mul_one]
  rw [hA, hsum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [Matrix.smul_mul, ← permMatrix_mul]

/-- No `4 × 4` orthogonal permutative matrix over a nontrivial commutative ring has a constant
first row `(4)` (`![a, a, a, a]`). -/
theorem not_isOrthogonalPermutative_of_row_zero_const {R : Type*} [CommRing R] [Nontrivial R]
    {A : Matrix (Fin 4) (Fin 4) R} (hA : A.IsOrthogonalPermutative) {a : R}
    (hconst : ∀ j : Fin 4, A 0 j = a) : False := by
  obtain ⟨hO, hP⟩ := (isOrthogonalPermutative_iff A).mp hA
  obtain ⟨σ₁, hσ₁⟩ := (isPermutative_iff_row_zero A).mp hP 1
  apply row_ne_of_ne_of_orthogonal hO (i := 0) (k := 1) (by decide)
  ext j
  rw [hσ₁ j, hconst, hconst]

private def kleinFourPerm : Fin 4 → Equiv.Perm (Fin 4)
  | 0 => 1
  | 1 => permFour12_34
  | 2 => permFour13_24
  | 3 => permFour14_23

private lemma kleinFourPerm_disjoint {p q : Fin 4} (hne : p ≠ q) (i : Fin 4) :
    kleinFourPerm p i ≠ kleinFourPerm q i := by
  fin_cases p <;> fin_cases q <;> try exact (hne rfl).elim
  all_goals fin_cases i <;> simp [kleinFourPerm]

/-- Any `4 × 4` orthogonal permutative matrix over a field with row-multiplicity pattern `(3, 1)`
(`A 0 = ![a, a, a, b]`) decomposes into four pairwise disjoint permutation matrices. -/
theorem sum_disjoint_of_row_three_one {K : Type*} [Field K] {A : Matrix (Fin 4) (Fin 4) K}
    (hA : A.IsOrthogonalPermutative) {a b : K} (h0 : A 0 = ![a, a, a, b]) :
    ∃ (c : Fin 4 → K) (τ : Fin 4 → Equiv.Perm (Fin 4)),
      (∀ p q : Fin 4, p ≠ q → ∀ i : Fin 4, τ p i ≠ τ q i) ∧
      A = ∑ p : Fin 4, c p • (τ p).permMatrix K := by
  classical
  obtain ⟨hO, hP⟩ := (isOrthogonalPermutative_iff A).mp hA
  have hex_col : ∀ i : Fin 4, ∃ j₀ : Fin 4, A i j₀ = b ∧ ∀ j : Fin 4, j ≠ j₀ → A i j = a := by
    intro i; obtain ⟨σ, hσ⟩ := (isPermutative_iff_row_zero A).mp hP i
    refine ⟨σ.symm 3, by rw [hσ, σ.apply_symm_apply, h0]; rfl, fun j hj ↦ ?_⟩
    have hne3 : σ j ≠ 3 := fun h ↦ hj (σ.symm_apply_eq.mpr h.symm).symm
    rw [hσ, h0]; generalize hk : σ j = k at hne3 ⊢
    fin_cases k <;> [rfl; rfl; rfl; exact (hne3 rfl).elim]
  let f : Fin 4 → Fin 4 := fun i ↦ Classical.choose (hex_col i)
  have hf_spec : ∀ i : Fin 4, A i (f i) = b ∧ ∀ j : Fin 4, j ≠ f i → A i j = a :=
    fun i ↦ Classical.choose_spec (hex_col i)
  have hf_inj : Function.Injective f := fun i₁ i₂ hfeq ↦ by
    by_contra hne; apply row_ne_of_ne_of_orthogonal hO hne; ext j
    by_cases hj : j = f i₁
    · rw [hj, (hf_spec i₁).1, hfeq, (hf_spec i₂).1]
    · rw [(hf_spec i₁).2 j hj, (hf_spec i₂).2 j (hfeq ▸ hj)]
  let σ₀ : Equiv.Perm (Fin 4) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  let τ : Fin 4 → Equiv.Perm (Fin 4) := fun p ↦ σ₀ * kleinFourPerm p
  have hdisj : ∀ p q : Fin 4, p ≠ q → ∀ i : Fin 4, τ p i ≠ τ q i := fun p q hne i heq ↦
    kleinFourPerm_disjoint hne i (σ₀.injective heq)
  refine ⟨Fin.cases b (fun _ ↦ a), τ, hdisj, eq_sum_disjoint_perm_of_apply hdisj ?_⟩
  refine Fin.cases (fun i ↦ ?_) (fun m i ↦ ?_)
  · change A i (σ₀ (kleinFourPerm 0 i)) = b
    exact (hf_spec i).1
  · have hne : τ m.succ i ≠ f i := hdisj m.succ 0 (Fin.succ_ne_zero m) i
    exact (hf_spec i).2 _ hne

variable {K : Type*} [Field K] [CharZero K]

private lemma col_sum_pair_of_isOrthogonalPermutative {A : Matrix (Fin 4) (Fin 4) K}
    (hA : A.IsOrthogonalPermutative) :
    (∑ k : Fin 4, A 0 k) ^ 2 = 1 ∧ ∀ j : Fin 4, ∑ i : Fin 4, A i j = ∑ k : Fin 4, A 0 k := by
  obtain ⟨hO, hP⟩ := (isOrthogonalPermutative_iff A).mp hA
  let s : K := ∑ k : Fin 4, A 0 k
  let u : Fin 4 → K := fun _ ↦ 1
  have hAu : A *ᵥ u = s • u := by
    ext i; simp [mulVec, dotProduct, u, s, row_sum_eq_of_isPermutative hP i]
  have hATu : s • (Aᵀ *ᵥ u) = u := calc
    s • (Aᵀ *ᵥ u) = Aᵀ *ᵥ (s • u) := (mulVec_smul Aᵀ s u).symm
    _ = (Aᵀ * A) *ᵥ u := by rw [← hAu, mulVec_mulVec]
    _ = u := by rw [(mem_orthogonalGroup_iff' (Fin 4) K).mp hO, one_mulVec]
  have hcol_mul : ∀ j : Fin 4, s * ∑ i : Fin 4, A i j = 1 := fun j ↦ by
    simpa [mulVec, dotProduct, u] using congrFun hATu j
  have hs_ne : s ≠ 0 := fun hs0 ↦ by
    have h0 := hcol_mul 0; rw [hs0, zero_mul] at h0; exact zero_ne_one h0
  have hr1 := row_sum_eq_of_isPermutative hP 1; have hr2 := row_sum_eq_of_isPermutative hP 2
  have hr3 := row_sum_eq_of_isPermutative hP 3
  have hc0 := hcol_mul 0; have hc1 := hcol_mul 1; have hc2 := hcol_mul 2; have hc3 := hcol_mul 3
  simp only [Fin.sum_univ_four] at hr1 hr2 hr3 hc0 hc1 hc2 hc3
  have hs_def : s = A 0 0 + A 0 1 + A 0 2 + A 0 3 := Fin.sum_univ_four (A 0)
  have htot : (4 : K) * s ^ 2 = 4 := by
    linear_combination hc0 + hc1 + hc2 + hc3 - s * (hr1 + hr2 + hr3) + 4 * s * hs_def
  have hsq : s ^ 2 = 1 := mul_left_cancel₀ (by norm_num : (4 : K) ≠ 0) (by linear_combination htot)
  exact ⟨hsq, fun j ↦ mul_left_cancel₀ hs_ne (by rw [hcol_mul j, ← hsq, sq])⟩

/-- For any `4 × 4` orthogonal permutative matrix `A` over a characteristic-zero field, the common
row sum satisfies `(∑ k, A 0 k) ^ 2 = 1`. -/
theorem col_sum_sq_of_isOrthogonalPermutative {A : Matrix (Fin 4) (Fin 4) K}
    (hA : A.IsOrthogonalPermutative) : (∑ k : Fin 4, A 0 k) ^ 2 = 1 :=
  (col_sum_pair_of_isOrthogonalPermutative hA).1

/-- Every column sum of a `4 × 4` orthogonal permutative matrix over a characteristic-zero field
equals its first-row sum. -/
theorem col_sum_eq_row_sum_of_isOrthogonalPermutative {A : Matrix (Fin 4) (Fin 4) K}
    (hA : A.IsOrthogonalPermutative) (j : Fin 4) :
    ∑ i : Fin 4, A i j = ∑ k : Fin 4, A 0 k :=
  (col_sum_pair_of_isOrthogonalPermutative hA).2 j

/-- No `4 × 4` orthogonal permutative matrix over a characteristic-zero field has row-multiplicity
pattern `(2, 2)` (`A 0 = ![a, a, b, b]`). -/
theorem not_isOrthogonalPermutative_of_row_two_two {A : Matrix (Fin 4) (Fin 4) K}
    (hA : A.IsOrthogonalPermutative) {a b : K} (h0 : A 0 = ![a, a, b, b]) : False := by
  obtain ⟨hO, hP⟩ := (isOrthogonalPermutative_iff A).mp hA
  have hsq := col_sum_sq_of_isOrthogonalPermutative hA
  have hrow_cases : ∀ i : Fin 4, i ≠ 0 →
      A i = ![b, b, a, a] ∨ ∑ j : Fin 4, A 0 j * A i j = (a + b) ^ 2 := fun i hi0 ↦ by
    obtain ⟨σ, hσ⟩ := (isPermutative_iff_row_zero A).mp hP i
    have hval : ∀ k : Fin 4, A 0 k = if k < 2 then a else b := fun k ↦ by fin_cases k <;> simp [h0]
    rcases two_two_perm_cases σ with ⟨c0, c1, c2, c3⟩ | ⟨c0, c1, c2, c3⟩ | ⟨h01, h23⟩
    · exfalso; apply row_ne_of_ne_of_orthogonal hO hi0; ext j
      rw [hσ j, hval (σ j), hval j]; fin_cases j <;> simp [c0, c1, not_lt.mpr c2, not_lt.mpr c3]
    · left; ext j; rw [hσ j, hval (σ j)]
      fin_cases j <;> simp [not_lt.mpr c0, not_lt.mpr c1, c2, c3]
    · right; rw [Fin.sum_univ_four]; simp only [hσ, hval]
      have h10 : σ 1 < 2 ↔ ¬ σ 0 < 2 := by tauto
      have h32 : σ 3 < 2 ↔ ¬ σ 2 < 2 := by tauto
      simp only [h10, h32]
      by_cases hc0 : σ 0 < 2 <;> by_cases hc2 : σ 2 < 2 <;>
        simp only [hc0, hc2, Fin.isValue, Fin.reduceLT, ↓reduceIte, not_true_eq_false,
          not_false_eq_true] <;> ring
  have hex_i : ∃ i : Fin 4, i ≠ 0 ∧ ∑ j : Fin 4, A 0 j * A i j = (a + b) ^ 2 := by
    rcases hrow_cases 1 (by decide) with h1 | h1
    · rcases hrow_cases 2 (by decide) with h2 | h2
      · exact False.elim (row_ne_of_ne_of_orthogonal hO (i := 1) (k := 2) (by decide)
          (h1.trans h2.symm))
      · exact ⟨2, by decide, h2⟩
    · exact ⟨1, by decide, h1⟩
  obtain ⟨i, hi0, hdot⟩ := hex_i
  have hzero := row_dot_row_of_orthogonal hO 0 i
  simp only [hi0.symm, ↓reduceIte] at hzero
  have hab0 : a + b = 0 := sq_eq_zero_iff.mp (hdot.symm.trans hzero)
  have hs0 : ∑ k : Fin 4, A 0 k = 0 := by
    rw [Fin.sum_univ_four, h0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination 2 * hab0
  rw [hs0, zero_pow (by decide)] at hsq
  exact zero_ne_one hsq

private lemma eq_of_sum_ite_eq_one {P : Fin 4 → Prop} [DecidablePred P]
    (hsum : (∑ i : Fin 4, if P i then (1 : K) else 0) = 1)
    {i₁ i₂ : Fin 4} (h₁ : P i₁) (h₂ : P i₂) : i₁ = i₂ := by
  by_contra hne
  have hcast : ((∑ i : Fin 4, if P i then (1 : ℕ) else 0 : ℕ) : K) = ((1 : ℕ) : K) := by
    push_cast; exact hsum
  have h1 : (∑ i : Fin 4, if P i then (1 : ℕ) else 0) = 1 := Nat.cast_injective hcast
  have hle : 2 ≤ ∑ i : Fin 4, if P i then (1 : ℕ) else 0 := calc
    2 = ∑ i ∈ ({i₁, i₂} : Finset (Fin 4)), if P i then 1 else 0 := by
          rw [Finset.sum_pair hne]; simp [h₁, h₂]
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  omega

/-- Any `4 × 4` orthogonal permutative matrix over a characteristic-zero field with
row-multiplicity pattern `(2, 1, 1)` (`A 0 = ![a, a, b, c]` with `a, b, c` pairwise distinct)
decomposes into four pairwise disjoint permutation matrices. -/
theorem sum_disjoint_of_row_two_one_one {A : Matrix (Fin 4) (Fin 4) K}
    (hA : A.IsOrthogonalPermutative) {a b c : K}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h0 : A 0 = ![a, a, b, c]) :
    ∃ (coeff : Fin 4 → K) (τ : Fin 4 → Equiv.Perm (Fin 4)),
      (∀ p q : Fin 4, p ≠ q → ∀ i : Fin 4, τ p i ≠ τ q i) ∧
      A = ∑ p : Fin 4, coeff p • (τ p).permMatrix K := by
  classical
  obtain ⟨hO, hP⟩ := (isOrthogonalPermutative_iff A).mp hA
  have hcol_sum := col_sum_eq_row_sum_of_isOrthogonalPermutative hA
  let σrow : Fin 4 → Equiv.Perm (Fin 4) :=
    fun i ↦ Classical.choose ((isPermutative_iff_row_zero A).mp hP i)
  have hσrow : ∀ i j : Fin 4, A i j = A 0 (σrow i j) :=
    fun i ↦ Classical.choose_spec ((isPermutative_iff_row_zero A).mp hP i)
  have hrow0_sum : ∑ k : Fin 4, A 0 k = 2 * a + b + c := by
    rw [Fin.sum_univ_four, h0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hrow0_sq : 2 * a ^ 2 + b ^ 2 + c ^ 2 = 1 := by
    have h1 := row_dot_row_of_orthogonal hO 0 0
    simp only [↓reduceIte, Fin.sum_univ_four, h0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h1; linear_combination h1
  have hcol_counts : ∀ j : Fin 4,
      (∑ i : Fin 4, if σrow i j = 2 then (1 : K) else 0) = 1 ∧
      (∑ i : Fin 4, if σrow i j = 3 then (1 : K) else 0) = 1 := fun j ↦ by
    let na : K := ∑ i : Fin 4, if σrow i j < 2 then 1 else 0
    let nb : K := ∑ i : Fin 4, if σrow i j = 2 then 1 else 0
    let nc : K := ∑ i : Fin 4, if σrow i j = 3 then 1 else 0
    have hpart1 : ∀ k : Fin 4,
        (if k < 2 then (1 : K) else 0) + (if k = 2 then 1 else 0) +
          (if k = 3 then 1 else 0) = 1 :=
      fun k ↦ by fin_cases k <;> norm_num
    have h0_eq : na + nb + nc = 4 := by
      dsimp only [na, nb, nc]; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      simp only [hpart1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    have hv1 : ∀ k : Fin 4, A 0 k =
        (if k < 2 then (1 : K) else 0) * a + (if k = 2 then 1 else 0) * b +
          (if k = 3 then 1 else 0) * c := fun k ↦ by fin_cases k <;> simp [h0]
    have hv2 : ∀ k : Fin 4, A 0 k ^ 2 =
        (if k < 2 then (1 : K) else 0) * a ^ 2 + (if k = 2 then 1 else 0) * b ^ 2 +
          (if k = 3 then 1 else 0) * c ^ 2 := fun k ↦ by fin_cases k <;> simp [h0]
    have h1_eq : na * a + nb * b + nc * c = 2 * a + b + c := by
      dsimp only [na, nb, nc]
      have hs := (hcol_sum j).trans hrow0_sum
      simp only [Fin.sum_univ_four] at hs ⊢
      rw [hσrow 0 j, hσrow 1 j, hσrow 2 j, hσrow 3 j] at hs
      simp only [hv1] at hs; linear_combination hs
    have h2_eq : na * a ^ 2 + nb * b ^ 2 + nc * c ^ 2 = 2 * a ^ 2 + b ^ 2 + c ^ 2 := by
      dsimp only [na, nb, nc]
      have hc := col_dot_col_of_orthogonal hO j j
      simp only [↓reduceIte, ← sq] at hc
      have hs := hc.trans hrow0_sq.symm
      simp only [Fin.sum_univ_four] at hs ⊢
      rw [hσrow 0 j, hσrow 1 j, hσrow 2 j, hσrow 3 j] at hs
      simp only [hv2] at hs; linear_combination hs
    have hdb : (b - a) * (b - c) * (nb - 1) = 0 := by
      linear_combination h2_eq - (a + c) * h1_eq + a * c * h0_eq
    have hdc : (c - a) * (c - b) * (nc - 1) = 0 := by
      linear_combination h2_eq - (a + b) * h1_eq + a * b * h0_eq
    have hba : (b - a) * (b - c) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hbc)
    have hca : (c - a) * (c - b) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr hac.symm) (sub_ne_zero.mpr hbc.symm)
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hdb).resolve_left hba),
      sub_eq_zero.mp ((mul_eq_zero.mp hdc).resolve_left hca)⟩
  have hinj_b : Function.Injective (fun i : Fin 4 ↦ (σrow i).symm 2) := fun i₁ i₂ heq ↦
    eq_of_sum_ite_eq_one (hcol_counts ((σrow i₁).symm 2)).1 ((σrow i₁).apply_symm_apply 2)
      (by rw [show (σrow i₁).symm 2 = (σrow i₂).symm 2 from heq]
          exact (σrow i₂).apply_symm_apply 2)
  have hinj_c : Function.Injective (fun i : Fin 4 ↦ (σrow i).symm 3) := fun i₁ i₂ heq ↦
    eq_of_sum_ite_eq_one (hcol_counts ((σrow i₁).symm 3)).2 ((σrow i₁).apply_symm_apply 3)
      (by rw [show (σrow i₁).symm 3 = (σrow i₂).symm 3 from heq]
          exact (σrow i₂).apply_symm_apply 3)
  let τb : Equiv.Perm (Fin 4) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj_b)
  let τc : Equiv.Perm (Fin 4) := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj_c)
  have hbc_disj : ∀ i : Fin 4, τb i ≠ τc i := fun i heq ↦
    (by decide : (2 : Fin 4) ≠ 3) ((σrow i).symm.injective heq)
  obtain ⟨τ₃, τ₄, h3b, h4b, h3c, h4c, h34⟩ := exists_compl_disjoint_perm_fin_four hbc_disj
  let τ : Fin 4 → Equiv.Perm (Fin 4) := fun | 0 => τb | 1 => τc | 2 => τ₃ | 3 => τ₄
  let coeff : Fin 4 → K := fun | 0 => b | 1 => c | 2 => a | 3 => a
  have hdisj : ∀ p q : Fin 4, p ≠ q → ∀ i : Fin 4, τ p i ≠ τ q i := by
    intro p q hne i
    fin_cases p <;> fin_cases q <;> try exact (hne rfl).elim
    all_goals
      dsimp only [τ]
      first
      | exact hbc_disj i | exact (hbc_disj i).symm | exact h3b i | exact (h3b i).symm
      | exact h4b i | exact (h4b i).symm | exact h3c i | exact (h3c i).symm
      | exact h4c i | exact (h4c i).symm | exact h34 i | exact (h34 i).symm
  refine ⟨coeff, τ, hdisj, eq_sum_disjoint_perm_of_apply hdisj fun p i ↦ ?_⟩
  fin_cases p
  · change A i ((σrow i).symm 2) = b; rw [hσrow, Equiv.apply_symm_apply, h0]; rfl
  · change A i ((σrow i).symm 3) = c; rw [hσrow, Equiv.apply_symm_apply, h0]; rfl
  · have h2 : σrow i (τ₃ i) ≠ 2 := fun h ↦ h3b i ((σrow i).symm_apply_eq.mpr h.symm).symm
    have h3 : σrow i (τ₃ i) ≠ 3 := fun h ↦ h3c i ((σrow i).symm_apply_eq.mpr h.symm).symm
    change A i (τ₃ i) = a; rw [hσrow, h0]
    generalize σrow i (τ₃ i) = k at h2 h3 ⊢; fin_cases k <;> simp at h2 h3 ⊢
  · have h2 : σrow i (τ₄ i) ≠ 2 := fun h ↦ h4b i ((σrow i).symm_apply_eq.mpr h.symm).symm
    have h3 : σrow i (τ₄ i) ≠ 3 := fun h ↦ h4c i ((σrow i).symm_apply_eq.mpr h.symm).symm
    change A i (τ₄ i) = a; rw [hσrow, h0]
    generalize σrow i (τ₄ i) = k at h2 h3 ⊢; fin_cases k <;> simp at h2 h3 ⊢

/-- Exhaustive repeated-entry row reduction: any `4 × 4` orthogonal permutative matrix over a
characteristic-zero field whose first row is not injective (`(4)`, `(3, 1)`, `(2, 2)`, or
`(2, 1, 1)`) decomposes into four pairwise disjoint permutation matrices. -/
theorem exists_sum_disjoint_perm_of_not_injective_row_zero {A : Matrix (Fin 4) (Fin 4) K}
    (hA : A.IsOrthogonalPermutative) (hnot_inj : ¬ Function.Injective (A 0)) :
    ∃ (c : Fin 4 → K) (τ : Fin 4 → Equiv.Perm (Fin 4)),
      (∀ p q : Fin 4, p ≠ q → ∀ i : Fin 4, τ p i ≠ τ q i) ∧
      A = ∑ p : Fin 4, c p • (τ p).permMatrix K := by
  simp only [Function.Injective, not_forall] at hnot_inj
  obtain ⟨j₁, j₂, heq12, hne12⟩ := hnot_inj
  obtain ⟨π, hπ0, hπ1⟩ := exists_perm_map_zero_one hne12
  apply pullback_sum_disjoint_mul_permMatrix π⁻¹
  let B : Matrix (Fin 4) (Fin 4) K := A * (π⁻¹).permMatrix K
  have hB : B.IsOrthogonalPermutative := hA.mul_permMatrix π⁻¹
  let a : K := A 0 j₁
  have hB00 : B 0 0 = a := by
    change (A * (π⁻¹).permMatrix K) 0 0 = a; rw [mul_permMatrix_apply]
    have hs0 : (π⁻¹).symm 0 = j₁ := hπ0; rw [hs0]
  have hB01 : B 0 1 = a := by
    change (A * (π⁻¹).permMatrix K) 0 1 = a; rw [mul_permMatrix_apply]
    have hs1 : (π⁻¹).symm 1 = j₂ := hπ1; rw [hs1, ← heq12]
  by_cases h2 : B 0 2 = a
  · by_cases h3 : B 0 3 = a
    · exact False.elim (not_isOrthogonalPermutative_of_row_zero_const hB
        (a := a) (fun j ↦ by fin_cases j <;> assumption))
    · exact sum_disjoint_of_row_three_one hB
        (by ext j; fin_cases j <;> [exact hB00; exact hB01; exact h2; rfl])
  · by_cases h3 : B 0 3 = a
    · apply pullback_sum_disjoint_mul_permMatrix permFour34
      refine sum_disjoint_of_row_three_one (hB.mul_permMatrix permFour34) (a := a) (b := B 0 2) ?_
      ext j
      change (B * permFour34.permMatrix K) 0 j = ![a, a, a, B 0 2] j
      rw [mul_permMatrix_apply, permFour34_symm]
      rcases fin_four_eq_cases j with rfl | rfl | rfl | rfl <;>
        simp only [permFour34_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Fin.isValue, hB00, hB01, h3]
    · by_cases h23 : B 0 2 = B 0 3
      · exact False.elim (not_isOrthogonalPermutative_of_row_two_two hB
          (by ext j; fin_cases j <;> [exact hB00; exact hB01; rfl; exact h23.symm]))
      · exact sum_disjoint_of_row_two_one_one hB (Ne.symm h2) (Ne.symm h3) h23
          (by ext j; fin_cases j <;> [exact hB00; exact hB01; rfl; rfl])

end RepeatedRowReductions

end Papers.arxiv_2303_06467
