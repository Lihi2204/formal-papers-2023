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

public import PaperLib.LinearAlgebra.Matrix.Permutative.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Definitions and Parametric Carriers for Orthogonal Permutative Matrices of Order 4

Core definitions, named `S_4` permutations, permutation-matrix carriers, symbolic permutative
matrices, and block-parametric orthogonal permutative matrix (OPM) families for Mandal and
Adhikari, *A characterization of orthogonal permutative matrices of order 4* (`arXiv:2303.06467`),
all proved under standard Lean axioms.

## Main declarations

- Named non-identity permutations in `Equiv.Perm (Fin 4)`:
  transpositions `permFour12`, `permFour13`, `permFour14`, `permFour23`, `permFour24`,
  `permFour34`; double transpositions `permFour12_34`, `permFour13_24`, `permFour14_23`;
  3-cycles `permFour123`, `permFour132`, `permFour124`, `permFour142`, `permFour134`,
  `permFour143`, `permFour234`, `permFour243`; 4-cycles `permFour1234`, `permFour1432`,
  `permFour1324`, `permFour1423`, `permFour1243`, `permFour1342`, together with `_def`,
  `_apply`, and `_symm` evaluation lemmas.
- Permutation-matrix and symbolic permutative carriers:
  `permMatrices`, `onePlusPermThree`, `symbolicPermutativeFour`,
  `isPermutative_iff_exists_symbolicPermutativeFour`.
- Block and parametric OPM families of order `4`:
  `opmBlockA`, `opmBlockBPlus`, `opmBlockBMinus`, `opmBlockF`, `opmMatMPlus`, `opmMatMMinus`,
  `opmMatNPlus`, `opmMatNMinus`, `opmFourX₁`, `opmFourX₂`, `opmFourX₃`, `opmFourX₄`,
  `opmFourXSub`, `opmFourY₁`, `opmFourY₂`, `opmFourY₃`, `opmFourY₄`, `opmFourYSub`,
  `opmFourZ₁`, `opmFourZ₂`, `opmFourZ₃`, `opmFourZ₄`, `opmFourZSub`, `opmFourX`, `opmFourY`,
  `opmFourZ`, `opmFourX₁Trig`, `opmFourY₁Trig`, `opmFourZ₁Trig`.

## Source correspondence

Corresponds to `main.tex`, Section 2:
- `\label{permutative:A}`: `symbolicPermutativeFour`,
  `isPermutative_iff_exists_symbolicPermutativeFour`.
- `\label{thm1}`, `\label{eqn:x1to4}`, `\label{eqn:y1to4}`, `\label{eqn:z1to4}`:
  `permMatrices`, `onePlusPermThree`, `opmBlockA`–`opmBlockF`, `opmMatMPlus`–`opmMatNMinus`,
  `opmFourX₁`–`opmFourZ₄`, `opmFourXSub`–`opmFourZSub`, `opmFourX`–`opmFourZ`.
- `\label{coin:x1}`, `\label{coin:y1}`, `\label{coin:z1}`:
  `opmFourX₁Trig`, `opmFourY₁Trig`, `opmFourZ₁Trig`.
-/

public section

namespace Papers.arxiv_2303_06467

open Matrix

/-! ### 1. Named non-identity permutations in `Equiv.Perm (Fin 4)` -/

section PermFour

/-- The transposition `(1 2)` on `Fin 4` (`0 ↔ 1`). -/
def permFour12 : Equiv.Perm (Fin 4) := Equiv.swap 0 1
/-- The transposition `(1 3)` on `Fin 4` (`0 ↔ 2`). -/
def permFour13 : Equiv.Perm (Fin 4) := Equiv.swap 0 2
/-- The transposition `(1 4)` on `Fin 4` (`0 ↔ 3`). -/
def permFour14 : Equiv.Perm (Fin 4) := Equiv.swap 0 3
/-- The transposition `(2 3)` on `Fin 4` (`1 ↔ 2`). -/
def permFour23 : Equiv.Perm (Fin 4) := Equiv.swap 1 2
/-- The transposition `(2 4)` on `Fin 4` (`1 ↔ 3`). -/
def permFour24 : Equiv.Perm (Fin 4) := Equiv.swap 1 3
/-- The transposition `(3 4)` on `Fin 4` (`2 ↔ 3`). -/
def permFour34 : Equiv.Perm (Fin 4) := Equiv.swap 2 3
/-- The double transposition `(1 2)(3 4)` on `Fin 4` (`0 ↔ 1, 2 ↔ 3`). -/
def permFour12_34 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
/-- The double transposition `(1 3)(2 4)` on `Fin 4` (`0 ↔ 2, 1 ↔ 3`). -/
def permFour13_24 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
/-- The double transposition `(1 4)(2 3)` on `Fin 4` (`0 ↔ 3, 1 ↔ 2`). -/
def permFour14_23 : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
/-- The 3-cycle `(1 2 3)` on `Fin 4` (`0 ↦ 1 ↦ 2 ↦ 0`). -/
def permFour123 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
/-- The 3-cycle `(1 3 2)` on `Fin 4` (`0 ↦ 2 ↦ 1 ↦ 0`). -/
def permFour132 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 2 1
/-- The 3-cycle `(1 2 4)` on `Fin 4` (`0 ↦ 1 ↦ 3 ↦ 0`). -/
def permFour124 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 3
/-- The 3-cycle `(1 4 2)` on `Fin 4` (`0 ↦ 3 ↦ 1 ↦ 0`). -/
def permFour142 : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 3 1
/-- The 3-cycle `(1 3 4)` on `Fin 4` (`0 ↦ 2 ↦ 3 ↦ 0`). -/
def permFour134 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 2 3
/-- The 3-cycle `(1 4 3)` on `Fin 4` (`0 ↦ 3 ↦ 2 ↦ 0`). -/
def permFour143 : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 3 2
/-- The 3-cycle `(2 3 4)` on `Fin 4` (`1 ↦ 2 ↦ 3 ↦ 1`). -/
def permFour234 : Equiv.Perm (Fin 4) := Equiv.swap 1 2 * Equiv.swap 2 3
/-- The 3-cycle `(2 4 3)` on `Fin 4` (`1 ↦ 3 ↦ 2 ↦ 1`). -/
def permFour243 : Equiv.Perm (Fin 4) := Equiv.swap 1 3 * Equiv.swap 3 2
/-- The 4-cycle `(1 2 3 4)` on `Fin 4` (`0 ↦ 1 ↦ 2 ↦ 3 ↦ 0`). -/
def permFour1234 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
/-- The 4-cycle `(1 4 3 2)` on `Fin 4` (`0 ↦ 3 ↦ 2 ↦ 1 ↦ 0`). -/
def permFour1432 : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 3 2 * Equiv.swap 2 1
/-- The 4-cycle `(1 3 2 4)` on `Fin 4` (`0 ↦ 2 ↦ 1 ↦ 3 ↦ 0`). -/
def permFour1324 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 2 1 * Equiv.swap 1 3
/-- The 4-cycle `(1 4 2 3)` on `Fin 4` (`0 ↦ 3 ↦ 1 ↦ 2 ↦ 0`). -/
def permFour1423 : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 3 1 * Equiv.swap 1 2
/-- The 4-cycle `(1 2 4 3)` on `Fin 4` (`0 ↦ 1 ↦ 3 ↦ 2 ↦ 0`). -/
def permFour1243 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 2
/-- The 4-cycle `(1 3 4 2)` on `Fin 4` (`0 ↦ 2 ↦ 3 ↦ 1 ↦ 0`). -/
def permFour1342 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 2 3 * Equiv.swap 3 1

theorem permFour12_def : permFour12 = Equiv.swap 0 1 := by rfl
theorem permFour13_def : permFour13 = Equiv.swap 0 2 := by rfl
theorem permFour14_def : permFour14 = Equiv.swap 0 3 := by rfl
theorem permFour23_def : permFour23 = Equiv.swap 1 2 := by rfl
theorem permFour24_def : permFour24 = Equiv.swap 1 3 := by rfl
theorem permFour34_def : permFour34 = Equiv.swap 2 3 := by rfl
theorem permFour12_34_def : permFour12_34 = Equiv.swap 0 1 * Equiv.swap 2 3 := by rfl
theorem permFour13_24_def : permFour13_24 = Equiv.swap 0 2 * Equiv.swap 1 3 := by rfl
theorem permFour14_23_def : permFour14_23 = Equiv.swap 0 3 * Equiv.swap 1 2 := by rfl
theorem permFour123_def : permFour123 = Equiv.swap 0 1 * Equiv.swap 1 2 := by rfl
theorem permFour132_def : permFour132 = Equiv.swap 0 2 * Equiv.swap 2 1 := by rfl
theorem permFour124_def : permFour124 = Equiv.swap 0 1 * Equiv.swap 1 3 := by rfl
theorem permFour142_def : permFour142 = Equiv.swap 0 3 * Equiv.swap 3 1 := by rfl
theorem permFour134_def : permFour134 = Equiv.swap 0 2 * Equiv.swap 2 3 := by rfl
theorem permFour143_def : permFour143 = Equiv.swap 0 3 * Equiv.swap 3 2 := by rfl
theorem permFour234_def : permFour234 = Equiv.swap 1 2 * Equiv.swap 2 3 := by rfl
theorem permFour243_def : permFour243 = Equiv.swap 1 3 * Equiv.swap 3 2 := by rfl
theorem permFour1234_def : permFour1234 = Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 := by
  rfl
theorem permFour1432_def : permFour1432 = Equiv.swap 0 3 * Equiv.swap 3 2 * Equiv.swap 2 1 := by
  rfl
theorem permFour1324_def : permFour1324 = Equiv.swap 0 2 * Equiv.swap 2 1 * Equiv.swap 1 3 := by
  rfl
theorem permFour1423_def : permFour1423 = Equiv.swap 0 3 * Equiv.swap 3 1 * Equiv.swap 1 2 := by
  rfl
theorem permFour1243_def : permFour1243 = Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 2 := by
  rfl
theorem permFour1342_def : permFour1342 = Equiv.swap 0 2 * Equiv.swap 2 3 * Equiv.swap 3 1 := by
  rfl

@[simp, grind =] theorem permFour12_apply (i : Fin 4) :
    permFour12 i = match i with | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3 := by fin_cases i <;> decide
@[simp, grind =] theorem permFour13_apply (i : Fin 4) :
    permFour13 i = match i with | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 3 := by fin_cases i <;> decide
@[simp, grind =] theorem permFour14_apply (i : Fin 4) :
    permFour14 i = match i with | 0 => 3 | 1 => 1 | 2 => 2 | 3 => 0 := by fin_cases i <;> decide
@[simp, grind =] theorem permFour23_apply (i : Fin 4) :
    permFour23 i = match i with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 := by fin_cases i <;> decide
@[simp, grind =] theorem permFour24_apply (i : Fin 4) :
    permFour24 i = match i with | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 1 := by fin_cases i <;> decide
@[simp, grind =] theorem permFour34_apply (i : Fin 4) :
    permFour34 i = match i with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 := by fin_cases i <;> decide
@[simp, grind =] theorem permFour12_34_apply (i : Fin 4) :
    permFour12_34 i = match i with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 := by fin_cases i <;> decide
@[simp, grind =] theorem permFour13_24_apply (i : Fin 4) :
    permFour13_24 i = match i with | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1 := by fin_cases i <;> decide
@[simp, grind =] theorem permFour14_23_apply (i : Fin 4) :
    permFour14_23 i = match i with | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0 := by fin_cases i <;> decide
@[simp, grind =] theorem permFour123_apply (i : Fin 4) :
    permFour123 i = match i with | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 3 := by fin_cases i <;> decide
@[simp, grind =] theorem permFour132_apply (i : Fin 4) :
    permFour132 i = match i with | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 3 := by fin_cases i <;> decide
@[simp, grind =] theorem permFour124_apply (i : Fin 4) :
    permFour124 i = match i with | 0 => 1 | 1 => 3 | 2 => 2 | 3 => 0 := by fin_cases i <;> decide
@[simp, grind =] theorem permFour142_apply (i : Fin 4) :
    permFour142 i = match i with | 0 => 3 | 1 => 0 | 2 => 2 | 3 => 1 := by fin_cases i <;> decide
@[simp, grind =] theorem permFour134_apply (i : Fin 4) :
    permFour134 i = match i with | 0 => 2 | 1 => 1 | 2 => 3 | 3 => 0 := by fin_cases i <;> decide
@[simp, grind =] theorem permFour143_apply (i : Fin 4) :
    permFour143 i = match i with | 0 => 3 | 1 => 1 | 2 => 0 | 3 => 2 := by fin_cases i <;> decide
@[simp, grind =] theorem permFour234_apply (i : Fin 4) :
    permFour234 i = match i with | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 1 := by fin_cases i <;> decide
@[simp, grind =] theorem permFour243_apply (i : Fin 4) :
    permFour243 i = match i with | 0 => 0 | 1 => 3 | 2 => 1 | 3 => 2 := by fin_cases i <;> decide
@[simp, grind =] theorem permFour1234_apply (i : Fin 4) :
    permFour1234 i = match i with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0 := by fin_cases i <;> decide
@[simp, grind =] theorem permFour1432_apply (i : Fin 4) :
    permFour1432 i = match i with | 0 => 3 | 1 => 0 | 2 => 1 | 3 => 2 := by fin_cases i <;> decide
@[simp, grind =] theorem permFour1324_apply (i : Fin 4) :
    permFour1324 i = match i with | 0 => 2 | 1 => 3 | 2 => 1 | 3 => 0 := by fin_cases i <;> decide
@[simp, grind =] theorem permFour1423_apply (i : Fin 4) :
    permFour1423 i = match i with | 0 => 3 | 1 => 2 | 2 => 0 | 3 => 1 := by fin_cases i <;> decide
@[simp, grind =] theorem permFour1243_apply (i : Fin 4) :
    permFour1243 i = match i with | 0 => 1 | 1 => 3 | 2 => 0 | 3 => 2 := by fin_cases i <;> decide
@[simp, grind =] theorem permFour1342_apply (i : Fin 4) :
    permFour1342 i = match i with | 0 => 2 | 1 => 0 | 2 => 3 | 3 => 1 := by fin_cases i <;> decide

@[simp, grind =] theorem permFour12_symm : permFour12.symm = permFour12 := by decide
@[simp, grind =] theorem permFour13_symm : permFour13.symm = permFour13 := by decide
@[simp, grind =] theorem permFour14_symm : permFour14.symm = permFour14 := by decide
@[simp, grind =] theorem permFour23_symm : permFour23.symm = permFour23 := by decide
@[simp, grind =] theorem permFour24_symm : permFour24.symm = permFour24 := by decide
@[simp, grind =] theorem permFour34_symm : permFour34.symm = permFour34 := by decide
@[simp, grind =] theorem permFour12_34_symm : permFour12_34.symm = permFour12_34 := by decide
@[simp, grind =] theorem permFour13_24_symm : permFour13_24.symm = permFour13_24 := by decide
@[simp, grind =] theorem permFour14_23_symm : permFour14_23.symm = permFour14_23 := by decide
@[simp, grind =] theorem permFour123_symm : permFour123.symm = permFour132 := by decide
@[simp, grind =] theorem permFour132_symm : permFour132.symm = permFour123 := by decide
@[simp, grind =] theorem permFour124_symm : permFour124.symm = permFour142 := by decide
@[simp, grind =] theorem permFour142_symm : permFour142.symm = permFour124 := by decide
@[simp, grind =] theorem permFour134_symm : permFour134.symm = permFour143 := by decide
@[simp, grind =] theorem permFour143_symm : permFour143.symm = permFour134 := by decide
@[simp, grind =] theorem permFour234_symm : permFour234.symm = permFour243 := by decide
@[simp, grind =] theorem permFour243_symm : permFour243.symm = permFour234 := by decide
@[simp, grind =] theorem permFour1234_symm : permFour1234.symm = permFour1432 := by decide
@[simp, grind =] theorem permFour1432_symm : permFour1432.symm = permFour1234 := by decide
@[simp, grind =] theorem permFour1324_symm : permFour1324.symm = permFour1423 := by decide
@[simp, grind =] theorem permFour1423_symm : permFour1423.symm = permFour1324 := by decide
@[simp, grind =] theorem permFour1243_symm : permFour1243.symm = permFour1342 := by decide
@[simp, grind =] theorem permFour1342_symm : permFour1342.symm = permFour1243 := by decide

end PermFour

/-! ### 2. Permutation-matrix carriers and parametric OPM families -/

section PermMatrices

/-- The set `𝒫_n` of `n × n` permutation matrices over `R`, given as the range of
`Equiv.Perm.permMatrix R`. -/
def permMatrices (n R : Type*) [DecidableEq n] [Zero R] [One R] : Set (Matrix n n R) :=
  Set.range fun σ : Equiv.Perm n ↦ σ.permMatrix R

theorem permMatrices_def (n R : Type*) [DecidableEq n] [Zero R] [One R] :
    permMatrices n R = Set.range fun σ : Equiv.Perm n ↦ σ.permMatrix R := by rfl

@[simp, grind =] theorem mem_permMatrices_iff {n R : Type*} [DecidableEq n] [Zero R] [One R]
    {M : Matrix n n R} : M ∈ permMatrices n R ↔ ∃ σ : Equiv.Perm n, σ.permMatrix R = M := by rfl

theorem permMatrix_mem_permMatrices {n R : Type*} [DecidableEq n] [Zero R] [One R]
    (σ : Equiv.Perm n) : σ.permMatrix R ∈ permMatrices n R := ⟨σ, rfl⟩

theorem one_mem_permMatrices {n R : Type*} [DecidableEq n] [Zero R] [One R] :
    (1 : Matrix n n R) ∈ permMatrices n R := ⟨1, permMatrix_one⟩

/-- Closure of `permMatrices n R` under matrix multiplication. -/
theorem mul_mem_permMatrices {n R : Type*} [Fintype n] [DecidableEq n] [NonAssocSemiring R]
    {P Q : Matrix n n R} (hP : P ∈ permMatrices n R) (hQ : Q ∈ permMatrices n R) :
    P * Q ∈ permMatrices n R := by
  rcases mem_permMatrices_iff.mp hP with ⟨σ, rfl⟩
  rcases mem_permMatrices_iff.mp hQ with ⟨τ, rfl⟩
  refine permMatrices_def n R ▸ ⟨τ * σ, ?_⟩
  ext i j
  rw [permMatrix_mul_apply]
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

/-- Closure of `permMatrices n R` under matrix transposition. -/
theorem transpose_mem_permMatrices {n R : Type*} [DecidableEq n] [Zero R] [One R]
    {P : Matrix n n R} (hP : P ∈ permMatrices n R) :
    Pᵀ ∈ permMatrices n R := by
  rcases mem_permMatrices_iff.mp hP with ⟨σ, rfl⟩
  refine permMatrices_def n R ▸ ⟨σ⁻¹, ?_⟩
  ext i j
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Equiv.eq_symm_apply, eq_comm]

/-- Every permutation matrix is an orthogonal permutative matrix (`𝒫_n ⊆ 𝒪𝒫_n`). -/
theorem permMatrices_subset_orthogonalPermutative {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] : permMatrices n R ⊆ {M : Matrix n n R | M.IsOrthogonalPermutative} := by
  rintro _ hM
  rcases mem_permMatrices_iff.mp hM with ⟨σ, rfl⟩
  exact isOrthogonalPermutative_permMatrix σ

/-- Every permutation matrix belongs to `Matrix.orthogonalGroup n R`. -/
theorem permMatrices_subset_orthogonalGroup {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] : permMatrices n R ⊆ (Matrix.orthogonalGroup n R : Set (Matrix n n R)) :=
  fun _ hM ↦ (permMatrices_subset_orthogonalPermutative hM).mem_orthogonalGroup

end PermMatrices

section OnePlusPermThree

/-- Explicit evaluation of `(finSumFinEquiv : Fin 1 ⊕ Fin 3 ≃ Fin 4).symm`. -/
theorem finOneThree_symm_eq (i : Fin 4) :
    (finSumFinEquiv (m := 1) (n := 3)).symm i =
      match i with | 0 => Sum.inl 0 | 1 => Sum.inr 0 | 2 => Sum.inr 1 | 3 => Sum.inr 2 := by
  fin_cases i <;> exact (finSumFinEquiv (m := 1) (n := 3)).symm_apply_eq.mpr (by decide)

private lemma permMatrix_apply_ite' {n R : Type*} [DecidableEq n] [Zero R] [One R]
    (σ : Equiv.Perm n) (i j : n) : σ.permMatrix R i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

/-- The subgroup carrier `1 ⊕ 𝒫_3 ⊆ 𝒫_4` of `4 × 4` block-diagonal permutation matrices fixing the
first coordinate (`0 : Fin 4`). -/
def onePlusPermThree (R : Type*) [Zero R] [One R] : Set (Matrix (Fin 4) (Fin 4) R) :=
  {M | ∃ P ∈ permMatrices (Fin 3) R,
    M = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) R) 0 0 P)}

theorem onePlusPermThree_def (R : Type*) [Zero R] [One R] :
    onePlusPermThree R = {M | ∃ P ∈ permMatrices (Fin 3) R,
      M = Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) R) 0 0 P)} := by rfl

@[simp, grind =] theorem mem_onePlusPermThree_iff {R : Type*} [Zero R] [One R]
    {M : Matrix (Fin 4) (Fin 4) R} : M ∈ onePlusPermThree R ↔ ∃ P ∈ permMatrices (Fin 3) R,
      M = Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) R) 0 0 P) := by rfl

/-- Equivalence between `1 ⊕ 𝒫_3` and permutation matrices of `Fin 4` whose permutation fixes
`0`. -/
theorem mem_onePlusPermThree_iff_exists_perm_fix_zero {R : Type*} [Zero R] [One R]
    {M : Matrix (Fin 4) (Fin 4) R} :
    M ∈ onePlusPermThree R ↔ ∃ σ : Equiv.Perm (Fin 4), σ 0 = 0 ∧ M = σ.permMatrix R := by
  let e : Fin 1 ⊕ Fin 3 ≃ Fin 4 := finSumFinEquiv
  have he_inl : e (Sum.inl 0) = 0 := rfl
  have he_symm0 : e.symm 0 = Sum.inl 0 := finOneThree_symm_eq 0
  rw [mem_onePlusPermThree_iff]
  constructor
  · rintro ⟨_, ⟨τ, rfl⟩, rfl⟩
    let σ : Equiv.Perm (Fin 4) := e.symm.trans (((Equiv.refl (Fin 1)).sumCongr τ).trans e)
    refine ⟨σ, by simp [σ, he_symm0, he_inl], ?_⟩
    ext i j
    obtain ⟨si, rfl⟩ := e.surjective i
    obtain ⟨sj, rfl⟩ := e.surjective j
    rw [reindex_apply, submatrix_apply, e.symm_apply_apply, e.symm_apply_apply,
      permMatrix_apply_ite']
    have hσ : σ (e si) = e sj ↔ (Equiv.refl (Fin 1)).sumCongr τ si = sj := by
      simp [σ, e.injective.eq_iff]
    rcases si with a | a <;> rcases sj with b | b
    · have hab : a = b := Subsingleton.elim a b; subst hab; simp [hσ]
    · simp [hσ]
    · simp [hσ]
    · simp [hσ]
  · rintro ⟨σ, hσ0, rfl⟩
    have hinl : e.symm (σ (e (Sum.inl 0))) = Sum.inl 0 := by rw [he_inl, hσ0, he_symm0]
    have hinr : ∀ a : Fin 3, ∃ b : Fin 3, e.symm (σ (e (Sum.inr a))) = Sum.inr b := fun a ↦ by
      rcases h : e.symm (σ (e (Sum.inr a))) with x | b
      · fin_cases x
        exact False.elim (Sum.inr_ne_inl (e.injective (σ.injective (e.symm.injective
          (h.trans hinl.symm)))))
      · exact ⟨b, rfl⟩
    have hinr_inv : ∀ b : Fin 3, ∃ a : Fin 3, e.symm (σ.symm (e (Sum.inr b))) = Sum.inr a :=
      fun b ↦ by
        rcases h : e.symm (σ.symm (e (Sum.inr b))) with x | a
        · fin_cases x
          have hinl' : e.symm (σ.symm (e (Sum.inl 0))) = Sum.inl 0 := by
            rw [he_inl, σ.symm_apply_eq.mpr hσ0.symm, he_symm0]
          exact False.elim (Sum.inr_ne_inl (e.injective (σ.symm.injective (e.symm.injective
            (h.trans hinl'.symm)))))
        · exact ⟨a, rfl⟩
    classical
    let τFun : Fin 3 → Fin 3 := fun a ↦ Classical.choose (hinr a)
    let τInv : Fin 3 → Fin 3 := fun b ↦ Classical.choose (hinr_inv b)
    have hτFun : ∀ a, σ (e (Sum.inr a)) = e (Sum.inr (τFun a)) := fun a ↦
      e.symm.injective ((Classical.choose_spec (hinr a)).trans (e.symm_apply_apply _).symm)
    have hτInv : ∀ b, σ.symm (e (Sum.inr b)) = e (Sum.inr (τInv b)) := fun b ↦
      e.symm.injective ((Classical.choose_spec (hinr_inv b)).trans (e.symm_apply_apply _).symm)
    let τ : Equiv.Perm (Fin 3) :=
      { toFun := τFun, invFun := τInv
        left_inv := fun a ↦ Sum.inr.inj <| e.injective <| by
          rw [← hτInv, ← hτFun, σ.symm_apply_apply]
        right_inv := fun b ↦ Sum.inr.inj <| e.injective <| by
          rw [← hτFun, ← hτInv, σ.apply_symm_apply] }
    refine ⟨τ.permMatrix R, permMatrix_mem_permMatrices τ, ?_⟩
    ext i j
    obtain ⟨si, rfl⟩ := e.surjective i
    obtain ⟨sj, rfl⟩ := e.surjective j
    rw [reindex_apply, submatrix_apply, e.symm_apply_apply, e.symm_apply_apply,
      permMatrix_apply_ite']
    rcases si with a | a <;> rcases sj with b | b
    · fin_cases a; fin_cases b; simp [he_inl, hσ0]
    · fin_cases a
      have hne : (0 : Fin 4) ≠ e (Sum.inr b) := by
        rw [← he_inl]; exact fun h ↦ Sum.inl_ne_inr (e.injective h)
      simp [he_inl, hσ0, hne]
    · fin_cases b
      have hne : e (Sum.inr (τFun a)) ≠ 0 := by
        rw [← he_inl]; exact fun h ↦ Sum.inr_ne_inl (e.injective h)
      simp [he_inl, hτFun, hne]
    · have hiff : e (Sum.inr (τFun a)) = e (Sum.inr b) ↔ τ a = b := by simp [τ, e.injective.eq_iff]
      simp [hτFun, hiff]

/-- Every matrix in `1 ⊕ 𝒫_3` is a `4 × 4` permutation matrix. -/
theorem mem_permMatrices_of_mem_onePlusPermThree {R : Type*} [Zero R] [One R]
    {P : Matrix (Fin 4) (Fin 4) R} (hP : P ∈ onePlusPermThree R) :
    P ∈ permMatrices (Fin 4) R := by
  obtain ⟨σ, _, rfl⟩ := mem_onePlusPermThree_iff_exists_perm_fix_zero.mp hP
  exact permMatrix_mem_permMatrices σ

/-- Inclusion `1 ⊕ 𝒫_3 ⊆ 𝒫_4`. -/
theorem onePlusPermThree_subset_permMatrices (R : Type*) [Zero R] [One R] :
    onePlusPermThree R ⊆ permMatrices (Fin 4) R :=
  fun _ ↦ mem_permMatrices_of_mem_onePlusPermThree

theorem one_mem_onePlusPermThree {R : Type*} [Zero R] [One R] :
    (1 : Matrix (Fin 4) (Fin 4) R) ∈ onePlusPermThree R :=
  mem_onePlusPermThree_iff_exists_perm_fix_zero.mpr ⟨1, rfl, permMatrix_one.symm⟩

/-- Closure of `onePlusPermThree R` under matrix multiplication. -/
theorem mul_mem_onePlusPermThree {R : Type*} [NonAssocSemiring R]
    {P Q : Matrix (Fin 4) (Fin 4) R} (hP : P ∈ onePlusPermThree R)
    (hQ : Q ∈ onePlusPermThree R) : P * Q ∈ onePlusPermThree R := by
  obtain ⟨σ, hσ0, rfl⟩ := mem_onePlusPermThree_iff_exists_perm_fix_zero.mp hP
  obtain ⟨τ, hτ0, rfl⟩ := mem_onePlusPermThree_iff_exists_perm_fix_zero.mp hQ
  refine mem_onePlusPermThree_iff_exists_perm_fix_zero.mpr ⟨τ * σ, by simp [hσ0, hτ0], ?_⟩
  ext i j
  rw [permMatrix_mul_apply, permMatrix_apply_ite', permMatrix_apply_ite']
  rfl

/-- Closure of `onePlusPermThree R` under matrix transposition. -/
theorem transpose_mem_onePlusPermThree {R : Type*} [Zero R] [One R]
    {P : Matrix (Fin 4) (Fin 4) R} (hP : P ∈ onePlusPermThree R) :
    Pᵀ ∈ onePlusPermThree R := by
  obtain ⟨σ, hσ0, rfl⟩ := mem_onePlusPermThree_iff_exists_perm_fix_zero.mp hP
  refine mem_onePlusPermThree_iff_exists_perm_fix_zero.mpr
    ⟨σ⁻¹, σ.symm_apply_eq.mpr hσ0.symm, ?_⟩
  ext i j
  rw [transpose_apply, permMatrix_apply_ite', permMatrix_apply_ite']
  simp [Equiv.eq_symm_apply, eq_comm]

/-- Left multiplication by `P ∈ 1 ⊕ 𝒫_3` fixes row `0` of any `4 × 4` matrix. -/
theorem mul_row_zero_of_mem_onePlusPermThree {R : Type*} [NonAssocSemiring R]
    {P A : Matrix (Fin 4) (Fin 4) R} (hP : P ∈ onePlusPermThree R) :
    (P * A) 0 = A 0 := by
  obtain ⟨σ, hσ0, rfl⟩ := mem_onePlusPermThree_iff_exists_perm_fix_zero.mp hP
  ext j
  rw [permMatrix_mul_apply, hσ0]

theorem mul_apply_zero_of_mem_onePlusPermThree {R : Type*} [NonAssocSemiring R]
    {P A : Matrix (Fin 4) (Fin 4) R} (hP : P ∈ onePlusPermThree R) (j : Fin 4) :
    (P * A) 0 j = A 0 j :=
  congrFun (mul_row_zero_of_mem_onePlusPermThree hP) j

end OnePlusPermThree

section SymbolicPermutative

private lemma vecMul_permMatrix_apply {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    (x : n → R) (σ : Equiv.Perm n) (j : n) :
    (x ᵥ* σ.permMatrix R) j = x (σ⁻¹ j) := by
  rw [vecMul, dotProduct, Finset.sum_eq_single (σ⁻¹ j)]
  · simp
  · intro k _ hne
    have hk : σ k ≠ j := fun h ↦ hne (by simp [← h])
    simp [hk]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- Symbolic `4 × 4` matrix `A(x; P, Q, S)` whose four rows are `x`, `x ᵥ* P`, `x ᵥ* Q`, and
`x ᵥ* S`. -/
def symbolicPermutativeFour {R : Type*} [Semiring R] (x : Fin 4 → R)
    (P Q S : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![x, x ᵥ* P, x ᵥ* Q, x ᵥ* S]

theorem symbolicPermutativeFour_def {R : Type*} [Semiring R] (x : Fin 4 → R)
    (P Q S : Matrix (Fin 4) (Fin 4) R) :
    symbolicPermutativeFour x P Q S = Matrix.of ![x, x ᵥ* P, x ᵥ* Q, x ᵥ* S] := by rfl

@[simp, grind =] theorem symbolicPermutativeFour_apply_zero {R : Type*} [Semiring R]
    (x : Fin 4 → R) (P Q S : Matrix (Fin 4) (Fin 4) R) (j : Fin 4) :
    symbolicPermutativeFour x P Q S 0 j = x j := by rfl
@[simp, grind =] theorem symbolicPermutativeFour_apply_one {R : Type*} [Semiring R]
    (x : Fin 4 → R) (P Q S : Matrix (Fin 4) (Fin 4) R) (j : Fin 4) :
    symbolicPermutativeFour x P Q S 1 j = (x ᵥ* P) j := by rfl
@[simp, grind =] theorem symbolicPermutativeFour_apply_two {R : Type*} [Semiring R]
    (x : Fin 4 → R) (P Q S : Matrix (Fin 4) (Fin 4) R) (j : Fin 4) :
    symbolicPermutativeFour x P Q S 2 j = (x ᵥ* Q) j := by rfl
@[simp, grind =] theorem symbolicPermutativeFour_apply_three {R : Type*} [Semiring R]
    (x : Fin 4 → R) (P Q S : Matrix (Fin 4) (Fin 4) R) (j : Fin 4) :
    symbolicPermutativeFour x P Q S 3 j = (x ᵥ* S) j := by rfl

/-- Symbolic row characterization of `4 × 4` permutative matrices: `A` is permutative if and only
if `A = symbolicPermutativeFour x P Q S` for some row `x : Fin 4 → R` and permutation matrices
`P, Q, S ∈ permMatrices (Fin 4) R`. -/
theorem isPermutative_iff_exists_symbolicPermutativeFour {R : Type*} [Semiring R]
    {A : Matrix (Fin 4) (Fin 4) R} :
    A.IsPermutative ↔
      ∃ (x : Fin 4 → R) (P Q S : Matrix (Fin 4) (Fin 4) R),
        P ∈ permMatrices (Fin 4) R ∧ Q ∈ permMatrices (Fin 4) R ∧
          S ∈ permMatrices (Fin 4) R ∧ A = symbolicPermutativeFour x P Q S := by
  rw [isPermutative_iff_row_zero]
  constructor
  · intro h
    obtain ⟨σ₁, h₁⟩ := h 1
    obtain ⟨σ₂, h₂⟩ := h 2
    obtain ⟨σ₃, h₃⟩ := h 3
    refine ⟨A 0, (σ₁⁻¹).permMatrix R, (σ₂⁻¹).permMatrix R, (σ₃⁻¹).permMatrix R,
      permMatrix_mem_permMatrices _, permMatrix_mem_permMatrices _,
      permMatrix_mem_permMatrices _, ?_⟩
    ext i j
    fin_cases i
    · simp
    · simp [h₁ j, vecMul_permMatrix_apply]
    · simp [h₂ j, vecMul_permMatrix_apply]
    · simp [h₃ j, vecMul_permMatrix_apply]
  · rintro ⟨x, _, _, _, hp, hq, hs, rfl⟩ i
    rcases mem_permMatrices_iff.mp hp with ⟨σ₁, rfl⟩
    rcases mem_permMatrices_iff.mp hq with ⟨σ₂, rfl⟩
    rcases mem_permMatrices_iff.mp hs with ⟨σ₃, rfl⟩
    fin_cases i
    · exact ⟨1, fun _ ↦ by simp⟩
    · exact ⟨σ₁⁻¹, fun j ↦ by simp [vecMul_permMatrix_apply]⟩
    · exact ⟨σ₂⁻¹, fun j ↦ by simp [vecMul_permMatrix_apply]⟩
    · exact ⟨σ₃⁻¹, fun j ↦ by simp [vecMul_permMatrix_apply]⟩

end SymbolicPermutative

section BlockMatricesFour

/-- The `2 × 2` block `A_t = [[t, -t], [-t, t]]`. -/
def opmBlockA {R : Type*} [Ring R] (t : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![t, -t], ![-t, t]]
/-- The `2 × 2` block `B^+_t = [[t, 1 - t], [1 - t, t]]`. -/
def opmBlockBPlus {R : Type*} [Ring R] (t : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![t, 1 - t], ![1 - t, t]]
/-- The `2 × 2` block `B^-_t = [[t, -1 - t], [-1 - t, t]]`. -/
def opmBlockBMinus {R : Type*} [Ring R] (t : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![t, -1 - t], ![-1 - t, t]]
/-- The `2 × 2` swap block `F = [[0, 1], [1, 0]]`. -/
def opmBlockF (R : Type*) [Zero R] [One R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![0, 1], ![1, 0]]

theorem opmBlockA_def {R : Type*} [Ring R] (t : R) :
    opmBlockA t = Matrix.of ![![t, -t], ![-t, t]] := by rfl
theorem opmBlockBPlus_def {R : Type*} [Ring R] (t : R) :
    opmBlockBPlus t = Matrix.of ![![t, 1 - t], ![1 - t, t]] := by rfl
theorem opmBlockBMinus_def {R : Type*} [Ring R] (t : R) :
    opmBlockBMinus t = Matrix.of ![![t, -1 - t], ![-1 - t, t]] := by rfl
theorem opmBlockF_def (R : Type*) [Zero R] [One R] :
    opmBlockF R = Matrix.of ![![0, 1], ![1, 0]] := by rfl

/-- The `4 × 4` block matrix `M^+_{x, z} = [[A_x, B^+_z], [B^+_z, -A_x]]`. -/
def opmMatMPlus {R : Type*} [Ring R] (x z : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (opmBlockA x) (opmBlockBPlus z) (opmBlockBPlus z) (-opmBlockA x))
/-- The `4 × 4` block matrix `M^-_{x, z} = [[A_x, B^-_z], [B^-_z, -A_x]]`. -/
def opmMatMMinus {R : Type*} [Ring R] (x z : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (opmBlockA x) (opmBlockBMinus z) (opmBlockBMinus z) (-opmBlockA x))
/-- The `4 × 4` block matrix `N^+_{x, z} = [[B^+_x, A_z], [A_z, F B^+_x]]`. -/
def opmMatNPlus {R : Type*} [Ring R] (x z : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (opmBlockBPlus x) (opmBlockA z) (opmBlockA z)
      (opmBlockF R * opmBlockBPlus x))
/-- The `4 × 4` block matrix `N^-_{x, z} = [[B^-_x, A_z], [A_z, F B^-_x]]`. -/
def opmMatNMinus {R : Type*} [Ring R] (x z : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (opmBlockBMinus x) (opmBlockA z) (opmBlockA z)
      (opmBlockF R * opmBlockBMinus x))

theorem opmMatMPlus_def {R : Type*} [Ring R] (x z : R) :
    opmMatMPlus x z = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (opmBlockA x) (opmBlockBPlus z) (opmBlockBPlus z) (-opmBlockA x)) := by
  rfl
theorem opmMatMMinus_def {R : Type*} [Ring R] (x z : R) :
    opmMatMMinus x z = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (opmBlockA x) (opmBlockBMinus z) (opmBlockBMinus z) (-opmBlockA x)) := by
  rfl
theorem opmMatNPlus_def {R : Type*} [Ring R] (x z : R) :
    opmMatNPlus x z = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (opmBlockBPlus x) (opmBlockA z) (opmBlockA z)
        (opmBlockF R * opmBlockBPlus x)) := by
  rfl
theorem opmMatNMinus_def {R : Type*} [Ring R] (x z : R) :
    opmMatNMinus x z = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (opmBlockBMinus x) (opmBlockA z) (opmBlockA z)
        (opmBlockF R * opmBlockBMinus x)) := by
  rfl

/-- Explicit evaluation of `(finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4).symm`. -/
theorem finTwoTwo_symm_eq (i : Fin 4) :
    (finSumFinEquiv (m := 2) (n := 2)).symm i =
      match i with | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inr 0 | 3 => Sum.inr 1 := by
  fin_cases i <;> exact (finSumFinEquiv (m := 2) (n := 2)).symm_apply_eq.mpr (by decide)

/-- Explicit `4 × 4` entry formula for `opmMatMPlus`. -/
theorem opmMatMPlus_eq {R : Type*} [Ring R] (x z : R) :
    opmMatMPlus x z = Matrix.of ![![x, -x, z, 1 - z], ![-x, x, 1 - z, z],
      ![z, 1 - z, -x, x], ![1 - z, z, x, -x]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [opmMatMPlus, opmBlockA, opmBlockBPlus, finTwoTwo_symm_eq]

/-- Explicit `4 × 4` entry formula for `opmMatMMinus`. -/
theorem opmMatMMinus_eq {R : Type*} [Ring R] (x z : R) :
    opmMatMMinus x z = Matrix.of ![![x, -x, z, -1 - z], ![-x, x, -1 - z, z],
      ![z, -1 - z, -x, x], ![-1 - z, z, x, -x]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [opmMatMMinus, opmBlockA, opmBlockBMinus, finTwoTwo_symm_eq]

/-- Explicit `4 × 4` entry formula for `opmMatNPlus`. -/
theorem opmMatNPlus_eq {R : Type*} [Ring R] (x z : R) :
    opmMatNPlus x z = Matrix.of ![![x, 1 - x, z, -z], ![1 - x, x, -z, z],
      ![z, -z, 1 - x, x], ![-z, z, x, 1 - x]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [opmMatNPlus, opmBlockA, opmBlockBPlus, opmBlockF, finTwoTwo_symm_eq]

/-- Explicit `4 × 4` entry formula for `opmMatNMinus`. -/
theorem opmMatNMinus_eq {R : Type*} [Ring R] (x z : R) :
    opmMatNMinus x z = Matrix.of ![![x, -1 - x, z, -z], ![-1 - x, x, -z, z],
      ![z, -z, -1 - x, x], ![-z, z, x, -1 - x]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [opmMatNMinus, opmBlockA, opmBlockBMinus, opmBlockF, finTwoTwo_symm_eq]

end BlockMatricesFour

section OpmFourFamilies

variable (R : Type*) [CommRing R]

/-- Subfamily `𝒳_1 = {M^+_{x, z} : x^2 + z^2 - z = 0}`. -/
def opmFourX₁ : Set (Matrix (Fin 4) (Fin 4) R) :=
  {A | ∃ x z : R, x ^ 2 + z ^ 2 - z = 0 ∧ A = opmMatMPlus x z}
/-- Subfamily `𝒳_2 = {M^-_{x, z} : x^2 + z^2 + z = 0}`. -/
def opmFourX₂ : Set (Matrix (Fin 4) (Fin 4) R) :=
  {A | ∃ x z : R, x ^ 2 + z ^ 2 + z = 0 ∧ A = opmMatMMinus x z}
/-- Subfamily `𝒳_3 = {N^+_{x, z} : x^2 + z^2 - x = 0}`. -/
def opmFourX₃ : Set (Matrix (Fin 4) (Fin 4) R) :=
  {A | ∃ x z : R, x ^ 2 + z ^ 2 - x = 0 ∧ A = opmMatNPlus x z}
/-- Subfamily `𝒳_4 = {N^-_{x, z} : x^2 + z^2 + x = 0}`. -/
def opmFourX₄ : Set (Matrix (Fin 4) (Fin 4) R) :=
  {A | ∃ x z : R, x ^ 2 + z ^ 2 + x = 0 ∧ A = opmMatNMinus x z}

/-- Indexed family `j ↦ 𝒳_{j+1}` (`0, 1, 2, 3 ↦ 𝒳_1, 𝒳_2, 𝒳_3, 𝒳_4`). -/
def opmFourXSub : Fin 4 → Set (Matrix (Fin 4) (Fin 4) R)
  | 0 => opmFourX₁ R | 1 => opmFourX₂ R | 2 => opmFourX₃ R | 3 => opmFourX₄ R

/-- Subfamily `𝒴_1 = {P_{(23)} M^+_{x, y} P_{(23)} : x^2 + y^2 - y = 0}`. -/
def opmFourY₁ : Set (Matrix (Fin 4) (Fin 4) R) :=
  {A | ∃ x y : R, x ^ 2 + y ^ 2 - y = 0 ∧
    A = permFour23.permMatrix R * opmMatMPlus x y * permFour23.permMatrix R}
/-- Subfamily `𝒴_2 = {P_{(23)} M^-_{x, y} P_{(23)} : x^2 + y^2 + y = 0}`. -/
def opmFourY₂ : Set (Matrix (Fin 4) (Fin 4) R) :=
  {A | ∃ x y : R, x ^ 2 + y ^ 2 + y = 0 ∧
    A = permFour23.permMatrix R * opmMatMMinus x y * permFour23.permMatrix R}
/-- Subfamily `𝒴_3 = {P_{(23)} N^+_{x, y} P_{(23)} : x^2 + y^2 - x = 0}`. -/
def opmFourY₃ : Set (Matrix (Fin 4) (Fin 4) R) :=
  {A | ∃ x y : R, x ^ 2 + y ^ 2 - x = 0 ∧
    A = permFour23.permMatrix R * opmMatNPlus x y * permFour23.permMatrix R}
/-- Subfamily `𝒴_4 = {P_{(23)} N^-_{x, y} P_{(23)} : x^2 + y^2 + x = 0}`. -/
def opmFourY₄ : Set (Matrix (Fin 4) (Fin 4) R) :=
  {A | ∃ x y : R, x ^ 2 + y ^ 2 + x = 0 ∧
    A = permFour23.permMatrix R * opmMatNMinus x y * permFour23.permMatrix R}

/-- Indexed family `j ↦ 𝒴_{j+1}` (`0, 1, 2, 3 ↦ 𝒴_1, 𝒴_2, 𝒴_3, 𝒴_4`). -/
def opmFourYSub : Fin 4 → Set (Matrix (Fin 4) (Fin 4) R)
  | 0 => opmFourY₁ R | 1 => opmFourY₂ R | 2 => opmFourY₃ R | 3 => opmFourY₄ R

/-- Subfamily `𝒵_1 = {P_{(24)} M^+_{x, y} P_{(24)} : x^2 + y^2 - y = 0}`. -/
def opmFourZ₁ : Set (Matrix (Fin 4) (Fin 4) R) :=
  {A | ∃ x y : R, x ^ 2 + y ^ 2 - y = 0 ∧
    A = permFour24.permMatrix R * opmMatMPlus x y * permFour24.permMatrix R}
/-- Subfamily `𝒵_2 = {P_{(24)} M^-_{x, y} P_{(24)} : x^2 + y^2 + y = 0}`. -/
def opmFourZ₂ : Set (Matrix (Fin 4) (Fin 4) R) :=
  {A | ∃ x y : R, x ^ 2 + y ^ 2 + y = 0 ∧
    A = permFour24.permMatrix R * opmMatMMinus x y * permFour24.permMatrix R}
/-- Subfamily `𝒵_3 = {P_{(24)} N^+_{x, y} P_{(24)} : x^2 + y^2 - x = 0}`. -/
def opmFourZ₃ : Set (Matrix (Fin 4) (Fin 4) R) :=
  {A | ∃ x y : R, x ^ 2 + y ^ 2 - x = 0 ∧
    A = permFour24.permMatrix R * opmMatNPlus x y * permFour24.permMatrix R}
/-- Subfamily `𝒵_4 = {P_{(24)} N^-_{x, y} P_{(24)} : x^2 + y^2 + x = 0}`. -/
def opmFourZ₄ : Set (Matrix (Fin 4) (Fin 4) R) :=
  {A | ∃ x y : R, x ^ 2 + y ^ 2 + x = 0 ∧
    A = permFour24.permMatrix R * opmMatNMinus x y * permFour24.permMatrix R}

/-- Indexed family `j ↦ 𝒵_{j+1}` (`0, 1, 2, 3 ↦ 𝒵_1, 𝒵_2, 𝒵_3, 𝒵_4`). -/
def opmFourZSub : Fin 4 → Set (Matrix (Fin 4) (Fin 4) R)
  | 0 => opmFourZ₁ R | 1 => opmFourZ₂ R | 2 => opmFourZ₃ R | 3 => opmFourZ₄ R

/-- Full family `𝒳 = {P̄ M^±_{x, z}, P̄ N^±_{z, x} : x^2 + z^2 ∓ z = 0, P̄ ∈ 1 ⊕ 𝒫_3}`. -/
def opmFourX : Set (Matrix (Fin 4) (Fin 4) R) :=
  {A | ∃ P ∈ onePlusPermThree R, ∃ x z : R,
    (x ^ 2 + z ^ 2 - z = 0 ∧ (A = P * opmMatMPlus x z ∨ A = P * opmMatNPlus z x)) ∨
    (x ^ 2 + z ^ 2 + z = 0 ∧ (A = P * opmMatMMinus x z ∨ A = P * opmMatNMinus z x))}

/-- Full family
`𝒴 = {P̄ P_{(23)} M^±_{x, z} P_{(23)}, P̄ P_{(23)} N^±_{z, x} P_{(23)} : x^2 + z^2 ∓ z = 0}`. -/
def opmFourY : Set (Matrix (Fin 4) (Fin 4) R) :=
  {A | ∃ P ∈ onePlusPermThree R, ∃ x z : R,
    (x ^ 2 + z ^ 2 - z = 0 ∧
      (A = P * (permFour23.permMatrix R * opmMatMPlus x z * permFour23.permMatrix R) ∨
        A = P * (permFour23.permMatrix R * opmMatNPlus z x * permFour23.permMatrix R))) ∨
    (x ^ 2 + z ^ 2 + z = 0 ∧
      (A = P * (permFour23.permMatrix R * opmMatMMinus x z * permFour23.permMatrix R) ∨
        A = P * (permFour23.permMatrix R * opmMatNMinus z x * permFour23.permMatrix R)))}

/-- Full family
`𝒵 = {P̄ P_{(24)} M^±_{x, z} P_{(24)}, P̄ P_{(24)} N^±_{z, x} P_{(24)} : x^2 + z^2 ∓ z = 0}`. -/
def opmFourZ : Set (Matrix (Fin 4) (Fin 4) R) :=
  {A | ∃ P ∈ onePlusPermThree R, ∃ x z : R,
    (x ^ 2 + z ^ 2 - z = 0 ∧
      (A = P * (permFour24.permMatrix R * opmMatMPlus x z * permFour24.permMatrix R) ∨
        A = P * (permFour24.permMatrix R * opmMatNPlus z x * permFour24.permMatrix R))) ∨
    (x ^ 2 + z ^ 2 + z = 0 ∧
      (A = P * (permFour24.permMatrix R * opmMatMMinus x z * permFour24.permMatrix R) ∨
        A = P * (permFour24.permMatrix R * opmMatNMinus z x * permFour24.permMatrix R)))}

theorem opmFourX₁_def :
    opmFourX₁ R = {A | ∃ x z : R, x ^ 2 + z ^ 2 - z = 0 ∧ A = opmMatMPlus x z} := by rfl
theorem opmFourX₂_def :
    opmFourX₂ R = {A | ∃ x z : R, x ^ 2 + z ^ 2 + z = 0 ∧ A = opmMatMMinus x z} := by rfl
theorem opmFourX₃_def :
    opmFourX₃ R = {A | ∃ x z : R, x ^ 2 + z ^ 2 - x = 0 ∧ A = opmMatNPlus x z} := by rfl
theorem opmFourX₄_def :
    opmFourX₄ R = {A | ∃ x z : R, x ^ 2 + z ^ 2 + x = 0 ∧ A = opmMatNMinus x z} := by rfl

@[simp, grind =] theorem mem_opmFourX₁_iff {A : Matrix (Fin 4) (Fin 4) R} :
    A ∈ opmFourX₁ R ↔ ∃ x z : R, x ^ 2 + z ^ 2 - z = 0 ∧ A = opmMatMPlus x z := by rfl
@[simp, grind =] theorem mem_opmFourX₂_iff {A : Matrix (Fin 4) (Fin 4) R} :
    A ∈ opmFourX₂ R ↔ ∃ x z : R, x ^ 2 + z ^ 2 + z = 0 ∧ A = opmMatMMinus x z := by rfl
@[simp, grind =] theorem mem_opmFourX₃_iff {A : Matrix (Fin 4) (Fin 4) R} :
    A ∈ opmFourX₃ R ↔ ∃ x z : R, x ^ 2 + z ^ 2 - x = 0 ∧ A = opmMatNPlus x z := by rfl
@[simp, grind =] theorem mem_opmFourX₄_iff {A : Matrix (Fin 4) (Fin 4) R} :
    A ∈ opmFourX₄ R ↔ ∃ x z : R, x ^ 2 + z ^ 2 + x = 0 ∧ A = opmMatNMinus x z := by rfl

@[simp, grind =] theorem opmFourXSub_zero : opmFourXSub R 0 = opmFourX₁ R := by rfl
@[simp, grind =] theorem opmFourXSub_one : opmFourXSub R 1 = opmFourX₂ R := by rfl
@[simp, grind =] theorem opmFourXSub_two : opmFourXSub R 2 = opmFourX₃ R := by rfl
@[simp, grind =] theorem opmFourXSub_three : opmFourXSub R 3 = opmFourX₄ R := by rfl

theorem opmFourY₁_def :
    opmFourY₁ R = {A | ∃ x y : R, x ^ 2 + y ^ 2 - y = 0 ∧
      A = permFour23.permMatrix R * opmMatMPlus x y * permFour23.permMatrix R} := by rfl
theorem opmFourY₂_def :
    opmFourY₂ R = {A | ∃ x y : R, x ^ 2 + y ^ 2 + y = 0 ∧
      A = permFour23.permMatrix R * opmMatMMinus x y * permFour23.permMatrix R} := by rfl
theorem opmFourY₃_def :
    opmFourY₃ R = {A | ∃ x y : R, x ^ 2 + y ^ 2 - x = 0 ∧
      A = permFour23.permMatrix R * opmMatNPlus x y * permFour23.permMatrix R} := by rfl
theorem opmFourY₄_def :
    opmFourY₄ R = {A | ∃ x y : R, x ^ 2 + y ^ 2 + x = 0 ∧
      A = permFour23.permMatrix R * opmMatNMinus x y * permFour23.permMatrix R} := by rfl

@[simp, grind =] theorem mem_opmFourY₁_iff {A : Matrix (Fin 4) (Fin 4) R} :
    A ∈ opmFourY₁ R ↔ ∃ x y : R, x ^ 2 + y ^ 2 - y = 0 ∧
      A = permFour23.permMatrix R * opmMatMPlus x y * permFour23.permMatrix R := by rfl
@[simp, grind =] theorem mem_opmFourY₂_iff {A : Matrix (Fin 4) (Fin 4) R} :
    A ∈ opmFourY₂ R ↔ ∃ x y : R, x ^ 2 + y ^ 2 + y = 0 ∧
      A = permFour23.permMatrix R * opmMatMMinus x y * permFour23.permMatrix R := by rfl
@[simp, grind =] theorem mem_opmFourY₃_iff {A : Matrix (Fin 4) (Fin 4) R} :
    A ∈ opmFourY₃ R ↔ ∃ x y : R, x ^ 2 + y ^ 2 - x = 0 ∧
      A = permFour23.permMatrix R * opmMatNPlus x y * permFour23.permMatrix R := by rfl
@[simp, grind =] theorem mem_opmFourY₄_iff {A : Matrix (Fin 4) (Fin 4) R} :
    A ∈ opmFourY₄ R ↔ ∃ x y : R, x ^ 2 + y ^ 2 + x = 0 ∧
      A = permFour23.permMatrix R * opmMatNMinus x y * permFour23.permMatrix R := by rfl

@[simp, grind =] theorem opmFourYSub_zero : opmFourYSub R 0 = opmFourY₁ R := by rfl
@[simp, grind =] theorem opmFourYSub_one : opmFourYSub R 1 = opmFourY₂ R := by rfl
@[simp, grind =] theorem opmFourYSub_two : opmFourYSub R 2 = opmFourY₃ R := by rfl
@[simp, grind =] theorem opmFourYSub_three : opmFourYSub R 3 = opmFourY₄ R := by rfl

theorem opmFourZ₁_def :
    opmFourZ₁ R = {A | ∃ x y : R, x ^ 2 + y ^ 2 - y = 0 ∧
      A = permFour24.permMatrix R * opmMatMPlus x y * permFour24.permMatrix R} := by rfl
theorem opmFourZ₂_def :
    opmFourZ₂ R = {A | ∃ x y : R, x ^ 2 + y ^ 2 + y = 0 ∧
      A = permFour24.permMatrix R * opmMatMMinus x y * permFour24.permMatrix R} := by rfl
theorem opmFourZ₃_def :
    opmFourZ₃ R = {A | ∃ x y : R, x ^ 2 + y ^ 2 - x = 0 ∧
      A = permFour24.permMatrix R * opmMatNPlus x y * permFour24.permMatrix R} := by rfl
theorem opmFourZ₄_def :
    opmFourZ₄ R = {A | ∃ x y : R, x ^ 2 + y ^ 2 + x = 0 ∧
      A = permFour24.permMatrix R * opmMatNMinus x y * permFour24.permMatrix R} := by rfl

@[simp, grind =] theorem mem_opmFourZ₁_iff {A : Matrix (Fin 4) (Fin 4) R} :
    A ∈ opmFourZ₁ R ↔ ∃ x y : R, x ^ 2 + y ^ 2 - y = 0 ∧
      A = permFour24.permMatrix R * opmMatMPlus x y * permFour24.permMatrix R := by rfl
@[simp, grind =] theorem mem_opmFourZ₂_iff {A : Matrix (Fin 4) (Fin 4) R} :
    A ∈ opmFourZ₂ R ↔ ∃ x y : R, x ^ 2 + y ^ 2 + y = 0 ∧
      A = permFour24.permMatrix R * opmMatMMinus x y * permFour24.permMatrix R := by rfl
@[simp, grind =] theorem mem_opmFourZ₃_iff {A : Matrix (Fin 4) (Fin 4) R} :
    A ∈ opmFourZ₃ R ↔ ∃ x y : R, x ^ 2 + y ^ 2 - x = 0 ∧
      A = permFour24.permMatrix R * opmMatNPlus x y * permFour24.permMatrix R := by rfl
@[simp, grind =] theorem mem_opmFourZ₄_iff {A : Matrix (Fin 4) (Fin 4) R} :
    A ∈ opmFourZ₄ R ↔ ∃ x y : R, x ^ 2 + y ^ 2 + x = 0 ∧
      A = permFour24.permMatrix R * opmMatNMinus x y * permFour24.permMatrix R := by rfl

@[simp, grind =] theorem opmFourZSub_zero : opmFourZSub R 0 = opmFourZ₁ R := by rfl
@[simp, grind =] theorem opmFourZSub_one : opmFourZSub R 1 = opmFourZ₂ R := by rfl
@[simp, grind =] theorem opmFourZSub_two : opmFourZSub R 2 = opmFourZ₃ R := by rfl
@[simp, grind =] theorem opmFourZSub_three : opmFourZSub R 3 = opmFourZ₄ R := by rfl

theorem opmFourX_def :
    opmFourX R = {A | ∃ P ∈ onePlusPermThree R, ∃ x z : R,
      (x ^ 2 + z ^ 2 - z = 0 ∧ (A = P * opmMatMPlus x z ∨ A = P * opmMatNPlus z x)) ∨
      (x ^ 2 + z ^ 2 + z = 0 ∧ (A = P * opmMatMMinus x z ∨ A = P * opmMatNMinus z x))} := by rfl

theorem opmFourY_def :
    opmFourY R = {A | ∃ P ∈ onePlusPermThree R, ∃ x z : R,
      (x ^ 2 + z ^ 2 - z = 0 ∧
        (A = P * (permFour23.permMatrix R * opmMatMPlus x z * permFour23.permMatrix R) ∨
          A = P * (permFour23.permMatrix R * opmMatNPlus z x * permFour23.permMatrix R))) ∨
      (x ^ 2 + z ^ 2 + z = 0 ∧
        (A = P * (permFour23.permMatrix R * opmMatMMinus x z * permFour23.permMatrix R) ∨
          A = P * (permFour23.permMatrix R * opmMatNMinus z x * permFour23.permMatrix R)))} := by
  rfl

theorem opmFourZ_def :
    opmFourZ R = {A | ∃ P ∈ onePlusPermThree R, ∃ x z : R,
      (x ^ 2 + z ^ 2 - z = 0 ∧
        (A = P * (permFour24.permMatrix R * opmMatMPlus x z * permFour24.permMatrix R) ∨
          A = P * (permFour24.permMatrix R * opmMatNPlus z x * permFour24.permMatrix R))) ∨
      (x ^ 2 + z ^ 2 + z = 0 ∧
        (A = P * (permFour24.permMatrix R * opmMatMMinus x z * permFour24.permMatrix R) ∨
          A = P * (permFour24.permMatrix R * opmMatNMinus z x * permFour24.permMatrix R)))} := by
  rfl

@[simp, grind =] theorem mem_opmFourX_iff {A : Matrix (Fin 4) (Fin 4) R} :
    A ∈ opmFourX R ↔ ∃ P ∈ onePlusPermThree R, ∃ x z : R,
      (x ^ 2 + z ^ 2 - z = 0 ∧ (A = P * opmMatMPlus x z ∨ A = P * opmMatNPlus z x)) ∨
      (x ^ 2 + z ^ 2 + z = 0 ∧ (A = P * opmMatMMinus x z ∨ A = P * opmMatNMinus z x)) := by rfl

@[simp, grind =] theorem mem_opmFourY_iff {A : Matrix (Fin 4) (Fin 4) R} :
    A ∈ opmFourY R ↔ ∃ P ∈ onePlusPermThree R, ∃ x z : R,
      (x ^ 2 + z ^ 2 - z = 0 ∧
        (A = P * (permFour23.permMatrix R * opmMatMPlus x z * permFour23.permMatrix R) ∨
          A = P * (permFour23.permMatrix R * opmMatNPlus z x * permFour23.permMatrix R))) ∨
      (x ^ 2 + z ^ 2 + z = 0 ∧
        (A = P * (permFour23.permMatrix R * opmMatMMinus x z * permFour23.permMatrix R) ∨
          A = P * (permFour23.permMatrix R * opmMatNMinus z x * permFour23.permMatrix R))) := by
  rfl

@[simp, grind =] theorem mem_opmFourZ_iff {A : Matrix (Fin 4) (Fin 4) R} :
    A ∈ opmFourZ R ↔ ∃ P ∈ onePlusPermThree R, ∃ x z : R,
      (x ^ 2 + z ^ 2 - z = 0 ∧
        (A = P * (permFour24.permMatrix R * opmMatMPlus x z * permFour24.permMatrix R) ∨
          A = P * (permFour24.permMatrix R * opmMatNPlus z x * permFour24.permMatrix R))) ∨
      (x ^ 2 + z ^ 2 + z = 0 ∧
        (A = P * (permFour24.permMatrix R * opmMatMMinus x z * permFour24.permMatrix R) ∨
          A = P * (permFour24.permMatrix R * opmMatNMinus z x * permFour24.permMatrix R))) := by
  rfl

private lemma conj_sub_decomp (C : Matrix (Fin 4) (Fin 4) R) (A : Matrix (Fin 4) (Fin 4) R) :
    (∃ P ∈ onePlusPermThree R, ∃ x z : R,
      (x ^ 2 + z ^ 2 - z = 0 ∧ (A = P * (C * opmMatMPlus x z * C) ∨
        A = P * (C * opmMatNPlus z x * C))) ∨
      (x ^ 2 + z ^ 2 + z = 0 ∧ (A = P * (C * opmMatMMinus x z * C) ∨
        A = P * (C * opmMatNMinus z x * C)))) ↔
    ∃ P ∈ onePlusPermThree R, ∃ j : Fin 4, ∃ B ∈ opmFourXSub R j, A = P * (C * B * C) := by
  constructor
  · rintro ⟨P, hP, x, z, ⟨heq, rfl | rfl⟩ | ⟨heq, rfl | rfl⟩⟩
    · exact ⟨P, hP, 0, _, mem_opmFourX₁_iff R |>.mpr ⟨x, z, heq, rfl⟩, rfl⟩
    · exact ⟨P, hP, 2, _, mem_opmFourX₃_iff R |>.mpr ⟨z, x, by linear_combination heq, rfl⟩, rfl⟩
    · exact ⟨P, hP, 1, _, mem_opmFourX₂_iff R |>.mpr ⟨x, z, heq, rfl⟩, rfl⟩
    · exact ⟨P, hP, 3, _, mem_opmFourX₄_iff R |>.mpr ⟨z, x, by linear_combination heq, rfl⟩, rfl⟩
  · rintro ⟨P, hP, j, B, hB, rfl⟩
    fin_cases j
    · obtain ⟨x, z, heq, rfl⟩ := (mem_opmFourX₁_iff R).mp hB
      exact ⟨P, hP, x, z, Or.inl ⟨heq, Or.inl rfl⟩⟩
    · obtain ⟨x, z, heq, rfl⟩ := (mem_opmFourX₂_iff R).mp hB
      exact ⟨P, hP, x, z, Or.inr ⟨heq, Or.inl rfl⟩⟩
    · obtain ⟨x, z, heq, rfl⟩ := (mem_opmFourX₃_iff R).mp hB
      exact ⟨P, hP, z, x, Or.inl ⟨by linear_combination heq, Or.inr rfl⟩⟩
    · obtain ⟨x, z, heq, rfl⟩ := (mem_opmFourX₄_iff R).mp hB
      exact ⟨P, hP, z, x, Or.inr ⟨by linear_combination heq, Or.inr rfl⟩⟩

/-- Decomposition of `𝒳` into `(1 ⊕ 𝒫_3)`-translates of the four subfamilies `𝒳_1, …, 𝒳_4`. -/
theorem opmFourX_eq_onePlusPermThree_mul_opmFourXSub :
    opmFourX R =
      {A | ∃ P ∈ onePlusPermThree R, ∃ j : Fin 4, ∃ B ∈ opmFourXSub R j, A = P * B} := by
  ext A
  simpa using conj_sub_decomp R 1 A

/-- Decomposition of `𝒴` into `(1 ⊕ 𝒫_3)`-translates of the four subfamilies `𝒴_1, …, 𝒴_4`. -/
theorem opmFourY_eq_onePlusPermThree_mul_opmFourYSub :
    opmFourY R =
      {A | ∃ P ∈ onePlusPermThree R, ∃ j : Fin 4, ∃ B ∈ opmFourYSub R j, A = P * B} := by
  ext A
  rw [mem_opmFourY_iff, conj_sub_decomp R (permFour23.permMatrix R) A]
  refine ⟨fun ⟨P, hP, j, B, hB, hA⟩ ↦ ?_, fun ⟨P, hP, j, B, hB, hA⟩ ↦ ?_⟩
  · fin_cases j
    · obtain ⟨x, z, heq, rfl⟩ := (mem_opmFourX₁_iff R).mp hB
      exact ⟨P, hP, 0, _, (mem_opmFourY₁_iff R).mpr ⟨x, z, heq, rfl⟩, hA⟩
    · obtain ⟨x, z, heq, rfl⟩ := (mem_opmFourX₂_iff R).mp hB
      exact ⟨P, hP, 1, _, (mem_opmFourY₂_iff R).mpr ⟨x, z, heq, rfl⟩, hA⟩
    · obtain ⟨x, z, heq, rfl⟩ := (mem_opmFourX₃_iff R).mp hB
      exact ⟨P, hP, 2, _, (mem_opmFourY₃_iff R).mpr ⟨x, z, heq, rfl⟩, hA⟩
    · obtain ⟨x, z, heq, rfl⟩ := (mem_opmFourX₄_iff R).mp hB
      exact ⟨P, hP, 3, _, (mem_opmFourY₄_iff R).mpr ⟨x, z, heq, rfl⟩, hA⟩
  · fin_cases j
    · obtain ⟨x, z, heq, rfl⟩ := (mem_opmFourY₁_iff R).mp hB
      exact ⟨P, hP, 0, _, (mem_opmFourX₁_iff R).mpr ⟨x, z, heq, rfl⟩, hA⟩
    · obtain ⟨x, z, heq, rfl⟩ := (mem_opmFourY₂_iff R).mp hB
      exact ⟨P, hP, 1, _, (mem_opmFourX₂_iff R).mpr ⟨x, z, heq, rfl⟩, hA⟩
    · obtain ⟨x, z, heq, rfl⟩ := (mem_opmFourY₃_iff R).mp hB
      exact ⟨P, hP, 2, _, (mem_opmFourX₃_iff R).mpr ⟨x, z, heq, rfl⟩, hA⟩
    · obtain ⟨x, z, heq, rfl⟩ := (mem_opmFourY₄_iff R).mp hB
      exact ⟨P, hP, 3, _, (mem_opmFourX₄_iff R).mpr ⟨x, z, heq, rfl⟩, hA⟩

/-- Decomposition of `𝒵` into `(1 ⊕ 𝒫_3)`-translates of the four subfamilies `𝒵_1, …, 𝒵_4`. -/
theorem opmFourZ_eq_onePlusPermThree_mul_opmFourZSub :
    opmFourZ R =
      {A | ∃ P ∈ onePlusPermThree R, ∃ j : Fin 4, ∃ B ∈ opmFourZSub R j, A = P * B} := by
  ext A
  rw [mem_opmFourZ_iff, conj_sub_decomp R (permFour24.permMatrix R) A]
  refine ⟨fun ⟨P, hP, j, B, hB, hA⟩ ↦ ?_, fun ⟨P, hP, j, B, hB, hA⟩ ↦ ?_⟩
  · fin_cases j
    · obtain ⟨x, z, heq, rfl⟩ := (mem_opmFourX₁_iff R).mp hB
      exact ⟨P, hP, 0, _, (mem_opmFourZ₁_iff R).mpr ⟨x, z, heq, rfl⟩, hA⟩
    · obtain ⟨x, z, heq, rfl⟩ := (mem_opmFourX₂_iff R).mp hB
      exact ⟨P, hP, 1, _, (mem_opmFourZ₂_iff R).mpr ⟨x, z, heq, rfl⟩, hA⟩
    · obtain ⟨x, z, heq, rfl⟩ := (mem_opmFourX₃_iff R).mp hB
      exact ⟨P, hP, 2, _, (mem_opmFourZ₃_iff R).mpr ⟨x, z, heq, rfl⟩, hA⟩
    · obtain ⟨x, z, heq, rfl⟩ := (mem_opmFourX₄_iff R).mp hB
      exact ⟨P, hP, 3, _, (mem_opmFourZ₄_iff R).mpr ⟨x, z, heq, rfl⟩, hA⟩
  · fin_cases j
    · obtain ⟨x, z, heq, rfl⟩ := (mem_opmFourZ₁_iff R).mp hB
      exact ⟨P, hP, 0, _, (mem_opmFourX₁_iff R).mpr ⟨x, z, heq, rfl⟩, hA⟩
    · obtain ⟨x, z, heq, rfl⟩ := (mem_opmFourZ₂_iff R).mp hB
      exact ⟨P, hP, 1, _, (mem_opmFourX₂_iff R).mpr ⟨x, z, heq, rfl⟩, hA⟩
    · obtain ⟨x, z, heq, rfl⟩ := (mem_opmFourZ₃_iff R).mp hB
      exact ⟨P, hP, 2, _, (mem_opmFourX₃_iff R).mpr ⟨x, z, heq, rfl⟩, hA⟩
    · obtain ⟨x, z, heq, rfl⟩ := (mem_opmFourZ₄_iff R).mp hB
      exact ⟨P, hP, 3, _, (mem_opmFourX₄_iff R).mpr ⟨x, z, heq, rfl⟩, hA⟩

end OpmFourFamilies

section TrigFamilies

open Real

/-- One-parameter trigonometric family `(𝒳_1)_θ` over `θ ∈ [-π, π]`. -/
noncomputable def opmFourX₁Trig : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
  {A | ∃ θ ∈ Set.Icc (-Real.pi) Real.pi, A = Matrix.of
    ![![1 / 2 * sin θ, -(1 / 2 * sin θ), 1 / 2 * (1 + cos θ), 1 / 2 * (1 - cos θ)],
      ![-(1 / 2 * sin θ), 1 / 2 * sin θ, 1 / 2 * (1 - cos θ), 1 / 2 * (1 + cos θ)],
      ![1 / 2 * (1 + cos θ), 1 / 2 * (1 - cos θ), -(1 / 2 * sin θ), 1 / 2 * sin θ],
      ![1 / 2 * (1 - cos θ), 1 / 2 * (1 + cos θ), 1 / 2 * sin θ, -(1 / 2 * sin θ)]]}

/-- One-parameter trigonometric family `(𝒴_1)_θ` over `θ ∈ [-π, π]`. -/
noncomputable def opmFourY₁Trig : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
  {A | ∃ θ ∈ Set.Icc (-Real.pi) Real.pi, A = Matrix.of
    ![![1 / 2 * sin θ, 1 / 2 * (1 + cos θ), -(1 / 2 * sin θ), 1 / 2 * (1 - cos θ)],
      ![1 / 2 * (1 + cos θ), -(1 / 2 * sin θ), 1 / 2 * (1 - cos θ), 1 / 2 * sin θ],
      ![-(1 / 2 * sin θ), 1 / 2 * (1 - cos θ), 1 / 2 * sin θ, 1 / 2 * (1 + cos θ)],
      ![1 / 2 * (1 - cos θ), 1 / 2 * sin θ, 1 / 2 * (1 + cos θ), -(1 / 2 * sin θ)]]}

/-- One-parameter trigonometric family `(𝒵_1)_θ` over `θ ∈ [-π, π]`. -/
noncomputable def opmFourZ₁Trig : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
  {A | ∃ θ ∈ Set.Icc (-Real.pi) Real.pi, A = Matrix.of
    ![![1 / 2 * sin θ, 1 / 2 * (1 + cos θ), 1 / 2 * (1 - cos θ), -(1 / 2 * sin θ)],
      ![1 / 2 * (1 + cos θ), -(1 / 2 * sin θ), 1 / 2 * sin θ, 1 / 2 * (1 - cos θ)],
      ![1 / 2 * (1 - cos θ), 1 / 2 * sin θ, -(1 / 2 * sin θ), 1 / 2 * (1 + cos θ)],
      ![-(1 / 2 * sin θ), 1 / 2 * (1 - cos θ), 1 / 2 * (1 + cos θ), 1 / 2 * sin θ]]}

theorem opmFourX₁Trig_def :
    opmFourX₁Trig = {A | ∃ θ ∈ Set.Icc (-Real.pi) Real.pi, A = Matrix.of
      ![![1 / 2 * sin θ, -(1 / 2 * sin θ), 1 / 2 * (1 + cos θ), 1 / 2 * (1 - cos θ)],
        ![-(1 / 2 * sin θ), 1 / 2 * sin θ, 1 / 2 * (1 - cos θ), 1 / 2 * (1 + cos θ)],
        ![1 / 2 * (1 + cos θ), 1 / 2 * (1 - cos θ), -(1 / 2 * sin θ), 1 / 2 * sin θ],
        ![1 / 2 * (1 - cos θ), 1 / 2 * (1 + cos θ), 1 / 2 * sin θ, -(1 / 2 * sin θ)]]} := by rfl

theorem opmFourY₁Trig_def :
    opmFourY₁Trig = {A | ∃ θ ∈ Set.Icc (-Real.pi) Real.pi, A = Matrix.of
      ![![1 / 2 * sin θ, 1 / 2 * (1 + cos θ), -(1 / 2 * sin θ), 1 / 2 * (1 - cos θ)],
        ![1 / 2 * (1 + cos θ), -(1 / 2 * sin θ), 1 / 2 * (1 - cos θ), 1 / 2 * sin θ],
        ![-(1 / 2 * sin θ), 1 / 2 * (1 - cos θ), 1 / 2 * sin θ, 1 / 2 * (1 + cos θ)],
        ![1 / 2 * (1 - cos θ), 1 / 2 * sin θ, 1 / 2 * (1 + cos θ), -(1 / 2 * sin θ)]]} := by rfl

theorem opmFourZ₁Trig_def :
    opmFourZ₁Trig = {A | ∃ θ ∈ Set.Icc (-Real.pi) Real.pi, A = Matrix.of
      ![![1 / 2 * sin θ, 1 / 2 * (1 + cos θ), 1 / 2 * (1 - cos θ), -(1 / 2 * sin θ)],
        ![1 / 2 * (1 + cos θ), -(1 / 2 * sin θ), 1 / 2 * sin θ, 1 / 2 * (1 - cos θ)],
        ![1 / 2 * (1 - cos θ), 1 / 2 * sin θ, -(1 / 2 * sin θ), 1 / 2 * (1 + cos θ)],
        ![-(1 / 2 * sin θ), 1 / 2 * (1 - cos θ), 1 / 2 * (1 + cos θ), 1 / 2 * sin θ]]} := by rfl

@[simp, grind =] theorem mem_opmFourX₁Trig_iff {A : Matrix (Fin 4) (Fin 4) ℝ} :
    A ∈ opmFourX₁Trig ↔ ∃ θ ∈ Set.Icc (-Real.pi) Real.pi, A = Matrix.of
      ![![1 / 2 * sin θ, -(1 / 2 * sin θ), 1 / 2 * (1 + cos θ), 1 / 2 * (1 - cos θ)],
        ![-(1 / 2 * sin θ), 1 / 2 * sin θ, 1 / 2 * (1 - cos θ), 1 / 2 * (1 + cos θ)],
        ![1 / 2 * (1 + cos θ), 1 / 2 * (1 - cos θ), -(1 / 2 * sin θ), 1 / 2 * sin θ],
        ![1 / 2 * (1 - cos θ), 1 / 2 * (1 + cos θ), 1 / 2 * sin θ, -(1 / 2 * sin θ)]] := by rfl

@[simp, grind =] theorem mem_opmFourY₁Trig_iff {A : Matrix (Fin 4) (Fin 4) ℝ} :
    A ∈ opmFourY₁Trig ↔ ∃ θ ∈ Set.Icc (-Real.pi) Real.pi, A = Matrix.of
      ![![1 / 2 * sin θ, 1 / 2 * (1 + cos θ), -(1 / 2 * sin θ), 1 / 2 * (1 - cos θ)],
        ![1 / 2 * (1 + cos θ), -(1 / 2 * sin θ), 1 / 2 * (1 - cos θ), 1 / 2 * sin θ],
        ![-(1 / 2 * sin θ), 1 / 2 * (1 - cos θ), 1 / 2 * sin θ, 1 / 2 * (1 + cos θ)],
        ![1 / 2 * (1 - cos θ), 1 / 2 * sin θ, 1 / 2 * (1 + cos θ), -(1 / 2 * sin θ)]] := by rfl

@[simp, grind =] theorem mem_opmFourZ₁Trig_iff {A : Matrix (Fin 4) (Fin 4) ℝ} :
    A ∈ opmFourZ₁Trig ↔ ∃ θ ∈ Set.Icc (-Real.pi) Real.pi, A = Matrix.of
      ![![1 / 2 * sin θ, 1 / 2 * (1 + cos θ), 1 / 2 * (1 - cos θ), -(1 / 2 * sin θ)],
        ![1 / 2 * (1 + cos θ), -(1 / 2 * sin θ), 1 / 2 * sin θ, 1 / 2 * (1 - cos θ)],
        ![1 / 2 * (1 - cos θ), 1 / 2 * sin θ, -(1 / 2 * sin θ), 1 / 2 * (1 + cos θ)],
        ![-(1 / 2 * sin θ), 1 / 2 * (1 - cos θ), 1 / 2 * (1 + cos θ), 1 / 2 * sin θ]] := by rfl

end TrigFamilies

end Papers.arxiv_2303_06467
