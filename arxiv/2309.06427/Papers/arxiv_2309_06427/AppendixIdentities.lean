module

/- Source paper attribution (adapted work):
   Adapted from: Xueyi Bu and Brian Plancher, "Symmetric Stair Preconditioning of Linear Systems
   for Parallel Trajectory Optimization", arXiv:2309.06427 (2023-09-12),
   https://arxiv.org/abs/2309.06427. Copyright (c) 2023 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Papers.arxiv_2309_06427.Defs

/-!
# Explicit 3×3 and 6×6 Block-Matrix Stair Preconditioner Identities

Explicit block-by-block formulas for the 3×3 stair splittings, stair inverses, and symmetric
stair preconditioner, together with the 6×6 block sparsity formulas from the appendix.

## Main declarations

- **3×3 block matrices**: `Papers.«arxiv-2309.06427».threeByThree_symBlockTridiag`,
  `Papers.«arxiv-2309.06427».threeByThree_stairLeftMatrix`,
  `Papers.«arxiv-2309.06427».threeByThree_stairLeftSplit`,
  `Papers.«arxiv-2309.06427».threeByThree_stairRightMatrix`,
  `Papers.«arxiv-2309.06427».threeByThree_stairRightSplit`,
  `Papers.«arxiv-2309.06427».threeByThree_inv_stairLeftMatrix`,
  `Papers.«arxiv-2309.06427».threeByThree_inv_stairRightMatrix`,
  `Papers.«arxiv-2309.06427».threeByThree_symStairPrecondInv`,
  `Papers.«arxiv-2309.06427».threeByThree_symStairPrecondInv_eq_symBlockTridiag`.
- **6×6 block sparsity identities**: `Papers.«arxiv-2309.06427».sixBySix_stairLeftIter`,
  `Papers.«arxiv-2309.06427».sixBySix_stairRightIter`,
  `Papers.«arxiv-2309.06427».sixBySix_inv_stairLeftMatrix_sub_mul_stairLeftSplit`,
  `Papers.«arxiv-2309.06427».sixBySix_inv_blockDiagPart_mul_stairLeftSplit`,
  `Papers.«arxiv-2309.06427».sixBySix_inv_stairLeftMatrix_sub_mul_stairLeftMatrix`.

## Source correspondence

- `tex/4_stair.tex` (`\label{eq:schur3x3}`, `\label{eq:stair}`,
  `\label{eq:stair_inv}`).
- `tex/5_symstair.tex` (symmetric stair preconditioner 3×3
  block formula).
- `tex/6_results.tex` and
  `tex/8_appendix.tex` (`\label{eq:lz}`, `\label{eq:rz}`,
  `\label{eq:(l-d)p}`, `\label{eq:dpl}`).
-/

@[expose] public section

namespace Papers.arxiv_2309_06427

open scoped Matrix


/-! ### 1. General block-computation helpers -/

section Helpers
variable {n m : ℕ} {R : Type*}

private lemma block_inv_blockDiagPart_mul [CommRing R]
    {S M : Matrix (Fin n × Fin m) (Fin n × Fin m) R}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (i j : Fin n) :
    block ((blockDiagPart S)⁻¹ * M) i j = (block S i i)⁻¹ * block M i j := by
  rw [block_mul, Finset.sum_eq_single i]
  · rw [block_inv_blockDiagPart hD, ite_eq_left rfl]
  · intro k _ hki
    rw [block_inv_blockDiagPart hD, ite_eq_right hki.symm, Matrix.zero_mul]
  · simp

private lemma block_inv_blockDiagPart_mul_mul [CommRing R]
    {S M : Matrix (Fin n × Fin m) (Fin n × Fin m) R}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (i j : Fin n) :
    block ((blockDiagPart S)⁻¹ * M * (blockDiagPart S)⁻¹) i j =
      (block S i i)⁻¹ * block M i j * (block S j j)⁻¹ := by
  rw [block_mul, Finset.sum_eq_single j]
  · rw [block_inv_blockDiagPart_mul hD, block_inv_blockDiagPart hD, ite_eq_left rfl]
  · intro k _ hkj
    rw [block_inv_blockDiagPart hD, ite_eq_right hkj, Matrix.mul_zero]
  · simp

private lemma block_inv_diag_sub_mul_inv_diag [CommRing R]
    {S M : Matrix (Fin n × Fin m) (Fin n × Fin m) R}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hdiag : ∀ i : Fin n, block M i i = block S i i)
    (i j : Fin n) :
    block ((blockDiagPart S)⁻¹ * (2 • blockDiagPart S - M) * (blockDiagPart S)⁻¹) i j =
      if i = j then (block S i i)⁻¹ else -(block S i i)⁻¹ * block M i j * (block S j j)⁻¹ := by
  rw [block_inv_blockDiagPart_mul_mul hD, block_sub, block_smul, block_blockDiagPart]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, ite_eq_left rfl, hdiag i, two_smul, add_sub_cancel_right]
    rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hD i)), Matrix.one_mul]
  · rw [ite_eq_right hij, ite_eq_right hij, smul_zero, zero_sub, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.neg_mul, Matrix.neg_mul]

private lemma block_inv_stairLeftMatrix [CommRing R]
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (i j : Fin n) :
    block (stairLeftMatrix S)⁻¹ i j =
      if i = j then (block S i i)⁻¹
      else if Odd i.1 ∧ Int.natAbs ((i : ℤ) - j) = 1 then
        -(block S i i)⁻¹ * block S i j * (block S j j)⁻¹
      else 0 := by
  rw [inv_stairLeftMatrix hD, block_inv_diag_sub_mul_inv_diag hD (fun k ↦ by simp) i j]
  by_cases hij : i = j
  · simp [hij]
  · simp only [block_stairLeftMatrix, hij, false_or]
    split_ifs <;> simp

private lemma block_inv_stairRightMatrix [CommRing R]
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (i j : Fin n) :
    block (stairRightMatrix S)⁻¹ i j =
      if i = j then (block S i i)⁻¹
      else if Even i.1 ∧ Int.natAbs ((i : ℤ) - j) = 1 then
        -(block S i i)⁻¹ * block S i j * (block S j j)⁻¹
      else 0 := by
  rw [inv_stairRightMatrix hD, block_inv_diag_sub_mul_inv_diag hD (fun k ↦ by simp) i j]
  by_cases hij : i = j
  · simp [hij]
  · simp only [block_stairRightMatrix, hij, false_or]
    split_ifs <;> simp

private lemma block_inv_stairLeftMatrix_sub_inv_blockDiagPart [CommRing R]
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (i j : Fin n) :
    block ((stairLeftMatrix S)⁻¹ - (blockDiagPart S)⁻¹) i j =
      if i ≠ j ∧ Odd i.1 ∧ Int.natAbs ((i : ℤ) - j) = 1 then
        -(block S i i)⁻¹ * block S i j * (block S j j)⁻¹
      else 0 := by
  rw [block_sub, block_inv_stairLeftMatrix hD, block_inv_blockDiagPart hD]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij]

private lemma block_symStairPrecondInv [CommRing R]
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S) (i j : Fin n) :
    block (symStairPrecondInv S) i j =
      if i = j then (block S i i)⁻¹
      else if Int.natAbs ((i : ℤ) - j) = 1 then
        -(block S i i)⁻¹ * block S i j * (block S j j)⁻¹
      else 0 := by
  rw [symStairPrecondInv_eq hD hT, block_inv_diag_sub_mul_inv_diag hD (fun _ ↦ rfl) i j]
  by_cases hij : i = j
  · simp [hij]
  · by_cases hadj : Int.natAbs ((i : ℤ) - j) = 1
    · simp [hij, hadj]
    · have hgt : 1 < Int.natAbs ((i : ℤ) - j) := by
        have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
        omega
      simp [hij, hadj, hT i j hgt]

end Helpers

/-! ### 2. Explicit 3×3 block-matrix formulas -/

section ThreeByThree
variable {m : ℕ} {R : Type*}

/-- Block entries of the 3×3 symmetric block-tridiagonal matrix `symBlockTridiag D O`. -/
def threeByThreeSymBlockTridiagBlocks [Zero R]
    (D : Fin 3 → Matrix (Fin m) (Fin m) R) (O : Fin 2 → Matrix (Fin m) (Fin m) R)
    (i j : Fin 3) : Matrix (Fin m) (Fin m) R :=
  match i.1, j.1 with
  | 0, 0 => D 0
  | 0, 1 => O 0
  | 1, 0 => (O 0)ᵀ
  | 1, 1 => D 1
  | 1, 2 => O 1
  | 2, 1 => (O 1)ᵀ
  | 2, 2 => D 2
  | _, _ => 0

theorem threeByThreeSymBlockTridiagBlocks_def [Zero R]
    (D : Fin 3 → Matrix (Fin m) (Fin m) R) (O : Fin 2 → Matrix (Fin m) (Fin m) R) :
    threeByThreeSymBlockTridiagBlocks D O = fun i j ↦
      match i.1, j.1 with
      | 0, 0 => D 0
      | 0, 1 => O 0
      | 1, 0 => (O 0)ᵀ
      | 1, 1 => D 1
      | 1, 2 => O 1
      | 2, 1 => (O 1)ᵀ
      | 2, 2 => D 2
      | _, _ => 0 := rfl

@[simp, grind =] theorem threeByThreeSymBlockTridiagBlocks_apply [Zero R]
    (D : Fin 3 → Matrix (Fin m) (Fin m) R) (O : Fin 2 → Matrix (Fin m) (Fin m) R)
    (i j : Fin 3) :
    threeByThreeSymBlockTridiagBlocks D O i j =
      match i.1, j.1 with
      | 0, 0 => D 0
      | 0, 1 => O 0
      | 1, 0 => (O 0)ᵀ
      | 1, 1 => D 1
      | 1, 2 => O 1
      | 2, 1 => (O 1)ᵀ
      | 2, 2 => D 2
      | _, _ => 0 := rfl

/-- Explicit 3×3 block-matrix form of `symBlockTridiag D O`. -/
theorem threeByThree_symBlockTridiag [Zero R]
    (D : Fin 3 → Matrix (Fin m) (Fin m) R) (O : Fin 2 → Matrix (Fin m) (Fin m) R) :
    symBlockTridiag D O = blockMatrix (threeByThreeSymBlockTridiagBlocks D O) := by
  refine block_ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [block_symBlockTridiag, threeByThreeSymBlockTridiagBlocks_apply]

/-- Block entries of the 3×3 left stair matrix `\Psi_l`. -/
def threeByThreeStairLeftBlocks [Zero R]
    (D : Fin 3 → Matrix (Fin m) (Fin m) R) (O : Fin 2 → Matrix (Fin m) (Fin m) R)
    (i j : Fin 3) : Matrix (Fin m) (Fin m) R :=
  match i.1, j.1 with
  | 0, 0 => D 0
  | 1, 0 => (O 0)ᵀ
  | 1, 1 => D 1
  | 1, 2 => O 1
  | 2, 2 => D 2
  | _, _ => 0

theorem threeByThreeStairLeftBlocks_def [Zero R]
    (D : Fin 3 → Matrix (Fin m) (Fin m) R) (O : Fin 2 → Matrix (Fin m) (Fin m) R) :
    threeByThreeStairLeftBlocks D O = fun i j ↦
      match i.1, j.1 with
      | 0, 0 => D 0
      | 1, 0 => (O 0)ᵀ
      | 1, 1 => D 1
      | 1, 2 => O 1
      | 2, 2 => D 2
      | _, _ => 0 := rfl

@[simp, grind =] theorem threeByThreeStairLeftBlocks_apply [Zero R]
    (D : Fin 3 → Matrix (Fin m) (Fin m) R) (O : Fin 2 → Matrix (Fin m) (Fin m) R)
    (i j : Fin 3) :
    threeByThreeStairLeftBlocks D O i j =
      match i.1, j.1 with
      | 0, 0 => D 0
      | 1, 0 => (O 0)ᵀ
      | 1, 1 => D 1
      | 1, 2 => O 1
      | 2, 2 => D 2
      | _, _ => 0 := rfl

/-- Explicit 3×3 block-matrix formula for `\Psi_l` on `symBlockTridiag D O`. -/
theorem threeByThree_stairLeftMatrix [Zero R]
    (D : Fin 3 → Matrix (Fin m) (Fin m) R) (O : Fin 2 → Matrix (Fin m) (Fin m) R) :
    stairLeftMatrix (symBlockTridiag D O) = blockMatrix (threeByThreeStairLeftBlocks D O) := by
  refine block_ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp +decide [block_symBlockTridiag, threeByThreeStairLeftBlocks_apply]

/-- Block entries of the 3×3 left stair splitting remainder `P_l`. -/
def threeByThreeStairLeftSplitBlocks [Zero R] [Neg R]
    (O : Fin 2 → Matrix (Fin m) (Fin m) R) (i j : Fin 3) : Matrix (Fin m) (Fin m) R :=
  match i.1, j.1 with
  | 0, 1 => -O 0
  | 2, 1 => -(O 1)ᵀ
  | _, _ => 0

theorem threeByThreeStairLeftSplitBlocks_def [Zero R] [Neg R]
    (O : Fin 2 → Matrix (Fin m) (Fin m) R) :
    threeByThreeStairLeftSplitBlocks O = fun i j ↦
      match i.1, j.1 with
      | 0, 1 => -O 0
      | 2, 1 => -(O 1)ᵀ
      | _, _ => 0 := rfl

@[simp, grind =] theorem threeByThreeStairLeftSplitBlocks_apply [Zero R] [Neg R]
    (O : Fin 2 → Matrix (Fin m) (Fin m) R) (i j : Fin 3) :
    threeByThreeStairLeftSplitBlocks O i j =
      match i.1, j.1 with
      | 0, 1 => -O 0
      | 2, 1 => -(O 1)ᵀ
      | _, _ => 0 := rfl

/-- Explicit 3×3 block-matrix formula for `P_l = \Psi_l - S` on `symBlockTridiag D O`. -/
theorem threeByThree_stairLeftSplit [AddGroup R]
    (D : Fin 3 → Matrix (Fin m) (Fin m) R) (O : Fin 2 → Matrix (Fin m) (Fin m) R) :
    stairLeftSplit (symBlockTridiag D O) = blockMatrix (threeByThreeStairLeftSplitBlocks O) := by
  refine block_ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp +decide [block_symBlockTridiag, threeByThreeStairLeftSplitBlocks_apply]

/-- Block entries of the 3×3 right stair matrix `\Psi_r`. -/
def threeByThreeStairRightBlocks [Zero R]
    (D : Fin 3 → Matrix (Fin m) (Fin m) R) (O : Fin 2 → Matrix (Fin m) (Fin m) R)
    (i j : Fin 3) : Matrix (Fin m) (Fin m) R :=
  match i.1, j.1 with
  | 0, 0 => D 0
  | 0, 1 => O 0
  | 1, 1 => D 1
  | 2, 1 => (O 1)ᵀ
  | 2, 2 => D 2
  | _, _ => 0

theorem threeByThreeStairRightBlocks_def [Zero R]
    (D : Fin 3 → Matrix (Fin m) (Fin m) R) (O : Fin 2 → Matrix (Fin m) (Fin m) R) :
    threeByThreeStairRightBlocks D O = fun i j ↦
      match i.1, j.1 with
      | 0, 0 => D 0
      | 0, 1 => O 0
      | 1, 1 => D 1
      | 2, 1 => (O 1)ᵀ
      | 2, 2 => D 2
      | _, _ => 0 := rfl

@[simp, grind =] theorem threeByThreeStairRightBlocks_apply [Zero R]
    (D : Fin 3 → Matrix (Fin m) (Fin m) R) (O : Fin 2 → Matrix (Fin m) (Fin m) R)
    (i j : Fin 3) :
    threeByThreeStairRightBlocks D O i j =
      match i.1, j.1 with
      | 0, 0 => D 0
      | 0, 1 => O 0
      | 1, 1 => D 1
      | 2, 1 => (O 1)ᵀ
      | 2, 2 => D 2
      | _, _ => 0 := rfl

/-- Explicit 3×3 block-matrix formula for `\Psi_r` on `symBlockTridiag D O`. -/
theorem threeByThree_stairRightMatrix [Zero R]
    (D : Fin 3 → Matrix (Fin m) (Fin m) R) (O : Fin 2 → Matrix (Fin m) (Fin m) R) :
    stairRightMatrix (symBlockTridiag D O) = blockMatrix (threeByThreeStairRightBlocks D O) := by
  refine block_ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp +decide [block_symBlockTridiag, threeByThreeStairRightBlocks_apply]

/-- Block entries of the 3×3 right stair splitting remainder `P_r`. -/
def threeByThreeStairRightSplitBlocks [Zero R] [Neg R]
    (O : Fin 2 → Matrix (Fin m) (Fin m) R) (i j : Fin 3) : Matrix (Fin m) (Fin m) R :=
  match i.1, j.1 with
  | 1, 0 => -(O 0)ᵀ
  | 1, 2 => -O 1
  | _, _ => 0

theorem threeByThreeStairRightSplitBlocks_def [Zero R] [Neg R]
    (O : Fin 2 → Matrix (Fin m) (Fin m) R) :
    threeByThreeStairRightSplitBlocks O = fun i j ↦
      match i.1, j.1 with
      | 1, 0 => -(O 0)ᵀ
      | 1, 2 => -O 1
      | _, _ => 0 := rfl

@[simp, grind =] theorem threeByThreeStairRightSplitBlocks_apply [Zero R] [Neg R]
    (O : Fin 2 → Matrix (Fin m) (Fin m) R) (i j : Fin 3) :
    threeByThreeStairRightSplitBlocks O i j =
      match i.1, j.1 with
      | 1, 0 => -(O 0)ᵀ
      | 1, 2 => -O 1
      | _, _ => 0 := rfl

/-- Explicit 3×3 block-matrix formula for `P_r = \Psi_r - S` on `symBlockTridiag D O`. -/
theorem threeByThree_stairRightSplit [AddGroup R]
    (D : Fin 3 → Matrix (Fin m) (Fin m) R) (O : Fin 2 → Matrix (Fin m) (Fin m) R) :
    stairRightSplit (symBlockTridiag D O) = blockMatrix (threeByThreeStairRightSplitBlocks O) := by
  refine block_ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp +decide [block_symBlockTridiag, threeByThreeStairRightSplitBlocks_apply]

/-- Block entries of the 3×3 left stair inverse `\Psi_l⁻¹`. -/
noncomputable def threeByThreeInvStairLeftBlocks [CommRing R]
    (D : Fin 3 → Matrix (Fin m) (Fin m) R) (O : Fin 2 → Matrix (Fin m) (Fin m) R)
    (i j : Fin 3) : Matrix (Fin m) (Fin m) R :=
  match i.1, j.1 with
  | 0, 0 => (D 0)⁻¹
  | 1, 0 => -(D 1)⁻¹ * (O 0)ᵀ * (D 0)⁻¹
  | 1, 1 => (D 1)⁻¹
  | 1, 2 => -(D 1)⁻¹ * O 1 * (D 2)⁻¹
  | 2, 2 => (D 2)⁻¹
  | _, _ => 0

theorem threeByThreeInvStairLeftBlocks_def [CommRing R]
    (D : Fin 3 → Matrix (Fin m) (Fin m) R) (O : Fin 2 → Matrix (Fin m) (Fin m) R) :
    threeByThreeInvStairLeftBlocks D O = fun i j ↦
      match i.1, j.1 with
      | 0, 0 => (D 0)⁻¹
      | 1, 0 => -(D 1)⁻¹ * (O 0)ᵀ * (D 0)⁻¹
      | 1, 1 => (D 1)⁻¹
      | 1, 2 => -(D 1)⁻¹ * O 1 * (D 2)⁻¹
      | 2, 2 => (D 2)⁻¹
      | _, _ => 0 := rfl

@[simp, grind =] theorem threeByThreeInvStairLeftBlocks_apply [CommRing R]
    (D : Fin 3 → Matrix (Fin m) (Fin m) R) (O : Fin 2 → Matrix (Fin m) (Fin m) R)
    (i j : Fin 3) :
    threeByThreeInvStairLeftBlocks D O i j =
      match i.1, j.1 with
      | 0, 0 => (D 0)⁻¹
      | 1, 0 => -(D 1)⁻¹ * (O 0)ᵀ * (D 0)⁻¹
      | 1, 1 => (D 1)⁻¹
      | 1, 2 => -(D 1)⁻¹ * O 1 * (D 2)⁻¹
      | 2, 2 => (D 2)⁻¹
      | _, _ => 0 := rfl

/-- Explicit 3×3 block-matrix formula for `\Psi_l⁻¹` when diagonal blocks are units. -/
theorem threeByThree_inv_stairLeftMatrix [CommRing R]
    {D : Fin 3 → Matrix (Fin m) (Fin m) R} (O : Fin 2 → Matrix (Fin m) (Fin m) R)
    (hD : ∀ i : Fin 3, IsUnit (D i)) :
    (stairLeftMatrix (symBlockTridiag D O))⁻¹ =
      blockMatrix (threeByThreeInvStairLeftBlocks D O) := by
  refine block_ext fun i j ↦ ?_
  have hD' : ∀ k : Fin 3, IsUnit (block (symBlockTridiag D O) k k) := fun k ↦ by
    simpa using hD k
  rw [block_inv_stairLeftMatrix hD']
  fin_cases i <;> fin_cases j <;>
    simp +decide [block_symBlockTridiag, threeByThreeInvStairLeftBlocks_apply]

/-- Block entries of the 3×3 right stair inverse `\Psi_r⁻¹`. -/
noncomputable def threeByThreeInvStairRightBlocks [CommRing R]
    (D : Fin 3 → Matrix (Fin m) (Fin m) R) (O : Fin 2 → Matrix (Fin m) (Fin m) R)
    (i j : Fin 3) : Matrix (Fin m) (Fin m) R :=
  match i.1, j.1 with
  | 0, 0 => (D 0)⁻¹
  | 0, 1 => -(D 0)⁻¹ * O 0 * (D 1)⁻¹
  | 1, 1 => (D 1)⁻¹
  | 2, 1 => -(D 2)⁻¹ * (O 1)ᵀ * (D 1)⁻¹
  | 2, 2 => (D 2)⁻¹
  | _, _ => 0

theorem threeByThreeInvStairRightBlocks_def [CommRing R]
    (D : Fin 3 → Matrix (Fin m) (Fin m) R) (O : Fin 2 → Matrix (Fin m) (Fin m) R) :
    threeByThreeInvStairRightBlocks D O = fun i j ↦
      match i.1, j.1 with
      | 0, 0 => (D 0)⁻¹
      | 0, 1 => -(D 0)⁻¹ * O 0 * (D 1)⁻¹
      | 1, 1 => (D 1)⁻¹
      | 2, 1 => -(D 2)⁻¹ * (O 1)ᵀ * (D 1)⁻¹
      | 2, 2 => (D 2)⁻¹
      | _, _ => 0 := rfl

@[simp, grind =] theorem threeByThreeInvStairRightBlocks_apply [CommRing R]
    (D : Fin 3 → Matrix (Fin m) (Fin m) R) (O : Fin 2 → Matrix (Fin m) (Fin m) R)
    (i j : Fin 3) :
    threeByThreeInvStairRightBlocks D O i j =
      match i.1, j.1 with
      | 0, 0 => (D 0)⁻¹
      | 0, 1 => -(D 0)⁻¹ * O 0 * (D 1)⁻¹
      | 1, 1 => (D 1)⁻¹
      | 2, 1 => -(D 2)⁻¹ * (O 1)ᵀ * (D 1)⁻¹
      | 2, 2 => (D 2)⁻¹
      | _, _ => 0 := rfl

/-- Explicit 3×3 block-matrix formula for `\Psi_r⁻¹` when diagonal blocks are units. -/
theorem threeByThree_inv_stairRightMatrix [CommRing R]
    {D : Fin 3 → Matrix (Fin m) (Fin m) R} (O : Fin 2 → Matrix (Fin m) (Fin m) R)
    (hD : ∀ i : Fin 3, IsUnit (D i)) :
    (stairRightMatrix (symBlockTridiag D O))⁻¹ =
      blockMatrix (threeByThreeInvStairRightBlocks D O) := by
  refine block_ext fun i j ↦ ?_
  have hD' : ∀ k : Fin 3, IsUnit (block (symBlockTridiag D O) k k) := fun k ↦ by
    simpa using hD k
  rw [block_inv_stairRightMatrix hD']
  fin_cases i <;> fin_cases j <;>
    simp +decide [block_symBlockTridiag, threeByThreeInvStairRightBlocks_apply]

/-- Block entries of the 3×3 symmetric stair preconditioner inverse `\Phi_{sym}⁻¹`. -/
noncomputable def threeByThreeSymStairInvBlocks [CommRing R]
    (D : Fin 3 → Matrix (Fin m) (Fin m) R) (O : Fin 2 → Matrix (Fin m) (Fin m) R)
    (i j : Fin 3) : Matrix (Fin m) (Fin m) R :=
  match i.1, j.1 with
  | 0, 0 => (D 0)⁻¹
  | 0, 1 => -(D 0)⁻¹ * O 0 * (D 1)⁻¹
  | 1, 0 => -(D 1)⁻¹ * (O 0)ᵀ * (D 0)⁻¹
  | 1, 1 => (D 1)⁻¹
  | 1, 2 => -(D 1)⁻¹ * O 1 * (D 2)⁻¹
  | 2, 1 => -(D 2)⁻¹ * (O 1)ᵀ * (D 1)⁻¹
  | 2, 2 => (D 2)⁻¹
  | _, _ => 0

theorem threeByThreeSymStairInvBlocks_def [CommRing R]
    (D : Fin 3 → Matrix (Fin m) (Fin m) R) (O : Fin 2 → Matrix (Fin m) (Fin m) R) :
    threeByThreeSymStairInvBlocks D O = fun i j ↦
      match i.1, j.1 with
      | 0, 0 => (D 0)⁻¹
      | 0, 1 => -(D 0)⁻¹ * O 0 * (D 1)⁻¹
      | 1, 0 => -(D 1)⁻¹ * (O 0)ᵀ * (D 0)⁻¹
      | 1, 1 => (D 1)⁻¹
      | 1, 2 => -(D 1)⁻¹ * O 1 * (D 2)⁻¹
      | 2, 1 => -(D 2)⁻¹ * (O 1)ᵀ * (D 1)⁻¹
      | 2, 2 => (D 2)⁻¹
      | _, _ => 0 := rfl

@[simp, grind =] theorem threeByThreeSymStairInvBlocks_apply [CommRing R]
    (D : Fin 3 → Matrix (Fin m) (Fin m) R) (O : Fin 2 → Matrix (Fin m) (Fin m) R)
    (i j : Fin 3) :
    threeByThreeSymStairInvBlocks D O i j =
      match i.1, j.1 with
      | 0, 0 => (D 0)⁻¹
      | 0, 1 => -(D 0)⁻¹ * O 0 * (D 1)⁻¹
      | 1, 0 => -(D 1)⁻¹ * (O 0)ᵀ * (D 0)⁻¹
      | 1, 1 => (D 1)⁻¹
      | 1, 2 => -(D 1)⁻¹ * O 1 * (D 2)⁻¹
      | 2, 1 => -(D 2)⁻¹ * (O 1)ᵀ * (D 1)⁻¹
      | 2, 2 => (D 2)⁻¹
      | _, _ => 0 := rfl

/-- Explicit 3×3 block-matrix formula for `\Phi_{sym}⁻¹` when diagonal blocks are units. -/
theorem threeByThree_symStairPrecondInv [CommRing R]
    {D : Fin 3 → Matrix (Fin m) (Fin m) R} (O : Fin 2 → Matrix (Fin m) (Fin m) R)
    (hD : ∀ i : Fin 3, IsUnit (D i)) :
    symStairPrecondInv (symBlockTridiag D O) =
      blockMatrix (threeByThreeSymStairInvBlocks D O) := by
  refine block_ext fun i j ↦ ?_
  have hD' : ∀ k : Fin 3, IsUnit (block (symBlockTridiag D O) k k) := fun k ↦ by
    simpa using hD k
  rw [block_symStairPrecondInv hD' (isBlockTridiagonal_symBlockTridiag D O)]
  fin_cases i <;> fin_cases j <;>
    simp +decide [block_symBlockTridiag, threeByThreeSymStairInvBlocks_apply]

/-- Symmetric block-tridiagonal form of `\Phi_{sym}⁻¹` when diagonal blocks are symmetric units. -/
theorem threeByThree_symStairPrecondInv_eq_symBlockTridiag [CommRing R]
    {D : Fin 3 → Matrix (Fin m) (Fin m) R} (O : Fin 2 → Matrix (Fin m) (Fin m) R)
    (hSymm : ∀ i : Fin 3, (D i).IsSymm) (hD : ∀ i : Fin 3, IsUnit (D i)) :
    symStairPrecondInv (symBlockTridiag D O) =
      symBlockTridiag (fun i ↦ (D i)⁻¹)
        (fun i ↦ -(D ⟨i.1, by omega⟩)⁻¹ * O i * (D ⟨i.1 + 1, by omega⟩)⁻¹) := by
  rw [threeByThree_symStairPrecondInv O hD]
  refine block_ext fun i j ↦ ?_
  have hinvT : ∀ k : Fin 3, ((D k)⁻¹)ᵀ = (D k)⁻¹ := fun k ↦ by
    rw [Matrix.transpose_nonsing_inv, (hSymm k).eq]
  fin_cases i <;> fin_cases j <;>
    simp +decide [block_symBlockTridiag, threeByThreeSymStairInvBlocks_apply, hinvT,
      Matrix.mul_assoc]

end ThreeByThree

/-! ### 3. Explicit 6×6 block sparsity formulas -/

section SixBySix
variable {m : ℕ} {R : Type*}

/-- Block entries of the 6×6 left stair iteration matrix `\Psi_l⁻¹ P_l`. -/
noncomputable def sixBySixStairLeftIterBlocks [CommRing R]
    (D : Fin 6 → Matrix (Fin m) (Fin m) R) (O : Fin 5 → Matrix (Fin m) (Fin m) R)
    (i j : Fin 6) : Matrix (Fin m) (Fin m) R :=
  match i.1, j.1 with
  | 0, 1 => -(D 0)⁻¹ * O 0
  | 1, 1 => (D 1)⁻¹ * O 1 * (D 2)⁻¹ * (O 1)ᵀ + (D 1)⁻¹ * (O 0)ᵀ * (D 0)⁻¹ * O 0
  | 1, 3 => (D 1)⁻¹ * O 1 * (D 2)⁻¹ * O 2
  | 2, 1 => -(D 2)⁻¹ * (O 1)ᵀ
  | 2, 3 => -(D 2)⁻¹ * O 2
  | 3, 1 => (D 3)⁻¹ * (O 2)ᵀ * (D 2)⁻¹ * (O 1)ᵀ
  | 3, 3 => (D 3)⁻¹ * O 3 * (D 4)⁻¹ * (O 3)ᵀ + (D 3)⁻¹ * (O 2)ᵀ * (D 2)⁻¹ * O 2
  | 3, 5 => (D 3)⁻¹ * O 3 * (D 4)⁻¹ * O 4
  | 4, 3 => -(D 4)⁻¹ * (O 3)ᵀ
  | 4, 5 => -(D 4)⁻¹ * O 4
  | 5, 3 => (D 5)⁻¹ * (O 4)ᵀ * (D 4)⁻¹ * (O 3)ᵀ
  | 5, 5 => (D 5)⁻¹ * (O 4)ᵀ * (D 4)⁻¹ * O 4
  | _, _ => 0

theorem sixBySixStairLeftIterBlocks_def [CommRing R]
    (D : Fin 6 → Matrix (Fin m) (Fin m) R) (O : Fin 5 → Matrix (Fin m) (Fin m) R) :
    sixBySixStairLeftIterBlocks D O = fun i j ↦
      match i.1, j.1 with
      | 0, 1 => -(D 0)⁻¹ * O 0
      | 1, 1 => (D 1)⁻¹ * O 1 * (D 2)⁻¹ * (O 1)ᵀ + (D 1)⁻¹ * (O 0)ᵀ * (D 0)⁻¹ * O 0
      | 1, 3 => (D 1)⁻¹ * O 1 * (D 2)⁻¹ * O 2
      | 2, 1 => -(D 2)⁻¹ * (O 1)ᵀ
      | 2, 3 => -(D 2)⁻¹ * O 2
      | 3, 1 => (D 3)⁻¹ * (O 2)ᵀ * (D 2)⁻¹ * (O 1)ᵀ
      | 3, 3 => (D 3)⁻¹ * O 3 * (D 4)⁻¹ * (O 3)ᵀ + (D 3)⁻¹ * (O 2)ᵀ * (D 2)⁻¹ * O 2
      | 3, 5 => (D 3)⁻¹ * O 3 * (D 4)⁻¹ * O 4
      | 4, 3 => -(D 4)⁻¹ * (O 3)ᵀ
      | 4, 5 => -(D 4)⁻¹ * O 4
      | 5, 3 => (D 5)⁻¹ * (O 4)ᵀ * (D 4)⁻¹ * (O 3)ᵀ
      | 5, 5 => (D 5)⁻¹ * (O 4)ᵀ * (D 4)⁻¹ * O 4
      | _, _ => 0 := rfl

@[simp, grind =] theorem sixBySixStairLeftIterBlocks_apply [CommRing R]
    (D : Fin 6 → Matrix (Fin m) (Fin m) R) (O : Fin 5 → Matrix (Fin m) (Fin m) R)
    (i j : Fin 6) :
    sixBySixStairLeftIterBlocks D O i j =
      match i.1, j.1 with
      | 0, 1 => -(D 0)⁻¹ * O 0
      | 1, 1 => (D 1)⁻¹ * O 1 * (D 2)⁻¹ * (O 1)ᵀ + (D 1)⁻¹ * (O 0)ᵀ * (D 0)⁻¹ * O 0
      | 1, 3 => (D 1)⁻¹ * O 1 * (D 2)⁻¹ * O 2
      | 2, 1 => -(D 2)⁻¹ * (O 1)ᵀ
      | 2, 3 => -(D 2)⁻¹ * O 2
      | 3, 1 => (D 3)⁻¹ * (O 2)ᵀ * (D 2)⁻¹ * (O 1)ᵀ
      | 3, 3 => (D 3)⁻¹ * O 3 * (D 4)⁻¹ * (O 3)ᵀ + (D 3)⁻¹ * (O 2)ᵀ * (D 2)⁻¹ * O 2
      | 3, 5 => (D 3)⁻¹ * O 3 * (D 4)⁻¹ * O 4
      | 4, 3 => -(D 4)⁻¹ * (O 3)ᵀ
      | 4, 5 => -(D 4)⁻¹ * O 4
      | 5, 3 => (D 5)⁻¹ * (O 4)ᵀ * (D 4)⁻¹ * (O 3)ᵀ
      | 5, 5 => (D 5)⁻¹ * (O 4)ᵀ * (D 4)⁻¹ * O 4
      | _, _ => 0 := rfl

/-- Block entries of the 6×6 right stair iteration matrix `\Psi_r⁻¹ P_r`. -/
noncomputable def sixBySixStairRightIterBlocks [CommRing R]
    (D : Fin 6 → Matrix (Fin m) (Fin m) R) (O : Fin 5 → Matrix (Fin m) (Fin m) R)
    (i j : Fin 6) : Matrix (Fin m) (Fin m) R :=
  match i.1, j.1 with
  | 0, 0 => (D 0)⁻¹ * O 0 * (D 1)⁻¹ * (O 0)ᵀ
  | 0, 2 => (D 0)⁻¹ * O 0 * (D 1)⁻¹ * O 1
  | 1, 0 => -(D 1)⁻¹ * (O 0)ᵀ
  | 1, 2 => -(D 1)⁻¹ * O 1
  | 2, 0 => (D 2)⁻¹ * (O 1)ᵀ * (D 1)⁻¹ * (O 0)ᵀ
  | 2, 2 => (D 2)⁻¹ * O 2 * (D 3)⁻¹ * (O 2)ᵀ + (D 2)⁻¹ * (O 1)ᵀ * (D 1)⁻¹ * O 1
  | 2, 4 => (D 2)⁻¹ * O 2 * (D 3)⁻¹ * O 3
  | 3, 2 => -(D 3)⁻¹ * (O 2)ᵀ
  | 3, 4 => -(D 3)⁻¹ * O 3
  | 4, 2 => (D 4)⁻¹ * (O 3)ᵀ * (D 3)⁻¹ * (O 2)ᵀ
  | 4, 4 => (D 4)⁻¹ * O 4 * (D 5)⁻¹ * (O 4)ᵀ + (D 4)⁻¹ * (O 3)ᵀ * (D 3)⁻¹ * O 3
  | 5, 4 => -(D 5)⁻¹ * (O 4)ᵀ
  | _, _ => 0

theorem sixBySixStairRightIterBlocks_def [CommRing R]
    (D : Fin 6 → Matrix (Fin m) (Fin m) R) (O : Fin 5 → Matrix (Fin m) (Fin m) R) :
    sixBySixStairRightIterBlocks D O = fun i j ↦
      match i.1, j.1 with
      | 0, 0 => (D 0)⁻¹ * O 0 * (D 1)⁻¹ * (O 0)ᵀ
      | 0, 2 => (D 0)⁻¹ * O 0 * (D 1)⁻¹ * O 1
      | 1, 0 => -(D 1)⁻¹ * (O 0)ᵀ
      | 1, 2 => -(D 1)⁻¹ * O 1
      | 2, 0 => (D 2)⁻¹ * (O 1)ᵀ * (D 1)⁻¹ * (O 0)ᵀ
      | 2, 2 => (D 2)⁻¹ * O 2 * (D 3)⁻¹ * (O 2)ᵀ + (D 2)⁻¹ * (O 1)ᵀ * (D 1)⁻¹ * O 1
      | 2, 4 => (D 2)⁻¹ * O 2 * (D 3)⁻¹ * O 3
      | 3, 2 => -(D 3)⁻¹ * (O 2)ᵀ
      | 3, 4 => -(D 3)⁻¹ * O 3
      | 4, 2 => (D 4)⁻¹ * (O 3)ᵀ * (D 3)⁻¹ * (O 2)ᵀ
      | 4, 4 => (D 4)⁻¹ * O 4 * (D 5)⁻¹ * (O 4)ᵀ + (D 4)⁻¹ * (O 3)ᵀ * (D 3)⁻¹ * O 3
      | 5, 4 => -(D 5)⁻¹ * (O 4)ᵀ
      | _, _ => 0 := rfl

@[simp, grind =] theorem sixBySixStairRightIterBlocks_apply [CommRing R]
    (D : Fin 6 → Matrix (Fin m) (Fin m) R) (O : Fin 5 → Matrix (Fin m) (Fin m) R)
    (i j : Fin 6) :
    sixBySixStairRightIterBlocks D O i j =
      match i.1, j.1 with
      | 0, 0 => (D 0)⁻¹ * O 0 * (D 1)⁻¹ * (O 0)ᵀ
      | 0, 2 => (D 0)⁻¹ * O 0 * (D 1)⁻¹ * O 1
      | 1, 0 => -(D 1)⁻¹ * (O 0)ᵀ
      | 1, 2 => -(D 1)⁻¹ * O 1
      | 2, 0 => (D 2)⁻¹ * (O 1)ᵀ * (D 1)⁻¹ * (O 0)ᵀ
      | 2, 2 => (D 2)⁻¹ * O 2 * (D 3)⁻¹ * (O 2)ᵀ + (D 2)⁻¹ * (O 1)ᵀ * (D 1)⁻¹ * O 1
      | 2, 4 => (D 2)⁻¹ * O 2 * (D 3)⁻¹ * O 3
      | 3, 2 => -(D 3)⁻¹ * (O 2)ᵀ
      | 3, 4 => -(D 3)⁻¹ * O 3
      | 4, 2 => (D 4)⁻¹ * (O 3)ᵀ * (D 3)⁻¹ * (O 2)ᵀ
      | 4, 4 => (D 4)⁻¹ * O 4 * (D 5)⁻¹ * (O 4)ᵀ + (D 4)⁻¹ * (O 3)ᵀ * (D 3)⁻¹ * O 3
      | 5, 4 => -(D 5)⁻¹ * (O 4)ᵀ
      | _, _ => 0 := rfl

/-- Block entries of the 6×6 product `(\Psi_l⁻¹ - D⁻¹) P_l`. -/
noncomputable def sixBySixInvStairLeftSubMulSplitBlocks [CommRing R]
    (D : Fin 6 → Matrix (Fin m) (Fin m) R) (O : Fin 5 → Matrix (Fin m) (Fin m) R)
    (i j : Fin 6) : Matrix (Fin m) (Fin m) R :=
  match i.1, j.1 with
  | 1, 1 => (D 1)⁻¹ * O 1 * (D 2)⁻¹ * (O 1)ᵀ + (D 1)⁻¹ * (O 0)ᵀ * (D 0)⁻¹ * O 0
  | 1, 3 => (D 1)⁻¹ * O 1 * (D 2)⁻¹ * O 2
  | 3, 1 => (D 3)⁻¹ * (O 2)ᵀ * (D 2)⁻¹ * (O 1)ᵀ
  | 3, 3 => (D 3)⁻¹ * O 3 * (D 4)⁻¹ * (O 3)ᵀ + (D 3)⁻¹ * (O 2)ᵀ * (D 2)⁻¹ * O 2
  | 3, 5 => (D 3)⁻¹ * O 3 * (D 4)⁻¹ * O 4
  | 5, 3 => (D 5)⁻¹ * (O 4)ᵀ * (D 4)⁻¹ * (O 3)ᵀ
  | 5, 5 => (D 5)⁻¹ * (O 4)ᵀ * (D 4)⁻¹ * O 4
  | _, _ => 0

theorem sixBySixInvStairLeftSubMulSplitBlocks_def [CommRing R]
    (D : Fin 6 → Matrix (Fin m) (Fin m) R) (O : Fin 5 → Matrix (Fin m) (Fin m) R) :
    sixBySixInvStairLeftSubMulSplitBlocks D O = fun i j ↦
      match i.1, j.1 with
      | 1, 1 => (D 1)⁻¹ * O 1 * (D 2)⁻¹ * (O 1)ᵀ + (D 1)⁻¹ * (O 0)ᵀ * (D 0)⁻¹ * O 0
      | 1, 3 => (D 1)⁻¹ * O 1 * (D 2)⁻¹ * O 2
      | 3, 1 => (D 3)⁻¹ * (O 2)ᵀ * (D 2)⁻¹ * (O 1)ᵀ
      | 3, 3 => (D 3)⁻¹ * O 3 * (D 4)⁻¹ * (O 3)ᵀ + (D 3)⁻¹ * (O 2)ᵀ * (D 2)⁻¹ * O 2
      | 3, 5 => (D 3)⁻¹ * O 3 * (D 4)⁻¹ * O 4
      | 5, 3 => (D 5)⁻¹ * (O 4)ᵀ * (D 4)⁻¹ * (O 3)ᵀ
      | 5, 5 => (D 5)⁻¹ * (O 4)ᵀ * (D 4)⁻¹ * O 4
      | _, _ => 0 := rfl

@[simp, grind =] theorem sixBySixInvStairLeftSubMulSplitBlocks_apply [CommRing R]
    (D : Fin 6 → Matrix (Fin m) (Fin m) R) (O : Fin 5 → Matrix (Fin m) (Fin m) R)
    (i j : Fin 6) :
    sixBySixInvStairLeftSubMulSplitBlocks D O i j =
      match i.1, j.1 with
      | 1, 1 => (D 1)⁻¹ * O 1 * (D 2)⁻¹ * (O 1)ᵀ + (D 1)⁻¹ * (O 0)ᵀ * (D 0)⁻¹ * O 0
      | 1, 3 => (D 1)⁻¹ * O 1 * (D 2)⁻¹ * O 2
      | 3, 1 => (D 3)⁻¹ * (O 2)ᵀ * (D 2)⁻¹ * (O 1)ᵀ
      | 3, 3 => (D 3)⁻¹ * O 3 * (D 4)⁻¹ * (O 3)ᵀ + (D 3)⁻¹ * (O 2)ᵀ * (D 2)⁻¹ * O 2
      | 3, 5 => (D 3)⁻¹ * O 3 * (D 4)⁻¹ * O 4
      | 5, 3 => (D 5)⁻¹ * (O 4)ᵀ * (D 4)⁻¹ * (O 3)ᵀ
      | 5, 5 => (D 5)⁻¹ * (O 4)ᵀ * (D 4)⁻¹ * O 4
      | _, _ => 0 := rfl

/-- Block entries of the 6×6 product `D⁻¹ P_l`. -/
noncomputable def sixBySixInvDiagMulStairLeftSplitBlocks [CommRing R]
    (D : Fin 6 → Matrix (Fin m) (Fin m) R) (O : Fin 5 → Matrix (Fin m) (Fin m) R)
    (i j : Fin 6) : Matrix (Fin m) (Fin m) R :=
  match i.1, j.1 with
  | 0, 1 => -(D 0)⁻¹ * O 0
  | 2, 1 => -(D 2)⁻¹ * (O 1)ᵀ
  | 2, 3 => -(D 2)⁻¹ * O 2
  | 4, 3 => -(D 4)⁻¹ * (O 3)ᵀ
  | 4, 5 => -(D 4)⁻¹ * O 4
  | _, _ => 0

theorem sixBySixInvDiagMulStairLeftSplitBlocks_def [CommRing R]
    (D : Fin 6 → Matrix (Fin m) (Fin m) R) (O : Fin 5 → Matrix (Fin m) (Fin m) R) :
    sixBySixInvDiagMulStairLeftSplitBlocks D O = fun i j ↦
      match i.1, j.1 with
      | 0, 1 => -(D 0)⁻¹ * O 0
      | 2, 1 => -(D 2)⁻¹ * (O 1)ᵀ
      | 2, 3 => -(D 2)⁻¹ * O 2
      | 4, 3 => -(D 4)⁻¹ * (O 3)ᵀ
      | 4, 5 => -(D 4)⁻¹ * O 4
      | _, _ => 0 := rfl

@[simp, grind =] theorem sixBySixInvDiagMulStairLeftSplitBlocks_apply [CommRing R]
    (D : Fin 6 → Matrix (Fin m) (Fin m) R) (O : Fin 5 → Matrix (Fin m) (Fin m) R)
    (i j : Fin 6) :
    sixBySixInvDiagMulStairLeftSplitBlocks D O i j =
      match i.1, j.1 with
      | 0, 1 => -(D 0)⁻¹ * O 0
      | 2, 1 => -(D 2)⁻¹ * (O 1)ᵀ
      | 2, 3 => -(D 2)⁻¹ * O 2
      | 4, 3 => -(D 4)⁻¹ * (O 3)ᵀ
      | 4, 5 => -(D 4)⁻¹ * O 4
      | _, _ => 0 := rfl

/-- Block entries of the 6×6 product `(\Psi_l⁻¹ - D⁻¹) \Psi_l`. -/
noncomputable def sixBySixInvStairLeftSubMulLeftBlocks [CommRing R]
    (D : Fin 6 → Matrix (Fin m) (Fin m) R) (O : Fin 5 → Matrix (Fin m) (Fin m) R)
    (i j : Fin 6) : Matrix (Fin m) (Fin m) R :=
  match i.1, j.1 with
  | 1, 0 => -(D 1)⁻¹ * (O 0)ᵀ
  | 1, 2 => -(D 1)⁻¹ * O 1
  | 3, 2 => -(D 3)⁻¹ * (O 2)ᵀ
  | 3, 4 => -(D 3)⁻¹ * O 3
  | 5, 4 => -(D 5)⁻¹ * (O 4)ᵀ
  | _, _ => 0

theorem sixBySixInvStairLeftSubMulLeftBlocks_def [CommRing R]
    (D : Fin 6 → Matrix (Fin m) (Fin m) R) (O : Fin 5 → Matrix (Fin m) (Fin m) R) :
    sixBySixInvStairLeftSubMulLeftBlocks D O = fun i j ↦
      match i.1, j.1 with
      | 1, 0 => -(D 1)⁻¹ * (O 0)ᵀ
      | 1, 2 => -(D 1)⁻¹ * O 1
      | 3, 2 => -(D 3)⁻¹ * (O 2)ᵀ
      | 3, 4 => -(D 3)⁻¹ * O 3
      | 5, 4 => -(D 5)⁻¹ * (O 4)ᵀ
      | _, _ => 0 := rfl

@[simp, grind =] theorem sixBySixInvStairLeftSubMulLeftBlocks_apply [CommRing R]
    (D : Fin 6 → Matrix (Fin m) (Fin m) R) (O : Fin 5 → Matrix (Fin m) (Fin m) R)
    (i j : Fin 6) :
    sixBySixInvStairLeftSubMulLeftBlocks D O i j =
      match i.1, j.1 with
      | 1, 0 => -(D 1)⁻¹ * (O 0)ᵀ
      | 1, 2 => -(D 1)⁻¹ * O 1
      | 3, 2 => -(D 3)⁻¹ * (O 2)ᵀ
      | 3, 4 => -(D 3)⁻¹ * O 3
      | 5, 4 => -(D 5)⁻¹ * (O 4)ᵀ
      | _, _ => 0 := rfl

private noncomputable def sixBySixInvStairLeftSubBlocks [CommRing R]
    (D : Fin 6 → Matrix (Fin m) (Fin m) R) (O : Fin 5 → Matrix (Fin m) (Fin m) R)
    (i j : Fin 6) : Matrix (Fin m) (Fin m) R :=
  match i.1, j.1 with
  | 1, 0 => -(D 1)⁻¹ * (O 0)ᵀ * (D 0)⁻¹
  | 1, 2 => -(D 1)⁻¹ * O 1 * (D 2)⁻¹
  | 3, 2 => -(D 3)⁻¹ * (O 2)ᵀ * (D 2)⁻¹
  | 3, 4 => -(D 3)⁻¹ * O 3 * (D 4)⁻¹
  | 5, 4 => -(D 5)⁻¹ * (O 4)ᵀ * (D 4)⁻¹
  | _, _ => 0

private def sixBySixStairLeftSplitBlocks [Zero R] [Neg R]
    (O : Fin 5 → Matrix (Fin m) (Fin m) R) (i j : Fin 6) : Matrix (Fin m) (Fin m) R :=
  match i.1, j.1 with
  | 0, 1 => -O 0
  | 2, 1 => -(O 1)ᵀ
  | 2, 3 => -O 2
  | 4, 3 => -(O 3)ᵀ
  | 4, 5 => -O 4
  | _, _ => 0

private noncomputable def sixBySixInvStairRightBlocks [CommRing R]
    (D : Fin 6 → Matrix (Fin m) (Fin m) R) (O : Fin 5 → Matrix (Fin m) (Fin m) R)
    (i j : Fin 6) : Matrix (Fin m) (Fin m) R :=
  match i.1, j.1 with
  | 0, 0 => (D 0)⁻¹
  | 0, 1 => -(D 0)⁻¹ * O 0 * (D 1)⁻¹
  | 1, 1 => (D 1)⁻¹
  | 2, 1 => -(D 2)⁻¹ * (O 1)ᵀ * (D 1)⁻¹
  | 2, 2 => (D 2)⁻¹
  | 2, 3 => -(D 2)⁻¹ * O 2 * (D 3)⁻¹
  | 3, 3 => (D 3)⁻¹
  | 4, 3 => -(D 4)⁻¹ * (O 3)ᵀ * (D 3)⁻¹
  | 4, 4 => (D 4)⁻¹
  | 4, 5 => -(D 4)⁻¹ * O 4 * (D 5)⁻¹
  | 5, 5 => (D 5)⁻¹
  | _, _ => 0

private def sixBySixStairRightSplitBlocks [Zero R] [Neg R]
    (O : Fin 5 → Matrix (Fin m) (Fin m) R) (i j : Fin 6) : Matrix (Fin m) (Fin m) R :=
  match i.1, j.1 with
  | 1, 0 => -(O 0)ᵀ
  | 1, 2 => -O 1
  | 3, 2 => -(O 2)ᵀ
  | 3, 4 => -O 3
  | 5, 4 => -(O 4)ᵀ
  | _, _ => 0

private lemma sixBySix_block_inv_stairLeftSub [CommRing R]
    {D : Fin 6 → Matrix (Fin m) (Fin m) R} (O : Fin 5 → Matrix (Fin m) (Fin m) R)
    (hD : ∀ i : Fin 6, IsUnit (D i)) (i j : Fin 6) :
    block ((stairLeftMatrix (symBlockTridiag D O))⁻¹ -
      (blockDiagPart (symBlockTridiag D O))⁻¹) i j =
      sixBySixInvStairLeftSubBlocks D O i j := by
  have hD' : ∀ k : Fin 6, IsUnit (block (symBlockTridiag D O) k k) := fun k ↦ by
    simpa using hD k
  rw [block_inv_stairLeftMatrix_sub_inv_blockDiagPart hD']
  fin_cases i <;> fin_cases j <;>
    simp +decide [block_symBlockTridiag, sixBySixInvStairLeftSubBlocks]

private lemma sixBySix_block_stairLeftSplit [AddGroup R]
    (D : Fin 6 → Matrix (Fin m) (Fin m) R) (O : Fin 5 → Matrix (Fin m) (Fin m) R)
    (i j : Fin 6) :
    block (stairLeftSplit (symBlockTridiag D O)) i j = sixBySixStairLeftSplitBlocks O i j := by
  fin_cases i <;> fin_cases j <;>
    simp +decide [block_symBlockTridiag, sixBySixStairLeftSplitBlocks]

private lemma sixBySix_block_inv_stairRight [CommRing R]
    {D : Fin 6 → Matrix (Fin m) (Fin m) R} (O : Fin 5 → Matrix (Fin m) (Fin m) R)
    (hD : ∀ i : Fin 6, IsUnit (D i)) (i j : Fin 6) :
    block (stairRightMatrix (symBlockTridiag D O))⁻¹ i j =
      sixBySixInvStairRightBlocks D O i j := by
  have hD' : ∀ k : Fin 6, IsUnit (block (symBlockTridiag D O) k k) := fun k ↦ by
    simpa using hD k
  rw [block_inv_stairRightMatrix hD']
  fin_cases i <;> fin_cases j <;>
    simp +decide [block_symBlockTridiag, sixBySixInvStairRightBlocks]

private lemma sixBySix_block_stairRightSplit [AddGroup R]
    (D : Fin 6 → Matrix (Fin m) (Fin m) R) (O : Fin 5 → Matrix (Fin m) (Fin m) R)
    (i j : Fin 6) :
    block (stairRightSplit (symBlockTridiag D O)) i j = sixBySixStairRightSplitBlocks O i j := by
  fin_cases i <;> fin_cases j <;>
    simp +decide [block_symBlockTridiag, sixBySixStairRightSplitBlocks]

/-- Explicit 6×6 block sparsity formula for `(\Psi_l⁻¹ - D⁻¹) P_l`. -/
theorem sixBySix_inv_stairLeftMatrix_sub_mul_stairLeftSplit [CommRing R]
    {D : Fin 6 → Matrix (Fin m) (Fin m) R} (O : Fin 5 → Matrix (Fin m) (Fin m) R)
    (hD : ∀ i : Fin 6, IsUnit (D i)) :
    ((stairLeftMatrix (symBlockTridiag D O))⁻¹ -
      (blockDiagPart (symBlockTridiag D O))⁻¹) * stairLeftSplit (symBlockTridiag D O) =
      blockMatrix (sixBySixInvStairLeftSubMulSplitBlocks D O) := by
  refine block_ext fun i j ↦ ?_
  rw [block_mul, Fin.sum_univ_six, block_blockMatrix]
  simp only [sixBySix_block_inv_stairLeftSub O hD, sixBySix_block_stairLeftSplit]
  fin_cases i <;> fin_cases j <;>
    simp only [sixBySixInvStairLeftSubBlocks, sixBySixStairLeftSplitBlocks,
      sixBySixInvStairLeftSubMulSplitBlocks_apply, Fin.reduceFinMk, Fin.isValue,
      Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.one_mod, Nat.zero_mod, Matrix.zero_mul,
      Matrix.mul_zero, neg_zero, zero_add, add_zero, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      Matrix.mul_assoc] <;>
    exact add_comm _ _

/-- Explicit 6×6 block sparsity formula for `D⁻¹ P_l`. -/
theorem sixBySix_inv_blockDiagPart_mul_stairLeftSplit [CommRing R]
    {D : Fin 6 → Matrix (Fin m) (Fin m) R} (O : Fin 5 → Matrix (Fin m) (Fin m) R)
    (hD : ∀ i : Fin 6, IsUnit (D i)) :
    (blockDiagPart (symBlockTridiag D O))⁻¹ * stairLeftSplit (symBlockTridiag D O) =
      blockMatrix (sixBySixInvDiagMulStairLeftSplitBlocks D O) := by
  refine block_ext fun i j ↦ ?_
  have hD' : ∀ k : Fin 6, IsUnit (block (symBlockTridiag D O) k k) := fun k ↦ by
    simpa using hD k
  rw [block_inv_blockDiagPart_mul hD', sixBySix_block_stairLeftSplit, block_blockMatrix]
  fin_cases i <;> fin_cases j <;>
    simp [sixBySixStairLeftSplitBlocks, sixBySixInvDiagMulStairLeftSplitBlocks_apply]

/-- Explicit 6×6 block sparsity formula for `(\Psi_l⁻¹ - D⁻¹) \Psi_l`. -/
theorem sixBySix_inv_stairLeftMatrix_sub_mul_stairLeftMatrix [CommRing R]
    {D : Fin 6 → Matrix (Fin m) (Fin m) R} (O : Fin 5 → Matrix (Fin m) (Fin m) R)
    (hD : ∀ i : Fin 6, IsUnit (D i)) :
    ((stairLeftMatrix (symBlockTridiag D O))⁻¹ -
      (blockDiagPart (symBlockTridiag D O))⁻¹) * stairLeftMatrix (symBlockTridiag D O) =
      blockMatrix (sixBySixInvStairLeftSubMulLeftBlocks D O) := by
  refine block_ext fun i j ↦ ?_
  have hD' : ∀ k : Fin 6, IsUnit (block (symBlockTridiag D O) k k) := fun k ↦ by
    simpa using hD k
  rw [← inv_blockDiagPart_mul_stairRightSplit hD' (isBlockTridiagonal_symBlockTridiag D O)]
  rw [block_inv_blockDiagPart_mul hD', sixBySix_block_stairRightSplit, block_blockMatrix]
  fin_cases i <;> fin_cases j <;>
    simp [sixBySixStairRightSplitBlocks, sixBySixInvStairLeftSubMulLeftBlocks_apply]

/-- Explicit 6×6 block sparsity formula for `\Psi_l⁻¹ P_l`. -/
theorem sixBySix_stairLeftIter [CommRing R]
    {D : Fin 6 → Matrix (Fin m) (Fin m) R} (O : Fin 5 → Matrix (Fin m) (Fin m) R)
    (hD : ∀ i : Fin 6, IsUnit (D i)) :
    stairLeftIter (symBlockTridiag D O) = blockMatrix (sixBySixStairLeftIterBlocks D O) := by
  have hsplit : stairLeftIter (symBlockTridiag D O) =
      ((stairLeftMatrix (symBlockTridiag D O))⁻¹ - (blockDiagPart (symBlockTridiag D O))⁻¹) *
        stairLeftSplit (symBlockTridiag D O) +
      (blockDiagPart (symBlockTridiag D O))⁻¹ * stairLeftSplit (symBlockTridiag D O) := by
    rw [stairLeftIter_def, ← Matrix.add_mul, sub_add_cancel]
  rw [hsplit, sixBySix_inv_stairLeftMatrix_sub_mul_stairLeftSplit O hD,
    sixBySix_inv_blockDiagPart_mul_stairLeftSplit O hD]
  refine block_ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [sixBySixInvStairLeftSubMulSplitBlocks_apply,
      sixBySixInvDiagMulStairLeftSplitBlocks_apply, sixBySixStairLeftIterBlocks_apply]

/-- Explicit 6×6 block sparsity formula for `\Psi_r⁻¹ P_r`. -/
theorem sixBySix_stairRightIter [CommRing R]
    {D : Fin 6 → Matrix (Fin m) (Fin m) R} (O : Fin 5 → Matrix (Fin m) (Fin m) R)
    (hD : ∀ i : Fin 6, IsUnit (D i)) :
    stairRightIter (symBlockTridiag D O) = blockMatrix (sixBySixStairRightIterBlocks D O) := by
  refine block_ext fun i j ↦ ?_
  rw [stairRightIter_def, block_mul, Fin.sum_univ_six, block_blockMatrix]
  simp only [sixBySix_block_inv_stairRight O hD, sixBySix_block_stairRightSplit]
  fin_cases i <;> fin_cases j <;>
    simp only [sixBySixInvStairRightBlocks, sixBySixStairRightSplitBlocks,
      sixBySixStairRightIterBlocks_apply, Fin.reduceFinMk, Fin.isValue, Fin.coe_ofNat_eq_mod,
      Nat.reduceMod, Nat.one_mod, Nat.zero_mod, Matrix.zero_mul, Matrix.mul_zero, neg_zero,
      zero_add, add_zero, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc] <;>
    exact add_comm _ _

end SixBySix

end Papers.arxiv_2309_06427
