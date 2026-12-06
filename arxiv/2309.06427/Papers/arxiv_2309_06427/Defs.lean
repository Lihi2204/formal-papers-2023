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

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Block-Tridiagonal Matrices, Stair Splittings, and Symmetric Stair Preconditioners

Core definitions and algebraic APIs for block-tridiagonal matrices, left and right stair
splittings, the additive stair preconditioner, and the symmetric stair preconditioner on canonical
`Matrix (Fin n × Fin m) (Fin n × Fin m) R` carriers.

## Main declarations

- **Block matrices/vectors**: `Papers.«arxiv-2309.06427».blockMatrix`,
  `Papers.«arxiv-2309.06427».block`, `Papers.«arxiv-2309.06427».blockVec`,
  `Papers.«arxiv-2309.06427».fromBlockVec`.
- **Block tridiagonal**: `Papers.«arxiv-2309.06427».IsBlockTridiagonal`,
  `Papers.«arxiv-2309.06427».symBlockTridiag`,
  `Papers.«arxiv-2309.06427».isBlockTridiagonal_symBlockTridiag`,
  `Papers.«arxiv-2309.06427».isSymm_symBlockTridiag`,
  `Papers.«arxiv-2309.06427».eq_symBlockTridiag_of_isSymm_of_isBlockTridiagonal`.
- **Stair operators & eigenpairs**: `Papers.«arxiv-2309.06427».blockDiagPart`,
  `Papers.«arxiv-2309.06427».stairLeftMatrix`, `Papers.«arxiv-2309.06427».stairRightMatrix`,
  `Papers.«arxiv-2309.06427».stairLeftSplit`, `Papers.«arxiv-2309.06427».stairRightSplit`,
  `Papers.«arxiv-2309.06427».stairLeftIter`, `Papers.«arxiv-2309.06427».stairRightIter`,
  `Papers.«arxiv-2309.06427».addStairPrecondInv`,
  `Papers.«arxiv-2309.06427».symStairPrecondInv`, `Papers.«arxiv-2309.06427».symStairSplit`,
  `Papers.«arxiv-2309.06427».stairAlternatingSign`, `Papers.«arxiv-2309.06427».evenBlockVec`,
  `Papers.«arxiv-2309.06427».oddBlockVec`, `Papers.«arxiv-2309.06427».IsEigenpair`.
- **Algebraic identities**: explicit stair inverses, unit characterizations, transpose duality,
  alternating-sign conjugation, symmetric preconditioner formulas, even/odd projections, and
  `RingHom.map` equivariance (`tex/{4_stair,5_symstair}.tex`).
-/

public section

namespace Papers.arxiv_2309_06427

open scoped Matrix


/-! ### 1. Block matrices and block vectors -/

section BlockMatrices
variable {n m : ℕ} {R R' : Type*}

/-- Assemble an `n × n` grid of `m × m` blocks into a matrix on `Fin n × Fin m`. -/
def blockMatrix (B : Fin n → Fin n → Matrix (Fin m) (Fin m) R) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) R :=
  Matrix.comp (Fin n) (Fin n) (Fin m) (Fin m) R (Matrix.of B)
theorem blockMatrix_def (B : Fin n → Fin n → Matrix (Fin m) (Fin m) R) :
    blockMatrix B = Matrix.comp (Fin n) (Fin n) (Fin m) (Fin m) R (Matrix.of B) := by rfl
@[simp, grind =] theorem blockMatrix_apply (B : Fin n → Fin n → Matrix (Fin m) (Fin m) R)
    (p q : Fin n × Fin m) : blockMatrix B p q = B p.1 q.1 p.2 q.2 := by rfl

/-- Extract the `(i, j)` block of size `m × m` from a matrix on `Fin n × Fin m`. -/
def block (M : Matrix (Fin n × Fin m) (Fin n × Fin m) R) (i j : Fin n) :
    Matrix (Fin m) (Fin m) R := (Matrix.comp (Fin n) (Fin n) (Fin m) (Fin m) R).symm M i j
theorem block_def (M : Matrix (Fin n × Fin m) (Fin n × Fin m) R) (i j : Fin n) :
    block M i j = (Matrix.comp (Fin n) (Fin n) (Fin m) (Fin m) R).symm M i j := by rfl
@[simp, grind =] theorem block_apply (M : Matrix (Fin n × Fin m) (Fin n × Fin m) R)
    (i j : Fin n) (a b : Fin m) : block M i j a b = M (i, a) (j, b) := by rfl
@[simp, grind =] theorem block_blockMatrix (B : Fin n → Fin n → Matrix (Fin m) (Fin m) R)
    (i j : Fin n) : block (blockMatrix B) i j = B i j := by rfl
@[simp, grind =] theorem blockMatrix_block (M : Matrix (Fin n × Fin m) (Fin n × Fin m) R) :
    blockMatrix (block M) = M := by rfl
@[simp, grind =] theorem blockMatrix_eq_iff {B₁ B₂ : Fin n → Fin n → Matrix (Fin m) (Fin m) R} :
    blockMatrix B₁ = blockMatrix B₂ ↔ B₁ = B₂ :=
  ⟨fun h ↦ funext₂ fun i j ↦ by rw [← block_blockMatrix B₁ i j, h, block_blockMatrix], (· ▸ rfl)⟩
theorem block_ext_iff {M N : Matrix (Fin n × Fin m) (Fin n × Fin m) R} :
    M = N ↔ ∀ i j : Fin n, block M i j = block N i j :=
  ⟨fun h _ _ ↦ h ▸ rfl, fun h ↦ by
    rw [← blockMatrix_block M, ← blockMatrix_block N]; exact congrArg blockMatrix (funext₂ h)⟩
/-- Block extensionality for matrices on `Fin n × Fin m`. -/
theorem block_ext {M N : Matrix (Fin n × Fin m) (Fin n × Fin m) R}
    (h : ∀ i j : Fin n, block M i j = block N i j) : M = N := block_ext_iff.mpr h
@[simp, grind =] theorem block_zero [Zero R] (i j : Fin n) :
    block (0 : Matrix (Fin n × Fin m) (Fin n × Fin m) R) i j = 0 := by rfl
@[simp, grind =] theorem block_one [Zero R] [One R] (i j : Fin n) :
    block (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) R) i j = if i = j then 1 else 0 := by
  ext a b; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
/-- Block-matrix representation of the identity matrix. -/
theorem blockMatrix_one [Zero R] [One R] :
    blockMatrix (fun i j : Fin n ↦ if i = j then (1 : Matrix (Fin m) (Fin m) R) else 0) = 1 :=
  block_ext fun _ _ ↦ by simp
@[simp, grind =] theorem block_add [Add R] (M N : Matrix (Fin n × Fin m) (Fin n × Fin m) R)
    (i j : Fin n) : block (M + N) i j = block M i j + block N i j := by rfl
@[simp, grind =] theorem block_sub [Sub R] (M N : Matrix (Fin n × Fin m) (Fin n × Fin m) R)
    (i j : Fin n) : block (M - N) i j = block M i j - block N i j := by rfl
@[simp, grind =] theorem block_neg [Neg R] (M : Matrix (Fin n × Fin m) (Fin n × Fin m) R)
    (i j : Fin n) : block (-M) i j = -block M i j := by rfl
@[simp, grind =] theorem block_smul {S : Type*} [SMul S R] (c : S)
    (M : Matrix (Fin n × Fin m) (Fin n × Fin m) R) (i j : Fin n) :
    block (c • M) i j = c • block M i j := by rfl
@[simp, grind =] theorem block_transpose (M : Matrix (Fin n × Fin m) (Fin n × Fin m) R)
    (i j : Fin n) : block Mᵀ i j = (block M j i)ᵀ := by rfl
@[simp, grind =] theorem block_map (M : Matrix (Fin n × Fin m) (Fin n × Fin m) R)
    (f : R → R') (i j : Fin n) : block (M.map f) i j = (block M i j).map f := by rfl
@[simp, grind =] theorem block_mul [AddCommMonoid R] [Mul R]
    (M N : Matrix (Fin n × Fin m) (Fin n × Fin m) R) (i j : Fin n) :
    block (M * N) i j = ∑ k : Fin n, block M i k * block N k j := by
  ext a b; simp [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

private lemma blockMatrix_diag_mul [NonUnitalNonAssocSemiring R]
    (d₁ d₂ : Fin n → Matrix (Fin m) (Fin m) R) :
    blockMatrix (fun i j ↦ if i = j then d₁ i else 0) *
      blockMatrix (fun i j ↦ if i = j then d₂ i else 0) =
      blockMatrix fun i j ↦ if i = j then d₁ i * d₂ i else 0 := block_ext fun i j ↦ by
  rw [block_mul, block_blockMatrix, Finset.sum_eq_single i _ (by simp)]
  · by_cases hij : i = j <;> simp [hij]
  · intro k _ hki; simp [hki.symm]

/-- Extract the `i`-th `m`-vector block from a vector on `Fin n × Fin m`. -/
def blockVec (v : Fin n × Fin m → R) (i : Fin n) : Fin m → R := fun a ↦ v (i, a)
theorem blockVec_def (v : Fin n × Fin m → R) (i : Fin n) : blockVec v i = fun a ↦ v (i, a) := by rfl
@[simp, grind =] theorem blockVec_apply (v : Fin n × Fin m → R) (i : Fin n) (a : Fin m) :
    blockVec v i a = v (i, a) := by rfl
/-- Assemble a family of `n` vectors of length `m` into a vector on `Fin n × Fin m`. -/
@[expose] def fromBlockVec (w : Fin n → Fin m → R) : Fin n × Fin m → R := fun p ↦ w p.1 p.2
theorem fromBlockVec_def (w : Fin n → Fin m → R) : fromBlockVec w = fun p ↦ w p.1 p.2 := by rfl
@[simp, grind =] theorem fromBlockVec_apply (w : Fin n → Fin m → R) (p : Fin n × Fin m) :
    fromBlockVec w p = w p.1 p.2 := by rfl
@[simp, grind =] theorem blockVec_fromBlockVec (w : Fin n → Fin m → R) (i : Fin n) :
    blockVec (fromBlockVec w) i = w i := by rfl
@[simp, grind =] theorem fromBlockVec_blockVec (v : Fin n × Fin m → R) :
    fromBlockVec (blockVec v) = v := by rfl
@[simp, grind =] theorem fromBlockVec_eq_iff {w₁ w₂ : Fin n → Fin m → R} :
    fromBlockVec w₁ = fromBlockVec w₂ ↔ w₁ = w₂ :=
  ⟨fun h ↦ funext fun i ↦ by rw [← blockVec_fromBlockVec w₁ i, h, blockVec_fromBlockVec], (· ▸ rfl)⟩
theorem blockVec_ext_iff {u v : Fin n × Fin m → R} :
    u = v ↔ ∀ i : Fin n, blockVec u i = blockVec v i :=
  ⟨fun h _ ↦ h ▸ rfl, fun h ↦ by
    rw [← fromBlockVec_blockVec u, ← fromBlockVec_blockVec v]
    exact congrArg fromBlockVec (funext h)⟩
@[simp, grind =] theorem blockVec_eq_zero_iff [Zero R] {v : Fin n × Fin m → R} :
    blockVec v = 0 ↔ v = 0 := ⟨fun h ↦ blockVec_ext_iff.mpr fun i ↦ congrFun h i, (· ▸ rfl)⟩
@[simp, grind =] theorem blockVec_zero [Zero R] (i : Fin n) :
    blockVec (0 : Fin n × Fin m → R) i = 0 := by rfl
@[simp, grind =] theorem blockVec_add [Add R] (u v : Fin n × Fin m → R) (i : Fin n) :
    blockVec (u + v) i = blockVec u i + blockVec v i := by rfl
@[simp, grind =] theorem blockVec_neg [Neg R] (v : Fin n × Fin m → R) (i : Fin n) :
    blockVec (-v) i = -blockVec v i := by rfl
@[simp, grind =] theorem blockVec_smul {S : Type*} [SMul S R] (c : S)
    (v : Fin n × Fin m → R) (i : Fin n) : blockVec (c • v) i = c • blockVec v i := by rfl
@[simp, grind =] theorem blockVec_mulVec [NonUnitalNonAssocSemiring R]
    (M : Matrix (Fin n × Fin m) (Fin n × Fin m) R) (v : Fin n × Fin m → R) (i : Fin n) :
    blockVec (M *ᵥ v) i = ∑ j : Fin n, block M i j *ᵥ blockVec v j := by
  ext a; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Fintype.sum_prod_type]
/-- Dot product decomposes as the sum of block dot products. -/
theorem dotProduct_eq_sum_blockVec [AddCommMonoid R] [Mul R] (u v : Fin n × Fin m → R) :
    u ⬝ᵥ v = ∑ i : Fin n, blockVec u i ⬝ᵥ blockVec v i := by
  simp [dotProduct, Fintype.sum_prod_type]
/-- A matrix on `Fin n × Fin m` is symmetric iff `block M j i = (block M i j)ᵀ` for all `i, j`. -/
theorem isSymm_iff_block (M : Matrix (Fin n × Fin m) (Fin n × Fin m) R) :
    M.IsSymm ↔ ∀ i j : Fin n, (block M i j)ᵀ = block M j i := by
  rw [Matrix.IsSymm.ext_iff]
  exact ⟨fun h i j ↦ Matrix.ext fun a b ↦ h (j, a) (i, b),
    fun h p q ↦ congrFun (congrFun (h q.1 p.1) p.2) q.2⟩
/-- Symmetry of `M` gives `(block M i j)ᵀ = block M j i`. -/
theorem isSymm_block {M : Matrix (Fin n × Fin m) (Fin n × Fin m) R}
    (hM : M.IsSymm) (i j : Fin n) : (block M i j)ᵀ = block M j i := (isSymm_iff_block M).mp hM i j
/-- Each diagonal block of a symmetric matrix is symmetric. -/
theorem isSymm_block_diag {M : Matrix (Fin n × Fin m) (Fin n × Fin m) R}
    (hM : M.IsSymm) (i : Fin n) : (block M i i).IsSymm := isSymm_block hM i i
/-- A block matrix is a unit iff its matrix of blocks is a unit. -/
theorem isUnit_blockMatrix_iff [Semiring R] (B : Fin n → Fin n → Matrix (Fin m) (Fin m) R) :
    IsUnit (blockMatrix B) ↔ IsUnit (Matrix.of B) := Matrix.isUnit_comp_iff (Fin n) (Fin m) R

end BlockMatrices

/-! ### 2. Symmetric block tridiagonal matrices -/

section BlockTridiagonal
variable {n m : ℕ} {R R' : Type*}

/-- A matrix on `Fin n × Fin m` is block tridiagonal if blocks with `|i - j| > 1` vanish. -/
@[expose] def IsBlockTridiagonal [Zero R] (S : Matrix (Fin n × Fin m) (Fin n × Fin m) R) : Prop :=
  ∀ i j : Fin n, 1 < Int.natAbs ((i : ℤ) - j) → block S i j = 0
theorem isBlockTridiagonal_def [Zero R] (S : Matrix (Fin n × Fin m) (Fin n × Fin m) R) :
    IsBlockTridiagonal S ↔
      ∀ i j : Fin n, 1 < Int.natAbs ((i : ℤ) - j) → block S i j = 0 := by exact Iff.rfl
@[simp, grind =] theorem isBlockTridiagonal_iff [Zero R]
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R} :
    IsBlockTridiagonal S ↔
      ∀ i j : Fin n, 1 < Int.natAbs ((i : ℤ) - j) → block S i j = 0 := by exact Iff.rfl
/-- Negation preserves `Papers.«arxiv-2309.06427».IsBlockTridiagonal`. -/
theorem IsBlockTridiagonal.neg [NegZeroClass R] {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R}
    (hS : IsBlockTridiagonal S) : IsBlockTridiagonal (-S) := fun i j hij ↦ by
  ext a b; rw [block_apply, Matrix.neg_apply, ← block_apply S i j a b, hS i j hij]; simp
/-- Transposition preserves `Papers.«arxiv-2309.06427».IsBlockTridiagonal`. -/
theorem IsBlockTridiagonal.transpose [Zero R] {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R}
    (hS : IsBlockTridiagonal S) : IsBlockTridiagonal Sᵀ := fun i j hij ↦ by
  rw [block_transpose, hS j i (by omega), Matrix.transpose_zero]
/-- Scalar multiplication preserves `Papers.«arxiv-2309.06427».IsBlockTridiagonal`. -/
theorem IsBlockTridiagonal.smul {K : Type*} [Zero R] [SMulZeroClass K R] (c : K)
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R} (hS : IsBlockTridiagonal S) :
    IsBlockTridiagonal (c • S) := fun i j hij ↦ by rw [block_smul, hS i j hij]; ext a b; simp
/-- Entrywise maps sending `0` to `0` preserve `Papers.«arxiv-2309.06427».IsBlockTridiagonal`. -/
theorem IsBlockTridiagonal.map [Zero R] [Zero R'] (f : R → R') (hf : f 0 = 0)
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R} (hS : IsBlockTridiagonal S) :
    IsBlockTridiagonal (S.map f) := fun i j hij ↦ by rw [block_map, hS i j hij]; ext a b; exact hf

/-- Block-tridiagonal matrix with diagonal `D`, superdiagonal `O`, and subdiagonal `Oᵀ`. -/
def symBlockTridiag [Zero R] (D : Fin n → Matrix (Fin m) (Fin m) R)
    (O : Fin (n - 1) → Matrix (Fin m) (Fin m) R) : Matrix (Fin n × Fin m) (Fin n × Fin m) R :=
  blockMatrix fun i j : Fin n ↦
    if i = j then D i else if hij : i.1 + 1 = j.1 then O ⟨i.1, by have := j.isLt; omega⟩
    else if hji : j.1 + 1 = i.1 then (O ⟨j.1, by have := i.isLt; omega⟩)ᵀ else 0
theorem symBlockTridiag_def [Zero R] (D : Fin n → Matrix (Fin m) (Fin m) R)
    (O : Fin (n - 1) → Matrix (Fin m) (Fin m) R) :
    symBlockTridiag D O = blockMatrix fun i j : Fin n ↦
      if i = j then D i else if hij : i.1 + 1 = j.1 then O ⟨i.1, by have := j.isLt; omega⟩
      else if hji : j.1 + 1 = i.1 then (O ⟨j.1, by have := i.isLt; omega⟩)ᵀ else 0 := by rfl
/-- Block formula for `Papers.«arxiv-2309.06427».symBlockTridiag`. -/
theorem block_symBlockTridiag [Zero R] (D : Fin n → Matrix (Fin m) (Fin m) R)
    (O : Fin (n - 1) → Matrix (Fin m) (Fin m) R) (i j : Fin n) :
    block (symBlockTridiag D O) i j =
      if i = j then D i else if hij : i.1 + 1 = j.1 then O ⟨i.1, by have := j.isLt; omega⟩
      else if hji : j.1 + 1 = i.1 then (O ⟨j.1, by have := i.isLt; omega⟩)ᵀ else 0 := by rfl
@[simp, grind =] theorem block_symBlockTridiag_self [Zero R]
    (D : Fin n → Matrix (Fin m) (Fin m) R) (O : Fin (n - 1) → Matrix (Fin m) (Fin m) R)
    (i : Fin n) : block (symBlockTridiag D O) i i = D i := by simp [block_symBlockTridiag]
/-- Superdiagonal blocks of `Papers.«arxiv-2309.06427».symBlockTridiag`. -/
theorem block_symBlockTridiag_of_add_one [Zero R] (D : Fin n → Matrix (Fin m) (Fin m) R)
    (O : Fin (n - 1) → Matrix (Fin m) (Fin m) R) {i j : Fin n} (hij : i.1 + 1 = j.1) :
    block (symBlockTridiag D O) i j = O ⟨i.1, by have := j.isLt; omega⟩ := by
  simp [block_symBlockTridiag, show i ≠ j from fun h ↦ by omega, hij]
/-- Subdiagonal blocks of `Papers.«arxiv-2309.06427».symBlockTridiag`. -/
theorem block_symBlockTridiag_of_sub_one [Zero R] (D : Fin n → Matrix (Fin m) (Fin m) R)
    (O : Fin (n - 1) → Matrix (Fin m) (Fin m) R) {i j : Fin n} (hji : j.1 + 1 = i.1) :
    block (symBlockTridiag D O) i j = (O ⟨j.1, by have := i.isLt; omega⟩)ᵀ := by
  simp [block_symBlockTridiag, show i ≠ j from fun h ↦ by omega, show ¬ (i.1 + 1 = j.1) by omega,
    hji]
/-- Off-tridiagonal blocks of `Papers.«arxiv-2309.06427».symBlockTridiag` vanish. -/
theorem block_symBlockTridiag_of_one_lt [Zero R] (D : Fin n → Matrix (Fin m) (Fin m) R)
    (O : Fin (n - 1) → Matrix (Fin m) (Fin m) R) {i j : Fin n}
    (hij : 1 < Int.natAbs ((i : ℤ) - j)) : block (symBlockTridiag D O) i j = 0 := by
  have hne : i ≠ j := fun h ↦ by subst h; simp at hij
  simp [block_symBlockTridiag, hne, show ¬ (i.1 + 1 = j.1) by omega,
    show ¬ (j.1 + 1 = i.1) by omega]
/-- Every `symBlockTridiag` matrix is block tridiagonal. -/
theorem isBlockTridiagonal_symBlockTridiag [Zero R] (D : Fin n → Matrix (Fin m) (Fin m) R)
    (O : Fin (n - 1) → Matrix (Fin m) (Fin m) R) : IsBlockTridiagonal (symBlockTridiag D O) :=
  fun _ _ hij ↦ block_symBlockTridiag_of_one_lt D O hij
/-- `symBlockTridiag D O` is symmetric whenever every diagonal block `D i` is symmetric. -/
theorem isSymm_symBlockTridiag [Zero R] {D : Fin n → Matrix (Fin m) (Fin m) R}
    (hD : ∀ i : Fin n, (D i).IsSymm) (O : Fin (n - 1) → Matrix (Fin m) (Fin m) R) :
    (symBlockTridiag D O).IsSymm := by
  rw [isSymm_iff_block]; intro i j; by_cases heq : i = j
  · subst heq; simpa using (hD i).eq
  · by_cases hij : i.1 + 1 = j.1
    · rw [block_symBlockTridiag_of_add_one D O hij, block_symBlockTridiag_of_sub_one D O hij]
    · by_cases hji : j.1 + 1 = i.1
      · rw [block_symBlockTridiag_of_sub_one D O hji, block_symBlockTridiag_of_add_one D O hji,
          Matrix.transpose_transpose]
      · have hd : 1 < Int.natAbs ((i : ℤ) - j) := by
          have : i.1 ≠ j.1 := fun h ↦ heq (Fin.ext h); omega
        rw [block_symBlockTridiag_of_one_lt D O hd,
          block_symBlockTridiag_of_one_lt D O (by omega), Matrix.transpose_zero]
/-- Any symmetric block-tridiagonal matrix equals `symBlockTridiag` of its blocks. -/
theorem eq_symBlockTridiag_of_isSymm_of_isBlockTridiagonal [Zero R]
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R} (hS : S.IsSymm) (hT : IsBlockTridiagonal S) :
    S = symBlockTridiag (fun i ↦ block S i i)
      (fun i ↦ block S ⟨i.1, by have := i.isLt; omega⟩ ⟨i.1 + 1, by have := i.isLt; omega⟩) := by
  refine block_ext fun i j ↦ ?_; by_cases heq : i = j
  · subst heq; simp
  · by_cases hij : i.1 + 1 = j.1
    · rw [block_symBlockTridiag_of_add_one _ _ hij]
      simp [show (⟨i.1 + 1, by have := j.isLt; omega⟩ : Fin n) = j from Fin.ext hij]
    · by_cases hji : j.1 + 1 = i.1
      · rw [block_symBlockTridiag_of_sub_one _ _ hji]
        simp only [Fin.eta, show (⟨j.1 + 1, by have := i.isLt; omega⟩ : Fin n) = i from
          Fin.ext hji]
        exact (isSymm_block hS j i).symm
      · have hd : 1 < Int.natAbs ((i : ℤ) - j) := by
          have : i.1 ≠ j.1 := fun h ↦ heq (Fin.ext h); omega
        rw [hT i j hd, block_symBlockTridiag_of_one_lt _ _ hd]

end BlockTridiagonal

/-! ### 3. Block-diagonal, stair splittings, preconditioners, projections, and eigenpairs -/

section StairDefs
variable {n m : ℕ} {R : Type*}

/-- Block-diagonal part `D = \mathrm{block\text{-}diag}(S)`. -/
def blockDiagPart [Zero R] (S : Matrix (Fin n × Fin m) (Fin n × Fin m) R) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) R :=
  blockMatrix fun i j ↦ if i = j then block S i i else 0
theorem blockDiagPart_def [Zero R] (S : Matrix (Fin n × Fin m) (Fin n × Fin m) R) :
    blockDiagPart S = blockMatrix fun i j ↦ if i = j then block S i i else 0 := by rfl
@[simp, grind =] theorem block_blockDiagPart [Zero R]
    (S : Matrix (Fin n × Fin m) (Fin n × Fin m) R) (i j : Fin n) :
    block (blockDiagPart S) i j = if i = j then block S i i else 0 := by rfl

private def stairMatrixBy [Zero R] (p : ℕ → Prop) [DecidablePred p]
    (S : Matrix (Fin n × Fin m) (Fin n × Fin m) R) : Matrix (Fin n × Fin m) (Fin n × Fin m) R :=
  blockMatrix fun i j ↦
    if i = j ∨ (p i.1 ∧ Int.natAbs ((i : ℤ) - j) = 1) then block S i j else 0

/-- Left stair matrix `\Psi_l` (diagonal blocks and tridiagonal blocks with `Odd i.1`). -/
def stairLeftMatrix [Zero R] (S : Matrix (Fin n × Fin m) (Fin n × Fin m) R) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) R :=
  blockMatrix fun i j ↦
    if i = j ∨ (Odd i.1 ∧ Int.natAbs ((i : ℤ) - j) = 1) then block S i j else 0
theorem stairLeftMatrix_def [Zero R] (S : Matrix (Fin n × Fin m) (Fin n × Fin m) R) :
    stairLeftMatrix S = blockMatrix fun i j ↦
      if i = j ∨ (Odd i.1 ∧ Int.natAbs ((i : ℤ) - j) = 1) then block S i j else 0 := by rfl
@[simp, grind =] theorem block_stairLeftMatrix [Zero R]
    (S : Matrix (Fin n × Fin m) (Fin n × Fin m) R) (i j : Fin n) :
    block (stairLeftMatrix S) i j =
      if i = j ∨ (Odd i.1 ∧ Int.natAbs ((i : ℤ) - j) = 1) then block S i j else 0 := by rfl

/-- Right stair matrix `\Psi_r` (diagonal blocks and tridiagonal blocks with `Even i.1`). -/
def stairRightMatrix [Zero R] (S : Matrix (Fin n × Fin m) (Fin n × Fin m) R) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) R :=
  blockMatrix fun i j ↦
    if i = j ∨ (Even i.1 ∧ Int.natAbs ((i : ℤ) - j) = 1) then block S i j else 0
theorem stairRightMatrix_def [Zero R] (S : Matrix (Fin n × Fin m) (Fin n × Fin m) R) :
    stairRightMatrix S = blockMatrix fun i j ↦
      if i = j ∨ (Even i.1 ∧ Int.natAbs ((i : ℤ) - j) = 1) then block S i j else 0 := by rfl
@[simp, grind =] theorem block_stairRightMatrix [Zero R]
    (S : Matrix (Fin n × Fin m) (Fin n × Fin m) R) (i j : Fin n) :
    block (stairRightMatrix S) i j =
      if i = j ∨ (Even i.1 ∧ Int.natAbs ((i : ℤ) - j) = 1) then block S i j else 0 := by rfl

/-- Left stair splitting remainder `P_l = \Psi_l - S`. -/
def stairLeftSplit [Zero R] [Sub R] (S : Matrix (Fin n × Fin m) (Fin n × Fin m) R) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) R := stairLeftMatrix S - S
theorem stairLeftSplit_def [Zero R] [Sub R] (S : Matrix (Fin n × Fin m) (Fin n × Fin m) R) :
    stairLeftSplit S = stairLeftMatrix S - S := by rfl
@[simp, grind =] theorem block_stairLeftSplit [Zero R] [Sub R]
    (S : Matrix (Fin n × Fin m) (Fin n × Fin m) R) (i j : Fin n) :
    block (stairLeftSplit S) i j = block (stairLeftMatrix S) i j - block S i j := by rfl

/-- Right stair splitting remainder `P_r = \Psi_r - S`. -/
def stairRightSplit [Zero R] [Sub R] (S : Matrix (Fin n × Fin m) (Fin n × Fin m) R) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) R := stairRightMatrix S - S
theorem stairRightSplit_def [Zero R] [Sub R] (S : Matrix (Fin n × Fin m) (Fin n × Fin m) R) :
    stairRightSplit S = stairRightMatrix S - S := by rfl
@[simp, grind =] theorem block_stairRightSplit [Zero R] [Sub R]
    (S : Matrix (Fin n × Fin m) (Fin n × Fin m) R) (i j : Fin n) :
    block (stairRightSplit S) i j = block (stairRightMatrix S) i j - block S i j := by rfl

/-- Left stair iteration matrix `\Psi_l^{-1} P_l`. -/
noncomputable def stairLeftIter [CommRing R] (S : Matrix (Fin n × Fin m) (Fin n × Fin m) R) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) R := (stairLeftMatrix S)⁻¹ * stairLeftSplit S
theorem stairLeftIter_def [CommRing R] (S : Matrix (Fin n × Fin m) (Fin n × Fin m) R) :
    stairLeftIter S = (stairLeftMatrix S)⁻¹ * stairLeftSplit S := by rfl
/-- Right stair iteration matrix `\Psi_r^{-1} P_r`. -/
noncomputable def stairRightIter [CommRing R] (S : Matrix (Fin n × Fin m) (Fin n × Fin m) R) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) R := (stairRightMatrix S)⁻¹ * stairRightSplit S
theorem stairRightIter_def [CommRing R] (S : Matrix (Fin n × Fin m) (Fin n × Fin m) R) :
    stairRightIter S = (stairRightMatrix S)⁻¹ * stairRightSplit S := by rfl

/-- Additive stair preconditioner inverse `\Phi_{add}^{-1} = (\Psi_l^{-1} + \Psi_r^{-1}) / 2`. -/
noncomputable def addStairPrecondInv {K : Type*} [Field K]
    (S : Matrix (Fin n × Fin m) (Fin n × Fin m) K) : Matrix (Fin n × Fin m) (Fin n × Fin m) K :=
  ((2 : K)⁻¹) • ((stairLeftMatrix S)⁻¹ + (stairRightMatrix S)⁻¹)
theorem addStairPrecondInv_def {K : Type*} [Field K]
    (S : Matrix (Fin n × Fin m) (Fin n × Fin m) K) :
    addStairPrecondInv S = ((2 : K)⁻¹) • ((stairLeftMatrix S)⁻¹ + (stairRightMatrix S)⁻¹) := by rfl

/-- Symmetric stair preconditioner inverse `\Phi_{sym}^{-1} = \Psi_l^{-1} + \Psi_r^{-1} - D^{-1}`.
-/
noncomputable def symStairPrecondInv [CommRing R] (S : Matrix (Fin n × Fin m) (Fin n × Fin m) R) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) R :=
  (stairLeftMatrix S)⁻¹ + (stairRightMatrix S)⁻¹ - (blockDiagPart S)⁻¹
theorem symStairPrecondInv_def [CommRing R] (S : Matrix (Fin n × Fin m) (Fin n × Fin m) R) :
    symStairPrecondInv S =
      (stairLeftMatrix S)⁻¹ + (stairRightMatrix S)⁻¹ - (blockDiagPart S)⁻¹ := by
  rfl

/-- Symmetric stair splitting error matrix `\Phi_{sym}^{-1} P = I - \Phi_{sym}^{-1} S`. -/
noncomputable def symStairSplit [CommRing R] (S : Matrix (Fin n × Fin m) (Fin n × Fin m) R) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) R := 1 - symStairPrecondInv S * S
theorem symStairSplit_def [CommRing R] (S : Matrix (Fin n × Fin m) (Fin n × Fin m) R) :
    symStairSplit S = 1 - symStairPrecondInv S * S := by rfl

/-- Alternating block-sign matrix `J` (`+I` on `Even i.1`, `-I` on `Odd i.1`). -/
def stairAlternatingSign [Zero R] [One R] [Neg R] : Matrix (Fin n × Fin m) (Fin n × Fin m) R :=
  blockMatrix fun i j ↦ if i = j then (if Even i.1 then 1 else -1) else 0
theorem stairAlternatingSign_def [Zero R] [One R] [Neg R] :
    (stairAlternatingSign : Matrix (Fin n × Fin m) (Fin n × Fin m) R) =
      blockMatrix fun i j ↦ if i = j then (if Even i.1 then 1 else -1) else 0 := by rfl
@[simp, grind =] theorem block_stairAlternatingSign [Zero R] [One R] [Neg R] (i j : Fin n) :
    block (stairAlternatingSign : Matrix (Fin n × Fin m) (Fin n × Fin m) R) i j =
      if i = j then (if Even i.1 then 1 else -1) else 0 := by rfl

/-- Projection `v_e` retaining 1-based even blocks (`Odd p.1.1`). -/
def evenBlockVec [Zero R] (v : Fin n × Fin m → R) : Fin n × Fin m → R :=
  fun p ↦ if Odd p.1.1 then v p else 0
theorem evenBlockVec_def [Zero R] (v : Fin n × Fin m → R) :
    evenBlockVec v = fun p ↦ if Odd p.1.1 then v p else 0 := by rfl
@[simp, grind =] theorem evenBlockVec_apply [Zero R] (v : Fin n × Fin m → R) (p : Fin n × Fin m) :
    evenBlockVec v p = if Odd p.1.1 then v p else 0 := by rfl
@[simp, grind =] theorem blockVec_evenBlockVec [Zero R] (v : Fin n × Fin m → R) (i : Fin n) :
    blockVec (evenBlockVec v) i = if Odd i.1 then blockVec v i else 0 := by
  ext a; simp only [blockVec_apply, evenBlockVec_apply]; split_ifs <;> rfl

/-- Projection `v_o` retaining 1-based odd blocks (`Even p.1.1`). -/
def oddBlockVec [Zero R] (v : Fin n × Fin m → R) : Fin n × Fin m → R :=
  fun p ↦ if Even p.1.1 then v p else 0
theorem oddBlockVec_def [Zero R] (v : Fin n × Fin m → R) :
    oddBlockVec v = fun p ↦ if Even p.1.1 then v p else 0 := by rfl
@[simp, grind =] theorem oddBlockVec_apply [Zero R] (v : Fin n × Fin m → R) (p : Fin n × Fin m) :
    oddBlockVec v p = if Even p.1.1 then v p else 0 := by rfl
@[simp, grind =] theorem blockVec_oddBlockVec [Zero R] (v : Fin n × Fin m → R) (i : Fin n) :
    blockVec (oddBlockVec v) i = if Even i.1 then blockVec v i else 0 := by
  ext a; simp only [blockVec_apply, oddBlockVec_apply]; split_ifs <;> rfl

end StairDefs

section Eigenpair
variable {ι R : Type*}

/-- Predicate expressing that `(μ, v)` is an eigenpair of `A` (`v ≠ 0` and `A *ᵥ v = μ • v`). -/
@[expose] def IsEigenpair [Fintype ι] [NonUnitalNonAssocSemiring R]
    (A : Matrix ι ι R) (μ : R) (v : ι → R) : Prop := v ≠ 0 ∧ A *ᵥ v = μ • v
theorem isEigenpair_def [Fintype ι] [NonUnitalNonAssocSemiring R]
    (A : Matrix ι ι R) (μ : R) (v : ι → R) :
    IsEigenpair A μ v ↔ v ≠ 0 ∧ A *ᵥ v = μ • v := by exact Iff.rfl
@[simp, grind =] theorem isEigenpair_iff [Fintype ι] [NonUnitalNonAssocSemiring R]
    {A : Matrix ι ι R} {μ : R} {v : ι → R} :
    IsEigenpair A μ v ↔ v ≠ 0 ∧ A *ᵥ v = μ • v := by exact Iff.rfl
/-- The eigenvector of an eigenpair is nonzero. -/
theorem IsEigenpair.ne_zero [Fintype ι] [NonUnitalNonAssocSemiring R]
    {A : Matrix ι ι R} {μ : R} {v : ι → R} (h : IsEigenpair A μ v) : v ≠ 0 := h.1
/-- The eigenvector equation `A *ᵥ v = μ • v` of an eigenpair. -/
theorem IsEigenpair.mulVec_eq [Fintype ι] [NonUnitalNonAssocSemiring R]
    {A : Matrix ι ι R} {μ : R} {v : ι → R} (h : IsEigenpair A μ v) : A *ᵥ v = μ • v := h.2
/-- Similarity transformation `P * A * P⁻¹` preserves eigenpairs via `v ↦ P *ᵥ v`. -/
theorem IsEigenpair.conj_isUnit [Fintype ι] [DecidableEq ι] [CommRing R]
    {A P : Matrix ι ι R} (hP : IsUnit P) {μ : R} {v : ι → R}
    (h : IsEigenpair A μ v) : IsEigenpair (P * A * P⁻¹) μ (P *ᵥ v) := by
  refine ⟨fun hv ↦ h.ne_zero
    (Matrix.mulVec_injective_of_isUnit hP (hv.trans (Matrix.mulVec_zero P).symm)), ?_⟩
  calc (P * A * P⁻¹) *ᵥ (P *ᵥ v) = (P * A * (P⁻¹ * P)) *ᵥ v := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (P * A)]
    _ = μ • (P *ᵥ v) := by
        rw [Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hP), Matrix.mul_one,
          ← Matrix.mulVec_mulVec, h.mulVec_eq, Matrix.mulVec_smul]
/-- Similarity equivalence of eigenpairs under conjugation by a unit matrix `P`. -/
theorem isEigenpair_conj_isUnit_iff [Fintype ι] [DecidableEq ι] [CommRing R]
    {A P : Matrix ι ι R} (hP : IsUnit P) (μ : R) (v : ι → R) :
    IsEigenpair (P * A * P⁻¹) μ (P *ᵥ v) ↔ IsEigenpair A μ v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.conj_isUnit hP⟩
  have hinv := h.conj_isUnit (Matrix.isUnit_nonsing_inv_iff.mpr hP)
  have hmat : P⁻¹ * (P * A * P⁻¹) * P⁻¹⁻¹ = A := by let _ := hP.invertible; simp [Matrix.mul_assoc]
  have hvec : P⁻¹ *ᵥ (P *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hP),
      Matrix.one_mulVec]
  rwa [hmat, hvec] at hinv
/-- Inverse similarity transformation `P⁻¹ * A * P` preserves eigenpairs via `v ↦ P⁻¹ *ᵥ v`. -/
theorem IsEigenpair.inv_conj_isUnit [Fintype ι] [DecidableEq ι] [CommRing R]
    {A P : Matrix ι ι R} (hP : IsUnit P) {μ : R} {v : ι → R}
    (h : IsEigenpair A μ v) : IsEigenpair (P⁻¹ * A * P) μ (P⁻¹ *ᵥ v) := by
  let _ := hP.invertible; simpa using h.conj_isUnit (Matrix.isUnit_nonsing_inv_iff.mpr hP)
/-- Complementing an eigenpair: `(μ, v)` for `A` gives `(1 - μ, v)` for `1 - A`. -/
theorem IsEigenpair.one_sub [Fintype ι] [DecidableEq ι] [Ring R]
    {A : Matrix ι ι R} {μ : R} {v : ι → R} (h : IsEigenpair A μ v) :
    IsEigenpair (1 - A) (1 - μ) v :=
  ⟨h.ne_zero, by rw [Matrix.sub_mulVec, Matrix.one_mulVec, h.mulVec_eq, sub_smul, one_smul]⟩
/-- Intertwining eigenpairs of `B * A` and `A * B` via `v ↦ A *ᵥ v`. -/
theorem IsEigenpair.mul_left_mulVec [Fintype ι] [CommSemiring R]
    {A B : Matrix ι ι R} {μ : R} {v : ι → R} (h : IsEigenpair (B * A) μ v) (hAv : A *ᵥ v ≠ 0) :
    IsEigenpair (A * B) μ (A *ᵥ v) :=
  ⟨hAv, by calc (A * B) *ᵥ (A *ᵥ v) = (A * (B * A)) *ᵥ v := by rw [Matrix.mulVec_mulVec,
      Matrix.mul_assoc]
    _ = μ • (A *ᵥ v) := by rw [← Matrix.mulVec_mulVec, h.mulVec_eq, Matrix.mulVec_smul]⟩

end Eigenpair

/-! ### 4. Algebraic splitting, transpose, and inverse identities -/

section StairAlgebra
variable {n m : ℕ} {R : Type*}

private lemma parity_flip_of_natAbs_sub_eq_one {p : ℕ → Prop}
    (hp : ∀ a : ℕ, p (a + 1) ↔ ¬ p a) {a b : ℕ} (h : Int.natAbs ((a : ℤ) - b) = 1) :
    p a ↔ ¬ p b := by
  rcases (by omega : a = b + 1 ∨ b = a + 1) with rfl | rfl
  · exact hp b
  · exact (not_iff_comm.mp (hp a).symm).symm

/-- Left stair splitting identity `\Psi_l - P_l = S`. -/
theorem stairLeftMatrix_sub_stairLeftSplit [AddCommGroup R]
    (S : Matrix (Fin n × Fin m) (Fin n × Fin m) R) :
    stairLeftMatrix S - stairLeftSplit S = S := sub_sub_cancel (stairLeftMatrix S) S
/-- Right stair splitting identity `\Psi_r - P_r = S`. -/
theorem stairRightMatrix_sub_stairRightSplit [AddCommGroup R]
    (S : Matrix (Fin n × Fin m) (Fin n × Fin m) R) :
    stairRightMatrix S - stairRightSplit S = S := sub_sub_cancel (stairRightMatrix S) S

/-- For block-tridiagonal `S`, `\Psi_l + \Psi_r - D = S`. -/
theorem stairLeftMatrix_add_stairRightMatrix_sub_blockDiagPart [AddCommGroup R]
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R} (hT : IsBlockTridiagonal S) :
    stairLeftMatrix S + stairRightMatrix S - blockDiagPart S = S := block_ext fun i j ↦ by
  rw [block_sub, block_add, block_stairLeftMatrix, block_stairRightMatrix, block_blockDiagPart]
  by_cases heq : i = j
  · subst heq; simp
  · by_cases hadj : Int.natAbs ((i : ℤ) - j) = 1
    · rcases Nat.even_or_odd i.1 with he | ho
      · simp [heq, he, Nat.not_odd_iff_even.mpr he, hadj]
      · simp [heq, ho, Nat.not_even_iff_odd.mpr ho, hadj]
    · simp [heq, hadj, hT i j (by have : i.1 ≠ j.1 := fun h ↦ heq (Fin.ext h); omega)]

/-- For block-tridiagonal `S`, `D - \Psi_l = P_r`. -/
theorem blockDiagPart_sub_stairLeftMatrix [AddCommGroup R]
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R} (hT : IsBlockTridiagonal S) :
    blockDiagPart S - stairLeftMatrix S = stairRightSplit S := by
  have h := stairLeftMatrix_add_stairRightMatrix_sub_blockDiagPart hT; rw [stairRightSplit_def]
  calc blockDiagPart S - stairLeftMatrix S
      = stairRightMatrix S - (stairLeftMatrix S + stairRightMatrix S - blockDiagPart S) := by abel
    _ = stairRightMatrix S - S := by rw [h]
/-- For block-tridiagonal `S`, `D - \Psi_r = P_l`. -/
theorem blockDiagPart_sub_stairRightMatrix [AddCommGroup R]
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R} (hT : IsBlockTridiagonal S) :
    blockDiagPart S - stairRightMatrix S = stairLeftSplit S := by
  have h := stairLeftMatrix_add_stairRightMatrix_sub_blockDiagPart hT; rw [stairLeftSplit_def]
  calc blockDiagPart S - stairRightMatrix S
      = stairLeftMatrix S - (stairLeftMatrix S + stairRightMatrix S - blockDiagPart S) := by abel
    _ = stairLeftMatrix S - S := by rw [h]

/-- Transposing the block-diagonal part gives the block-diagonal part of the transpose. -/
theorem blockDiagPart_transpose [Zero R] (S : Matrix (Fin n × Fin m) (Fin n × Fin m) R) :
    (blockDiagPart S)ᵀ = blockDiagPart Sᵀ := block_ext fun i j ↦ by
  rw [block_transpose, block_blockDiagPart, block_blockDiagPart]
  by_cases heq : i = j <;> simp [heq, Ne.symm]
/-- Symmetry of `S` implies symmetry of `blockDiagPart S`. -/
theorem isSymm_blockDiagPart [Zero R] {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R}
    (hS : S.IsSymm) : (blockDiagPart S).IsSymm := by
  rw [Matrix.IsSymm, blockDiagPart_transpose, hS.eq]
/-- Transposing `stairLeftMatrix S` gives `stairRightMatrix Sᵀ`. -/
theorem stairLeftMatrix_transpose_eq [Zero R] (S : Matrix (Fin n × Fin m) (Fin n × Fin m) R) :
    (stairLeftMatrix S)ᵀ = stairRightMatrix Sᵀ := block_ext fun i j ↦ by
  rw [block_transpose, block_stairLeftMatrix, block_stairRightMatrix, block_transpose]
  by_cases heq : i = j
  · subst heq; simp
  · by_cases hadj : Int.natAbs ((i : ℤ) - j) = 1
    · have hadj' : Int.natAbs ((j : ℤ) - i) = 1 := by omega
      have hpar := parity_flip_of_natAbs_sub_eq_one (p := Odd) (fun _ ↦ Nat.odd_add_one) hadj'
      simp only [heq, Ne.symm heq, false_or, hadj, hadj', and_true, hpar, Nat.not_odd_iff_even]
      split_ifs <;> simp
    · simp [heq, Ne.symm heq, hadj, show Int.natAbs ((j : ℤ) - i) ≠ 1 by omega]
/-- For symmetric `S`, `(stairLeftMatrix S)ᵀ = stairRightMatrix S`. -/
theorem stairLeftMatrix_transpose [Zero R] {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R}
    (hS : S.IsSymm) : (stairLeftMatrix S)ᵀ = stairRightMatrix S := by
  rw [stairLeftMatrix_transpose_eq, hS.eq]
/-- For symmetric `S`, `(stairRightMatrix S)ᵀ = stairLeftMatrix S`. -/
theorem stairRightMatrix_transpose [Zero R] {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R}
    (hS : S.IsSymm) : (stairRightMatrix S)ᵀ = stairLeftMatrix S := by
  simpa only [Matrix.transpose_transpose] using (congrArg (·ᵀ) (stairLeftMatrix_transpose hS)).symm
/-- For symmetric `S`, `(stairLeftSplit S)ᵀ = stairRightSplit S`. -/
theorem stairLeftSplit_transpose [AddGroup R] {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R}
    (hS : S.IsSymm) : (stairLeftSplit S)ᵀ = stairRightSplit S := by
  rw [stairLeftSplit_def, Matrix.transpose_sub, stairLeftMatrix_transpose hS, hS.eq,
    stairRightSplit_def]

/-- `blockDiagPart S` is a unit iff every diagonal block `block S i i` is a unit. -/
theorem isUnit_blockDiagPart_iff [Semiring R] (S : Matrix (Fin n × Fin m) (Fin n × Fin m) R) :
    IsUnit (blockDiagPart S) ↔ ∀ i : Fin n, IsUnit (block S i i) := by
  refine ⟨fun ⟨u, hu⟩ i ↦ ?_, fun h ↦ ?_⟩
  · have huv : blockDiagPart S * (↑(u⁻¹) : Matrix (Fin n × Fin m) (Fin n × Fin m) R) = 1 := by
      rw [← hu]; exact u.mul_inv
    have hvu : (↑(u⁻¹) : Matrix (Fin n × Fin m) (Fin n × Fin m) R) * blockDiagPart S = 1 := by
      rw [← hu]; exact u.inv_mul
    exact ⟨⟨block S i i, block (↑(u⁻¹)) i i,
      by simpa [Finset.sum_eq_single i] using congrArg (fun M ↦ block M i i) huv,
      by simpa [Finset.sum_eq_single i] using congrArg (fun M ↦ block M i i) hvu⟩, rfl⟩
  · let u := fun i ↦ (h i).unit
    have hmul : ∀ (f g : Fin n → Matrix (Fin m) (Fin m) R), (∀ i, f i * g i = 1) →
        blockMatrix (fun i j ↦ if i = j then f i else 0) *
          blockMatrix (fun i j ↦ if i = j then g i else 0) = 1 := fun f g hfg ↦ by
      rw [blockMatrix_diag_mul, ← blockMatrix_one]
      refine congrArg blockMatrix (funext₂ fun i j ↦ ?_); by_cases hij : i = j <;> simp [hij, hfg]
    exact ⟨⟨blockDiagPart S, blockMatrix (fun i j ↦ if i = j then ↑((u i)⁻¹) else 0),
      hmul _ _ (fun i ↦ by rw [← (h i).unit_spec]; exact (u i).mul_inv),
      hmul _ _ (fun i ↦ by rw [← (h i).unit_spec]; exact (u i).inv_mul)⟩, rfl⟩

/-- Explicit block-diagonal inverse `(blockDiagPart S)⁻¹` when all diagonal blocks are units. -/
theorem inv_blockDiagPart [CommRing R] {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) :
    (blockDiagPart S)⁻¹ = blockMatrix fun i j ↦ if i = j then (block S i i)⁻¹ else 0 := by
  refine Matrix.inv_eq_right_inv ?_; rw [blockDiagPart_def, blockMatrix_diag_mul, ← blockMatrix_one]
  refine congrArg blockMatrix (funext₂ fun i j ↦ ?_); by_cases hij : i = j
  · subst hij; simp [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hD i))]
  · simp [hij]
/-- Block formula for `(blockDiagPart S)⁻¹` when all diagonal blocks are units. -/
theorem block_inv_blockDiagPart [CommRing R] {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (i j : Fin n) :
    block (blockDiagPart S)⁻¹ i j = if i = j then (block S i i)⁻¹ else 0 := by
  rw [inv_blockDiagPart hD, block_blockMatrix]

private lemma stair_inv_mul_of_parity [CommRing R] (p : ℕ → Prop) [DecidablePred p]
    (hp : ∀ a : ℕ, p (a + 1) ↔ ¬ p a) (S : Matrix (Fin n × Fin m) (Fin n × Fin m) R)
    (hD : ∀ i : Fin n, IsUnit (block S i i)) :
    let D := blockDiagPart S; let Ψ := stairMatrixBy p S
    Ψ * (D⁻¹ * (2 • D - Ψ) * D⁻¹) = 1 ∧ (D⁻¹ * (2 • D - Ψ) * D⁻¹) * Ψ = 1 := by
  intro D Ψ; set E := Ψ - D; have hΨ : Ψ = D + E := by simp only [E]; abel
  have hdetD := (Matrix.isUnit_iff_isUnit_det D).mp ((isUnit_blockDiagPart_iff S).mpr hD)
  have hDDinv := Matrix.mul_nonsing_inv D hdetD; have hDinvD := Matrix.nonsing_inv_mul D hdetD
  have hE : ∀ i j : Fin n, ¬ (p i.1 ∧ ¬ p j.1) → block E i j = 0 := fun i j h ↦ by
    rw [block_sub, block_blockDiagPart]; dsimp [E, Ψ, stairMatrixBy]
    by_cases heq : i = j
    · subst heq; simp
    · by_cases hadj : Int.natAbs ((i : ℤ) - j) = 1
      · have hnot : ¬ p i.1 := fun hi ↦ h ⟨hi, (parity_flip_of_natAbs_sub_eq_one hp hadj).mp hi⟩
        simp [heq, hnot]
      · simp [heq, hadj]
  have hEDE : E * D⁻¹ * E = 0 := block_ext fun i k ↦ by
    rw [block_mul, block_zero]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [block_mul, Finset.sum_eq_single j _ (by simp)]
    · by_cases hpj : p j.1
      · simp [hE i j (fun h ↦ h.2 hpj)]
      · simp [hE j k (fun h ↦ hpj h.1)]
    · intro l _ hlj; rw [block_inv_blockDiagPart hD l j, ite_eq_right hlj, Matrix.mul_zero]
  have hV : D⁻¹ * (2 • D - Ψ) * D⁻¹ = D⁻¹ - D⁻¹ * E * D⁻¹ := by
    rw [show 2 • D - Ψ = D - E by rw [hΨ, two_smul]; abel]
    simp only [Matrix.mul_sub, Matrix.sub_mul, hDinvD, Matrix.one_mul]
  rw [hV, hΨ]; refine ⟨?_, ?_⟩
  · simp only [Matrix.add_mul, Matrix.mul_sub, ← Matrix.mul_assoc, hDDinv, Matrix.one_mul, hEDE,
      Matrix.zero_mul]; abel
  · simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_assoc, hDinvD, Matrix.mul_one]
    rw [← Matrix.mul_assoc E D⁻¹ E, hEDE, Matrix.mul_zero]; abel

private lemma isUnit_stairMatrixBy_iff [CommRing R] (p : ℕ → Prop) [DecidablePred p]
    (hp : ∀ a : ℕ, p (a + 1) ↔ ¬ p a) (S : Matrix (Fin n × Fin m) (Fin n × Fin m) R) :
    IsUnit (stairMatrixBy p S) ↔ ∀ i : Fin n, IsUnit (block S i i) := by
  refine ⟨fun ⟨u, hu⟩ i ↦ ?_, fun h ↦ ?_⟩
  · have hdiag : block (stairMatrixBy p S) i i = block S i i := by simp [stairMatrixBy]
    by_cases hpi : p i.1
    · have hl : block (↑(u⁻¹)) i i * block S i i = 1 := by
        have hblk := congrArg (fun X ↦ block X i i) (by rw [← hu]; exact u.inv_mul :
          (↑(u⁻¹) : Matrix (Fin n × Fin m) (Fin n × Fin m) R) * stairMatrixBy p S = 1)
        rw [block_mul, Finset.sum_eq_single i (fun k _ hk ↦ ?_) (by simp), hdiag, block_one,
          ite_eq_left rfl] at hblk; · exact hblk
        dsimp [stairMatrixBy]; by_cases hadj : Int.natAbs ((k : ℤ) - i) = 1
        · simp [hk, mt (parity_flip_of_natAbs_sub_eq_one hp hadj).mp (not_not.mpr hpi)]
        · simp [hk, hadj]
      exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse hl)
    · have hr : block S i i * block (↑(u⁻¹)) i i = 1 := by
        have hblk := congrArg (fun X ↦ block X i i) (by rw [← hu]; exact u.mul_inv :
          stairMatrixBy p S * (↑(u⁻¹) : Matrix (Fin n × Fin m) (Fin n × Fin m) R) = 1)
        rw [block_mul, Finset.sum_eq_single i (fun k _ hk ↦ ?_) (by simp), hdiag, block_one,
          ite_eq_left rfl] at hblk; · exact hblk
        dsimp [stairMatrixBy]; simp [hk.symm, hpi]
      exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse hr)
  · have hmul := stair_inv_mul_of_parity p hp S h
    exact ⟨⟨stairMatrixBy p S, _, hmul.1, hmul.2⟩, rfl⟩

/-- `stairLeftMatrix S` is a unit iff every diagonal block `block S i i` is a unit. -/
theorem isUnit_stairLeftMatrix_iff [CommRing R] (S : Matrix (Fin n × Fin m) (Fin n × Fin m) R) :
    IsUnit (stairLeftMatrix S) ↔ ∀ i : Fin n, IsUnit (block S i i) :=
  isUnit_stairMatrixBy_iff Odd (fun _ ↦ Nat.odd_add_one) S
/-- `stairRightMatrix S` is a unit iff every diagonal block `block S i i` is a unit. -/
theorem isUnit_stairRightMatrix_iff [CommRing R] (S : Matrix (Fin n × Fin m) (Fin n × Fin m) R) :
    IsUnit (stairRightMatrix S) ↔ ∀ i : Fin n, IsUnit (block S i i) :=
  isUnit_stairMatrixBy_iff Even (fun _ ↦ Nat.even_add_one) S
/-- Explicit inverse `\Psi_l^{-1} = D^{-1}(2D - \Psi_l)D^{-1}` for unit diagonal blocks. -/
theorem inv_stairLeftMatrix [CommRing R] {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) :
    (stairLeftMatrix S)⁻¹ =
      (blockDiagPart S)⁻¹ * (2 • blockDiagPart S - stairLeftMatrix S) * (blockDiagPart S)⁻¹ :=
  Matrix.inv_eq_right_inv (stair_inv_mul_of_parity Odd (fun _ ↦ Nat.odd_add_one) S hD).1
/-- Explicit inverse `\Psi_r^{-1} = D^{-1}(2D - \Psi_r)D^{-1}` for unit diagonal blocks. -/
theorem inv_stairRightMatrix [CommRing R] {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) :
    (stairRightMatrix S)⁻¹ =
      (blockDiagPart S)⁻¹ * (2 • blockDiagPart S - stairRightMatrix S) * (blockDiagPart S)⁻¹ :=
  Matrix.inv_eq_right_inv (stair_inv_mul_of_parity Even (fun _ ↦ Nat.even_add_one) S hD).1
/-- For symmetric `S`, `(\Psi_l^{-1})^T = \Psi_r^{-1}`. -/
theorem inv_stairLeftMatrix_transpose [CommRing R]
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R} (hS : S.IsSymm) :
    (stairLeftMatrix S)⁻¹ᵀ = (stairRightMatrix S)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, stairLeftMatrix_transpose hS]
/-- For symmetric `S`, `(\Psi_l^{-1} P_l)^T = P_r \Psi_r^{-1}`. -/
theorem stairLeftIter_transpose [CommRing R]
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R} (hS : S.IsSymm) :
    (stairLeftIter S)ᵀ = stairRightSplit S * (stairRightMatrix S)⁻¹ := by
  rw [stairLeftIter_def, Matrix.transpose_mul, stairLeftSplit_transpose hS,
    inv_stairLeftMatrix_transpose hS]
/-- Identity `D^{-1} P_r = (\Psi_l^{-1} - D^{-1}) \Psi_l`. -/
theorem inv_blockDiagPart_mul_stairRightSplit [CommRing R]
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S) :
    (blockDiagPart S)⁻¹ * stairRightSplit S =
      ((stairLeftMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairLeftMatrix S := by
  rw [← blockDiagPart_sub_stairLeftMatrix hT, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
      ((isUnit_stairLeftMatrix_iff S).mpr hD)),
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
      ((isUnit_blockDiagPart_iff S).mpr hD))]
/-- Identity `D^{-1} P_l = (\Psi_r^{-1} - D^{-1}) \Psi_r`. -/
theorem inv_blockDiagPart_mul_stairLeftSplit [CommRing R]
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S) :
    (blockDiagPart S)⁻¹ * stairLeftSplit S =
      ((stairRightMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairRightMatrix S := by
  rw [← blockDiagPart_sub_stairRightMatrix hT, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
      ((isUnit_stairRightMatrix_iff S).mpr hD)),
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
      ((isUnit_blockDiagPart_iff S).mpr hD))]

private lemma inv_sub_inv_blockDiagPart [CommRing R]
    {S M : Matrix (Fin n × Fin m) (Fin n × Fin m) R} (hD : ∀ i : Fin n, IsUnit (block S i i))
    (hinv : M⁻¹ = (blockDiagPart S)⁻¹ * (2 • blockDiagPart S - M) * (blockDiagPart S)⁻¹) :
    M⁻¹ - (blockDiagPart S)⁻¹ =
      (blockDiagPart S)⁻¹ * (blockDiagPart S - M) * (blockDiagPart S)⁻¹ := by
  have hdetD := (Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_blockDiagPart_iff S).mpr hD)
  rw [hinv, show 2 • blockDiagPart S - M = blockDiagPart S + (blockDiagPart S - M) by
      rw [two_smul]; abel, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdetD, Matrix.mul_one, add_sub_cancel_left]
/-- Identity `\Psi_r^{-1} - D^{-1} = D^{-1} P_l D^{-1}`. -/
theorem inv_stairRightMatrix_sub_inv_blockDiagPart [CommRing R]
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S) :
    (stairRightMatrix S)⁻¹ - (blockDiagPart S)⁻¹ =
      (blockDiagPart S)⁻¹ * stairLeftSplit S * (blockDiagPart S)⁻¹ := by
  rw [inv_sub_inv_blockDiagPart hD (inv_stairRightMatrix hD), blockDiagPart_sub_stairRightMatrix hT]

end StairAlgebra

/-! ### 5. Alternating sign and symmetric preconditioner identities -/

section AlternatingSign
variable {n m : ℕ} {R : Type*}

/-- `stairAlternatingSign` is symmetric. -/
theorem isSymm_stairAlternatingSign [Zero R] [One R] [Neg R] :
    (stairAlternatingSign : Matrix (Fin n × Fin m) (Fin n × Fin m) R).IsSymm := by
  rw [isSymm_iff_block]; intro i j; rw [block_stairAlternatingSign, block_stairAlternatingSign]
  by_cases hij : i = j
  · subst hij; split_ifs <;> simp [Matrix.transpose_neg]
  · simp [hij, Ne.symm hij]
/-- `stairAlternatingSign` is an involution: `J * J = 1`. -/
theorem stairAlternatingSign_mul_self [Ring R] :
    (stairAlternatingSign : Matrix (Fin n × Fin m) (Fin n × Fin m) R) *
      stairAlternatingSign = 1 := by
  rw [stairAlternatingSign_def, blockMatrix_diag_mul, ← blockMatrix_one]
  congr 1; ext i j a b; by_cases hij : i = j <;> split_ifs <;> simp [*]
/-- `stairAlternatingSign` is a unit. -/
theorem isUnit_stairAlternatingSign [Ring R] :
    IsUnit (stairAlternatingSign : Matrix (Fin n × Fin m) (Fin n × Fin m) R) :=
  ⟨⟨stairAlternatingSign, stairAlternatingSign,
    stairAlternatingSign_mul_self, stairAlternatingSign_mul_self⟩, rfl⟩
/-- `stairAlternatingSign` commutes with `blockDiagPart S`. -/
theorem stairAlternatingSign_mul_blockDiagPart [Ring R]
    (S : Matrix (Fin n × Fin m) (Fin n × Fin m) R) :
    stairAlternatingSign * blockDiagPart S = blockDiagPart S * stairAlternatingSign := by
  rw [stairAlternatingSign_def, blockDiagPart_def, blockMatrix_diag_mul, blockMatrix_diag_mul]
  congr 1; ext i j a b; by_cases hij : i = j <;> split_ifs <;> simp [hij]
/-- `stairAlternatingSign` commutes with `(blockDiagPart S)⁻¹`. -/
theorem stairAlternatingSign_mul_inv_blockDiagPart [CommRing R]
    (S : Matrix (Fin n × Fin m) (Fin n × Fin m) R) :
    stairAlternatingSign * (blockDiagPart S)⁻¹ = (blockDiagPart S)⁻¹ * stairAlternatingSign := by
  by_cases hD : ∀ i : Fin n, IsUnit (block S i i)
  · rw [inv_blockDiagPart hD, stairAlternatingSign_def, blockMatrix_diag_mul, blockMatrix_diag_mul]
    congr 1; ext i j a b; by_cases hij : i = j <;> split_ifs <;> simp [hij]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ (by
      rw [← Matrix.isUnit_iff_isUnit_det, isUnit_blockDiagPart_iff]; exact hD),
      Matrix.mul_zero, Matrix.zero_mul]
/-- Alternating-sign conjugation identity `J * S * J = 2 • D - S` for block-tridiagonal `S`. -/
theorem stairAlternatingSign_conj_eq [Ring R]
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R} (hT : IsBlockTridiagonal S) :
    stairAlternatingSign * S * stairAlternatingSign = 2 • blockDiagPart S - S := by
  refine block_ext fun i j ↦ ?_
  rw [block_mul, Finset.sum_eq_single j _ (by simp), block_mul, Finset.sum_eq_single i _ (by simp),
    block_sub, block_smul, block_blockDiagPart, block_stairAlternatingSign,
    block_stairAlternatingSign]
  · by_cases heq : i = j
    · subst heq; rw [ite_eq_left rfl, ite_eq_left rfl, two_smul, add_sub_cancel_right]
      split_ifs <;> simp
    · by_cases hadj : Int.natAbs ((i : ℤ) - j) = 1
      · rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right heq, smul_zero, zero_sub]
        have hpar := parity_flip_of_natAbs_sub_eq_one (p := Even) (fun _ ↦ Nat.even_add_one) hadj
        by_cases hei : Even i.1
        · simp [hei, hpar.mp hei]
        · simp [hei, not_not.mp ((not_congr hpar).mp hei)]
      · simp [heq, hT i j (by have : i.1 ≠ j.1 := fun h ↦ heq (Fin.ext h); omega)]
  · intro k _ hki; simp [hki.symm]
  · intro k _ hkj; simp [hkj]
/-- Closed-form representation `\Phi_{sym}^{-1} = D^{-1} (2 D - S) D^{-1}`. -/
theorem symStairPrecondInv_eq [CommRing R]
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S) :
    symStairPrecondInv S =
      (blockDiagPart S)⁻¹ * (2 • blockDiagPart S - S) * (blockDiagPart S)⁻¹ := by
  have hdetD := (Matrix.isUnit_iff_isUnit_det _).mp ((isUnit_blockDiagPart_iff S).mpr hD)
  have hsplit := stairLeftMatrix_add_stairRightMatrix_sub_blockDiagPart hT
  rw [symStairPrecondInv_def, inv_stairLeftMatrix hD, inv_stairRightMatrix hD]
  conv_lhs => arg 2; rw [← Matrix.mul_one (blockDiagPart S)⁻¹, ← Matrix.mul_nonsing_inv _ hdetD,
    ← Matrix.mul_assoc (blockDiagPart S)⁻¹ (blockDiagPart S) _]
  simp only [← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.sub_mul, ← Matrix.mul_sub]
  rw [show (2 • blockDiagPart S - stairLeftMatrix S) + (2 • blockDiagPart S - stairRightMatrix S) -
      blockDiagPart S = 2 • blockDiagPart S - S by
    rw [show 2 • blockDiagPart S - S = 2 • blockDiagPart S -
      (stairLeftMatrix S + stairRightMatrix S - blockDiagPart S) by rw [hsplit]]
    simp only [two_smul]; abel]
/-- Alternating-sign conjugation formula `\Phi_{sym}^{-1} = D^{-1} J S J D^{-1}`. -/
theorem symStairPrecondInv_eq_conj [CommRing R]
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S) :
    symStairPrecondInv S =
      (blockDiagPart S)⁻¹ * stairAlternatingSign * S * stairAlternatingSign *
        (blockDiagPart S)⁻¹ := by
  rw [symStairPrecondInv_eq hD hT, ← stairAlternatingSign_conj_eq hT]; simp only [Matrix.mul_assoc]
/-- The symmetric stair preconditioner inverse `\Phi_{sym}^{-1}` is symmetric when `S` is. -/
theorem isSymm_symStairPrecondInv [CommRing R]
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R} (hS : S.IsSymm) :
    (symStairPrecondInv S).IsSymm := by
  rw [Matrix.IsSymm, symStairPrecondInv_def, Matrix.transpose_sub, Matrix.transpose_add,
    inv_stairLeftMatrix_transpose hS, Matrix.transpose_nonsing_inv, stairRightMatrix_transpose hS,
    Matrix.transpose_nonsing_inv, (isSymm_blockDiagPart hS).eq, add_comm]
/-- The additive stair preconditioner inverse `\Phi_{add}^{-1}` is symmetric when `S` is. -/
theorem isSymm_addStairPrecondInv {K : Type*} [Field K]
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) K} (hS : S.IsSymm) :
    (addStairPrecondInv S).IsSymm := by
  rw [Matrix.IsSymm, addStairPrecondInv_def, Matrix.transpose_smul, Matrix.transpose_add,
    inv_stairLeftMatrix_transpose hS, Matrix.transpose_nonsing_inv, stairRightMatrix_transpose hS,
    add_comm]

end AlternatingSign

/-! ### 6. Even/odd block-vector projections and stair operator actions -/

section BlockVecProjections
variable {n m : ℕ} {R : Type*}

@[simp, grind =] theorem evenBlockVec_zero [Zero R] :
    evenBlockVec (0 : Fin n × Fin m → R) = 0 := by ext p; simp
@[simp, grind =] theorem oddBlockVec_zero [Zero R] :
    oddBlockVec (0 : Fin n × Fin m → R) = 0 := by ext p; simp
@[simp, grind =] theorem evenBlockVec_evenBlockVec [Zero R] (v : Fin n × Fin m → R) :
    evenBlockVec (evenBlockVec v) = evenBlockVec v := by ext p; by_cases h : Odd p.1.1 <;> simp [h]
@[simp, grind =] theorem oddBlockVec_oddBlockVec [Zero R] (v : Fin n × Fin m → R) :
    oddBlockVec (oddBlockVec v) = oddBlockVec v := by ext p; by_cases h : Even p.1.1 <;> simp [h]
@[simp, grind =] theorem evenBlockVec_oddBlockVec [Zero R] (v : Fin n × Fin m → R) :
    evenBlockVec (oddBlockVec v) = 0 := by
  ext p; by_cases h : Odd p.1.1 <;> simp [h, Nat.not_even_iff_odd.mpr]
@[simp, grind =] theorem oddBlockVec_evenBlockVec [Zero R] (v : Fin n × Fin m → R) :
    oddBlockVec (evenBlockVec v) = 0 := by
  ext p; by_cases h : Even p.1.1 <;> simp [h, Nat.not_odd_iff_even.mpr]
@[simp, grind =] theorem evenBlockVec_add [AddZeroClass R] (u v : Fin n × Fin m → R) :
    evenBlockVec (u + v) = evenBlockVec u + evenBlockVec v := by
  ext p; by_cases h : Odd p.1.1 <;> simp [h]
@[simp, grind =] theorem oddBlockVec_add [AddZeroClass R] (u v : Fin n × Fin m → R) :
    oddBlockVec (u + v) = oddBlockVec u + oddBlockVec v := by
  ext p; by_cases h : Even p.1.1 <;> simp [h]
@[simp, grind =] theorem evenBlockVec_smul {S : Type*} [Zero R] [SMulZeroClass S R]
    (c : S) (v : Fin n × Fin m → R) : evenBlockVec (c • v) = c • evenBlockVec v := by
  ext p; by_cases h : Odd p.1.1 <;> simp [h]
@[simp, grind =] theorem oddBlockVec_smul {S : Type*} [Zero R] [SMulZeroClass S R]
    (c : S) (v : Fin n × Fin m → R) : oddBlockVec (c • v) = c • oddBlockVec v := by
  ext p; by_cases h : Even p.1.1 <;> simp [h]
@[simp, grind =] theorem evenBlockVec_add_oddBlockVec [AddZeroClass R]
    (v : Fin n × Fin m → R) : evenBlockVec v + oddBlockVec v = v := by
  ext p; simp only [Pi.add_apply, evenBlockVec_apply, oddBlockVec_apply]
  rcases Nat.even_or_odd p.1.1 with he | ho
  · simp [he, Nat.not_odd_iff_even.mpr he]
  · simp [ho, Nat.not_even_iff_odd.mpr ho]
@[simp, grind =] theorem evenBlockVec_eq_zero_and_oddBlockVec_eq_zero [AddZeroClass R]
    {v : Fin n × Fin m → R} : evenBlockVec v = 0 ∧ oddBlockVec v = 0 ↔ v = 0 :=
  ⟨fun ⟨he, ho⟩ ↦ by rw [← evenBlockVec_add_oddBlockVec v, he, ho, zero_add], fun h ↦ by simp [h]⟩

/-- `evenBlockVec u` and `oddBlockVec v` are orthogonal under `⬝ᵥ`. -/
theorem dotProduct_evenBlockVec_oddBlockVec [NonUnitalNonAssocSemiring R]
    (u v : Fin n × Fin m → R) : evenBlockVec u ⬝ᵥ oddBlockVec v = 0 := by
  rw [dotProduct_eq_sum_blockVec]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  rcases Nat.even_or_odd i.1 with he | ho
  · simp [Nat.not_odd_iff_even.mpr he]
  · simp [Nat.not_even_iff_odd.mpr ho]
/-- `J *ᵥ v_e = -v_e`. -/
theorem stairAlternatingSign_mulVec_evenBlockVec [Ring R] (v : Fin n × Fin m → R) :
    stairAlternatingSign *ᵥ evenBlockVec v = -evenBlockVec v := blockVec_ext_iff.mpr fun i ↦ by
  rw [blockVec_mulVec, Finset.sum_eq_single i _ (by simp), blockVec_neg,
    block_stairAlternatingSign, ite_eq_left rfl, blockVec_evenBlockVec]
  · rcases Nat.even_or_odd i.1 with he | ho
    · simp [he, Nat.not_odd_iff_even.mpr he]
    · simp [ho, Nat.not_even_iff_odd.mpr ho, Matrix.neg_mulVec]
  · intro j _ hji; simp [hji.symm]
/-- `J *ᵥ v_o = v_o`. -/
theorem stairAlternatingSign_mulVec_oddBlockVec [Ring R] (v : Fin n × Fin m → R) :
    stairAlternatingSign *ᵥ oddBlockVec v = oddBlockVec v := blockVec_ext_iff.mpr fun i ↦ by
  rw [blockVec_mulVec, Finset.sum_eq_single i _ (by simp), block_stairAlternatingSign,
    ite_eq_left rfl, blockVec_oddBlockVec]
  · rcases Nat.even_or_odd i.1 with he | ho
    · simp [he]
    · simp [Nat.not_even_iff_odd.mpr ho]
  · intro j _ hji; simp [hji.symm]

private lemma block_stairMatrixBy_sub_eq_zero_of_row [Ring R] (p : ℕ → Prop) [DecidablePred p]
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R} (hT : IsBlockTridiagonal S)
    {i : Fin n} (j : Fin n) (hi : p i.1) : block (stairMatrixBy p S - S) i j = 0 := by
  rw [block_sub]; dsimp [stairMatrixBy]; by_cases heq : i = j
  · subst heq; simp
  · by_cases hadj : Int.natAbs ((i : ℤ) - j) = 1
    · simp [hi, hadj]
    · simp [heq, hadj, hT i j (by have : i.1 ≠ j.1 := fun h ↦ heq (Fin.ext h); omega)]

private lemma stairSplit_mulVec_eq_zero [Ring R] (p : ℕ → Prop) [DecidablePred p]
    (hp : ∀ a : ℕ, p (a + 1) ↔ ¬ p a) {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R}
    (hT : IsBlockTridiagonal S) {v : Fin n × Fin m → R}
    (hv : ∀ j : Fin n, p j.1 → blockVec v j = 0) : (stairMatrixBy p S - S) *ᵥ v = 0 := by
  refine blockVec_ext_iff.mpr fun i ↦ ?_; rw [blockVec_mulVec, blockVec_zero]
  refine Finset.sum_eq_zero fun j _ ↦ ?_; by_cases hpj : p j.1
  · rw [hv j hpj, Matrix.mulVec_zero]
  · by_cases hpi : p i.1
    · rw [block_stairMatrixBy_sub_eq_zero_of_row p hT j hpi, Matrix.zero_mulVec]
    · suffices hblk : block (stairMatrixBy p S - S) i j = 0 by rw [hblk, Matrix.zero_mulVec]
      rw [block_sub]; dsimp [stairMatrixBy]; by_cases heq : i = j
      · subst heq; simp
      · by_cases hadj : Int.natAbs ((i : ℤ) - j) = 1
        · exact False.elim (hpi ((parity_flip_of_natAbs_sub_eq_one hp hadj).mpr hpj))
        · simp [heq, hadj, hT i j (by have : i.1 ≠ j.1 := fun h ↦ heq (Fin.ext h); omega)]

/-- `P_l *ᵥ v_o = 0` for block-tridiagonal `S`. -/
theorem stairLeftSplit_mulVec_oddBlockVec [Ring R]
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R} (hT : IsBlockTridiagonal S)
    (v : Fin n × Fin m → R) : stairLeftSplit S *ᵥ oddBlockVec v = 0 :=
  stairSplit_mulVec_eq_zero Odd (fun _ ↦ Nat.odd_add_one) hT
    fun _ hj ↦ by simp [Nat.not_even_iff_odd.mpr hj]
/-- `\Psi_l^{-1} P_l *ᵥ v_o = 0` for block-tridiagonal `S`. -/
theorem stairLeftIter_mulVec_oddBlockVec [CommRing R]
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R} (hT : IsBlockTridiagonal S)
    (v : Fin n × Fin m → R) : stairLeftIter S *ᵥ oddBlockVec v = 0 := by
  rw [stairLeftIter_def, ← Matrix.mulVec_mulVec, stairLeftSplit_mulVec_oddBlockVec hT,
    Matrix.mulVec_zero]
/-- `\Psi_l^{-1} P_l *ᵥ v_e = \Psi_l^{-1} P_l *ᵥ v` for block-tridiagonal `S`. -/
theorem stairLeftIter_mulVec_evenBlockVec [CommRing R]
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R} (hT : IsBlockTridiagonal S)
    (v : Fin n × Fin m → R) : stairLeftIter S *ᵥ evenBlockVec v = stairLeftIter S *ᵥ v := by
  conv_rhs => rw [← evenBlockVec_add_oddBlockVec v]
  rw [Matrix.mulVec_add, stairLeftIter_mulVec_oddBlockVec hT, add_zero]
/-- `P_r *ᵥ v_e = 0` for block-tridiagonal `S`. -/
theorem stairRightSplit_mulVec_evenBlockVec [Ring R]
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R} (hT : IsBlockTridiagonal S)
    (v : Fin n × Fin m → R) : stairRightSplit S *ᵥ evenBlockVec v = 0 :=
  stairSplit_mulVec_eq_zero Even (fun _ ↦ Nat.even_add_one) hT
    fun _ hj ↦ by simp [Nat.not_odd_iff_even.mpr hj]
/-- `\Psi_r^{-1} P_r *ᵥ v_e = 0` for block-tridiagonal `S`. -/
theorem stairRightIter_mulVec_evenBlockVec [CommRing R]
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R} (hT : IsBlockTridiagonal S)
    (v : Fin n × Fin m → R) : stairRightIter S *ᵥ evenBlockVec v = 0 := by
  rw [stairRightIter_def, ← Matrix.mulVec_mulVec, stairRightSplit_mulVec_evenBlockVec hT,
    Matrix.mulVec_zero]

private lemma block_mul_row_zero [NonUnitalNonAssocSemiring R]
    {A B : Matrix (Fin n × Fin m) (Fin n × Fin m) R} {i : Fin n}
    (hA : ∀ k : Fin n, block A i k = 0) (j : Fin n) : block (A * B) i j = 0 := by
  rw [block_mul]; exact Finset.sum_eq_zero fun k _ ↦ by rw [hA k, Matrix.zero_mul]
private lemma block_inv_blockDiagPart_mul_row_zero [CommRing R]
    {S A : Matrix (Fin n × Fin m) (Fin n × Fin m) R} (hD : ∀ i : Fin n, IsUnit (block S i i))
    {i : Fin n} (hA : ∀ k : Fin n, block A i k = 0) (j : Fin n) :
    block ((blockDiagPart S)⁻¹ * A) i j = 0 := by
  rw [block_mul, Finset.sum_eq_single i _ (by simp)]
  · rw [hA j, Matrix.mul_zero]
  · intro k _ hki; rw [block_inv_blockDiagPart hD i k, ite_eq_right hki.symm, Matrix.zero_mul]

/-- The vector `((\Psi_l^{-1} - D^{-1}) P_l) *ᵥ v` is supported on 1-based even blocks. -/
theorem evenBlockVec_inv_stairLeftMatrix_sub_mul_stairLeftSplit [CommRing R]
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (v : Fin n × Fin m → R) :
    evenBlockVec ((((stairLeftMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairLeftSplit S) *ᵥ v) =
      (((stairLeftMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairLeftSplit S) *ᵥ v := by
  refine blockVec_ext_iff.mpr fun i ↦ ?_; rw [blockVec_evenBlockVec]
  rcases Nat.even_or_odd i.1 with he | ho
  · rw [ite_eq_right (Nat.not_odd_iff_even.mpr he), blockVec_mulVec]
    refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
    rw [inv_sub_inv_blockDiagPart hD (inv_stairLeftMatrix hD), block_mul_row_zero (fun k ↦
      block_mul_row_zero (block_inv_blockDiagPart_mul_row_zero hD fun l ↦ by
        by_cases hil : i = l <;> simp [hil, Nat.not_odd_iff_even.mpr he]) k) j, Matrix.zero_mulVec]
  · rw [ite_eq_left ho]
/-- The 1-based odd block projection of `((\Psi_l^{-1} - D^{-1}) P_l) *ᵥ v` vanishes. -/
theorem oddBlockVec_inv_stairLeftMatrix_sub_mul_stairLeftSplit [CommRing R]
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (v : Fin n × Fin m → R) :
    oddBlockVec ((((stairLeftMatrix S)⁻¹ - (blockDiagPart S)⁻¹) * stairLeftSplit S) *ᵥ v) = 0 := by
  rw [← evenBlockVec_inv_stairLeftMatrix_sub_mul_stairLeftSplit hD v, oddBlockVec_evenBlockVec]
/-- The vector `(D^{-1} P_l) *ᵥ v` is supported on 1-based odd blocks. -/
theorem oddBlockVec_inv_blockDiagPart_mul_stairLeftSplit [CommRing R]
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S)
    (v : Fin n × Fin m → R) :
    oddBlockVec (((blockDiagPart S)⁻¹ * stairLeftSplit S) *ᵥ v) =
      ((blockDiagPart S)⁻¹ * stairLeftSplit S) *ᵥ v := by
  refine blockVec_ext_iff.mpr fun i ↦ ?_; rw [blockVec_oddBlockVec]
  rcases Nat.even_or_odd i.1 with he | ho
  · rw [ite_eq_left he]
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr ho), blockVec_mulVec, stairLeftSplit_def,
      show stairLeftMatrix S = stairMatrixBy Odd S from rfl]
    refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
    rw [block_inv_blockDiagPart_mul_row_zero hD
      (fun k ↦ block_stairMatrixBy_sub_eq_zero_of_row Odd hT k ho) j, Matrix.zero_mulVec]
/-- The 1-based even block projection of `(D^{-1} P_l) *ᵥ v` vanishes. -/
theorem evenBlockVec_inv_blockDiagPart_mul_stairLeftSplit [CommRing R]
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R}
    (hD : ∀ i : Fin n, IsUnit (block S i i)) (hT : IsBlockTridiagonal S)
    (v : Fin n × Fin m → R) :
    evenBlockVec (((blockDiagPart S)⁻¹ * stairLeftSplit S) *ᵥ v) = 0 := by
  rw [← oddBlockVec_inv_blockDiagPart_mul_stairLeftSplit hD hT v, evenBlockVec_oddBlockVec]

end BlockVecProjections

/-! ### 7. Ring homomorphism equivariance -/

section RingHomMap
variable {n m : ℕ} {R R' : Type*}

private lemma map_inv_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [CommRing R'] (f : R →+* R') {A : Matrix ι ι R} (hA : IsUnit A) :
    A⁻¹.map f = (A.map f)⁻¹ := by
  have hmul : (A.map f) * (A⁻¹.map f) = 1 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul,
      Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA), map_one]
  rw [← Matrix.nonsing_inv_mul_cancel_left (A.map f) (A⁻¹.map f)
    (Matrix.isUnit_det_of_right_inverse hmul), hmul, Matrix.mul_one]

/-- Applying a ring homomorphism commutes with `blockDiagPart`. -/
theorem map_blockDiagPart [Semiring R] [Semiring R'] (f : R →+* R')
    (S : Matrix (Fin n × Fin m) (Fin n × Fin m) R) :
    (blockDiagPart S).map f = blockDiagPart (S.map f) := block_ext fun i j ↦ by
  rw [block_map, block_blockDiagPart, block_blockDiagPart, block_map]
  split_ifs <;> first | rfl | exact Matrix.map_zero f (map_zero f)
private lemma map_stairMatrixBy [Semiring R] [Semiring R'] (p : ℕ → Prop) [DecidablePred p]
    (f : R →+* R') (S : Matrix (Fin n × Fin m) (Fin n × Fin m) R) :
    (stairMatrixBy p S).map f = stairMatrixBy p (S.map f) := block_ext fun i j ↦ by
  rw [block_map, stairMatrixBy, block_blockMatrix, stairMatrixBy, block_blockMatrix, block_map]
  split_ifs <;> first | rfl | exact Matrix.map_zero f (map_zero f)
/-- Applying a ring homomorphism commutes with `stairLeftMatrix`. -/
theorem map_stairLeftMatrix [Semiring R] [Semiring R'] (f : R →+* R')
    (S : Matrix (Fin n × Fin m) (Fin n × Fin m) R) :
    (stairLeftMatrix S).map f = stairLeftMatrix (S.map f) := by
  rw [stairLeftMatrix_def, stairLeftMatrix_def]
  exact map_stairMatrixBy Odd f S
/-- Applying a ring homomorphism commutes with `stairRightMatrix`. -/
theorem map_stairRightMatrix [Semiring R] [Semiring R'] (f : R →+* R')
    (S : Matrix (Fin n × Fin m) (Fin n × Fin m) R) :
    (stairRightMatrix S).map f = stairRightMatrix (S.map f) := by
  rw [stairRightMatrix_def, stairRightMatrix_def]
  exact map_stairMatrixBy Even f S
/-- Applying a ring homomorphism commutes with `stairLeftSplit`. -/
theorem map_stairLeftSplit [Ring R] [Ring R'] (f : R →+* R')
    (S : Matrix (Fin n × Fin m) (Fin n × Fin m) R) :
    (stairLeftSplit S).map f = stairLeftSplit (S.map f) := by
  rw [stairLeftSplit_def, stairLeftSplit_def, ← RingHom.mapMatrix_apply, map_sub,
    RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, map_stairLeftMatrix]
/-- Applying a ring homomorphism commutes with `stairRightSplit`. -/
theorem map_stairRightSplit [Ring R] [Ring R'] (f : R →+* R')
    (S : Matrix (Fin n × Fin m) (Fin n × Fin m) R) :
    (stairRightSplit S).map f = stairRightSplit (S.map f) := by
  rw [stairRightSplit_def, stairRightSplit_def, ← RingHom.mapMatrix_apply, map_sub,
    RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, map_stairRightMatrix]
/-- Applying a ring homomorphism commutes with `(blockDiagPart S)⁻¹` for unit diagonal blocks. -/
theorem map_inv_blockDiagPart [CommRing R] [CommRing R'] (f : R →+* R')
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R} (hD : ∀ i : Fin n, IsUnit (block S i i)) :
    (blockDiagPart S)⁻¹.map f = (blockDiagPart (S.map f))⁻¹ := by
  rw [map_inv_of_isUnit f ((isUnit_blockDiagPart_iff S).mpr hD), map_blockDiagPart]
/-- Applying a ring homomorphism commutes with `(stairLeftMatrix S)⁻¹` for unit diagonal blocks. -/
theorem map_inv_stairLeftMatrix [CommRing R] [CommRing R'] (f : R →+* R')
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R} (hD : ∀ i : Fin n, IsUnit (block S i i)) :
    (stairLeftMatrix S)⁻¹.map f = (stairLeftMatrix (S.map f))⁻¹ := by
  rw [map_inv_of_isUnit f ((isUnit_stairLeftMatrix_iff S).mpr hD), map_stairLeftMatrix]
/-- Applying a ring homomorphism commutes with `(stairRightMatrix S)⁻¹` for unit diagonal blocks.
-/
theorem map_inv_stairRightMatrix [CommRing R] [CommRing R'] (f : R →+* R')
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R} (hD : ∀ i : Fin n, IsUnit (block S i i)) :
    (stairRightMatrix S)⁻¹.map f = (stairRightMatrix (S.map f))⁻¹ := by
  rw [map_inv_of_isUnit f ((isUnit_stairRightMatrix_iff S).mpr hD), map_stairRightMatrix]
/-- Applying a ring homomorphism commutes with `stairLeftIter` when diagonal blocks are units. -/
theorem map_stairLeftIter [CommRing R] [CommRing R'] (f : R →+* R')
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R} (hD : ∀ i : Fin n, IsUnit (block S i i)) :
    (stairLeftIter S).map f = stairLeftIter (S.map f) := by
  rw [stairLeftIter_def, stairLeftIter_def, ← RingHom.mapMatrix_apply, map_mul,
    RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, map_inv_stairLeftMatrix f hD,
    map_stairLeftSplit]
/-- Applying a ring homomorphism commutes with `stairRightIter` when diagonal blocks are units. -/
theorem map_stairRightIter [CommRing R] [CommRing R'] (f : R →+* R')
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R} (hD : ∀ i : Fin n, IsUnit (block S i i)) :
    (stairRightIter S).map f = stairRightIter (S.map f) := by
  rw [stairRightIter_def, stairRightIter_def, ← RingHom.mapMatrix_apply, map_mul,
    RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, map_inv_stairRightMatrix f hD,
    map_stairRightSplit]
/-- Applying a field homomorphism commutes with `addStairPrecondInv`. -/
theorem map_addStairPrecondInv {K K' : Type*} [Field K] [Field K'] (f : K →+* K')
    (S : Matrix (Fin n × Fin m) (Fin n × Fin m) K) :
    (addStairPrecondInv S).map f = addStairPrecondInv (S.map f) := by
  have hmapInv (A : Matrix (Fin n × Fin m) (Fin n × Fin m) K) : A⁻¹.map f = (A.map f)⁻¹ := by
    by_cases hA : IsUnit A
    · exact map_inv_of_isUnit f hA
    · have hnot : ¬ IsUnit A.det := mt (Matrix.isUnit_iff_isUnit_det A).mpr hA
      have hdet0 : A.det = 0 := by by_contra h0; exact hnot (IsUnit.mk0 _ h0)
      have hdetf0 : (A.map f).det = 0 := by
        rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet0, map_zero]
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hnot, Matrix.nonsing_inv_apply_not_isUnit _
        (fun hu ↦ hu.ne_zero hdetf0), Matrix.map_zero f (map_zero f)]
  have h1 (p q) : f ((stairLeftMatrix S)⁻¹ p q) = (stairLeftMatrix (S.map f))⁻¹ p q := by
    rw [← map_stairLeftMatrix]; exact congrFun (congrFun (hmapInv (stairLeftMatrix S)) p) q
  have h2 (p q) : f ((stairRightMatrix S)⁻¹ p q) = (stairRightMatrix (S.map f))⁻¹ p q := by
    rw [← map_stairRightMatrix]; exact congrFun (congrFun (hmapInv (stairRightMatrix S)) p) q
  have htwo : f (2 : K) = (2 : K') := by
    rw [show (2 : K) = 1 + 1 from (one_add_one_eq_two : (1 : K) + 1 = 2).symm, map_add, map_one,
      one_add_one_eq_two]
  ext p q; simp only [addStairPrecondInv_def, Matrix.map_apply, Matrix.smul_apply,
    Matrix.add_apply, smul_eq_mul, map_mul, map_inv₀, htwo, map_add, h1 p q, h2 p q]
/-- Applying a ring homomorphism commutes with `symStairPrecondInv` for unit diagonal blocks. -/
theorem map_symStairPrecondInv [CommRing R] [CommRing R'] (f : R →+* R')
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R} (hD : ∀ i : Fin n, IsUnit (block S i i)) :
    (symStairPrecondInv S).map f = symStairPrecondInv (S.map f) := by
  rw [symStairPrecondInv_def, symStairPrecondInv_def, ← RingHom.mapMatrix_apply, map_sub, map_add,
    RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
    map_inv_stairLeftMatrix f hD, map_inv_stairRightMatrix f hD, map_inv_blockDiagPart f hD]
/-- Applying a ring homomorphism commutes with `symStairSplit` when diagonal blocks are units. -/
theorem map_symStairSplit [CommRing R] [CommRing R'] (f : R →+* R')
    {S : Matrix (Fin n × Fin m) (Fin n × Fin m) R} (hD : ∀ i : Fin n, IsUnit (block S i i)) :
    (symStairSplit S).map f = symStairSplit (S.map f) := by
  rw [symStairSplit_def, symStairSplit_def, ← RingHom.mapMatrix_apply, map_sub, map_one, map_mul,
    RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, map_symStairPrecondInv f hD]

end RingHomMap

end Papers.arxiv_2309_06427
