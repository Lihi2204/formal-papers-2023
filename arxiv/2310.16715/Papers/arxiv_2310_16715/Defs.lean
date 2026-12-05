module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caelan Atamanchuk, Luc Devroye, Massimo
   Vicenzo, "An Algorithm to Recover Shredded Random Matrices", arXiv:2310.16715,
   https://arxiv.org/abs/2310.16715, DOI: https://doi.org/10.1137/23m1615784. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.InformationTheory.Hamming

/-!
# Shredded Binary Matrices: Weights, Shredding, and Unique Reconstructibility

Foundational deterministic definitions and characterizations for reconstructing shredded
$n \times n$ binary matrices $M \in \{0, 1\}^{n \times n}$, following Atamanchuk, Devroye, and
Vicenzo, *"An Algorithm to Recover Shredded Random Matrices"* (`arXiv:2310.16715`).

## Main declarations

* `Papers.arxiv_2310_16715.binaryWeight`, `Papers.arxiv_2310_16715.binaryWeight_eq_hammingNorm`,
  `Papers.arxiv_2310_16715.binarySubWeight`, `Papers.arxiv_2310_16715.rowVec`,
  `Papers.arxiv_2310_16715.colVec`, `Papers.arxiv_2310_16715.totalBinaryWeight`:
  Hamming weights, sub-weights, row/column extractions, and total weight on
  `Matrix (Fin n) (Fin n) (Fin 2)`.
* `Papers.arxiv_2310_16715.permuteRowsCols`,
  `Papers.arxiv_2310_16715.IsValidReconstruction`,
  `Papers.arxiv_2310_16715.reconstructedMatrix`, `Papers.arxiv_2310_16715.IsShreddingOf`,
  `Papers.arxiv_2310_16715.IsUniquelyReconstructible`,
  `Papers.arxiv_2310_16715.not_isUniquelyReconstructible_iff`,
  `Papers.arxiv_2310_16715.setOf_not_isUniquelyReconstructible_eq_iUnion`:
  row/column permutations, reconstruction equation, shredding, and stabilizer characterization.
* `Papers.arxiv_2310_16715.card_validReconstructions_zero`,
  `Papers.arxiv_2310_16715.not_isUniquelyReconstructible_zero`,
  `Papers.arxiv_2310_16715.not_isUniquelyReconstructible_of_not_injective_rowVec`,
  `Papers.arxiv_2310_16715.not_isUniquelyReconstructible_of_not_injective_colVec`,
  `Papers.arxiv_2310_16715.rowMultiset`, `Papers.arxiv_2310_16715.colMultiset`,
  `Papers.arxiv_2310_16715.isUniquelyReconstructible_iff_multiset_unique`: non-reconstructible
  families and equivalence with multiset uniqueness when rows and columns are distinct.

## Source correspondence

* `main.tex` (`arXiv:2310.16715`):
  * Section 1 (`\label{eq:recon}` and remarks): `IsValidReconstruction`, `IsShreddingOf`,
    `IsUniquelyReconstructible`, `reconstructedMatrix_eq_of_isUniquelyReconstructible`,
    `card_validReconstructions_zero`, `not_isUniquelyReconstructible_zero`,
    `not_isUniquelyReconstructible_of_not_injective_rowVec`,
    `not_isUniquelyReconstructible_of_not_injective_colVec`,
    `isUniquelyReconstructible_iff_multiset_unique`.
  * Section 3 (opening paragraph): `binaryWeight`, `binaryWeight_eq_hammingNorm`, `binarySubWeight`.
  * Lemma `\label{definition}` (proved as `\label{deflem}` in Section 6):
    `not_isUniquelyReconstructible_iff`, `setOf_not_isUniquelyReconstructible_eq_iUnion`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_16715

open scoped Matrix Nat

section Weights

variable {n : ℕ}

/-! ### Hamming weight, sub-weight, and row/column extractions -/

/-- The Hamming weight of a binary vector `x : Fin n → Fin 2`, i.e., the number of `1` entries. -/
def binaryWeight (x : Fin n → Fin 2) : ℕ := ∑ i, (x i).val

/-- Definitional unfolding of `binaryWeight`. -/
lemma binaryWeight_def (x : Fin n → Fin 2) : binaryWeight x = ∑ i, (x i).val := by rfl

@[simp] lemma binaryWeight_zero : binaryWeight (0 : Fin n → Fin 2) = 0 := by
  simp [binaryWeight_def]

@[simp] lemma binaryWeight_one : binaryWeight (1 : Fin n → Fin 2) = n := by
  simp [binaryWeight_def]

/-- The Hamming weight of any binary vector is at most its length `n`. -/
lemma binaryWeight_le (x : Fin n → Fin 2) : binaryWeight x ≤ n := by
  calc binaryWeight x = ∑ i : Fin n, (x i).val := by rfl
    _ ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ ↦ Nat.lt_succ_iff.mp (x i).isLt
    _ = n := by simp

@[simp] lemma binaryWeight_comp_perm (x : Fin n → Fin 2) (σ : Equiv.Perm (Fin n)) :
    binaryWeight (x ∘ σ) = binaryWeight x := by
  simpa [binaryWeight_def] using Equiv.sum_comp σ (fun i ↦ (x i).val)

/-- `binaryWeight x` equals the cardinality of the set of coordinates where `x i = 1`. -/
lemma binaryWeight_eq_card_filter (x : Fin n → Fin 2) :
    binaryWeight x = (Finset.univ.filter fun i ↦ x i = 1).card := by
  rw [binaryWeight_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  generalize x i = a; fin_cases a <;> rfl

/-- `binaryWeight x` agrees with Mathlib's `hammingNorm x`. -/
lemma binaryWeight_eq_hammingNorm (x : Fin n → Fin 2) :
    binaryWeight x = hammingNorm x := by
  rw [binaryWeight_eq_card_filter, hammingNorm]
  congr 1; ext i; generalize hx : x i = a; fin_cases a <;> simp [hx]

/-- The Hamming sub-weight of a binary vector `x : Fin n → Fin 2` restricted to indices in `S`. -/
def binarySubWeight (S : Finset (Fin n)) (x : Fin n → Fin 2) : ℕ := ∑ i ∈ S, (x i).val

/-- Definitional unfolding of `binarySubWeight`. -/
lemma binarySubWeight_def (S : Finset (Fin n)) (x : Fin n → Fin 2) :
    binarySubWeight S x = ∑ i ∈ S, (x i).val := by rfl

@[simp] lemma binarySubWeight_empty (x : Fin n → Fin 2) : binarySubWeight ∅ x = 0 := by
  simp [binarySubWeight_def]

@[simp] lemma binarySubWeight_univ (x : Fin n → Fin 2) :
    binarySubWeight Finset.univ x = binaryWeight x := by rfl

@[simp] lemma binarySubWeight_zero (S : Finset (Fin n)) :
    binarySubWeight S (0 : Fin n → Fin 2) = 0 := by
  simp [binarySubWeight_def]

/-- The sub-weight of `x` on `S` is at most `S.card`. -/
lemma binarySubWeight_le_card (S : Finset (Fin n)) (x : Fin n → Fin 2) :
    binarySubWeight S x ≤ S.card := by
  calc binarySubWeight S x = ∑ i ∈ S, (x i).val := by rfl
    _ ≤ ∑ _i ∈ S, 1 := Finset.sum_le_sum fun i _ ↦ Nat.lt_succ_iff.mp (x i).isLt
    _ = S.card := by simp

/-- `binarySubWeight S x` equals the cardinality of the coordinates in `S` where `x i = 1`. -/
lemma binarySubWeight_eq_card_filter (S : Finset (Fin n)) (x : Fin n → Fin 2) :
    binarySubWeight S x = (S.filter fun i ↦ x i = 1).card := by
  rw [binarySubWeight_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  generalize x i = a; fin_cases a <;> rfl

/-- `binarySubWeight S x` equals `hammingNorm` on the restriction of `x` to `↥S`. -/
lemma binarySubWeight_eq_hammingNorm_restrict (S : Finset (Fin n)) (x : Fin n → Fin 2) :
    binarySubWeight S x = hammingNorm (fun i : ↥S ↦ x i.1) := by
  rw [binarySubWeight_eq_card_filter, hammingNorm]
  refine Finset.card_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).1⟩) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, ne_eq] at hi ⊢
    simp only [Finset.mem_univ, true_and]; rw [hi.2]; decide
  · intro _ _ _ _ h; exact congrArg Subtype.val h
  · intro ⟨i, hiS⟩ hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hi
    refine ⟨i, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hiS, ?_⟩), rfl⟩
    generalize x i = a at hi; fin_cases a <;> simp_all

/-- The `i`-th row vector of an `n × n` binary matrix `M`. -/
def rowVec (M : Matrix (Fin n) (Fin n) (Fin 2)) (i : Fin n) : Fin n → Fin 2 := fun j ↦ M i j

@[simp] lemma rowVec_apply (M : Matrix (Fin n) (Fin n) (Fin 2)) (i j : Fin n) :
    rowVec M i j = M i j := by rfl

/-- The `j`-th column vector of an `n × n` binary matrix `M`. -/
def colVec (M : Matrix (Fin n) (Fin n) (Fin 2)) (j : Fin n) : Fin n → Fin 2 := fun i ↦ M i j

@[simp] lemma colVec_apply (M : Matrix (Fin n) (Fin n) (Fin 2)) (j i : Fin n) :
    colVec M j i = M i j := by rfl

@[simp] lemma rowVec_transpose (M : Matrix (Fin n) (Fin n) (Fin 2)) (i : Fin n) :
    rowVec Mᵀ i = colVec M i := by rfl

@[simp] lemma colVec_transpose (M : Matrix (Fin n) (Fin n) (Fin 2)) (j : Fin n) :
    colVec Mᵀ j = rowVec M j := by rfl

/-- The total number of `1` entries in an `n × n` binary matrix `M`. -/
def totalBinaryWeight (M : Matrix (Fin n) (Fin n) (Fin 2)) : ℕ := ∑ i, ∑ j, (M i j).val

/-- Definitional unfolding of `totalBinaryWeight`. -/
lemma totalBinaryWeight_def (M : Matrix (Fin n) (Fin n) (Fin 2)) :
    totalBinaryWeight M = ∑ i, ∑ j, (M i j).val := by rfl

@[simp] lemma totalBinaryWeight_zero :
    totalBinaryWeight (0 : Matrix (Fin n) (Fin n) (Fin 2)) = 0 := by
  simp [totalBinaryWeight_def]

/-- Total binary weight equals the sum of row Hamming weights. -/
lemma totalBinaryWeight_eq_sum_rowVec (M : Matrix (Fin n) (Fin n) (Fin 2)) :
    totalBinaryWeight M = ∑ i, binaryWeight (rowVec M i) := by rfl

/-- Total binary weight equals the sum of column Hamming weights. -/
lemma totalBinaryWeight_eq_sum_colVec (M : Matrix (Fin n) (Fin n) (Fin 2)) :
    totalBinaryWeight M = ∑ j, binaryWeight (colVec M j) := by
  rw [totalBinaryWeight_def, Finset.sum_comm]; rfl

/-- The total binary weight of an `n × n` binary matrix is at most `n^2`. -/
lemma totalBinaryWeight_le (M : Matrix (Fin n) (Fin n) (Fin 2)) :
    totalBinaryWeight M ≤ n ^ 2 := by
  calc totalBinaryWeight M = ∑ i : Fin n, binaryWeight (rowVec M i) :=
      totalBinaryWeight_eq_sum_rowVec M
    _ ≤ ∑ _i : Fin n, n := Finset.sum_le_sum fun i _ ↦ binaryWeight_le (rowVec M i)
    _ = n ^ 2 := by simp [sq]

@[simp] lemma totalBinaryWeight_transpose (M : Matrix (Fin n) (Fin n) (Fin 2)) :
    totalBinaryWeight Mᵀ = totalBinaryWeight M := by
  rw [totalBinaryWeight_eq_sum_rowVec, totalBinaryWeight_eq_sum_colVec]; simp

end Weights

section Reconstructibility

variable {n : ℕ}

/-! ### Row/column permutations, shredding, and unique reconstructibility -/

/-- The binary matrix obtained from `M` by permuting rows by `σ` and columns by `τ`,
with `(i, j)`-entry `M (σ i) (τ j)`. -/
def permuteRowsCols (M : Matrix (Fin n) (Fin n) (Fin 2))
    (σ τ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) (Fin 2) :=
  Matrix.of fun i j ↦ M (σ i) (τ j)

@[simp] lemma permuteRowsCols_apply (M : Matrix (Fin n) (Fin n) (Fin 2))
    (σ τ : Equiv.Perm (Fin n)) (i j : Fin n) :
    permuteRowsCols M σ τ i j = M (σ i) (τ j) := by rfl

@[simp] lemma permuteRowsCols_one (M : Matrix (Fin n) (Fin n) (Fin 2)) :
    permuteRowsCols M 1 1 = M := by
  exact Matrix.ext fun _ _ ↦ rfl

/-- Composition of row/column permutations on `permuteRowsCols`. -/
lemma permuteRowsCols_mul (M : Matrix (Fin n) (Fin n) (Fin 2))
    (σ₁ τ₁ σ₂ τ₂ : Equiv.Perm (Fin n)) :
    permuteRowsCols (permuteRowsCols M σ₁ τ₁) σ₂ τ₂ =
      permuteRowsCols M (σ₁ * σ₂) (τ₁ * τ₂) := by
  exact Matrix.ext fun _ _ ↦ rfl

@[simp] lemma permuteRowsCols_zero (σ τ : Equiv.Perm (Fin n)) :
    permuteRowsCols (0 : Matrix (Fin n) (Fin n) (Fin 2)) σ τ = 0 := by
  exact Matrix.ext fun _ _ ↦ rfl

/-- A pair of permutations `(σ, τ)` is a valid reconstruction of shredded rows `ρ` and shredded
columns `γ` if placing row `ρ (σ i)` at position `i` agrees entrywise with placing column
`γ (τ j)` at position `j`. -/
def IsValidReconstruction (ρ γ : Fin n → Fin n → Fin 2) (σ τ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j, ρ (σ i) j = γ (τ j) i

/-- Equivalence characterization of `IsValidReconstruction`. -/
lemma isValidReconstruction_iff (ρ γ : Fin n → Fin n → Fin 2) (σ τ : Equiv.Perm (Fin n)) :
    IsValidReconstruction ρ γ σ τ ↔ ∀ i j, ρ (σ i) j = γ (τ j) i := by rfl

/-- Decidability of `IsValidReconstruction` on finite binary matrices. -/
instance instDecidableIsValidReconstruction (ρ γ : Fin n → Fin n → Fin 2)
    (σ τ : Equiv.Perm (Fin n)) : Decidable (IsValidReconstruction ρ γ σ τ) :=
  decidable_of_iff (∀ i j, ρ (σ i) j = γ (τ j) i) (isValidReconstruction_iff ρ γ σ τ).symm

/-- The binary matrix reconstructed by placing shredded row `ρ (σ i)` in row position `i`. -/
def reconstructedMatrix (ρ : Fin n → Fin n → Fin 2) (σ : Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) (Fin 2) :=
  Matrix.of fun i j ↦ ρ (σ i) j

@[simp] lemma reconstructedMatrix_apply (ρ : Fin n → Fin n → Fin 2)
    (σ : Equiv.Perm (Fin n)) (i j : Fin n) : reconstructedMatrix ρ σ i j = ρ (σ i) j := by rfl

@[simp] lemma rowVec_reconstructedMatrix (ρ : Fin n → Fin n → Fin 2)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) : rowVec (reconstructedMatrix ρ σ) i = ρ (σ i) := by rfl

/-- A pair `(ρ, γ)` of collections of rows and columns is a shredding of `M` if `ρ` is a
permutation of the rows of `M` and `γ` is a permutation of the columns of `M`. -/
def IsShreddingOf (M : Matrix (Fin n) (Fin n) (Fin 2)) (ρ γ : Fin n → Fin n → Fin 2) : Prop :=
  ∃ σ τ : Equiv.Perm (Fin n), (∀ i, ρ (σ i) = rowVec M i) ∧ (∀ j, γ (τ j) = colVec M j)

/-- Equivalence characterization of `IsShreddingOf`. -/
lemma isShreddingOf_iff (M : Matrix (Fin n) (Fin n) (Fin 2)) (ρ γ : Fin n → Fin n → Fin 2) :
    IsShreddingOf M ρ γ ↔
      ∃ σ τ : Equiv.Perm (Fin n),
        (∀ i, ρ (σ i) = rowVec M i) ∧ (∀ j, γ (τ j) = colVec M j) := by rfl

/-- Every matrix is shredded by its own unpermuted rows and columns. -/
theorem isShreddingOf_self (M : Matrix (Fin n) (Fin n) (Fin 2)) :
    IsShreddingOf M (rowVec M) (colVec M) := ⟨1, 1, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- A binary matrix `M` is uniquely reconstructible if for every shredding `(ρ, γ)` of `M`,
there is a unique pair of permutations `(σ, τ)` satisfying the reconstruction equation. -/
def IsUniquelyReconstructible (M : Matrix (Fin n) (Fin n) (Fin 2)) : Prop :=
  ∀ ρ γ, IsShreddingOf M ρ γ →
    ∃! p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n), IsValidReconstruction ρ γ p.1 p.2

/-- Equivalence characterization of `IsUniquelyReconstructible`. -/
lemma isUniquelyReconstructible_iff (M : Matrix (Fin n) (Fin n) (Fin 2)) :
    IsUniquelyReconstructible M ↔
      ∀ ρ γ, IsShreddingOf M ρ γ →
        ∃! p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
          IsValidReconstruction ρ γ p.1 p.2 := by rfl

private lemma isValidReconstruction_iff_permuteRowsCols_eq
    {M : Matrix (Fin n) (Fin n) (Fin 2)} {ρ γ : Fin n → Fin n → Fin 2}
    {σ₀ τ₀ σ τ : Equiv.Perm (Fin n)}
    (hρ : ∀ i, ρ (σ₀ i) = rowVec M i) (hγ : ∀ j, γ (τ₀ j) = colVec M j) :
    IsValidReconstruction ρ γ σ τ ↔ permuteRowsCols M (σ₀⁻¹ * σ) (τ⁻¹ * τ₀) = M := by
  constructor
  · intro h
    refine Matrix.ext fun i j ↦ ?_
    have hij : ρ (σ i) (τ⁻¹ (τ₀ j)) = γ (τ₀ j) i := by simpa using h i (τ⁻¹ (τ₀ j))
    have h1 : ρ (σ i) (τ⁻¹ (τ₀ j)) = M (σ₀⁻¹ (σ i)) (τ⁻¹ (τ₀ j)) := by
      simpa using congrFun (hρ (σ₀⁻¹ (σ i))) (τ⁻¹ (τ₀ j))
    have h2 : γ (τ₀ j) i = M i j := congrFun (hγ j) i
    simpa [permuteRowsCols_apply, Equiv.Perm.mul_apply] using h1.symm.trans (hij.trans h2)
  · intro h i j
    have hij : M (σ₀⁻¹ (σ i)) j = M i (τ₀⁻¹ (τ j)) := by
      simpa [permuteRowsCols_apply, Equiv.Perm.mul_apply] using
        congrFun (congrFun h i) (τ₀⁻¹ (τ j))
    have h1 : ρ (σ i) j = M (σ₀⁻¹ (σ i)) j := by simpa using congrFun (hρ (σ₀⁻¹ (σ i))) j
    have h2 : γ (τ j) i = M i (τ₀⁻¹ (τ j)) := by simpa using congrFun (hγ (τ₀⁻¹ (τ j))) i
    exact h1.trans (hij.trans h2.symm)

private lemma existsUnique_isValidReconstruction_iff_forall_stabilizer
    {M : Matrix (Fin n) (Fin n) (Fin 2)} {ρ γ : Fin n → Fin n → Fin 2}
    (hshred : IsShreddingOf M ρ γ) :
    (∃! p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n), IsValidReconstruction ρ γ p.1 p.2) ↔
      ∀ σ τ : Equiv.Perm (Fin n), permuteRowsCols M σ τ = M → (σ, τ) = (1, 1) := by
  rcases hshred with ⟨σ₀, τ₀, hρ, hγ⟩
  have hvalid₀ : IsValidReconstruction ρ γ σ₀ τ₀ := by
    rw [isValidReconstruction_iff_permuteRowsCols_eq hρ hγ]; simp
  constructor
  · rintro ⟨p₀, hp₀, huniq⟩ σ τ hstab
    have hp₀_eq : p₀ = (σ₀, τ₀) := (huniq (σ₀, τ₀) hvalid₀).symm
    have hvalid₁ : IsValidReconstruction ρ γ (σ₀ * σ) (τ₀ * τ⁻¹) := by
      rw [isValidReconstruction_iff_permuteRowsCols_eq hρ hγ]
      simpa [mul_assoc] using hstab
    have heq : (σ₀ * σ, τ₀ * τ⁻¹) = (σ₀, τ₀) := by
      rw [← hp₀_eq]; exact huniq (σ₀ * σ, τ₀ * τ⁻¹) hvalid₁
    have hσ : σ = 1 := by simpa using congrArg Prod.fst heq
    have hτ : τ = 1 := by
      have hmul : τ₀ * τ⁻¹ = τ₀ * 1 := by simpa using congrArg Prod.snd heq
      simpa using congrArg Inv.inv (mul_left_cancel hmul)
    exact Prod.ext hσ hτ
  · intro hall
    refine ⟨(σ₀, τ₀), hvalid₀, ?_⟩
    rintro ⟨σ, τ⟩ hvalid
    rw [isValidReconstruction_iff_permuteRowsCols_eq hρ hγ] at hvalid
    have h1 := hall (σ₀⁻¹ * σ) (τ⁻¹ * τ₀) hvalid
    have hσ : σ = σ₀ := by simpa [mul_assoc] using congrArg (σ₀ * ·) (congrArg Prod.fst h1)
    have hτ : τ = τ₀ := by simpa [mul_assoc] using (congrArg (τ * ·) (congrArg Prod.snd h1)).symm
    exact Prod.ext hσ hτ

/-- Unique reconstructibility is independent of the choice of shredding: for any shredding
`(ρ, γ)` of `M`, `M` is uniquely reconstructible if and only if `(ρ, γ)` has a unique valid
reconstruction pair. -/
theorem isUniquelyReconstructible_iff_existsUnique_of_isShreddingOf
    {M : Matrix (Fin n) (Fin n) (Fin 2)} {ρ γ : Fin n → Fin n → Fin 2}
    (hshred : IsShreddingOf M ρ γ) :
    IsUniquelyReconstructible M ↔
      ∃! p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n), IsValidReconstruction ρ γ p.1 p.2 := by
  refine ⟨fun h ↦ h ρ γ hshred, fun h ρ' γ' hshred' ↦ ?_⟩
  rw [existsUnique_isValidReconstruction_iff_forall_stabilizer hshred']
  exact (existsUnique_isValidReconstruction_iff_forall_stabilizer hshred).mp h

/-- If `M` is uniquely reconstructible and `(ρ, γ)` is a shredding of `M`, then every valid
reconstruction `(σ, τ)` recovers `M` verbatim. -/
theorem reconstructedMatrix_eq_of_isUniquelyReconstructible
    {M : Matrix (Fin n) (Fin n) (Fin 2)} {ρ γ : Fin n → Fin n → Fin 2}
    (hrecon : IsUniquelyReconstructible M) (hshred : IsShreddingOf M ρ γ)
    {σ τ : Equiv.Perm (Fin n)} (hvalid : IsValidReconstruction ρ γ σ τ) :
    reconstructedMatrix ρ σ = M := by
  rcases hshred with ⟨σ₀, τ₀, hρ, hγ⟩
  have hvalid₀ : IsValidReconstruction ρ γ σ₀ τ₀ := fun i j ↦ by
    simpa [rowVec_apply, colVec_apply] using (congrFun (hρ i) j).trans (congrFun (hγ j) i).symm
  have huniq := hrecon ρ γ ⟨σ₀, τ₀, hρ, hγ⟩
  have hpair : (σ, τ) = (σ₀, τ₀) := huniq.unique hvalid hvalid₀
  have heq : σ = σ₀ := congrArg Prod.fst hpair
  exact Matrix.ext fun i j ↦ by
    rw [reconstructedMatrix_apply, heq]
    exact congrFun (hρ i) j

/-- A binary matrix `M` fails to be uniquely reconstructible if and only if there exists a
nontrivial pair of permutations `(σ, τ) ≠ (1, 1)` stabilizing `M`. -/
theorem not_isUniquelyReconstructible_iff (M : Matrix (Fin n) (Fin n) (Fin 2)) :
    ¬ IsUniquelyReconstructible M ↔
      ∃ σ τ : Equiv.Perm (Fin n), (σ, τ) ≠ (1, 1) ∧ permuteRowsCols M σ τ = M := by
  rw [isUniquelyReconstructible_iff_existsUnique_of_isShreddingOf (isShreddingOf_self M),
    existsUnique_isValidReconstruction_iff_forall_stabilizer (isShreddingOf_self M)]
  push Not
  exact ⟨fun ⟨σ, τ, h1, h2⟩ ↦ ⟨σ, τ, h2, h1⟩, fun ⟨σ, τ, h1, h2⟩ ↦ ⟨σ, τ, h2, h1⟩⟩

/-- Event-level characterization of non-reconstructible matrices as the union over all nontrivial
permutation pairs `(σ, τ) ≠ (1, 1)` of their fixed-point sets `{M | permuteRowsCols M σ τ = M}`. -/
theorem setOf_not_isUniquelyReconstructible_eq_iUnion (n : ℕ) :
    {M : Matrix (Fin n) (Fin n) (Fin 2) | ¬ IsUniquelyReconstructible M} =
      ⋃ p : {p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) // p ≠ (1, 1)},
        {M | permuteRowsCols M p.1.1 p.1.2 = M} := by
  ext M
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_isUniquelyReconstructible_iff]
  exact ⟨fun ⟨σ, τ, hne, hstab⟩ ↦ ⟨⟨(σ, τ), hne⟩, hstab⟩,
    fun ⟨⟨⟨σ, τ⟩, hne⟩, hstab⟩ ↦ ⟨σ, τ, hne, hstab⟩⟩

/-- For the all-zero `n × n` matrix, every pair of permutations `(σ, τ)` is a valid reconstruction
of any shredding, yielding `(n!)^2` valid reconstructions. -/
theorem card_validReconstructions_zero {ρ γ : Fin n → Fin n → Fin 2}
    (hshred : IsShreddingOf (0 : Matrix (Fin n) (Fin n) (Fin 2)) ρ γ) :
    (Finset.univ.filter fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦
      IsValidReconstruction ρ γ p.1 p.2).card = (n !) ^ 2 := by
  rcases hshred with ⟨σ₀, τ₀, hρ, hγ⟩
  have hfilter : (Finset.univ.filter fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ↦
      IsValidReconstruction ρ γ p.1 p.2) = Finset.univ := by
    rw [Finset.filter_eq_self]
    intro p _
    rw [isValidReconstruction_iff_permuteRowsCols_eq hρ hγ]
    exact permuteRowsCols_zero _ _
  rw [hfilter, Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, sq]

private lemma swap_ne_one {i j : Fin n} (hne : i ≠ j) :
    Equiv.swap i j ≠ (1 : Equiv.Perm (Fin n)) := fun h ↦ by
  have := DFunLike.congr_fun h i; simp [hne.symm] at this

/-- The all-zero `n × n` binary matrix is not uniquely reconstructible for `n ≥ 2`. -/
theorem not_isUniquelyReconstructible_zero (hn : 2 ≤ n) :
    ¬ IsUniquelyReconstructible (0 : Matrix (Fin n) (Fin n) (Fin 2)) := by
  rw [not_isUniquelyReconstructible_iff]
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  exact ⟨Equiv.swap i₀ i₁, 1, fun h ↦ swap_ne_one hne (congrArg Prod.fst h),
    permuteRowsCols_zero _ _⟩

/-- Any binary matrix with two identical rows is not uniquely reconstructible. -/
theorem not_isUniquelyReconstructible_of_not_injective_rowVec
    {M : Matrix (Fin n) (Fin n) (Fin 2)} (h : ¬ Function.Injective (rowVec M)) :
    ¬ IsUniquelyReconstructible M := by
  rw [not_isUniquelyReconstructible_iff]
  rw [Function.Injective] at h; push Not at h
  rcases h with ⟨i₁, i₂, heq, hne⟩
  refine ⟨Equiv.swap i₁ i₂, 1, fun h1 ↦ swap_ne_one hne (congrArg Prod.fst h1),
    Matrix.ext fun i j ↦ ?_⟩
  simp only [permuteRowsCols_apply, Equiv.Perm.one_apply]
  by_cases hi1 : i = i₁
  · subst hi1; simpa using (congrFun heq j).symm
  · by_cases hi2 : i = i₂
    · subst hi2; simpa using congrFun heq j
    · simp [Equiv.swap_apply_of_ne_of_ne hi1 hi2]

/-- Any binary matrix with two identical columns is not uniquely reconstructible. -/
theorem not_isUniquelyReconstructible_of_not_injective_colVec
    {M : Matrix (Fin n) (Fin n) (Fin 2)} (h : ¬ Function.Injective (colVec M)) :
    ¬ IsUniquelyReconstructible M := by
  rw [not_isUniquelyReconstructible_iff]
  rw [Function.Injective] at h; push Not at h
  rcases h with ⟨j₁, j₂, heq, hne⟩
  refine ⟨1, Equiv.swap j₁ j₂, fun h1 ↦ swap_ne_one hne (congrArg Prod.snd h1),
    Matrix.ext fun i j ↦ ?_⟩
  simp only [permuteRowsCols_apply, Equiv.Perm.one_apply]
  by_cases hj1 : j = j₁
  · subst hj1; simpa using (congrFun heq i).symm
  · by_cases hj2 : j = j₂
    · subst hj2; simpa using congrFun heq i
    · simp [Equiv.swap_apply_of_ne_of_ne hj1 hj2]

/-- The multiset of all row vectors of an `n × n` binary matrix `M`. -/
def rowMultiset (M : Matrix (Fin n) (Fin n) (Fin 2)) : Multiset (Fin n → Fin 2) :=
  Finset.univ.val.map (rowVec M)

/-- Definitional unfolding of `rowMultiset`. -/
lemma rowMultiset_def (M : Matrix (Fin n) (Fin n) (Fin 2)) :
    rowMultiset M = Finset.univ.val.map (rowVec M) := by rfl

/-- The multiset of all column vectors of an `n × n` binary matrix `M`. -/
def colMultiset (M : Matrix (Fin n) (Fin n) (Fin 2)) : Multiset (Fin n → Fin 2) :=
  Finset.univ.val.map (colVec M)

/-- Definitional unfolding of `colMultiset`. -/
lemma colMultiset_def (M : Matrix (Fin n) (Fin n) (Fin 2)) :
    colMultiset M = Finset.univ.val.map (colVec M) := by rfl

/-- Reindexing a `Finset.univ` multiset map by a permutation leaves the multiset unchanged. -/
lemma multiset_map_comp_perm {α β : Type*} [Fintype α] (f : α → β) (σ : Equiv.Perm α) :
    Finset.univ.val.map (f ∘ σ) = Finset.univ.val.map f := by
  rw [← Multiset.map_map]
  congr 1
  have hfin : Finset.univ.map σ.toEmbedding = Finset.univ := by ext x; simp
  simpa only [Finset.map_val, Equiv.coe_toEmbedding] using congrArg Finset.val hfin

private lemma exists_perm_of_multiset_map_eq {f g : Fin n → Fin n → Fin 2}
    (hg : Function.Injective g) (heq : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, f i = g (σ i) := by
  have hnodup_f : (Finset.univ.val.map f).Nodup := heq ▸ Finset.univ.nodup.map hg
  have hf : Function.Injective f := fun i j hij ↦
    (Multiset.nodup_map_iff_inj_on Finset.univ.nodup).mp hnodup_f
      i (Finset.mem_univ i) j (Finset.mem_univ j) hij
  have hex : ∀ i, ∃ j, f i = g j := fun i ↦ by
    have hmem : f i ∈ Finset.univ.val.map g := heq ▸ Multiset.mem_map_of_mem f (Finset.mem_univ i)
    rcases Multiset.mem_map.mp hmem with ⟨j, _, hj⟩
    exact ⟨j, hj.symm⟩
  let ψ : Fin n → Fin n := fun i ↦ (hex i).choose
  have hψ : ∀ i, f i = g (ψ i) := fun i ↦ (hex i).choose_spec
  have hψ_inj : Function.Injective ψ := fun i j hij ↦ hf (by rw [hψ i, hψ j, hij])
  exact ⟨Equiv.ofBijective ψ (Finite.injective_iff_bijective.mp hψ_inj), hψ⟩

/-- When all rows and all columns of `M` are pairwise distinct, unique reconstructibility is
equivalent to `M` being uniquely determined by its row and column multisets. -/
theorem isUniquelyReconstructible_iff_multiset_unique {M : Matrix (Fin n) (Fin n) (Fin 2)}
    (hrow : Function.Injective (rowVec M)) (hcol : Function.Injective (colVec M)) :
    IsUniquelyReconstructible M ↔
      ∀ M' : Matrix (Fin n) (Fin n) (Fin 2),
        rowMultiset M' = rowMultiset M → colMultiset M' = colMultiset M → M' = M := by
  constructor
  · intro hrecon M' hrm hcm
    rcases exists_perm_of_multiset_map_eq hrow hrm with ⟨σ, hσ⟩
    rcases exists_perm_of_multiset_map_eq hcol hcm with ⟨τ, hτ⟩
    have hvalid : IsValidReconstruction (rowVec M) (colVec M) σ τ := fun i j ↦ by
      simpa [rowVec_apply, colVec_apply] using (congrFun (hσ i) j).symm.trans (congrFun (hτ j) i)
    have huniq :=
      (isUniquelyReconstructible_iff_existsUnique_of_isShreddingOf (isShreddingOf_self M)).mp hrecon
    have hpair : (σ, τ) = (1, 1) := huniq.unique hvalid (fun _ _ ↦ rfl)
    have hσ1 : σ = 1 := congrArg Prod.fst hpair
    exact Matrix.ext fun i j ↦ by simpa [hσ1] using congrFun (hσ i) j
  · intro hall
    by_contra hnot
    rw [not_isUniquelyReconstructible_iff] at hnot
    rcases hnot with ⟨σ, τ, hne, hstab⟩
    let M' : Matrix (Fin n) (Fin n) (Fin 2) := permuteRowsCols M σ 1
    have hrm : rowMultiset M' = rowMultiset M := multiset_map_comp_perm (rowVec M) σ
    have hcm : colMultiset M' = colMultiset M := by
      have hcomp : colVec M' = colVec M ∘ (τ⁻¹ : Equiv.Perm (Fin n)) :=
        funext fun j ↦ funext fun i ↦ by
          simpa [M', permuteRowsCols_apply, colVec_apply] using
            congrFun (congrFun hstab i) (τ⁻¹ j)
      rw [colMultiset_def, colMultiset_def, hcomp]
      exact multiset_map_comp_perm (colVec M) τ⁻¹
    have hM' : M' = M := hall M' hrm hcm
    have hσ : σ = 1 := Equiv.Perm.ext fun i ↦ hrow <| funext fun j ↦ by
      simpa [M', permuteRowsCols_apply, rowVec_apply] using congrFun (congrFun hM' i) j
    have hτ : τ = 1 := Equiv.Perm.ext fun j ↦ hcol <| funext fun i ↦ by
      simpa [hσ, permuteRowsCols_apply, colVec_apply] using congrFun (congrFun hstab i) j
    exact hne (Prod.ext hσ hτ)

end Reconstructibility

end Papers.arxiv_2310_16715
