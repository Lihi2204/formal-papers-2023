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

public import Papers.arxiv_2303_06467.PermSubspace

/-!
# Hadamard Block-Diagonalization, Six-Fold Partition, and Two-Permutation Sparsity

Opening `1 ⊕ G_3` non-permutative example, marginal row/column-sum necessity and Hadamard
block-diagonalization of `O_4(K) ∩ L_4(K)`, the six-fold Hadamard-orthogonal decomposition of
`Matrix.permSpan (Fin 4) R`, single-permutation perturbation of Hadamard-orthogonal spans
(erratum counterexample and repaired theorem), and non-existence of non-trivial orthogonal linear
combinations of two distinct permutation matrices for Mandal and Adhikari, *A characterization of
orthogonal permutative matrices of order 4* (`arXiv:2303.06467`), proved over general domains and
fields of characteristic not `2` with explicit real (`ℝ`) specializations under standard Lean
axioms.

## Main declarations

- Opening `1 ⊕ G_3` non-permutative example in `O_4(K) ∩ L_4(K) \ OP_4(K)`:
  `blockOneThree_groverMatrix_three_eq`, `blockOneThree_groverMatrix_three_eq_real`,
  `blockOneThree_groverMatrix_three_mem_orthogonalGroup`,
  `blockOneThree_groverMatrix_three_mem_orthogonalGroup_real`,
  `blockOneThree_groverMatrix_three_mem_permSpan`,
  `blockOneThree_groverMatrix_three_mem_permSpan_real`,
  `not_isPermutative_blockOneThree_groverMatrix_three`,
  `not_isPermutative_blockOneThree_groverMatrix_three_real`,
  `not_isOrthogonalPermutative_blockOneThree_groverMatrix_three`,
  `not_isOrthogonalPermutative_blockOneThree_groverMatrix_three_real`,
  `orthogonalGroup_inter_permSpan_fin_four_ne`,
  `orthogonalGroup_inter_permSpan_fin_four_ne_real`.
- Marginal row/column-sum necessity and Hadamard block-diagonalization:
  `row_col_sum_eq_one_or_neg_one_of_mem_permSpan_fin_four`,
  `row_col_sum_eq_one_or_neg_one_of_mem_permSpan_fin_four_real`,
  `hadamardFour_mul_mul_hadamardFour_eq_blockOneThree_of_row_col_sum`,
  `hadamardFour_conj_eq_blockOneThree_of_mem_permSpan`,
  `hadamardFour_conj_eq_blockOneThree_of_mem_permSpan_real`.
- Six-fold Hadamard-orthogonal decomposition of `Matrix.permSpan (Fin 4) R`:
  `isPairwiseHadamardOrthogonal_permPartitionSix`,
  `sum_smul_permMatrix_fin_four_eq_sum_six_permutative`,
  `exists_sum_six_permutative_of_mem_permSpan_fin_four`,
  `exists_sum_six_permutative_of_mem_permSpan_fin_four_real`.
- Single-permutation perturbation of Hadamard-orthogonal spans:
  `counterexample_thm_ls_add_perm_unrepaired`,
  `isOrthogonalPermutative_add_smul_permMatrix`,
  `isOrthogonalPermutative_add_smul_permMatrix_fin_four`,
  `isOrthogonalPermutative_add_smul_permMatrix_real`.
- Non-existence of non-trivial orthogonal combinations of two distinct permutation matrices:
  `eq_zero_or_eq_zero_of_two_perm_orthogonal`,
  `mem_or_neg_mem_permMatrices_of_two_perm_orthogonal`,
  `not_exists_orthogonal_two_perm_nontrivial`.

## Source correspondence

Corresponds to `main.tex`, Section 3 (lines 547–636):
- Section 3 opening `1 ⊕ G_3` example (lines 550–558):
  `blockOneThree_groverMatrix_three_eq`,
  `blockOneThree_groverMatrix_three_mem_orthogonalGroup`,
  `blockOneThree_groverMatrix_three_mem_permSpan`,
  `not_isPermutative_blockOneThree_groverMatrix_three_real`,
  `not_isOrthogonalPermutative_blockOneThree_groverMatrix_three_real`,
  `orthogonalGroup_inter_permSpan_fin_four_ne_real`.
- `\label{proposition:necessary condition}`, `\label{hadamard}`:
  `row_col_sum_eq_one_or_neg_one_of_mem_permSpan_fin_four`,
  `row_col_sum_eq_one_or_neg_one_of_mem_permSpan_fin_four_real`,
  `hadamardFour_mul_mul_hadamardFour_eq_blockOneThree_of_row_col_sum`,
  `hadamardFour_conj_eq_blockOneThree_of_mem_permSpan`,
  `hadamardFour_conj_eq_blockOneThree_of_mem_permSpan_real`.
- `\label{lemma:6 Lsum}`:
  `isPairwiseHadamardOrthogonal_permPartitionSix`,
  `sum_smul_permMatrix_fin_four_eq_sum_six_permutative`,
  `exists_sum_six_permutative_of_mem_permSpan_fin_four`,
  `exists_sum_six_permutative_of_mem_permSpan_fin_four_real`.
- `\label{proposition:LS+P}`:
  `counterexample_thm_ls_add_perm_unrepaired`,
  `isOrthogonalPermutative_add_smul_permMatrix`,
  `isOrthogonalPermutative_add_smul_permMatrix_fin_four`,
  `isOrthogonalPermutative_add_smul_permMatrix_real`.
- `\label{Proposition:lsum 2permutations}`:
  `eq_zero_or_eq_zero_of_two_perm_orthogonal`,
  `mem_or_neg_mem_permMatrices_of_two_perm_orthogonal`,
  `not_exists_orthogonal_two_perm_nontrivial`.

## Formalization notes

- Theorem 3.3 (`\label{proposition:LS+P}`) omits the orthogonality hypothesis
  `A + c • P ∈ O_4(ℝ)` in its statement while using unit row norms of `B = A + c P` in its
  proof; refuted literally by `counterexample_thm_ls_add_perm_unrepaired`
  (`S = {1}`, `A = 1`, `c = 1`, `P = 1`) and repaired with `A + c • P ∈ Matrix.orthogonalGroup`
  in `isOrthogonalPermutative_add_smul_permMatrix`.
-/

public section

namespace Papers.arxiv_2303_06467

open Matrix

/-! ### 1. Shared file-local helpers on permutation matrices and block indexing -/

section PrivateHelpers

private lemma permMatrix_apply_ite' {n R : Type*} [DecidableEq n] [Zero R] [One R]
    (σ : Equiv.Perm n) (i j : n) : σ.permMatrix R i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

private lemma eq_blockOneThree_of_zero_row_col {R : Type*} [Zero R]
    {M : Matrix (Fin 4) (Fin 4) R} {s : R} (h00 : M 0 0 = s)
    (hrow : ∀ b : Fin 3, M 0 b.succ = 0) (hcol : ∀ a : Fin 3, M a.succ 0 = 0) :
    M = blockOneThree s (Matrix.of fun a b : Fin 3 ↦ M a.succ b.succ) := by
  rw [blockOneThree_def]
  ext i j
  rw [reindex_apply, submatrix_apply, finOneThree_symm_eq i, finOneThree_symm_eq j]
  fin_cases i <;> fin_cases j
  exacts [h00, hrow 0, hrow 1, hrow 2, hcol 0, rfl, rfl, rfl, hcol 1, rfl, rfl, rfl, hcol 2, rfl,
    rfl, rfl]

private lemma sum_row_sq_of_two_support {n R : Type*} [Fintype n] [CommRing R]
    (M : Matrix n n R) (i j₁ j₂ : n) (hj₁₂ : j₁ ≠ j₂) {u v : R}
    (h₁ : M i j₁ = u) (h₂ : M i j₂ = v) (hz : ∀ j : n, j ≠ j₁ → j ≠ j₂ → M i j = 0) :
    ∑ j : n, M i j * M i j = u ^ 2 + v ^ 2 := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj₁₂.symm, Finset.mem_univ j₂⟩)]
  have hrest : ∑ j ∈ (Finset.univ.erase j₁).erase j₂, M i j * M i j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [hz j (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Finset.mem_erase.mp hj).1,
        zero_mul]
  rw [hrest, add_zero, h₁, h₂, ← sq, ← sq]

private lemma sum_row_permMatrix {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    (σ : Equiv.Perm n) (i : n) : ∑ j : n, σ.permMatrix R i j = 1 := by simp

private lemma sum_col_permMatrix {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R]
    (σ : Equiv.Perm n) (j : n) : ∑ i : n, σ.permMatrix R i j = 1 := by
  rw [Finset.sum_eq_single (σ⁻¹ j)]
  · simp
  · intro i _ hne
    have hσ : σ i ≠ j := fun h ↦ hne (by simp [← h])
    simp [hσ]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

end PrivateHelpers

/-! ### 2. Opening `1 ⊕ G_3` example in `O_4(K) ∩ L_4(K) \ OP_4(K)` -/

section OpeningGroverExample

/-- Explicit three-permutation decomposition of the `(1, 3)` block direct sum
`1 ⊕ G_3 = blockOneThree 1 (groverMatrix 3 K)` over any field `K` with `(3 : K) ≠ 0`:
`1 ⊕ G_3 = -3⁻¹ • I_4 + (2 / 3) • P_{(234)} + (2 / 3) • P_{(243)}`. -/
theorem blockOneThree_groverMatrix_three_eq {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) :
    blockOneThree (1 : K) (groverMatrix 3 K) =
      -(3 : K)⁻¹ • (1 : Matrix (Fin 4) (Fin 4) K) +
        ((2 : K) / 3) • permFour234.permMatrix K +
        ((2 : K) / 3) • permFour243.permMatrix K := by
  have h0 : -(3 : K)⁻¹ + (2 : K) / 3 + (2 : K) / 3 = 1 := by field_simp [h3]; ring
  have hd : (2 : K) / 3 - 1 = -(3 : K)⁻¹ := by field_simp [h3]; ring
  rw [blockOneThree_eq_of]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    permMatrix_apply_ite', groverMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp [h0, hd]

/-- Real specialization of `blockOneThree_groverMatrix_three_eq`. -/
theorem blockOneThree_groverMatrix_three_eq_real :
    blockOneThree (1 : ℝ) (groverMatrix 3 ℝ) =
      -(3 : ℝ)⁻¹ • (1 : Matrix (Fin 4) (Fin 4) ℝ) +
        ((2 : ℝ) / 3) • permFour234.permMatrix ℝ +
        ((2 : ℝ) / 3) • permFour243.permMatrix ℝ :=
  blockOneThree_groverMatrix_three_eq (by norm_num)

/-- Over any field `K` with `(3 : K) ≠ 0`, `blockOneThree 1 (groverMatrix 3 K)` belongs to
`Matrix.orthogonalGroup (Fin 4) K`. -/
theorem blockOneThree_groverMatrix_three_mem_orthogonalGroup
    {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) :
    blockOneThree (1 : K) (groverMatrix 3 K) ∈ Matrix.orthogonalGroup (Fin 4) K :=
  blockOneThree_mem_orthogonalGroup_iff.mpr
    ⟨one_pow 2, groverMatrix_mem_orthogonalGroup (by simpa using h3)⟩

/-- Real specialization of `blockOneThree_groverMatrix_three_mem_orthogonalGroup`. -/
theorem blockOneThree_groverMatrix_three_mem_orthogonalGroup_real :
    blockOneThree (1 : ℝ) (groverMatrix 3 ℝ) ∈ Matrix.orthogonalGroup (Fin 4) ℝ :=
  blockOneThree_groverMatrix_three_mem_orthogonalGroup (by norm_num)

/-- Over any field `K` with `(3 : K) ≠ 0`, `blockOneThree 1 (groverMatrix 3 K)` belongs to
`Matrix.permSpan (Fin 4) K`. -/
theorem blockOneThree_groverMatrix_three_mem_permSpan
    {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) :
    blockOneThree (1 : K) (groverMatrix 3 K) ∈ permSpan (Fin 4) K := by
  rw [blockOneThree_groverMatrix_three_eq h3]
  exact add_mem
    (add_mem (Submodule.smul_mem _ _ one_mem_permSpan)
      (Submodule.smul_mem _ _ (permMatrix_mem_permSpan _)))
    (Submodule.smul_mem _ _ (permMatrix_mem_permSpan _))

/-- Real specialization of `blockOneThree_groverMatrix_three_mem_permSpan`. -/
theorem blockOneThree_groverMatrix_three_mem_permSpan_real :
    blockOneThree (1 : ℝ) (groverMatrix 3 ℝ) ∈ permSpan (Fin 4) ℝ :=
  blockOneThree_groverMatrix_three_mem_permSpan (by norm_num)

/-- Over any field `K` of characteristic neither `2` nor `3`, the block direct sum
`blockOneThree 1 (groverMatrix 3 K)` is not permutative. -/
theorem not_isPermutative_blockOneThree_groverMatrix_three
    {K : Type*} [Field K] [NeZero (2 : K)] (h3 : (3 : K) ≠ 0) :
    ¬ (blockOneThree (1 : K) (groverMatrix 3 K)).IsPermutative := by
  intro hPerm
  obtain ⟨σ, hσ⟩ := (isPermutative_iff _).mp hPerm 0 1
  have h12 := hσ 2
  have hval : blockOneThree (1 : K) (groverMatrix 3 K) 1 2 = (2 : K) / 3 := by
    change blockOneThree (1 : K) (groverMatrix 3 K) (0 : Fin 3).succ (1 : Fin 3).succ = _
    rw [blockOneThree_apply_succ_succ, groverMatrix_apply]
    simp
  rw [hval] at h12
  have h20 : (2 : K) / 3 ≠ 0 := div_ne_zero (NeZero.ne (2 : K)) h3
  have h21 : (2 : K) / 3 ≠ 1 := fun h ↦ by
    have h23 : (2 : K) = 3 := (div_eq_one_iff_eq h3).mp h
    exact one_ne_zero (α := K) (by linear_combination -h23)
  rcases Fin.eq_zero_or_eq_succ (σ 2) with hk | ⟨b, hk⟩
  · rw [hk, blockOneThree_apply_zero_zero] at h12
    exact h21 h12
  · rw [hk, blockOneThree_apply_zero_succ] at h12
    exact h20 h12

/-- Real specialization: `blockOneThree 1 (groverMatrix 3 ℝ)` is not permutative. -/
theorem not_isPermutative_blockOneThree_groverMatrix_three_real :
    ¬ (blockOneThree (1 : ℝ) (groverMatrix 3 ℝ)).IsPermutative :=
  not_isPermutative_blockOneThree_groverMatrix_three (by norm_num)

/-- Over any field `K` of characteristic neither `2` nor `3`, the block direct sum
`blockOneThree 1 (groverMatrix 3 K)` is not an orthogonal permutative matrix. -/
theorem not_isOrthogonalPermutative_blockOneThree_groverMatrix_three
    {K : Type*} [Field K] [NeZero (2 : K)] (h3 : (3 : K) ≠ 0) :
    ¬ (blockOneThree (1 : K) (groverMatrix 3 K)).IsOrthogonalPermutative :=
  fun h ↦ not_isPermutative_blockOneThree_groverMatrix_three h3 h.isPermutative

/-- Real specialization: `blockOneThree 1 (groverMatrix 3 ℝ)` is not an orthogonal permutative
matrix. -/
theorem not_isOrthogonalPermutative_blockOneThree_groverMatrix_three_real :
    ¬ (blockOneThree (1 : ℝ) (groverMatrix 3 ℝ)).IsOrthogonalPermutative :=
  not_isOrthogonalPermutative_blockOneThree_groverMatrix_three (by norm_num)

/-- Over any field `K` of characteristic neither `2` nor `3`, `O_4(K) ∩ L_4(K)` strictly contains
the set of `4 × 4` orthogonal permutative matrices, witnessed by `1 ⊕ G_3`. -/
theorem orthogonalGroup_inter_permSpan_fin_four_ne
    {K : Type*} [Field K] [NeZero (2 : K)] (h3 : (3 : K) ≠ 0) :
    (Matrix.orthogonalGroup (Fin 4) K : Set (Matrix (Fin 4) (Fin 4) K)) ∩
        (permSpan (Fin 4) K : Set (Matrix (Fin 4) (Fin 4) K)) ≠
      {A | A.IsOrthogonalPermutative} := by
  intro heq
  have hmem : blockOneThree (1 : K) (groverMatrix 3 K) ∈
      (Matrix.orthogonalGroup (Fin 4) K : Set (Matrix (Fin 4) (Fin 4) K)) ∩
        (permSpan (Fin 4) K : Set (Matrix (Fin 4) (Fin 4) K)) :=
    ⟨blockOneThree_groverMatrix_three_mem_orthogonalGroup h3,
      blockOneThree_groverMatrix_three_mem_permSpan h3⟩
  rw [heq] at hmem
  exact not_isOrthogonalPermutative_blockOneThree_groverMatrix_three h3 hmem

/-- Real specialization: `O_4(ℝ) ∩ permSpan (Fin 4) ℝ ≠ {A | A.IsOrthogonalPermutative}`. -/
theorem orthogonalGroup_inter_permSpan_fin_four_ne_real :
    (Matrix.orthogonalGroup (Fin 4) ℝ : Set (Matrix (Fin 4) (Fin 4) ℝ)) ∩
        (permSpan (Fin 4) ℝ : Set (Matrix (Fin 4) (Fin 4) ℝ)) ≠
      {A | A.IsOrthogonalPermutative} :=
  orthogonalGroup_inter_permSpan_fin_four_ne (by norm_num)

end OpeningGroverExample

/-! ### 3. Marginal row/column sums and Hadamard block-diagonalization -/

section HadamardBlockDiagonalization

/-- Necessary marginal-sum condition of order `4` over an integral domain: every orthogonal matrix
in `Matrix.permSpan (Fin 4) R` has common row and column sum `1` or `-1`. -/
theorem row_col_sum_eq_one_or_neg_one_of_mem_permSpan_fin_four
    {R : Type*} [CommRing R] [IsDomain R] {A : Matrix (Fin 4) (Fin 4) R}
    (hSpan : A ∈ permSpan (Fin 4) R) (hOrth : A ∈ Matrix.orthogonalGroup (Fin 4) R) :
    ∃ s : R, (s = 1 ∨ s = -1) ∧
      (∀ i : Fin 4, ∑ j : Fin 4, A i j = s) ∧ (∀ j : Fin 4, ∑ i : Fin 4, A i j = s) :=
  exists_row_col_sum_eq_one_or_neg_one_of_mem_permSpan_of_mem_orthogonalGroup hSpan hOrth

/-- Real specialization of `row_col_sum_eq_one_or_neg_one_of_mem_permSpan_fin_four`. -/
theorem row_col_sum_eq_one_or_neg_one_of_mem_permSpan_fin_four_real
    {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hSpan : A ∈ permSpan (Fin 4) ℝ) (hOrth : A ∈ Matrix.orthogonalGroup (Fin 4) ℝ) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      (∀ i : Fin 4, ∑ j : Fin 4, A i j = s) ∧ (∀ j : Fin 4, ∑ i : Fin 4, A i j = s) :=
  row_col_sum_eq_one_or_neg_one_of_mem_permSpan_fin_four hSpan hOrth

private lemma hadamardFour_row_zero {K : Type*} [Field K] (j : Fin 4) :
    hadamardFour K 0 j = (2 : K)⁻¹ := by
  rw [hadamardFour_def]
  fin_cases j <;> simp

private lemma hadamardFour_col_zero {K : Type*} [Field K] (i : Fin 4) :
    hadamardFour K i 0 = (2 : K)⁻¹ := by
  rw [hadamardFour_def]
  fin_cases i <;> simp

private lemma sum_col_hadamardFour_zero {K : Type*} [Field K] [NeZero (2 : K)] :
    ∑ i : Fin 4, hadamardFour K i 0 = 2 := by
  simp only [Fin.sum_univ_four, hadamardFour_col_zero]
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  field_simp [h2]
  ring

private lemma sum_col_hadamardFour_succ {K : Type*} [Field K] (b : Fin 3) :
    ∑ i : Fin 4, hadamardFour K i b.succ = 0 := by
  rw [hadamardFour_def, Fin.sum_univ_four]
  simp only [Matrix.smul_apply, smul_eq_mul]
  fin_cases b
  · change (2 : K)⁻¹ * 1 + (2 : K)⁻¹ * (-1) + (2 : K)⁻¹ * 1 + (2 : K)⁻¹ * (-1) = 0; ring
  · change (2 : K)⁻¹ * 1 + (2 : K)⁻¹ * 1 + (2 : K)⁻¹ * (-1) + (2 : K)⁻¹ * (-1) = 0; ring
  · change (2 : K)⁻¹ * 1 + (2 : K)⁻¹ * (-1) + (2 : K)⁻¹ * (-1) + (2 : K)⁻¹ * 1 = 0; ring

private lemma sum_row_hadamardFour_succ {K : Type*} [Field K] (a : Fin 3) :
    ∑ j : Fin 4, hadamardFour K a.succ j = 0 := by
  calc ∑ j : Fin 4, hadamardFour K a.succ j
      = ∑ j : Fin 4, (hadamardFour K)ᵀ a.succ j := by rw [hadamardFour_transpose]
    _ = ∑ j : Fin 4, hadamardFour K j a.succ := rfl
    _ = 0 := sum_col_hadamardFour_succ a

/-- **Hadamard block-diagonalization of constant-marginal-sum `4 × 4` matrices**: over a field `K`
of characteristic not `2`, if every row sum and every column sum of `A : Matrix (Fin 4) (Fin 4) K`
equals `s`, then `hadamardFour K * A * hadamardFour K` is the `(1, 3)` block direct sum
`blockOneThree s B` where `B` is its lower-right `3 × 3` submatrix. -/
theorem hadamardFour_mul_mul_hadamardFour_eq_blockOneThree_of_row_col_sum
    {K : Type*} [Field K] [NeZero (2 : K)] {A : Matrix (Fin 4) (Fin 4) K} {s : K}
    (hrow : ∀ i : Fin 4, ∑ j : Fin 4, A i j = s)
    (hcol : ∀ j : Fin 4, ∑ i : Fin 4, A i j = s) :
    hadamardFour K * A * hadamardFour K =
      blockOneThree s
        (Matrix.of fun a b : Fin 3 ↦ (hadamardFour K * A * hadamardFour K) a.succ b.succ) := by
  let M : Matrix (Fin 4) (Fin 4) K := hadamardFour K * A * hadamardFour K
  have hHA0 (j : Fin 4) : (hadamardFour K * A) 0 j = (2 : K)⁻¹ * s := by
    rw [Matrix.mul_apply]
    simp_rw [hadamardFour_row_zero, ← Finset.mul_sum, hcol j]
  have hAH0 (i : Fin 4) : (A * hadamardFour K) i 0 = s * (2 : K)⁻¹ := by
    rw [Matrix.mul_apply]
    simp_rw [hadamardFour_col_zero, ← Finset.sum_mul, hrow i]
  have hM00 : M 0 0 = s := by
    change ((hadamardFour K * A) * hadamardFour K) 0 0 = s
    rw [Matrix.mul_apply]
    simp_rw [hHA0, ← Finset.mul_sum, sum_col_hadamardFour_zero]
    have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
    field_simp [h2]
  have hM0b (b : Fin 3) : M 0 b.succ = 0 := by
    change ((hadamardFour K * A) * hadamardFour K) 0 b.succ = 0
    rw [Matrix.mul_apply]
    simp_rw [hHA0, ← Finset.mul_sum, sum_col_hadamardFour_succ, mul_zero]
  have hMa0 (a : Fin 3) : M a.succ 0 = 0 := by
    change (hadamardFour K * A * hadamardFour K) a.succ 0 = 0
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp_rw [hAH0, ← Finset.sum_mul, sum_row_hadamardFour_succ, zero_mul]
  exact eq_blockOneThree_of_zero_row_col hM00 hM0b hMa0

/-- **Hadamard block-diagonalization of `O_4(K) ∩ L_4(K)`**: over a field `K` of characteristic
not `2`, conjugating any orthogonal matrix `A ∈ Matrix.permSpan (Fin 4) K` by `hadamardFour K`
block-diagonalizes it as `blockOneThree s B` with `s ∈ {1, -1}` and
`B ∈ Matrix.orthogonalGroup (Fin 3) K`. -/
theorem hadamardFour_conj_eq_blockOneThree_of_mem_permSpan
    {K : Type*} [Field K] [NeZero (2 : K)] {A : Matrix (Fin 4) (Fin 4) K}
    (hSpan : A ∈ permSpan (Fin 4) K) (hOrth : A ∈ Matrix.orthogonalGroup (Fin 4) K) :
    ∃ (s : K) (B : Matrix (Fin 3) (Fin 3) K),
      (s = 1 ∨ s = -1) ∧ B ∈ Matrix.orthogonalGroup (Fin 3) K ∧
        hadamardFour K * A * hadamardFour K = blockOneThree s B := by
  obtain ⟨s, hrow, hcol⟩ := exists_row_col_sum_eq_of_mem_permSpan hSpan
  let B : Matrix (Fin 3) (Fin 3) K :=
    Matrix.of fun a b ↦ (hadamardFour K * A * hadamardFour K) a.succ b.succ
  have hMeq : hadamardFour K * A * hadamardFour K = blockOneThree s B :=
    hadamardFour_mul_mul_hadamardFour_eq_blockOneThree_of_row_col_sum hrow hcol
  have hH_orth := hadamardFour_mem_orthogonalGroup (NeZero.ne (2 : K))
  have hM_orth : hadamardFour K * A * hadamardFour K ∈ Matrix.orthogonalGroup (Fin 4) K :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hH_orth hOrth) hH_orth
  rw [hMeq, blockOneThree_mem_orthogonalGroup_iff] at hM_orth
  exact ⟨s, B, sq_eq_one_iff.mp hM_orth.1, hM_orth.2, hMeq⟩

/-- Real specialization of `hadamardFour_conj_eq_blockOneThree_of_mem_permSpan`. -/
theorem hadamardFour_conj_eq_blockOneThree_of_mem_permSpan_real
    {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hSpan : A ∈ permSpan (Fin 4) ℝ) (hOrth : A ∈ Matrix.orthogonalGroup (Fin 4) ℝ) :
    ∃ (s : ℝ) (B : Matrix (Fin 3) (Fin 3) ℝ),
      (s = 1 ∨ s = -1) ∧ B ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
        hadamardFour ℝ * A * hadamardFour ℝ = blockOneThree s B :=
  hadamardFour_conj_eq_blockOneThree_of_mem_permSpan hSpan hOrth

end HadamardBlockDiagonalization

/-! ### 4. Six-fold Hadamard-orthogonal decomposition of `permSpan (Fin 4)` -/

section SixPermutativeDecomposition

private lemma pairwiseDisjoint_permPartitionSix :
    ((Finset.univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint permPartitionSix :=
  fun _ _ _ _ hne ↦ pairwise_disjoint_finset_permPartitionSix hne

private lemma exists_eq_sum_univ_permMatrix_of_mem_permSpan {n R : Type*}
    [Fintype n] [DecidableEq n] [Semiring R] {A : Matrix n n R} (hA : A ∈ permSpan n R) :
    ∃ x : Equiv.Perm n → R, A = ∑ σ : Equiv.Perm n, x σ • σ.permMatrix R := by
  rw [permSpan_def] at hA
  induction hA using Submodule.span_induction with
  | mem M hM =>
    obtain ⟨τ, rfl⟩ := hM
    refine ⟨fun σ ↦ if σ = τ then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single τ]
    · simp
    · intro σ _ hne; simp [hne]
    · intro hm; exact (hm (Finset.mem_univ τ)).elim
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ ih₁ ih₂ =>
    obtain ⟨x₁, rfl⟩ := ih₁
    obtain ⟨x₂, rfl⟩ := ih₂
    exact ⟨fun σ ↦ x₁ σ + x₂ σ, by simp_rw [add_smul, Finset.sum_add_distrib]⟩
  | smul r _ _ ih =>
    obtain ⟨x, rfl⟩ := ih
    exact ⟨fun σ ↦ r * x σ, by simp_rw [mul_smul, ← Finset.smul_sum]⟩

/-- For every `k : Fin 6`, the image of `permPartitionSix k` under `Equiv.Perm.permMatrix R`
is pairwise Hadamard-orthogonal. -/
theorem isPairwiseHadamardOrthogonal_permPartitionSix {R : Type*} [Semiring R] (k : Fin 6) :
    IsPairwiseHadamardOrthogonal ((fun σ : Equiv.Perm (Fin 4) ↦ σ.permMatrix R) ''
      (permPartitionSix k : Set (Equiv.Perm (Fin 4)))) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [isPairwiseHadamardOrthogonal_iff]
    exact fun M₁ _ M₂ _ hne ↦ (hne (Subsingleton.elim M₁ M₂)).elim
  · exact (isPairwiseHadamardOrthogonal_image_permMatrix_iff _).mpr
      (pairwise_disjoint_permPartitionSix k)

/-- Every `R`-linear combination `∑ σ : Equiv.Perm (Fin 4), x σ • σ.permMatrix R` decomposes along
`permPartitionSix` into `6` permutative sums of `4` pairwise Hadamard-orthogonal permutation
matrices. -/
theorem sum_smul_permMatrix_fin_four_eq_sum_six_permutative {R : Type*} [CommRing R]
    (x : Equiv.Perm (Fin 4) → R) :
    ∃ c : Fin 6 → Equiv.Perm (Fin 4) → R,
      (∑ σ : Equiv.Perm (Fin 4), x σ • σ.permMatrix R) =
        (∑ k : Fin 6, ∑ σ ∈ permPartitionSix k, c k σ • σ.permMatrix R) ∧
      ∀ k : Fin 6, (permPartitionSix k).card = 4 ∧
        IsPairwiseHadamardOrthogonal ((fun σ : Equiv.Perm (Fin 4) ↦ σ.permMatrix R) ''
          (permPartitionSix k : Set (Equiv.Perm (Fin 4)))) ∧
        (∑ σ ∈ permPartitionSix k, c k σ • σ.permMatrix R).IsPermutative := by
  refine ⟨fun _ σ ↦ x σ, ?_, fun k ↦ ⟨card_permPartitionSix k,
    isPairwiseHadamardOrthogonal_permPartitionSix k,
    isPermutative_sum_smul_permMatrix (permPartitionSix k)
      (pairwise_disjoint_permPartitionSix k) x⟩⟩
  conv_lhs => rw [← biUnion_permPartitionSix]
  exact Finset.sum_biUnion pairwiseDisjoint_permPartitionSix

/-- Every matrix in `Matrix.permSpan (Fin 4) R` can be written as a sum of `6` permutative
matrices, each of which is a linear combination of `4` pairwise Hadamard-orthogonal permutation
matrices given by `permPartitionSix`. -/
theorem exists_sum_six_permutative_of_mem_permSpan_fin_four {R : Type*} [CommRing R]
    {A : Matrix (Fin 4) (Fin 4) R} (hA : A ∈ permSpan (Fin 4) R) :
    ∃ c : Fin 6 → Equiv.Perm (Fin 4) → R,
      A = (∑ k : Fin 6, ∑ σ ∈ permPartitionSix k, c k σ • σ.permMatrix R) ∧
      ∀ k : Fin 6, (permPartitionSix k).card = 4 ∧
        IsPairwiseHadamardOrthogonal ((fun σ : Equiv.Perm (Fin 4) ↦ σ.permMatrix R) ''
          (permPartitionSix k : Set (Equiv.Perm (Fin 4)))) ∧
        (∑ σ ∈ permPartitionSix k, c k σ • σ.permMatrix R).IsPermutative := by
  obtain ⟨x, rfl⟩ := exists_eq_sum_univ_permMatrix_of_mem_permSpan hA
  exact sum_smul_permMatrix_fin_four_eq_sum_six_permutative x

/-- Real specialization of `exists_sum_six_permutative_of_mem_permSpan_fin_four`. -/
theorem exists_sum_six_permutative_of_mem_permSpan_fin_four_real
    {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : A ∈ permSpan (Fin 4) ℝ) :
    ∃ c : Fin 6 → Equiv.Perm (Fin 4) → ℝ,
      A = (∑ k : Fin 6, ∑ σ ∈ permPartitionSix k, c k σ • σ.permMatrix ℝ) ∧
      ∀ k : Fin 6, (permPartitionSix k).card = 4 ∧
        IsPairwiseHadamardOrthogonal ((fun σ : Equiv.Perm (Fin 4) ↦ σ.permMatrix ℝ) ''
          (permPartitionSix k : Set (Equiv.Perm (Fin 4)))) ∧
        (∑ σ ∈ permPartitionSix k, c k σ • σ.permMatrix ℝ).IsPermutative :=
  exists_sum_six_permutative_of_mem_permSpan_fin_four hA

end SixPermutativeDecomposition

/-! ### 5. Single-permutation perturbation of Hadamard-orthogonal spans -/

section PerturbationByPermutation

/-- Counterexample refuting the unguarded literal statement that `A + c • P` is an orthogonal
permutative matrix for *every* `c : ℝ` and `P ∈ permMatrices (Fin 4) ℝ` whenever `A` lies in the
span of a pairwise Hadamard-orthogonal subset `S ⊆ permMatrices (Fin 4) ℝ`: taking `S = {1}`,
`A = 1`, `c = 1`, `P = 1` yields `1 + 1 • 1 = 2 • 1 ∉ Matrix.orthogonalGroup (Fin 4) ℝ`. -/
theorem counterexample_thm_ls_add_perm_unrepaired :
    ∃ (S : Set (Matrix (Fin 4) (Fin 4) ℝ)) (A : Matrix (Fin 4) (Fin 4) ℝ)
      (c : ℝ) (P : Matrix (Fin 4) (Fin 4) ℝ),
      S ⊆ permMatrices (Fin 4) ℝ ∧ IsPairwiseHadamardOrthogonal S ∧
        A ∈ Submodule.span ℝ S ∧ P ∈ permMatrices (Fin 4) ℝ ∧
          ¬ (A + c • P).IsOrthogonalPermutative := by
  refine ⟨{(1 : Matrix (Fin 4) (Fin 4) ℝ)}, 1, 1, 1, ?_,
    (isPairwiseHadamardOrthogonal_iff _).mpr (Set.pairwise_singleton _ _),
    Submodule.mem_span_singleton_self 1, one_mem_permMatrices, ?_⟩
  · intro M hM
    exact (Set.mem_singleton_iff.mp hM) ▸ one_mem_permMatrices
  · rw [isOrthogonalPermutative_iff]
    rintro ⟨hOrth, _⟩
    have h00 := congrFun (congrFun ((mem_orthogonalGroup_iff (Fin 4) ℝ).mp hOrth) 0) 0
    simp only [one_smul, transpose_add, transpose_one, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.add_apply, Matrix.one_apply, Fin.reduceEq, ↓reduceIte] at h00
    norm_num at h00

private lemma row_norm_add_smul_permMatrix {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (c : R) (π : Equiv.Perm n) (i : n) :
    ∑ j : n, (A + c • π.permMatrix R) i j * (A + c • π.permMatrix R) i j =
      (∑ j : n, A i j ^ 2) + 2 * c * A i (π i) + c ^ 2 := by
  have hpt (j : n) : (A + c • π.permMatrix R) i j * (A + c • π.permMatrix R) i j =
      A i j ^ 2 + (if π i = j then 2 * c * A i j + c ^ 2 else 0) := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, permMatrix_apply_ite']
    split_ifs <;> ring
  simp_rw [hpt, Finset.sum_add_distrib]
  have hsingle : (∑ j : n, if π i = j then 2 * c * A i j + c ^ 2 else 0) =
      2 * c * A i (π i) + c ^ 2 := by
    rw [Finset.sum_eq_single (π i)]
    · simp
    · intro j _ hne; simp [Ne.symm hne]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hsingle, add_assoc]

/-- **Perturbation of a Hadamard-orthogonal permutation span by a single permutation matrix**:
over an integral domain `R` with `2 ≠ 0`, if `S ⊆ permMatrices n R` is pairwise
Hadamard-orthogonal, `A ∈ Submodule.span R S`, `P ∈ permMatrices n R`, and
`A + c • P ∈ Matrix.orthogonalGroup n R`, then `A + c • P` is an orthogonal permutative matrix. -/
theorem isOrthogonalPermutative_add_smul_permMatrix
    {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [IsDomain R] [NeZero (2 : R)]
    {S : Set (Matrix n n R)} {A P : Matrix n n R} {c : R}
    (hSub : S ⊆ permMatrices n R) (hH : IsPairwiseHadamardOrthogonal S)
    (hA : A ∈ Submodule.span R S) (hP : P ∈ permMatrices n R)
    (hOrth : A + c • P ∈ Matrix.orthogonalGroup n R) :
    (A + c • P).IsOrthogonalPermutative := by
  rw [isOrthogonalPermutative_iff]
  refine ⟨hOrth, ?_⟩
  have hSub' : S ⊆ Set.range fun σ : Equiv.Perm n ↦ σ.permMatrix R := by rwa [← permMatrices_def]
  have hAperm : A.IsPermutative := isPermutative_of_mem_span_pairwiseHadamardOrthogonal hSub' hH hA
  by_cases hc : c = 0
  · subst hc
    simpa only [zero_smul, add_zero] using hAperm
  · obtain ⟨π, rfl⟩ := mem_permMatrices_iff.mp hP
    rw [isPermutative_iff] at hAperm ⊢
    intro i₁ i₂
    obtain ⟨σ, hσ⟩ := hAperm i₁ i₂
    have hsq_eq : ∑ j : n, A i₂ j ^ 2 = ∑ j : n, A i₁ j ^ 2 := by
      simp_rw [hσ]
      exact Equiv.sum_comp σ fun j ↦ A i₁ j ^ 2
    have hR := (mem_orthogonalGroup_iff n R).mp hOrth
    have hn₁ : ∑ j : n, (A + c • π.permMatrix R) i₁ j * (A + c • π.permMatrix R) i₁ j = 1 := by
      simpa only [Matrix.mul_apply, transpose_apply, Matrix.one_apply_eq] using
        congrFun (congrFun hR i₁) i₁
    have hn₂ : ∑ j : n, (A + c • π.permMatrix R) i₂ j * (A + c • π.permMatrix R) i₂ j = 1 := by
      simpa only [Matrix.mul_apply, transpose_apply, Matrix.one_apply_eq] using
        congrFun (congrFun hR i₂) i₂
    rw [row_norm_add_smul_permMatrix] at hn₁ hn₂
    rw [hsq_eq] at hn₂
    have hentry : A i₂ (π i₂) = A i₁ (π i₁) := sub_eq_zero.mp
      ((mul_eq_zero.mp (show (2 : R) * c * (A i₂ (π i₂) - A i₁ (π i₁)) = 0 by
        linear_combination hn₂ - hn₁)).resolve_left (mul_ne_zero (NeZero.ne (2 : R)) hc))
    have hswap_val : A i₁ (σ (π i₂)) = A i₁ (π i₁) := (hσ (π i₂)).symm.trans hentry
    let τ : Equiv.Perm n := Equiv.swap (σ (π i₂)) (π i₁)
    refine ⟨σ.trans τ, fun j ↦ ?_⟩
    have hA_eq : A i₂ j = A i₁ (τ (σ j)) := by
      rw [hσ j]
      by_cases h1 : σ j = σ (π i₂)
      · rw [h1, Equiv.swap_apply_left, hswap_val]
      · by_cases h2 : σ j = π i₁
        · rw [h2, Equiv.swap_apply_right, hswap_val]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hP_eq : π.permMatrix R i₂ j = π.permMatrix R i₁ (τ (σ j)) := by
      rw [permMatrix_apply_ite', permMatrix_apply_ite']
      have hτπ : τ (σ (π i₂)) = π i₁ := Equiv.swap_apply_left _ _
      have hiff : π i₂ = j ↔ π i₁ = τ (σ j) := by
        rw [← hτπ, τ.injective.eq_iff, σ.injective.eq_iff]
      simp only [hiff]
    simp only [Matrix.add_apply, Matrix.smul_apply, Equiv.trans_apply, hA_eq, hP_eq]

/-- Order-`4` field specialization of `isOrthogonalPermutative_add_smul_permMatrix`. -/
theorem isOrthogonalPermutative_add_smul_permMatrix_fin_four
    {K : Type*} [Field K] [NeZero (2 : K)]
    {S : Set (Matrix (Fin 4) (Fin 4) K)} {A P : Matrix (Fin 4) (Fin 4) K} {c : K}
    (hSub : S ⊆ permMatrices (Fin 4) K) (hH : IsPairwiseHadamardOrthogonal S)
    (hA : A ∈ Submodule.span K S) (hP : P ∈ permMatrices (Fin 4) K)
    (hOrth : A + c • P ∈ Matrix.orthogonalGroup (Fin 4) K) :
    (A + c • P).IsOrthogonalPermutative :=
  isOrthogonalPermutative_add_smul_permMatrix hSub hH hA hP hOrth

/-- Real order-`4` specialization of `isOrthogonalPermutative_add_smul_permMatrix`. -/
theorem isOrthogonalPermutative_add_smul_permMatrix_real
    {S : Set (Matrix (Fin 4) (Fin 4) ℝ)} {A P : Matrix (Fin 4) (Fin 4) ℝ} {c : ℝ}
    (hSub : S ⊆ permMatrices (Fin 4) ℝ) (hH : IsPairwiseHadamardOrthogonal S)
    (hA : A ∈ Submodule.span ℝ S) (hP : P ∈ permMatrices (Fin 4) ℝ)
    (hOrth : A + c • P ∈ Matrix.orthogonalGroup (Fin 4) ℝ) :
    (A + c • P).IsOrthogonalPermutative :=
  isOrthogonalPermutative_add_smul_permMatrix hSub hH hA hP hOrth

end PerturbationByPermutation

/-! ### 6. Orthogonal linear combinations of two distinct permutation matrices -/

section TwoPermutations

/-- **No non-trivial orthogonal combination of two distinct permutation matrices**: over an
integral domain `R` with `2 ≠ 0`, if `P, Q ∈ permMatrices n R` satisfy `P ≠ Q` and
`α • P + β • Q ∈ Matrix.orthogonalGroup n R`, then `α = 0 ∨ β = 0`. -/
theorem eq_zero_or_eq_zero_of_two_perm_orthogonal
    {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [IsDomain R] [NeZero (2 : R)]
    {P Q : Matrix n n R} {α β : R}
    (hP : P ∈ permMatrices n R) (hQ : Q ∈ permMatrices n R) (hne : P ≠ Q)
    (hOrth : α • P + β • Q ∈ Matrix.orthogonalGroup n R) :
    α = 0 ∨ β = 0 := by
  obtain ⟨σ, rfl⟩ := mem_permMatrices_iff.mp hP
  obtain ⟨τ, rfl⟩ := mem_permMatrices_iff.mp hQ
  have hex : ∃ i₀ : n, σ i₀ ≠ τ i₀ := by
    by_contra! hall
    exact hne ((Equiv.ext hall) ▸ rfl)
  obtain ⟨i₀, hi₀⟩ := hex
  have : Nonempty n := ⟨i₀⟩
  let A : Matrix n n R := α • σ.permMatrix R + β • τ.permMatrix R
  have hsum_sq : (α + β) ^ 2 = 1 := sq_eq_one_of_mem_orthogonalGroup_of_row_col_sum_eq hOrth
    (fun i ↦ by simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, sum_row_permMatrix, mul_one])
    (fun j ↦ by simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, sum_col_permMatrix, mul_one])
  have hnorm : ∑ j : n, A i₀ j * A i₀ j = 1 := by
    simpa only [Matrix.mul_apply, transpose_apply, Matrix.one_apply_eq] using
      congrFun (congrFun ((mem_orthogonalGroup_iff n R).mp hOrth) i₀) i₀
  have hnorm_eq : ∑ j : n, A i₀ j * A i₀ j = α ^ 2 + β ^ 2 :=
    sum_row_sq_of_two_support A i₀ (σ i₀) (τ i₀) hi₀
      (by simp [A, hi₀.symm]) (by simp [A, hi₀])
      (fun j hj₁ hj₂ ↦ by simp [A, Ne.symm hj₁, Ne.symm hj₂])
  rw [hnorm_eq] at hnorm
  exact mul_eq_zero.mp ((mul_eq_zero.mp (show (2 : R) * (α * β) = 0 by
    linear_combination hsum_sq - hnorm)).resolve_left (NeZero.ne (2 : R)))

/-- Over a nonempty finite index type `n` and an integral domain `R` with `2 ≠ 0`, any orthogonal
linear combination `α • P + β • Q` of two distinct permutation matrices `P, Q ∈ permMatrices n R`
is a signed permutation matrix (`± (α • P + β • Q) ∈ permMatrices n R`). -/
theorem mem_or_neg_mem_permMatrices_of_two_perm_orthogonal
    {n R : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [CommRing R] [IsDomain R] [NeZero (2 : R)]
    {P Q : Matrix n n R} (hP : P ∈ permMatrices n R) (hQ : Q ∈ permMatrices n R) (hne : P ≠ Q)
    {α β : R} (hOrth : α • P + β • Q ∈ Matrix.orthogonalGroup n R) :
    α • P + β • Q ∈ permMatrices n R ∨ -(α • P + β • Q) ∈ permMatrices n R := by
  have hsmul {M : Matrix n n R} (hM : M ∈ permMatrices n R) {c : R}
      (hc : c • M ∈ Matrix.orthogonalGroup n R) :
      c • M ∈ permMatrices n R ∨ -(c • M) ∈ permMatrices n R := by
    obtain ⟨σ, rfl⟩ := mem_permMatrices_iff.mp hM
    rcases sq_eq_one_iff.mp (sq_eq_one_of_mem_orthogonalGroup_of_row_col_sum_eq (s := c) hc
      (fun _ ↦ by simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_row_permMatrix,
        mul_one])
      (fun _ ↦ by simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_col_permMatrix,
        mul_one])) with rfl | rfl
    · simp
    · simp
  rcases eq_zero_or_eq_zero_of_two_perm_orthogonal hP hQ hne hOrth with rfl | rfl
  · simpa using hsmul hQ (by simpa using hOrth)
  · simpa using hsmul hP (by simpa using hOrth)

/-- No real `4 × 4` orthogonal matrix is a non-trivial linear combination (`α ≠ 0`, `β ≠ 0`) of two
distinct permutation matrices. -/
theorem not_exists_orthogonal_two_perm_nontrivial :
    ¬ ∃ (P Q : Matrix (Fin 4) (Fin 4) ℝ) (α β : ℝ),
      P ∈ permMatrices (Fin 4) ℝ ∧ Q ∈ permMatrices (Fin 4) ℝ ∧ P ≠ Q ∧
        α ≠ 0 ∧ β ≠ 0 ∧ α • P + β • Q ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
  rintro ⟨P, Q, α, β, hP, hQ, hne, hα, hβ, hOrth⟩
  exact (eq_zero_or_eq_zero_of_two_perm_orthogonal hP hQ hne hOrth).elim hα hβ

end TwoPermutations

end Papers.arxiv_2303_06467
