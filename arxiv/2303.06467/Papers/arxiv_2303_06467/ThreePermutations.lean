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

public import Papers.arxiv_2303_06467.HadamardDecomposition
public import PaperLib.LinearAlgebra.Matrix.Permutative.OrderThree

/-!
# Orthogonal Linear Combinations of Three Permutation Matrices and Block Direct Sums

Order-`1`, order-`2`, and order-`3` orthogonal permutative matrix (OPM) and permutation-span
bridges, complete classification of orthogonal linear combinations of three distinct `4 × 4`
permutation matrices, and complete characterizations and sharpness counterexamples for `(1, 3)` and
`(2, 2)` block direct sums of OPMs in `Matrix.permSpan (Fin 4)` for Mandal and Adhikari,
*A characterization of orthogonal permutative matrices of order 4* (`arXiv:2303.06467`), proved
over general domains and fields of characteristic not `2` with explicit real (`ℝ`) specializations
under standard Lean axioms.

## Main declarations

- Order-`1`, order-`2`, and order-`3` span and OPM bridges:
  `isOrthogonalPermutative_fin_one_iff`, `isOrthogonalPermutative_fin_two_iff`,
  `mem_permSpan_fin_three_of_row_col_sum_eq`, `blockOneThree_mem_permSpan_iff`,
  `blockOneThree_isOrthogonalPermutative_of_mem_permSpan`.
- Classification of orthogonal linear combinations of three distinct permutation matrices:
  `eq_signed_perm_or_blockOneThree_of_three_perm_orthogonal`,
  `eq_signed_perm_or_blockOneThree_pm_one_of_three_perm_orthogonal`,
  `eq_signed_perm_or_blockOneThree_of_three_perm_orthogonal_real`.
- `(1, 3)` and `(2, 2)` block direct sums of OPMs in `Matrix.permSpan (Fin 4)` and sharpness
  counterexamples:
  `blockOneThree_mem_permSpan_orthogonalGroup_iff`,
  `blockOneThree_mem_permSpan_orthogonalGroup_real_iff`,
  `mem_opmThreeFamilies_of_permMatrix_mul_eq_blockOneThree`,
  `mem_opmThreeFamilies_of_permMatrix_mul_eq_blockOneThree_real`,
  `isPermutative_blockOneThree_one_iff_mem_permMatrices`,
  `isPermutative_blockOneThree_neg_one_iff_neg_mem_permMatrices`,
  `eq_signed_perm_of_blockTwoTwo_mem_permSpan_orthogonalGroup`,
  `eq_signed_perm_of_blockTwoTwo_mem_permSpan_orthogonalGroup_real`,
  `counterexample_remark_blockOneThree_permutative`,
  `counterexample_remark_blockTwoTwo_not_permMatrix`.

## Source correspondence

Corresponds to `main.tex`, Section 3 (lines 637–710 and 880–894):
- `\label{Proposition:lsum 3permutations}`:
  `isOrthogonalPermutative_fin_one_iff`,
  `mem_permSpan_fin_three_of_row_col_sum_eq`,
  `blockOneThree_mem_permSpan_iff`,
  `blockOneThree_isOrthogonalPermutative_of_mem_permSpan`,
  `eq_signed_perm_or_blockOneThree_of_three_perm_orthogonal`,
  `eq_signed_perm_or_blockOneThree_pm_one_of_three_perm_orthogonal`,
  `eq_signed_perm_or_blockOneThree_of_three_perm_orthogonal_real`.
- Section 3 closing remark on direct sums of OPMs (lines 880–893):
  `isOrthogonalPermutative_fin_two_iff`,
  `blockOneThree_mem_permSpan_orthogonalGroup_iff`,
  `blockOneThree_mem_permSpan_orthogonalGroup_real_iff`,
  `mem_opmThreeFamilies_of_permMatrix_mul_eq_blockOneThree`,
  `mem_opmThreeFamilies_of_permMatrix_mul_eq_blockOneThree_real`,
  `isPermutative_blockOneThree_one_iff_mem_permMatrices`,
  `isPermutative_blockOneThree_neg_one_iff_neg_mem_permMatrices`,
  `eq_signed_perm_of_blockTwoTwo_mem_permSpan_orthogonalGroup`,
  `eq_signed_perm_of_blockTwoTwo_mem_permSpan_orthogonalGroup_real`,
  `counterexample_remark_blockOneThree_permutative`,
  `counterexample_remark_blockTwoTwo_not_permMatrix`.

## Formalization notes

- The closing remark on direct sums of OPMs asserts unguardedly that `1 ⊕ B` (`B ∈ X̄₁ ∪ Z̄₁`) is
  not permutative and that `(2, 2)` direct sums of permutative matrices in `O_4(ℝ) ∩ L` lie in
  `𝒫_4`: `1 ⊕ I_3 = I_4` is permutative (`counterexample_remark_blockOneThree_permutative`,
  sharply characterized by `isPermutative_blockOneThree_one_iff_mem_permMatrices` and
  `isPermutative_blockOneThree_neg_one_iff_neg_mem_permMatrices`), and
  `(-I_2) ⊕ (-I_2) = -I_4 ∉ 𝒫_4` requires allowing `-A ∈ 𝒫_4`
  (`counterexample_remark_blockTwoTwo_not_permMatrix`,
  `eq_signed_perm_of_blockTwoTwo_mem_permSpan_orthogonalGroup`).
-/

public section

namespace Papers.arxiv_2303_06467

open Matrix

/-! ### 1. Shared file-local helpers on permutation matrices and block indexing -/

section PrivateHelpers

private lemma permMatrix_apply_ite' {n R : Type*} [DecidableEq n] [Zero R] [One R]
    (σ : Equiv.Perm n) (i j : n) : σ.permMatrix R i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

private lemma mem_permSpan_of_mem_permMatrices {n R : Type*} [DecidableEq n] [Semiring R]
    {M : Matrix n n R} (h : M ∈ permMatrices n R) : M ∈ permSpan n R := by
  obtain ⟨σ, rfl⟩ := mem_permMatrices_iff.mp h
  exact permMatrix_mem_permSpan σ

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

/-! ### 2. Small-order OPM characterizations and `Fin 3` row/column-sum span theorem -/

section SmallOrderBridges

/-- A `1 × 1` matrix `Matrix.of (fun _ _ : Fin 1 ↦ u)` over an integral domain is an orthogonal
permutative matrix if and only if `u = 1 ∨ u = -1`. -/
theorem isOrthogonalPermutative_fin_one_iff {R : Type*} [CommRing R] [IsDomain R] (u : R) :
    (Matrix.of fun (_ _ : Fin 1) ↦ u).IsOrthogonalPermutative ↔ u = 1 ∨ u = -1 := by
  rw [isOrthogonalPermutative_iff]
  refine ⟨fun ⟨hOrth, _⟩ ↦ ?_, fun hu ↦ ⟨?_, IsPermutative.const u⟩⟩
  · have h00 := congrFun (congrFun ((mem_orthogonalGroup_iff (Fin 1) R).mp hOrth) 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, transpose_apply,
      Matrix.one_apply_eq] at h00
    exact sq_eq_one_iff.mp (by rwa [sq])
  · rw [mem_orthogonalGroup_iff]
    ext a b
    fin_cases a
    fin_cases b
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, transpose_apply,
      Matrix.one_apply_eq, ← sq]
    exact sq_eq_one_iff.mpr hu

private lemma perm_fin_two_cases (σ : Equiv.Perm (Fin 2)) : σ = 1 ∨ σ = Equiv.swap 0 1 := by
  revert σ
  decide

/-- Over an integral domain `R` with `2 ≠ 0`, a `2 × 2` matrix is an orthogonal permutative matrix
if and only if either `U ∈ permMatrices (Fin 2) R` or `-U ∈ permMatrices (Fin 2) R`. -/
theorem isOrthogonalPermutative_fin_two_iff {R : Type*} [CommRing R] [IsDomain R] [NeZero (2 : R)]
    {U : Matrix (Fin 2) (Fin 2) R} :
    U.IsOrthogonalPermutative ↔ U ∈ permMatrices (Fin 2) R ∨ -U ∈ permMatrices (Fin 2) R := by
  rw [mem_permMatrices_iff, mem_permMatrices_iff]
  refine ⟨fun hOPM ↦ ?_, ?_⟩
  · obtain ⟨hOrth, hPerm⟩ := (isOrthogonalPermutative_iff U).mp hOPM
    obtain ⟨σ, hσ⟩ := (isPermutative_iff U).mp hPerm 0 1
    have hR := (mem_orthogonalGroup_iff (Fin 2) R).mp hOrth
    have h00 : U 0 0 * U 0 0 + U 0 1 * U 0 1 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hR 0) 0
    have h01 : U 0 0 * U 1 0 + U 0 1 * U 1 1 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hR 0) 1
    rcases perm_fin_two_cases σ with rfl | rfl
    · simp only [Equiv.Perm.one_apply] at hσ
      rw [hσ 0, hσ 1, h00] at h01
      exact (one_ne_zero h01).elim
    · have h10 : U 1 0 = U 0 1 := by simpa using hσ 0
      have h11 : U 1 1 = U 0 0 := by simpa using hσ 1
      rw [h10, h11] at h01
      rcases mul_eq_zero.mp ((mul_eq_zero.mp (show (2 : R) * (U 0 0 * U 0 1) = 0 by
          linear_combination h01)).resolve_left (NeZero.ne (2 : R))) with hx | hy
      · rw [hx] at h00 h11
        rcases sq_eq_one_iff.mp (show U 0 1 ^ 2 = 1 by linear_combination h00) with hy1 | hy1
        · exact Or.inl ⟨Equiv.swap 0 1, by
            ext i j; fin_cases i <;> fin_cases j <;> simp [hx, hy1, h10, h11]⟩
        · exact Or.inr ⟨Equiv.swap 0 1, by
            ext i j; fin_cases i <;> fin_cases j <;> simp [hx, hy1, h10, h11]⟩
      · rw [hy] at h00 h10
        rcases sq_eq_one_iff.mp (show U 0 0 ^ 2 = 1 by linear_combination h00) with hx1 | hx1
        · exact Or.inl ⟨1, by
            ext i j; fin_cases i <;> fin_cases j <;> simp [hx1, hy, h10, h11]⟩
        · exact Or.inr ⟨1, by
            ext i j; fin_cases i <;> fin_cases j <;> simp [hx1, hy, h10, h11]⟩
  · rintro (⟨σ, rfl⟩ | ⟨σ, hσ⟩)
    · exact isOrthogonalPermutative_permMatrix σ
    · exact ((neg_neg U).symm.trans (congrArg Neg.neg hσ.symm)) ▸
        (isOrthogonalPermutative_permMatrix σ).neg

private lemma eq_five_perm_sum_of_row_col_sum_eq {R : Type*} [Ring R]
    {X : Matrix (Fin 3) (Fin 3) R} {s : R}
    (hrow : ∀ i : Fin 3, ∑ j : Fin 3, X i j = s) (hcol : ∀ j : Fin 3, ∑ i : Fin 3, X i j = s) :
    X = X 1 1 • (1 : Matrix (Fin 3) (Fin 3) R) +
      (X 0 1 - X 1 0 + X 0 2) • (Equiv.addRight (1 : Fin 3)).permMatrix R +
      X 0 2 • (Equiv.addRight (2 : Fin 3)).permMatrix R +
      (X 1 0 - X 0 2) • (Equiv.swap (0 : Fin 3) 1).permMatrix R +
      (X 0 0 - X 1 1) • (Equiv.swap (1 : Fin 3) 2).permMatrix R := by
  have hr0 : X 0 0 + (X 0 1 + X 0 2) = s := by simpa [Fin.sum_univ_three, add_assoc] using hrow 0
  have hr1 : X 1 0 + (X 1 1 + X 1 2) = s := by simpa [Fin.sum_univ_three, add_assoc] using hrow 1
  have hc0 : X 0 0 + (X 1 0 + X 2 0) = s := by simpa [Fin.sum_univ_three, add_assoc] using hcol 0
  have hc1 : X 0 1 + (X 1 1 + X 2 1) = s := by simpa [Fin.sum_univ_three, add_assoc] using hcol 1
  have hc2 : X 0 2 + (X 1 2 + X 2 2) = s := by simpa [Fin.sum_univ_three, add_assoc] using hcol 2
  have h12 : X 1 2 = X 0 1 - X 1 0 + X 0 2 + (X 0 0 - X 1 1) := by
    calc X 1 2 = (X 1 0 + (X 1 1 + X 1 2)) - X 1 0 - X 1 1 := by abel
      _ = (X 0 0 + (X 0 1 + X 0 2)) - X 1 0 - X 1 1 := by rw [hr1, hr0]
      _ = X 0 1 - X 1 0 + X 0 2 + (X 0 0 - X 1 1) := by abel
  have h20 : X 2 0 = X 0 1 - X 1 0 + X 0 2 := by
    calc X 2 0 = (X 0 0 + (X 1 0 + X 2 0)) - X 0 0 - X 1 0 := by abel
      _ = (X 0 0 + (X 0 1 + X 0 2)) - X 0 0 - X 1 0 := by rw [hc0, hr0]
      _ = X 0 1 - X 1 0 + X 0 2 := by abel
  have h21 : X 2 1 = X 0 2 + (X 0 0 - X 1 1) := by
    calc X 2 1 = (X 0 1 + (X 1 1 + X 2 1)) - X 0 1 - X 1 1 := by abel
      _ = (X 0 0 + (X 0 1 + X 0 2)) - X 0 1 - X 1 1 := by rw [hc1, hr0]
      _ = X 0 2 + (X 0 0 - X 1 1) := by abel
  have h22 : X 2 2 = X 1 1 + (X 1 0 - X 0 2) := by
    calc X 2 2 = (X 0 2 + (X 1 2 + X 2 2)) - X 0 2 - X 1 2 := by abel
      _ = (X 1 0 + (X 1 1 + X 1 2)) - X 0 2 - X 1 2 := by rw [hc2, hr1]
      _ = X 1 1 + (X 1 0 - X 0 2) := by abel
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    permMatrix_apply_ite', mul_ite, mul_one, mul_zero]
  fin_cases i <;> fin_cases j
  · change X 0 0 = X 1 1 + 0 + 0 + 0 + (X 0 0 - X 1 1); abel
  · change X 0 1 = 0 + (X 0 1 - X 1 0 + X 0 2) + 0 + (X 1 0 - X 0 2) + 0; abel
  · change X 0 2 = 0 + 0 + X 0 2 + 0 + 0; abel
  · change X 1 0 = 0 + 0 + X 0 2 + (X 1 0 - X 0 2) + 0; abel
  · change X 1 1 = X 1 1 + 0 + 0 + 0 + 0; abel
  · change X 1 2 = 0 + (X 0 1 - X 1 0 + X 0 2) + 0 + 0 + (X 0 0 - X 1 1); rw [h12]; abel
  · change X 2 0 = 0 + (X 0 1 - X 1 0 + X 0 2) + 0 + 0 + 0; rw [h20]; abel
  · change X 2 1 = 0 + 0 + X 0 2 + 0 + (X 0 0 - X 1 1); rw [h21]; abel
  · change X 2 2 = X 1 1 + 0 + 0 + (X 1 0 - X 0 2) + 0; rw [h22]; abel

/-- **Farahat--Mirsky / Birkhoff span theorem for `3 × 3` matrices**: over any ring `R`, every
`3 × 3` matrix `X` with constant row sums `s` and constant column sums `s` belongs to
`Matrix.permSpan (Fin 3) R`. -/
theorem mem_permSpan_fin_three_of_row_col_sum_eq {R : Type*} [Ring R]
    {X : Matrix (Fin 3) (Fin 3) R} {s : R}
    (hrow : ∀ i : Fin 3, ∑ j : Fin 3, X i j = s) (hcol : ∀ j : Fin 3, ∑ i : Fin 3, X i j = s) :
    X ∈ permSpan (Fin 3) R := by
  rw [eq_five_perm_sum_of_row_col_sum_eq hrow hcol]
  exact add_mem (add_mem (add_mem (add_mem (Submodule.smul_mem _ _ one_mem_permSpan)
    (Submodule.smul_mem _ _ (permMatrix_mem_permSpan _)))
    (Submodule.smul_mem _ _ (permMatrix_mem_permSpan _)))
    (Submodule.smul_mem _ _ (permMatrix_mem_permSpan _)))
    (Submodule.smul_mem _ _ (permMatrix_mem_permSpan _))

private def liftPermThree (σ : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 4) :=
  finSumFinEquiv.symm.trans (((Equiv.refl (Fin 1)).sumCongr σ).trans finSumFinEquiv)

private lemma smul_liftPermThree_permMatrix {R : Type*} [Semiring R]
    (c : R) (σ : Equiv.Perm (Fin 3)) :
    c • (liftPermThree σ).permMatrix R = blockOneThree c (c • σ.permMatrix R) := by
  rw [blockOneThree_def]
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, reindex_apply, submatrix_apply, permMatrix_apply_ite']
  obtain ⟨si, rfl⟩ := (finSumFinEquiv (m := 1) (n := 3)).surjective i
  obtain ⟨sj, rfl⟩ := (finSumFinEquiv (m := 1) (n := 3)).surjective j
  have hiff : liftPermThree σ (finSumFinEquiv si) = finSumFinEquiv sj ↔
      (Equiv.refl (Fin 1)).sumCongr σ si = sj := by
    simp [liftPermThree, (finSumFinEquiv (m := 1) (n := 3)).injective.eq_iff]
  simp only [Equiv.symm_apply_apply]
  rcases si with a | a <;> rcases sj with b | b
  · fin_cases a; fin_cases b; simp [liftPermThree]
  · simp [hiff]
  · simp [hiff]
  · simp [hiff]

private lemma blockOneThree_add {R : Type*} [AddZeroClass R]
    (u₁ u₂ : R) (X₁ X₂ : Matrix (Fin 3) (Fin 3) R) :
    blockOneThree u₁ X₁ + blockOneThree u₂ X₂ = blockOneThree (u₁ + u₂) (X₁ + X₂) := by
  rw [blockOneThree_def, blockOneThree_def, blockOneThree_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [finOneThree_symm_eq]

/-- Over any ring `R`, `blockOneThree u X` belongs to `Matrix.permSpan (Fin 4) R` if and only if
every row sum and every column sum of `X` equals `u`. -/
theorem blockOneThree_mem_permSpan_iff {R : Type*} [Ring R]
    {u : R} {X : Matrix (Fin 3) (Fin 3) R} :
    blockOneThree u X ∈ permSpan (Fin 4) R ↔
      (∀ i : Fin 3, ∑ j : Fin 3, X i j = u) ∧ (∀ j : Fin 3, ∑ i : Fin 3, X i j = u) := by
  refine ⟨fun hSpan ↦ ?_, fun ⟨hrow, hcol⟩ ↦ ?_⟩
  · obtain ⟨s, hr, hc⟩ := exists_row_col_sum_eq_of_mem_permSpan hSpan
    have hu : u = s := (sum_row_blockOneThree_zero u X).symm.trans (hr 0)
    subst hu
    exact ⟨fun a ↦ (sum_row_blockOneThree_succ u X a).symm.trans (hr a.succ),
      fun b ↦ (sum_col_blockOneThree_succ u X b).symm.trans (hc b.succ)⟩
  · have hr0 : X 0 0 + (X 0 1 + X 0 2) = u := by simpa [Fin.sum_univ_three, add_assoc] using hrow 0
    have hcsum : X 1 1 + (X 0 1 - X 1 0 + X 0 2) + X 0 2 + (X 1 0 - X 0 2) +
        (X 0 0 - X 1 1) = u := by
      calc X 1 1 + (X 0 1 - X 1 0 + X 0 2) + X 0 2 + (X 1 0 - X 0 2) + (X 0 0 - X 1 1)
          = X 0 0 + (X 0 1 + X 0 2) := by abel
        _ = u := hr0
    have hexp : blockOneThree u X =
        X 1 1 • (liftPermThree 1).permMatrix R +
          (X 0 1 - X 1 0 + X 0 2) • (liftPermThree (Equiv.addRight 1)).permMatrix R +
          X 0 2 • (liftPermThree (Equiv.addRight 2)).permMatrix R +
          (X 1 0 - X 0 2) • (liftPermThree (Equiv.swap 0 1)).permMatrix R +
          (X 0 0 - X 1 1) • (liftPermThree (Equiv.swap 1 2)).permMatrix R := by
      simp only [smul_liftPermThree_permMatrix, blockOneThree_add, hcsum]
      congr 1
      simpa only [permMatrix_one] using eq_five_perm_sum_of_row_col_sum_eq hrow hcol
    rw [hexp]
    exact add_mem (add_mem (add_mem (add_mem (Submodule.smul_mem _ _ (permMatrix_mem_permSpan _))
      (Submodule.smul_mem _ _ (permMatrix_mem_permSpan _)))
      (Submodule.smul_mem _ _ (permMatrix_mem_permSpan _)))
      (Submodule.smul_mem _ _ (permMatrix_mem_permSpan _)))
      (Submodule.smul_mem _ _ (permMatrix_mem_permSpan _))

/-- Over a field `K` of characteristic not `2`, if `blockOneThree u X` lies in both
`Matrix.permSpan (Fin 4) K` and `Matrix.orthogonalGroup (Fin 4) K`, then `u ∈ {1, -1}` and `X` is
an order-`3` orthogonal permutative matrix. -/
theorem blockOneThree_isOrthogonalPermutative_of_mem_permSpan
    {K : Type*} [Field K] [NeZero (2 : K)] {u : K} {X : Matrix (Fin 3) (Fin 3) K}
    (hSpan : blockOneThree u X ∈ permSpan (Fin 4) K)
    (hOrth : blockOneThree u X ∈ Matrix.orthogonalGroup (Fin 4) K) :
    (u = 1 ∨ u = -1) ∧ X.IsOrthogonalPermutative := by
  obtain ⟨hrow, hcol⟩ := blockOneThree_mem_permSpan_iff.mp hSpan
  obtain ⟨hu2, hXorth⟩ := blockOneThree_mem_orthogonalGroup_iff.mp hOrth
  exact ⟨sq_eq_one_iff.mp hu2, (isOrthogonalPermutative_iff X).mpr ⟨hXorth,
    (mem_permSpan_iff_isPermutative_of_mem_orthogonalGroup_fin_three hXorth).mp
      (mem_permSpan_fin_three_of_row_col_sum_eq hrow hcol)⟩⟩

end SmallOrderBridges

/-! ### 3. Orthogonal linear combinations of three distinct permutation matrices -/

section ThreePermutations

private lemma mem_or_neg_mem_permMatrices_of_row_single_entry
    {n R : Type*} [Fintype n] [DecidableEq n] [Nonempty n] [CommRing R] [IsDomain R]
    {M : Matrix n n R} (hOrth : M ∈ Matrix.orthogonalGroup n R)
    {c : R} {f : n → n} (hf : ∀ i j : n, M i j = if f i = j then c else 0) :
    M ∈ permMatrices n R ∨ -M ∈ permMatrices n R := by
  have hR := (mem_orthogonalGroup_iff n R).mp hOrth
  let i₀ : n := Classical.arbitrary n
  have hc2 : c ^ 2 = 1 := by
    have hdiag := congrFun (congrFun hR i₀) i₀
    simp only [Matrix.mul_apply, transpose_apply, hf, Matrix.one_apply_eq] at hdiag
    rw [Finset.sum_eq_single (f i₀)] at hdiag
    · simpa only [↓reduceIte, ← sq] using hdiag
    · intro j _ hne; simp [Ne.symm hne]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hinj : Function.Injective f := fun i₁ i₂ heq ↦ by
    by_contra hne
    have hoff := congrFun (congrFun hR i₁) i₂
    simp only [Matrix.mul_apply, transpose_apply, hf, heq, Matrix.one_apply_ne hne] at hoff
    rw [Finset.sum_eq_single (f i₂)] at hoff
    · simp only [↓reduceIte, ← sq, hc2] at hoff; exact one_ne_zero hoff
    · intro j _ hjne; simp [Ne.symm hjne]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  let π : Equiv.Perm n := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  have hM : M = c • π.permMatrix R := by ext i j; simp [hf, π]
  rcases sq_eq_one_iff.mp hc2 with rfl | rfl
  · exact Or.inl (mem_permMatrices_iff.mpr ⟨π, by simp [hM]⟩)
  · exact Or.inr (mem_permMatrices_iff.mpr ⟨π, by simp [hM]⟩)

private lemma exists_fourth_fin_four {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ d : Fin 4, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧
      insert a (insert b (insert c ({d} : Finset (Fin 4)))) = Finset.univ := by
  let s₃ : Finset (Fin 4) := ((Finset.univ.erase a).erase b).erase c
  have hb₁ : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have hc₂ : c ∈ (Finset.univ.erase a).erase b :=
    Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ c⟩⟩
  have hcard₃ : s₃.card = 1 := by
    rw [Finset.card_erase_of_mem hc₂, Finset.card_erase_of_mem hb₁,
      Finset.card_erase_of_mem (Finset.mem_univ a)]
    decide
  obtain ⟨d, hd⟩ := Finset.card_pos.mp (hcard₃ ▸ Nat.one_pos)
  have hdc : d ≠ c := (Finset.mem_erase.mp hd).1
  have hdb : d ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
  have hda : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2).1
  refine ⟨d, hda, hdb, hdc, Finset.eq_univ_of_card _ ?_⟩
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, hda.symm]),
    Finset.card_insert_of_notMem (by simp [hbc, hdb.symm]),
    Finset.card_insert_of_notMem (by simp [hdc.symm]), Finset.card_singleton]
  rfl

private lemma sum_fin_four_of_distinct {R : Type*} [AddCommMonoid R]
    {a b c d : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (huniv : insert a (insert b (insert c ({d} : Finset (Fin 4)))) = Finset.univ) (f : Fin 4 → R) :
    ∑ k : Fin 4, f k = f a + f b + f c + f d := by
  rw [← huniv, Finset.sum_insert (by simp [hab, hac, had]), Finset.sum_insert (by simp [hbc, hbd]),
    Finset.sum_insert (by simp [hcd]), Finset.sum_singleton]
  abel

private lemma sq_sum_three_perm {R : Type*} [CommRing R]
    {π₁ π₂ π₃ : Equiv.Perm (Fin 4)} {c₁ c₂ c₃ : R}
    (hOrth : c₁ • π₁.permMatrix R + c₂ • π₂.permMatrix R + c₃ • π₃.permMatrix R ∈
      Matrix.orthogonalGroup (Fin 4) R) : (c₁ + c₂ + c₃) ^ 2 = 1 :=
  sq_eq_one_of_mem_orthogonalGroup_of_row_col_sum_eq hOrth
    (fun i ↦ by simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, sum_row_permMatrix, mul_one])
    (fun j ↦ by simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, sum_col_permMatrix, mul_one])

private lemma row_sq_of_two_perm_collision {R : Type*} [CommRing R]
    {π₁ π₂ π₃ : Equiv.Perm (Fin 4)} {c₁ c₂ c₃ : R} {i : Fin 4}
    (h₁₂ : π₂ i = π₁ i) (h₁₃ : π₃ i ≠ π₁ i)
    (hOrth : c₁ • π₁.permMatrix R + c₂ • π₂.permMatrix R + c₃ • π₃.permMatrix R ∈
      Matrix.orthogonalGroup (Fin 4) R) : (c₁ + c₂) ^ 2 + c₃ ^ 2 = 1 := by
  let M := c₁ • π₁.permMatrix R + c₂ • π₂.permMatrix R + c₃ • π₃.permMatrix R
  refine (sum_row_sq_of_two_support M i (π₁ i) (π₃ i) h₁₃.symm
    (by simp [M, h₁₂, h₁₃])
    (by simp [M, h₁₂, h₁₃.symm])
    (fun j hj₁ hj₃ ↦ by simp [M, h₁₂, Ne.symm hj₁, Ne.symm hj₃])).symm.trans
    ?_
  simpa only [Matrix.mul_apply, transpose_apply, Matrix.one_apply_eq] using
    congrFun (congrFun ((mem_orthogonalGroup_iff (Fin 4) R).mp hOrth) i) i

private lemma row_sq_of_three_distinct {R : Type*} [CommRing R]
    {τ₂ τ₃ : Equiv.Perm (Fin 4)} {α β γ : R} {i : Fin 4}
    (h₂ : τ₂ i ≠ i) (h₃ : τ₃ i ≠ i) (h₂₃ : τ₂ i ≠ τ₃ i)
    (hOrth : α • (1 : Matrix (Fin 4) (Fin 4) R) + β • τ₂.permMatrix R + γ • τ₃.permMatrix R ∈
      Matrix.orthogonalGroup (Fin 4) R) : α ^ 2 + β ^ 2 + γ ^ 2 = 1 := by
  let A' := α • (1 : Matrix (Fin 4) (Fin 4) R) + β • τ₂.permMatrix R + γ • τ₃.permMatrix R
  obtain ⟨d, hdi, hd₂, hd₃, huniv⟩ := exists_fourth_fin_four h₂.symm h₃.symm h₂₃
  have hdiag : ∑ k : Fin 4, A' i k * A' i k = 1 := by
    simpa only [Matrix.mul_apply, transpose_apply, Matrix.one_apply_eq] using
      congrFun (congrFun ((mem_orthogonalGroup_iff (Fin 4) R).mp hOrth) i) i
  rw [sum_fin_four_of_distinct h₂.symm h₃.symm hdi.symm h₂₃ hd₂.symm hd₃.symm huniv] at hdiag
  have hi : A' i i = α := by simp [A', h₂, h₃]
  have hτ₂ : A' i (τ₂ i) = β := by simp [A', h₂.symm, h₂₃.symm]
  have hτ₃ : A' i (τ₃ i) = γ := by simp [A', h₃.symm, h₂₃]
  have hd : A' i d = 0 := by simp [A', hdi.symm, Ne.symm hd₂, Ne.symm hd₃]
  rw [hi, hτ₂, hτ₃, hd] at hdiag
  linear_combination hdiag

private lemma false_of_all_rows_three_distinct {R : Type*} [CommRing R] [IsDomain R]
    [NeZero (2 : R)] {τ₂ τ₃ : Equiv.Perm (Fin 4)}
    (hdisj : ∀ i : Fin 4, τ₂ i ≠ i ∧ τ₃ i ≠ i ∧ τ₂ i ≠ τ₃ i)
    {α β γ : R} (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (hOrth : α • (1 : Matrix (Fin 4) (Fin 4) R) + β • τ₂.permMatrix R + γ • τ₃.permMatrix R ∈
      Matrix.orthogonalGroup (Fin 4) R) : False := by
  let A' := α • (1 : Matrix (Fin 4) (Fin 4) R) + β • τ₂.permMatrix R + γ • τ₃.permMatrix R
  have hsum_sq : (α + β + γ) ^ 2 = 1 :=
    sq_sum_three_perm (π₁ := 1) (by simpa only [permMatrix_one] using hOrth)
  have hnorm0 := row_sq_of_three_distinct (hdisj 0).1 (hdisj 0).2.1 (hdisj 0).2.2 hOrth
  have he2 : α * β + α * γ + β * γ = 0 := (mul_eq_zero.mp (show
    (2 : R) * (α * β + α * γ + β * γ) = 0 by linear_combination hsum_sq - hnorm0)).resolve_left
    (NeZero.ne (2 : R))
  obtain ⟨j₀, hj₀0, hj₀₂, hj₀₃, huniv⟩ :=
    exists_fourth_fin_four (hdisj 0).1.symm (hdisj 0).2.1.symm (hdisj 0).2.2
  have hoff : ∑ k : Fin 4, A' 0 k * A' j₀ k = 0 := by
    simpa only [Matrix.mul_apply, transpose_apply, Matrix.one_apply_ne hj₀0.symm] using
      congrFun (congrFun ((mem_orthogonalGroup_iff (Fin 4) R).mp hOrth) 0) j₀
  rw [sum_fin_four_of_distinct (hdisj 0).1.symm (hdisj 0).2.1.symm hj₀0.symm
    (hdisj 0).2.2 hj₀₂.symm hj₀₃.symm huniv] at hoff
  rw [show A' 0 0 = α by simp [A', (hdisj 0).1, (hdisj 0).2.1],
    show A' 0 (τ₂ 0) = β by simp [A', (hdisj 0).1.symm, (hdisj 0).2.2.symm],
    show A' 0 (τ₃ 0) = γ by simp [A', (hdisj 0).2.1.symm, (hdisj 0).2.2],
    show A' 0 j₀ = 0 by simp [A', hj₀0.symm, Ne.symm hj₀₂, Ne.symm hj₀₃],
    zero_mul, add_zero] at hoff
  have h₂_cases : τ₂ j₀ = 0 ∨ τ₂ j₀ = τ₃ 0 := by
    have hm : τ₂ j₀ ∈ insert (0 : Fin 4) (insert (τ₂ 0) (insert (τ₃ 0) {j₀})) :=
      huniv.symm ▸ Finset.mem_univ _
    rcases Finset.mem_insert.mp hm with h | hm
    · exact Or.inl h
    · rcases Finset.mem_insert.mp hm with h | hm
      · exact absurd (τ₂.injective h) hj₀0
      · exact (Finset.mem_insert.mp hm).elim Or.inr
          fun h ↦ absurd (Finset.mem_singleton.mp h) (hdisj j₀).1
  have h₃_cases : τ₃ j₀ = 0 ∨ τ₃ j₀ = τ₂ 0 := by
    have hm : τ₃ j₀ ∈ insert (0 : Fin 4) (insert (τ₂ 0) (insert (τ₃ 0) {j₀})) :=
      huniv.symm ▸ Finset.mem_univ _
    rcases Finset.mem_insert.mp hm with h | hm
    · exact Or.inl h
    · rcases Finset.mem_insert.mp hm with h | hm
      · exact Or.inr h
      · exact (Finset.mem_insert.mp hm).elim (fun h ↦ absurd (τ₃.injective h) hj₀0)
          fun h ↦ absurd (Finset.mem_singleton.mp h) (hdisj j₀).2.1
  rcases h₂_cases with h₂j | h₂j <;> rcases h₃_cases with h₃j | h₃j
  · exact (hdisj j₀).2.2 (h₂j.trans h₃j.symm)
  · rw [show A' j₀ 0 = β by simp [A', hj₀0, h₂j, h₃j, (hdisj 0).1],
      show A' j₀ (τ₂ 0) = γ by simp [A', hj₀₂, h₂j, h₃j, (hdisj 0).1.symm],
      show A' j₀ (τ₃ 0) = 0 by simp [A', hj₀₃, h₂j, h₃j, (hdisj 0).2.1.symm, (hdisj 0).2.2],
      mul_zero, add_zero] at hoff
    have hαγ : α + γ = 0 :=
      (mul_eq_zero.mp (show β * (α + γ) = 0 by linear_combination hoff)).resolve_left hβ
    exact hα ((mul_eq_zero.mp (show α * α = 0 by
      linear_combination α * hαγ - he2 + β * hαγ)).resolve_left hα)
  · rw [show A' j₀ 0 = γ by simp [A', hj₀0, h₂j, h₃j, (hdisj 0).2.1],
      show A' j₀ (τ₂ 0) = 0 by simp [A', hj₀₂, h₂j, h₃j, (hdisj 0).1.symm, (hdisj 0).2.2.symm],
      show A' j₀ (τ₃ 0) = β by simp [A', hj₀₃, h₂j, h₃j, (hdisj 0).2.1.symm],
      mul_zero, add_zero] at hoff
    have hαβ : α + β = 0 :=
      (mul_eq_zero.mp (show γ * (α + β) = 0 by linear_combination hoff)).resolve_left hγ
    exact hα ((mul_eq_zero.mp (show α * α = 0 by
      linear_combination α * hαβ - he2 + γ * hαβ)).resolve_left hα)
  · rw [show A' j₀ 0 = 0 by simp [A', hj₀0, h₂j, h₃j, (hdisj 0).1, (hdisj 0).2.1],
      show A' j₀ (τ₂ 0) = γ by simp [A', hj₀₂, h₂j, h₃j, (hdisj 0).2.2.symm],
      show A' j₀ (τ₃ 0) = β by simp [A', hj₀₃, h₂j, h₃j, (hdisj 0).2.2],
      mul_zero, zero_add] at hoff
    exact mul_ne_zero hβ hγ ((mul_eq_zero.mp (show (2 : R) * (β * γ) = 0 by
      linear_combination hoff)).resolve_left (NeZero.ne (2 : R)))

private lemma signed_perm_of_two_collision_types {R : Type*} [CommRing R] [IsDomain R]
    [NeZero (2 : R)] {π₁ π₂ π₃ : Equiv.Perm (Fin 4)} {c₁ c₂ c₃ : R}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hcover : ∀ i : Fin 4, (π₂ i = π₁ i ∧ π₃ i ≠ π₁ i) ∨ (π₃ i = π₁ i ∧ π₂ i ≠ π₁ i))
    {i₂ i₃ : Fin 4} (hi₂ : π₂ i₂ = π₁ i₂ ∧ π₃ i₂ ≠ π₁ i₂)
    (hi₃ : π₃ i₃ = π₁ i₃ ∧ π₂ i₃ ≠ π₁ i₃)
    (hOrth : c₁ • π₁.permMatrix R + c₂ • π₂.permMatrix R + c₃ • π₃.permMatrix R ∈
      Matrix.orthogonalGroup (Fin 4) R) :
    let M := c₁ • π₁.permMatrix R + c₂ • π₂.permMatrix R + c₃ • π₃.permMatrix R
    M ∈ permMatrices (Fin 4) R ∨ -M ∈ permMatrices (Fin 4) R := by
  intro M
  have h2ne : (2 : R) ≠ 0 := NeZero.ne (2 : R)
  have hsum_sq := sq_sum_three_perm hOrth
  have hq₂ := row_sq_of_two_perm_collision hi₂.1 hi₂.2 hOrth
  have hq₃ : (c₁ + c₃) ^ 2 + c₂ ^ 2 = 1 :=
    row_sq_of_two_perm_collision hi₃.1 hi₃.2 (by convert hOrth using 1; abel)
  have hc₂₃ : c₂ = c₃ := sub_eq_zero.mp ((mul_eq_zero.mp (show (2 : R) * c₁ * (c₂ - c₃) = 0 by
    linear_combination hq₂ - hq₃)).resolve_left (mul_ne_zero h2ne hc₁))
  subst hc₂₃
  have hc₁₂ : c₁ + c₂ = 0 := (mul_eq_zero.mp (show (2 : R) * c₂ * (c₁ + c₂) = 0 by
    linear_combination hsum_sq - hq₂)).resolve_left (mul_ne_zero h2ne hc₂)
  refine mem_or_neg_mem_permMatrices_of_row_single_entry hOrth
    (c := c₂) (f := fun i ↦ if π₂ i = π₁ i then π₃ i else π₂ i) fun i j ↦ ?_
  dsimp only [M]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, permMatrix_apply_ite', mul_ite,
    mul_one, mul_zero]
  rcases hcover i with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [h₁]
    simp only [↓reduceIte]
    by_cases hj : π₁ i = j
    · rw [← hj]; simp only [h₂, ↓reduceIte]; linear_combination hc₁₂
    · simp only [hj, ↓reduceIte, zero_add]
  · rw [h₁]
    simp only [h₂, ↓reduceIte]
    by_cases hj : π₁ i = j
    · rw [← hj]; simp only [h₂, ↓reduceIte]; linear_combination hc₁₂
    · simp only [hj, ↓reduceIte, zero_add, add_zero]

private lemma signed_perm_of_all_single_collisions {R : Type*} [CommRing R] [IsDomain R]
    [NeZero (2 : R)] {τ₂ τ₃ : Equiv.Perm (Fin 4)}
    (hτ₂ : τ₂ ≠ 1) (hτ₃ : τ₃ ≠ 1) (hτ₂₃ : τ₂ ≠ τ₃)
    (hcoll : ∀ i : Fin 4,
      (τ₂ i = i ∧ τ₃ i ≠ i) ∨ (τ₂ i ≠ i ∧ τ₃ i = i) ∨ (τ₂ i ≠ i ∧ τ₂ i = τ₃ i))
    {α β γ : R} (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (hOrth : α • (1 : Matrix (Fin 4) (Fin 4) R) + β • τ₂.permMatrix R + γ • τ₃.permMatrix R ∈
      Matrix.orthogonalGroup (Fin 4) R) :
    let A' := α • (1 : Matrix (Fin 4) (Fin 4) R) + β • τ₂.permMatrix R + γ • τ₃.permMatrix R
    A' ∈ permMatrices (Fin 4) R ∨ -A' ∈ permMatrices (Fin 4) R := by
  intro A'
  have h2ne : (2 : R) ≠ 0 := NeZero.ne (2 : R)
  have hM : A' = α • (1 : Equiv.Perm (Fin 4)).permMatrix R + β • τ₂.permMatrix R +
      γ • τ₃.permMatrix R := by simp [A']
  have hOrthM : α • (1 : Equiv.Perm (Fin 4)).permMatrix R + β • τ₂.permMatrix R +
      γ • τ₃.permMatrix R ∈ Matrix.orthogonalGroup (Fin 4) R := by rwa [permMatrix_one]
  have hex_not_a : ∃ i, τ₂ i ≠ i := by by_contra! h; exact hτ₂ (Equiv.ext h)
  have hex_not_b : ∃ i, τ₃ i ≠ i := by by_contra! h; exact hτ₃ (Equiv.ext h)
  have hex_not_c : ∃ i, τ₂ i ≠ τ₃ i := by by_contra! h; exact hτ₂₃ (Equiv.ext h)
  by_cases ha : ∃ ia, τ₂ ia = ia ∧ τ₃ ia ≠ ia
  · obtain ⟨ia, ha₁, ha₂⟩ := ha
    by_cases hb : ∃ ib, τ₂ ib ≠ ib ∧ τ₃ ib = ib
    · obtain ⟨ib, hb₁, hb₂⟩ := hb
      by_cases hc : ∃ ic, τ₂ ic ≠ ic ∧ τ₂ ic = τ₃ ic
      · obtain ⟨ic, hc₁, hc₂⟩ := hc
        have hsum_sq := sq_sum_three_perm hOrthM
        have hqa := row_sq_of_two_perm_collision (π₁ := 1) ha₁ ha₂ hOrthM
        have hqb : (α + γ) ^ 2 + β ^ 2 = 1 :=
          row_sq_of_two_perm_collision (π₁ := 1) hb₂ hb₁ (by convert hOrthM using 1; abel)
        have hqc : (β + γ) ^ 2 + α ^ 2 = 1 :=
          row_sq_of_two_perm_collision hc₂.symm hc₁.symm (by convert hOrthM using 1; abel)
        have hβγ : β = γ := sub_eq_zero.mp ((mul_eq_zero.mp (show (2 : R) * α * (β - γ) = 0 by
          linear_combination hqa - hqb)).resolve_left (mul_ne_zero h2ne hα))
        have hαβ : α = β := sub_eq_zero.mp ((mul_eq_zero.mp (show (2 : R) * γ * (α - β) = 0 by
          linear_combination hqb - hqc)).resolve_left (mul_ne_zero h2ne hγ))
        rw [← hαβ, ← hβγ, ← hαβ] at hsum_sq hqa
        have h4 : (2 : R) * ((2 : R) * (α * α)) = 0 := by linear_combination hsum_sq - hqa
        exact (hα ((mul_eq_zero.mp ((mul_eq_zero.mp
          ((mul_eq_zero.mp h4).resolve_left h2ne)).resolve_left h2ne)).resolve_left hα)).elim
      · push Not at hc
        rw [hM]
        exact signed_perm_of_two_collision_types hα hβ
          (fun i ↦ (hcoll i).elim Or.inl fun h ↦
            h.elim (fun h ↦ Or.inr ⟨h.2, h.1⟩) fun h ↦ (hc i h.1 h.2).elim)
          ⟨ha₁, ha₂⟩ ⟨hb₂, hb₁⟩ hOrthM
    · push Not at hb
      obtain ⟨ic, hic⟩ := hex_not_a
      have hc_ic : τ₂ ic ≠ ic ∧ τ₂ ic = τ₃ ic :=
        (hcoll ic).elim (fun h ↦ (hic h.1).elim) fun h ↦ h.elim (fun h ↦ (hb ic h.1 h.2).elim) id
      have hswap : A' = β • τ₂.permMatrix R + α • (1 : Equiv.Perm (Fin 4)).permMatrix R +
          γ • τ₃.permMatrix R := by rw [hM]; abel
      rw [hswap]
      exact signed_perm_of_two_collision_types hβ hα
        (fun i ↦ (hcoll i).elim (fun h ↦ Or.inl ⟨h.1.symm, fun heq ↦ h.2 (heq.trans h.1)⟩) fun h ↦
          h.elim (fun h ↦ (hb i h.1 h.2).elim) fun h ↦ Or.inr ⟨h.2.symm, h.1.symm⟩)
        ⟨ha₁.symm, fun heq ↦ ha₂ (heq.trans ha₁)⟩ ⟨hc_ic.2.symm, hc_ic.1.symm⟩
        (by convert hOrthM using 1; abel)
  · push Not at ha
    obtain ⟨ib, hib⟩ := hex_not_c
    obtain ⟨ic, hic⟩ := hex_not_b
    have hb_ib : τ₂ ib ≠ ib ∧ τ₃ ib = ib :=
      (hcoll ib).elim (fun h ↦ (h.2 (ha ib h.1)).elim) fun h ↦ h.elim id fun h ↦ (hib h.2).elim
    have hc_ic : τ₂ ic ≠ ic ∧ τ₂ ic = τ₃ ic :=
      (hcoll ic).elim (fun h ↦ (h.2 (ha ic h.1)).elim) fun h ↦ h.elim (fun h ↦ (hic h.2).elim) id
    have hswap : A' = γ • τ₃.permMatrix R + α • (1 : Equiv.Perm (Fin 4)).permMatrix R +
        β • τ₂.permMatrix R := by rw [hM]; abel
    rw [hswap]
    exact signed_perm_of_two_collision_types hγ hα
      (fun i ↦ (hcoll i).elim (fun h ↦ (h.2 (ha i h.1)).elim) fun h ↦
        h.elim (fun h ↦ Or.inl ⟨h.2.symm, fun heq ↦ h.1 (heq.trans h.2)⟩)
          fun h ↦ Or.inr ⟨h.2, fun h' ↦ h.1 (h.2.trans h'.symm)⟩)
      ⟨hb_ib.2.symm, fun heq ↦ hb_ib.1 (heq.trans hb_ib.2)⟩
      ⟨hc_ic.2, fun h' ↦ hc_ic.1 (hc_ic.2.trans h'.symm)⟩ (by convert hOrthM using 1; abel)

/-- **Classification of orthogonal linear combinations of three distinct permutation matrices**:
over any field `K` of characteristic not `2`, if `P, Q, S ∈ permMatrices (Fin 4) K` are pairwise
distinct and `A = α • P + β • Q + γ • S ∈ Matrix.orthogonalGroup (Fin 4) K`, then either
`± A ∈ permMatrices (Fin 4) K` or `X * A * Y = blockOneThree u B` for some
`X, Y ∈ permMatrices (Fin 4) K`, an order-`1` OPM `Matrix.of (fun _ _ ↦ u)`, and an order-`3` OPM
`B`. -/
theorem eq_signed_perm_or_blockOneThree_of_three_perm_orthogonal
    {K : Type*} [Field K] [NeZero (2 : K)] {P Q S : Matrix (Fin 4) (Fin 4) K} {α β γ : K}
    (hP : P ∈ permMatrices (Fin 4) K) (hQ : Q ∈ permMatrices (Fin 4) K)
    (hS : S ∈ permMatrices (Fin 4) K) (hPQ : P ≠ Q) (hQS : Q ≠ S) (hPS : P ≠ S)
    (hOrth : α • P + β • Q + γ • S ∈ Matrix.orthogonalGroup (Fin 4) K) :
    (α • P + β • Q + γ • S ∈ permMatrices (Fin 4) K ∨
      -(α • P + β • Q + γ • S) ∈ permMatrices (Fin 4) K) ∨
      ∃ X Y : Matrix (Fin 4) (Fin 4) K,
        X ∈ permMatrices (Fin 4) K ∧ Y ∈ permMatrices (Fin 4) K ∧
          ∃ (u : K) (B : Matrix (Fin 3) (Fin 3) K),
            (Matrix.of fun (_ _ : Fin 1) ↦ u).IsOrthogonalPermutative ∧
              B.IsOrthogonalPermutative ∧
                X * (α • P + β • Q + γ • S) * Y = blockOneThree u B := by
  by_cases hα : α = 0
  · subst hα
    rw [zero_smul, zero_add] at hOrth ⊢
    exact Or.inl (mem_or_neg_mem_permMatrices_of_two_perm_orthogonal hQ hS hQS hOrth)
  by_cases hβ : β = 0
  · subst hβ
    rw [zero_smul, add_zero] at hOrth ⊢
    exact Or.inl (mem_or_neg_mem_permMatrices_of_two_perm_orthogonal hP hS hPS hOrth)
  by_cases hγ : γ = 0
  · subst hγ
    rw [zero_smul, add_zero] at hOrth ⊢
    exact Or.inl (mem_or_neg_mem_permMatrices_of_two_perm_orthogonal hP hQ hPQ hOrth)
  obtain ⟨σ₁, rfl⟩ := mem_permMatrices_iff.mp hP
  obtain ⟨σ₂, rfl⟩ := mem_permMatrices_iff.mp hQ
  obtain ⟨σ₃, rfl⟩ := mem_permMatrices_iff.mp hS
  let τ₂ : Equiv.Perm (Fin 4) := σ₁⁻¹ * σ₂
  let τ₃ : Equiv.Perm (Fin 4) := σ₁⁻¹ * σ₃
  have hτ₂ : τ₂ ≠ 1 := fun h ↦ hPQ (by rw [show σ₁ = σ₂ by simpa [τ₂, inv_mul_eq_one] using h])
  have hτ₃ : τ₃ ≠ 1 := fun h ↦ hPS (by rw [show σ₁ = σ₃ by simpa [τ₃, inv_mul_eq_one] using h])
  have hτ₂₃ : τ₂ ≠ τ₃ := fun h ↦ hQS (by rw [mul_left_cancel h])
  let A := α • σ₁.permMatrix K + β • σ₂.permMatrix K + γ • σ₃.permMatrix K
  let A' := α • (1 : Matrix (Fin 4) (Fin 4) K) + β • τ₂.permMatrix K + γ • τ₃.permMatrix K
  have hA'_eq : A * (σ₁⁻¹).permMatrix K = A' := by
    simp only [A, A', add_mul, smul_mul_assoc, ← permMatrix_mul, τ₂, τ₃, inv_mul_cancel,
      permMatrix_one]
  have hA_back : A' * σ₁.permMatrix K = A := by
    rw [← hA'_eq, Matrix.mul_assoc, ← permMatrix_mul, mul_inv_cancel, permMatrix_one,
      Matrix.mul_one]
  have hOrth' : A' ∈ Matrix.orthogonalGroup (Fin 4) K :=
    hA'_eq ▸ Submonoid.mul_mem _ hOrth (permMatrix_mem_orthogonalGroup K σ₁⁻¹)
  by_cases htriple : ∃ i₀ : Fin 4, τ₂ i₀ = i₀ ∧ τ₃ i₀ = i₀
  · obtain ⟨i₀, hi₀₂, hi₀₃⟩ := htriple
    let W : Matrix (Fin 4) (Fin 4) K := (Equiv.swap 0 i₀).permMatrix K
    let M : Matrix (Fin 4) (Fin 4) K := W * A' * W
    have hM_apply (i j : Fin 4) : M i j = A' (Equiv.swap 0 i₀ i) (Equiv.swap 0 i₀ j) := by
      simp [M, W, permMatrix_mul_apply, mul_permMatrix_apply, Equiv.symm_swap]
    have hswap_ne (b : Fin 3) : Equiv.swap 0 i₀ b.succ ≠ i₀ := fun h ↦
      Fin.succ_ne_zero b ((Equiv.swap 0 i₀).injective (h.trans (Equiv.swap_apply_left 0 i₀).symm))
    have hM00 : M 0 0 = α + β + γ := by
      rw [hM_apply, Equiv.swap_apply_left]
      simp [A', hi₀₂, hi₀₃]
    have hM0b (b : Fin 3) : M 0 b.succ = 0 := by
      rw [hM_apply, Equiv.swap_apply_left]
      simp [A', hi₀₂, hi₀₃, (hswap_ne b).symm]
    have hMa0 (a : Fin 3) : M a.succ 0 = 0 := by
      rw [hM_apply, Equiv.swap_apply_left]
      have hne₂ : τ₂ (Equiv.swap 0 i₀ a.succ) ≠ i₀ :=
        fun h ↦ hswap_ne a (τ₂.injective (h.trans hi₀₂.symm))
      have hne₃ : τ₃ (Equiv.swap 0 i₀ a.succ) ≠ i₀ :=
        fun h ↦ hswap_ne a (τ₃.injective (h.trans hi₀₃.symm))
      simp [A', hswap_ne a, hne₂, hne₃]
    let B : Matrix (Fin 3) (Fin 3) K := Matrix.of fun a b ↦ M a.succ b.succ
    have hMeq : M = blockOneThree (α + β + γ) B := eq_blockOneThree_of_zero_row_col hM00 hM0b hMa0
    have hA'_span : A' ∈ permSpan (Fin 4) K := add_mem
      (add_mem (Submodule.smul_mem _ _ one_mem_permSpan)
        (Submodule.smul_mem _ _ (permMatrix_mem_permSpan _)))
      (Submodule.smul_mem _ _ (permMatrix_mem_permSpan _))
    have hM_span : blockOneThree (α + β + γ) B ∈ permSpan (Fin 4) K :=
      hMeq ▸ mul_mem_permSpan (mul_mem_permSpan (permMatrix_mem_permSpan _) hA'_span)
        (permMatrix_mem_permSpan _)
    have hM_orth : blockOneThree (α + β + γ) B ∈ Matrix.orthogonalGroup (Fin 4) K :=
      hMeq ▸ Submonoid.mul_mem _
        (Submonoid.mul_mem _ (permMatrix_mem_orthogonalGroup K _) hOrth')
        (permMatrix_mem_orthogonalGroup K _)
    obtain ⟨hu, hB_opm⟩ := blockOneThree_isOrthogonalPermutative_of_mem_permSpan hM_span hM_orth
    refine Or.inr ⟨W, (σ₁⁻¹).permMatrix K * W, permMatrix_mem_permMatrices _,
      mul_mem_permMatrices (permMatrix_mem_permMatrices _) (permMatrix_mem_permMatrices _),
      α + β + γ, B, (isOrthogonalPermutative_fin_one_iff _).mpr hu, hB_opm, ?_⟩
    calc W * A * ((σ₁⁻¹).permMatrix K * W)
        = W * (A * (σ₁⁻¹).permMatrix K) * W := by simp only [Matrix.mul_assoc]
      _ = blockOneThree (α + β + γ) B := by rw [hA'_eq, ← hMeq]
  · push Not at htriple
    by_cases hthree : ∃ i₁ : Fin 4, τ₂ i₁ ≠ i₁ ∧ τ₃ i₁ ≠ i₁ ∧ τ₂ i₁ ≠ τ₃ i₁
    · obtain ⟨i₁, hi₁₂, hi₁₃, hi₁₂₃⟩ := hthree
      have hsq3 := row_sq_of_three_distinct hi₁₂ hi₁₃ hi₁₂₃ hOrth'
      have hall_three (i : Fin 4) : τ₂ i ≠ i ∧ τ₃ i ≠ i ∧ τ₂ i ≠ τ₃ i := by
        have h2ne : (2 : K) ≠ 0 := NeZero.ne (2 : K)
        have hOrth1 : α • (1 : Equiv.Perm (Fin 4)).permMatrix K + β • τ₂.permMatrix K +
            γ • τ₃.permMatrix K ∈ Matrix.orthogonalGroup (Fin 4) K := by simpa [A'] using hOrth'
        by_cases h₂ : τ₂ i = i
        · have hqa := row_sq_of_two_perm_collision (π₁ := 1) h₂ (htriple i h₂) hOrth1
          exact (mul_ne_zero hα hβ ((mul_eq_zero.mp (show (2 : K) * (α * β) = 0 by
            linear_combination hqa - hsq3)).resolve_left h2ne)).elim
        · by_cases h₃ : τ₃ i = i
          · have hqb : (α + γ) ^ 2 + β ^ 2 = 1 := row_sq_of_two_perm_collision (π₁ := 1) h₃ h₂
              (by convert hOrth1 using 1; abel)
            exact (mul_ne_zero hα hγ ((mul_eq_zero.mp (show (2 : K) * (α * γ) = 0 by
              linear_combination hqb - hsq3)).resolve_left h2ne)).elim
          · by_cases h₂₃ : τ₂ i = τ₃ i
            · have hqc : (β + γ) ^ 2 + α ^ 2 = 1 :=
                row_sq_of_two_perm_collision h₂₃.symm (Ne.symm h₂)
                  (by convert hOrth1 using 1; abel)
              exact (mul_ne_zero hβ hγ ((mul_eq_zero.mp (show (2 : K) * (β * γ) = 0 by
                linear_combination hqc - hsq3)).resolve_left h2ne)).elim
            · exact ⟨h₂, h₃, h₂₃⟩
      exact (false_of_all_rows_three_distinct hall_three hα hβ hγ hOrth').elim
    · push Not at hthree
      have hcoll (i : Fin 4) :
          (τ₂ i = i ∧ τ₃ i ≠ i) ∨ (τ₂ i ≠ i ∧ τ₃ i = i) ∨ (τ₂ i ≠ i ∧ τ₂ i = τ₃ i) := by
        by_cases h₂ : τ₂ i = i
        · exact Or.inl ⟨h₂, htriple i h₂⟩
        · by_cases h₃ : τ₃ i = i
          · exact Or.inr (Or.inl ⟨h₂, h₃⟩)
          · exact Or.inr (Or.inr ⟨h₂, hthree i h₂ h₃⟩)
      rcases signed_perm_of_all_single_collisions hτ₂ hτ₃ hτ₂₃ hcoll hα hβ hγ hOrth' with hA' | hA'
      · exact Or.inl (Or.inl (show A ∈ permMatrices (Fin 4) K from
          hA_back ▸ mul_mem_permMatrices hA' (permMatrix_mem_permMatrices σ₁)))
      · exact Or.inl (Or.inr (show -A ∈ permMatrices (Fin 4) K from
          (show -A = (-A') * σ₁.permMatrix K by rw [Matrix.neg_mul, hA_back]) ▸
            mul_mem_permMatrices hA' (permMatrix_mem_permMatrices σ₁)))

/-- Scalar `u = 1 ∨ u = -1` formulation of
`eq_signed_perm_or_blockOneThree_of_three_perm_orthogonal`. -/
theorem eq_signed_perm_or_blockOneThree_pm_one_of_three_perm_orthogonal
    {K : Type*} [Field K] [NeZero (2 : K)] {P Q S : Matrix (Fin 4) (Fin 4) K} {α β γ : K}
    (hP : P ∈ permMatrices (Fin 4) K) (hQ : Q ∈ permMatrices (Fin 4) K)
    (hS : S ∈ permMatrices (Fin 4) K) (hPQ : P ≠ Q) (hQS : Q ≠ S) (hPS : P ≠ S)
    (hOrth : α • P + β • Q + γ • S ∈ Matrix.orthogonalGroup (Fin 4) K) :
    (α • P + β • Q + γ • S ∈ permMatrices (Fin 4) K ∨
      -(α • P + β • Q + γ • S) ∈ permMatrices (Fin 4) K) ∨
      ∃ X Y : Matrix (Fin 4) (Fin 4) K,
        X ∈ permMatrices (Fin 4) K ∧ Y ∈ permMatrices (Fin 4) K ∧
          ∃ (u : K) (B : Matrix (Fin 3) (Fin 3) K),
            (u = 1 ∨ u = -1) ∧ B.IsOrthogonalPermutative ∧
              X * (α • P + β • Q + γ • S) * Y = blockOneThree u B := by
  rcases eq_signed_perm_or_blockOneThree_of_three_perm_orthogonal hP hQ hS hPQ hQS hPS hOrth with
    h | ⟨X, Y, hX, hY, u, B, hu, hB, heq⟩
  · exact Or.inl h
  · exact Or.inr ⟨X, Y, hX, hY, u, B, (isOrthogonalPermutative_fin_one_iff u).mp hu, hB, heq⟩

/-- Real specialization of `eq_signed_perm_or_blockOneThree_of_three_perm_orthogonal`. -/
theorem eq_signed_perm_or_blockOneThree_of_three_perm_orthogonal_real
    {P Q S : Matrix (Fin 4) (Fin 4) ℝ} {α β γ : ℝ}
    (hP : P ∈ permMatrices (Fin 4) ℝ) (hQ : Q ∈ permMatrices (Fin 4) ℝ)
    (hS : S ∈ permMatrices (Fin 4) ℝ) (hPQ : P ≠ Q) (hQS : Q ≠ S) (hPS : P ≠ S)
    (hOrth : α • P + β • Q + γ • S ∈ Matrix.orthogonalGroup (Fin 4) ℝ) :
    (α • P + β • Q + γ • S ∈ permMatrices (Fin 4) ℝ ∨
      -(α • P + β • Q + γ • S) ∈ permMatrices (Fin 4) ℝ) ∨
      ∃ X Y : Matrix (Fin 4) (Fin 4) ℝ,
        X ∈ permMatrices (Fin 4) ℝ ∧ Y ∈ permMatrices (Fin 4) ℝ ∧
          ∃ (u : ℝ) (B : Matrix (Fin 3) (Fin 3) ℝ),
            (Matrix.of fun (_ _ : Fin 1) ↦ u).IsOrthogonalPermutative ∧
              B.IsOrthogonalPermutative ∧
                X * (α • P + β • Q + γ • S) * Y = blockOneThree u B :=
  eq_signed_perm_or_blockOneThree_of_three_perm_orthogonal hP hQ hS hPQ hQS hPS hOrth

end ThreePermutations

/-! ### 4. Direct sums of OPMs in `permSpan (Fin 4)` and sharpness counterexamples -/

section DirectSumsOfOPMs

/-- **Complete characterization of `(1, 3)` block direct sums in `L_4(K) ∩ O_4(K)`**: over a field
`K` of characteristic not `2`, `blockOneThree u D` belongs to both `Matrix.permSpan (Fin 4) K` and
`Matrix.orthogonalGroup (Fin 4) K` if and only if either `u = 1` and
`D ∈ opmThreeFamilyX₁ K ∪ opmThreeFamilyZ₁ K`, or `u = -1` and
`D ∈ opmThreeFamilyYNeg₁ K ∪ opmThreeFamilyWNeg₁ K`. -/
theorem blockOneThree_mem_permSpan_orthogonalGroup_iff
    {K : Type*} [Field K] [NeZero (2 : K)] {u : K} {D : Matrix (Fin 3) (Fin 3) K} :
    (blockOneThree u D ∈ permSpan (Fin 4) K ∧
      blockOneThree u D ∈ Matrix.orthogonalGroup (Fin 4) K) ↔
      (u = 1 ∧ D ∈ opmThreeFamilyX₁ K ∪ opmThreeFamilyZ₁ K) ∨
        (u = -1 ∧ D ∈ opmThreeFamilyYNeg₁ K ∪ opmThreeFamilyWNeg₁ K) := by
  refine ⟨fun ⟨hSpan, hOrth⟩ ↦ ?_, ?_⟩
  · obtain ⟨hrow, _⟩ := blockOneThree_mem_permSpan_iff.mp hSpan
    obtain ⟨hu, hDopm⟩ := blockOneThree_isOrthogonalPermutative_of_mem_permSpan hSpan hOrth
    rcases hu with rfl | rfl
    · exact Or.inl ⟨rfl, isOrthogonalPermutative_fin_three_row_sum_eq_one_iff.mp ⟨hDopm, hrow⟩⟩
    · exact Or.inr
        ⟨rfl, isOrthogonalPermutative_fin_three_row_sum_eq_neg_one_iff.mp ⟨hDopm, hrow⟩⟩
  · rintro (⟨rfl, hXZ⟩ | ⟨rfl, hYW⟩)
    · obtain ⟨hDopm, hrow⟩ := isOrthogonalPermutative_fin_three_row_sum_eq_one_iff.mpr hXZ
      have hcol : ∀ j : Fin 3, ∑ i : Fin 3, D i j = 1 :=
        hXZ.elim sum_col_eq_one_of_mem_opmThreeFamilyX₁ sum_col_eq_one_of_mem_opmThreeFamilyZ₁
      exact ⟨blockOneThree_mem_permSpan_iff.mpr ⟨hrow, hcol⟩,
        blockOneThree_mem_orthogonalGroup_iff.mpr
          ⟨one_pow 2, ((isOrthogonalPermutative_iff D).mp hDopm).1⟩⟩
    · obtain ⟨hDopm, hrow⟩ := isOrthogonalPermutative_fin_three_row_sum_eq_neg_one_iff.mpr hYW
      have hcol : ∀ j : Fin 3, ∑ i : Fin 3, D i j = -1 :=
        hYW.elim sum_col_eq_neg_one_of_mem_opmThreeFamilyYNeg₁
          sum_col_eq_neg_one_of_mem_opmThreeFamilyWNeg₁
      exact ⟨blockOneThree_mem_permSpan_iff.mpr ⟨hrow, hcol⟩,
        blockOneThree_mem_orthogonalGroup_iff.mpr
          ⟨by ring, ((isOrthogonalPermutative_iff D).mp hDopm).1⟩⟩

/-- Real specialization of `blockOneThree_mem_permSpan_orthogonalGroup_iff`. -/
theorem blockOneThree_mem_permSpan_orthogonalGroup_real_iff
    {u : ℝ} {D : Matrix (Fin 3) (Fin 3) ℝ} :
    (blockOneThree u D ∈ permSpan (Fin 4) ℝ ∧
      blockOneThree u D ∈ Matrix.orthogonalGroup (Fin 4) ℝ) ↔
      (u = 1 ∧ D ∈ opmThreeFamilyX₁ ℝ ∪ opmThreeFamilyZ₁ ℝ) ∨
        (u = -1 ∧ D ∈ opmThreeFamilyYNeg₁ ℝ ∪ opmThreeFamilyWNeg₁ ℝ) :=
  blockOneThree_mem_permSpan_orthogonalGroup_iff

/-- Over a field `K` of characteristic not `2`, if `A ∈ permSpan (Fin 4) K ∩ O_4(K)` satisfies
`P * A * Q = blockOneThree u D` for permutation matrices `P, Q ∈ permMatrices (Fin 4) K`, then
either `u = 1` with `D ∈ opmThreeFamilyX₁ K ∪ opmThreeFamilyZ₁ K` or `u = -1` with
`D ∈ opmThreeFamilyYNeg₁ K ∪ opmThreeFamilyWNeg₁ K`. -/
theorem mem_opmThreeFamilies_of_permMatrix_mul_eq_blockOneThree
    {K : Type*} [Field K] [NeZero (2 : K)] {A P Q : Matrix (Fin 4) (Fin 4) K}
    {u : K} {D : Matrix (Fin 3) (Fin 3) K}
    (hSpan : A ∈ permSpan (Fin 4) K) (hOrth : A ∈ Matrix.orthogonalGroup (Fin 4) K)
    (hP : P ∈ permMatrices (Fin 4) K) (hQ : Q ∈ permMatrices (Fin 4) K)
    (hPAQ : P * A * Q = blockOneThree u D) :
    (u = 1 ∧ D ∈ opmThreeFamilyX₁ K ∪ opmThreeFamilyZ₁ K) ∨
      (u = -1 ∧ D ∈ opmThreeFamilyYNeg₁ K ∪ opmThreeFamilyWNeg₁ K) :=
  blockOneThree_mem_permSpan_orthogonalGroup_iff.mp
    ⟨hPAQ ▸ mul_mem_permSpan (mul_mem_permSpan (mem_permSpan_of_mem_permMatrices hP) hSpan)
      (mem_permSpan_of_mem_permMatrices hQ),
     hPAQ ▸ Submonoid.mul_mem _
      (Submonoid.mul_mem _ (permMatrices_subset_orthogonalGroup hP) hOrth)
      (permMatrices_subset_orthogonalGroup hQ)⟩

/-- Real specialization of `mem_opmThreeFamilies_of_permMatrix_mul_eq_blockOneThree`. -/
theorem mem_opmThreeFamilies_of_permMatrix_mul_eq_blockOneThree_real
    {A P Q : Matrix (Fin 4) (Fin 4) ℝ} {u : ℝ} {D : Matrix (Fin 3) (Fin 3) ℝ}
    (hSpan : A ∈ permSpan (Fin 4) ℝ) (hOrth : A ∈ Matrix.orthogonalGroup (Fin 4) ℝ)
    (hP : P ∈ permMatrices (Fin 4) ℝ) (hQ : Q ∈ permMatrices (Fin 4) ℝ)
    (hPAQ : P * A * Q = blockOneThree u D) :
    (u = 1 ∧ D ∈ opmThreeFamilyX₁ ℝ ∪ opmThreeFamilyZ₁ ℝ) ∨
      (u = -1 ∧ D ∈ opmThreeFamilyYNeg₁ ℝ ∪ opmThreeFamilyWNeg₁ ℝ) :=
  mem_opmThreeFamilies_of_permMatrix_mul_eq_blockOneThree hSpan hOrth hP hQ hPAQ

private lemma blockOneThree_neg {R : Type*} [AddGroup R]
    (u : R) (X : Matrix (Fin 3) (Fin 3) R) :
    blockOneThree (-u) (-X) = -blockOneThree u X := by
  rw [blockOneThree_def, blockOneThree_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [finOneThree_symm_eq]

/-- Sharp permutativity criterion for `blockOneThree 1 D`: over an integral domain `R`, an
orthogonal block `D ∈ Matrix.orthogonalGroup (Fin 3) R` yields a permutative `(1, 3)` direct sum
`blockOneThree 1 D` if and only if `D ∈ permMatrices (Fin 3) R`. -/
theorem isPermutative_blockOneThree_one_iff_mem_permMatrices
    {R : Type*} [CommRing R] [IsDomain R] {D : Matrix (Fin 3) (Fin 3) R}
    (hOrth : D ∈ Matrix.orthogonalGroup (Fin 3) R) :
    (blockOneThree (1 : R) D).IsPermutative ↔ D ∈ permMatrices (Fin 3) R := by
  rw [mem_permMatrices_iff]
  refine ⟨fun hPerm ↦ ?_, ?_⟩
  · have hrow0 (k : Fin 4) : blockOneThree (1 : R) D 0 k = if 0 = k then 1 else 0 := by
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨b, rfl⟩
      · simp
      · simp [(Fin.succ_ne_zero b).symm]
    have hex : ∀ a : Fin 3, ∃ b₀ : Fin 3, ∀ b : Fin 3, D a b = if b₀ = b then 1 else 0 := by
      intro a
      obtain ⟨π, hπ⟩ := (isPermutative_iff _).mp hPerm 0 a.succ
      have h0 : blockOneThree (1 : R) D 0 (π 0) = 0 := by simpa using (hπ 0).symm
      rw [hrow0] at h0
      have hπ0 : π 0 ≠ 0 := fun h ↦ by simp [h] at h0
      have hsymm0 : π.symm 0 ≠ 0 := fun h ↦ hπ0 (by simpa using congrArg π h.symm)
      obtain ⟨b₀, hb₀⟩ := Fin.eq_succ_of_ne_zero hsymm0
      refine ⟨b₀, fun b ↦ ?_⟩
      have hb := hπ b.succ
      rw [blockOneThree_apply_succ_succ, hrow0] at hb
      have hiff : (0 : Fin 4) = π b.succ ↔ b₀ = b := by
        rw [← π.symm_apply_eq, hb₀, Fin.succ_inj]
      simpa only [hiff] using hb
    choose f hf using hex
    have hR := (mem_orthogonalGroup_iff (Fin 3) R).mp hOrth
    have hinj : Function.Injective f := fun i₁ i₂ heq ↦ by
      by_contra hne
      have hoff := congrFun (congrFun hR i₁) i₂
      simp only [Matrix.mul_apply, transpose_apply, hf, heq, Matrix.one_apply_ne hne] at hoff
      rw [Finset.sum_eq_single (f i₂)] at hoff
      · simp only [↓reduceIte, mul_one] at hoff
        exact one_ne_zero hoff
      · intro j _ hjne; simp [Ne.symm hjne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
    exact ⟨σ, by ext a b; simp [hf, σ]⟩
  · rintro ⟨σ, rfl⟩
    have hlift : (liftPermThree σ).permMatrix R = blockOneThree (1 : R) (σ.permMatrix R) := by
      simpa only [one_smul] using smul_liftPermThree_permMatrix (1 : R) σ
    exact hlift ▸ isPermutative_permMatrix (liftPermThree σ)

/-- Sharp permutativity criterion for `blockOneThree (-1) D`: over an integral domain `R`, an
orthogonal block `D ∈ Matrix.orthogonalGroup (Fin 3) R` yields a permutative `(1, 3)` direct sum
`blockOneThree (-1) D` if and only if `-D ∈ permMatrices (Fin 3) R`. -/
theorem isPermutative_blockOneThree_neg_one_iff_neg_mem_permMatrices
    {R : Type*} [CommRing R] [IsDomain R] {D : Matrix (Fin 3) (Fin 3) R}
    (hOrth : D ∈ Matrix.orthogonalGroup (Fin 3) R) :
    (blockOneThree (-1 : R) D).IsPermutative ↔ -D ∈ permMatrices (Fin 3) R := by
  have hnegOrth : -D ∈ Matrix.orthogonalGroup (Fin 3) R := by
    rw [mem_orthogonalGroup_iff, transpose_neg, neg_mul_neg]
    exact (mem_orthogonalGroup_iff (Fin 3) R).mp hOrth
  have heq : blockOneThree (-1 : R) D = -blockOneThree (1 : R) (-D) := by
    rw [← blockOneThree_neg, neg_neg]
  rw [heq, ← isPermutative_blockOneThree_one_iff_mem_permMatrices hnegOrth]
  exact ⟨fun h ↦ neg_neg (blockOneThree (1 : R) (-D)) ▸ h.neg, IsPermutative.neg⟩

private lemma blockTwoTwo_permMatrix_mem_permMatrices {R : Type*} [Zero R] [One R]
    (σ τ : Equiv.Perm (Fin 2)) :
    blockTwoTwo (σ.permMatrix R) (τ.permMatrix R) ∈ permMatrices (Fin 4) R := by
  let π : Equiv.Perm (Fin 4) := finSumFinEquiv.symm.trans ((σ.sumCongr τ).trans finSumFinEquiv)
  refine mem_permMatrices_iff.mpr ⟨π, ?_⟩
  rw [blockTwoTwo_def]
  ext i j
  simp only [reindex_apply, submatrix_apply, permMatrix_apply_ite']
  obtain ⟨si, rfl⟩ := (finSumFinEquiv (m := 2) (n := 2)).surjective i
  obtain ⟨sj, rfl⟩ := (finSumFinEquiv (m := 2) (n := 2)).surjective j
  have hiff : π (finSumFinEquiv si) = finSumFinEquiv sj ↔ σ.sumCongr τ si = sj := by
    simp [π, (finSumFinEquiv (m := 2) (n := 2)).injective.eq_iff]
  simp only [Equiv.symm_apply_apply]
  rcases si with a | a <;> rcases sj with b | b <;> simp [hiff]

private lemma blockTwoTwo_neg {R : Type*} [AddGroup R] (U V : Matrix (Fin 2) (Fin 2) R) :
    blockTwoTwo (-U) (-V) = -blockTwoTwo U V := by
  rw [blockTwoTwo_def, blockTwoTwo_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [finTwoTwo_symm_eq]

/-- **Characterization of `(2, 2)` block direct sums of permutative matrices in `L_4(R) ∩ O_4(R)`**:
over an integral domain `R` with `2 ≠ 0`, if `A ∈ permSpan (Fin 4) R ∩ O_4(R)`,
`P, Q ∈ permMatrices (Fin 4) R`, and `P * A * Q = blockTwoTwo U V` with `U` and `V` permutative,
then `A ∈ permMatrices (Fin 4) R ∨ -A ∈ permMatrices (Fin 4) R`. -/
theorem eq_signed_perm_of_blockTwoTwo_mem_permSpan_orthogonalGroup
    {R : Type*} [CommRing R] [IsDomain R] [NeZero (2 : R)] {A P Q : Matrix (Fin 4) (Fin 4) R}
    {U V : Matrix (Fin 2) (Fin 2) R}
    (hSpan : A ∈ permSpan (Fin 4) R) (hOrth : A ∈ Matrix.orthogonalGroup (Fin 4) R)
    (hP : P ∈ permMatrices (Fin 4) R) (hQ : Q ∈ permMatrices (Fin 4) R)
    (hU : U.IsPermutative) (hV : V.IsPermutative) (hPAQ : P * A * Q = blockTwoTwo U V) :
    A ∈ permMatrices (Fin 4) R ∨ -A ∈ permMatrices (Fin 4) R := by
  have hB_span : blockTwoTwo U V ∈ permSpan (Fin 4) R :=
    hPAQ ▸ mul_mem_permSpan (mul_mem_permSpan (mem_permSpan_of_mem_permMatrices hP) hSpan)
      (mem_permSpan_of_mem_permMatrices hQ)
  obtain ⟨hU_orth, hV_orth⟩ := blockTwoTwo_mem_orthogonalGroup_iff.mp
    (hPAQ ▸ Submonoid.mul_mem _
      (Submonoid.mul_mem _ (permMatrices_subset_orthogonalGroup hP) hOrth)
      (permMatrices_subset_orthogonalGroup hQ))
  have hU_pm :=
    isOrthogonalPermutative_fin_two_iff.mp ((isOrthogonalPermutative_iff U).mpr ⟨hU_orth, hU⟩)
  have hV_pm :=
    isOrthogonalPermutative_fin_two_iff.mp ((isOrthogonalPermutative_iff V).mpr ⟨hV_orth, hV⟩)
  rw [mem_permMatrices_iff, mem_permMatrices_iff] at hU_pm hV_pm
  obtain ⟨s, hrow, _⟩ := exists_row_col_sum_eq_of_mem_permSpan hB_span
  have hsum_eq : ∑ b : Fin 2, U 0 b = ∑ b : Fin 2, V 0 b :=
    ((sum_row_blockTwoTwo_inl U V 0).symm.trans (hrow _)).trans
      ((hrow _).symm.trans (sum_row_blockTwoTwo_inr U V 0))
  have hA_inv : A = Pᵀ * blockTwoTwo U V * Qᵀ := by
    have hP' := (mem_orthogonalGroup_iff' (Fin 4) R).mp (permMatrices_subset_orthogonalGroup hP)
    have hQ' := (mem_orthogonalGroup_iff (Fin 4) R).mp (permMatrices_subset_orthogonalGroup hQ)
    calc A = (Pᵀ * P) * A * (Q * Qᵀ) := by rw [hP', hQ', Matrix.one_mul, Matrix.mul_one]
      _ = Pᵀ * (P * A * Q) * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = Pᵀ * blockTwoTwo U V * Qᵀ := by rw [hPAQ]
  have h1_ne : (1 : R) ≠ -1 := fun h ↦ NeZero.ne (2 : R) (by linear_combination h)
  rcases hU_pm with ⟨σ, rfl⟩ | ⟨σ, hσ⟩ <;> rcases hV_pm with ⟨τ, rfl⟩ | ⟨τ, hτ⟩
  · exact Or.inl (hA_inv ▸ mul_mem_permMatrices
      (mul_mem_permMatrices (transpose_mem_permMatrices hP)
        (blockTwoTwo_permMatrix_mem_permMatrices σ τ)) (transpose_mem_permMatrices hQ))
  · rw [(neg_neg V).symm.trans (congrArg Neg.neg hτ.symm)] at hsum_eq
    simp only [sum_row_permMatrix, Matrix.neg_apply, Finset.sum_neg_distrib] at hsum_eq
    exact (h1_ne hsum_eq).elim
  · rw [(neg_neg U).symm.trans (congrArg Neg.neg hσ.symm)] at hsum_eq
    simp only [sum_row_permMatrix, Matrix.neg_apply, Finset.sum_neg_distrib] at hsum_eq
    exact (h1_ne hsum_eq.symm).elim
  · have hnegA : -A = Pᵀ * blockTwoTwo (σ.permMatrix R) (τ.permMatrix R) * Qᵀ := by
      rw [hA_inv, (neg_neg U).symm.trans (congrArg Neg.neg hσ.symm),
        (neg_neg V).symm.trans (congrArg Neg.neg hτ.symm), blockTwoTwo_neg, Matrix.mul_neg,
        Matrix.neg_mul, neg_neg]
    exact Or.inr (hnegA ▸ mul_mem_permMatrices
      (mul_mem_permMatrices (transpose_mem_permMatrices hP)
        (blockTwoTwo_permMatrix_mem_permMatrices σ τ)) (transpose_mem_permMatrices hQ))

/-- Real specialization of `eq_signed_perm_of_blockTwoTwo_mem_permSpan_orthogonalGroup`. -/
theorem eq_signed_perm_of_blockTwoTwo_mem_permSpan_orthogonalGroup_real
    {A P Q : Matrix (Fin 4) (Fin 4) ℝ} {U V : Matrix (Fin 2) (Fin 2) ℝ}
    (hSpan : A ∈ permSpan (Fin 4) ℝ) (hOrth : A ∈ Matrix.orthogonalGroup (Fin 4) ℝ)
    (hP : P ∈ permMatrices (Fin 4) ℝ) (hQ : Q ∈ permMatrices (Fin 4) ℝ)
    (hU : U.IsPermutative) (hV : V.IsPermutative) (hPAQ : P * A * Q = blockTwoTwo U V) :
    A ∈ permMatrices (Fin 4) ℝ ∨ -A ∈ permMatrices (Fin 4) ℝ :=
  eq_signed_perm_of_blockTwoTwo_mem_permSpan_orthogonalGroup hSpan hOrth hP hQ hU hV hPAQ

/-- Counterexample to the unguarded claim that `blockOneThree 1 B` is never permutative for
`B ∈ opmThreeFamilyX₁ ℝ ∪ opmThreeFamilyZ₁ ℝ`: taking `B = 1 ∈ opmThreeFamilyX₁ ℝ` yields
`blockOneThree 1 1 = 1`, which is an orthogonal permutative matrix. -/
theorem counterexample_remark_blockOneThree_permutative :
    ∃ B : Matrix (Fin 3) (Fin 3) ℝ,
      B ∈ opmThreeFamilyX₁ ℝ ∪ opmThreeFamilyZ₁ ℝ ∧
        (blockOneThree (1 : ℝ) B).IsOrthogonalPermutative :=
  ⟨1, Or.inl (one_mem_opmThreeFamilyX₁ ℝ),
    by rw [blockOneThree_one]; exact isOrthogonalPermutative_one⟩

/-- Counterexample to the unguarded claim that a `(2, 2)` block direct sum of permutative matrices
in `permSpan (Fin 4) ℝ ∩ orthogonalGroup (Fin 4) ℝ` always lies in `permMatrices (Fin 4) ℝ`
(without allowing `-A ∈ permMatrices (Fin 4) ℝ`): `A = -1 = blockTwoTwo (-1) (-1)` satisfies all
hypotheses while `-1 ∉ permMatrices (Fin 4) ℝ`. -/
theorem counterexample_remark_blockTwoTwo_not_permMatrix :
    ∃ (A P Q : Matrix (Fin 4) (Fin 4) ℝ) (U V : Matrix (Fin 2) (Fin 2) ℝ),
      A ∈ permSpan (Fin 4) ℝ ∧ A ∈ Matrix.orthogonalGroup (Fin 4) ℝ ∧
        P ∈ permMatrices (Fin 4) ℝ ∧ Q ∈ permMatrices (Fin 4) ℝ ∧
          U.IsOrthogonalPermutative ∧ V.IsOrthogonalPermutative ∧
            P * A * Q = blockTwoTwo U V ∧ A ∉ permMatrices (Fin 4) ℝ := by
  refine ⟨-1, 1, 1, -1, -1, neg_mem one_mem_permSpan,
    by rw [mem_orthogonalGroup_iff, transpose_neg, transpose_one, neg_mul_neg, Matrix.mul_one],
    one_mem_permMatrices, one_mem_permMatrices, isOrthogonalPermutative_one.neg,
    isOrthogonalPermutative_one.neg,
    by rw [Matrix.one_mul, Matrix.mul_one, blockTwoTwo_neg, blockTwoTwo_one], ?_⟩
  rw [mem_permMatrices_iff]
  rintro ⟨σ, hσ⟩
  have hsum := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ ∑ j : Fin 4, M 0 j) hσ
  simp only [sum_row_permMatrix, Matrix.neg_apply, Matrix.one_apply, Fin.sum_univ_four,
    Fin.reduceEq, ↓reduceIte] at hsum
  norm_num at hsum

end DirectSumsOfOPMs

end Papers.arxiv_2303_06467
