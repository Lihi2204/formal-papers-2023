module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sven-Erik Ekström, David Meadon, "On the
   eigenvalues of Toeplitz matrices with two off-diagonals", arXiv:2305.15107,
   https://arxiv.org/abs/2305.15107. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15107.Basic

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Example 1: `{r, s} = {1, 1}` (`arXiv:2305.15107`, Subsection 3.1)

This module formalizes Subsection 3.1 (`main.tex:357-428`) of Sven-Erik Ekström and David Meadon,
*On the eigenvalues of Toeplitz matrices with two off-diagonals* (`arXiv:2305.15107`):

- Explicit exponent matrices `ℳ = !![1; 2]` and `𝒫 = !![1; 0]` (`main.tex:359`).
- Closed-form reduced matrices `B_m^{2m,1,1}` (even `n`, top-left entry `1` and remaining
  diagonal `2`) and `B_m^{2m+1,1,1}` (odd `n`, `tridiagToeplitz m 1 2 1`) (`main.tex:361-426`).
- Exact characteristic polynomials `charpoly(T_{2m}(g_{1,1})) = q_m(X²)` and
  `charpoly(T_{2m+1}(g_{1,1})) = X q_m(X²)` via bipartite even/odd index reindexing.
- Closed-form eigenvalues `2 + 2 cos(2 π j / (n + 1))` of the reduced matrix (`main.tex:393,427`)
  and an **unconditional** proof of Conjecture 1 (`Matrix.EkstromMeadonTwoOffDiagonalConjecture`
  restricted to `r = s = 1`) for all `n ≥ 1`.

## Main declarations

- `Papers.arxiv_2305_15107.example1_matrixMP`,
- `Papers.arxiv_2305_15107.example1_reducedBMatrix_even`,
- `Papers.arxiv_2305_15107.example1_reducedBMatrix_odd`,
- `Papers.arxiv_2305_15107.example1_charpoly_even`,
- `Papers.arxiv_2305_15107.example1_charpoly_odd`,
- `Papers.arxiv_2305_15107.example1_eigenvalue_formula_even`,
- `Papers.arxiv_2305_15107.example1_eigenvalue_formula_odd`,
- `Papers.arxiv_2305_15107.example1_conjecture_one_one`.

## Source correspondence

Corresponds to Subsection 3.1 (`main.tex:357-428`) of `arXiv:2305.15107`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_15107

open Matrix Polynomial

/-! ### Example 1: `{r, s} = {1, 1}` and Unconditional Proof of Conjecture 1 -/

section Example1

private lemma perm_1_1_eq_zero (k : Fin 1) : Matrix.toeplitzTwoOffDiagPerm 1 1 k = 0 :=
  Subsingleton.elim _ _

/-- Explicit `ℳ` and `𝒫` matrices for `{r, s} = {1, 1}` (`main.tex:359`). -/
theorem example1_matrixMP :
    matrixM 1 1 = !![1; 2] ∧ matrixP 1 1 = !![1; 0] := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j
    · rw [matrixM_def, Matrix.toeplitzTwoOffDiagM_zero]; rfl
    · rw [matrixM_def, Matrix.toeplitzTwoOffDiagM_succ, Matrix.toeplitzTwoOffDiagM_zero,
        perm_1_1_eq_zero]
      decide
  · ext i j
    fin_cases i <;> fin_cases j
    · rw [matrixP_def, Matrix.toeplitzTwoOffDiagP_zero, perm_1_1_eq_zero]
      decide
    · rw [matrixP_def, Matrix.toeplitzTwoOffDiagP_succ, Matrix.toeplitzTwoOffDiagP_zero,
        perm_1_1_eq_zero]
      decide

private lemma upperBidiag_one_apply (m : ℕ) (i j : Fin m) :
    Matrix.toeplitz m (Matrix.shiftBinomialCoeff 1 (R := ℤ)) i j =
      if i.1 = j.1 ∨ i.1 + 1 = j.1 then 1 else 0 := by
  rw [Matrix.toeplitz_apply, Matrix.shiftBinomialCoeff_def]
  by_cases h0 : i.1 = j.1
  · have hcond : -1 ≤ (i : ℤ) - j ∧ (i : ℤ) - j < ((1 : ℕ) : ℤ) := by omega
    have htoNat : ((i : ℤ) - j + 1).toNat = 1 := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h, htoNat, Nat.choose_self]
    simp [h0]
  · by_cases h1 : i.1 + 1 = j.1
    · have hcond : -1 ≤ (i : ℤ) - j ∧ (i : ℤ) - j < ((1 : ℕ) : ℤ) := by omega
      have htoNat : ((i : ℤ) - j + 1).toNat = 0 := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h, htoNat, Nat.choose_zero_right]
      simp [h0, h1]
    · have hcond : ¬(-1 ≤ (i : ℤ) - j ∧ (i : ℤ) - j < ((1 : ℕ) : ℤ)) := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
      simp [h0, h1]

private lemma shiftedTncm2_apply (m : ℕ) (i j : Fin m) :
    Matrix.toeplitz m (Matrix.shiftBinomialCoeff 2 (R := ℤ)) i j =
      if i.1 = j.1 then 2
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1
      else 0 := by
  rw [Matrix.toeplitz_apply, Matrix.shiftBinomialCoeff_def]
  by_cases h0 : i.1 = j.1
  · have hcond : -1 ≤ (i : ℤ) - j ∧ (i : ℤ) - j < ((2 : ℕ) : ℤ) := by omega
    have htoNat : ((i : ℤ) - j + 1).toNat = 1 := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h, htoNat]
    simp [h0]
  · by_cases hup : i.1 + 1 = j.1
    · have hcond : -1 ≤ (i : ℤ) - j ∧ (i : ℤ) - j < ((2 : ℕ) : ℤ) := by omega
      have htoNat : ((i : ℤ) - j + 1).toNat = 0 := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h, htoNat]
      simp [h0, hup]
    · by_cases hlo : j.1 + 1 = i.1
      · have hcond : -1 ≤ (i : ℤ) - j ∧ (i : ℤ) - j < ((2 : ℕ) : ℤ) := by omega
        have htoNat : ((i : ℤ) - j + 1).toNat = 2 := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h, htoNat]
        simp [h0, hup, hlo]
      · have hcond : ¬(-1 ≤ (i : ℤ) - j ∧ (i : ℤ) - j < ((2 : ℕ) : ℤ)) := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
        simp [h0, hup, hlo]

private lemma upperBidiag_one_transpose_mul_self (m : ℕ) (i j : Fin m) :
    ((Matrix.toeplitz m (Matrix.shiftBinomialCoeff 1 (R := ℤ)))ᵀ *
        Matrix.toeplitz m (Matrix.shiftBinomialCoeff 1 (R := ℤ))) i j =
      if i = j then (if i.1 = 0 then (1 : ℤ) else 2)
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 else 0 := by
  rw [Matrix.mul_apply]
  have hterm : ∀ k : Fin m,
      (Matrix.toeplitz m (Matrix.shiftBinomialCoeff 1 (R := ℤ)))ᵀ i k *
        Matrix.toeplitz m (Matrix.shiftBinomialCoeff 1 (R := ℤ)) k j =
      (if k = i then (if i = j ∨ i.1 + 1 = j.1 then (1 : ℤ) else 0) else 0) +
        (if k.1 + 1 = i.1 then (if i = j ∨ j.1 + 1 = i.1 then (1 : ℤ) else 0) else 0) := by
    intro k
    rw [Matrix.transpose_apply, upperBidiag_one_apply, upperBidiag_one_apply]
    by_cases hki : k = i
    · subst hki
      have hnot : ¬(k.1 + 1 = k.1) := by omega
      simp only [↓reduceIte, hnot, add_zero]
      by_cases hkj : k.1 = j.1
      · have heq : k = j := Fin.ext hkj
        simp [heq]
      · by_cases hkj1 : k.1 + 1 = j.1
        · simp [hkj, hkj1]
        · have hne : k ≠ j := fun h ↦ hkj (congrArg Fin.val h)
          simp [hkj, hkj1, hne]
    · have hne : k.1 ≠ i.1 := Fin.val_ne_of_ne hki
      by_cases hki1 : k.1 + 1 = i.1
      · simp only [hki, ↓reduceIte, hki1, zero_add, or_true]
        by_cases hkj : k.1 = j.1
        · have hji1 : j.1 + 1 = i.1 := by omega
          simp [hkj, hji1]
        · by_cases hkj1 : k.1 + 1 = j.1
          · have hij : i = j := Fin.ext (by omega)
            simp [hij]
          · have hine : ¬(i.1 = j.1) := fun h ↦ hkj1 (by omega)
            have hine' : i ≠ j := fun h ↦ hine (congrArg Fin.val h)
            have hji1 : ¬(j.1 + 1 = i.1) := by omega
            simp [hkj, hine, hine', hji1]
      · simp [hki, hne, hki1]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq' Finset.univ i]
  simp only [Finset.mem_univ, ↓reduceIte]
  by_cases hi0 : i.1 = 0
  · have hnone : ∀ k : Fin m, ¬(k.1 + 1 = i.1) := fun k h ↦ by omega
    rw [Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h (hnone k)), add_zero]
    by_cases hij : i = j
    · subst hij; simp [hi0]
    · simp [hij, hi0]
  · have hik : i.1 - 1 < m := by omega
    let k₀ : Fin m := ⟨i.1 - 1, hik⟩
    have huniq : Finset.sum Finset.univ
        (fun k : Fin m ↦ if k.1 + 1 = i.1 then
          (if i = j ∨ j.1 + 1 = i.1 then (1 : ℤ) else 0) else 0) =
        if i = j ∨ j.1 + 1 = i.1 then (1 : ℤ) else 0 := by
      rw [Finset.sum_eq_single k₀]
      · have hk0 : k₀.1 + 1 = i.1 := by dsimp [k₀]; omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk0 h)]
      · intro k _ hkne
        have hne : ¬(k.1 + 1 = i.1) := fun h ↦ hkne (Fin.ext (by dsimp [k₀]; omega))
        exact ite_eq_right_iff.mpr (fun h ↦ absurd h hne)
      · intro hnot; exact absurd (Finset.mem_univ k₀) hnot
    rw [huniq]
    by_cases hij : i = j
    · subst hij; simp [hi0]
    · simp only [hij, ↓reduceIte, false_or]
      by_cases hup : i.1 + 1 = j.1
      · have hlo : ¬(j.1 + 1 = i.1) := by omega
        simp [hup, hlo]
      · by_cases hlo : j.1 + 1 = i.1
        · simp [hup, hlo]
        · simp [hup, hlo]

/-- Reduced matrix `B_m^{2m, 1, 1}` for even `n = 2 m` (`main.tex:363-392`):
diagonal `[1, 2, 2, ..., 2]` and `1` on first sub- and super-diagonals. -/
theorem example1_reducedBMatrix_even (m : ℕ) :
    reducedBMatrix (2 * m) 1 1 =
      Matrix.of fun i j : Fin (nSigma (2 * m) 1 1) ↦
        if i = j then (if i.1 = 0 then (1 : ℤ) else 2)
        else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 else 0 := by
  have hβ : 2 * m % (1 + 1) = 0 := by omega
  have hneg : ¬(1 < (2 * m) % (1 + 1) ∧ 0 < 1 + 1) := by omega
  have hnσ : nSigma (2 * m) 1 1 = (2 * m - (2 * m) % (1 + 1)) / (1 + 1) := rfl
  rw [reducedBMatrix_def, Matrix.toeplitzTwoOffDiagReducedMatrix_def,
    dite_eq_iff.mpr (Or.inr ⟨hneg, rfl⟩), Matrix.toeplitzTwoOffDiagRawBlock_def,
    dite_eq_iff.mpr (Or.inl ⟨by omega, rfl⟩)]
  have hm0 : Matrix.toeplitzTwoOffDiagM 1 1 ⟨2 * m % (1 + 1), by omega⟩ 0 = 1 := by
    simp only [hβ]
    exact Matrix.toeplitzTwoOffDiagM_zero 1 1 (by omega) 0
  have hp0 : Matrix.toeplitzTwoOffDiagP 1 1 ⟨2 * m % (1 + 1), by omega⟩ 0 = 1 := by
    simp only [hβ]
    rw [Matrix.toeplitzTwoOffDiagP_zero 1 1 (by omega) 0, perm_1_1_eq_zero]
    simp
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Matrix.toeplitzTwoOffDiagFactor_def,
    hm0, hp0, Int.reduceToNat, Nat.reduceAdd, List.prod_cons, List.prod_nil, Matrix.mul_one]
  have h01 : (0 : ℤ) ≤ 1 := by omega
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd h01 h)]
  change (Matrix.toeplitz (nSigma (2 * m) 1 1) (Matrix.shiftBinomialCoeff 1 (R := ℤ)))ᵀ *
      Matrix.toeplitz (nSigma (2 * m) 1 1) (Matrix.shiftBinomialCoeff 1 (R := ℤ)) ^ (1 : ℕ) =
    Matrix.of fun i j : Fin (nSigma (2 * m) 1 1) ↦
      if i = j then (if i.1 = 0 then (1 : ℤ) else 2)
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 else 0
  rw [pow_one]
  ext i j
  rw [Matrix.of_apply]
  exact upperBidiag_one_transpose_mul_self _ i j

/-- Reduced matrix `B_m^{2m+1, 1, 1}` for odd `n = 2 m + 1` (`main.tex:398-426`) equals
`tridiagToeplitz m 1 2 1` (at size `nSigma (2 * m + 1) 1 1 = m`). -/
theorem example1_reducedBMatrix_odd (m : ℕ) :
    reducedBMatrix (2 * m + 1) 1 1 =
      Matrix.tridiagToeplitz (nSigma (2 * m + 1) 1 1) (1 : ℤ) 2 1 := by
  have hβ : (2 * m + 1) % (1 + 1) = 1 := by omega
  have hneg : ¬(1 < (2 * m + 1) % (1 + 1) ∧ 0 < 1 + 1) := by omega
  rw [reducedBMatrix_def, Matrix.toeplitzTwoOffDiagReducedMatrix_def,
    dite_eq_iff.mpr (Or.inr ⟨hneg, rfl⟩), Matrix.toeplitzTwoOffDiagRawBlock_def,
    dite_eq_iff.mpr (Or.inl ⟨by omega, rfl⟩)]
  have hm1 : Matrix.toeplitzTwoOffDiagM 1 1 ⟨(2 * m + 1) % (1 + 1), by omega⟩ 0 = 2 := by
    simp only [hβ]
    rw [Matrix.toeplitzTwoOffDiagM_succ 1 1 (by omega) 0,
      Matrix.toeplitzTwoOffDiagM_zero 1 1 (by omega) 0, perm_1_1_eq_zero]
    rfl
  have hp1 : Matrix.toeplitzTwoOffDiagP 1 1 ⟨(2 * m + 1) % (1 + 1), by omega⟩ 0 = 0 := by
    simp only [hβ]
    rw [Matrix.toeplitzTwoOffDiagP_succ 1 1 (by omega) 0,
      Matrix.toeplitzTwoOffDiagP_zero 1 1 (by omega) 0, perm_1_1_eq_zero]
    rfl
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Matrix.toeplitzTwoOffDiagFactor_def,
    hm1, hp1, Int.reduceToNat, Nat.reduceAdd, List.prod_cons, List.prod_nil, Matrix.mul_one]
  have h00 : (0 : ℤ) ≤ 0 := by omega
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd h00 h)]
  change (Matrix.toeplitz (nSigma (2 * m + 1) 1 1) (Matrix.shiftBinomialCoeff 2 (R := ℤ)))ᵀ *
      Matrix.toeplitz (nSigma (2 * m + 1) 1 1) (Matrix.shiftBinomialCoeff 1 (R := ℤ)) ^ (0 : ℕ) =
    Matrix.tridiagToeplitz (nSigma (2 * m + 1) 1 1) (1 : ℤ) 2 1
  rw [pow_zero, Matrix.mul_one]
  ext i j
  rw [Matrix.transpose_apply, shiftedTncm2_apply]
  by_cases h0 : i = j
  · subst h0; simp
  · have hne : j.1 ≠ i.1 := fun h ↦ h0 (Fin.ext h.symm)
    by_cases hup : i.1 + 1 = j.1
    · rw [Matrix.tridiagToeplitz_apply_upper 1 2 1 hup]; simp [hne, hup]
    · by_cases hlo : j.1 + 1 = i.1
      · rw [Matrix.tridiagToeplitz_apply_lower 1 2 1 hlo]; simp [hne, hup, hlo]
      · have hgt : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1 := by omega
        rw [Matrix.tridiagToeplitz_apply_of_dist_gt 1 2 1 hgt]; simp [hne, hup, hlo]

private lemma block_charpoly_X_mul_eq {α β R : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [CommRing R] (N : Matrix α β R) :
    Polynomial.X ^ Fintype.card β * (Matrix.fromBlocks (0 : Matrix α α R) N Nᵀ 0).charpoly =
      Polynomial.X ^ Fintype.card α * (Nᵀ * N).charpoly.comp (Polynomial.X ^ 2) := by
  let A₁ : Matrix α α R[X] := (Polynomial.X : R[X]) • (1 : Matrix α α R[X])
  let B : Matrix α β R[X] := -(N.map Polynomial.C)
  let C : Matrix β α R[X] := -(Nᵀ.map Polynomial.C)
  let D : Matrix β β R[X] := (Polynomial.X : R[X]) • (1 : Matrix β β R[X])
  have hchar : (Matrix.fromBlocks (0 : Matrix α α R) N Nᵀ 0).charmatrix =
      Matrix.fromBlocks A₁ B C D := by
    ext (i | i) (j | j)
    · by_cases hij : i = j <;>
        simp [A₁, hij, Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne]
    · simp [B, Matrix.charmatrix_apply_ne]
    · simp [C, Matrix.charmatrix_apply_ne]
    · by_cases hij : i = j <;>
        simp [D, hij, Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne]
  have hmul_mat :
      Matrix.fromBlocks A₁ B C D * Matrix.fromBlocks (1 : Matrix α α R[X]) (-B) 0 D =
        Matrix.fromBlocks A₁ 0 C (D * D - C * B) := by
    rw [Matrix.fromBlocks_multiply]
    congr 1
    · simp
    · ext i j; simp [A₁, D]
    · simp
    · simp only [Matrix.mul_neg, add_comm, sub_eq_add_neg]
  have hdet := congrArg Matrix.det hmul_mat
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul,
    Matrix.det_fromBlocks_zero₁₂] at hdet
  have hdetA : A₁.det = Polynomial.X ^ Fintype.card α := by simp [A₁]
  have hdetD : D.det = Polynomial.X ^ Fintype.card β := by simp [D]
  have hCB : C * B = (Nᵀ * N).map Polynomial.C := by
    dsimp only [C, B]
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    ext i j
    simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul]
  have hblock : D * D - C * B =
      (Nᵀ * N).charmatrix.map (Polynomial.compRingHom (Polynomial.X ^ 2)) := by
    have hDD : D * D = (Polynomial.X ^ 2 : R[X]) • (1 : Matrix β β R[X]) := by
      simp [D, smul_smul, sq]
    rw [hDD, hCB]
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        Matrix.map_apply, Matrix.charmatrix_apply_eq, Polynomial.coe_compRingHom,
        Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero, zero_sub,
        Matrix.map_apply, Polynomial.coe_compRingHom]
      rw [Matrix.charmatrix_apply_ne _ _ _ hij, Polynomial.neg_comp, Polynomial.C_comp]
  have hdet_sub : (D * D - C * B).det = (Nᵀ * N).charpoly.comp (Polynomial.X ^ 2) := by
    rw [hblock, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rfl
  rw [← hchar, ← Matrix.charpoly, hdetA, hdetD, hdet_sub] at hdet
  simpa [mul_comm] using hdet

private lemma charpoly_fromBlocks_zero_offdiag_of_le {α β R : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [CommRing R] (N : Matrix α β R)
    (h : Fintype.card β ≤ Fintype.card α) :
    (Matrix.fromBlocks (0 : Matrix α α R) N Nᵀ 0).charpoly =
      Polynomial.X ^ (Fintype.card α - Fintype.card β) *
        (Nᵀ * N).charpoly.comp (Polynomial.X ^ 2) := by
  have hreg : ∀ (k : ℕ) (p q : R[X]), Polynomial.X ^ k * p = Polynomial.X ^ k * q → p = q := by
    intro k p q hpq
    induction k with
    | zero => simpa using hpq
    | succ k ih =>
      apply ih
      have hX : Polynomial.X * (Polynomial.X ^ k * p) = Polynomial.X * (Polynomial.X ^ k * q) := by
        calc Polynomial.X * (Polynomial.X ^ k * p) = Polynomial.X ^ (k + 1) * p := by ring
          _ = Polynomial.X ^ (k + 1) * q := hpq
          _ = Polynomial.X * (Polynomial.X ^ k * q) := by ring
      ext d
      have hd := congrArg (fun r : R[X] ↦ r.coeff (d + 1)) hX
      simpa [Polynomial.coeff_X_mul] using hd
  apply hreg (Fintype.card β)
  calc Polynomial.X ^ Fintype.card β * (Matrix.fromBlocks (0 : Matrix α α R) N Nᵀ 0).charpoly
      = Polynomial.X ^ Fintype.card α * (Nᵀ * N).charpoly.comp (Polynomial.X ^ 2) :=
        block_charpoly_X_mul_eq N
    _ = Polynomial.X ^ (Fintype.card β + (Fintype.card α - Fintype.card β)) *
          (Nᵀ * N).charpoly.comp (Polynomial.X ^ 2) := by
        rw [Nat.add_sub_cancel' h]
    _ = Polynomial.X ^ Fintype.card β *
          (Polynomial.X ^ (Fintype.card α - Fintype.card β) *
            (Nᵀ * N).charpoly.comp (Polynomial.X ^ 2)) := by
        rw [pow_add, mul_assoc]

private lemma comp_X_sq_inj {R : Type*} [CommRing R] {p q : R[X]}
    (h : p.comp (Polynomial.X ^ 2) = q.comp (Polynomial.X ^ 2)) : p = q := by
  ext k
  have hc := congrArg (fun r : R[X] ↦ r.coeff (2 * k)) h
  have eval_coeff : ∀ r : R[X], (r.comp (Polynomial.X ^ 2)).coeff (2 * k) = r.coeff k := by
    intro r
    induction r using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      simp only [Polynomial.add_comp, Polynomial.coeff_add, hp₁, hp₂]
    | monomial n a =>
      simp only [Polynomial.monomial_comp, Polynomial.C_mul_X_pow_eq_monomial,
        ← pow_mul, Polynomial.coeff_monomial_apply]
      split_ifs with h1 h2
      · rfl
      · exfalso; apply h2; omega
      · exfalso; apply h1; omega
      · rfl
  rwa [eval_coeff p, eval_coeff q] at hc

private def evenOddEquivEven (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) where
  toFun := Sum.elim (fun i ↦ ⟨2 * i.1, by omega⟩) (fun j ↦ ⟨2 * j.1 + 1, by omega⟩)
  invFun x :=
    if hx : x.1 % 2 = 0 then Sum.inl ⟨x.1 / 2, by omega⟩
    else Sum.inr ⟨(x.1 - 1) / 2, by omega⟩
  left_inv x := by
    rcases x with i | j
    · simp [Nat.mul_mod_right]
    · have h1 : (2 * j.1 + 1) % 2 = 1 := by omega
      simp [h1]
  right_inv x := by
    by_cases hx : x.1 % 2 = 0
    · simp only [hx, ↓reduceDIte, Sum.elim_inl]
      ext; dsimp only; omega
    · simp only [hx, ↓reduceDIte, Sum.elim_inr]
      ext; dsimp only; omega

private def evenOddEquivOdd (m : ℕ) : Fin (m + 1) ⊕ Fin m ≃ Fin (2 * m + 1) where
  toFun := Sum.elim (fun i ↦ ⟨2 * i.1, by omega⟩) (fun j ↦ ⟨2 * j.1 + 1, by omega⟩)
  invFun x :=
    if hx : x.1 % 2 = 0 then Sum.inl ⟨x.1 / 2, by omega⟩
    else Sum.inr ⟨(x.1 - 1) / 2, by omega⟩
  left_inv x := by
    rcases x with i | j
    · simp [Nat.mul_mod_right]
    · have h1 : (2 * j.1 + 1) % 2 = 1 := by omega
      simp [h1]
  right_inv x := by
    by_cases hx : x.1 % 2 = 0
    · simp only [hx, ↓reduceDIte, Sum.elim_inl]
      ext; dsimp only; omega
    · simp only [hx, ↓reduceDIte, Sum.elim_inr]
      ext; dsimp only; omega

/-- Even-size characteristic polynomial identity (`main.tex:393`, `r = s = 1`, `n = 2 m`):
`charpoly(T_{2m}(g_{1,1})) = charpoly(B_m^{2m,1,1})(X²)`. -/
theorem example1_charpoly_even (m : ℕ) :
    (toeplitzG (2 * m) 1 1).charpoly =
      ((reducedBMatrix (2 * m) 1 1).charpoly.map (algebraMap ℤ ℂ)).comp (Polynomial.X ^ 2) := by
  have hnσ : nSigma (2 * m) 1 1 = m := by rw [nSigma_def, betaSigma_def, sigmaParam_def]; omega
  let e : Fin (nSigma (2 * m) 1 1) ⊕ Fin (nSigma (2 * m) 1 1) ≃ Fin (2 * m) :=
    (Equiv.sumCongr (finCongr hnσ) (finCongr hnσ)).trans (evenOddEquivEven m)
  let N : Matrix (Fin (nSigma (2 * m) 1 1)) (Fin (nSigma (2 * m) 1 1)) ℤ :=
    (Matrix.toeplitz (nSigma (2 * m) 1 1) (Matrix.shiftBinomialCoeff 1 (R := ℤ)))ᵀ
  have hreidx :
      Matrix.reindex e.symm e.symm (Matrix.toeplitz (2 * m) (Matrix.twoOffDiagCoeff 1 1)) =
        Matrix.fromBlocks (0 : Matrix _ _ ℤ) N Nᵀ 0 := by
    ext (i | i) (j | j)
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.toeplitz_apply, Matrix.twoOffDiagCoeff_def, Matrix.fromBlocks_apply₁₁,
        Matrix.zero_apply, e, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
        evenOddEquivEven, Equiv.coe_fn_mk, Sum.elim_inl]
      have h1 : ((2 * (finCongr hnσ i).1 : ℕ) : ℤ) - ((2 * (finCongr hnσ j).1 : ℕ) : ℤ) ≠
          ((1 : ℕ) : ℤ) := by omega
      have h2 : ((2 * (finCongr hnσ i).1 : ℕ) : ℤ) - ((2 * (finCongr hnσ j).1 : ℕ) : ℤ) ≠
          -((1 : ℕ) : ℤ) := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2), zero_add]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.toeplitz_apply, Matrix.twoOffDiagCoeff_def, Matrix.fromBlocks_apply₁₂,
        N, Matrix.transpose_apply, e, Equiv.trans_apply,
        Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, evenOddEquivEven, Equiv.coe_fn_mk,
        Sum.elim_inl, Sum.elim_inr]
      have hl : Matrix.toeplitz (nSigma (2 * m) 1 1) (Matrix.shiftBinomialCoeff 1 (R := ℤ)) j i =
          if j.1 = i.1 ∨ j.1 + 1 = i.1 then 1 else 0 :=
        upperBidiag_one_apply (nSigma (2 * m) 1 1) j i
      change ((if ((2 * (finCongr hnσ i).1 : ℕ) : ℤ) -
            ((2 * (finCongr hnσ j).1 + 1 : ℕ) : ℤ) = (1 : ℕ) then (1 : ℤ) else 0) +
          if ((2 * (finCongr hnσ i).1 : ℕ) : ℤ) -
            ((2 * (finCongr hnσ j).1 + 1 : ℕ) : ℤ) = -(1 : ℕ) then 1 else 0) =
        Matrix.toeplitz (nSigma (2 * m) 1 1) (Matrix.shiftBinomialCoeff 1 (R := ℤ)) j i
      rw [hl]
      dsimp only [finCongr, Equiv.coe_fn_mk, Fin.val_cast]
      split_ifs <;> omega
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.toeplitz_apply, Matrix.twoOffDiagCoeff_def, Matrix.fromBlocks_apply₂₁,
        N, Matrix.transpose_transpose, e, Equiv.trans_apply,
        Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, evenOddEquivEven, Equiv.coe_fn_mk,
        Sum.elim_inl, Sum.elim_inr]
      have hl : Matrix.toeplitz (nSigma (2 * m) 1 1) (Matrix.shiftBinomialCoeff 1 (R := ℤ)) i j =
          if i.1 = j.1 ∨ i.1 + 1 = j.1 then 1 else 0 :=
        upperBidiag_one_apply (nSigma (2 * m) 1 1) i j
      change ((if ((2 * (finCongr hnσ i).1 + 1 : ℕ) : ℤ) -
            ((2 * (finCongr hnσ j).1 : ℕ) : ℤ) = (1 : ℕ) then (1 : ℤ) else 0) +
          if ((2 * (finCongr hnσ i).1 + 1 : ℕ) : ℤ) -
            ((2 * (finCongr hnσ j).1 : ℕ) : ℤ) = -(1 : ℕ) then 1 else 0) =
        Matrix.toeplitz (nSigma (2 * m) 1 1) (Matrix.shiftBinomialCoeff 1 (R := ℤ)) i j
      rw [hl]
      dsimp only [finCongr, Equiv.coe_fn_mk, Fin.val_cast]
      split_ifs <;> omega
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.toeplitz_apply, Matrix.twoOffDiagCoeff_def, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, e, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
        evenOddEquivEven, Equiv.coe_fn_mk, Sum.elim_inr]
      have h1 : ((2 * (finCongr hnσ i).1 + 1 : ℕ) : ℤ) -
          ((2 * (finCongr hnσ j).1 + 1 : ℕ) : ℤ) ≠ ((1 : ℕ) : ℤ) := by omega
      have h2 : ((2 * (finCongr hnσ i).1 + 1 : ℕ) : ℤ) -
          ((2 * (finCongr hnσ j).1 + 1 : ℕ) : ℤ) ≠ -((1 : ℕ) : ℤ) := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2), zero_add]
  have hB : N * Nᵀ = reducedBMatrix (2 * m) 1 1 := by
    rw [example1_reducedBMatrix_even]
    ext i j
    simp only [N, Matrix.transpose_transpose, Matrix.of_apply]
    exact upperBidiag_one_transpose_mul_self _ i j
  have hcpInt : (Matrix.toeplitz (2 * m) (Matrix.twoOffDiagCoeff 1 1 (R := ℤ))).charpoly =
      (reducedBMatrix (2 * m) 1 1).charpoly.comp (Polynomial.X ^ 2) := by
    have h0 :=
      Matrix.charpoly_reindex e.symm (Matrix.toeplitz (2 * m) (Matrix.twoOffDiagCoeff 1 1 (R := ℤ)))
    rw [hreidx] at h0
    have h1 := charpoly_fromBlocks_zero_offdiag_of_le N (le_refl _)
    simp only [Nat.sub_self, pow_zero, one_mul] at h1
    have h1' : (Matrix.fromBlocks (0 : Matrix _ _ ℤ) N Nᵀ 0).charpoly =
        (N * Nᵀ).charpoly.comp (Polynomial.X ^ 2) := by
      rw [h1, Matrix.charpoly_mul_comm]
    rw [h0, hB] at h1'
    exact h1'
  have hmap := congrArg (Polynomial.map (algebraMap ℤ ℂ)) hcpInt
  have hTmap :
      ((Matrix.toeplitz (2 * m) (Matrix.twoOffDiagCoeff 1 1 (R := ℤ))).map (algebraMap ℤ ℂ)) =
        toeplitzG (2 * m) 1 1 := by
    ext i j
    rw [Matrix.map_apply, toeplitzG_def, Matrix.toeplitz_apply, Matrix.toeplitz_apply,
      Matrix.twoOffDiagCoeff_def, Matrix.twoOffDiagCoeff_def]
    simp
  rw [← Matrix.charpoly_map, hTmap, Polynomial.map_comp, Polynomial.map_pow,
    Polynomial.map_X] at hmap
  exact hmap

/-- Odd-size characteristic polynomial identity (`main.tex:427`, `r = s = 1`, `n = 2 m + 1`):
`charpoly(T_{2m+1}(g_{1,1})) = X · charpoly(B_m^{2m+1,1,1})(X²)`. -/
theorem example1_charpoly_odd (m : ℕ) :
    (toeplitzG (2 * m + 1) 1 1).charpoly =
      Polynomial.X *
        ((reducedBMatrix (2 * m + 1) 1 1).charpoly.map (algebraMap ℤ ℂ)).comp
          (Polynomial.X ^ 2) := by
  have hnσ : nSigma (2 * m + 1) 1 1 = m := by rw [nSigma_def, betaSigma_def, sigmaParam_def]; omega
  let e : Fin (m + 1) ⊕ Fin (nSigma (2 * m + 1) 1 1) ≃ Fin (2 * m + 1) :=
    (Equiv.sumCongr (Equiv.refl _) (finCongr hnσ)).trans (evenOddEquivOdd m)
  let N : Matrix (Fin (m + 1)) (Fin (nSigma (2 * m + 1) 1 1)) ℤ :=
    Matrix.of fun i j ↦ if i.1 = j.1 ∨ i.1 = j.1 + 1 then 1 else 0
  have hreidx :
      Matrix.reindex e.symm e.symm (Matrix.toeplitz (2 * m + 1) (Matrix.twoOffDiagCoeff 1 1)) =
        Matrix.fromBlocks (0 : Matrix _ _ ℤ) N Nᵀ 0 := by
    ext (i | i) (j | j)
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.toeplitz_apply, Matrix.twoOffDiagCoeff_def, Matrix.fromBlocks_apply₁₁,
        Matrix.zero_apply, e, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
        Equiv.refl_apply, evenOddEquivOdd, Equiv.coe_fn_mk, Sum.elim_inl]
      have h1 : ((2 * i.1 : ℕ) : ℤ) - ((2 * j.1 : ℕ) : ℤ) ≠ ((1 : ℕ) : ℤ) := by omega
      have h2 : ((2 * i.1 : ℕ) : ℤ) - ((2 * j.1 : ℕ) : ℤ) ≠ -((1 : ℕ) : ℤ) := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2), zero_add]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.toeplitz_apply, Matrix.twoOffDiagCoeff_def, Matrix.fromBlocks_apply₁₂,
        N, Matrix.of_apply, e, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
        Sum.map_inr, Equiv.refl_apply, evenOddEquivOdd, Equiv.coe_fn_mk,
        Sum.elim_inl, Sum.elim_inr]
      change ((if ((2 * i.1 : ℕ) : ℤ) - ((2 * (finCongr hnσ j).1 + 1 : ℕ) : ℤ) = (1 : ℕ) then
            (1 : ℤ) else 0) +
          if ((2 * i.1 : ℕ) : ℤ) - ((2 * (finCongr hnσ j).1 + 1 : ℕ) : ℤ) = -(1 : ℕ) then
            1 else 0) =
        if i.1 = j.1 ∨ i.1 = j.1 + 1 then 1 else 0
      dsimp only [finCongr, Equiv.coe_fn_mk, Fin.val_cast]
      split_ifs <;> omega
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.toeplitz_apply, Matrix.twoOffDiagCoeff_def, Matrix.fromBlocks_apply₂₁,
        N, Matrix.transpose_apply, Matrix.of_apply, e, Equiv.trans_apply,
        Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply, evenOddEquivOdd,
        Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
      change ((if ((2 * (finCongr hnσ i).1 + 1 : ℕ) : ℤ) - ((2 * j.1 : ℕ) : ℤ) = (1 : ℕ) then
            (1 : ℤ) else 0) +
          if ((2 * (finCongr hnσ i).1 + 1 : ℕ) : ℤ) - ((2 * j.1 : ℕ) : ℤ) = -(1 : ℕ) then
            1 else 0) =
        if j.1 = i.1 ∨ j.1 = i.1 + 1 then 1 else 0
      dsimp only [finCongr, Equiv.coe_fn_mk, Fin.val_cast]
      split_ifs <;> omega
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.toeplitz_apply, Matrix.twoOffDiagCoeff_def, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, e, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
        evenOddEquivOdd, Equiv.coe_fn_mk, Sum.elim_inr]
      have h1 : ((2 * (finCongr hnσ i).1 + 1 : ℕ) : ℤ) -
          ((2 * (finCongr hnσ j).1 + 1 : ℕ) : ℤ) ≠ ((1 : ℕ) : ℤ) := by omega
      have h2 : ((2 * (finCongr hnσ i).1 + 1 : ℕ) : ℤ) -
          ((2 * (finCongr hnσ j).1 + 1 : ℕ) : ℤ) ≠ -((1 : ℕ) : ℤ) := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2), zero_add]
  have hB : Nᵀ * N = reducedBMatrix (2 * m + 1) 1 1 := by
    rw [example1_reducedBMatrix_odd]
    ext i j
    rw [Matrix.mul_apply]
    have hterm : ∀ k : Fin (m + 1),
        Nᵀ i k * N k j =
          (if k.1 = i.1 then (if i = j ∨ j.1 + 1 = i.1 then (1 : ℤ) else 0) else 0) +
          (if k.1 = i.1 + 1 then (if i = j ∨ i.1 + 1 = j.1 then (1 : ℤ) else 0) else 0) := by
      intro k
      rw [Matrix.transpose_apply]
      change (if k.1 = i.1 ∨ k.1 = i.1 + 1 then (1 : ℤ) else 0) *
          (if k.1 = j.1 ∨ k.1 = j.1 + 1 then (1 : ℤ) else 0) = _
      by_cases hki : k.1 = i.1
      · have hne1 : ¬(k.1 = i.1 + 1) := by omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl hki) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hki h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne1), one_mul, add_zero]
        by_cases hij : i = j
        · subst hij
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl hki) h),
            ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl rfl) h)]
        · by_cases hj1 : j.1 + 1 = i.1
          · have hk1 : k.1 = j.1 ∨ k.1 = j.1 + 1 := Or.inr (by omega)
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk1 h),
              ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr hj1) h)]
          · have hk1 : ¬(k.1 = j.1 ∨ k.1 = j.1 + 1) := by
              intro h; rcases h with h | h
              · exact hij (Fin.ext (by omega))
              · exact hj1 (by omega)
            have hor : ¬(i = j ∨ j.1 + 1 = i.1) := fun h ↦ h.elim hij hj1
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk1),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hor)]
      · by_cases hki1 : k.1 = i.1 + 1
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr hki1) h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hki),
            ite_eq_left_iff.mpr (fun h ↦ absurd hki1 h), one_mul, zero_add]
          by_cases hij : i = j
          · subst hij
            have hk1 : k.1 = i.1 ∨ k.1 = i.1 + 1 := Or.inr hki1
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk1 h),
              ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl rfl) h)]
          · by_cases hi1j : i.1 + 1 = j.1
            · have hk1 : k.1 = j.1 ∨ k.1 = j.1 + 1 := Or.inl (by omega)
              rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk1 h),
                ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr hi1j) h)]
            · have hk1 : ¬(k.1 = j.1 ∨ k.1 = j.1 + 1) := by
                intro h; rcases h with h | h
                · exact hi1j (by omega)
                · exact hij (Fin.ext (by omega))
              have hor : ¬(i = j ∨ i.1 + 1 = j.1) := fun h ↦ h.elim hij hi1j
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk1),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hor)]
        · have hnot : ¬(k.1 = i.1 ∨ k.1 = i.1 + 1) := fun h ↦ h.elim hki hki1
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), zero_mul,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hki),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hki1), zero_add]
    simp_rw [hterm, Finset.sum_add_distrib]
    let k₁ : Fin (m + 1) := ⟨i.1, by omega⟩
    let k₂ : Fin (m + 1) := ⟨i.1 + 1, by omega⟩
    have hs1 : (∑ k : Fin (m + 1),
        if k.1 = i.1 then (if i = j ∨ j.1 + 1 = i.1 then (1 : ℤ) else 0) else 0) =
        if i = j ∨ j.1 + 1 = i.1 then 1 else 0 := by
      rw [Finset.sum_eq_single k₁]
      · simp [k₁]
      · intro k _ hk
        exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp [k₁]; exact h)) hk
      · intro hnot; exact absurd (Finset.mem_univ k₁) hnot
    have hs2 : (∑ k : Fin (m + 1),
        if k.1 = i.1 + 1 then (if i = j ∨ i.1 + 1 = j.1 then (1 : ℤ) else 0) else 0) =
        if i = j ∨ i.1 + 1 = j.1 then 1 else 0 := by
      rw [Finset.sum_eq_single k₂]
      · simp [k₂]
      · intro k _ hk
        exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp [k₂]; exact h)) hk
      · intro hnot; exact absurd (Finset.mem_univ k₂) hnot
    rw [hs1, hs2]
    by_cases hij : i = j
    · subst hij; simp
    · by_cases hup : i.1 + 1 = j.1
      · rw [Matrix.tridiagToeplitz_apply_upper 1 2 1 hup]
        have hlo : ¬(j.1 + 1 = i.1) := by omega
        simp [hij, hup, hlo]
      · by_cases hlo : j.1 + 1 = i.1
        · rw [Matrix.tridiagToeplitz_apply_lower 1 2 1 hlo]
          simp [hij, hup, hlo]
        · have hgt : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1 := by omega
          rw [Matrix.tridiagToeplitz_apply_of_dist_gt 1 2 1 hgt]
          simp [hij, hup, hlo]
  have hcpInt : (Matrix.toeplitz (2 * m + 1) (Matrix.twoOffDiagCoeff 1 1 (R := ℤ))).charpoly =
      Polynomial.X * (reducedBMatrix (2 * m + 1) 1 1).charpoly.comp (Polynomial.X ^ 2) := by
    have h0 :=
      Matrix.charpoly_reindex e.symm
        (Matrix.toeplitz (2 * m + 1) (Matrix.twoOffDiagCoeff 1 1 (R := ℤ)))
    rw [hreidx] at h0
    have hle : Fintype.card (Fin (nSigma (2 * m + 1) 1 1)) ≤ Fintype.card (Fin (m + 1)) := by
      simp only [Fintype.card_fin]; omega
    have h1 := charpoly_fromBlocks_zero_offdiag_of_le N hle
    have hsub :
        Fintype.card (Fin (m + 1)) - Fintype.card (Fin (nSigma (2 * m + 1) 1 1)) = 1 := by
      simp only [Fintype.card_fin]; omega
    rw [hsub, pow_one, hB] at h1
    rw [← h0, h1]
  have hmap := congrArg (Polynomial.map (algebraMap ℤ ℂ)) hcpInt
  have hTmap :
      ((Matrix.toeplitz (2 * m + 1) (Matrix.twoOffDiagCoeff 1 1 (R := ℤ))).map (algebraMap ℤ ℂ)) =
        toeplitzG (2 * m + 1) 1 1 := by
    ext i j
    rw [Matrix.map_apply, toeplitzG_def, Matrix.toeplitz_apply, Matrix.toeplitz_apply,
      Matrix.twoOffDiagCoeff_def, Matrix.twoOffDiagCoeff_def]
    simp
  rw [← Matrix.charpoly_map, hTmap, Polynomial.map_mul, Polynomial.map_X,
    Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X] at hmap
  exact hmap

private lemma two_cos_sq_eq_two_add_two_cos (x : ℝ) :
    (2 * Real.cos x) ^ 2 = 2 + 2 * Real.cos (2 * x) := by
  rw [mul_pow, Real.cos_two_mul]
  ring

private lemma pos_two_add_two_cos_of_lt_pi {n j : ℕ} (hj : j < n / 2) :
    0 < 2 + 2 * Real.cos (2 * ((j + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) := by
  have h1 : 0 < ((j + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1) := by positivity
  have h2 : ((j + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1) < Real.pi / 2 := by
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    have hnat : 2 * (j + 1) < n + 1 := by omega
    have hr : (2 * ((j + 1 : ℕ) : ℝ)) < (n : ℝ) + 1 := by exact_mod_cast hnat
    nlinarith [Real.pi_pos]
  have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩
  have hsq : 2 + 2 * Real.cos (2 * ((j + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) =
      (2 * Real.cos (((j + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1))) ^ 2 := by
    have hmul : 2 * ((j + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1) =
        2 * (((j + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) := by ring
    rw [hmul, two_cos_sq_eq_two_add_two_cos]
  rw [hsq]
  positivity

private lemma charpoly_toeplitzG_one_one_pair_factor (n : ℕ) :
    (toeplitzG n 1 1).charpoly =
      Polynomial.X ^ (n % 2) *
        (∏ j : Fin (n / 2),
          (Polynomial.X ^ 2 -
            Polynomial.C (((2 + 2 * Real.cos (2 * ((j.1 + 1 : ℕ) : ℝ) *
              Real.pi / ((n : ℝ) + 1)) : ℝ) : ℂ)))) := by
  rw [toeplitzG_def, Matrix.charpoly_toeplitz_twoOffDiag_one_one]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hmod : (m + m) % 2 = 0 := by omega
    have hdiv : (m + m) / 2 = m := by omega
    rw [hmod, hdiv, pow_zero, one_mul]
    let e : Fin m ⊕ Fin m ≃ Fin (m + m) := {
      toFun := Sum.elim (fun j ↦ ⟨j.1, by omega⟩) (fun j ↦ ⟨m + m - 1 - j.1, by omega⟩)
      invFun := fun k ↦
        if hk : k.1 < m then Sum.inl ⟨k.1, hk⟩ else Sum.inr ⟨m + m - 1 - k.1, by omega⟩
      left_inv := fun x ↦ by
        rcases x with j | j
        · simp [j.isLt]
        · have hj1 : ¬(m + m - 1 - j.1 < m) := by omega
          simp only [Sum.elim_inr, hj1, ↓reduceDIte, Sum.inr.injEq]
          exact Fin.ext (by dsimp; omega)
      right_inv := fun k ↦ by
        by_cases hk : k.1 < m
        · simp [hk]
        · simp only [hk, ↓reduceDIte, Sum.elim_inr]
          exact Fin.ext (by dsimp; omega) }
    rw [← Equiv.prod_comp e]
    rw [Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hrev :
        Real.cos ((((m + m - 1 - j.1) + 1 : ℕ) : ℝ) * Real.pi /
          (((m + m : ℕ) : ℝ) + 1)) =
        -Real.cos (((j.1 + 1 : ℕ) : ℝ) * Real.pi / (((m + m : ℕ) : ℝ) + 1)) := by
      have harg :
          ((((m + m - 1 - j.1) + 1 : ℕ) : ℝ) * Real.pi / (((m + m : ℕ) : ℝ) + 1)) =
          Real.pi - (((j.1 + 1 : ℕ) : ℝ) * Real.pi / (((m + m : ℕ) : ℝ) + 1)) := by
        have hsub : (m + m - 1 - j.1) + 1 = (m + m + 1) - (j.1 + 1) := by omega
        rw [hsub, Nat.cast_sub (by omega)]
        push_cast
        have hden : (m : ℝ) + m + 1 ≠ 0 := by positivity
        field_simp
      rw [harg, Real.cos_pi_sub]
    dsimp only [e, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
    rw [hrev]
    have hsq :
        (2 * (Real.cos (((j.1 + 1 : ℕ) : ℝ) * Real.pi / (((m + m : ℕ) : ℝ) + 1)) : ℂ)) ^ 2 =
        ((2 + 2 * Real.cos (2 * ((j.1 + 1 : ℕ) : ℝ) *
          Real.pi / (((m + m : ℕ) : ℝ) + 1)) : ℝ) : ℂ) := by
      have hr := two_cos_sq_eq_two_add_two_cos
        (((j.1 + 1 : ℕ) : ℝ) * Real.pi / (((m + m : ℕ) : ℝ) + 1))
      have h2 : 2 * (((j.1 + 1 : ℕ) : ℝ) * Real.pi / (((m + m : ℕ) : ℝ) + 1)) =
          2 * ((j.1 + 1 : ℕ) : ℝ) * Real.pi / (((m + m : ℕ) : ℝ) + 1) := by ring
      rw [h2] at hr
      have hc := congrArg Complex.ofReal hr
      simpa using hc
    have hlin : ∀ a : ℂ, (Polynomial.X - Polynomial.C (2 * a)) *
        (Polynomial.X - Polynomial.C (2 * -a)) =
        Polynomial.X ^ 2 - Polynomial.C ((2 * a) ^ 2) := by
      intro a
      calc (Polynomial.X - Polynomial.C (2 * a)) * (Polynomial.X - Polynomial.C (2 * -a))
          = (Polynomial.X - Polynomial.C (2 * a)) * (Polynomial.X + Polynomial.C (2 * a)) := by
              rw [mul_neg, map_neg, sub_neg_eq_add]
        _ = Polynomial.X ^ 2 - Polynomial.C ((2 * a) ^ 2) := by
              rw [map_pow]; ring
    simp only [Complex.ofReal_neg]
    rw [hlin, hsq]
  · have hmod : (2 * m + 1) % 2 = 1 := by omega
    have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hmod, hdiv, pow_one]
    let e : Option (Fin m ⊕ Fin m) ≃ Fin (2 * m + 1) := {
      toFun := fun x ↦ match x with
        | none => ⟨m, by omega⟩
        | some (Sum.inl j) => ⟨j.1, by omega⟩
        | some (Sum.inr j) => ⟨2 * m - j.1, by omega⟩
      invFun := fun k ↦ if hk : k.1 = m then none
        else if hk2 : k.1 < m then some (Sum.inl ⟨k.1, hk2⟩)
        else some (Sum.inr ⟨2 * m - k.1, by omega⟩)
      left_inv := fun x ↦ by
        rcases x with _ | j | j
        · simp
        · simp [show j.1 ≠ m by omega]
        · have hj1 : 2 * m - j.1 ≠ m := by omega
          have hj2 : ¬(2 * m - j.1 < m) := by omega
          simp only [hj1, ↓reduceDIte, hj2, Option.some.injEq, Sum.inr.injEq]
          exact Fin.ext (by dsimp; omega)
      right_inv := fun k ↦ by
        by_cases hk : k.1 = m
        · simp only [hk, ↓reduceDIte]; exact Fin.ext hk.symm
        · by_cases hk2 : k.1 < m
          · simp [hk, hk2]
          · simp only [hk, ↓reduceDIte, hk2]; exact Fin.ext (by dsimp; omega) }
    rw [← Equiv.prod_comp e, Fintype.prod_option, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
    have hmid :
        (Polynomial.X - Polynomial.C (2 * (Real.cos (((m + 1 : ℕ) : ℝ) *
          Real.pi / (((2 * m + 1 : ℕ) : ℝ) + 1)) : ℂ))) = Polynomial.X := by
      have harg : (((m + 1 : ℕ) : ℝ) * Real.pi / (((2 * m + 1 : ℕ) : ℝ) + 1)) = Real.pi / 2 := by
        push_cast
        have hden : (2 * (m : ℝ) + 1 + 1) ≠ 0 := by positivity
        field_simp; ring
      rw [harg, Real.cos_pi_div_two]
      simp
    dsimp only [e, Equiv.coe_fn_mk]
    rw [hmid]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hrev :
        Real.cos ((((2 * m - j.1) + 1 : ℕ) : ℝ) * Real.pi /
          (((2 * m + 1 : ℕ) : ℝ) + 1)) =
        -Real.cos (((j.1 + 1 : ℕ) : ℝ) * Real.pi / (((2 * m + 1 : ℕ) : ℝ) + 1)) := by
      have harg :
          ((((2 * m - j.1) + 1 : ℕ) : ℝ) * Real.pi / (((2 * m + 1 : ℕ) : ℝ) + 1)) =
          Real.pi - (((j.1 + 1 : ℕ) : ℝ) * Real.pi / (((2 * m + 1 : ℕ) : ℝ) + 1)) := by
        have hsub : (2 * m - j.1) + 1 = (2 * m + 1 + 1) - (j.1 + 1) := by omega
        rw [hsub, Nat.cast_sub (by omega)]
        push_cast
        have hden : (2 * (m : ℝ) + 1 + 1) ≠ 0 := by positivity
        field_simp
      rw [harg, Real.cos_pi_sub]
    rw [hrev]
    have hsq :
        (2 * (Real.cos (((j.1 + 1 : ℕ) : ℝ) * Real.pi / (((2 * m + 1 : ℕ) : ℝ) + 1)) : ℂ)) ^ 2 =
        ((2 + 2 * Real.cos (2 * ((j.1 + 1 : ℕ) : ℝ) *
          Real.pi / (((2 * m + 1 : ℕ) : ℝ) + 1)) : ℝ) : ℂ) := by
      have hr := two_cos_sq_eq_two_add_two_cos
        (((j.1 + 1 : ℕ) : ℝ) * Real.pi / (((2 * m + 1 : ℕ) : ℝ) + 1))
      have h2 : 2 * (((j.1 + 1 : ℕ) : ℝ) * Real.pi / (((2 * m + 1 : ℕ) : ℝ) + 1)) =
          2 * ((j.1 + 1 : ℕ) : ℝ) * Real.pi / (((2 * m + 1 : ℕ) : ℝ) + 1) := by ring
      rw [h2] at hr
      have hc := congrArg Complex.ofReal hr
      simpa using hc
    have hlin : ∀ a : ℂ, (Polynomial.X - Polynomial.C (2 * a)) *
        (Polynomial.X - Polynomial.C (2 * -a)) =
        Polynomial.X ^ 2 - Polynomial.C ((2 * a) ^ 2) := by
      intro a
      calc (Polynomial.X - Polynomial.C (2 * a)) * (Polynomial.X - Polynomial.C (2 * -a))
          = (Polynomial.X - Polynomial.C (2 * a)) * (Polynomial.X + Polynomial.C (2 * a)) := by
              rw [mul_neg, map_neg, sub_neg_eq_add]
        _ = Polynomial.X ^ 2 - Polynomial.C ((2 * a) ^ 2) := by
              rw [map_pow]; ring
    simp only [Complex.ofReal_neg]
    rw [hlin, hsq]

/-- Exact closed-form characteristic polynomial of `B_{n/2}^{n, 1, 1}` for even `n = 2 m`
(`main.tex:393`): eigenvalues equal `2 + 2 cos(2 π j / (n + 1))` for `j = 1, ..., n / 2`. -/
theorem example1_eigenvalue_formula_even (m : ℕ) :
    (reducedBMatrix (2 * m) 1 1).charpoly.map (algebraMap ℤ ℂ) =
      ∏ j : Fin (nSigma (2 * m) 1 1),
        (Polynomial.X -
          Polynomial.C (((2 + 2 * Real.cos (2 * ((j.1 + 1 : ℕ) : ℝ) *
            Real.pi / (((2 * m : ℕ) : ℝ) + 1)) : ℝ) : ℂ))) := by
  have hnσ : nSigma (2 * m) 1 1 = m := by rw [nSigma_def, betaSigma_def, sigmaParam_def]; omega
  apply comp_X_sq_inj
  have h1 := (example1_charpoly_even m).symm.trans (charpoly_toeplitzG_one_one_pair_factor (2 * m))
  have hmod : (2 * m) % 2 = 0 := by omega
  have hdiv : (2 * m) / 2 = m := by omega
  rw [hmod, hdiv, pow_zero, one_mul] at h1
  rw [h1, ← Equiv.prod_comp (finCongr hnσ), Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
  rfl

/-- Exact closed-form characteristic polynomial of `B_{(n-1)/2}^{n, 1, 1}` for odd `n = 2 m + 1`
(`main.tex:427`): eigenvalues equal `2 + 2 cos(2 π j / (n + 1))` for `j = 1, ..., (n - 1) / 2`. -/
theorem example1_eigenvalue_formula_odd (m : ℕ) :
    (reducedBMatrix (2 * m + 1) 1 1).charpoly.map (algebraMap ℤ ℂ) =
      ∏ j : Fin (nSigma (2 * m + 1) 1 1),
        (Polynomial.X -
          Polynomial.C (((2 + 2 * Real.cos (2 * ((j.1 + 1 : ℕ) : ℝ) *
            Real.pi / (((2 * m + 1 : ℕ) : ℝ) + 1)) : ℝ) : ℂ))) := by
  have hnσ : nSigma (2 * m + 1) 1 1 = m := by rw [nSigma_def, betaSigma_def, sigmaParam_def]; omega
  apply comp_X_sq_inj
  have h1 :=
    (example1_charpoly_odd m).symm.trans (charpoly_toeplitzG_one_one_pair_factor (2 * m + 1))
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  rw [hmod, hdiv, pow_one] at h1
  have hreg : ∀ (p q : Polynomial ℂ), Polynomial.X * p = Polynomial.X * q → p = q := by
    intro p q hpq
    ext d
    have hd := congrArg (fun r : Polynomial ℂ ↦ r.coeff (d + 1)) hpq
    simpa [Polynomial.coeff_X_mul] using hd
  have h1' := hreg _ _ h1
  rw [h1', ← Equiv.prod_comp (finCongr hnσ), Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
  rfl

private lemma reduced_one_one_roots_pos (k : ℕ) (z : ℂ)
    (hz : z ∈ ((reducedBMatrix k 1 1).charpoly.map (algebraMap ℤ ℂ)).roots) :
    z.im = 0 ∧ 0 < z.re := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : m + m = 2 * m := by omega
    rw [hm] at hz
    rw [example1_eigenvalue_formula_even m] at hz
    have hne : (∏ j : Fin (nSigma (2 * m) 1 1),
        (Polynomial.X -
          Polynomial.C (((2 + 2 * Real.cos (2 * ((j.1 + 1 : ℕ) : ℝ) *
            Real.pi / (((2 * m : ℕ) : ℝ) + 1)) : ℝ) : ℂ)))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ Polynomial.X_sub_C_ne_zero _
    rw [Polynomial.mem_roots hne, Polynomial.IsRoot, Polynomial.eval_prod] at hz
    rw [Finset.prod_eq_zero_iff] at hz
    obtain ⟨j, _, hjz⟩ := hz
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hjz
    rw [hjz]
    refine ⟨Complex.ofReal_im _, ?_⟩
    rw [Complex.ofReal_re]
    have hnσ : nSigma (2 * m) 1 1 = m := by rw [nSigma_def, betaSigma_def, sigmaParam_def]; omega
    exact pos_two_add_two_cos_of_lt_pi (by omega : j.1 < (2 * m) / 2)
  · rw [example1_eigenvalue_formula_odd m] at hz
    have hne : (∏ j : Fin (nSigma (2 * m + 1) 1 1),
        (Polynomial.X -
          Polynomial.C (((2 + 2 * Real.cos (2 * ((j.1 + 1 : ℕ) : ℝ) *
            Real.pi / (((2 * m + 1 : ℕ) : ℝ) + 1)) : ℝ) : ℂ)))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ Polynomial.X_sub_C_ne_zero _
    rw [Polynomial.mem_roots hne, Polynomial.IsRoot, Polynomial.eval_prod] at hz
    rw [Finset.prod_eq_zero_iff] at hz
    obtain ⟨j, _, hjz⟩ := hz
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hjz
    rw [hjz]
    refine ⟨Complex.ofReal_im _, ?_⟩
    rw [Complex.ofReal_re]
    have hnσ : nSigma (2 * m + 1) 1 1 = m := by
      rw [nSigma_def, betaSigma_def, sigmaParam_def]; omega
    exact pos_two_add_two_cos_of_lt_pi (by omega : j.1 < (2 * m + 1) / 2)

/-- **Unconditional verification of Conjecture 1 (`\ref{conj:1}`) for `{r, s} = {1, 1}`**
(`main.tex:357-428`): for every `n : ℕ` (generalizing `1 ≤ n`), the reduced matrices `B₁, B₂` have
strictly positive real roots and `charpoly(T_n(g_{1,1})) = X^{n₀} q₁(X²)`, without assuming
Conjecture 1. -/
theorem example1_conjecture_one_one (n : ℕ) :
    let γ := Nat.gcd 1 1
    let σ := 1 + 1
    let ω := σ / γ
    let βγ := n % γ
    let nγ := (n - βγ) / γ
    let rγ := 1 / γ
    let sγ := 1 / γ
    let n₀ := (γ - βγ) * (nγ % ω) + βγ * ((nγ + 1) % ω)
    let q₁ : Polynomial ℂ :=
      (Matrix.toeplitzTwoOffDiagReducedMatrix nγ rγ sγ).charpoly.map (algebraMap ℤ ℂ)
    let q₂ : Polynomial ℂ :=
      (Matrix.toeplitzTwoOffDiagReducedMatrix (nγ + 1) rγ sγ).charpoly.map (algebraMap ℤ ℂ)
    (∀ z : ℂ, z ∈ q₁.roots → z.im = 0 ∧ 0 < z.re) ∧
    (∀ z : ℂ, z ∈ q₂.roots → z.im = 0 ∧ 0 < z.re) ∧
    (Matrix.toeplitz n (Matrix.twoOffDiagCoeff 1 1 (R := ℂ))).charpoly =
      Polynomial.X ^ n₀ *
        (q₁.comp (Polynomial.X ^ ω)) ^ (γ - βγ) *
        (q₂.comp (Polynomial.X ^ ω)) ^ βγ := by
  dsimp only
  have hmain : ∀ (k b r1 s1 w : ℕ),
      k = n → b = 0 → r1 = 1 → s1 = 1 → w = 2 →
      (∀ z : ℂ, z ∈ ((Matrix.toeplitzTwoOffDiagReducedMatrix k r1 s1).charpoly.map
          (algebraMap ℤ ℂ)).roots → z.im = 0 ∧ 0 < z.re) ∧
        (∀ z : ℂ, z ∈ ((Matrix.toeplitzTwoOffDiagReducedMatrix (k + 1) r1 s1).charpoly.map
          (algebraMap ℤ ℂ)).roots → z.im = 0 ∧ 0 < z.re) ∧
        (Matrix.toeplitz n (Matrix.twoOffDiagCoeff 1 1 (R := ℂ))).charpoly =
          Polynomial.X ^ ((1 - b) * (k % w) + b * ((k + 1) % w)) *
            ((Matrix.toeplitzTwoOffDiagReducedMatrix k r1 s1).charpoly.map
              (algebraMap ℤ ℂ)).comp (Polynomial.X ^ w) ^ (1 - b) *
            ((Matrix.toeplitzTwoOffDiagReducedMatrix (k + 1) r1 s1).charpoly.map
              (algebraMap ℤ ℂ)).comp (Polynomial.X ^ w) ^ b := by
    rintro k b r1 s1 w rfl rfl rfl rfl rfl
    simp only [Nat.sub_zero, one_mul, zero_mul, add_zero, pow_one, pow_zero, mul_one]
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      rw [← reducedBMatrix_def] at hz
      exact reduced_one_one_roots_pos k z hz
    · intro z hz
      rw [← reducedBMatrix_def] at hz
      exact reduced_one_one_roots_pos (k + 1) z hz
    · rw [← toeplitzG_def, ← reducedBMatrix_def]
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hmod : (m + m) % 2 = 0 := by omega
        have hx : (Polynomial.X : Polynomial ℂ) ^ ((m + m) % 2) = 1 := by rw [hmod, pow_zero]
        have h1 : (toeplitzG (m + m) 1 1).charpoly =
            ((reducedBMatrix (m + m) 1 1).charpoly.map (algebraMap ℤ ℂ)).comp
              (Polynomial.X ^ 2) := by
          rw [show m + m = 2 * m by omega]
          exact example1_charpoly_even m
        rw [hx, one_mul, h1]; rfl
      · have hmod : (2 * m + 1) % 2 = 1 := by omega
        have hx : (Polynomial.X : Polynomial ℂ) ^ ((2 * m + 1) % 2) = Polynomial.X := by
          rw [hmod, pow_one]
        have h1 := example1_charpoly_odd m
        rw [hx, h1]; rfl
  exact hmain _ _ _ _ _ (by simp [Nat.mod_one]) (Nat.mod_one n) rfl rfl rfl

end Example1

end Papers.arxiv_2305_15107
