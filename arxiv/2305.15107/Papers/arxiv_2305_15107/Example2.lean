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

public import Papers.arxiv_2305_15107.ShapiroSymbol

/-!
# Example 2: `{r, s} = {1, 2}` (`arXiv:2305.15107`, Subsection 3.2)

This module formalizes Subsection 3.2 (`\ref{examples:2}`, `main.tex:430-563`) of Sven-Erik Ekström
and David Meadon, *On the eigenvalues of Toeplitz matrices with two off-diagonals*
(`arXiv:2305.15107`):

- Explicit exponent matrices `ℳ = !![1; 2; 3]` and `𝒫 = !![2; 1; 0]` (`main.tex:441`).
- Exact `5 × 5` reduced matrices `B_5^{15,1,2}`, `B_5^{16,1,2}`, and `B_5^{17,1,2}`
  (`main.tex:447-525`).
- Zero-eigenvalue counts `n₀ = 0, 1, 2` for `n = 15, 16, 17` (`main.tex:526`).
- Exact characteristic polynomials `q_5^{15,1,2}`, `q_5^{16,1,2}`, `q_5^{17,1,2}` and the full
  factorizations `p_{15}^{1,2}(x) = q_5^{15,1,2}(x³)`, `p_{16}^{1,2}(x) = x q_5^{16,1,2}(x³)`,
  `p_{17}^{1,2}(x) = x² q_5^{17,1,2}(x³)` (`main.tex:529-546`).
- Spectral radius bound `R^3 = 3^3 / (1^1 · 2^2) = 27 / 4` and `R = (27 / 4)^{1/3}`
  (`main.tex:550-554`).

## Main declarations

- `Papers.arxiv_2305_15107.example2_matrixMP`,
  `Papers.arxiv_2305_15107.example2_reducedBMatrices`,
  `Papers.arxiv_2305_15107.example2_zeroEigCounts`,
  `Papers.arxiv_2305_15107.example2_reduced_charpolys`,
  `Papers.arxiv_2305_15107.example2_charpoly_factorizations`,
  `Papers.arxiv_2305_15107.example2_spectralRadiusBoundPow`,
  `Papers.arxiv_2305_15107.example2_spectralRadiusBound`.

## Source correspondence

Corresponds to Subsection 3.2 (`\ref{examples:2}`, `main.tex:430-563`) of `arXiv:2305.15107`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_15107

open Matrix Polynomial

/-! ### Example 2: `{r, s} = {1, 2}` (`n = 15, 16, 17`) -/

section Example2

private lemma perm_1_2_eq_zero (k : Fin 1) : Matrix.toeplitzTwoOffDiagPerm 1 2 k = 0 :=
  Subsingleton.elim _ _

/-- Explicit `ℳ = !![1; 2; 3]` and `𝒫 = !![2; 1; 0]` for `{r, s} = {1, 2}` (`main.tex:441`). -/
theorem example2_matrixMP :
    matrixM 1 2 = !![1; 2; 3] ∧ matrixP 1 2 = !![2; 1; 0] := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j
    · rw [matrixM_def, Matrix.toeplitzTwoOffDiagM_zero]; rfl
    · rw [matrixM_def, Matrix.toeplitzTwoOffDiagM_succ, Matrix.toeplitzTwoOffDiagM_zero,
        perm_1_2_eq_zero]
      decide
    · rw [matrixM_def, Matrix.toeplitzTwoOffDiagM_succ, Matrix.toeplitzTwoOffDiagM_succ,
        Matrix.toeplitzTwoOffDiagM_zero, perm_1_2_eq_zero]
      decide
  · ext i j
    fin_cases i <;> fin_cases j
    · rw [matrixP_def, Matrix.toeplitzTwoOffDiagP_zero, perm_1_2_eq_zero]
      decide
    · rw [matrixP_def, Matrix.toeplitzTwoOffDiagP_succ, Matrix.toeplitzTwoOffDiagP_zero,
        perm_1_2_eq_zero]
      decide
    · rw [matrixP_def, Matrix.toeplitzTwoOffDiagP_succ, Matrix.toeplitzTwoOffDiagP_succ,
        Matrix.toeplitzTwoOffDiagP_zero, perm_1_2_eq_zero]
      decide

private lemma shiftBinomial_entry_decide {m : ℕ} (k : ℤ) :
    Matrix.shiftBinomialCoeff m (R := ℤ) k =
      if -1 ≤ k ∧ k < (m : ℤ) then (Nat.choose m (k + 1).toNat : ℤ) else 0 :=
  Matrix.shiftBinomialCoeff_def m k

private def ex2B15Mat : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 2, 1, 0, 0; 1, 3, 3, 1, 0; 0, 1, 3, 3, 1; 0, 0, 1, 3, 3; 0, 0, 0, 1, 3]

private def ex2B16Mat : Matrix (Fin 5) (Fin 5) ℤ :=
  !![2, 3, 1, 0, 0; 1, 3, 3, 1, 0; 0, 1, 3, 3, 1; 0, 0, 1, 3, 3; 0, 0, 0, 1, 3]

private def ex2B17Mat : Matrix (Fin 5) (Fin 5) ℤ :=
  !![3, 3, 1, 0, 0; 1, 3, 3, 1, 0; 0, 1, 3, 3, 1; 0, 0, 1, 3, 3; 0, 0, 0, 1, 3]

private lemma reducedBMatrix_15_1_2 :
    reducedBMatrix 15 1 2 = ex2B15Mat.reindex (finCongr rfl) (finCongr rfl) := by
  have hneg : ¬(2 < 15 % (1 + 2) ∧ 0 < 1 + 2) := by omega
  ext i j
  rw [reducedBMatrix_def, Matrix.toeplitzTwoOffDiagReducedMatrix_def,
    dite_eq_iff.mpr (Or.inr ⟨hneg, rfl⟩), Matrix.toeplitzTwoOffDiagRawBlock_def,
    dite_eq_iff.mpr (Or.inl ⟨by omega, rfl⟩)]
  have hm0 : Matrix.toeplitzTwoOffDiagM 1 2 ⟨15 % (1 + 2), by omega⟩ 0 = 1 := by
    exact Matrix.toeplitzTwoOffDiagM_zero 1 2 (by omega) 0
  have hp0 : Matrix.toeplitzTwoOffDiagP 1 2 ⟨15 % (1 + 2), by omega⟩ 0 = 2 := by
    rw [Matrix.toeplitzTwoOffDiagP_zero 1 2 (by omega) 0, perm_1_2_eq_zero]; decide
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Matrix.toeplitzTwoOffDiagFactor_def,
    hm0, hp0, Int.reduceToNat, Nat.reduceAdd, List.prod_cons, List.prod_nil, Matrix.mul_one]
  rw [ite_eq_left_iff.mpr (by omega)]
  have hmat :
      (Matrix.toeplitz 5 (Matrix.shiftBinomialCoeff 1 (R := ℤ)))ᵀ *
        (Matrix.toeplitz 5 (Matrix.shiftBinomialCoeff 1 (R := ℤ)) *
          Matrix.toeplitz 5 (Matrix.shiftBinomialCoeff 1 (R := ℤ))) = ex2B15Mat := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_five, Matrix.toeplitz_apply,
        shiftBinomial_entry_decide, ex2B15Mat]
  have hp2 :
      (Matrix.toeplitz 5 (Matrix.shiftBinomialCoeff 1 (R := ℤ))) ^ 2 =
        Matrix.toeplitz 5 (Matrix.shiftBinomialCoeff 1 (R := ℤ)) *
          Matrix.toeplitz 5 (Matrix.shiftBinomialCoeff 1 (R := ℤ)) :=
    pow_two _
  change ((Matrix.toeplitz 5 (Matrix.shiftBinomialCoeff 1 (R := ℤ)))ᵀ *
      (Matrix.toeplitz 5 (Matrix.shiftBinomialCoeff 1 (R := ℤ))) ^ 2)
      ⟨i.1, i.isLt⟩ ⟨j.1, j.isLt⟩ =
    (ex2B15Mat.reindex (finCongr rfl) (finCongr rfl)) i j
  rw [hp2, hmat]
  rfl

private lemma reducedBMatrix_16_1_2 :
    reducedBMatrix 16 1 2 = ex2B16Mat.reindex (finCongr rfl) (finCongr rfl) := by
  have hneg : ¬(2 < 16 % (1 + 2) ∧ 0 < 1 + 2) := by omega
  ext i j
  rw [reducedBMatrix_def, Matrix.toeplitzTwoOffDiagReducedMatrix_def,
    dite_eq_iff.mpr (Or.inr ⟨hneg, rfl⟩), Matrix.toeplitzTwoOffDiagRawBlock_def,
    dite_eq_iff.mpr (Or.inl ⟨by omega, rfl⟩)]
  have hm1 : Matrix.toeplitzTwoOffDiagM 1 2 ⟨16 % (1 + 2), by omega⟩ 0 = 2 := by
    rw [show (⟨16 % (1 + 2), by omega⟩ : Fin 3) = ⟨0 + 1, by omega⟩ from Fin.ext rfl]
    rw [Matrix.toeplitzTwoOffDiagM_succ, Matrix.toeplitzTwoOffDiagM_zero, perm_1_2_eq_zero]
    decide
  have hp1 : Matrix.toeplitzTwoOffDiagP 1 2 ⟨16 % (1 + 2), by omega⟩ 0 = 1 := by
    rw [show (⟨16 % (1 + 2), by omega⟩ : Fin 3) = ⟨0 + 1, by omega⟩ from Fin.ext rfl]
    rw [Matrix.toeplitzTwoOffDiagP_succ, Matrix.toeplitzTwoOffDiagP_zero, perm_1_2_eq_zero]
    decide
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Matrix.toeplitzTwoOffDiagFactor_def,
    hm1, hp1, Int.reduceToNat, Nat.reduceAdd, pow_one, List.prod_cons, List.prod_nil,
    Matrix.mul_one]
  rw [ite_eq_left_iff.mpr (by omega)]
  have hmat :
      (Matrix.toeplitz 5 (Matrix.shiftBinomialCoeff 2 (R := ℤ)))ᵀ *
        Matrix.toeplitz 5 (Matrix.shiftBinomialCoeff 1 (R := ℤ)) = ex2B16Mat := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_five, Matrix.toeplitz_apply,
        shiftBinomial_entry_decide, ex2B16Mat]
  change ((Matrix.toeplitz 5 (Matrix.shiftBinomialCoeff 2 (R := ℤ)))ᵀ *
      Matrix.toeplitz 5 (Matrix.shiftBinomialCoeff 1 (R := ℤ))) ⟨i.1, i.isLt⟩ ⟨j.1, j.isLt⟩ =
    (ex2B16Mat.reindex (finCongr rfl) (finCongr rfl)) i j
  rw [hmat]
  rfl

private lemma reducedBMatrix_17_1_2 :
    reducedBMatrix 17 1 2 = ex2B17Mat.reindex (finCongr rfl) (finCongr rfl) := by
  have hneg : ¬(2 < 17 % (1 + 2) ∧ 0 < 1 + 2) := by omega
  ext i j
  rw [reducedBMatrix_def, Matrix.toeplitzTwoOffDiagReducedMatrix_def,
    dite_eq_iff.mpr (Or.inr ⟨hneg, rfl⟩), Matrix.toeplitzTwoOffDiagRawBlock_def,
    dite_eq_iff.mpr (Or.inl ⟨by omega, rfl⟩)]
  have hm2 : Matrix.toeplitzTwoOffDiagM 1 2 ⟨17 % (1 + 2), by omega⟩ 0 = 3 := by
    rw [show (⟨17 % (1 + 2), by omega⟩ : Fin 3) = ⟨1 + 1, by omega⟩ from Fin.ext rfl]
    rw [Matrix.toeplitzTwoOffDiagM_succ, Matrix.toeplitzTwoOffDiagM_succ,
      Matrix.toeplitzTwoOffDiagM_zero, perm_1_2_eq_zero]
    decide
  have hp2 : Matrix.toeplitzTwoOffDiagP 1 2 ⟨17 % (1 + 2), by omega⟩ 0 = 0 := by
    rw [show (⟨17 % (1 + 2), by omega⟩ : Fin 3) = ⟨1 + 1, by omega⟩ from Fin.ext rfl]
    rw [Matrix.toeplitzTwoOffDiagP_succ, Matrix.toeplitzTwoOffDiagP_succ,
      Matrix.toeplitzTwoOffDiagP_zero, perm_1_2_eq_zero]
    decide
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Matrix.toeplitzTwoOffDiagFactor_def,
    hm2, hp2, Int.reduceToNat, Nat.reduceAdd, pow_zero, List.prod_cons, List.prod_nil,
    Matrix.mul_one]
  rw [ite_eq_left_iff.mpr (by omega), Matrix.mul_one]
  have hmat : (Matrix.toeplitz 5 (Matrix.shiftBinomialCoeff 3 (R := ℤ)))ᵀ = ex2B17Mat := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.transpose_apply, Matrix.toeplitz_apply, shiftBinomial_entry_decide, ex2B17Mat]
  change (Matrix.toeplitz 5 (Matrix.shiftBinomialCoeff 3 (R := ℤ)))ᵀ ⟨i.1, i.isLt⟩ ⟨j.1, j.isLt⟩ =
    (ex2B17Mat.reindex (finCongr rfl) (finCongr rfl)) i j
  rw [hmat]
  rfl

/-- Explicit `5 × 5` reduced matrices `B_5^{15,1,2}`, `B_5^{16,1,2}`, and `B_5^{17,1,2}`
(`main.tex:447-525`). -/
theorem example2_reducedBMatrices :
    reducedBMatrix 15 1 2 = !![1, 2, 1, 0, 0; 1, 3, 3, 1, 0; 0, 1, 3, 3, 1;
        0, 0, 1, 3, 3; 0, 0, 0, 1, 3] ∧
      reducedBMatrix 16 1 2 = !![2, 3, 1, 0, 0; 1, 3, 3, 1, 0; 0, 1, 3, 3, 1;
        0, 0, 1, 3, 3; 0, 0, 0, 1, 3] ∧
      reducedBMatrix 17 1 2 = !![3, 3, 1, 0, 0; 1, 3, 3, 1, 0; 0, 1, 3, 3, 1;
        0, 0, 1, 3, 3; 0, 0, 0, 1, 3] :=
  ⟨reducedBMatrix_15_1_2, reducedBMatrix_16_1_2, reducedBMatrix_17_1_2⟩

/-- Zero-eigenvalue counts `n₀ = 0, 1, 2` for `n = 15, 16, 17` and `{r, s} = {1, 2}`
(`main.tex:526`). -/
theorem example2_zeroEigCounts :
    zeroEigCount 15 1 2 = 0 ∧ zeroEigCount 16 1 2 = 1 ∧ zeroEigCount 17 1 2 = 2 := by
  decide

private def ex2B15List : List (List ℤ) :=
  [[1, 2, 1, 0, 0], [1, 3, 3, 1, 0], [0, 1, 3, 3, 1], [0, 0, 1, 3, 3], [0, 0, 0, 1, 3]]

private def ex2B16List : List (List ℤ) :=
  [[2, 3, 1, 0, 0], [1, 3, 3, 1, 0], [0, 1, 3, 3, 1], [0, 0, 1, 3, 3], [0, 0, 0, 1, 3]]

private def ex2B17List : List (List ℤ) :=
  [[3, 3, 1, 0, 0], [1, 3, 3, 1, 0], [0, 1, 3, 3, 1], [0, 0, 1, 3, 3], [0, 0, 0, 1, 3]]

private lemma ex2B15Mat_eq : ex2B15Mat = listToMatrix 5 ex2B15List := by
  ext i j
  rw [listToMatrix_apply]
  fin_cases i <;> fin_cases j <;> decide

private lemma ex2B16Mat_eq : ex2B16Mat = listToMatrix 5 ex2B16List := by
  ext i j
  rw [listToMatrix_apply]
  fin_cases i <;> fin_cases j <;> decide

private lemma ex2B17Mat_eq : ex2B17Mat = listToMatrix 5 ex2B17List := by
  ext i j
  rw [listToMatrix_apply]
  fin_cases i <;> fin_cases j <;> decide

private lemma charpoly_eq_of_dim_eq {n m : ℕ} (h : n = m) (A : Matrix (Fin n) (Fin n) ℤ)
    (B : Matrix (Fin m) (Fin m) ℤ)
    (hAB : ∀ (i j : Fin n), A i j = B ⟨i.1, h ▸ i.isLt⟩ ⟨j.1, h ▸ j.isLt⟩) :
    A.charpoly = B.charpoly := by
  subst h
  congr 1
  ext i j
  exact hAB i j

/-- Exact characteristic polynomials `q_5^{15,1,2}`, `q_5^{16,1,2}`, `q_5^{17,1,2}`
(`main.tex:529-531`). -/
theorem example2_reduced_charpolys :
    (reducedBMatrix 15 1 2).charpoly =
        Polynomial.X ^ 5 - 13 * Polynomial.X ^ 4 + 55 * Polynomial.X ^ 3 -
          84 * Polynomial.X ^ 2 + 35 * Polynomial.X - 1 ∧
      (reducedBMatrix 16 1 2).charpoly =
        Polynomial.X ^ 5 - 14 * Polynomial.X ^ 4 + 66 * Polynomial.X ^ 3 -
          120 * Polynomial.X ^ 2 + 70 * Polynomial.X - 6 ∧
      (reducedBMatrix 17 1 2).charpoly =
        Polynomial.X ^ 5 - 15 * Polynomial.X ^ 4 + 78 * Polynomial.X ^ 3 -
          165 * Polynomial.X ^ 2 + 126 * Polynomial.X - 21 := by
  have hc15 : (reducedBMatrix 15 1 2).charpoly = ex2B15Mat.charpoly :=
    charpoly_eq_of_dim_eq (rfl : nSigma 15 1 2 = 5) _ ex2B15Mat
      fun i j ↦ congrFun (congrFun reducedBMatrix_15_1_2 i) j
  have hc16 : (reducedBMatrix 16 1 2).charpoly = ex2B16Mat.charpoly :=
    charpoly_eq_of_dim_eq (rfl : nSigma 16 1 2 = 5) _ ex2B16Mat
      fun i j ↦ congrFun (congrFun reducedBMatrix_16_1_2 i) j
  have hc17 : (reducedBMatrix 17 1 2).charpoly = ex2B17Mat.charpoly :=
    charpoly_eq_of_dim_eq (rfl : nSigma 17 1 2 = 5) _ ex2B17Mat
      fun i j ↦ congrFun (congrFun reducedBMatrix_17_1_2 i) j
  rw [hc15, hc16, hc17]
  refine ⟨?_, ?_, ?_⟩
  · rw [charpoly_eq_intPolyOfList_of_newton ex2B15Mat ex2B15List [-1, 35, -84, 55, -13, 1]
      ex2B15Mat_eq (by decide)]
    simp [intPolyOfList_cons, intPolyOfList_nil]
    ring
  · rw [charpoly_eq_intPolyOfList_of_newton ex2B16Mat ex2B16List [-6, 70, -120, 66, -14, 1]
      ex2B16Mat_eq (by decide)]
    simp [intPolyOfList_cons, intPolyOfList_nil]
    ring
  · rw [charpoly_eq_intPolyOfList_of_newton ex2B17Mat ex2B17List [-21, 126, -165, 78, -15, 1]
      ex2B17Mat_eq (by decide)]
    simp [intPolyOfList_cons, intPolyOfList_nil]
    ring

private def listRowMatches12 (n : ℕ) (L : List (List ℤ)) : Bool :=
  (L.length == n) && L.all fun row ↦ row.length == n

private def eyeList (n : ℕ) : List (List ℤ) :=
  (List.range n).map fun i ↦ (List.range n).map fun j ↦ if i = j then 1 else 0

private def step12Row (row : List ℤ) : List ℤ :=
  List.zipWith (· + ·) (row.drop 1 ++ [0]) ([0, 0] ++ row)

private def step12Mat (A : List (List ℤ)) : List (List ℤ) :=
  A.map step12Row

private def diagSum : ℕ → List (List ℤ) → ℤ
  | _, [] => 0
  | k, row :: rows => row.getD k 0 + diagSum (k + 1) rows

private def tracePows12Aux (curr : List (List ℤ)) : ℕ → List ℤ
  | 0 => []
  | k + 1 =>
    let next := step12Mat curr
    diagSum 0 next :: tracePows12Aux next k

private def tracePows12 (n : ℕ) : List ℤ :=
  tracePows12Aux (eyeList n) n

private def newtonRecChecks12 (crev trs : List ℤ) : Bool :=
  (crev.getD 0 0 == 1) &&
    (List.range trs.length).all fun r0 ↦
      let r := r0 + 1
      ((r : ℤ) * crev.getD r 0 ==
        -((List.range r).map fun j ↦ crev.getD (r - (j + 1)) 0 * trs.getD j 0).sum)

private def toeplitz12CharpolyCheck (n : ℕ) (pCoeffs : List ℤ) : Bool :=
  (1 ≤ n) && (pCoeffs.length == n + 1) && newtonRecChecks12 pCoeffs.reverse (tracePows12 n)

private lemma coeff_intPolyOfList12 (l : List ℤ) (k : ℕ) :
    (intPolyOfList l).coeff k = l.getD k 0 := by
  induction l generalizing k with
  | nil => simp [intPolyOfList_nil]
  | cons a as ih =>
    rw [intPolyOfList_cons]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_of_ne_zero (Nat.succ_ne_zero k),
        Polynomial.coeff_X_mul, zero_add, ih, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]

private lemma natDegree_intPolyOfList12_le (l : List ℤ) (d : ℕ) (hl : l.length = d + 1) :
    (intPolyOfList l).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_intPolyOfList12, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
    Option.getD_none]

private lemma listRowMatches12_iff {n : ℕ} {L : List (List ℤ)} :
    listRowMatches12 n L = true ↔ L.length = n ∧ ∀ i : Fin n, (L.getD i.1 []).length = n := by
  simp only [listRowMatches12, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  constructor
  · rintro ⟨hlen, hall⟩
    refine ⟨hlen, fun i ↦ ?_⟩
    have hi : i.1 < L.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact hall _ (List.getElem_mem hi)
  · rintro ⟨hlen, hall⟩
    refine ⟨hlen, fun row hrow ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrow
    have h := hall ⟨i, by omega⟩
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using h

private lemma eyeList_valid (n : ℕ) :
    listRowMatches12 n (eyeList n) = true ∧ listToMatrix n (eyeList n) = 1 := by
  have hvalid : listRowMatches12 n (eyeList n) = true := by
    rw [listRowMatches12_iff]
    refine ⟨by simp [eyeList], fun i ↦ ?_⟩
    simp [eyeList, List.getD_eq_getElem?_getD]
  refine ⟨hvalid, ?_⟩
  ext i j
  rw [listToMatrix_apply, Matrix.one_apply]
  simp only [eyeList, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt,
    List.getElem?_range j.isLt, Option.map_some, Option.getD_some]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    simp [hij, hne]

private lemma step12Row_length {n : ℕ} (hn : 1 ≤ n) {row : List ℤ} (hrow : row.length = n) :
    (step12Row row).length = n := by
  simp only [step12Row, List.length_zipWith, List.length_append, List.length_drop,
    List.length_cons, List.length_nil, hrow]
  omega

private lemma step12Row_getD {n : ℕ} (hn : 1 ≤ n) {row : List ℤ} (hrow : row.length = n)
    {j : ℕ} (hj : j < n) :
    (step12Row row).getD j 0 =
      (if j + 1 < n then row.getD (j + 1) 0 else 0) +
        (if 2 ≤ j then row.getD (j - 2) 0 else 0) := by
  have ha_len : (row.drop 1 ++ [0]).length = n := by
    simp [List.length_append, hrow]; omega
  have hb_len : ([0, 0] ++ row).length = 2 + n := by
    simp [hrow]; omega
  have hlt_a : j < (row.drop 1 ++ [0]).length := by omega
  have hlt_b : j < ([0, 0] ++ row).length := by omega
  have hlt_z : j < (step12Row row).length := by rw [step12Row_length hn hrow]; exact hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_z, Option.getD_some]
  dsimp only [step12Row] at hlt_z ⊢
  rw [List.getElem_zipWith]
  have ha : (row.drop 1 ++ [0])[j] = if j + 1 < n then row.getD (j + 1) 0 else 0 := by
    by_cases hj1 : j + 1 < n
    · have hlt_d : j < (row.drop 1).length := by simp [hrow]; omega
      rw [List.getElem_append_left hlt_d, List.getElem_drop,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
        ite_eq_left_iff.mpr (fun h ↦ absurd hj1 h)]
      congr 1; omega
    · have hle_d : (row.drop 1).length ≤ j := by simp [hrow]; omega
      have hidx : j - (row.drop 1).length = 0 := by simp [hrow]; omega
      rw [List.getElem_append_right hle_d, ite_eq_right_iff.mpr (fun h ↦ absurd h hj1)]
      simp
  have hb : ([0, 0] ++ row)[j] = if 2 ≤ j then row.getD (j - 2) 0 else 0 := by
    by_cases hj2 : 2 ≤ j
    · have hle : ([0, 0] : List ℤ).length ≤ j := by simpa using hj2
      rw [List.getElem_append_right hle, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by
          have hlen2 : ([0, 0] : List ℤ).length = 2 := rfl
          omega),
        Option.getD_some, ite_eq_left_iff.mpr (fun h ↦ absurd hj2 h)]
      simp
    · have hlt2 : j < ([0, 0] : List ℤ).length := by simp; omega
      rw [List.getElem_append_left hlt2, ite_eq_right_iff.mpr (fun h ↦ absurd h hj2)]
      interval_cases j <;> rfl
  rw [ha, hb]

private lemma step12Mat_valid {n : ℕ} (hn : 1 ≤ n) {A : List (List ℤ)}
    (hA : listRowMatches12 n A = true) :
    listRowMatches12 n (step12Mat A) = true ∧
      listToMatrix n (step12Mat A) = listToMatrix n A * toeplitzGInt n 1 2 := by
  obtain ⟨hAlen, hArow⟩ := listRowMatches12_iff.mp hA
  have hvalid : listRowMatches12 n (step12Mat A) = true := by
    rw [listRowMatches12_iff]
    refine ⟨by simp [step12Mat, hAlen], fun i ↦ ?_⟩
    have hi : i.1 < A.length := by omega
    rw [step12Mat, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
      Option.map_some, Option.getD_some]
    have hri := hArow i
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hri
    exact step12Row_length hn hri
  refine ⟨hvalid, ?_⟩
  ext i j
  have hi : i.1 < A.length := by omega
  have hri : (A.getD i.1 []).length = n := hArow i
  have hrowGet : (step12Mat A).getD i.1 [] = step12Row (A.getD i.1 []) := by
    simp [step12Mat, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hi]
  rw [listToMatrix_apply, hrowGet, step12Row_getD hn hri j.isLt]
  rw [Matrix.mul_apply]
  have hterm : ∀ k : Fin n,
      listToMatrix n A i k * toeplitzGInt n 1 2 k j =
        (if k.1 = j.1 + 1 then listToMatrix n A i k else 0) +
          (if j.1 = k.1 + 2 then listToMatrix n A i k else 0) := by
    intro k
    rw [toeplitzGInt_def, Matrix.toeplitz_apply, Matrix.twoOffDiagCoeff_def]
    have h1 : ((k : ℤ) - j = (1 : ℕ)) ↔ k.1 = j.1 + 1 := by omega
    have h2 : ((k : ℤ) - j = -(2 : ℕ)) ↔ j.1 = k.1 + 2 := by omega
    rw [ite_congr (propext h1) (fun _ ↦ rfl) (fun _ ↦ rfl),
      ite_congr (propext h2) (fun _ ↦ rfl) (fun _ ↦ rfl), mul_add]
    congr 1 <;> split_ifs <;> simp
  simp_rw [hterm, Finset.sum_add_distrib]
  have hsum1 :
      ∑ k : Fin n, (if k.1 = j.1 + 1 then listToMatrix n A i k else 0) =
        if j.1 + 1 < n then (A.getD i.1 []).getD (j.1 + 1) 0 else 0 := by
    by_cases hj1 : j.1 + 1 < n
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj1 h),
        Finset.sum_eq_single (⟨j.1 + 1, hj1⟩ : Fin n)]
      · simp [listToMatrix_apply]
      · intro k _ hkne
        have hval : k.1 ≠ j.1 + 1 := fun h ↦ hkne (Fin.ext h)
        simp [hval]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj1)]
      exact Finset.sum_eq_zero fun k _ ↦ by
        have hk : k.1 < n := k.isLt
        have hne : k.1 ≠ j.1 + 1 := by omega
        simp [hne]
  have hsum2 :
      ∑ k : Fin n, (if j.1 = k.1 + 2 then listToMatrix n A i k else 0) =
        if 2 ≤ j.1 then (A.getD i.1 []).getD (j.1 - 2) 0 else 0 := by
    by_cases hj2 : 2 ≤ j.1
    · have hklt : j.1 - 2 < n := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj2 h),
        Finset.sum_eq_single (⟨j.1 - 2, hklt⟩ : Fin n)]
      · rw [listToMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (by dsimp; omega) h)]
      · intro k _ hkne
        have hval : j.1 ≠ k.1 + 2 := fun h ↦ hkne (Fin.ext (by dsimp; omega))
        simp [hval]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj2)]
      exact Finset.sum_eq_zero fun k _ ↦ by
        have hne : j.1 ≠ k.1 + 2 := by omega
        simp [hne]
  rw [hsum1, hsum2]

private lemma diagSum_eq_trace_aux (n : ℕ) (rows : List (List ℤ)) :
    ∀ k : ℕ, k + rows.length = n →
      diagSum k rows = ∑ j : Fin rows.length, (rows.getD j.1 []).getD (k + j.1) 0 := by
  induction rows with
  | nil =>
    intro k _
    simp [diagSum]
  | cons r rs ih =>
    intro k hk
    rw [diagSum, List.length_cons, Fin.sum_univ_succ]
    have hk' : (k + 1) + rs.length = n := by simp at hk; omega
    rw [ih (k + 1) hk']
    simp only [Fin.val_zero, add_zero, List.getD_cons_zero, Fin.val_succ,
      List.getD_cons_succ, add_assoc]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    congr 2
    omega

private lemma diagSum_eq_trace {n : ℕ} {A : List (List ℤ)} (hLen : A.length = n) :
    diagSum 0 A = (listToMatrix n A).trace := by
  have h := diagSum_eq_trace_aux n A 0 (by simp [hLen])
  rw [h, Matrix.trace]
  subst hLen
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [listToMatrix_apply]

private lemma tracePows12Aux_length (curr : List (List ℤ)) (rem : ℕ) :
    (tracePows12Aux curr rem).length = rem := by
  induction rem generalizing curr with
  | zero => rfl
  | succ rem ih => simp [tracePows12Aux, ih]

private lemma tracePows12Aux_getD {n : ℕ} (hn : 1 ≤ n) (curr : List (List ℤ))
    (hcurr : listRowMatches12 n curr = true) (rem t : ℕ) (ht : t < rem) :
    (tracePows12Aux curr rem).getD t 0 =
      (listToMatrix n curr * (toeplitzGInt n 1 2) ^ (t + 1)).trace := by
  induction rem generalizing curr t with
  | zero => omega
  | succ rem ih =>
    rw [tracePows12Aux]
    obtain ⟨hvalid, hmul⟩ := step12Mat_valid hn hcurr
    have hlen : (step12Mat curr).length = n := (listRowMatches12_iff.mp hvalid).1
    cases t with
    | zero =>
      simp [diagSum_eq_trace hlen, hmul]
    | succ t =>
      have hsub := ih (step12Mat curr) hvalid t (by omega)
      rw [hmul, Matrix.mul_assoc, ← pow_succ'] at hsub
      simpa using hsub

private lemma list_range_map_sum12 (f : ℕ → ℤ) (k : ℕ) :
    ((List.range k).map f).sum = ∑ j ∈ Finset.range k, f j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, Finset.sum_range_succ, ih]

private lemma charpoly_toeplitzGInt12_of_newton (n : ℕ) (pCoeffs : List ℤ)
    (hchk : toeplitz12CharpolyCheck n pCoeffs = true) :
    (toeplitzGInt n 1 2).charpoly = intPolyOfList pCoeffs := by
  simp only [toeplitz12CharpolyCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hn, hpLen⟩, hnewton⟩
  simp only [newtonRecChecks12, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range] at hnewton
  rcases hnewton with ⟨hhead, hrec⟩
  set P := intPolyOfList pCoeffs
  set Q := P.reflect n
  have hQ_coeff : ∀ r : ℕ, r ≤ n → Q.coeff r = pCoeffs.reverse.getD r 0 := by
    intro r hr
    rw [Polynomial.coeff_reflect, Polynomial.revAt_le hr, coeff_intPolyOfList12]
    have hrev : pCoeffs.reverse[r]? = pCoeffs[n - r]? := by
      rw [List.getElem?_reverse (by omega), hpLen, Nat.add_sub_cancel]
    simp [List.getD_eq_getElem?_getD, hrev]
  have hQ0 : Q.coeff 0 = 1 := by
    rw [hQ_coeff 0 (Nat.zero_le n)]
    exact hhead
  have htrs_len : (tracePows12 n).length = n := tracePows12Aux_length (eyeList n) n
  obtain ⟨heye_valid, heye_eq⟩ := eyeList_valid n
  have hcoeff : ∀ r : ℕ, (toeplitzGInt n 1 2).charpolyRev.coeff r = Q.coeff r := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      rcases eq_or_ne r 0 with rfl | hr0
      · rw [Matrix.coeff_charpolyRev_zero, hQ0]
      · rcases le_or_gt r n with hrn | hrn
        · have hN := Matrix.mul_coeff_charpolyRev_eq_neg_sum (toeplitzGInt n 1 2) r
          have hsum :
              ∑ j ∈ Finset.range r,
                (toeplitzGInt n 1 2).charpolyRev.coeff (r - (j + 1)) *
                  ((toeplitzGInt n 1 2) ^ (j + 1)).trace =
              ∑ j ∈ Finset.range r,
                pCoeffs.reverse.getD (r - (j + 1)) 0 * (tracePows12 n).getD j 0 := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            rw [ih (r - (j + 1)) (by omega), hQ_coeff (r - (j + 1)) (by omega)]
            have hjlt : j < n := by omega
            have htr : (tracePows12 n).getD j 0 = ((toeplitzGInt n 1 2) ^ (j + 1)).trace := by
              have h := tracePows12Aux_getD hn (eyeList n) heye_valid n j hjlt
              rw [heye_eq, Matrix.one_mul] at h
              exact h
            rw [← htr]
          have hrec_r := hrec (r - 1) (by rw [htrs_len]; omega)
          have hrsub : (r - 1) + 1 = r := by omega
          rw [hrsub] at hrec_r
          have hlistsum := list_range_map_sum12
            (fun j ↦ pCoeffs.reverse.getD (r - (j + 1)) 0 * (tracePows12 n).getD j 0) r
          rw [hsum, ← hlistsum, ← hrec_r, ← hQ_coeff r hrn] at hN
          have hrZ : (r : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hr0
          exact Int.eq_of_mul_eq_mul_left hrZ hN
        · have hA0 : (toeplitzGInt n 1 2).charpolyRev.coeff r = 0 :=
            Matrix.coeff_charpolyRev_eq_zero _ (by simp [hrn])
          have hPdeg : P.natDegree ≤ n := natDegree_intPolyOfList12_le pCoeffs n hpLen
          have hQdeg : Q.natDegree ≤ n := by
            have h := Polynomial.natDegree_reflect_le (N := n) (p := P)
            rwa [max_eq_left hPdeg] at h
          have hQ0' : Q.coeff r = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hA0, hQ0']
  have hrevEq : (toeplitzGInt n 1 2).charpolyRev = Q := AddMonoidAlgebra.ext (Finsupp.ext hcoeff)
  rw [Matrix.charpolyRev_eq_reflect, Fintype.card_fin] at hrevEq
  have href := congrArg (Polynomial.reflect n) hrevEq
  simpa [Q] using href

/-- Exact characteristic polynomial factorizations `p_{15}^{1,2} = q_5^{15,1,2}(x³)`,
`p_{16}^{1,2} = x q_5^{16,1,2}(x³)`, and `p_{17}^{1,2} = x² q_5^{17,1,2}(x³)`
(`main.tex:542-546`). -/
theorem example2_charpoly_factorizations :
    (toeplitzG 15 1 2).charpoly =
        ((reducedBMatrix 15 1 2).charpoly.map (algebraMap ℤ ℂ)).comp (Polynomial.X ^ 3) ∧
      (toeplitzG 16 1 2).charpoly =
        Polynomial.X *
          ((reducedBMatrix 16 1 2).charpoly.map (algebraMap ℤ ℂ)).comp (Polynomial.X ^ 3) ∧
      (toeplitzG 17 1 2).charpoly =
        Polynomial.X ^ 2 *
          ((reducedBMatrix 17 1 2).charpoly.map (algebraMap ℤ ℂ)).comp (Polynomial.X ^ 3) := by
  rcases example2_reduced_charpolys with ⟨hq15, hq16, hq17⟩
  have h15 : (toeplitzGInt 15 1 2).charpoly =
      intPolyOfList [-1, 0, 0, 35, 0, 0, -84, 0, 0, 55, 0, 0, -13, 0, 0, 1] :=
    charpoly_toeplitzGInt12_of_newton 15
      [-1, 0, 0, 35, 0, 0, -84, 0, 0, 55, 0, 0, -13, 0, 0, 1] (by decide)
  have h16 : (toeplitzGInt 16 1 2).charpoly =
      intPolyOfList [0, -6, 0, 0, 70, 0, 0, -120, 0, 0, 66, 0, 0, -14, 0, 0, 1] :=
    charpoly_toeplitzGInt12_of_newton 16
      [0, -6, 0, 0, 70, 0, 0, -120, 0, 0, 66, 0, 0, -14, 0, 0, 1] (by decide)
  have h17 : (toeplitzGInt 17 1 2).charpoly =
      intPolyOfList [0, 0, -21, 0, 0, 126, 0, 0, -165, 0, 0, 78, 0, 0, -15, 0, 0, 1] :=
    charpoly_toeplitzGInt12_of_newton 17
      [0, 0, -21, 0, 0, 126, 0, 0, -165, 0, 0, 78, 0, 0, -15, 0, 0, 1] (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [charpoly_toeplitzG_eq_map, h15, hq15]
    simp [intPolyOfList_cons, intPolyOfList_nil, Polynomial.pow_comp]
    ring
  · rw [charpoly_toeplitzG_eq_map, h16, hq16]
    simp [intPolyOfList_cons, intPolyOfList_nil, Polynomial.pow_comp]
    ring
  · rw [charpoly_toeplitzG_eq_map, h17, hq17]
    simp [intPolyOfList_cons, intPolyOfList_nil, Polynomial.pow_comp]
    ring

/-- Spectral radius bound power `R^σ = 27 / 4` (`main.tex:552`). -/
theorem example2_spectralRadiusBoundPow :
    spectralRadiusBoundPow 1 2 = 27 / 4 := by
  rw [spectralRadiusBoundPow_def]
  norm_num

/-- Spectral radius bound `R = (27 / 4)^{1/3}` (`main.tex:554`). -/
theorem example2_spectralRadiusBound :
    spectralRadiusBound 1 2 = (27 / 4 : ℝ) ^ ((1 : ℝ) / 3) ∧
      spectralRadiusBound 1 2 ^ 3 = 27 / 4 := by
  refine ⟨?_, ?_⟩
  · rw [spectralRadiusBound_def, example2_spectralRadiusBoundPow]
    norm_num
  · simpa [show 1 + 2 = 3 from rfl, example2_spectralRadiusBoundPow] using
      spectralRadiusBound_pow_sigma (r := 1) (s := 2) (by omega) (by omega)

end Example2

end Papers.arxiv_2305_15107
