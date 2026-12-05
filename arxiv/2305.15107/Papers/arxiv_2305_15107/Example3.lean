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

public import Papers.arxiv_2305_15107.SpectralSplits
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Matrix.Block

/-!
# Example 3: `{r, s} = {2, 4}` (`arXiv:2305.15107`, Subsection 3.3)

Formalization of Subsection 3.3 (`main.tex:567-735`) of Ekström and Meadon (`arXiv:2305.15107`),
covering `{r, s} = {2, 4}` (`γ = 2`, `σ = 6`, `ω = 3`, `{r_γ, s_γ} = {1, 2}`) for
`n ∈ {12..17}`: Table 1 parameters (`example3_table1_params`), reduced matrices `B_2^{6,1,2}..`
`B_3^{9,1,2}` (`example3_reducedBMatrices`), Table 2 characteristic polynomials and factorizations
(`example3_reduced_charpolys`, `example3_toeplitzG12_charpolys`,
`example3_charpoly_factorizations`), and explicit block-diagonal similarities of
`T_{12}(g_{2,4})^3` and `T_{13}(g_{2,4})^3` (`example3_T12_cube_block_decomp`,
`example3_T13_cube_block_decomp`).

## Main declarations

- `Papers.arxiv_2305_15107.ex3Blocks12`, `Papers.arxiv_2305_15107.ex3Block12Equiv`,
  `Papers.arxiv_2305_15107.ex3Block13Sizes`, `Papers.arxiv_2305_15107.ex3Blocks13`,
  `Papers.arxiv_2305_15107.ex3Block13Equiv`.
- `Papers.arxiv_2305_15107.example3_table1_params`,
  `Papers.arxiv_2305_15107.example3_reducedBMatrices`,
  `Papers.arxiv_2305_15107.example3_reduced_charpolys`,
  `Papers.arxiv_2305_15107.example3_toeplitzG12_charpolys`,
  `Papers.arxiv_2305_15107.example3_charpoly_factorizations`,
  `Papers.arxiv_2305_15107.example3_T12_cube_block_decomp`,
  `Papers.arxiv_2305_15107.example3_T13_cube_block_decomp`.

## Source correspondence

Corresponds to Subsection 3.3 (`main.tex:567-735`, `\ref{table:example3}`,
`\eqref{eq:example3:Bnmats}`, `\ref{tbl:exampl3:charpoly}`) of `arXiv:2305.15107`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_15107

open Matrix Polynomial

/-! ### 1. Computable Helpers for Integer Toeplitz Matrices and Permutations -/

section Helpers

private def toeplitzGList (n r s : ℕ) : List (List ℤ) :=
  List.ofFn fun i : Fin n ↦
    List.ofFn fun j : Fin n ↦
      (if (i : ℤ) - j = (r : ℤ) then (1 : ℤ) else 0) +
        (if (i : ℤ) - j = -(s : ℤ) then 1 else 0)

private lemma toeplitzGInt_eq_listToMatrix (n r s : ℕ) :
    toeplitzGInt n r s = listToMatrix n (toeplitzGList n r s) := by
  ext i j
  rw [toeplitzGInt_def, Matrix.toeplitz_apply, Matrix.twoOffDiagCoeff_def, listToMatrix_apply]
  simp only [toeplitzGList, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, j.isLt,
    ↓reduceDIte, Option.getD_some]

private lemma mat_eq_fin {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℤ}
    (h : ((List.finRange n).all fun i ↦ (List.finRange n).all fun j ↦ A i j == B i j) = true) :
    A = B := by
  ext i j
  exact beq_iff_eq.mp (List.all_eq_true.mp
    (List.all_eq_true.mp h i (List.mem_finRange i)) j (List.mem_finRange j))

private lemma reduced_charpoly_eq_newton {n m : ℕ} (hm : nSigma n 1 2 = m)
    (A : Matrix (Fin m) (Fin m) ℤ) (L : List (List ℤ)) (p : List ℤ)
    (hred : ∀ i j : Fin (nSigma n 1 2),
      reducedBMatrix n 1 2 i j = A ⟨i.1, hm ▸ i.isLt⟩ ⟨j.1, hm ▸ j.isLt⟩)
    (hA : A = listToMatrix m L) (hchk : newtonCharpolyCheck m L p = true) :
    (reducedBMatrix n 1 2).charpoly = intPolyOfList p := by
  have hc : (reducedBMatrix n 1 2).charpoly = A.charpoly := by
    subst hm; congr 1; ext i j; exact hred i j
  rw [hc, charpoly_eq_intPolyOfList_of_newton A L p hA hchk]

private def permOfNatLists (n : ℕ) (fwd inv : List ℕ)
    (hl : (List.finRange n).all
      (fun i ↦ fwd.getD i.1 0 < n && inv.getD (fwd.getD i.1 0) 0 == i.1) = true)
    (hr : (List.finRange n).all
      (fun i ↦ inv.getD i.1 0 < n && fwd.getD (inv.getD i.1 0) 0 == i.1) = true) :
    Equiv.Perm (Fin n) where
  toFun i := ⟨fwd.getD i.1 0, by
    have h := List.all_eq_true.mp hl i (List.mem_finRange i)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1⟩
  invFun i := ⟨inv.getD i.1 0, by
    have h := List.all_eq_true.mp hr i (List.mem_finRange i)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1⟩
  left_inv i := by
    have h := List.all_eq_true.mp hl i (List.mem_finRange i)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h; exact Fin.ext h.2
  right_inv i := by
    have h := List.all_eq_true.mp hr i (List.mem_finRange i)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h; exact Fin.ext h.2

private lemma toeplitz_cube_eq_of_list (n r s : ℕ) (L : List (List ℤ))
    (hL : listRowMatches n (toeplitzGList n r s) = true)
    (hmul : listMatMul n (listMatMul n (toeplitzGList n r s) (toeplitzGList n r s))
      (toeplitzGList n r s) = L) :
    (toeplitzGInt n r s) ^ 3 = listToMatrix n L := by
  obtain ⟨hsqM, hsq⟩ := listMatMul_valid hL hL
  obtain ⟨_, hcb⟩ := listMatMul_valid hsqM hL
  rw [toeplitzGInt_eq_listToMatrix, pow_succ, pow_two, ← hsq, ← hcb, hmul]

private lemma toeplitz_cube_sim_of_reindex {n : ℕ} (σ : Equiv.Perm (Fin n))
    (D : Matrix (Fin n) (Fin n) ℤ)
    (h : Matrix.reindex σ.symm σ.symm ((toeplitzGInt n 2 4) ^ 3) = D) :
    ∃ P : Matrix (Fin n) (Fin n) ℂ, IsUnit P.det ∧
      (toeplitzG n 2 4) ^ 3 = P⁻¹ * (D.map (algebraMap ℤ ℂ)) * P := by
  have hmapT : (toeplitzGInt n 2 4).map (algebraMap ℤ ℂ) = toeplitzG n 2 4 := by
    ext i j; rw [Matrix.map_apply, toeplitzG_def, toeplitzGInt_def, Matrix.toeplitz_apply,
      Matrix.toeplitz_apply, Matrix.twoOffDiagCoeff_def, Matrix.twoOffDiagCoeff_def]; simp
  have hmapPow : ((toeplitzGInt n 2 4) ^ 3).map (algebraMap ℤ ℂ) = (toeplitzG n 2 4) ^ 3 := by
    rw [← hmapT, ← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply]
  have hinv : (σ.permMatrix ℂ)⁻¹ = σ⁻¹.permMatrix ℂ := Matrix.inv_eq_right_inv
    (by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one])
  have hconj : (σ.permMatrix ℂ) * ((toeplitzG n 2 4) ^ 3) * (σ.permMatrix ℂ)⁻¹ =
      D.map (algebraMap ℤ ℂ) := by
    rw [hinv, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv,
      ← hmapPow, ← h]
    ext i j; simp [Matrix.reindex_apply, Equiv.Perm.inv_def]
  have hinvL : (σ.permMatrix ℂ)⁻¹ * σ.permMatrix ℂ = 1 := by
    rw [hinv, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
  refine ⟨σ.permMatrix ℂ, Matrix.isUnit_det_of_left_inverse hinvL, ?_⟩
  calc (toeplitzG n 2 4) ^ 3 = 1 * ((toeplitzG n 2 4) ^ 3) * 1 := by simp
    _ = ((σ.permMatrix ℂ)⁻¹ * σ.permMatrix ℂ) * ((toeplitzG n 2 4) ^ 3) *
          ((σ.permMatrix ℂ)⁻¹ * σ.permMatrix ℂ) := by rw [hinvL]
    _ = (σ.permMatrix ℂ)⁻¹ * ((σ.permMatrix ℂ) * ((toeplitzG n 2 4) ^ 3) * (σ.permMatrix ℂ)⁻¹) *
          σ.permMatrix ℂ := by simp only [Matrix.mul_assoc]
    _ = (σ.permMatrix ℂ)⁻¹ * (D.map (algebraMap ℤ ℂ)) * σ.permMatrix ℂ := by rw [hconj]

end Helpers

/-! ### 2. Table 1 Parameters and Reduced Matrices `B_2^{6,1,2}..B_3^{9,1,2}` -/

section ParametersAndReduced

/-- Table 1 parameters (`\ref{table:example3}`, `main.tex:568-581`) for `{r, s} = {2, 4}` and
`n ∈ {12, 13, 14, 15, 16, 17}`. -/
theorem example3_table1_params :
    let row (n : ℕ) :=
      (betaSigma n 2 4, nSigma n 2 4, betaGamma n 2 4, nGamma n 2 4, betaGammaSigma n 2 4,
        nGammaSigma n 2 4, nSigma (nGamma n 2 4 + 1) (rGamma 2 4) (sGamma 2 4),
        zeroEigCount n 2 4)
    gammaParam 2 4 = 2 ∧ sigmaParam 2 4 = 6 ∧ omegaParam 2 4 = 3 ∧
      rGamma 2 4 = 1 ∧ sGamma 2 4 = 2 ∧ sigmaGamma 2 4 = 3 ∧
      row 12 = (0, 2, 0, 6, 0, 2, 2, 0) ∧ row 13 = (1, 2, 1, 6, 0, 2, 2, 1) ∧
      row 14 = (2, 2, 0, 7, 1, 2, 2, 2) ∧ row 15 = (3, 2, 1, 7, 1, 2, 2, 3) ∧
      row 16 = (4, 2, 0, 8, 2, 2, 3, 4) ∧ row 17 = (5, 2, 1, 8, 2, 2, 3, 2) := by
  dsimp only
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [Prod.mk.injEq]; exact ⟨by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

private lemma perm_1_2_eq_zero (k : Fin 1) : Matrix.toeplitzTwoOffDiagPerm 1 2 k = 0 :=
  Subsingleton.elim _ _

private lemma shiftBinomial_entry_decide {m : ℕ} (k : ℤ) :
    Matrix.shiftBinomialCoeff m (R := ℤ) k =
      if -1 ≤ k ∧ k < (m : ℤ) then (Nat.choose m (k + 1).toNat : ℤ) else 0 :=
  Matrix.shiftBinomialCoeff_def m k

private lemma reducedBMatrix_1_2_eq_raw (n : ℕ) : reducedBMatrix n 1 2 = rawBMatrix n 1 2 := by
  have hneg : ¬(2 < n % (1 + 2) ∧ 0 < 1 + 2) := by omega
  rw [reducedBMatrix_def, rawBMatrix_def, Matrix.toeplitzTwoOffDiagReducedMatrix_def,
    dite_eq_iff.mpr (Or.inr ⟨hneg, rfl⟩)]

private lemma reducedBMatrix_1_2_mod0 {n m : ℕ} (hm : nSigma n 1 2 = m) (hmod : n % 3 = 0)
    (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : (Matrix.toeplitz m (Matrix.shiftBinomialCoeff 1 (R := ℤ)))ᵀ *
      (Matrix.toeplitz m (Matrix.shiftBinomialCoeff 1 (R := ℤ)) *
        Matrix.toeplitz m (Matrix.shiftBinomialCoeff 1 (R := ℤ))) = M) :
    ∀ i j : Fin (nSigma n 1 2),
      reducedBMatrix n 1 2 i j = M ⟨i.1, hm ▸ i.isLt⟩ ⟨j.1, hm ▸ j.isLt⟩ := by
  subst hm; intro i j
  rw [reducedBMatrix_1_2_eq_raw, rawBMatrix_def, Matrix.toeplitzTwoOffDiagRawBlock_def,
    dite_eq_iff.mpr (Or.inl ⟨by omega, rfl⟩)]
  have hm0 : Matrix.toeplitzTwoOffDiagM 1 2 ⟨n % (1 + 2), by omega⟩ 0 = 1 := by
    simp only [Nat.reduceAdd, hmod]; exact Matrix.toeplitzTwoOffDiagM_zero 1 2 (by omega) 0
  have hp0 : Matrix.toeplitzTwoOffDiagP 1 2 ⟨n % (1 + 2), by omega⟩ 0 = 2 := by
    simp only [Nat.reduceAdd, hmod]
    rw [Matrix.toeplitzTwoOffDiagP_zero 1 2 (by omega) 0, perm_1_2_eq_zero]; decide
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Matrix.toeplitzTwoOffDiagFactor_def,
    hm0, hp0, Int.reduceToNat, Nat.reduceAdd, List.prod_cons, List.prod_nil, Matrix.mul_one]
  rw [ite_eq_left_iff.mpr (by omega), pow_two] at *; exact congrFun (congrFun hM i) j

private lemma reducedBMatrix_1_2_mod1 {n m : ℕ} (hm : nSigma n 1 2 = m) (hmod : n % 3 = 1)
    (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : (Matrix.toeplitz m (Matrix.shiftBinomialCoeff 2 (R := ℤ)))ᵀ *
      Matrix.toeplitz m (Matrix.shiftBinomialCoeff 1 (R := ℤ)) = M) :
    ∀ i j : Fin (nSigma n 1 2),
      reducedBMatrix n 1 2 i j = M ⟨i.1, hm ▸ i.isLt⟩ ⟨j.1, hm ▸ j.isLt⟩ := by
  subst hm; intro i j
  rw [reducedBMatrix_1_2_eq_raw, rawBMatrix_def, Matrix.toeplitzTwoOffDiagRawBlock_def,
    dite_eq_iff.mpr (Or.inl ⟨by omega, rfl⟩)]
  have hm1 : Matrix.toeplitzTwoOffDiagM 1 2 ⟨n % (1 + 2), by omega⟩ 0 = 2 := by
    rw [show (⟨n % (1 + 2), by omega⟩ : Fin 3) = ⟨0 + 1, by omega⟩ from Fin.ext (by omega),
      Matrix.toeplitzTwoOffDiagM_succ, Matrix.toeplitzTwoOffDiagM_zero, perm_1_2_eq_zero]; decide
  have hp1 : Matrix.toeplitzTwoOffDiagP 1 2 ⟨n % (1 + 2), by omega⟩ 0 = 1 := by
    rw [show (⟨n % (1 + 2), by omega⟩ : Fin 3) = ⟨0 + 1, by omega⟩ from Fin.ext (by omega),
      Matrix.toeplitzTwoOffDiagP_succ, Matrix.toeplitzTwoOffDiagP_zero, perm_1_2_eq_zero]; decide
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Matrix.toeplitzTwoOffDiagFactor_def,
    hm1, hp1, Int.reduceToNat, Nat.reduceAdd, pow_one, List.prod_cons, List.prod_nil,
    Matrix.mul_one]
  rw [ite_eq_left_iff.mpr (by omega)]; exact congrFun (congrFun hM i) j

private lemma reducedBMatrix_1_2_mod2 {n m : ℕ} (hm : nSigma n 1 2 = m) (hmod : n % 3 = 2)
    (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : (Matrix.toeplitz m (Matrix.shiftBinomialCoeff 3 (R := ℤ)))ᵀ = M) :
    ∀ i j : Fin (nSigma n 1 2),
      reducedBMatrix n 1 2 i j = M ⟨i.1, hm ▸ i.isLt⟩ ⟨j.1, hm ▸ j.isLt⟩ := by
  subst hm; intro i j
  rw [reducedBMatrix_1_2_eq_raw, rawBMatrix_def, Matrix.toeplitzTwoOffDiagRawBlock_def,
    dite_eq_iff.mpr (Or.inl ⟨by omega, rfl⟩)]
  have hm2 : Matrix.toeplitzTwoOffDiagM 1 2 ⟨n % (1 + 2), by omega⟩ 0 = 3 := by
    rw [show (⟨n % (1 + 2), by omega⟩ : Fin 3) = ⟨1 + 1, by omega⟩ from Fin.ext (by omega),
      Matrix.toeplitzTwoOffDiagM_succ, Matrix.toeplitzTwoOffDiagM_succ,
      Matrix.toeplitzTwoOffDiagM_zero, perm_1_2_eq_zero]; decide
  have hp2 : Matrix.toeplitzTwoOffDiagP 1 2 ⟨n % (1 + 2), by omega⟩ 0 = 0 := by
    rw [show (⟨n % (1 + 2), by omega⟩ : Fin 3) = ⟨1 + 1, by omega⟩ from Fin.ext (by omega),
      Matrix.toeplitzTwoOffDiagP_succ, Matrix.toeplitzTwoOffDiagP_succ,
      Matrix.toeplitzTwoOffDiagP_zero, perm_1_2_eq_zero]; decide
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue, Matrix.toeplitzTwoOffDiagFactor_def,
    hm2, hp2, Int.reduceToNat, Nat.reduceAdd, pow_zero, List.prod_cons, List.prod_nil,
    Matrix.mul_one]
  rw [ite_eq_left_iff.mpr (by omega), Matrix.mul_one]; exact congrFun (congrFun hM i) j

private lemma reducedBMatrix_6_1_2 : reducedBMatrix 6 1 2 = !![1, 2; 1, 3] := by
  ext i j
  refine reducedBMatrix_1_2_mod0 (rfl : nSigma 6 1 2 = 2) rfl !![1, 2; 1, 3] ?_ i j
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.toeplitz_apply,
      shiftBinomial_entry_decide] <;> rfl

private lemma reducedBMatrix_7_1_2 : reducedBMatrix 7 1 2 = !![2, 3; 1, 3] := by
  ext i j
  refine reducedBMatrix_1_2_mod1 (rfl : nSigma 7 1 2 = 2) rfl !![2, 3; 1, 3] ?_ i j
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.toeplitz_apply,
      shiftBinomial_entry_decide] <;> rfl

private lemma reducedBMatrix_8_1_2 : reducedBMatrix 8 1 2 = !![3, 3; 1, 3] := by
  ext i j
  refine reducedBMatrix_1_2_mod2 (rfl : nSigma 8 1 2 = 2) rfl !![3, 3; 1, 3] ?_ i j
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [Matrix.transpose_apply, Matrix.toeplitz_apply, shiftBinomial_entry_decide] <;> rfl

private lemma reducedBMatrix_9_1_2 : reducedBMatrix 9 1 2 = !![1, 2, 1; 1, 3, 3; 0, 1, 3] := by
  ext i j
  refine reducedBMatrix_1_2_mod0 (rfl : nSigma 9 1 2 = 3) rfl !![1, 2, 1; 1, 3, 3; 0, 1, 3] ?_ i j
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.toeplitz_apply,
      shiftBinomial_entry_decide] <;> rfl

/-- Explicit reduced matrices `B_2^{6,1,2}`, `B_2^{7,1,2}`, `B_2^{8,1,2}`, `B_3^{9,1,2}`
(`\eqref{eq:example3:Bnmats}`, `main.tex:587-611`). -/
theorem example3_reducedBMatrices :
    reducedBMatrix 6 1 2 = !![1, 2; 1, 3] ∧
      reducedBMatrix 7 1 2 = !![2, 3; 1, 3] ∧
      reducedBMatrix 8 1 2 = !![3, 3; 1, 3] ∧
      reducedBMatrix 9 1 2 = !![1, 2, 1; 1, 3, 3; 0, 1, 3] :=
  ⟨reducedBMatrix_6_1_2, reducedBMatrix_7_1_2, reducedBMatrix_8_1_2, reducedBMatrix_9_1_2⟩

end ParametersAndReduced

/-! ### 3. Characteristic Polynomials and Factorizations (`Table 2`) -/

section Charpolys

/-- Characteristic polynomials `q_2^{6,1,2}`, `q_2^{7,1,2}`, `q_2^{8,1,2}`, `q_3^{9,1,2}`
(`\ref{tbl:exampl3:charpoly}`, `main.tex:641-644`), verified via Newton trace identities. -/
theorem example3_reduced_charpolys :
    (reducedBMatrix 6 1 2).charpoly = Polynomial.X ^ 2 - 4 * Polynomial.X + 1 ∧
      (reducedBMatrix 7 1 2).charpoly = Polynomial.X ^ 2 - 5 * Polynomial.X + 3 ∧
      (reducedBMatrix 8 1 2).charpoly = Polynomial.X ^ 2 - 6 * Polynomial.X + 6 ∧
      (reducedBMatrix 9 1 2).charpoly =
        Polynomial.X ^ 3 - 7 * Polynomial.X ^ 2 + 10 * Polynomial.X - 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [reduced_charpoly_eq_newton (rfl : nSigma 6 1 2 = 2) !![1, 2; 1, 3] [[1, 2], [1, 3]]
      [1, -4, 1] (fun i j ↦ congrFun (congrFun reducedBMatrix_6_1_2 i) j)
      (mat_eq_fin (by decide)) (by decide)]
    simp only [intPolyOfList_cons, intPolyOfList_nil, map_neg, map_ofNat, map_one]; ring
  · rw [reduced_charpoly_eq_newton (rfl : nSigma 7 1 2 = 2) !![2, 3; 1, 3] [[2, 3], [1, 3]]
      [3, -5, 1] (fun i j ↦ congrFun (congrFun reducedBMatrix_7_1_2 i) j)
      (mat_eq_fin (by decide)) (by decide)]
    simp only [intPolyOfList_cons, intPolyOfList_nil, map_neg, map_ofNat, map_one]; ring
  · rw [reduced_charpoly_eq_newton (rfl : nSigma 8 1 2 = 2) !![3, 3; 1, 3] [[3, 3], [1, 3]]
      [6, -6, 1] (fun i j ↦ congrFun (congrFun reducedBMatrix_8_1_2 i) j)
      (mat_eq_fin (by decide)) (by decide)]
    simp only [intPolyOfList_cons, intPolyOfList_nil, map_neg, map_ofNat, map_one]; ring
  · rw [reduced_charpoly_eq_newton (rfl : nSigma 9 1 2 = 3) !![1, 2, 1; 1, 3, 3; 0, 1, 3]
      [[1, 2, 1], [1, 3, 3], [0, 1, 3]] [-1, 10, -7, 1]
      (fun i j ↦ congrFun (congrFun reducedBMatrix_9_1_2 i) j)
      (mat_eq_fin (by decide)) (by decide)]
    simp only [intPolyOfList_cons, intPolyOfList_nil, map_neg, map_ofNat, map_one]; ring

/-- Characteristic polynomials of `T_6(g_{1,2})..T_9(g_{1,2})` over `ℤ`, verified via
`charpoly_eq_intPolyOfList_of_newton`. -/
theorem example3_toeplitzG12_charpolys :
    (toeplitzGInt 6 1 2).charpoly = Polynomial.X ^ 6 - 4 * Polynomial.X ^ 3 + 1 ∧
      (toeplitzGInt 7 1 2).charpoly =
        Polynomial.X * (Polynomial.X ^ 6 - 5 * Polynomial.X ^ 3 + 3) ∧
      (toeplitzGInt 8 1 2).charpoly =
        Polynomial.X ^ 2 * (Polynomial.X ^ 6 - 6 * Polynomial.X ^ 3 + 6) ∧
      (toeplitzGInt 9 1 2).charpoly =
        Polynomial.X ^ 9 - 7 * Polynomial.X ^ 6 + 10 * Polynomial.X ^ 3 - 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [charpoly_eq_intPolyOfList_of_newton _ (toeplitzGList 6 1 2) [1, 0, 0, -4, 0, 0, 1]
      (toeplitzGInt_eq_listToMatrix 6 1 2) (by decide)]
    simp only [intPolyOfList_cons, intPolyOfList_nil, map_neg, map_ofNat, map_one, map_zero]; ring
  · rw [charpoly_eq_intPolyOfList_of_newton _ (toeplitzGList 7 1 2) [0, 3, 0, 0, -5, 0, 0, 1]
      (toeplitzGInt_eq_listToMatrix 7 1 2) (by decide)]
    simp only [intPolyOfList_cons, intPolyOfList_nil, map_neg, map_ofNat, map_one, map_zero]; ring
  · rw [charpoly_eq_intPolyOfList_of_newton _ (toeplitzGList 8 1 2) [0, 0, 6, 0, 0, -6, 0, 0, 1]
      (toeplitzGInt_eq_listToMatrix 8 1 2) (by decide)]
    simp only [intPolyOfList_cons, intPolyOfList_nil, map_neg, map_ofNat, map_one, map_zero]; ring
  · rw [charpoly_eq_intPolyOfList_of_newton _ (toeplitzGList 9 1 2)
      [-1, 0, 0, 10, 0, 0, -7, 0, 0, 1] (toeplitzGInt_eq_listToMatrix 9 1 2) (by decide)]
    simp only [intPolyOfList_cons, intPolyOfList_nil, map_neg, map_ofNat, map_one, map_zero]; ring

/-- Expanded Table 2 characteristic polynomials `p_{12}^{2,4}..p_{17}^{2,4}` and their exact
factorizations in terms of `q_2^{6,1,2}(x^3)..q_3^{9,1,2}(x^3)` (`\ref{tbl:exampl3:charpoly}`,
`main.tex:635-655`). -/
theorem example3_charpoly_factorizations :
    let q6 := ((reducedBMatrix 6 1 2).charpoly.map (algebraMap ℤ ℂ)).comp (Polynomial.X ^ 3)
    let q7 := ((reducedBMatrix 7 1 2).charpoly.map (algebraMap ℤ ℂ)).comp (Polynomial.X ^ 3)
    let q8 := ((reducedBMatrix 8 1 2).charpoly.map (algebraMap ℤ ℂ)).comp (Polynomial.X ^ 3)
    let q9 := ((reducedBMatrix 9 1 2).charpoly.map (algebraMap ℤ ℂ)).comp (Polynomial.X ^ 3)
    ((toeplitzG 12 2 4).charpoly =
        Polynomial.X ^ 12 - 8 * Polynomial.X ^ 9 + 18 * Polynomial.X ^ 6 -
          8 * Polynomial.X ^ 3 + 1 ∧
      (toeplitzG 12 2 4).charpoly = q6 * q6) ∧
    ((toeplitzG 13 2 4).charpoly =
        Polynomial.X * (Polynomial.X ^ 12 - 9 * Polynomial.X ^ 9 + 24 * Polynomial.X ^ 6 -
          17 * Polynomial.X ^ 3 + 3) ∧
      (toeplitzG 13 2 4).charpoly = Polynomial.X * q6 * q7) ∧
    ((toeplitzG 14 2 4).charpoly =
        Polynomial.X ^ 2 * (Polynomial.X ^ 12 - 10 * Polynomial.X ^ 9 + 31 * Polynomial.X ^ 6 -
          30 * Polynomial.X ^ 3 + 9) ∧
      (toeplitzG 14 2 4).charpoly = Polynomial.X ^ 2 * q7 * q7) ∧
    ((toeplitzG 15 2 4).charpoly =
        Polynomial.X ^ 3 * (Polynomial.X ^ 12 - 11 * Polynomial.X ^ 9 + 39 * Polynomial.X ^ 6 -
          48 * Polynomial.X ^ 3 + 18) ∧
      (toeplitzG 15 2 4).charpoly = Polynomial.X ^ 3 * q7 * q8) ∧
    ((toeplitzG 16 2 4).charpoly =
        Polynomial.X ^ 4 * (Polynomial.X ^ 12 - 12 * Polynomial.X ^ 9 + 48 * Polynomial.X ^ 6 -
          72 * Polynomial.X ^ 3 + 36) ∧
      (toeplitzG 16 2 4).charpoly = Polynomial.X ^ 4 * q8 * q8) ∧
    ((toeplitzG 17 2 4).charpoly =
        Polynomial.X ^ 2 * (Polynomial.X ^ 15 - 13 * Polynomial.X ^ 12 + 58 * Polynomial.X ^ 9 -
          103 * Polynomial.X ^ 6 + 66 * Polynomial.X ^ 3 - 6) ∧
      (toeplitzG 17 2 4).charpoly = Polynomial.X ^ 2 * q8 * q9) := by
  obtain ⟨h6, h7, h8, h9⟩ := example3_toeplitzG12_charpolys
  obtain ⟨hb6, hb7, hb8, hb9⟩ := example3_reduced_charpolys
  have hs12 := charpoly_toeplitzG_gcd_split 12 2 1 2 (by norm_num)
  have hs13 := charpoly_toeplitzG_gcd_split 13 2 1 2 (by norm_num)
  have hs14 := charpoly_toeplitzG_gcd_split 14 2 1 2 (by norm_num)
  have hs15 := charpoly_toeplitzG_gcd_split 15 2 1 2 (by norm_num)
  have hs16 := charpoly_toeplitzG_gcd_split 16 2 1 2 (by norm_num)
  have hs17 := charpoly_toeplitzG_gcd_split 17 2 1 2 (by norm_num)
  norm_num at hs12 hs13 hs14 hs15 hs16 hs17
  dsimp only
  simp only [charpoly_toeplitzG_eq_map, h6, h7, h8, h9, hb6, hb7, hb8, hb9]
    at hs12 hs13 hs14 hs15 hs16 hs17 ⊢
  refine ⟨⟨by rw [hs12]; simp; ring, by rw [hs12]; simp; ring⟩,
    ⟨by rw [hs13]; simp; ring, by rw [hs13]; simp; ring⟩,
    ⟨by rw [hs14]; simp; ring, by rw [hs14]; simp; ring⟩,
    ⟨by rw [hs15]; simp; ring, by rw [hs15]; simp; ring⟩,
    ⟨by rw [hs16]; simp; ring, by rw [hs16]; simp; ring⟩,
    ⟨by rw [hs17]; simp; ring, by rw [hs17]; simp; ring⟩⟩

end Charpolys

/-! ### 4. Explicit Block-Diagonal Similarities of `T_{12}(g_{2,4})^3` and `T_{13}(g_{2,4})^3` -/

section BlockDecompositions

private def perm12 : Equiv.Perm (Fin 12) :=
  permOfNatLists 12 [0, 6, 1, 7, 11, 5, 10, 4, 8, 2, 9, 3]
    [0, 2, 9, 11, 7, 5, 1, 3, 8, 10, 6, 4] (by decide) (by decide)

/-- Six `2 × 2` diagonal blocks of `T_{12}(g_{2,4})^3` (`main.tex:678-692`). -/
def ex3Blocks12 : Fin 6 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 | 1 => !![1, 2; 1, 3]
  | 2 | 3 => !![1, 1; 2, 3]
  | 4 | 5 => !![2, 1; 3, 2]

/-- Entrywise API for `ex3Blocks12`. -/
@[simp] theorem ex3Blocks12_apply (k : Fin 6) :
    ex3Blocks12 k = match k with
      | 0 | 1 => !![1, 2; 1, 3] | 2 | 3 => !![1, 1; 2, 3] | 4 | 5 => !![2, 1; 3, 2] := by
  fin_cases k <;> rfl

/-- Equivalence identifying `Σ k : Fin 6, Fin 2` with `Fin 12` in block order. -/
def ex3Block12Equiv : (Σ _k : Fin 6, Fin 2) ≃ Fin 12 where
  toFun p := ⟨2 * p.1.1 + p.2.1, by omega⟩
  invFun x := ⟨⟨x.1 / 2, by omega⟩, ⟨x.1 % 2, by omega⟩⟩
  left_inv p := by rcases p with ⟨k, i⟩; fin_cases k <;> fin_cases i <;> rfl
  right_inv x := by fin_cases x <;> rfl

private lemma ex3Block12Equiv_apply_priv (p : Σ _k : Fin 6, Fin 2) :
    (ex3Block12Equiv p).1 = 2 * p.1.1 + p.2.1 := by
  dsimp only [ex3Block12Equiv]; rfl

/-- Entrywise API for `ex3Block12Equiv`. -/
@[simp] theorem ex3Block12Equiv_apply (p : Σ _k : Fin 6, Fin 2) :
    (ex3Block12Equiv p).1 = 2 * p.1.1 + p.2.1 :=
  ex3Block12Equiv_apply_priv p

private lemma ex3Blocks12_sim4_priv :
    (!![0, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ) * !![1, 2; 1, 3] *
        !![-1, 1; 1, 0] = !![2, 1; 3, 2] ∧
      (!![0, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ) * !![-1, 1; 1, 0] = 1 :=
  ⟨mat_eq_fin (by decide), mat_eq_fin (by decide)⟩

private lemma ex3Blocks12_charpoly_eq (A : Matrix (Fin 2) (Fin 2) ℤ) (L : List (List ℤ))
    (hA : A = listToMatrix 2 L) (hchk : newtonCharpolyCheck 2 L [1, -4, 1] = true) :
    A.charpoly = Polynomial.X ^ 2 - 4 * Polynomial.X + 1 := by
  rw [charpoly_eq_intPolyOfList_of_newton A L [1, -4, 1] hA hchk]
  simp only [intPolyOfList_cons, intPolyOfList_nil, map_neg, map_ofNat, map_one]; ring

/-- Explicit `12 × 12` cube `T_{12}(g_{2,4})^3`, similarity `P⁻¹ D P` over `ℂ`,
`Matrix.reindex` block-diagonal decomposition into six `2 × 2` blocks, and characteristic
polynomial agreement (`main.tex:660-693, 695`). -/
theorem example3_T12_cube_block_decomp :
    let T12Cube := listToMatrix 12
      [[1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0],
       [0, 0, 2, 0, 0, 0, 0, 0, 3, 0, 0, 0], [0, 0, 0, 2, 0, 0, 0, 0, 0, 3, 0, 0],
       [0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 2, 0], [0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 2],
       [1, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0],
       [0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0],
       [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1]]
    let D12Mat := listToMatrix 12
      [[1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
       [0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0],
       [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 3, 0, 0, 0, 0, 0, 0],
       [0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 2, 3, 0, 0, 0, 0],
       [0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 3, 2, 0, 0],
       [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 2]]
    let D12 := Matrix.reindex ex3Block12Equiv ex3Block12Equiv (Matrix.blockDiagonal' ex3Blocks12)
    let S : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 1]
    let e6 : Fin (nSigma 6 1 2) ≃ Fin 2 := finCongr (rfl : nSigma 6 1 2 = 2)
    let B6 : Matrix (Fin 2) (Fin 2) ℤ := (reducedBMatrix 6 1 2).reindex e6 e6
    (toeplitzGInt 12 2 4) ^ 3 = T12Cube ∧ D12 = D12Mat ∧
      (∃ P : Matrix (Fin 12) (Fin 12) ℂ, IsUnit P.det ∧
        (toeplitzG 12 2 4) ^ 3 = P⁻¹ * (D12.map (algebraMap ℤ ℂ)) * P) ∧
      ex3Blocks12 0 = reducedBMatrix 6 1 2 ∧ ex3Blocks12 1 = reducedBMatrix 6 1 2 ∧
      ex3Blocks12 2 = (reducedBMatrix 6 1 2)ᵀ ∧ ex3Blocks12 3 = (reducedBMatrix 6 1 2)ᵀ ∧
      S * B6 * S⁻¹ = ex3Blocks12 4 ∧ S * B6 * S⁻¹ = ex3Blocks12 5 ∧
      (∀ k : Fin 6, (ex3Blocks12 k).charpoly = (reducedBMatrix 6 1 2).charpoly) := by
  intro T12Cube D12Mat D12 S e6 B6
  have hT12 : (toeplitzGInt 12 2 4) ^ 3 = T12Cube :=
    toeplitz_cube_eq_of_list 12 2 4 _ (by decide) (by decide)
  have hD12 : D12 = D12Mat := mat_eq_fin (by decide)
  have hReidx : Matrix.reindex perm12.symm perm12.symm ((toeplitzGInt 12 2 4) ^ 3) = D12 := by
    rw [hT12, hD12]; exact mat_eq_fin (by decide)
  have hSim := toeplitz_cube_sim_of_reindex perm12 D12 hReidx
  have hB0 : ex3Blocks12 0 = reducedBMatrix 6 1 2 := by
    rw [reducedBMatrix_6_1_2, ex3Blocks12_apply]
  have hB1 : ex3Blocks12 1 = reducedBMatrix 6 1 2 := by
    rw [reducedBMatrix_6_1_2, ex3Blocks12_apply]
  have hB2 : ex3Blocks12 2 = (reducedBMatrix 6 1 2)ᵀ := by
    rw [reducedBMatrix_6_1_2]; exact mat_eq_fin (by decide)
  have hB3 : ex3Blocks12 3 = (reducedBMatrix 6 1 2)ᵀ := by
    rw [reducedBMatrix_6_1_2]; exact mat_eq_fin (by decide)
  have hSim4 : S * B6 * S⁻¹ = ex3Blocks12 4 := by
    have hB6eq : B6 = !![1, 2; 1, 3] := by
      dsimp only [B6]; rw [reducedBMatrix_6_1_2]; exact mat_eq_fin (by decide)
    dsimp only [S]
    rw [hB6eq, Matrix.inv_eq_right_inv ex3Blocks12_sim4_priv.2, ex3Blocks12_sim4_priv.1,
      ex3Blocks12_apply]
  have hSim5 : S * B6 * S⁻¹ = ex3Blocks12 5 := by simpa [ex3Blocks12_apply] using hSim4
  have hCp : ∀ k : Fin 6, (ex3Blocks12 k).charpoly = (reducedBMatrix 6 1 2).charpoly := by
    intro k; obtain ⟨hb6, _, _, _⟩ := example3_reduced_charpolys; rw [hb6]
    fin_cases k <;> first
      | exact ex3Blocks12_charpoly_eq _ [[1, 2], [1, 3]] (mat_eq_fin (by decide)) (by decide)
      | exact ex3Blocks12_charpoly_eq _ [[1, 1], [2, 3]] (mat_eq_fin (by decide)) (by decide)
      | exact ex3Blocks12_charpoly_eq _ [[2, 1], [3, 2]] (mat_eq_fin (by decide)) (by decide)
  exact ⟨hT12, hD12, hSim, hB0, hB1, hB2, hB3, hSim4, hSim5, hCp⟩

private def perm13 : Equiv.Perm (Fin 13) :=
  permOfNatLists 13 [1, 7, 11, 5, 9, 3, 2, 8, 10, 4, 0, 6, 12]
    [10, 0, 6, 5, 9, 3, 11, 1, 7, 4, 8, 2, 12] (by decide) (by decide)

/-- Block dimensions `[2, 2, 2, 2, 2, 3]` for `T_{13}(g_{2,4})^3`. -/
@[expose] def ex3Block13Sizes (k : Fin 6) : ℕ := if k = 5 then 3 else 2

/-- Entrywise API for `ex3Block13Sizes`. -/
theorem ex3Block13Sizes_apply (k : Fin 6) :
    ex3Block13Sizes k = if k = 5 then 3 else 2 := rfl

/-- Five `2 × 2` blocks and one `3 × 3` block of `T_{13}(g_{2,4})^3` (`main.tex:717-730`). -/
def ex3Blocks13 : ∀ k : Fin 6, Matrix (Fin (ex3Block13Sizes k)) (Fin (ex3Block13Sizes k)) ℤ
  | 0 => !![1, 2; 1, 3]
  | 1 => !![1, 1; 2, 3]
  | 2 => !![2, 1; 3, 2]
  | 3 => !![2, 3; 1, 3]
  | 4 => !![2, 1; 3, 3]
  | 5 => !![1, 2, 1; 1, 3, 2; 0, 1, 1]

/-- Entrywise API for `ex3Blocks13`. -/
@[simp] theorem ex3Blocks13_apply (k : Fin 6) (i j : Fin (ex3Block13Sizes k)) :
    ex3Blocks13 k i j =
      match k, i, j with
      | 0, i, j => (!![1, 2; 1, 3] : Matrix (Fin 2) (Fin 2) ℤ) i j
      | 1, i, j => (!![1, 1; 2, 3] : Matrix (Fin 2) (Fin 2) ℤ) i j
      | 2, i, j => (!![2, 1; 3, 2] : Matrix (Fin 2) (Fin 2) ℤ) i j
      | 3, i, j => (!![2, 3; 1, 3] : Matrix (Fin 2) (Fin 2) ℤ) i j
      | 4, i, j => (!![2, 1; 3, 3] : Matrix (Fin 2) (Fin 2) ℤ) i j
      | 5, i, j => (!![1, 2, 1; 1, 3, 2; 0, 1, 1] : Matrix (Fin 3) (Fin 3) ℤ) i j := by
  fin_cases k <;> rfl

/-- Equivalence identifying `Σ k : Fin 6, Fin (ex3Block13Sizes k)` with `Fin 13`. -/
def ex3Block13Equiv : (Σ k : Fin 6, Fin (ex3Block13Sizes k)) ≃ Fin 13 where
  toFun p := ⟨2 * p.1.1 + p.2.1, by
    rcases p with ⟨k, i⟩
    have hi : i.1 < if k = 5 then 3 else 2 := i.isLt
    split_ifs at hi with hk
    · subst hk; dsimp only; omega
    · have hklt : k.1 < 5 :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) fun h ↦ hk (Fin.ext h)
      dsimp only; omega⟩
  invFun x :=
    if hx : x.1 < 10 then
      ⟨⟨x.1 / 2, by omega⟩, ⟨x.1 % 2, by
        have hk : (⟨x.1 / 2, by omega⟩ : Fin 6) ≠ 5 := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        dsimp [ex3Block13Sizes]; simp [hk]; omega⟩⟩
    else ⟨5, ⟨x.1 - 10, by dsimp [ex3Block13Sizes]; omega⟩⟩
  left_inv p := by rcases p with ⟨k, i⟩; fin_cases k <;> fin_cases i <;> rfl
  right_inv x := by fin_cases x <;> rfl

private lemma ex3Block13Equiv_apply_priv (p : Σ k : Fin 6, Fin (ex3Block13Sizes k)) :
    (ex3Block13Equiv p).1 = 2 * p.1.1 + p.2.1 := by
  dsimp only [ex3Block13Equiv]; rfl

/-- Entrywise API for `ex3Block13Equiv`. -/
@[simp] theorem ex3Block13Equiv_apply (p : Σ k : Fin 6, Fin (ex3Block13Sizes k)) :
    (ex3Block13Equiv p).1 = 2 * p.1.1 + p.2.1 :=
  ex3Block13Equiv_apply_priv p

/-- Explicit `13 × 13` cube `T_{13}(g_{2,4})^3`, similarity `P⁻¹ D P` over `ℂ`,
`Matrix.reindex` block-diagonal decomposition into five `2 × 2` blocks and one `3 × 3` block,
and characteristic polynomial `X · q_2^{7,1,2}` of the `3 × 3` block (`main.tex:697-732, 734`). -/
theorem example3_T13_cube_block_decomp :
    let T13Cube := listToMatrix 13
      [[1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1], [0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0],
       [0, 0, 2, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0], [0, 0, 0, 2, 0, 0, 0, 0, 0, 3, 0, 0, 0],
       [0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0], [0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 2, 0],
       [1, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 2], [0, 1, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0],
       [0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0],
       [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0],
       [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1]]
    let D13Mat := listToMatrix 13
      [[1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
       [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0],
       [0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 3, 2, 0, 0, 0, 0, 0, 0, 0],
       [0, 0, 0, 0, 0, 0, 2, 3, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0],
       [0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0],
       [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 2],
       [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1]]
    let D13 := Matrix.reindex ex3Block13Equiv ex3Block13Equiv (Matrix.blockDiagonal' ex3Blocks13)
    let S : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 1]
    let e6 : Fin (nSigma 6 1 2) ≃ Fin 2 := finCongr (rfl : nSigma 6 1 2 = 2)
    let B6 : Matrix (Fin 2) (Fin 2) ℤ := (reducedBMatrix 6 1 2).reindex e6 e6
    (toeplitzGInt 13 2 4) ^ 3 = T13Cube ∧ D13 = D13Mat ∧
      (∃ P : Matrix (Fin 13) (Fin 13) ℂ, IsUnit P.det ∧
        (toeplitzG 13 2 4) ^ 3 = P⁻¹ * (D13.map (algebraMap ℤ ℂ)) * P) ∧
      ex3Blocks13 0 = reducedBMatrix 6 1 2 ∧
      ex3Blocks13 1 = (reducedBMatrix 6 1 2)ᵀ ∧
      S * B6 * S⁻¹ = ex3Blocks13 2 ∧
      (ex3Blocks13 2).charpoly = (reducedBMatrix 6 1 2).charpoly ∧
      ex3Blocks13 3 = reducedBMatrix 7 1 2 ∧
      ex3Blocks13 4 = (reducedBMatrix 7 1 2)ᵀ ∧
      (ex3Blocks13 5).charpoly = Polynomial.X * (reducedBMatrix 7 1 2).charpoly := by
  intro T13Cube D13Mat D13 S e6 B6
  have hT13 : (toeplitzGInt 13 2 4) ^ 3 = T13Cube :=
    toeplitz_cube_eq_of_list 13 2 4 _ (by decide) (by decide)
  have hD13 : D13 = D13Mat := mat_eq_fin (by decide)
  have hReidx : Matrix.reindex perm13.symm perm13.symm ((toeplitzGInt 13 2 4) ^ 3) = D13 := by
    rw [hT13, hD13]; exact mat_eq_fin (by decide)
  have hSim := toeplitz_cube_sim_of_reindex perm13 D13 hReidx
  have hB0 : ex3Blocks13 0 = reducedBMatrix 6 1 2 := by
    rw [reducedBMatrix_6_1_2]; ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hB1 : ex3Blocks13 1 = (reducedBMatrix 6 1 2)ᵀ := by
    rw [reducedBMatrix_6_1_2]; ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hSim2 : S * B6 * S⁻¹ = ex3Blocks13 2 := by
    have hB6eq : B6 = !![1, 2; 1, 3] := by
      dsimp only [B6]; rw [reducedBMatrix_6_1_2]; exact mat_eq_fin (by decide)
    dsimp only [S]
    rw [hB6eq, Matrix.inv_eq_right_inv ex3Blocks12_sim4_priv.2, ex3Blocks12_sim4_priv.1]
    exact mat_eq_fin (by decide)
  have hB3 : ex3Blocks13 3 = reducedBMatrix 7 1 2 := by
    rw [reducedBMatrix_7_1_2]; ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hB4 : ex3Blocks13 4 = (reducedBMatrix 7 1 2)ᵀ := by
    rw [reducedBMatrix_7_1_2]; ext i j; fin_cases i <;> fin_cases j <;> rfl
  obtain ⟨hb6, hb7, _, _⟩ := example3_reduced_charpolys
  have hCp2 : (ex3Blocks13 2).charpoly = (reducedBMatrix 6 1 2).charpoly := by
    rw [hb6]
    exact ex3Blocks12_charpoly_eq _ [[2, 1], [3, 2]] (mat_eq_fin (by decide)) (by decide)
  have hCp5 : (ex3Blocks13 5).charpoly = Polynomial.X * (reducedBMatrix 7 1 2).charpoly := by
    rw [hb7, charpoly_eq_intPolyOfList_of_newton _ [[1, 2, 1], [1, 3, 2], [0, 1, 1]]
      [0, 3, -5, 1] (mat_eq_fin (by decide)) (by decide)]
    simp only [intPolyOfList_cons, intPolyOfList_nil, map_neg, map_ofNat, map_one, map_zero]; ring
  exact ⟨hT13, hD13, hSim, hB0, hB1, hSim2, hCp2, hB3, hB4, hCp5⟩

end BlockDecompositions

end Papers.arxiv_2305_15107
