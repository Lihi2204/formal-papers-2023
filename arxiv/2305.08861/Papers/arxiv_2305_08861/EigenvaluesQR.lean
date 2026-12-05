module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laureano González-Vega, J. Rafael Sendra,
   Juana Sendra, "Eigenvalues of Real Matrices with Prescribed Principal Minors Sign and
   Descartes Law of Signs", arXiv:2305.08861 (v1), https://arxiv.org/abs/2305.08861v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_08861.CharPoly
public import Papers.arxiv_2305_08861.Descartes
public import Papers.arxiv_2305_08861.MatrixClasses

/-!
# Real Eigenvalue Counts for `QR`- and `PN`-Type Matrices

This module formalizes Theorem `\label{DescartesQR}` (items (1)–(6)) and Corollary
`\label{DescartesPN}` (items (1)–(6)) from Section 2 of González-Vega,
Sendra, and Sendra (`arXiv:2305.08861v1`), counting positive, negative, and nonpositive real
eigenvalues (with algebraic multiplicity) for real `QR`-, weak `QR`-, `(QR)₀`-, almost `QR`-,
`PN`-, weak `PN`-, `(PN)₀`-, and almost `PN`-matrices and their symmetric counterparts.

## Main declarations

- `Papers.arxiv_2305_08861.descartesQR_one`–`Papers.arxiv_2305_08861.descartesQR_six`:
  Theorem `\label{DescartesQR}` (1)–(6).
- `Papers.arxiv_2305_08861.descartesPN_one`–`Papers.arxiv_2305_08861.descartesPN_six`:
  Corollary `\label{DescartesPN}` (1)–(6).

## Source correspondence

- `main.tex`, Section 2:
  - Theorem `\label{DescartesQR}` (lines 333–343): `descartesQR_one` through `descartesQR_six`.
  - Corollary `\label{DescartesPN}` (lines 374–383): `descartesPN_one` through `descartesPN_six`.

## Source notes

None.
-/

namespace Papers.arxiv_2305_08861

open Matrix Polynomial SignType

public section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Theorem `\label{DescartesQR}` (1)**: if `A` is a `QR`-matrix or weak `QR`-matrix (`n ≥ 1`),
then `A` has exactly one positive real eigenvalue. -/
theorem descartesQR_one [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : IsQRMatrix A ∨ IsWeakQRMatrix A) :
    posEigenvalueCount A = 1 := by
  set n : ℕ := Fintype.card ι
  have hn1 : 1 ≤ n := Fintype.card_pos
  have hdet_pos : 0 < (-1 : ℝ) ^ (n - 1) * A.det := by
    rcases hA with hQR | hWQR
    · rw [isQRMatrix_iff] at hQR
      have h := hQR n hn1 (le_refl n)
      rwa [Matrix.principalMinorSum_card] at h
    · rw [isWeakQRMatrix_iff] at hWQR
      exact hWQR.2.1
  have hnonneg : ∀ k : ℕ, 1 ≤ k → k < n → 0 ≤ (-1 : ℝ) ^ (k - 1) * A.principalMinorSum k := by
    rcases hA with hQR | hWQR
    · rw [isQRMatrix_iff] at hQR
      exact fun k hk1 hlt ↦ le_of_lt (hQR k hk1 (le_of_lt hlt))
    · rw [isWeakQRMatrix_iff] at hWQR
      exact hWQR.2.2
  have hvar : polySignVariations (charPoly A) = 1 := by
    rw [polySignVariations_charPoly_eq]
    have hlist :
        (List.ofFn fun k : Fin n ↦
          (-1 : SignType) ^ (k.val + 1) * SignType.sign (A.principalMinorSum (k.val + 1))) =
            (List.ofFn fun k : Fin (n - 1) ↦
              (-1 : SignType) ^ (k.val + 1) * SignType.sign (A.principalMinorSum (k.val + 1))) ++
              [-1] := by
      refine list_ofFn_eq_append_singleton hn1 _ (-1) ?_
      have hidx : (n - 1) + 1 = n := by omega
      have hsum : A.principalMinorSum ((n - 1) + 1) = A.det := by
        rw [hidx, Matrix.principalMinorSum_card]
      rw [hsum]
      exact sign_neg_one_pow_succ_mul_of_pos hdet_pos
    rw [hlist]
    have h1 : (1 : SignType) ≠ 0 := by decide
    have hres := signVariations_cons_append_singleton_opp h1
      (l := List.ofFn fun k : Fin (n - 1) ↦
        (-1 : SignType) ^ (k.val + 1) * SignType.sign (A.principalMinorSum (k.val + 1)))
      (fun x hx ↦ by
        rw [List.mem_ofFn] at hx
        obtain ⟨k, rfl⟩ := hx
        have hklt := k.isLt
        have hle := hnonneg (k.val + 1) (by omega) (by omega)
        simpa using sign_neg_one_pow_succ_mul_of_nonneg hle)
    simpa using hres
  exact descartes_pos_eq_one_of_var_eq_one hvar

/-- **Theorem `\label{DescartesQR}` (2)**: if `A` is a `(QR)₀`-matrix, then `A` has at most one
positive real eigenvalue. -/
theorem descartesQR_two {A : Matrix ι ι ℝ} (hA : IsQR0Matrix A) :
    posEigenvalueCount A ≤ 1 := by
  rw [isQR0Matrix_iff] at hA
  have hvar : polySignVariations (charPoly A) ≤ 1 := by
    rw [polySignVariations_charPoly_eq]
    have h1 : (1 : SignType) ≠ 0 := by decide
    refine signVariations_cons_suffix_opp_or_zero_le_one h1 fun x hx ↦ ?_
    rw [List.mem_ofFn] at hx
    obtain ⟨k, rfl⟩ := hx
    have hle := hA (k.val + 1) (by omega) (by omega)
    simpa using sign_neg_one_pow_succ_mul_of_nonneg hle
  exact descartes_pos_le_one_of_var_le_one hvar

/-- **Theorem `\label{DescartesQR}` (3)**: if `A` is an almost `QR`-matrix, then `A` has either
`0` or `2` positive real eigenvalues. -/
theorem descartesQR_three {A : Matrix ι ι ℝ} (hA : IsAlmostQRMatrix A) :
    posEigenvalueCount A = 0 ∨ posEigenvalueCount A = 2 := by
  rcases isEmpty_or_nonempty ι with hemp | _
  · left
    have hcp : charPoly A = 1 := by
      rw [charPoly_def]
      exact Polynomial.eq_one_of_monic_natDegree_zero A.charpoly_monic
        (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_eq_zero_iff.mpr hemp])
    simp [posEigenvalueCount_def, hcp]
  · rw [isAlmostQRMatrix_iff] at hA
    set n : ℕ := Fintype.card ι
    have hn1 : 1 ≤ n := Fintype.card_pos
    rcases eq_or_lt_of_le hn1 with hn_eq1 | hn_gt1
    · have hcard1 : Fintype.card ι = 1 := hn_eq1.symm
      have hvar : polySignVariations (charPoly A) = 0 := by
        rw [polySignVariations_charPoly_eq]
        have h1 : (1 : SignType) ≠ 0 := by decide
        refine signVariations_cons_suffix_same_or_zero h1 fun x hx ↦ ?_
        rw [List.mem_ofFn] at hx
        obtain ⟨k, rfl⟩ := hx
        have hk0 : k.val = 0 := by omega
        have hsum : A.principalMinorSum (k.val + 1) = A.det := by
          rw [hk0, zero_add, ← hcard1]
          exact Matrix.principalMinorSum_card A
        have hdet0 := hA.1
        rw [← hn_eq1] at hdet0
        left
        rw [hsum, hk0, zero_add]
        exact sign_neg_one_pow_mul_of_pos hdet0
      left
      exact descartes_pos_eq_zero_of_var_eq_zero hvar
    · have hvar : polySignVariations (charPoly A) = 2 := by
        rw [polySignVariations_charPoly_eq]
        have hlist :
            (List.ofFn fun k : Fin n ↦
              (-1 : SignType) ^ (k.val + 1) * SignType.sign (A.principalMinorSum (k.val + 1))) =
                List.replicate (n - 1) (-1) ++ [1] := by
          refine list_ofFn_eq_replicate_append_singleton hn1 _ (-1) 1 (fun k ↦ ?_) ?_
          · have hpos : 0 < (-1 : ℝ) ^ k.val * A.principalMinorSum (k.val + 1) :=
              hA.2 (k.val + 1) (by omega) (by omega)
            exact sign_neg_one_pow_succ_mul_of_pos hpos
          · have hidx : (n - 1) + 1 = n := by omega
            have hsum : A.principalMinorSum ((n - 1) + 1) = A.det := by
              rw [hidx, Matrix.principalMinorSum_card]
            rw [hsum, hidx]
            exact sign_neg_one_pow_mul_of_pos hA.1
        rw [hlist]
        have h1 : (1 : SignType) ≠ 0 := by decide
        exact signVariations_cons_replicate_opp_append_singleton h1 (by omega : 1 ≤ n - 1)
      exact descartes_pos_eq_zero_or_two_of_var_eq_two A.charpoly_monic.ne_zero hvar

/-- **Theorem `\label{DescartesQR}` (4)**: if `A` is a symmetric `QR`-matrix or weak `QR`-matrix
(`n ≥ 1`), then `A` has `n - 1` negative real eigenvalues and `1` positive real eigenvalue. -/
theorem descartesQR_four [Nonempty ι] {A : Matrix ι ι ℝ} (hSymm : A.IsSymm)
    (hA : IsQRMatrix A ∨ IsWeakQRMatrix A) :
    negEigenvalueCount A = Fintype.card ι - 1 ∧ posEigenvalueCount A = 1 := by
  have hpos : posEigenvalueCount A = 1 := descartesQR_one hA
  have hdet : A.det ≠ 0 := by
    have hdet_pos : 0 < (-1 : ℝ) ^ (Fintype.card ι - 1) * A.det := by
      rcases hA with hQR | hWQR
      · rw [isQRMatrix_iff] at hQR
        have hn1 : 1 ≤ Fintype.card ι := Fintype.card_pos
        have h := hQR (Fintype.card ι) hn1 (le_refl _)
        rw [Matrix.principalMinorSum_card] at h
        exact h
      · rw [isWeakQRMatrix_iff] at hWQR
        exact hWQR.2.1
    exact right_ne_zero_of_mul (ne_of_gt hdet_pos)
  have hsum := pos_add_neg_eq_card_of_isSymm_of_det_ne_zero hSymm hdet
  exact ⟨by omega, hpos⟩

/-- **Theorem `\label{DescartesQR}` (5)**: if `A` is a symmetric `(QR)₀`-matrix, then `A` has
either `n` nonpositive real eigenvalues or `n - 1` nonpositive real eigenvalues and `1` positive
real eigenvalue. -/
theorem descartesQR_five {A : Matrix ι ι ℝ} (hSymm : A.IsSymm) (hA : IsQR0Matrix A) :
    nonposEigenvalueCount A = Fintype.card ι ∨
      (nonposEigenvalueCount A = Fintype.card ι - 1 ∧ posEigenvalueCount A = 1) := by
  have hpos_le : posEigenvalueCount A ≤ 1 := descartesQR_two hA
  have hsum := nonpos_add_pos_eq_card_of_isSymm hSymm
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hpos_le with h0 | h1
  · left; omega
  · right; exact ⟨by omega, h1⟩

/-- **Theorem `\label{DescartesQR}` (6)**: if `A` is a symmetric almost `QR`-matrix, then `A` has
either `n` negative real eigenvalues or `n - 2` negative real eigenvalues and `2` positive real
eigenvalues. -/
theorem descartesQR_six {A : Matrix ι ι ℝ} (hSymm : A.IsSymm)
    (hA : IsAlmostQRMatrix A) :
    negEigenvalueCount A = Fintype.card ι ∨
      (negEigenvalueCount A = Fintype.card ι - 2 ∧ posEigenvalueCount A = 2) := by
  rcases isEmpty_or_nonempty ι with hemp | _
  · left
    have hcp : charPoly A = 1 := by
      rw [charPoly_def]
      exact Polynomial.eq_one_of_monic_natDegree_zero A.charpoly_monic
        (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_eq_zero_iff.mpr hemp])
    simp [negEigenvalueCount_def, hcp]
  · have hpos := descartesQR_three hA
    rw [isAlmostQRMatrix_iff] at hA
    have hdet : A.det ≠ 0 := right_ne_zero_of_mul (ne_of_gt hA.1)
    have hsum := pos_add_neg_eq_card_of_isSymm_of_det_ne_zero hSymm hdet
    rcases hpos with h0 | h2
    · left; omega
    · right; exact ⟨by omega, h2⟩

/-- **Corollary `\label{DescartesPN}` (1)**: if `A` is a `PN`-matrix or weak `PN`-matrix
(`n ≥ 1`), then `A` has exactly one positive real eigenvalue. -/
theorem descartesPN_one [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : IsPNMatrix A ∨ IsWeakPNMatrix A) :
    posEigenvalueCount A = 1 :=
  descartesQR_one (hA.imp IsPNMatrix.isQRMatrix IsWeakPNMatrix.isWeakQRMatrix)

/-- **Corollary `\label{DescartesPN}` (2)**: if `A` is a `(PN)₀`-matrix, then `A` has at most one
positive real eigenvalue. -/
theorem descartesPN_two {A : Matrix ι ι ℝ} (hA : IsPN0Matrix A) :
    posEigenvalueCount A ≤ 1 :=
  descartesQR_two hA.isQR0Matrix

/-- **Corollary `\label{DescartesPN}` (3)**: if `A` is an almost `PN`-matrix, then `A` has either
`0` or `2` positive real eigenvalues. -/
theorem descartesPN_three {A : Matrix ι ι ℝ} (hA : IsAlmostPNMatrix A) :
    posEigenvalueCount A = 0 ∨ posEigenvalueCount A = 2 :=
  descartesQR_three hA.isAlmostQRMatrix

/-- **Corollary `\label{DescartesPN}` (4)**: if `A` is a symmetric `PN`-matrix or weak
`PN`-matrix (`n ≥ 1`), then `A` has `n - 1` negative real eigenvalues and `1` positive real
eigenvalue. -/
theorem descartesPN_four [Nonempty ι] {A : Matrix ι ι ℝ} (hSymm : A.IsSymm)
    (hA : IsPNMatrix A ∨ IsWeakPNMatrix A) :
    negEigenvalueCount A = Fintype.card ι - 1 ∧ posEigenvalueCount A = 1 :=
  descartesQR_four hSymm (hA.imp IsPNMatrix.isQRMatrix IsWeakPNMatrix.isWeakQRMatrix)

/-- **Corollary `\label{DescartesPN}` (5)**: if `A` is a symmetric `(PN)₀`-matrix, then `A` has
either `n` nonpositive real eigenvalues or `n - 1` nonpositive real eigenvalues and `1` positive
real eigenvalue. -/
theorem descartesPN_five {A : Matrix ι ι ℝ} (hSymm : A.IsSymm) (hA : IsPN0Matrix A) :
    nonposEigenvalueCount A = Fintype.card ι ∨
      (nonposEigenvalueCount A = Fintype.card ι - 1 ∧ posEigenvalueCount A = 1) :=
  descartesQR_five hSymm hA.isQR0Matrix

/-- **Corollary `\label{DescartesPN}` (6)**: if `A` is a symmetric almost `PN`-matrix, then `A`
has either `n` negative real eigenvalues or `n - 2` negative real eigenvalues and `2` positive
real eigenvalues. -/
theorem descartesPN_six {A : Matrix ι ι ℝ} (hSymm : A.IsSymm)
    (hA : IsAlmostPNMatrix A) :
    negEigenvalueCount A = Fintype.card ι ∨
      (negEigenvalueCount A = Fintype.card ι - 2 ∧ posEigenvalueCount A = 2) :=
  descartesQR_six hSymm hA.isAlmostQRMatrix

end

end Papers.arxiv_2305_08861
