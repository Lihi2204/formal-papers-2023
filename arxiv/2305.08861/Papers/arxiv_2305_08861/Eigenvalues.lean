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
# Real Eigenvalue Counts for `Q`-, `P`-, `R`-, and `N`-Type Matrices

Formalization of Theorem `\label{DescartesQ}`, Corollary `\label{DescartesP}`,
Theorem `\label{DescartesR}`, and Corollary `\label{DescartesN}` from Section 2
(`\label{sec:bohemian}`, lines 229–332) of González-Vega, Sendra, and Sendra
(`arXiv:2305.08861v1`), counting negative, positive, and nonnegative real eigenvalues for
general and symmetric `Q`-, weak `Q`-, `Q₀`-, almost `Q`-, `P`-, weak `P`-, `P₀`-, almost `P`-,
`R`-, weak `R`-, `R₀`-, almost `R`-, `N`-, weak `N`-, `N₀`-, and almost `N`-matrices.

## Main declarations

- `Papers.arxiv_2305_08861.descartesQ_one`–`descartesQ_five`: Theorem `\label{DescartesQ}`.
- `Papers.arxiv_2305_08861.descartesP_one`–`descartesP_five`: Corollary `\label{DescartesP}`.
- `Papers.arxiv_2305_08861.descartesR_one`–`descartesR_six`: Theorem `\label{DescartesR}`.
- `Papers.arxiv_2305_08861.descartesN_one`–`descartesN_six`: Corollary `\label{DescartesN}`.

## Source notes

None.
-/

namespace Papers.arxiv_2305_08861

open Matrix Polynomial SignType

public section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Theorem `\label{DescartesQ}` (1)**: if `A` is a `Q`-matrix, weak `Q`-matrix, or `Q₀`-matrix,
then `A` has no negative real eigenvalues. -/
theorem descartesQ_one {A : Matrix ι ι ℝ}
    (hA : IsQMatrix A ∨ IsWeakQMatrix A ∨ IsQ0Matrix A) :
    negEigenvalueCount A = 0 := by
  have hnonneg : ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι → 0 ≤ A.principalMinorSum k := by
    rcases hA with hQ | hWQ | hQ0
    · rw [isQMatrix_iff] at hQ
      exact fun k hk1 hkn ↦ le_of_lt (hQ k hk1 hkn)
    · rw [isWeakQMatrix_iff] at hWQ
      intro k hk1 hkn
      rcases lt_or_eq_of_le hkn with hlt | rfl
      · exact hWQ.2 k hk1 hlt
      · rw [Matrix.principalMinorSum_card]
        exact le_of_lt hWQ.1
    · rw [isQ0Matrix_iff] at hQ0
      exact hQ0
  have hvar : polySignVariations ((charPoly A).comp (-X)) = 0 := by
    rw [polySignVariations_charPoly_comp_neg_X_eq]
    refine signVariations_cons_suffix_same_or_zero
      (neg_one_pow_signType_ne_zero (Fintype.card ι)) fun x hx ↦ ?_
    rw [List.mem_ofFn] at hx
    obtain ⟨k, rfl⟩ := hx
    have hk_nonneg := hnonneg (k.val + 1) (by omega) (by omega)
    rcases eq_or_lt_of_le hk_nonneg with heq | hpos
    · right
      simp [← heq]
    · left
      simp [sign_pos hpos]
  exact descartes_neg_eq_zero_of_var_neg_eq_zero hvar

/-- **Theorem `\label{DescartesQ}` (2)**: if `A` is an almost `Q`-matrix (`n ≥ 1`), then `A` has
exactly one negative real eigenvalue (counted with algebraic multiplicity). -/
theorem descartesQ_two {A : Matrix ι ι ℝ} (hA : IsAlmostQMatrix A) :
    negEigenvalueCount A = 1 := by
  rw [isAlmostQMatrix_iff] at hA
  have : Nonempty ι := by
    rcases isEmpty_or_nonempty ι with hemp | hne
    · have hdet1 : A.det = 1 :=
        Matrix.det_eq_one_of_card_eq_zero (Fintype.card_eq_zero_iff.mpr hemp)
      exact absurd hdet1 (ne_of_lt (lt_trans hA.1 zero_lt_one))
    · exact hne
  set n : ℕ := Fintype.card ι
  have hn1 : 1 ≤ n := Fintype.card_pos
  set s : SignType := (-1 : SignType) ^ n
  have hs : s ≠ 0 := neg_one_pow_signType_ne_zero n
  have hvar : polySignVariations ((charPoly A).comp (-X)) = 1 := by
    rw [polySignVariations_charPoly_comp_neg_X_eq]
    have hlist :
        (List.ofFn fun k : Fin n ↦ s * SignType.sign (A.principalMinorSum (k.val + 1))) =
          List.replicate (n - 1) s ++ [-s] := by
      refine list_ofFn_eq_replicate_append_singleton hn1 _ s (-s) (fun k ↦ ?_) ?_
      · have hpos : 0 < A.principalMinorSum (k.val + 1) := hA.2 (k.val + 1) (by omega) (by omega)
        simp [sign_pos hpos]
      · have hidx : (n - 1) + 1 = n := by omega
        have hsum : A.principalMinorSum ((n - 1) + 1) = A.det := by
          rw [hidx, Matrix.principalMinorSum_card]
        rw [hsum, sign_neg hA.1]
        exact neg_one_pow_signType_mul_neg_one n
    rw [hlist]
    exact signVariations_cons_replicate_same_append_opp hs (n - 1)
  exact descartes_neg_eq_one_of_var_neg_eq_one hvar

/-- **Theorem `\label{DescartesQ}` (3)**: if `A` is a symmetric `Q`-matrix or weak `Q`-matrix,
then `A` has `n` positive real eigenvalues (counted with algebraic multiplicity). -/
theorem descartesQ_three {A : Matrix ι ι ℝ} (hSymm : A.IsSymm)
    (hA : IsQMatrix A ∨ IsWeakQMatrix A) :
    posEigenvalueCount A = Fintype.card ι := by
  have hneg : negEigenvalueCount A = 0 :=
    descartesQ_one (hA.imp_right Or.inl)
  have hdet : A.det ≠ 0 := by
    rcases hA with hQ | hWQ
    · rw [isQMatrix_iff] at hQ
      rcases isEmpty_or_nonempty ι with hemp | hne
      · simp [Matrix.det_eq_one_of_card_eq_zero (Fintype.card_eq_zero_iff.mpr hemp)]
      · have hn1 : 1 ≤ Fintype.card ι := Fintype.card_pos
        have hpos := hQ (Fintype.card ι) hn1 (le_refl _)
        rw [Matrix.principalMinorSum_card] at hpos
        exact ne_of_gt hpos
    · rw [isWeakQMatrix_iff] at hWQ
      exact ne_of_gt hWQ.1
  have hsum := pos_add_neg_eq_card_of_isSymm_of_det_ne_zero hSymm hdet
  omega

/-- **Theorem `\label{DescartesQ}` (4)**: if `A` is a symmetric `Q₀`-matrix, then `A` has `n`
nonnegative real eigenvalues (counted with algebraic multiplicity). -/
theorem descartesQ_four {A : Matrix ι ι ℝ} (hSymm : A.IsSymm) (hA : IsQ0Matrix A) :
    nonnegEigenvalueCount A = Fintype.card ι := by
  have hneg : negEigenvalueCount A = 0 := descartesQ_one (Or.inr (Or.inr hA))
  have hsum := nonneg_add_neg_eq_card_of_isSymm hSymm
  omega

/-- **Theorem `\label{DescartesQ}` (5)**: if `A` is a symmetric almost `Q`-matrix (`n ≥ 1`), then
`A` has `1` negative real eigenvalue and `n - 1` positive real eigenvalues. -/
theorem descartesQ_five {A : Matrix ι ι ℝ} (hSymm : A.IsSymm)
    (hA : IsAlmostQMatrix A) :
    negEigenvalueCount A = 1 ∧ posEigenvalueCount A = Fintype.card ι - 1 := by
  have hneg : negEigenvalueCount A = 1 := descartesQ_two hA
  rw [isAlmostQMatrix_iff] at hA
  have hdet : A.det ≠ 0 := ne_of_lt hA.1
  have hsum := pos_add_neg_eq_card_of_isSymm_of_det_ne_zero hSymm hdet
  exact ⟨hneg, by omega⟩

/-- **Corollary `\label{DescartesP}` (1)**: if `A` is a `P`-matrix, weak `P`-matrix, or
`P₀`-matrix, then `A` has no negative real eigenvalues. -/
theorem descartesP_one {A : Matrix ι ι ℝ}
    (hA : IsPMatrix A ∨ IsWeakPMatrix A ∨ IsP0Matrix A) :
    negEigenvalueCount A = 0 :=
  descartesQ_one
    (hA.imp IsPMatrix.isQMatrix (Or.imp IsWeakPMatrix.isWeakQMatrix IsP0Matrix.isQ0Matrix))

/-- **Corollary `\label{DescartesP}` (2)**: if `A` is an almost `P`-matrix (`n ≥ 1`), then `A`
has exactly one negative real eigenvalue. -/
theorem descartesP_two {A : Matrix ι ι ℝ} (hA : IsAlmostPMatrix A) :
    negEigenvalueCount A = 1 :=
  descartesQ_two hA.isAlmostQMatrix

/-- **Corollary `\label{DescartesP}` (3)**: if `A` is a symmetric `P`-matrix or weak `P`-matrix,
then `A` has `n` positive real eigenvalues. -/
theorem descartesP_three {A : Matrix ι ι ℝ} (hSymm : A.IsSymm)
    (hA : IsPMatrix A ∨ IsWeakPMatrix A) :
    posEigenvalueCount A = Fintype.card ι :=
  descartesQ_three hSymm (hA.imp IsPMatrix.isQMatrix IsWeakPMatrix.isWeakQMatrix)

/-- **Corollary `\label{DescartesP}` (4)**: if `A` is a symmetric `P₀`-matrix, then `A` has `n`
nonnegative real eigenvalues. -/
theorem descartesP_four {A : Matrix ι ι ℝ} (hSymm : A.IsSymm) (hA : IsP0Matrix A) :
    nonnegEigenvalueCount A = Fintype.card ι :=
  descartesQ_four hSymm hA.isQ0Matrix

/-- **Corollary `\label{DescartesP}` (5)**: if `A` is a symmetric almost `P`-matrix (`n ≥ 1`),
then `A` has `1` negative real eigenvalue and `n - 1` positive real eigenvalues. -/
theorem descartesP_five {A : Matrix ι ι ℝ} (hSymm : A.IsSymm)
    (hA : IsAlmostPMatrix A) :
    negEigenvalueCount A = 1 ∧ posEigenvalueCount A = Fintype.card ι - 1 :=
  descartesQ_five hSymm hA.isAlmostQMatrix

/-- **Theorem `\label{DescartesR}` (1)**: if `A` is an `R`-matrix or weak `R`-matrix (`n ≥ 1`),
then `A` has exactly one negative real eigenvalue. -/
theorem descartesR_one [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : IsRMatrix A ∨ IsWeakRMatrix A) :
    negEigenvalueCount A = 1 := by
  set n : ℕ := Fintype.card ι
  have hn1 : 1 ≤ n := Fintype.card_pos
  set s : SignType := (-1 : SignType) ^ n
  have hs : s ≠ 0 := neg_one_pow_signType_ne_zero n
  have hdet_neg : A.det < 0 := by
    rcases hA with hR | hWR
    · rw [isRMatrix_iff] at hR
      have h := hR n hn1 (le_refl n)
      rwa [Matrix.principalMinorSum_card] at h
    · rw [isWeakRMatrix_iff] at hWR
      exact hWR.1
  have hnonpos : ∀ k : ℕ, 1 ≤ k → k < n → A.principalMinorSum k ≤ 0 := by
    rcases hA with hR | hWR
    · rw [isRMatrix_iff] at hR
      exact fun k hk1 hlt ↦ le_of_lt (hR k hk1 (le_of_lt hlt))
    · rw [isWeakRMatrix_iff] at hWR
      exact hWR.2
  have hvar : polySignVariations ((charPoly A).comp (-X)) = 1 := by
    rw [polySignVariations_charPoly_comp_neg_X_eq]
    have hlist :
        (List.ofFn fun k : Fin n ↦ s * SignType.sign (A.principalMinorSum (k.val + 1))) =
          (List.ofFn fun k : Fin (n - 1) ↦
            s * SignType.sign (A.principalMinorSum (k.val + 1))) ++ [-s] := by
      refine list_ofFn_eq_append_singleton hn1 _ (-s) ?_
      have hidx : (n - 1) + 1 = n := by omega
      have hsum : A.principalMinorSum ((n - 1) + 1) = A.det := by
        rw [hidx, Matrix.principalMinorSum_card]
      rw [hsum, sign_neg hdet_neg]
      exact neg_one_pow_signType_mul_neg_one n
    rw [hlist]
    refine signVariations_cons_append_singleton_opp hs fun x hx ↦ ?_
    rw [List.mem_ofFn] at hx
    obtain ⟨k, rfl⟩ := hx
    have hklt := k.isLt
    have hle := hnonpos (k.val + 1) (by omega) (by omega)
    rcases eq_or_lt_of_le hle with heq | hneg
    · right
      simp [← heq]
    · left
      rw [sign_neg hneg]
      exact neg_one_pow_signType_mul_neg_one n
  exact descartes_neg_eq_one_of_var_neg_eq_one hvar

/-- **Theorem `\label{DescartesR}` (2)**: if `A` is an `R₀`-matrix, then `A` has at most one
negative real eigenvalue. -/
theorem descartesR_two {A : Matrix ι ι ℝ} (hA : IsR0Matrix A) :
    negEigenvalueCount A ≤ 1 := by
  rw [isR0Matrix_iff] at hA
  set n : ℕ := Fintype.card ι
  set s : SignType := (-1 : SignType) ^ n
  have hs : s ≠ 0 := neg_one_pow_signType_ne_zero n
  have hvar : polySignVariations ((charPoly A).comp (-X)) ≤ 1 := by
    rw [polySignVariations_charPoly_comp_neg_X_eq]
    refine signVariations_cons_suffix_opp_or_zero_le_one hs fun x hx ↦ ?_
    rw [List.mem_ofFn] at hx
    obtain ⟨k, rfl⟩ := hx
    have hle := hA (k.val + 1) (by omega) (by omega)
    rcases eq_or_lt_of_le hle with heq | hneg
    · right
      simp [← heq]
    · left
      rw [sign_neg hneg]
      exact neg_one_pow_signType_mul_neg_one n
  exact descartes_neg_le_one_of_var_neg_le_one hvar

/-- **Theorem `\label{DescartesR}` (3)**: if `A` is an almost `R`-matrix (`n ≥ 1`), then `A` has
either `0` or `2` negative real eigenvalues. -/
theorem descartesR_three {A : Matrix ι ι ℝ} (hA : IsAlmostRMatrix A) :
    negEigenvalueCount A = 0 ∨ negEigenvalueCount A = 2 := by
  rcases isEmpty_or_nonempty ι with hemp | hne
  · have hcp : charPoly A = 1 :=
      Polynomial.eq_one_of_monic_natDegree_zero A.charpoly_monic
        (by rw [charPoly_def, Matrix.charpoly_natDegree_eq_dim, Fintype.card_eq_zero_iff.mpr hemp])
    left
    simp [negEigenvalueCount_def, hcp]
  · rw [isAlmostRMatrix_iff] at hA
    set n : ℕ := Fintype.card ι
    have hn1 : 1 ≤ n := @Fintype.card_pos ι _ hne
    set s : SignType := (-1 : SignType) ^ n
    have hs : s ≠ 0 := neg_one_pow_signType_ne_zero n
    rcases eq_or_lt_of_le hn1 with hn_eq1 | hn_gt1
    · have hcard1 : Fintype.card ι = 1 := hn_eq1.symm
      have hvar : polySignVariations ((charPoly A).comp (-X)) = 0 := by
        rw [polySignVariations_charPoly_comp_neg_X_eq]
        refine signVariations_cons_suffix_same_or_zero hs fun x hx ↦ ?_
        rw [List.mem_ofFn] at hx
        obtain ⟨k, rfl⟩ := hx
        have hk0 : k.val = 0 := by omega
        have hsum : A.principalMinorSum (k.val + 1) = A.det := by
          rw [hk0, zero_add, ← hcard1]
          exact Matrix.principalMinorSum_card A
        left
        rw [hsum, sign_pos hA.1, mul_one]
      left
      exact descartes_neg_eq_zero_of_var_neg_eq_zero hvar
    · have hvar : polySignVariations ((charPoly A).comp (-X)) = 2 := by
        rw [polySignVariations_charPoly_comp_neg_X_eq]
        have hlist :
            (List.ofFn fun k : Fin n ↦ s * SignType.sign (A.principalMinorSum (k.val + 1))) =
              List.replicate (n - 1) (-s) ++ [s] := by
          refine list_ofFn_eq_replicate_append_singleton hn1 _ (-s) s (fun k ↦ ?_) ?_
          · have hneg : A.principalMinorSum (k.val + 1) < 0 :=
              hA.2 (k.val + 1) (by omega) (by omega)
            rw [sign_neg hneg]
            exact neg_one_pow_signType_mul_neg_one n
          · have hidx : (n - 1) + 1 = n := by omega
            have hsum : A.principalMinorSum ((n - 1) + 1) = A.det := by
              rw [hidx, Matrix.principalMinorSum_card]
            rw [hsum, sign_pos hA.1, mul_one]
        rw [hlist]
        exact signVariations_cons_replicate_opp_append_singleton hs (by omega : 1 ≤ n - 1)
      exact descartes_neg_eq_zero_or_two_of_var_neg_eq_two A.charpoly_monic.ne_zero hvar

/-- **Theorem `\label{DescartesR}` (4)**: if `A` is a symmetric `R`-matrix or weak `R`-matrix
(`n ≥ 1`), then `A` has `n - 1` positive real eigenvalues and `1` negative real eigenvalue. -/
theorem descartesR_four [Nonempty ι] {A : Matrix ι ι ℝ} (hSymm : A.IsSymm)
    (hA : IsRMatrix A ∨ IsWeakRMatrix A) :
    posEigenvalueCount A = Fintype.card ι - 1 ∧ negEigenvalueCount A = 1 := by
  have hneg : negEigenvalueCount A = 1 := descartesR_one hA
  have hdet : A.det ≠ 0 := by
    rcases hA with hR | hWR
    · rw [isRMatrix_iff] at hR
      have hn1 : 1 ≤ Fintype.card ι := Fintype.card_pos
      have h := hR (Fintype.card ι) hn1 (le_refl _)
      rw [Matrix.principalMinorSum_card] at h
      exact ne_of_lt h
    · rw [isWeakRMatrix_iff] at hWR
      exact ne_of_lt hWR.1
  have hsum := pos_add_neg_eq_card_of_isSymm_of_det_ne_zero hSymm hdet
  exact ⟨by omega, hneg⟩

/-- **Theorem `\label{DescartesR}` (5)**: if `A` is a symmetric `R₀`-matrix, then `A` has either
`n` nonnegative real eigenvalues or `n - 1` nonnegative real eigenvalues and `1` negative real
eigenvalue. -/
theorem descartesR_five {A : Matrix ι ι ℝ} (hSymm : A.IsSymm) (hA : IsR0Matrix A) :
    nonnegEigenvalueCount A = Fintype.card ι ∨
      (nonnegEigenvalueCount A = Fintype.card ι - 1 ∧ negEigenvalueCount A = 1) := by
  have hneg_le : negEigenvalueCount A ≤ 1 := descartesR_two hA
  have hsum := nonneg_add_neg_eq_card_of_isSymm hSymm
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hneg_le with h0 | h1
  · left; omega
  · right; exact ⟨by omega, h1⟩

/-- **Theorem `\label{DescartesR}` (6)**: if `A` is a symmetric almost `R`-matrix (`n ≥ 1`), then
`A` has either `n` positive real eigenvalues or `n - 2` positive real eigenvalues and `2` negative
real eigenvalues. -/
theorem descartesR_six {A : Matrix ι ι ℝ} (hSymm : A.IsSymm)
    (hA : IsAlmostRMatrix A) :
    posEigenvalueCount A = Fintype.card ι ∨
      (posEigenvalueCount A = Fintype.card ι - 2 ∧ negEigenvalueCount A = 2) := by
  rcases isEmpty_or_nonempty ι with hemp | _
  · have hcp : charPoly A = 1 :=
      Polynomial.eq_one_of_monic_natDegree_zero A.charpoly_monic
        (by rw [charPoly_def, Matrix.charpoly_natDegree_eq_dim, Fintype.card_eq_zero_iff.mpr hemp])
    left
    simp [posEigenvalueCount_def, hcp]
  · have hneg := descartesR_three hA
    rw [isAlmostRMatrix_iff] at hA
    have hsum := pos_add_neg_eq_card_of_isSymm_of_det_ne_zero hSymm (ne_of_gt hA.1)
    rcases hneg with h0 | h2
    · left; omega
    · right; exact ⟨by omega, h2⟩

/-- **Corollary `\label{DescartesN}` (1)**: if `A` is an `N`-matrix or weak `N`-matrix (`n ≥ 1`),
then `A` has exactly one negative real eigenvalue. -/
theorem descartesN_one [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : IsNMatrix A ∨ IsWeakNMatrix A) :
    negEigenvalueCount A = 1 :=
  descartesR_one (hA.imp IsNMatrix.isRMatrix IsWeakNMatrix.isWeakRMatrix)

/-- **Corollary `\label{DescartesN}` (2)**: if `A` is an `N₀`-matrix, then `A` has at most one
negative real eigenvalue. -/
theorem descartesN_two {A : Matrix ι ι ℝ} (hA : IsN0Matrix A) :
    negEigenvalueCount A ≤ 1 :=
  descartesR_two hA.isR0Matrix

/-- **Corollary `\label{DescartesN}` (3)**: if `A` is an almost `N`-matrix (`n ≥ 1`), then `A`
has either `0` or `2` negative real eigenvalues. -/
theorem descartesN_three {A : Matrix ι ι ℝ} (hA : IsAlmostNMatrix A) :
    negEigenvalueCount A = 0 ∨ negEigenvalueCount A = 2 :=
  descartesR_three hA.isAlmostRMatrix

/-- **Corollary `\label{DescartesN}` (4)**: if `A` is a symmetric `N`-matrix or weak `N`-matrix
(`n ≥ 1`), then `A` has `n - 1` positive real eigenvalues and `1` negative real eigenvalue. -/
theorem descartesN_four [Nonempty ι] {A : Matrix ι ι ℝ} (hSymm : A.IsSymm)
    (hA : IsNMatrix A ∨ IsWeakNMatrix A) :
    posEigenvalueCount A = Fintype.card ι - 1 ∧ negEigenvalueCount A = 1 :=
  descartesR_four hSymm (hA.imp IsNMatrix.isRMatrix IsWeakNMatrix.isWeakRMatrix)

/-- **Corollary `\label{DescartesN}` (5)**: if `A` is a symmetric `N₀`-matrix, then `A` has either
`n` nonnegative real eigenvalues or `n - 1` nonnegative real eigenvalues and `1` negative real
eigenvalue. -/
theorem descartesN_five {A : Matrix ι ι ℝ} (hSymm : A.IsSymm) (hA : IsN0Matrix A) :
    nonnegEigenvalueCount A = Fintype.card ι ∨
      (nonnegEigenvalueCount A = Fintype.card ι - 1 ∧ negEigenvalueCount A = 1) :=
  descartesR_five hSymm hA.isR0Matrix

/-- **Corollary `\label{DescartesN}` (6)**: if `A` is a symmetric almost `N`-matrix (`n ≥ 1`),
then `A` has either `n` positive real eigenvalues or `n - 2` positive real eigenvalues and `2`
negative real eigenvalues. -/
theorem descartesN_six {A : Matrix ι ι ℝ} (hSymm : A.IsSymm)
    (hA : IsAlmostNMatrix A) :
    posEigenvalueCount A = Fintype.card ι ∨
      (posEigenvalueCount A = Fintype.card ι - 2 ∧ negEigenvalueCount A = 2) :=
  descartesR_six hSymm hA.isAlmostRMatrix

end

end Papers.arxiv_2305_08861
