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

public import Papers.arxiv_2303_06467.PairTripleSubspaces

/-!
# Exceptional Direct-Sum Subspace `L_1 ⊕ L_3 ⊕ L_4`, Section 3 Summary, and Conclusion Matrix

Complete classification of orthogonal matrices in the exceptional direct-sum subspace
`L_1 ⊕ L_3 ⊕ L_4` (`permSubspaceL ℝ 0 ⊔ permSubspaceL ℝ 2 ⊔ permSubspaceL ℝ 3`) via the
single-parameter non-permutative orthogonal classes `opmClassC₁` and `opmClassC₂` and their
Hadamard-conjugate order-`3` OPM classes `opmClassCBar₁` and `opmClassCBar₂`, the complete
Section 3 summary for single, pair, triple, and `L_2 ⊕ L_3 ⊕ L_4 ⊕ L_5` subspaces, and the
7-permutation symmetric orthogonal matrix `conclusionMatrixM` in `L_1 ⊕ L_2 ⊕ L_5` lacking all
permutative and block-direct-sum structures under permutation equivalence and Hadamard conjugation,
for Mandal and Adhikari, *A characterization of orthogonal permutative matrices of order 4*
(`arXiv:2303.06467`), all proved under standard Lean axioms.

## Main declarations

- Soundness, symmetry, Hadamard conjugation, and 6-permutation sparsity of `opmClassC₁`,
  `opmClassC₂`, `opmClassCBar₁`, and `opmClassCBar₂`:
  `neg_mem_opmClassC₁_iff`, `neg_mem_opmClassCBar₁_iff`,
  `opmClassCBar₁_eq_opmThreeFamilyYNeg₁`, `opmClassCBar₁_subset_opmThreeFamilyYNeg₁`,
  `opmClassCBar₂_eq_opmThreeFamilyX₁`, `opmClassCBar₂_subset_opmThreeFamilyX₁`,
  `isOrthogonalPermutative_of_mem_opmClassCBar₁`, `sum_row_eq_neg_one_of_mem_opmClassCBar₁`,
  `sum_col_eq_neg_one_of_mem_opmClassCBar₁`,
  `isOrthogonalPermutative_of_mem_opmClassCBar₂`, `sum_row_eq_one_of_mem_opmClassCBar₂`,
  `sum_col_eq_one_of_mem_opmClassCBar₂`,
  `hadamardFour_conj_of_mem_opmClassC₁`, `hadamardFour_conj_of_mem_opmClassC₂`,
  `mem_orthogonalGroup_of_mem_opmClassC₁`, `mem_orthogonalGroup_of_mem_opmClassC₂`,
  `opmClassC₁_nonempty`, `opmClassC₂_nonempty`,
  `hadamardFour_conj_ne_blockOneThree_one_of_mem_opmClassC₂`,
  `counterexample_thm_exceptional_sign_C₂`.
- Classification of orthogonal matrices in `L_1 ⊕ L_3 ⊕ L_4`:
  `mem_permSubspaceL_zero_two_three_iff`, `mem_permSubspaceL_zero_two_three_iff_eq_of`,
  `mem_permSubspaceL_zero_two_three_orthogonal_iff`, `thm_subspace_L1_L3_L4`,
  `exists_mem_permSubspaceL_zero_two_three_not_opm_not_block`.
- Section 3 direct-sum summary:
  `subspace_summary_triple_real`, `subspace_summary_all_real`.
- Symmetric 7-permutation orthogonal matrix `conclusionMatrixM` in `L_1 ⊕ L_2 ⊕ L_5`:
  `conclusionMatrixM_eq_linComb`, `conclusionMatrixM_mem_subspace_L1_L2_L5`,
  `conclusionMatrixM_mem_permSpan`, `conclusionMatrixM_transpose`, `conclusionMatrixM_isSymm`,
  `conclusionMatrixM_mem_orthogonalGroup`, `conclusionMatrixM_mem_orthogonalGroup_real`,
  `conclusionMatrixM_mem_orthogonalGroup_rat`,
  `not_isPermutative_conclusionMatrixM`, `not_isOrthogonalPermutative_conclusionMatrixM`,
  `perm_mul_conclusionMatrixM_ne_blockOneThree`, `perm_mul_conclusionMatrixM_ne_blockTwoTwo`,
  `hadamardFour_conj_perm_mul_conclusionMatrixM_ne_blockOneThree_of_isPermutative`,
  `hadamardFour_conj_perm_mul_conclusionMatrixM_ne_blockOneThree_of_isOrthogonalPermutative`,
  `hadamardFour_conj_perm_mul_conclusionMatrixM_ne_blockTwoTwo`,
  `conclusionMatrixM_no_combinatorial_structure`.

## Source correspondence

Corresponds to `main.tex`, Section 3 (lines 828–861) and Conclusion
(lines 905–908):
- `\label{theorem:L_i+L_j+L_k}` (lines 828–860):
  `opmClassCBar₁_subset_opmThreeFamilyYNeg₁`, `opmClassCBar₂_subset_opmThreeFamilyX₁`,
  `hadamardFour_conj_of_mem_opmClassC₁`, `hadamardFour_conj_of_mem_opmClassC₂`,
  `counterexample_thm_exceptional_sign_C₂`,
  `mem_permSubspaceL_zero_two_three_orthogonal_iff`, `thm_subspace_L1_L3_L4`,
  `exists_mem_permSubspaceL_zero_two_three_not_opm_not_block`.
- Conclusion example `M ∈ L_1 ⊕ L_2 ⊕ L_5` (lines 905–908):
  `conclusionMatrixM_eq_linComb`, `conclusionMatrixM_mem_subspace_L1_L2_L5`,
  `conclusionMatrixM_isSymm`, `conclusionMatrixM_mem_orthogonalGroup`,
  `conclusionMatrixM_no_combinatorial_structure`.

## Formalization notes

- In the proof of Theorem 3.11 (`\label{theorem:L_i+L_j+L_k}`, `main.tex` line 849), for
  `N ∈ 𝒞_2` the Hadamard conjugate is written `H N H = [1, 0; 0, N_2]` instead of
  `H N H = [-1, 0; 0, N_2]` (every row and column sum of `N ∈ 𝒞_2` is `-1`, so
  `(H N H)_{0, 0} = -1`; refuted literally by `counterexample_thm_exceptional_sign_C₂` and proved
  with `-1` in `hadamardFour_conj_of_mem_opmClassC₂`, matching the theorem statement's `±1` block).
-/

public section

namespace Papers.arxiv_2303_06467

open Matrix

/-! ### 1. Exceptional classes `𝒞_1, 𝒞_2, 𝒞̄_1, 𝒞̄_2` and Hadamard conjugation -/

section ExceptionalClassesSoundness

private lemma permMatrix_apply_ite' {n R : Type*} [DecidableEq n] [Zero R] [One R]
    (σ : Equiv.Perm n) (i j : n) : σ.permMatrix R i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

private lemma c₁_param_iff (c₂ a₄ : ℝ) :
    (c₂ ∈ Set.Icc (-1 : ℝ) (1 / 3) ∧
      (a₄ = -(1 / 2) * c₂ + 1 / 2 * Real.sqrt ((1 - 3 * c₂) * (1 + c₂)) ∨
        a₄ = -(1 / 2) * c₂ - 1 / 2 * Real.sqrt ((1 - 3 * c₂) * (1 + c₂)))) ↔
      a₄ ^ 2 + a₄ * c₂ + c₂ ^ 2 + 1 / 2 * c₂ - 1 / 4 = 0 := by
  constructor
  · rintro ⟨⟨hc_lo, hc_hi⟩, ha₄⟩
    have hdisc : 0 ≤ (1 - 3 * c₂) * (1 + c₂) :=
      mul_nonneg (by linarith) (by linarith)
    have hsq : (2 * a₄ + c₂) ^ 2 = (Real.sqrt ((1 - 3 * c₂) * (1 + c₂))) ^ 2 := by
      rcases ha₄ with rfl | rfl <;> ring_nf
    rw [Real.sq_sqrt hdisc] at hsq
    linear_combination (1 / 4 : ℝ) * hsq
  · intro hq
    have hsq : (2 * a₄ + c₂) ^ 2 = (1 - 3 * c₂) * (1 + c₂) := by
      linear_combination 4 * hq
    have hdisc : 0 ≤ (1 - 3 * c₂) * (1 + c₂) := by
      rw [← hsq]
      exact sq_nonneg _
    have hc_lo : -1 ≤ c₂ := by
      by_contra hlt
      have : (1 - 3 * c₂) * (1 + c₂) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) (by linarith)
      linarith
    have hc_hi : c₂ ≤ 1 / 3 := by
      by_contra hgt
      have : (1 - 3 * c₂) * (1 + c₂) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) (by linarith)
      linarith
    rw [← Real.sq_sqrt hdisc, sq_eq_sq_iff_eq_or_eq_neg] at hsq
    refine ⟨⟨hc_lo, hc_hi⟩, ?_⟩
    rcases hsq with h | h
    · left; linarith
    · right; linarith

private lemma c₂_param_iff (c₂ a₄ : ℝ) :
    (c₂ ∈ Set.Icc (-(1 / 3) : ℝ) 1 ∧
      (a₄ = -(1 / 2) * c₂ + 1 / 2 * Real.sqrt ((1 + 3 * c₂) * (1 - c₂)) ∨
        a₄ = -(1 / 2) * c₂ - 1 / 2 * Real.sqrt ((1 + 3 * c₂) * (1 - c₂)))) ↔
      a₄ ^ 2 + a₄ * c₂ + c₂ ^ 2 - 1 / 2 * c₂ - 1 / 4 = 0 := by
  have hsym := c₁_param_iff (-c₂) (-a₄)
  have hrad : (1 - 3 * -c₂) * (1 + -c₂) = (1 + 3 * c₂) * (1 - c₂) := by ring
  have hicc : (-c₂ ∈ Set.Icc (-1 : ℝ) (1 / 3)) ↔ c₂ ∈ Set.Icc (-(1 / 3) : ℝ) 1 := by
    simp only [Set.mem_Icc]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hroots :
      (-a₄ = -(1 / 2) * -c₂ + 1 / 2 * Real.sqrt ((1 + 3 * c₂) * (1 - c₂)) ∨
        -a₄ = -(1 / 2) * -c₂ - 1 / 2 * Real.sqrt ((1 + 3 * c₂) * (1 - c₂))) ↔
      (a₄ = -(1 / 2) * c₂ + 1 / 2 * Real.sqrt ((1 + 3 * c₂) * (1 - c₂)) ∨
        a₄ = -(1 / 2) * c₂ - 1 / 2 * Real.sqrt ((1 + 3 * c₂) * (1 - c₂))) := by
    constructor
    · rintro (h | h)
      · right; linarith
      · left; linarith
    · rintro (h | h)
      · right; linarith
      · left; linarith
  have hpoly : (-a₄) ^ 2 + -a₄ * -c₂ + (-c₂) ^ 2 + 1 / 2 * -c₂ - 1 / 4 =
      a₄ ^ 2 + a₄ * c₂ + c₂ ^ 2 - 1 / 2 * c₂ - 1 / 4 := by ring
  rw [hrad, hicc, hroots, hpoly] at hsym
  exact hsym

/-- Negation bijects the exceptional `4 × 4` class `opmClassC₂` onto `opmClassC₁`. -/
theorem neg_mem_opmClassC₁_iff {N : Matrix (Fin 4) (Fin 4) ℝ} :
    -N ∈ opmClassC₁ ↔ N ∈ opmClassC₂ := by
  rw [mem_opmClassC₁_iff, mem_opmClassC₂_iff]
  constructor
  · rintro ⟨c₂, hc₂, a₄, ha₄, hN⟩
    have hq : (-a₄) ^ 2 + -a₄ * -c₂ + (-c₂) ^ 2 - 1 / 2 * -c₂ - 1 / 4 = 0 := by
      have := (c₁_param_iff c₂ a₄).mp ⟨hc₂, ha₄⟩
      linear_combination this
    obtain ⟨hc₂', ha₄'⟩ := (c₂_param_iff (-c₂) (-a₄)).mpr hq
    refine ⟨-c₂, hc₂', -a₄, ha₄', ?_⟩
    have hN' := congrArg Neg.neg hN
    rw [neg_neg] at hN'
    rw [hN']
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  · rintro ⟨c₂, hc₂, a₄, ha₄, rfl⟩
    have hq : (-a₄) ^ 2 + -a₄ * -c₂ + (-c₂) ^ 2 + 1 / 2 * -c₂ - 1 / 4 = 0 := by
      have := (c₂_param_iff c₂ a₄).mp ⟨hc₂, ha₄⟩
      linear_combination this
    obtain ⟨hc₂', ha₄'⟩ := (c₁_param_iff (-c₂) (-a₄)).mpr hq
    refine ⟨-c₂, hc₂', -a₄, ha₄', ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Negation bijects the companion `3 × 3` class `opmClassCBar₂` onto `opmClassCBar₁`. -/
theorem neg_mem_opmClassCBar₁_iff {N₂ : Matrix (Fin 3) (Fin 3) ℝ} :
    -N₂ ∈ opmClassCBar₁ ↔ N₂ ∈ opmClassCBar₂ := by
  rw [mem_opmClassCBar₁_iff, mem_opmClassCBar₂_iff]
  constructor
  · rintro ⟨c₂, hc₂, a₄, ha₄, hN⟩
    have hq : (-a₄) ^ 2 + -a₄ * -c₂ + (-c₂) ^ 2 - 1 / 2 * -c₂ - 1 / 4 = 0 := by
      have := (c₁_param_iff c₂ a₄).mp ⟨hc₂, ha₄⟩
      linear_combination this
    obtain ⟨hc₂', ha₄'⟩ := (c₂_param_iff (-c₂) (-a₄)).mpr hq
    refine ⟨-c₂, hc₂', -a₄, ha₄', ?_⟩
    have hN' := congrArg Neg.neg hN
    rw [neg_neg] at hN'
    rw [hN']
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  · rintro ⟨c₂, hc₂, a₄, ha₄, rfl⟩
    have hq : (-a₄) ^ 2 + -a₄ * -c₂ + (-c₂) ^ 2 + 1 / 2 * -c₂ - 1 / 4 = 0 := by
      have := (c₂_param_iff c₂ a₄).mp ⟨hc₂, ha₄⟩
      linear_combination this
    obtain ⟨hc₂', ha₄'⟩ := (c₁_param_iff (-c₂) (-a₄)).mpr hq
    refine ⟨-c₂, hc₂', -a₄, ha₄', ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Over `ℝ`, the companion `3 × 3` class `opmClassCBar₁` coincides with the row-circulant order-`3`
OPM curve family `Matrix.opmThreeFamilyYNeg₁ ℝ`. -/
theorem opmClassCBar₁_eq_opmThreeFamilyYNeg₁ :
    opmClassCBar₁ = Matrix.opmThreeFamilyYNeg₁ ℝ := by
  ext M₁
  rw [mem_opmClassCBar₁_iff, mem_opmThreeFamilyYNeg₁_iff]
  constructor
  · rintro ⟨c₂, hc₂, a₄, ha₄, rfl⟩
    have hq := (c₁_param_iff c₂ a₄).mp ⟨hc₂, ha₄⟩
    refine ⟨-(1 / 2) - a₄ - c₂, -(1 / 2) + a₄, by linear_combination hq, ?_⟩
    rw [opmThreeCirculantMinus_eq_of]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  · rintro ⟨x, y, hxy, rfl⟩
    have hq : (y + 1 / 2) ^ 2 + (y + 1 / 2) * (-1 - x - y) + (-1 - x - y) ^ 2 +
        1 / 2 * (-1 - x - y) - 1 / 4 = 0 := by linear_combination hxy
    obtain ⟨hc₂, ha₄⟩ := (c₁_param_iff (-1 - x - y) (y + 1 / 2)).mpr hq
    refine ⟨-1 - x - y, hc₂, y + 1 / 2, ha₄, ?_⟩
    rw [opmThreeCirculantMinus_eq_of]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Every matrix in `opmClassCBar₁` belongs to `Matrix.opmThreeFamilyYNeg₁ ℝ`. -/
theorem opmClassCBar₁_subset_opmThreeFamilyYNeg₁ :
    opmClassCBar₁ ⊆ Matrix.opmThreeFamilyYNeg₁ ℝ :=
  opmClassCBar₁_eq_opmThreeFamilyYNeg₁.subset

/-- Over `ℝ`, the companion `3 × 3` class `opmClassCBar₂` coincides with the row-circulant order-`3`
OPM curve family `Matrix.opmThreeFamilyX₁ ℝ`. -/
theorem opmClassCBar₂_eq_opmThreeFamilyX₁ :
    opmClassCBar₂ = Matrix.opmThreeFamilyX₁ ℝ := by
  ext N₂
  rw [← neg_mem_opmClassCBar₁_iff, opmClassCBar₁_eq_opmThreeFamilyYNeg₁,
    ← neg_mem_opmThreeFamilyX₁_iff, neg_neg]

/-- Every matrix in `opmClassCBar₂` belongs to `Matrix.opmThreeFamilyX₁ ℝ`. -/
theorem opmClassCBar₂_subset_opmThreeFamilyX₁ :
    opmClassCBar₂ ⊆ Matrix.opmThreeFamilyX₁ ℝ :=
  opmClassCBar₂_eq_opmThreeFamilyX₁.subset

/-- Every matrix in `opmClassCBar₁` is an order-`3` orthogonal permutative matrix. -/
theorem isOrthogonalPermutative_of_mem_opmClassCBar₁ {M₁ : Matrix (Fin 3) (Fin 3) ℝ}
    (h : M₁ ∈ opmClassCBar₁) : M₁.IsOrthogonalPermutative :=
  isOrthogonalPermutative_of_mem_opmThreeFamilyYNeg₁ (opmClassCBar₁_subset_opmThreeFamilyYNeg₁ h)

/-- Every matrix in `opmClassCBar₁` has row sums equal to `-1`. -/
theorem sum_row_eq_neg_one_of_mem_opmClassCBar₁ {M₁ : Matrix (Fin 3) (Fin 3) ℝ}
    (h : M₁ ∈ opmClassCBar₁) (i : Fin 3) : ∑ j : Fin 3, M₁ i j = -1 :=
  sum_row_eq_neg_one_of_mem_opmThreeFamilyYNeg₁ (opmClassCBar₁_subset_opmThreeFamilyYNeg₁ h) i

/-- Every matrix in `opmClassCBar₁` has column sums equal to `-1`. -/
theorem sum_col_eq_neg_one_of_mem_opmClassCBar₁ {M₁ : Matrix (Fin 3) (Fin 3) ℝ}
    (h : M₁ ∈ opmClassCBar₁) (j : Fin 3) : ∑ i : Fin 3, M₁ i j = -1 :=
  sum_col_eq_neg_one_of_mem_opmThreeFamilyYNeg₁ (opmClassCBar₁_subset_opmThreeFamilyYNeg₁ h) j

/-- Every matrix in `opmClassCBar₂` is an order-`3` orthogonal permutative matrix. -/
theorem isOrthogonalPermutative_of_mem_opmClassCBar₂ {N₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (h : N₂ ∈ opmClassCBar₂) : N₂.IsOrthogonalPermutative :=
  isOrthogonalPermutative_of_mem_opmThreeFamilyX₁ (opmClassCBar₂_subset_opmThreeFamilyX₁ h)

/-- Every matrix in `opmClassCBar₂` has row sums equal to `1`. -/
theorem sum_row_eq_one_of_mem_opmClassCBar₂ {N₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (h : N₂ ∈ opmClassCBar₂) (i : Fin 3) : ∑ j : Fin 3, N₂ i j = 1 :=
  sum_row_eq_one_of_mem_opmThreeFamilyX₁ (opmClassCBar₂_subset_opmThreeFamilyX₁ h) i

/-- Every matrix in `opmClassCBar₂` has column sums equal to `1`. -/
theorem sum_col_eq_one_of_mem_opmClassCBar₂ {N₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (h : N₂ ∈ opmClassCBar₂) (j : Fin 3) : ∑ i : Fin 3, N₂ i j = 1 :=
  sum_col_eq_one_of_mem_opmThreeFamilyX₁ (opmClassCBar₂_subset_opmThreeFamilyX₁ h) j

private lemma hadamardFour_conj_c₁_matrix (c₂ a₄ : ℝ) :
    hadamardFour ℝ *
        Matrix.of ![![-(1 / 2), 1 / 2, 1 / 2, 1 / 2], ![1 / 2, -a₄ - c₂, 1 / 2 + c₂, a₄],
          ![1 / 2, a₄, -a₄ - c₂, 1 / 2 + c₂], ![1 / 2, 1 / 2 + c₂, a₄, -a₄ - c₂]] *
        hadamardFour ℝ =
      blockOneThree (1 : ℝ)
        (Matrix.of ![![-(1 / 2) - a₄ - c₂, -(1 / 2) + a₄, c₂],
          ![c₂, -(1 / 2) - a₄ - c₂, -(1 / 2) + a₄],
          ![-(1 / 2) + a₄, c₂, -(1 / 2) - a₄ - c₂]]) := by
  rw [hadamardFour_eq, blockOneThree_eq_of]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private def sixPermSetC : Finset (Equiv.Perm (Fin 4)) :=
  {1, permFour13, permFour1234, permFour142, permFour243, permFour234}

private lemma card_sixPermSetC : sixPermSetC.card ≤ 6 :=
  le_trans (Finset.card_insert_le _ _)
    (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _)
      (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _)
        (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _)
            (by simp)))))))))

private lemma exists_six_perm_c₁_matrix (c₂ a₄ : ℝ) :
    ∃ S : Finset (Equiv.Perm (Fin 4)), S.card ≤ 6 ∧
      ∃ w : Equiv.Perm (Fin 4) → ℝ,
        Matrix.of ![![-(1 / 2), 1 / 2, 1 / 2, 1 / 2], ![1 / 2, -a₄ - c₂, 1 / 2 + c₂, a₄],
            ![1 / 2, a₄, -a₄ - c₂, 1 / 2 + c₂], ![1 / 2, 1 / 2 + c₂, a₄, -a₄ - c₂]] =
          ∑ σ ∈ S, w σ • σ.permMatrix ℝ := by
  have h1 : (1 : Equiv.Perm (Fin 4)) ∉
      ({permFour13, permFour1234, permFour142, permFour243, permFour234} :
        Finset (Equiv.Perm (Fin 4))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h | h | h) <;>
      · have h0 := congrArg (fun τ : Equiv.Perm (Fin 4) ↦ (τ 0, τ 1)) h; simp at h0
  have h2 : permFour13 ∉
      ({permFour1234, permFour142, permFour243, permFour234} : Finset (Equiv.Perm (Fin 4))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h | h) <;>
      · have h0 := congrArg (fun τ : Equiv.Perm (Fin 4) ↦ τ 0) h; simp at h0
  have h3 : permFour1234 ∉
      ({permFour142, permFour243, permFour234} : Finset (Equiv.Perm (Fin 4))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h) <;>
      · have h0 := congrArg (fun τ : Equiv.Perm (Fin 4) ↦ τ 0) h; simp at h0
  have h4 : permFour142 ∉ ({permFour243, permFour234} : Finset (Equiv.Perm (Fin 4))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h) <;>
      · have h0 := congrArg (fun τ : Equiv.Perm (Fin 4) ↦ τ 0) h; simp at h0
  have h5 : permFour243 ∉ ({permFour234} : Finset (Equiv.Perm (Fin 4))) := by
    simp only [Finset.mem_singleton]
    intro h
    have h1' := congrArg (fun τ : Equiv.Perm (Fin 4) ↦ τ 1) h
    simp at h1'
  refine ⟨sixPermSetC, card_sixPermSetC, fun σ ↦
    if σ = 1 then -(1 / 2) - a₄ - c₂
    else if σ = permFour13 then 1 / 2
    else if σ = permFour1234 then 1 / 2
    else if σ = permFour142 then 1 / 2
    else if σ = permFour243 then a₄
    else c₂, ?_⟩
  dsimp only [sixPermSetC]
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_insert h4,
    Finset.sum_insert h5, Finset.sum_singleton]
  have n21 : permFour13 ≠ (1 : Equiv.Perm (Fin 4)) := fun h ↦ h1 (by simp [h.symm])
  have n31 : permFour1234 ≠ (1 : Equiv.Perm (Fin 4)) := fun h ↦ h1 (by simp [h.symm])
  have n32 : permFour1234 ≠ permFour13 := fun h ↦ h2 (by simp [h.symm])
  have n41 : permFour142 ≠ (1 : Equiv.Perm (Fin 4)) := fun h ↦ h1 (by simp [h.symm])
  have n42 : permFour142 ≠ permFour13 := fun h ↦ h2 (by simp [h.symm])
  have n43 : permFour142 ≠ permFour1234 := fun h ↦ h3 (by simp [h.symm])
  have n51 : permFour243 ≠ (1 : Equiv.Perm (Fin 4)) := fun h ↦ h1 (by simp [h.symm])
  have n52 : permFour243 ≠ permFour13 := fun h ↦ h2 (by simp [h.symm])
  have n53 : permFour243 ≠ permFour1234 := fun h ↦ h3 (by simp [h.symm])
  have n54 : permFour243 ≠ permFour142 := fun h ↦ h4 (by simp [h.symm])
  have n61 : permFour234 ≠ (1 : Equiv.Perm (Fin 4)) := fun h ↦ h1 (by simp [h.symm])
  have n62 : permFour234 ≠ permFour13 := fun h ↦ h2 (by simp [h.symm])
  have n63 : permFour234 ≠ permFour1234 := fun h ↦ h3 (by simp [h.symm])
  have n64 : permFour234 ≠ permFour142 := fun h ↦ h4 (by simp [h.symm])
  have n65 : permFour234 ≠ permFour243 := fun h ↦ h5 (by simp [h.symm])
  simp only [↓reduceIte, n21, n31, n32, n41, n42, n43, n51, n52, n53, n54, n61, n62, n63, n64, n65]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, permMatrix_apply_ite']
  fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma conj_perm_c₁_mem_subspace (c₂ a₄ : ℝ) :
    permFour12.permMatrix ℝ *
        Matrix.of ![![-(1 / 2), 1 / 2, 1 / 2, 1 / 2], ![1 / 2, -a₄ - c₂, 1 / 2 + c₂, a₄],
          ![1 / 2, a₄, -a₄ - c₂, 1 / 2 + c₂], ![1 / 2, 1 / 2 + c₂, a₄, -a₄ - c₂]] *
        permFour13.permMatrix ℝ ∈
      permSubspaceL ℝ 0 ⊔ permSubspaceL ℝ 2 ⊔ permSubspaceL ℝ 3 := by
  have heq :
      permFour12.permMatrix ℝ *
          Matrix.of ![![-(1 / 2), 1 / 2, 1 / 2, 1 / 2], ![1 / 2, -a₄ - c₂, 1 / 2 + c₂, a₄],
            ![1 / 2, a₄, -a₄ - c₂, 1 / 2 + c₂], ![1 / 2, 1 / 2 + c₂, a₄, -a₄ - c₂]] *
          permFour13.permMatrix ℝ =
        ((1 / 2 : ℝ) • permFour12.permMatrix ℝ + (1 / 2 : ℝ) • permFour34.permMatrix ℝ +
            (1 / 2 : ℝ) • permFour13_24.permMatrix ℝ + a₄ • permFour14_23.permMatrix ℝ) +
          ((0 : ℝ) • permFour124.permMatrix ℝ + c₂ • permFour234.permMatrix ℝ) +
          (-(1 / 2) - a₄ - c₂) • permFour123.permMatrix ℝ := by
    rw [permSubspaceL_zero_linComb_eq, permSubspaceL_two_linComb_eq, permSubspaceL_three_linComb_eq]
    ext i j
    simp only [permMatrix_mul_apply, mul_permMatrix_apply, Matrix.add_apply]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [heq]
  exact Submodule.add_mem_sup
    (Submodule.add_mem_sup
      (mem_permSubspaceL_zero_iff.mpr ⟨1 / 2, 1 / 2, 1 / 2, a₄, rfl⟩)
      (mem_permSubspaceL_two_iff.mpr ⟨0, c₂, rfl⟩))
    (mem_permSubspaceL_three_iff.mpr ⟨-(1 / 2) - a₄ - c₂, rfl⟩)

/-- **Soundness, Hadamard conjugation, and 6-permutation sparsity of `opmClassC₁`**: every
`M ∈ opmClassC₁` belongs to `Matrix.orthogonalGroup (Fin 4) ℝ`, satisfies
`hadamardFour ℝ * M * hadamardFour ℝ = blockOneThree 1 M₁` for some `M₁ ∈ opmClassCBar₁`, is a
linear combination of at most `6` permutation matrices, and satisfies
`permFour12.permMatrix ℝ * M * permFour13.permMatrix ℝ ∈ L_1 ⊕ L_3 ⊕ L_4`. -/
theorem hadamardFour_conj_of_mem_opmClassC₁ {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : M ∈ opmClassC₁) :
    M ∈ Matrix.orthogonalGroup (Fin 4) ℝ ∧
      (∃ M₁ ∈ opmClassCBar₁, hadamardFour ℝ * M * hadamardFour ℝ = blockOneThree 1 M₁) ∧
      (∃ S : Finset (Equiv.Perm (Fin 4)), S.card ≤ 6 ∧
        ∃ w : Equiv.Perm (Fin 4) → ℝ, M = ∑ σ ∈ S, w σ • σ.permMatrix ℝ) ∧
      permFour12.permMatrix ℝ * M * permFour13.permMatrix ℝ ∈
        permSubspaceL ℝ 0 ⊔ permSubspaceL ℝ 2 ⊔ permSubspaceL ℝ 3 := by
  obtain ⟨c₂, hc₂, a₄, ha₄, rfl⟩ := mem_opmClassC₁_iff.mp hM
  let M₁ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![-(1 / 2) - a₄ - c₂, -(1 / 2) + a₄, c₂],
      ![c₂, -(1 / 2) - a₄ - c₂, -(1 / 2) + a₄],
      ![-(1 / 2) + a₄, c₂, -(1 / 2) - a₄ - c₂]]
  have hM₁ : M₁ ∈ opmClassCBar₁ := mem_opmClassCBar₁_iff.mpr ⟨c₂, hc₂, a₄, ha₄, rfl⟩
  have hconj : hadamardFour ℝ *
      Matrix.of ![![-(1 / 2), 1 / 2, 1 / 2, 1 / 2], ![1 / 2, -a₄ - c₂, 1 / 2 + c₂, a₄],
        ![1 / 2, a₄, -a₄ - c₂, 1 / 2 + c₂], ![1 / 2, 1 / 2 + c₂, a₄, -a₄ - c₂]] *
      hadamardFour ℝ = blockOneThree 1 M₁ := hadamardFour_conj_c₁_matrix c₂ a₄
  have hH_orth := hadamardFour_mem_orthogonalGroup (K := ℝ) (by norm_num)
  have hH_inv := hadamardFour_mul_self (K := ℝ) (by norm_num)
  have hB_orth : blockOneThree (1 : ℝ) M₁ ∈ Matrix.orthogonalGroup (Fin 4) ℝ :=
    blockOneThree_mem_orthogonalGroup_iff.mpr
      ⟨one_pow 2, (isOrthogonalPermutative_of_mem_opmClassCBar₁ hM₁).mem_orthogonalGroup⟩
  have hM_orth :
      Matrix.of ![![-(1 / 2), 1 / 2, 1 / 2, 1 / 2], ![1 / 2, -a₄ - c₂, 1 / 2 + c₂, a₄],
        ![1 / 2, a₄, -a₄ - c₂, 1 / 2 + c₂], ![1 / 2, 1 / 2 + c₂, a₄, -a₄ - c₂]] ∈
      Matrix.orthogonalGroup (Fin 4) ℝ := by
    have hinv : Matrix.of ![![-(1 / 2), 1 / 2, 1 / 2, 1 / 2], ![1 / 2, -a₄ - c₂, 1 / 2 + c₂, a₄],
          ![1 / 2, a₄, -a₄ - c₂, 1 / 2 + c₂], ![1 / 2, 1 / 2 + c₂, a₄, -a₄ - c₂]] =
        hadamardFour ℝ * blockOneThree 1 M₁ * hadamardFour ℝ := by
      rw [← hconj]
      calc _ = (hadamardFour ℝ * hadamardFour ℝ) * _ * (hadamardFour ℝ * hadamardFour ℝ) := by
            rw [hH_inv, Matrix.one_mul, Matrix.mul_one]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [hinv]
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hH_orth hB_orth) hH_orth
  exact ⟨hM_orth, ⟨M₁, hM₁, hconj⟩, exists_six_perm_c₁_matrix c₂ a₄,
    conj_perm_c₁_mem_subspace c₂ a₄⟩

/-- **Soundness, Hadamard conjugation, and 6-permutation sparsity of `opmClassC₂`**: every
`N ∈ opmClassC₂` belongs to `Matrix.orthogonalGroup (Fin 4) ℝ`, satisfies
`hadamardFour ℝ * N * hadamardFour ℝ = blockOneThree (-1) N₂` for some `N₂ ∈ opmClassCBar₂`, is a
linear combination of at most `6` permutation matrices, and satisfies
`permFour12.permMatrix ℝ * N * permFour13.permMatrix ℝ ∈ L_1 ⊕ L_3 ⊕ L_4`. -/
theorem hadamardFour_conj_of_mem_opmClassC₂ {N : Matrix (Fin 4) (Fin 4) ℝ} (hN : N ∈ opmClassC₂) :
    N ∈ Matrix.orthogonalGroup (Fin 4) ℝ ∧
      (∃ N₂ ∈ opmClassCBar₂, hadamardFour ℝ * N * hadamardFour ℝ = blockOneThree (-1) N₂) ∧
      (∃ S : Finset (Equiv.Perm (Fin 4)), S.card ≤ 6 ∧
        ∃ w : Equiv.Perm (Fin 4) → ℝ, N = ∑ σ ∈ S, w σ • σ.permMatrix ℝ) ∧
      permFour12.permMatrix ℝ * N * permFour13.permMatrix ℝ ∈
        permSubspaceL ℝ 0 ⊔ permSubspaceL ℝ 2 ⊔ permSubspaceL ℝ 3 := by
  obtain ⟨hneg_orth, ⟨M₁, hM₁, hconj⟩, ⟨S, hS, w, hw⟩, hsub⟩ :=
    hadamardFour_conj_of_mem_opmClassC₁ (neg_mem_opmClassC₁_iff.mpr hN)
  have hN_orth : N ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
    rw [mem_orthogonalGroup_iff] at hneg_orth ⊢
    simpa [transpose_neg, neg_mul_neg] using hneg_orth
  have hM₁_neg : -M₁ ∈ opmClassCBar₂ := by
    rw [← neg_mem_opmClassCBar₁_iff, neg_neg]
    exact hM₁
  have hconj_N : hadamardFour ℝ * N * hadamardFour ℝ = blockOneThree (-1) (-M₁) := by
    have hneg_conj := congrArg Neg.neg hconj
    have hblock_neg : -blockOneThree (1 : ℝ) M₁ = blockOneThree (-1 : ℝ) (-M₁) := by
      rw [blockOneThree_eq_of, blockOneThree_eq_of]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    simpa [Matrix.mul_neg, Matrix.neg_mul, hblock_neg] using hneg_conj
  have hw_N : N = ∑ σ ∈ S, (-w σ) • σ.permMatrix ℝ := by
    have := congrArg Neg.neg hw
    rw [neg_neg, ← Finset.sum_neg_distrib] at this
    simpa [neg_smul] using this
  have hsub_N : permFour12.permMatrix ℝ * N * permFour13.permMatrix ℝ ∈
      permSubspaceL ℝ 0 ⊔ permSubspaceL ℝ 2 ⊔ permSubspaceL ℝ 3 := by
    have := Submodule.neg_mem _ hsub
    simpa [Matrix.mul_neg, Matrix.neg_mul] using this
  exact ⟨hN_orth, ⟨-M₁, hM₁_neg, hconj_N⟩, ⟨S, hS, fun σ ↦ -w σ, hw_N⟩, hsub_N⟩

/-- Every matrix in `opmClassC₁` is orthogonal. -/
theorem mem_orthogonalGroup_of_mem_opmClassC₁ {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hM : M ∈ opmClassC₁) : M ∈ Matrix.orthogonalGroup (Fin 4) ℝ :=
  (hadamardFour_conj_of_mem_opmClassC₁ hM).1

/-- Every matrix in `opmClassC₂` is orthogonal. -/
theorem mem_orthogonalGroup_of_mem_opmClassC₂ {N : Matrix (Fin 4) (Fin 4) ℝ}
    (hN : N ∈ opmClassC₂) : N ∈ Matrix.orthogonalGroup (Fin 4) ℝ :=
  (hadamardFour_conj_of_mem_opmClassC₂ hN).1

/-- The exceptional class `opmClassC₁` is nonempty (witnessed at `c₂ = 0, a₄ = 1 / 2`). -/
theorem opmClassC₁_nonempty : opmClassC₁.Nonempty := by
  obtain ⟨hc₂, ha₄⟩ := (c₁_param_iff 0 (1 / 2)).mpr (by norm_num)
  exact ⟨_, mem_opmClassC₁_iff.mpr ⟨0, hc₂, 1 / 2, ha₄, rfl⟩⟩

/-- The exceptional class `opmClassC₂` is nonempty (witnessed at `c₂ = 0, a₄ = 1 / 2`). -/
theorem opmClassC₂_nonempty : opmClassC₂.Nonempty := by
  obtain ⟨hc₂, ha₄⟩ := (c₂_param_iff 0 (1 / 2)).mpr (by norm_num)
  exact ⟨_, mem_opmClassC₂_iff.mpr ⟨0, hc₂, 1 / 2, ha₄, rfl⟩⟩

/-- For every `N ∈ opmClassC₂`, the top-left entry of `hadamardFour ℝ * N * hadamardFour ℝ` is
`-1`, so `hadamardFour ℝ * N * hadamardFour ℝ` never equals `blockOneThree 1 N₂`. -/
theorem hadamardFour_conj_ne_blockOneThree_one_of_mem_opmClassC₂
    {N : Matrix (Fin 4) (Fin 4) ℝ} (hN : N ∈ opmClassC₂) :
    (hadamardFour ℝ * N * hadamardFour ℝ) 0 0 = -1 ∧
      ∀ N₂ : Matrix (Fin 3) (Fin 3) ℝ,
        hadamardFour ℝ * N * hadamardFour ℝ ≠ blockOneThree 1 N₂ := by
  obtain ⟨N₂₀, _, hconj⟩ := (hadamardFour_conj_of_mem_opmClassC₂ hN).2.1
  have h00 : (hadamardFour ℝ * N * hadamardFour ℝ) 0 0 = -1 := by
    rw [hconj, blockOneThree_apply_zero_zero]
  refine ⟨h00, fun N₂ heq ↦ ?_⟩
  have h1 : (hadamardFour ℝ * N * hadamardFour ℝ) 0 0 = 1 := by
    rw [heq, blockOneThree_apply_zero_zero]
  linarith

/-- Witness in `opmClassC₂` (`c₂ = 0, a₄ = 1 / 2`) refuting the unguarded `+1` top-left entry
formula `H N H = [1, 0; 0, N_2]`: `(hadamardFour ℝ * N * hadamardFour ℝ) 0 0 = -1`, so
`hadamardFour ℝ * N * hadamardFour ℝ ≠ blockOneThree 1 N₂` for every `N₂`. -/
theorem counterexample_thm_exceptional_sign_C₂ :
    ∃ N ∈ opmClassC₂,
      (hadamardFour ℝ * N * hadamardFour ℝ) 0 0 = -1 ∧
        ∀ N₂ : Matrix (Fin 3) (Fin 3) ℝ,
          hadamardFour ℝ * N * hadamardFour ℝ ≠ blockOneThree 1 N₂ := by
  obtain ⟨N, hN⟩ := opmClassC₂_nonempty
  exact ⟨N, hN, hadamardFour_conj_ne_blockOneThree_one_of_mem_opmClassC₂ hN⟩

end ExceptionalClassesSoundness

/-! ### 2. Classification of orthogonal matrices in `L_1 ⊕ L_3 ⊕ L_4` -/

section ExceptionalSubspaceClassification

/-- Generator characterization of the 7-dimensional subspace
`permSubspaceL R 0 ⊔ permSubspaceL R 2 ⊔ permSubspaceL R 3` (`L_1 ⊕ L_3 ⊕ L_4`). -/
theorem mem_permSubspaceL_zero_two_three_iff {R : Type*} [Semiring R]
    {A : Matrix (Fin 4) (Fin 4) R} :
    A ∈ permSubspaceL R 0 ⊔ permSubspaceL R 2 ⊔ permSubspaceL R 3 ↔
      ∃ a₁ a₂ a₃ a₄ c₁ c₂ d : R,
        A = a₁ • permFour12.permMatrix R + a₂ • permFour34.permMatrix R +
          a₃ • permFour13_24.permMatrix R + a₄ • permFour14_23.permMatrix R +
          c₁ • permFour124.permMatrix R + c₂ • permFour234.permMatrix R +
          d • permFour123.permMatrix R := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    rw [Submodule.mem_sup] at hy
    obtain ⟨x₀, hx₀, x₂, hx₂, rfl⟩ := hy
    obtain ⟨a₁, a₂, a₃, a₄, rfl⟩ := mem_permSubspaceL_zero_iff.mp hx₀
    obtain ⟨c₁, c₂, rfl⟩ := mem_permSubspaceL_two_iff.mp hx₂
    obtain ⟨d, rfl⟩ := mem_permSubspaceL_three_iff.mp hz
    exact ⟨a₁, a₂, a₃, a₄, c₁, c₂, d, by simp [add_assoc]⟩
  · rintro ⟨a₁, a₂, a₃, a₄, c₁, c₂, d, rfl⟩
    refine ⟨(a₁ • permFour12.permMatrix R + a₂ • permFour34.permMatrix R +
        a₃ • permFour13_24.permMatrix R + a₄ • permFour14_23.permMatrix R) +
        (c₁ • permFour124.permMatrix R + c₂ • permFour234.permMatrix R),
      Submodule.add_mem_sup
        (mem_permSubspaceL_zero_iff.mpr ⟨a₁, a₂, a₃, a₄, rfl⟩)
        (mem_permSubspaceL_two_iff.mpr ⟨c₁, c₂, rfl⟩),
      d • permFour123.permMatrix R,
      mem_permSubspaceL_three_iff.mpr ⟨d, rfl⟩, ?_⟩
    simp [add_assoc]

/-- Explicit `4 × 4` matrix characterization of `permSubspaceL R 0 ⊔ permSubspaceL R 2 ⊔
permSubspaceL R 3` (`L_1 ⊕ L_3 ⊕ L_4`). -/
theorem mem_permSubspaceL_zero_two_three_iff_eq_of {R : Type*} [Semiring R]
    {A : Matrix (Fin 4) (Fin 4) R} :
    A ∈ permSubspaceL R 0 ⊔ permSubspaceL R 2 ⊔ permSubspaceL R 3 ↔
      ∃ a₁ a₂ a₃ a₄ c₁ c₂ d : R,
        A = Matrix.of
          ![![a₂ + c₂, a₁ + c₁ + d, a₃, a₄],
            ![a₁, a₂, a₄ + c₂ + d, a₃ + c₁],
            ![a₃ + d, a₄, a₁ + c₁, a₂ + c₂],
            ![a₄ + c₁, a₃ + c₂, a₂, a₁ + d]] := by
  rw [mem_permSubspaceL_zero_two_three_iff]
  refine exists_congr fun a₁ ↦ exists_congr fun a₂ ↦ exists_congr fun a₃ ↦
    exists_congr fun a₄ ↦ exists_congr fun c₁ ↦ exists_congr fun c₂ ↦
    exists_congr fun d ↦ ?_
  have hlin := permBasisB_linComb_eq a₁ a₂ a₃ a₄ (0 : R) 0 c₁ c₂ d 0
  simp only [zero_smul, add_zero] at hlin
  rw [hlin]

private lemma isPermutative_of_row_perm_zero {R : Type*} (M : Matrix (Fin 4) (Fin 4) R)
    (π : Fin 4 → Equiv.Perm (Fin 4)) (h : ∀ i j : Fin 4, M i j = M 0 (π i j)) :
    M.IsPermutative := by
  rw [isPermutative_iff]
  intro i₁ i₂
  refine ⟨(π i₂).trans (π i₁).symm, fun j ↦ ?_⟩
  simp [h i₂ j, h i₁]

private lemma row_sq_eq_one {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hOrth : A ∈ Matrix.orthogonalGroup (Fin 4) ℝ) (i : Fin 4) :
    A i 0 ^ 2 + A i 1 ^ 2 + A i 2 ^ 2 + A i 3 ^ 2 = 1 := by
  have h := congrFun (congrFun ((mem_orthogonalGroup_iff (Fin 4) ℝ).mp hOrth) i) i
  simpa [Matrix.mul_apply, Fin.sum_univ_four, ← sq, add_assoc] using h

private lemma col_sq_eq_one {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hOrth : A ∈ Matrix.orthogonalGroup (Fin 4) ℝ) (j : Fin 4) :
    A 0 j ^ 2 + A 1 j ^ 2 + A 2 j ^ 2 + A 3 j ^ 2 = 1 := by
  have h := congrFun (congrFun ((mem_orthogonalGroup_iff' (Fin 4) ℝ).mp hOrth) j) j
  simpa [Matrix.mul_apply, Fin.sum_univ_four, ← sq, add_assoc] using h

private lemma row_zero_dot_one_eq_zero {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hOrth : A ∈ Matrix.orthogonalGroup (Fin 4) ℝ) :
    A 0 0 * A 1 0 + A 0 1 * A 1 1 + A 0 2 * A 1 2 + A 0 3 * A 1 3 = 0 := by
  have h := congrFun (congrFun ((mem_orthogonalGroup_iff (Fin 4) ℝ).mp hOrth) 0) 1
  simpa [Matrix.mul_apply, Fin.sum_univ_four, add_assoc] using h

private lemma orth_of_permFour12_mul_permFour13_orth {A : Matrix (Fin 4) (Fin 4) ℝ}
    (h : permFour12.permMatrix ℝ * A * permFour13.permMatrix ℝ ∈
      Matrix.orthogonalGroup (Fin 4) ℝ) :
    A ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
  have heq : A = permFour12.permMatrix ℝ *
      (permFour12.permMatrix ℝ * A * permFour13.permMatrix ℝ) * permFour13.permMatrix ℝ := by
    ext i j
    simp only [permMatrix_mul_apply, mul_permMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp
  rw [heq]
  exact Submonoid.mul_mem _
    (Submonoid.mul_mem _ (permMatrix_mem_orthogonalGroup ℝ permFour12) h)
    (permMatrix_mem_orthogonalGroup ℝ permFour13)

/-- **Parametric classification of orthogonal matrices in `L_1 ⊕ L_3 ⊕ L_4`**: for any matrix
`A ∈ permSubspaceL ℝ 0 ⊔ permSubspaceL ℝ 2 ⊔ permSubspaceL ℝ 3`, `A` belongs to
`Matrix.orthogonalGroup (Fin 4) ℝ` if and only if either `A` is an orthogonal permutative matrix,
`permFour12.permMatrix ℝ * A * permFour13.permMatrix ℝ` is a `(1, 3)` block direct sum
`blockOneThree s X` with `s ∈ {1, -1}` and `X` an order-`3` OPM, or
`permFour12.permMatrix ℝ * A * permFour13.permMatrix ℝ ∈ opmClassC₁ ∪ opmClassC₂`. -/
theorem mem_permSubspaceL_zero_two_three_orthogonal_iff
    {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : A ∈ permSubspaceL ℝ 0 ⊔ permSubspaceL ℝ 2 ⊔ permSubspaceL ℝ 3) :
    A ∈ Matrix.orthogonalGroup (Fin 4) ℝ ↔
      A.IsOrthogonalPermutative ∨
        (∃ (s : ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ),
          (s = 1 ∨ s = -1) ∧ X.IsOrthogonalPermutative ∧
            permFour12.permMatrix ℝ * A * permFour13.permMatrix ℝ = blockOneThree s X) ∨
        permFour12.permMatrix ℝ * A * permFour13.permMatrix ℝ ∈ opmClassC₁ ∪ opmClassC₂ := by
  refine ⟨fun hOrth ↦ ?_, ?_⟩
  · have hSpan : A ∈ permSpan (Fin 4) ℝ :=
      (sup_le (sup_le (permSubspaceL_le_permSpan ℝ 0) (permSubspaceL_le_permSpan ℝ 2))
        (permSubspaceL_le_permSpan ℝ 3)) hA
    obtain ⟨a₁, a₂, a₃, a₄, c₁, c₂, d, hA_lin⟩ := mem_permSubspaceL_zero_two_three_iff.mp hA
    have hA_of : A = Matrix.of
        ![![a₂ + c₂, a₁ + c₁ + d, a₃, a₄],
          ![a₁, a₂, a₄ + c₂ + d, a₃ + c₁],
          ![a₃ + d, a₄, a₁ + c₁, a₂ + c₂],
          ![a₄ + c₁, a₃ + c₂, a₂, a₁ + d]] := by
      have hlin := permBasisB_linComb_eq a₁ a₂ a₃ a₄ (0 : ℝ) 0 c₁ c₂ d 0
      simp only [zero_smul, add_zero] at hlin
      exact hA_lin.trans hlin
    have r0 : (a₂ + c₂) ^ 2 + (a₁ + c₁ + d) ^ 2 + a₃ ^ 2 + a₄ ^ 2 = 1 := by
      simpa [hA_of] using row_sq_eq_one hOrth 0
    have r1 : a₁ ^ 2 + a₂ ^ 2 + (a₄ + c₂ + d) ^ 2 + (a₃ + c₁) ^ 2 = 1 := by
      simpa [hA_of] using row_sq_eq_one hOrth 1
    have r2 : (a₃ + d) ^ 2 + a₄ ^ 2 + (a₁ + c₁) ^ 2 + (a₂ + c₂) ^ 2 = 1 := by
      simpa [hA_of] using row_sq_eq_one hOrth 2
    have r3 : (a₄ + c₁) ^ 2 + (a₃ + c₂) ^ 2 + a₂ ^ 2 + (a₁ + d) ^ 2 = 1 := by
      simpa [hA_of] using row_sq_eq_one hOrth 3
    have c0 : (a₂ + c₂) ^ 2 + a₁ ^ 2 + (a₃ + d) ^ 2 + (a₄ + c₁) ^ 2 = 1 := by
      simpa [hA_of] using col_sq_eq_one hOrth 0
    have c1 : (a₁ + c₁ + d) ^ 2 + a₂ ^ 2 + a₄ ^ 2 + (a₃ + c₂) ^ 2 = 1 := by
      simpa [hA_of] using col_sq_eq_one hOrth 1
    have c2_eq : a₃ ^ 2 + (a₄ + c₂ + d) ^ 2 + (a₁ + c₁) ^ 2 + a₂ ^ 2 = 1 := by
      simpa [hA_of] using col_sq_eq_one hOrth 2
    have c3_eq : a₄ ^ 2 + (a₃ + c₁) ^ 2 + (a₂ + c₂) ^ 2 + (a₁ + d) ^ 2 = 1 := by
      simpa [hA_of] using col_sq_eq_one hOrth 3
    have hc₂_or : c₂ = 0 ∨ a₂ = a₃ := by
      rcases mul_eq_zero.mp (show (2 * c₂) * (a₂ - a₃) = 0 by linear_combination r0 - c1) with
        h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    have hc₁_a₃ : c₁ = 0 ∨ a₁ = a₃ := by
      rcases mul_eq_zero.mp (show (2 * c₁) * (a₃ - a₁) = 0 by linear_combination r1 - c2_eq) with
        h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    have hc₁_a₄ : c₁ = 0 ∨ a₁ = a₄ := by
      rcases mul_eq_zero.mp (show (2 * c₁) * (a₁ - a₄) = 0 by linear_combination r2 - c0) with
        h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    by_cases hc₁ : c₁ = 0
    · by_cases hc₂ : c₂ = 0
      · -- Case `c₁ = 0, c₂ = 0`: `A ∈ L_1 ⊕ L_4`
        refine Or.inl ?_
        have hS_sub : ((fun σ : Equiv.Perm (Fin 4) ↦ σ.permMatrix ℝ) ''
            (permBasisSetB 0 : Set (Equiv.Perm (Fin 4)))) ⊆ permMatrices (Fin 4) ℝ := by
          rintro _ ⟨σ, _, rfl⟩
          exact permMatrix_mem_permMatrices σ
        have hS_orth : IsPairwiseHadamardOrthogonal
            ((fun σ : Equiv.Perm (Fin 4) ↦ σ.permMatrix ℝ) ''
              (permBasisSetB 0 : Set (Equiv.Perm (Fin 4)))) :=
          (isPairwiseHadamardOrthogonal_image_permMatrix_iff _).mpr
            (pairwise_disjoint_permBasisSetB 0)
        have hA_eq : A = (a₁ • permFour12.permMatrix ℝ + a₂ • permFour34.permMatrix ℝ +
            a₃ • permFour13_24.permMatrix ℝ + a₄ • permFour14_23.permMatrix ℝ) +
            d • permFour123.permMatrix ℝ := by
          rw [hA_lin, hc₁, hc₂]
          simp [add_assoc]
        have hA₀ : a₁ • permFour12.permMatrix ℝ + a₂ • permFour34.permMatrix ℝ +
            a₃ • permFour13_24.permMatrix ℝ + a₄ • permFour14_23.permMatrix ℝ ∈
            Submodule.span ℝ ((fun σ : Equiv.Perm (Fin 4) ↦ σ.permMatrix ℝ) ''
              (permBasisSetB 0 : Set (Equiv.Perm (Fin 4)))) := by
          rw [← permSubspaceL_def]
          exact mem_permSubspaceL_zero_iff.mpr ⟨a₁, a₂, a₃, a₄, rfl⟩
        rw [hA_eq]
        exact isOrthogonalPermutative_add_smul_permMatrix_real hS_sub hS_orth hA₀
          (permMatrix_mem_permMatrices permFour123) (hA_eq ▸ hOrth)
      · -- Case `c₁ = 0, c₂ ≠ 0`
        have ha₂₃ : a₃ = a₂ := (hc₂_or.resolve_left hc₂).symm
        have hd_or : d = 0 ∨ a₁ = a₂ := by
          rw [hc₁, ha₂₃] at c0 c1
          rcases mul_eq_zero.mp (show (2 * d) * (a₂ - a₁) = 0 by linear_combination c0 - c1) with
            h | h
          · exact Or.inl (by linarith)
          · exact Or.inr (by linarith)
        by_cases hd : d = 0
        · -- Subcase `c₁ = 0, c₂ ≠ 0, d = 0`: `a₄ = a₂ = a₃`, `A` is OPM
          have ha₄₂ : a₄ = a₂ := by
            rw [hc₁, hd, ha₂₃] at r1 c3_eq
            have hmul : (2 * c₂) * (a₄ - a₂) = 0 := by linear_combination r1 - c3_eq
            linarith [(mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero hc₂)]
          refine Or.inl ((isOrthogonalPermutative_iff A).mpr ⟨hOrth, ?_⟩)
          rw [hA_of, hc₁, hd, ha₂₃, ha₄₂]
          refine isPermutative_of_row_perm_zero _
            ![1, permFour123, permFour1324, permFour1342] fun i j ↦ ?_
          fin_cases i <;> fin_cases j <;> simp
        · -- Subcase `c₁ = 0, c₂ ≠ 0, d ≠ 0`: `a₁ = a₂ = a₃`
          have ha₁₂ : a₂ = a₁ := (hd_or.resolve_left hd).symm
          have ha₃₁ : a₃ = a₁ := ha₂₃.trans ha₁₂
          have hdot01 :
              (a₁ + c₂) * a₁ + (a₁ + d) * a₁ + a₁ * (a₄ + c₂ + d) + a₄ * a₁ = 0 := by
            simpa [hA_of, hc₁, ha₁₂, ha₃₁] using row_zero_dot_one_eq_zero hOrth
          have hprod : (2 * a₁) * (a₁ + a₄ + c₂ + d) = 0 := by linear_combination hdot01
          rcases mul_eq_zero.mp hprod with ha0 | hsum0
          · -- Case 1: `a₁ = 0` (`P_12 A P_13 = blockOneThree (a₄ + c₂ + d) B`)
            have ha₁0 : a₁ = 0 := by linarith
            let B : Matrix (Fin 3) (Fin 3) ℝ :=
              Matrix.of ![![d, c₂, a₄], ![a₄, d, c₂], ![c₂, a₄, d]]
            have hPAQ : permFour12.permMatrix ℝ * A * permFour13.permMatrix ℝ =
                blockOneThree (a₄ + c₂ + d) B := by
              rw [hA_of, ha₁₂, ha₃₁, ha₁0, hc₁, blockOneThree_eq_of]
              ext i j
              simp only [permMatrix_mul_apply, mul_permMatrix_apply]
              fin_cases i <;> fin_cases j <;> simp [B]
            have hB_span : blockOneThree (a₄ + c₂ + d) B ∈ permSpan (Fin 4) ℝ :=
              hPAQ ▸ mul_mem_permSpan
                (mul_mem_permSpan (permMatrix_mem_permSpan _) hSpan)
                (permMatrix_mem_permSpan _)
            have hB_orth : blockOneThree (a₄ + c₂ + d) B ∈ Matrix.orthogonalGroup (Fin 4) ℝ :=
              hPAQ ▸ Submonoid.mul_mem _
                (Submonoid.mul_mem _ (permMatrix_mem_orthogonalGroup ℝ _) hOrth)
                (permMatrix_mem_orthogonalGroup ℝ _)
            obtain ⟨hs, hB_opm⟩ :=
              blockOneThree_isOrthogonalPermutative_of_mem_permSpan hB_span hB_orth
            exact Or.inr (Or.inl ⟨a₄ + c₂ + d, B, hs, hB_opm, hPAQ⟩)
          · -- Case 2: `a₁ + a₄ + c₂ + d = 0` (`P_12 A P_13 ∈ opmClassC₁ ∪ opmClassC₂`)
            obtain ⟨s, hs, hrow, _⟩ :=
              row_col_sum_eq_one_or_neg_one_of_mem_permSpan_fin_four_real hSpan hOrth
            have hr1_sum : ∑ j : Fin 4, A 1 j = 2 * a₁ := by
              have hr1_eval : ∑ j : Fin 4, A 1 j = a₁ + a₁ + (a₄ + c₂ + d) + a₁ := by
                rw [hA_of, Fin.sum_univ_four]
                simp [hc₁, ha₁₂, ha₃₁, add_assoc]
              linarith
            have h2a₁ : 2 * a₁ = s := hr1_sum.symm.trans (hrow 1)
            rcases hs with rfl | rfl
            · -- `a₁ = 1 / 2`: `P_12 A P_13 ∈ opmClassC₁`
              have ha₁_val : a₁ = 1 / 2 := by linarith
              have hd_val : d = -(1 / 2) - a₄ - c₂ := by linarith
              rw [hc₁, ha₁₂, ha₃₁, ha₁_val, hd_val] at r0
              have hq : a₄ ^ 2 + a₄ * c₂ + c₂ ^ 2 + 1 / 2 * c₂ - 1 / 4 = 0 := by
                linear_combination (1 / 2 : ℝ) * r0
              obtain ⟨hc₂_icc, ha₄_roots⟩ := (c₁_param_iff c₂ a₄).mpr hq
              refine Or.inr (Or.inr (Or.inl (mem_opmClassC₁_iff.mpr ⟨c₂, hc₂_icc, a₄, ha₄_roots,
                ?_⟩)))
              rw [hA_of, hc₁, ha₁₂, ha₃₁, ha₁_val, hd_val]
              ext i j
              simp only [permMatrix_mul_apply, mul_permMatrix_apply]
              fin_cases i <;> fin_cases j <;> simp <;> ring
            · -- `a₁ = -1 / 2`: `P_12 A P_13 ∈ opmClassC₂`
              have ha₁_val : a₁ = -(1 / 2) := by linarith
              have hd_val : d = 1 / 2 - a₄ - c₂ := by linarith
              rw [hc₁, ha₁₂, ha₃₁, ha₁_val, hd_val] at r0
              have hq : a₄ ^ 2 + a₄ * c₂ + c₂ ^ 2 - 1 / 2 * c₂ - 1 / 4 = 0 := by
                linear_combination (1 / 2 : ℝ) * r0
              obtain ⟨hc₂_icc, ha₄_roots⟩ := (c₂_param_iff c₂ a₄).mpr hq
              refine Or.inr (Or.inr (Or.inr (mem_opmClassC₂_iff.mpr ⟨c₂, hc₂_icc, a₄, ha₄_roots,
                ?_⟩)))
              rw [hA_of, hc₁, ha₁₂, ha₃₁, ha₁_val, hd_val]
              ext i j
              simp only [permMatrix_mul_apply, mul_permMatrix_apply]
              fin_cases i <;> fin_cases j <;> simp <;> ring
    · -- `c₁ ≠ 0`: `a₃ = a₁` and `a₄ = a₁`
      have ha₃₁ : a₃ = a₁ := (hc₁_a₃.resolve_left hc₁).symm
      have ha₄₁ : a₄ = a₁ := (hc₁_a₄.resolve_left hc₁).symm
      by_cases hc₂ : c₂ = 0
      · -- Case `c₁ ≠ 0, c₂ = 0`: `d = 0`, `A` is OPM
        have hd : d = 0 := by
          rw [hc₂, ha₃₁, ha₄₁] at c0 c1
          have hmul : (-2 * c₁) * d = 0 := by linear_combination c0 - c1
          exact (mul_eq_zero.mp hmul).resolve_left (by intro h; apply hc₁; linarith)
        refine Or.inl ((isOrthogonalPermutative_iff A).mpr ⟨hOrth, ?_⟩)
        rw [hA_of, hc₂, hd, ha₃₁, ha₄₁]
        refine isPermutative_of_row_perm_zero _
          ![1, permFour1342, permFour1324, permFour123] fun i j ↦ ?_
        fin_cases i <;> fin_cases j <;> simp
      · -- Case `c₁ ≠ 0, c₂ ≠ 0`: `a₂ = a₃ = a₄ = a₁` and `d = 0`, `A` is OPM
        have ha₂₁ : a₂ = a₁ := (hc₂_or.resolve_left hc₂).trans ha₃₁
        have hd : d = 0 := by
          rw [ha₂₁, ha₃₁, ha₄₁] at r1 r3
          have hmul : (2 * c₂) * d = 0 := by linear_combination r1 - r3
          exact (mul_eq_zero.mp hmul).resolve_left (by intro h; apply hc₂; linarith)
        refine Or.inl ((isOrthogonalPermutative_iff A).mpr ⟨hOrth, ?_⟩)
        rw [hA_of, hd, ha₂₁, ha₃₁, ha₄₁]
        refine isPermutative_of_row_perm_zero _
          ![1, permFour13_24, permFour1324, permFour12] fun i j ↦ ?_
        fin_cases i <;> fin_cases j <;> simp
  · rintro (hOPM | ⟨s, X, hs, hX, hPAQ⟩ | (hC₁ | hC₂))
    · exact hOPM.mem_orthogonalGroup
    · refine orth_of_permFour12_mul_permFour13_orth ?_
      rw [hPAQ, blockOneThree_mem_orthogonalGroup_iff]
      exact ⟨sq_eq_one_iff.mpr hs, hX.mem_orthogonalGroup⟩
    · exact orth_of_permFour12_mul_permFour13_orth (mem_orthogonalGroup_of_mem_opmClassC₁ hC₁)
    · exact orth_of_permFour12_mul_permFour13_orth (mem_orthogonalGroup_of_mem_opmClassC₂ hC₂)

/-- **Structural dichotomy for orthogonal matrices in `L_1 ⊕ L_3 ⊕ L_4`**: if
`A ∈ permSubspaceL ℝ 0 ⊔ permSubspaceL ℝ 2 ⊔ permSubspaceL ℝ 3` is orthogonal, then either `A` is
an orthogonal permutative matrix or there exist `P, Q ∈ permMatrices (Fin 4) ℝ`, a sign
`s ∈ {1, -1}`, and an order-`3` orthogonal permutative matrix `X` such that either
`P * A * Q = blockOneThree s X` or
`hadamardFour ℝ * (P * A * Q) * hadamardFour ℝ = blockOneThree s X`. -/
theorem thm_subspace_L1_L3_L4 {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : A ∈ permSubspaceL ℝ 0 ⊔ permSubspaceL ℝ 2 ⊔ permSubspaceL ℝ 3)
    (hOrth : A ∈ Matrix.orthogonalGroup (Fin 4) ℝ) :
    A.IsOrthogonalPermutative ∨
      ∃ P ∈ permMatrices (Fin 4) ℝ, ∃ Q ∈ permMatrices (Fin 4) ℝ,
        ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
          ∃ X : Matrix (Fin 3) (Fin 3) ℝ, X.IsOrthogonalPermutative ∧
            (P * A * Q = blockOneThree s X ∨
              hadamardFour ℝ * (P * A * Q) * hadamardFour ℝ = blockOneThree s X) := by
  rcases (mem_permSubspaceL_zero_two_three_orthogonal_iff hA).mp hOrth with
    hOPM | ⟨s, X, hs, hX, hPAQ⟩ | (hC₁ | hC₂)
  · exact Or.inl hOPM
  · exact Or.inr ⟨permFour12.permMatrix ℝ, permMatrix_mem_permMatrices _,
      permFour13.permMatrix ℝ, permMatrix_mem_permMatrices _, s, hs, X, hX, Or.inl hPAQ⟩
  · obtain ⟨M₁, hM₁, hconj⟩ := (hadamardFour_conj_of_mem_opmClassC₁ hC₁).2.1
    exact Or.inr ⟨permFour12.permMatrix ℝ, permMatrix_mem_permMatrices _,
      permFour13.permMatrix ℝ, permMatrix_mem_permMatrices _, 1, Or.inl rfl, M₁,
      isOrthogonalPermutative_of_mem_opmClassCBar₁ hM₁, Or.inr hconj⟩
  · obtain ⟨N₂, hN₂, hconj⟩ := (hadamardFour_conj_of_mem_opmClassC₂ hC₂).2.1
    exact Or.inr ⟨permFour12.permMatrix ℝ, permMatrix_mem_permMatrices _,
      permFour13.permMatrix ℝ, permMatrix_mem_permMatrices _, -1, Or.inr rfl, N₂,
      isOrthogonalPermutative_of_mem_opmClassCBar₂ hN₂, Or.inr hconj⟩

/-- Irredundancy witness for the Hadamard-conjugation branch of `thm_subspace_L1_L3_L4`: there
exists an orthogonal matrix `A ∈ permSubspaceL ℝ 0 ⊔ permSubspaceL ℝ 2 ⊔ permSubspaceL ℝ 3` (at
`c₂ = 1 / 3, a₄ = -1 / 6` in `opmClassC₁`) that is neither permutative nor permutation-equivalent
to any `(1, 3)` or `(2, 2)` block direct sum. -/
theorem exists_mem_permSubspaceL_zero_two_three_not_opm_not_block :
    ∃ A ∈ permSubspaceL ℝ 0 ⊔ permSubspaceL ℝ 2 ⊔ permSubspaceL ℝ 3,
      A ∈ Matrix.orthogonalGroup (Fin 4) ℝ ∧
        ¬ A.IsPermutative ∧
        (∀ P ∈ permMatrices (Fin 4) ℝ, ∀ Q ∈ permMatrices (Fin 4) ℝ,
          (∀ (s : ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ), P * A * Q ≠ blockOneThree s X) ∧
          (∀ U V : Matrix (Fin 2) (Fin 2) ℝ, P * A * Q ≠ blockTwoTwo U V)) := by
  let M₀ : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![-(1 / 2), 1 / 2, 1 / 2, 1 / 2], ![1 / 2, -(1 / 6), 5 / 6, -(1 / 6)],
      ![1 / 2, -(1 / 6), -(1 / 6), 5 / 6], ![1 / 2, 5 / 6, -(1 / 6), -(1 / 6)]]
  have hM₀_mem : M₀ ∈ opmClassC₁ := by
    obtain ⟨hc₂, ha₄⟩ := (c₁_param_iff (1 / 3) (-(1 / 6))).mpr (by norm_num)
    refine mem_opmClassC₁_iff.mpr ⟨1 / 3, hc₂, -(1 / 6), ha₄, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M₀] <;> norm_num
  obtain ⟨hM₀_orth, _, _, hA_mem⟩ := hadamardFour_conj_of_mem_opmClassC₁ hM₀_mem
  let A : Matrix (Fin 4) (Fin 4) ℝ :=
    permFour12.permMatrix ℝ * M₀ * permFour13.permMatrix ℝ
  have hA_orth : A ∈ Matrix.orthogonalGroup (Fin 4) ℝ :=
    Submonoid.mul_mem _
      (Submonoid.mul_mem _ (permMatrix_mem_orthogonalGroup ℝ _) hM₀_orth)
      (permMatrix_mem_orthogonalGroup ℝ _)
  have hA_nz : ∀ i j : Fin 4, A i j ≠ 0 := by
    intro i j
    simp only [A, permMatrix_mul_apply, mul_permMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [M₀]
  have hA_not_perm : ¬ A.IsPermutative := by
    intro hPerm
    obtain ⟨σ, hσ⟩ := (isPermutative_iff A).mp hPerm 1 0
    have h00 : A 0 0 = 5 / 6 := by simp [A, permMatrix_mul_apply, mul_permMatrix_apply, M₀]
    have hval := (hσ 0).symm.trans h00
    have hrow1 : ∀ k : Fin 4, A 1 k ≠ 5 / 6 := by
      intro k
      fin_cases k <;> simp [A, permMatrix_mul_apply, mul_permMatrix_apply, M₀] <;> norm_num
    exact hrow1 (σ 0) hval
  refine ⟨A, hA_mem, hA_orth, hA_not_perm, fun P hP Q hQ ↦ ?_⟩
  obtain ⟨σ, rfl⟩ := mem_permMatrices_iff.mp hP
  obtain ⟨τ, rfl⟩ := mem_permMatrices_iff.mp hQ
  have h03_nz : (σ.permMatrix ℝ * A * τ.permMatrix ℝ) 0 3 ≠ 0 := by
    simp only [mul_permMatrix_apply, permMatrix_mul_apply]
    exact hA_nz _ _
  refine ⟨fun s X heq ↦ h03_nz ?_, fun U V heq ↦ h03_nz ?_⟩
  · rw [heq]; exact blockOneThree_apply_zero_succ s X 2
  · rw [heq, blockTwoTwo_eq_of]; rfl

end ExceptionalSubspaceClassification

/-! ### 3. Symmetric 7-permutation matrix `conclusionMatrixM` in `L_1 ⊕ L_2 ⊕ L_5` -/

section ConclusionMatrix

/-- Explicit 7-permutation decomposition of `conclusionMatrixM K` in `L_1 ⊕ L_2 ⊕ L_5`. -/
theorem conclusionMatrixM_eq_linComb (K : Type*) [Field K] :
    conclusionMatrixM K =
      (1 / 11 : K) • permFour12.permMatrix K +
        (7 / 11 : K) • permFour34.permMatrix K -
        (1 / 11 : K) • permFour13_24.permMatrix K +
        (4 / 11 : K) • permFour14_23.permMatrix K +
        (9 / 11 : K) • permFour24.permMatrix K -
        (3 / 11 : K) • permFour12_34.permMatrix K -
        (6 / 11 : K) • permFour23.permMatrix K := by
  have hlin := permBasisB_linComb_eq (1 / 11 : K) (7 / 11) (-(1 / 11)) (4 / 11)
    (9 / 11) (-(3 / 11)) 0 0 0 (-(6 / 11))
  simp only [zero_smul, add_zero, neg_smul, ← sub_eq_add_neg] at hlin
  rw [hlin, conclusionMatrixM_eq_of]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Over any field `K`, `conclusionMatrixM K` belongs to the 7-dimensional direct-sum subspace
`permSubspaceL K 0 ⊔ permSubspaceL K 1 ⊔ permSubspaceL K 4` (`L_1 ⊕ L_2 ⊕ L_5`). -/
theorem conclusionMatrixM_mem_subspace_L1_L2_L5 (K : Type*) [Field K] :
    conclusionMatrixM K ∈ permSubspaceL K 0 ⊔ permSubspaceL K 1 ⊔ permSubspaceL K 4 := by
  have heq : conclusionMatrixM K =
      ((1 / 11 : K) • permFour12.permMatrix K +
        (7 / 11 : K) • permFour34.permMatrix K +
        (-(1 / 11 : K)) • permFour13_24.permMatrix K +
        (4 / 11 : K) • permFour14_23.permMatrix K) +
      ((9 / 11 : K) • permFour24.permMatrix K +
        (-(3 / 11 : K)) • permFour12_34.permMatrix K) +
      (-(6 / 11 : K)) • permFour23.permMatrix K := by
    rw [conclusionMatrixM_eq_linComb]
    simp [neg_smul, sub_eq_add_neg, add_assoc]
  rw [heq]
  exact Submodule.add_mem_sup
    (Submodule.add_mem_sup
      (mem_permSubspaceL_zero_iff.mpr ⟨1 / 11, 7 / 11, -(1 / 11), 4 / 11, rfl⟩)
      (mem_permSubspaceL_one_iff.mpr ⟨9 / 11, -(3 / 11), rfl⟩))
    (mem_permSubspaceL_four_iff.mpr ⟨-(6 / 11), rfl⟩)

/-- Over any field `K`, `conclusionMatrixM K` belongs to `Matrix.permSpan (Fin 4) K`. -/
theorem conclusionMatrixM_mem_permSpan (K : Type*) [Field K] :
    conclusionMatrixM K ∈ permSpan (Fin 4) K :=
  (sup_le (sup_le (permSubspaceL_le_permSpan K 0) (permSubspaceL_le_permSpan K 1))
    (permSubspaceL_le_permSpan K 4)) (conclusionMatrixM_mem_subspace_L1_L2_L5 K)

/-- `conclusionMatrixM K` equals its own transpose over any division ring `K`. -/
@[simp]
theorem conclusionMatrixM_transpose (K : Type*) [DivisionRing K] :
    (conclusionMatrixM K)ᵀ = conclusionMatrixM K := by
  rw [conclusionMatrixM_eq_of]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `conclusionMatrixM K` is symmetric over any division ring `K`. -/
theorem conclusionMatrixM_isSymm (K : Type*) [DivisionRing K] :
    (conclusionMatrixM K).IsSymm :=
  conclusionMatrixM_transpose K

/-- Over any field `K` with `(11 : K) ≠ 0`, `conclusionMatrixM K` belongs to
`Matrix.orthogonalGroup (Fin 4) K`. -/
theorem conclusionMatrixM_mem_orthogonalGroup {K : Type*} [Field K] (h11 : (11 : K) ≠ 0) :
    conclusionMatrixM K ∈ Matrix.orthogonalGroup (Fin 4) K := by
  rw [mem_orthogonalGroup_iff, conclusionMatrixM_transpose, conclusionMatrixM_eq_of]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;>
    · field_simp [h11]; ring

/-- Real specialization: `conclusionMatrixM ℝ ∈ Matrix.orthogonalGroup (Fin 4) ℝ`. -/
theorem conclusionMatrixM_mem_orthogonalGroup_real :
    conclusionMatrixM ℝ ∈ Matrix.orthogonalGroup (Fin 4) ℝ :=
  conclusionMatrixM_mem_orthogonalGroup (by norm_num)

/-- Rational specialization: `conclusionMatrixM ℚ ∈ Matrix.orthogonalGroup (Fin 4) ℚ`. -/
theorem conclusionMatrixM_mem_orthogonalGroup_rat :
    conclusionMatrixM ℚ ∈ Matrix.orthogonalGroup (Fin 4) ℚ :=
  conclusionMatrixM_mem_orthogonalGroup (by norm_num)

/-- `conclusionMatrixM ℝ` is not permutative. -/
theorem not_isPermutative_conclusionMatrixM :
    ¬ (conclusionMatrixM ℝ).IsPermutative := by
  intro hPerm
  obtain ⟨σ, hσ⟩ := (isPermutative_iff _).mp hPerm 0 1
  have h11 : conclusionMatrixM ℝ 1 1 = 7 / 11 := by
    rw [conclusionMatrixM_eq_of]; norm_num
  have hval := (hσ 1).symm.trans h11
  have hrow0 : ∀ k : Fin 4, conclusionMatrixM ℝ 0 k ≠ 7 / 11 := by
    intro k
    fin_cases k <;> rw [conclusionMatrixM_eq_of] <;> norm_num
  exact hrow0 (σ 1) hval

/-- `conclusionMatrixM ℝ` is not an orthogonal permutative matrix. -/
theorem not_isOrthogonalPermutative_conclusionMatrixM :
    ¬ (conclusionMatrixM ℝ).IsOrthogonalPermutative :=
  fun h ↦ not_isPermutative_conclusionMatrixM h.isPermutative

private lemma conclusionMatrixM_apply_ne_zero (i j : Fin 4) :
    conclusionMatrixM ℝ i j ≠ 0 := by
  fin_cases i <;> fin_cases j <;> rw [conclusionMatrixM_eq_of] <;> norm_num

/-- No permutation equivalence `P * conclusionMatrixM ℝ * Q` (`P, Q ∈ permMatrices (Fin 4) ℝ`) is a
`(1, 3)` block direct sum `blockOneThree s X`. -/
theorem perm_mul_conclusionMatrixM_ne_blockOneThree
    {P Q : Matrix (Fin 4) (Fin 4) ℝ}
    (hP : P ∈ permMatrices (Fin 4) ℝ) (hQ : Q ∈ permMatrices (Fin 4) ℝ)
    (s : ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ) :
    P * conclusionMatrixM ℝ * Q ≠ blockOneThree s X := by
  obtain ⟨σ, rfl⟩ := mem_permMatrices_iff.mp hP
  obtain ⟨τ, rfl⟩ := mem_permMatrices_iff.mp hQ
  intro heq
  have h03 := congrFun (congrFun heq 0) 3
  simp only [mul_permMatrix_apply, permMatrix_mul_apply] at h03
  exact conclusionMatrixM_apply_ne_zero _ _
    (h03.trans (blockOneThree_apply_zero_succ s X 2))

/-- No permutation equivalence `P * conclusionMatrixM ℝ * Q` (`P, Q ∈ permMatrices (Fin 4) ℝ`) is a
`(2, 2)` block direct sum `blockTwoTwo U V`. -/
theorem perm_mul_conclusionMatrixM_ne_blockTwoTwo
    {P Q : Matrix (Fin 4) (Fin 4) ℝ}
    (hP : P ∈ permMatrices (Fin 4) ℝ) (hQ : Q ∈ permMatrices (Fin 4) ℝ)
    (U V : Matrix (Fin 2) (Fin 2) ℝ) :
    P * conclusionMatrixM ℝ * Q ≠ blockTwoTwo U V := by
  obtain ⟨σ, rfl⟩ := mem_permMatrices_iff.mp hP
  obtain ⟨τ, rfl⟩ := mem_permMatrices_iff.mp hQ
  intro heq
  have h03 := congrFun (congrFun heq 0) 3
  simp only [mul_permMatrix_apply, permMatrix_mul_apply, blockTwoTwo_eq_of] at h03
  exact conclusionMatrixM_apply_ne_zero _ _ h03

private def hSignVec : Fin 3 → Fin 4 → ℤ
  | 0 => ![1, -1, 1, -1]
  | 1 => ![1, 1, -1, -1]
  | 2 => ![1, -1, -1, 1]

private lemma hSign_dot_perm_cases (σ : Equiv.Perm (Fin 4)) :
    ∃ π : Equiv.Perm (Fin 3), ∀ a b : Fin 3,
      ((∑ i : Fin 4, hSignVec a i * hSignVec b (σ i)) = 4 ∨
        (∑ i : Fin 4, hSignVec a i * hSignVec b (σ i)) = -4 ↔ π a = b) ∧
      (π a ≠ b → ∑ i : Fin 4, hSignVec a i * hSignVec b (σ i) = 0) := by
  revert σ
  decide

private lemma hadamardFour_succ_apply (a : Fin 3) (i : Fin 4) :
    hadamardFour ℝ a.succ i = (2 : ℝ)⁻¹ * (hSignVec a i : ℝ) := by
  rw [hadamardFour_eq]
  fin_cases a <;> fin_cases i <;> simp [hSignVec]

private lemma hadamardFour_apply_succ (i : Fin 4) (b : Fin 3) :
    hadamardFour ℝ i b.succ = (2 : ℝ)⁻¹ * (hSignVec b i : ℝ) := by
  rw [← hadamardFour_transpose, transpose_apply, hadamardFour_succ_apply]

private lemma hadamardFour_conj_permMatrix_block (σ : Equiv.Perm (Fin 4)) :
    ∃ (D : Matrix (Fin 3) (Fin 3) ℝ) (π : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℝ),
      hadamardFour ℝ * σ.permMatrix ℝ * hadamardFour ℝ = blockOneThree 1 D ∧
      (∀ a : Fin 3, ε a ^ 2 = 1) ∧
      (∀ a b : Fin 3, D a b = if π a = b then ε a else 0) := by
  have hrow : ∀ i : Fin 4, ∑ j : Fin 4, σ.permMatrix ℝ i j = 1 := fun _ ↦ by simp
  have hcol : ∀ j : Fin 4, ∑ i : Fin 4, σ.permMatrix ℝ i j = 1 := fun j ↦ by
    rw [Finset.sum_eq_single (σ⁻¹ j)]
    · simp
    · intro i _ hne
      have hσ : σ i ≠ j := fun h ↦ hne (by simp [← h])
      simp [hσ]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  let D : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun a b ↦ (hadamardFour ℝ * σ.permMatrix ℝ * hadamardFour ℝ) a.succ b.succ
  have hblock : hadamardFour ℝ * σ.permMatrix ℝ * hadamardFour ℝ = blockOneThree 1 D :=
    hadamardFour_mul_mul_hadamardFour_eq_blockOneThree_of_row_col_sum hrow hcol
  obtain ⟨π, hπ⟩ := hSign_dot_perm_cases σ
  have hD_eval (a b : Fin 3) :
      D a b = (4 : ℝ)⁻¹ * ((∑ i : Fin 4, hSignVec a i * hSignVec b (σ i) : ℤ) : ℝ) := by
    change (hadamardFour ℝ * σ.permMatrix ℝ * hadamardFour ℝ) a.succ b.succ = _
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    have hcol_perm (i : Fin 4) :
        (σ.permMatrix ℝ * hadamardFour ℝ) i b.succ = (2 : ℝ)⁻¹ * (hSignVec b (σ i) : ℝ) := by
      rw [permMatrix_mul_apply, hadamardFour_apply_succ]
    simp_rw [hcol_perm, hadamardFour_succ_apply]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  let ε : Fin 3 → ℝ := fun a ↦ D a (π a)
  refine ⟨D, π, ε, hblock, fun a ↦ ?_, fun a b ↦ ?_⟩
  · have h4 : (∑ i : Fin 4, hSignVec a i * hSignVec (π a) (σ i)) = 4 ∨
        (∑ i : Fin 4, hSignVec a i * hSignVec (π a) (σ i)) = -4 :=
      (hπ a (π a)).1.mpr rfl
    dsimp only [ε]
    rw [hD_eval a (π a)]
    rcases h4 with h | h <;> · rw [h]; norm_num
  · by_cases hab : π a = b
    · subst hab; simp [ε]
    · simp only [hab, ↓reduceIte]
      rw [hD_eval, (hπ a b).2 hab]
      norm_num

private noncomputable def conclusionCoreThree : Matrix (Fin 3) (Fin 3) ℝ :=
  (11 : ℝ)⁻¹ • Matrix.of ![![7, -6, 6], ![-6, 2, 9], ![6, 9, 2]]

private lemma hadamardFour_conj_conclusionMatrixM :
    hadamardFour ℝ * conclusionMatrixM ℝ * hadamardFour ℝ =
      blockOneThree (1 : ℝ) conclusionCoreThree := by
  rw [hadamardFour_eq, conclusionMatrixM_eq_of, blockOneThree_eq_of]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [conclusionCoreThree, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

private lemma hadamardFour_conj_perm_mul_conclusionMatrixM_structure
    {P Q : Matrix (Fin 4) (Fin 4) ℝ}
    (hP : P ∈ permMatrices (Fin 4) ℝ) (hQ : Q ∈ permMatrices (Fin 4) ℝ) :
    ∃ (Y : Matrix (Fin 3) (Fin 3) ℝ) (π₁ π₂ : Equiv.Perm (Fin 3)),
      hadamardFour ℝ * (P * conclusionMatrixM ℝ * Q) * hadamardFour ℝ = blockOneThree 1 Y ∧
      ∀ a b : Fin 3, (Y a b) ^ 2 = (conclusionCoreThree (π₁ a) (π₂ b)) ^ 2 := by
  obtain ⟨σ₁, rfl⟩ := mem_permMatrices_iff.mp hP
  obtain ⟨σ₂, rfl⟩ := mem_permMatrices_iff.mp hQ
  obtain ⟨D₁, π₁, ε₁, hD₁, hε₁, hD₁_eq⟩ := hadamardFour_conj_permMatrix_block σ₁
  obtain ⟨D₂', π₂, ε₂, hD₂', hε₂, hD₂'_eq⟩ := hadamardFour_conj_permMatrix_block σ₂⁻¹
  have hQ_tr : (σ₂⁻¹).permMatrix ℝ = (σ₂.permMatrix ℝ)ᵀ := by
    ext i j
    simp [Equiv.eq_symm_apply, eq_comm]
  have hD₂ : hadamardFour ℝ * σ₂.permMatrix ℝ * hadamardFour ℝ = blockOneThree 1 D₂'ᵀ := by
    have htr := congrArg Matrix.transpose hD₂'
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hadamardFour_transpose, hQ_tr,
      transpose_transpose, ← Matrix.mul_assoc, blockOneThree_transpose] at htr
    exact htr
  have hH_inv := hadamardFour_mul_self (K := ℝ) (by norm_num)
  have hfactor :
      hadamardFour ℝ * (σ₁.permMatrix ℝ * conclusionMatrixM ℝ * σ₂.permMatrix ℝ) * hadamardFour ℝ =
        (hadamardFour ℝ * σ₁.permMatrix ℝ * hadamardFour ℝ) *
          (hadamardFour ℝ * conclusionMatrixM ℝ * hadamardFour ℝ) *
          (hadamardFour ℝ * σ₂.permMatrix ℝ * hadamardFour ℝ) := by
    calc _ = hadamardFour ℝ * σ₁.permMatrix ℝ * (hadamardFour ℝ * hadamardFour ℝ) *
            conclusionMatrixM ℝ * (hadamardFour ℝ * hadamardFour ℝ) * σ₂.permMatrix ℝ *
            hadamardFour ℝ := by
          rw [hH_inv]
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [hfactor, hD₁, hadamardFour_conj_conclusionMatrixM, hD₂, blockOneThree_mul, blockOneThree_mul,
    mul_one, mul_one]
  refine ⟨D₁ * conclusionCoreThree * D₂'ᵀ, π₁, π₂, rfl, fun a b ↦ ?_⟩
  have hD₁_row : (D₁ * conclusionCoreThree) a (π₂ b) =
      ε₁ a * conclusionCoreThree (π₁ a) (π₂ b) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (π₁ a)]
    · simp [hD₁_eq]
    · intro k _ hk; simp [hD₁_eq, Ne.symm hk]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hprod : (D₁ * conclusionCoreThree * D₂'ᵀ) a b =
      ε₁ a * conclusionCoreThree (π₁ a) (π₂ b) * ε₂ b := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (π₂ b)]
    · simp [transpose_apply, hD₂'_eq, hD₁_row]
    · intro k _ hk; simp [transpose_apply, hD₂'_eq, Ne.symm hk]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hprod]
  calc (ε₁ a * conclusionCoreThree (π₁ a) (π₂ b) * ε₂ b) ^ 2
      = ε₁ a ^ 2 * conclusionCoreThree (π₁ a) (π₂ b) ^ 2 * ε₂ b ^ 2 := by ring
    _ = conclusionCoreThree (π₁ a) (π₂ b) ^ 2 := by rw [hε₁ a, hε₂ b]; ring

/-- For all `P, Q ∈ permMatrices (Fin 4) ℝ`, `hadamardFour ℝ * (P * conclusionMatrixM ℝ * Q) *
hadamardFour ℝ` never equals `blockOneThree s X` for any permutative `3 × 3` matrix `X`. -/
theorem hadamardFour_conj_perm_mul_conclusionMatrixM_ne_blockOneThree_of_isPermutative
    {P Q : Matrix (Fin 4) (Fin 4) ℝ}
    (hP : P ∈ permMatrices (Fin 4) ℝ) (hQ : Q ∈ permMatrices (Fin 4) ℝ)
    (s : ℝ) {X : Matrix (Fin 3) (Fin 3) ℝ} (hX : X.IsPermutative) :
    hadamardFour ℝ * (P * conclusionMatrixM ℝ * Q) * hadamardFour ℝ ≠ blockOneThree s X := by
  obtain ⟨Y, π₁, π₂, hblock, hY_sq⟩ :=
    hadamardFour_conj_perm_mul_conclusionMatrixM_structure hP hQ
  intro heq
  have hXY : ∀ a b : Fin 3, X a b = Y a b := fun a b ↦ by
    have := congrFun (congrFun (heq.symm.trans hblock) a.succ) b.succ
    simpa only [blockOneThree_apply_succ_succ] using this
  obtain ⟨τ, hτ⟩ := (isPermutative_iff X).mp hX (π₁.symm 0) (π₁.symm 1)
  have hentry := hτ (π₂.symm 2)
  rw [hXY, hXY] at hentry
  have hsq_eq : (Y (π₁.symm 1) (π₂.symm 2)) ^ 2 = (Y (π₁.symm 0) (τ (π₂.symm 2))) ^ 2 :=
    congrArg (· ^ 2) hentry
  rw [hY_sq, hY_sq, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply] at hsq_eq
  have hlhs : (conclusionCoreThree 1 2) ^ 2 = 81 / 121 := by
    simp [conclusionCoreThree]; norm_num
  rw [hlhs] at hsq_eq
  have hrhs : ∀ k : Fin 3, (conclusionCoreThree 0 k) ^ 2 ≠ 81 / 121 := by
    intro k
    fin_cases k <;> simp [conclusionCoreThree] <;> norm_num
  exact hrhs (π₂ (τ (π₂.symm 2))) hsq_eq.symm

/-- For all `P, Q ∈ permMatrices (Fin 4) ℝ`, `hadamardFour ℝ * (P * conclusionMatrixM ℝ * Q) *
hadamardFour ℝ` never equals `blockOneThree s X` for any order-`3` OPM `X`. -/
theorem hadamardFour_conj_perm_mul_conclusionMatrixM_ne_blockOneThree_of_isOrthogonalPermutative
    {P Q : Matrix (Fin 4) (Fin 4) ℝ}
    (hP : P ∈ permMatrices (Fin 4) ℝ) (hQ : Q ∈ permMatrices (Fin 4) ℝ)
    (s : ℝ) {X : Matrix (Fin 3) (Fin 3) ℝ} (hX : X.IsOrthogonalPermutative) :
    hadamardFour ℝ * (P * conclusionMatrixM ℝ * Q) * hadamardFour ℝ ≠ blockOneThree s X :=
  hadamardFour_conj_perm_mul_conclusionMatrixM_ne_blockOneThree_of_isPermutative
    hP hQ s hX.isPermutative

/-- For all `P, Q ∈ permMatrices (Fin 4) ℝ` and all `U, V : Matrix (Fin 2) (Fin 2) ℝ`,
`hadamardFour ℝ * (P * conclusionMatrixM ℝ * Q) * hadamardFour ℝ ≠ blockTwoTwo U V`. -/
theorem hadamardFour_conj_perm_mul_conclusionMatrixM_ne_blockTwoTwo
    {P Q : Matrix (Fin 4) (Fin 4) ℝ}
    (hP : P ∈ permMatrices (Fin 4) ℝ) (hQ : Q ∈ permMatrices (Fin 4) ℝ)
    (U V : Matrix (Fin 2) (Fin 2) ℝ) :
    hadamardFour ℝ * (P * conclusionMatrixM ℝ * Q) * hadamardFour ℝ ≠ blockTwoTwo U V := by
  obtain ⟨Y, π₁, π₂, hblock, hY_sq⟩ :=
    hadamardFour_conj_perm_mul_conclusionMatrixM_structure hP hQ
  intro heq
  have h12 := congrFun (congrFun (hblock.symm.trans heq) 1) 2
  have hlhs : blockOneThree (1 : ℝ) Y 1 2 = Y 0 1 :=
    blockOneThree_apply_succ_succ 1 Y 0 1
  have hrhs : blockTwoTwo U V 1 2 = 0 := by rw [blockTwoTwo_eq_of]; rfl
  have hY01 : Y 0 1 = 0 := hlhs.symm.trans (h12.trans hrhs)
  have hsq0 : (conclusionCoreThree (π₁ 0) (π₂ 1)) ^ 2 = 0 := by
    rw [← hY_sq 0 1, hY01, sq_eq_zero_iff]
  have hcore_nz : ∀ a b : Fin 3, (conclusionCoreThree a b) ^ 2 ≠ 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [conclusionCoreThree]
  exact hcore_nz (π₁ 0) (π₂ 1) hsq0

/-- **Absence of combinatorial OPM structures for `conclusionMatrixM ℝ`**: `conclusionMatrixM ℝ` is
a symmetric orthogonal matrix in `L_1 ⊕ L_2 ⊕ L_5` that is neither permutative nor permutation- or
Hadamard-equivalent to any `(1, 3)` or `(2, 2)` block direct sum of OPMs. -/
theorem conclusionMatrixM_no_combinatorial_structure :
    conclusionMatrixM ℝ ∈ permSubspaceL ℝ 0 ⊔ permSubspaceL ℝ 1 ⊔ permSubspaceL ℝ 4 ∧
      conclusionMatrixM ℝ ∈ Matrix.orthogonalGroup (Fin 4) ℝ ∧
      ¬ (conclusionMatrixM ℝ).IsPermutative ∧
      ¬ (conclusionMatrixM ℝ).IsOrthogonalPermutative ∧
      (∀ P ∈ permMatrices (Fin 4) ℝ, ∀ Q ∈ permMatrices (Fin 4) ℝ,
        (∀ (s : ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ),
          P * conclusionMatrixM ℝ * Q ≠ blockOneThree s X) ∧
        (∀ U V : Matrix (Fin 2) (Fin 2) ℝ,
          P * conclusionMatrixM ℝ * Q ≠ blockTwoTwo U V) ∧
        (∀ (s : ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ), X.IsOrthogonalPermutative →
          hadamardFour ℝ * (P * conclusionMatrixM ℝ * Q) * hadamardFour ℝ ≠ blockOneThree s X) ∧
        (∀ U V : Matrix (Fin 2) (Fin 2) ℝ,
          hadamardFour ℝ * (P * conclusionMatrixM ℝ * Q) * hadamardFour ℝ ≠ blockTwoTwo U V)) :=
  ⟨conclusionMatrixM_mem_subspace_L1_L2_L5 ℝ,
    conclusionMatrixM_mem_orthogonalGroup_real,
    not_isPermutative_conclusionMatrixM,
    not_isOrthogonalPermutative_conclusionMatrixM,
    fun _ hP _ hQ ↦
      ⟨perm_mul_conclusionMatrixM_ne_blockOneThree hP hQ,
        perm_mul_conclusionMatrixM_ne_blockTwoTwo hP hQ,
        fun s _ hX ↦
          hadamardFour_conj_perm_mul_conclusionMatrixM_ne_blockOneThree_of_isOrthogonalPermutative
            hP hQ s hX,
        hadamardFour_conj_perm_mul_conclusionMatrixM_ne_blockTwoTwo hP hQ⟩⟩

end ConclusionMatrix

/-! ### 4. Section 3 summary across single, pair, triple, and quadruple subspaces -/

section Section3Summary

private lemma sup_swap_left_permSubspaceL (R : Type*) [Ring R] (i j k : Fin 5) :
    permSubspaceL R i ⊔ permSubspaceL R j ⊔ permSubspaceL R k =
      permSubspaceL R j ⊔ permSubspaceL R i ⊔ permSubspaceL R k := by
  rw [sup_comm (permSubspaceL R i) (permSubspaceL R j)]

private lemma sup_rot_permSubspaceL (R : Type*) [Ring R] (i j k : Fin 5) :
    permSubspaceL R i ⊔ permSubspaceL R j ⊔ permSubspaceL R k =
      permSubspaceL R k ⊔ permSubspaceL R i ⊔ permSubspaceL R j := by
  rw [sup_comm (permSubspaceL R i ⊔ permSubspaceL R j) (permSubspaceL R k), ← sup_assoc]

/-- **Section 3 summary for arbitrary triples `L_i ⊕ L_j ⊕ L_k`**: for all `i, j, k : Fin 5`
with `{i, j, k} ≠ {0, 1, 4}` (`L_1 ⊕ L_2 ⊕ L_5`), every orthogonal matrix `A` in
`permSubspaceL ℝ i ⊔ permSubspaceL ℝ j ⊔ permSubspaceL ℝ k` either is an orthogonal permutative
matrix or admits `P, Q ∈ permMatrices (Fin 4) ℝ`, `s ∈ {1, -1}`, and an order-`3` orthogonal
permutative matrix `B` such that `P * A * Q = blockOneThree s B` or
`hadamardFour ℝ * (P * A * Q) * hadamardFour ℝ = blockOneThree s B`. -/
theorem subspace_summary_triple_real {i j k : Fin 5}
    (h125 : ({i, j, k} : Set (Fin 5)) ≠ {0, 1, 4})
    {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : A ∈ permSubspaceL ℝ i ⊔ permSubspaceL ℝ j ⊔ permSubspaceL ℝ k)
    (hOrth : A ∈ Matrix.orthogonalGroup (Fin 4) ℝ) :
    A.IsOrthogonalPermutative ∨
      ∃ P ∈ permMatrices (Fin 4) ℝ, ∃ Q ∈ permMatrices (Fin 4) ℝ,
        ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
          ∃ B : Matrix (Fin 3) (Fin 3) ℝ, B.IsOrthogonalPermutative ∧
            (P * A * Q = blockOneThree s B ∨
              hadamardFour ℝ * (P * A * Q) * hadamardFour ℝ = blockOneThree s B) := by
  by_cases hi0 : i = 0 ∨ j = 0 ∨ k = 0
  · have hzero : ∃ u v : Fin 5,
        permSubspaceL ℝ i ⊔ permSubspaceL ℝ j ⊔ permSubspaceL ℝ k =
          permSubspaceL ℝ 0 ⊔ permSubspaceL ℝ u ⊔ permSubspaceL ℝ v ∧
        ({0, u, v} : Set (Fin 5)) = {i, j, k} := by
      rcases hi0 with rfl | rfl | rfl
      · exact ⟨j, k, rfl, rfl⟩
      · exact ⟨i, k, sup_swap_left_permSubspaceL ℝ i 0 k, by
          ext x; simp [or_comm, or_assoc]⟩
      · exact ⟨i, j, sup_rot_permSubspaceL ℝ i j 0, by
          ext x; simp [or_comm, or_assoc]⟩
    obtain ⟨u, v, hEq, hSet⟩ := hzero
    rw [hEq] at hA
    have hSet125 : ({0, u, v} : Set (Fin 5)) ≠ {0, 1, 4} := hSet.symm ▸ h125
    by_cases hu0 : u = 0
    · subst hu0
      rw [sup_idem] at hA
      exact Or.inl (isOrthogonalPermutative_of_mem_sup_permSubspaceL_real 0 v hA hOrth)
    by_cases hv0 : v = 0
    · subst hv0
      rw [sup_comm (permSubspaceL ℝ 0 ⊔ permSubspaceL ℝ u) (permSubspaceL ℝ 0), ← sup_assoc,
        sup_idem] at hA
      exact Or.inl (isOrthogonalPermutative_of_mem_sup_permSubspaceL_real 0 u hA hOrth)
    have hu_mem : u ∈ ({1, 2, 3, 4} : Set (Fin 5)) := by
      fin_cases u <;> simp_all
    have hv_mem : v ∈ ({1, 2, 3, 4} : Set (Fin 5)) := by
      fin_cases v <;> simp_all
    by_cases huv : ({u, v} : Set (Fin 5)) = {2, 3}
    · have h23_eq : (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := by
        have hu23 : u = 2 ∨ u = 3 := by
          have := Set.ext_iff.mp huv u
          simpa using this
        have hv23 : v = 2 ∨ v = 3 := by
          have := Set.ext_iff.mp huv v
          simpa using this
        have h2 : (2 : Fin 5) = u ∨ (2 : Fin 5) = v := by
          have := Set.ext_iff.mp huv 2
          simpa using this
        have h3 : (3 : Fin 5) = u ∨ (3 : Fin 5) = v := by
          have := Set.ext_iff.mp huv 3
          simpa using this
        rcases hu23 with rfl | rfl <;> rcases hv23 with rfl | rfl <;> simp_all
      rcases h23_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact thm_subspace_L1_L3_L4 hA hOrth
      · rw [sup_assoc, sup_comm (permSubspaceL ℝ 3) (permSubspaceL ℝ 2), ← sup_assoc] at hA
        exact thm_subspace_L1_L3_L4 hA hOrth
    · have hu14 : ({u, v} : Set (Fin 5)) ≠ {1, 4} := by
        intro h14
        apply hSet125
        calc ({0, u, v} : Set (Fin 5))
            = insert 0 {u, v} := rfl
          _ = insert 0 {1, 4} := by rw [h14]
          _ = {0, 1, 4} := rfl
      exact Or.inl (isOrthogonalPermutative_of_mem_sup_permSubspaceL_zero_real
        hu_mem hv_mem hu14 huv hA hOrth)
  · simp only [not_or] at hi0
    have hi_mem : i ∈ ({1, 2, 3, 4} : Set (Fin 5)) := by fin_cases i <;> simp_all
    have hj_mem : j ∈ ({1, 2, 3, 4} : Set (Fin 5)) := by fin_cases j <;> simp_all
    have hk_mem : k ∈ ({1, 2, 3, 4} : Set (Fin 5)) := by fin_cases k <;> simp_all
    by_cases h123 : ({i, j, k} : Set (Fin 5)) = {1, 2, 3}
    · have hsub : permSubspaceL ℝ i ⊔ permSubspaceL ℝ j ⊔ permSubspaceL ℝ k ≤
          permSubspaceL ℝ 1 ⊔ permSubspaceL ℝ 2 ⊔ permSubspaceL ℝ 3 := by
        have hle : ∀ p ∈ ({i, j, k} : Set (Fin 5)), permSubspaceL ℝ p ≤
            permSubspaceL ℝ 1 ⊔ permSubspaceL ℝ 2 ⊔ permSubspaceL ℝ 3 := by
          intro p hp
          rw [h123] at hp
          rcases hp with rfl | rfl | rfl
          · exact le_sup_of_le_left le_sup_left
          · exact le_sup_of_le_left le_sup_right
          · exact le_sup_right
        exact sup_le (sup_le (hle i (by simp)) (hle j (by simp))) (hle k (by simp))
      rcases isOrthogonalPermutative_or_blockOneThree_of_mem_sup_one_two_three_real
          (hsub hA) hOrth with hOPM | ⟨s, B, hs, hB, hblk⟩
      · exact Or.inl hOPM
      · exact Or.inr ⟨1, one_mem_permMatrices, permFour12.permMatrix ℝ,
          permMatrix_mem_permMatrices _, s, hs, B, hB, Or.inl (by simpa using hblk)⟩
    · exact Or.inl (isOrthogonalPermutative_of_mem_sup₃_permSubspaceL_real
        hi_mem hj_mem hk_mem h123 hA hOrth)

/-- **Section 3 summary theorem (`L_i`, `L_i ⊕ L_j`, `L_i ⊕ L_j ⊕ L_k` with `{i,j,k} ≠ {1,2,5}`,
and `L_2 ⊕ L_3 ⊕ L_4 ⊕ L_5`)**: any real orthogonal matrix in any single subspace `L_i`, any pair
subspace `L_i ⊕ L_j`, any triple subspace `L_i ⊕ L_j ⊕ L_k` with `{i, j, k} ≠ {0, 1, 4}`
(`L_1 ⊕ L_2 ⊕ L_5`), or the quadruple subspace `L_2 ⊕ L_3 ⊕ L_4 ⊕ L_5` is either an orthogonal
permutative matrix or satisfies `P * A * Q = blockOneThree s B` or
`hadamardFour ℝ * (P * A * Q) * hadamardFour ℝ = blockOneThree s B` for some
`P, Q ∈ permMatrices (Fin 4) ℝ`, `s ∈ {1, -1}`, and an order-`3` orthogonal permutative matrix
`B`. -/
theorem subspace_summary_all_real {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA :
      (∃ i : Fin 5, A ∈ permSubspaceL ℝ i) ∨
      (∃ i j : Fin 5, A ∈ permSubspaceL ℝ i ⊔ permSubspaceL ℝ j) ∨
      (∃ i j k : Fin 5, ({i, j, k} : Set (Fin 5)) ≠ {0, 1, 4} ∧
        A ∈ permSubspaceL ℝ i ⊔ permSubspaceL ℝ j ⊔ permSubspaceL ℝ k) ∨
      A ∈ permSubspaceL ℝ 1 ⊔ permSubspaceL ℝ 2 ⊔ permSubspaceL ℝ 3 ⊔ permSubspaceL ℝ 4)
    (hOrth : A ∈ Matrix.orthogonalGroup (Fin 4) ℝ) :
    A.IsOrthogonalPermutative ∨
      ∃ P ∈ permMatrices (Fin 4) ℝ, ∃ Q ∈ permMatrices (Fin 4) ℝ,
        ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
          ∃ B : Matrix (Fin 3) (Fin 3) ℝ, B.IsOrthogonalPermutative ∧
            (P * A * Q = blockOneThree s B ∨
              hadamardFour ℝ * (P * A * Q) * hadamardFour ℝ = blockOneThree s B) := by
  rcases hA with ⟨i, hi⟩ | ⟨i, j, hij⟩ | ⟨i, j, k, h125, hijk⟩ | h2345
  · exact Or.inl (isOrthogonalPermutative_of_mem_sup_permSubspaceL_real i i
      (Submodule.mem_sup_left hi) hOrth)
  · exact Or.inl (isOrthogonalPermutative_of_mem_sup_permSubspaceL_real i j hij hOrth)
  · exact subspace_summary_triple_real h125 hijk hOrth
  · rcases isOrthogonalPermutative_or_blockOneThree_of_mem_sup₄_permSubspaceL_real h2345 hOrth with
      hOPM | ⟨s, B, hs, hB, hblk⟩
    · exact Or.inl hOPM
    · exact Or.inr ⟨1, one_mem_permMatrices, permFour12.permMatrix ℝ,
        permMatrix_mem_permMatrices _, s, hs, B, hB, Or.inl (by simpa using hblk)⟩

end Section3Summary

end Papers.arxiv_2303_06467
