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

public import PaperLib.LinearAlgebra.Matrix.Permutative.UnitarySupport
public import Papers.arxiv_2303_06467.ThreePermutations

/-!
# Pair, Triple, and Quadruple Direct-Sum Subspaces of Permutation Matrices of Order 4

Unitary-support characterization up to order `4` (with zero-row counterexample and repaired
no-zero-row/column equivalence), orthogonal permutative rigidity on pairwise direct sums
`L_i ⊕ L_j`, on non-exceptional triples `L_1 ⊕ L_i ⊕ L_j`, and on `{L_2, L_3, L_5}`,
`{L_2, L_4, L_5}`, and `{L_3, L_4, L_5}`, together with explicit rational/real counterexamples and
sharp `(1, 3)` block-direct-sum dichotomies on `L_2 ⊕ L_3 ⊕ L_4` and `L_2 ⊕ L_3 ⊕ L_4 ⊕ L_5` for
Mandal and Adhikari, *A characterization of orthogonal permutative matrices of order 4*
(`arXiv:2303.06467`), proved over characteristic-zero fields with real (`ℝ`) specializations under
standard Lean axioms.

## Main declarations

- Unitary and real-orthogonal support up to order `4`:
  `counterexample_prop_stronglyQuadrangular_zero_row`,
  `supportsUnitary_iff_isStronglyQuadrangular_of_le_four`.
- Pairwise direct-sum subspaces `L_i ⊕ L_j`:
  `isOrthogonalPermutative_of_mem_sup_permSubspaceL`,
  `isOrthogonalPermutative_of_mem_sup_permSubspaceL_real`.
- Non-exceptional triple subspaces `L_1 ⊕ L_i ⊕ L_j`:
  `isOrthogonalPermutative_of_mem_sup_permSubspaceL_zero_of_lt`,
  `isOrthogonalPermutative_of_mem_sup_permSubspaceL_zero`,
  `isOrthogonalPermutative_of_mem_sup_permSubspaceL_zero_real`,
  `counterexample_thm1_3L_ordered_pairs`.
- Triple and quadruple subspaces among `L_2, L_3, L_4, L_5`:
  `subspaceL234Counterexample`, `subspaceL234Counterexample_def`,
  `subspaceL234Counterexample_props`,
  `counterexample_subspace_L2_L3_L4`, `counterexample_subspace_L2_L3_L4_rat`,
  `isOrthogonalPermutative_of_mem_sup₃_permSubspaceL_of_lt`,
  `isOrthogonalPermutative_of_mem_sup₃_permSubspaceL`,
  `isOrthogonalPermutative_of_mem_sup₃_permSubspaceL_real`,
  `isOrthogonalPermutative_or_blockOneThree_of_mem_sup_one_two_three`,
  `isOrthogonalPermutative_or_blockOneThree_of_mem_sup_one_two_three_real`,
  `isOrthogonalPermutative_or_blockOneThree_of_mem_sup₄_permSubspaceL`,
  `isOrthogonalPermutative_or_blockOneThree_of_mem_sup₄_permSubspaceL_real`.

## Source correspondence

Corresponds to `main.tex`, Section 3 (lines 736–821):
- `\label{prop:st qua}` (line 742):
  `counterexample_prop_stronglyQuadrangular_zero_row`,
  `supportsUnitary_iff_isStronglyQuadrangular_of_le_four`.
- `\label{theorem:L_i+L_j}` (lines 746–767):
  `isOrthogonalPermutative_of_mem_sup_permSubspaceL`,
  `isOrthogonalPermutative_of_mem_sup_permSubspaceL_real`.
- `\label{thm1:3L}` (lines 774–798):
  `isOrthogonalPermutative_of_mem_sup_permSubspaceL_zero_of_lt`,
  `isOrthogonalPermutative_of_mem_sup_permSubspaceL_zero`,
  `isOrthogonalPermutative_of_mem_sup_permSubspaceL_zero_real`,
  `counterexample_thm1_3L_ordered_pairs`.
- `\label{thm2:3L}` (lines 800–810) and the `L_2 ⊕ L_3 ⊕ L_4 ⊕ L_5` theorem (lines 812–820):
  `subspaceL234Counterexample`, `subspaceL234Counterexample_props`,
  `counterexample_subspace_L2_L3_L4`, `counterexample_subspace_L2_L3_L4_rat`,
  `isOrthogonalPermutative_of_mem_sup₃_permSubspaceL_of_lt`,
  `isOrthogonalPermutative_of_mem_sup₃_permSubspaceL`,
  `isOrthogonalPermutative_of_mem_sup₃_permSubspaceL_real`,
  `isOrthogonalPermutative_or_blockOneThree_of_mem_sup_one_two_three`,
  `isOrthogonalPermutative_or_blockOneThree_of_mem_sup_one_two_three_real`,
  `isOrthogonalPermutative_or_blockOneThree_of_mem_sup₄_permSubspaceL`,
  `isOrthogonalPermutative_or_blockOneThree_of_mem_sup₄_permSubspaceL_real`.

## Formalization notes

- Proposition 3.6 (`\label{prop:st qua}`) omits the hypothesis that the `(0, 1)`-matrix has no zero
  row or column: `J_3 ⊕ [0]` (`allOnesPlusZero 3`) is strongly quadrangular of order `4` yet
  supports no unitary or real orthogonal matrix
  (`counterexample_prop_stronglyQuadrangular_zero_row`;
  repaired in `supportsUnitary_iff_isStronglyQuadrangular_of_le_four`).
- Theorem 3.8 (`\label{thm1:3L}`) writes the ordered-pair exclusion `(i, j) ∉ {(2, 5), (3, 4)}` on
  symmetric sums `L_1 ⊕ L_i ⊕ L_j`: `(5, 2)` and `(4, 3)` admit non-permutative orthogonal matrices
  (`counterexample_thm1_3L_ordered_pairs`; repaired via unordered pairs `{i, j}` in
  `isOrthogonalPermutative_of_mem_sup_permSubspaceL_zero` and `i < j` in
  `isOrthogonalPermutative_of_mem_sup_permSubspaceL_zero_of_lt`).
- Theorem 3.9 (`\label{thm2:3L}`) on `L_2 ⊕ L_3 ⊕ L_4` and Theorem 3.10 on
  `L_2 ⊕ L_3 ⊕ L_4 ⊕ L_5` assert `A ∈ 𝒪𝒫_4` for every orthogonal `A`, which fails for
  `-(1 / 3) P_{(12)(34)} + (2 / 3) P_{(124)} + (2 / 3) P_{(123)}` (`subspaceL234Counterexample`,
  `counterexample_subspace_L2_L3_L4`). Both subspaces satisfy the sharp dichotomy that either
  `A ∈ 𝒪𝒫_4` or `A P_{(12)} = (±1) ⊕ B` for an order-`3` OPM `B`
  (`isOrthogonalPermutative_or_blockOneThree_of_mem_sup_one_two_three`,
  `isOrthogonalPermutative_or_blockOneThree_of_mem_sup₄_permSubspaceL`), while the remaining three
  triples `{L_2, L_3, L_5}`, `{L_2, L_4, L_5}`, and `{L_3, L_4, L_5}` satisfy `A ∈ 𝒪𝒫_4`
  unconditionally (`isOrthogonalPermutative_of_mem_sup₃_permSubspaceL`).
-/

public section

namespace Papers.arxiv_2303_06467

open Matrix

/-! ### 1. Shared file-local helpers for orthogonality and subspace sums -/

section PrivateHelpers

private lemma row_norm_sq_four {R : Type*} [CommRing R] {M : Matrix (Fin 4) (Fin 4) R}
    (hOrth : M ∈ Matrix.orthogonalGroup (Fin 4) R) (i : Fin 4) :
    M i 0 ^ 2 + M i 1 ^ 2 + M i 2 ^ 2 + M i 3 ^ 2 = 1 := by
  have h := congrFun (congrFun ((mem_orthogonalGroup_iff (Fin 4) R).mp hOrth) i) i
  simp only [Matrix.mul_apply, Fin.sum_univ_four, transpose_apply, Matrix.one_apply_eq, ← sq] at h
  exact h

private lemma row_orthog_four {R : Type*} [CommRing R] {M : Matrix (Fin 4) (Fin 4) R}
    (hOrth : M ∈ Matrix.orthogonalGroup (Fin 4) R) {i j : Fin 4} (hij : i ≠ j) :
    M i 0 * M j 0 + M i 1 * M j 1 + M i 2 * M j 2 + M i 3 * M j 3 = 0 := by
  have h := congrFun (congrFun ((mem_orthogonalGroup_iff (Fin 4) R).mp hOrth) i) j
  simp only [Matrix.mul_apply, Fin.sum_univ_four, transpose_apply, Matrix.one_apply_ne hij] at h
  exact h

private lemma col_norm_sq_four {R : Type*} [CommRing R] {M : Matrix (Fin 4) (Fin 4) R}
    (hOrth : M ∈ Matrix.orthogonalGroup (Fin 4) R) (j : Fin 4) :
    M 0 j ^ 2 + M 1 j ^ 2 + M 2 j ^ 2 + M 3 j ^ 2 = 1 := by
  have hT : Mᵀ * M = 1 := mul_eq_one_comm.mp ((mem_orthogonalGroup_iff (Fin 4) R).mp hOrth)
  have h := congrFun (congrFun hT j) j
  simp only [Matrix.mul_apply, Fin.sum_univ_four, transpose_apply, Matrix.one_apply_eq, ← sq] at h
  exact h

private lemma col_orthog_four {R : Type*} [CommRing R] {M : Matrix (Fin 4) (Fin 4) R}
    (hOrth : M ∈ Matrix.orthogonalGroup (Fin 4) R) {j k : Fin 4} (hjk : j ≠ k) :
    M 0 j * M 0 k + M 1 j * M 1 k + M 2 j * M 2 k + M 3 j * M 3 k = 0 := by
  have hT : Mᵀ * M = 1 := mul_eq_one_comm.mp ((mem_orthogonalGroup_iff (Fin 4) R).mp hOrth)
  have h := congrFun (congrFun hT j) k
  simp only [Matrix.mul_apply, Fin.sum_univ_four, transpose_apply, Matrix.one_apply_ne hjk] at h
  exact h

private lemma isPermutative_of_row_perms {α : Type*} (A : Matrix (Fin 4) (Fin 4) α)
    (σ₁ σ₂ σ₃ : Equiv.Perm (Fin 4))
    (h₁ : A 1 0 = A 0 (σ₁ 0) ∧ A 1 1 = A 0 (σ₁ 1) ∧ A 1 2 = A 0 (σ₁ 2) ∧ A 1 3 = A 0 (σ₁ 3))
    (h₂ : A 2 0 = A 0 (σ₂ 0) ∧ A 2 1 = A 0 (σ₂ 1) ∧ A 2 2 = A 0 (σ₂ 2) ∧ A 2 3 = A 0 (σ₂ 3))
    (h₃ : A 3 0 = A 0 (σ₃ 0) ∧ A 3 1 = A 0 (σ₃ 1) ∧ A 3 2 = A 0 (σ₃ 2) ∧ A 3 3 = A 0 (σ₃ 3)) :
    A.IsPermutative := by
  rw [isPermutative_iff_row_zero]
  intro i
  fin_cases i
  · exact ⟨1, fun _ ↦ rfl⟩
  · refine ⟨σ₁, fun j ↦ ?_⟩; fin_cases j; exacts [h₁.1, h₁.2.1, h₁.2.2.1, h₁.2.2.2]
  · refine ⟨σ₂, fun j ↦ ?_⟩; fin_cases j; exacts [h₂.1, h₂.2.1, h₂.2.2.1, h₂.2.2.2]
  · refine ⟨σ₃, fun j ↦ ?_⟩; fin_cases j; exacts [h₃.1, h₃.2.1, h₃.2.2.1, h₃.2.2.2]

private lemma isOrthogonalPermutative_of_mem_permSubspaceL {R : Type*} [CommRing R]
    {i : Fin 5} {A : Matrix (Fin 4) (Fin 4) R}
    (hA : A ∈ permSubspaceL R i) (hOrth : A ∈ Matrix.orthogonalGroup (Fin 4) R) :
    A.IsOrthogonalPermutative :=
  (isOrthogonalPermutative_iff A).mpr ⟨hOrth, isPermutative_of_mem_permSubspaceL hA⟩

private lemma isOrthogonalPermutative_add_smul_of_mem_permSubspaceL {K : Type*} [Field K]
    [NeZero (2 : K)] {i : Fin 5} {B : Matrix (Fin 4) (Fin 4) K} (hB : B ∈ permSubspaceL K i)
    (σ : Equiv.Perm (Fin 4)) (c : K)
    (hOrth : B + c • σ.permMatrix K ∈ Matrix.orthogonalGroup (Fin 4) K) :
    (B + c • σ.permMatrix K).IsOrthogonalPermutative := by
  rw [permSubspaceL_def] at hB
  refine isOrthogonalPermutative_add_smul_permMatrix_fin_four ?_ ?_ hB
    (permMatrix_mem_permMatrices σ) hOrth
  · rintro _ ⟨τ, _, rfl⟩
    exact permMatrix_mem_permMatrices τ
  · exact (isPairwiseHadamardOrthogonal_image_permMatrix_iff _).mpr
      (pairwise_disjoint_permBasisSetB i)

private lemma isOrthogonalPermutative_of_eq_matrix {R : Type*} [CommRing R]
    {A M : Matrix (Fin 4) (Fin 4) R} (hM : A = M)
    (hOrth : A ∈ Matrix.orthogonalGroup (Fin 4) R)
    (hPerm : M ∈ Matrix.orthogonalGroup (Fin 4) R → M.IsPermutative) :
    A.IsOrthogonalPermutative := by
  rw [hM] at hOrth ⊢
  exact (isOrthogonalPermutative_iff M).mpr ⟨hOrth, hPerm hOrth⟩

end PrivateHelpers

/-! ### 2. Unitary and orthogonal support up to order 4 (Proposition 3.6) -/

section UnitarySupportProp

/-- **Zero-row counterexample to unguarded unitary support**: on `Fin 4`, the `(0,1)`-pattern
`allOnesPlusZero 3` (`J_3 ⊕ [0]`) has a zero row and zero column, so it is strongly quadrangular
yet supports neither a unitary matrix nor a real orthogonal matrix. -/
theorem counterexample_prop_stronglyQuadrangular_zero_row :
    (allOnesPlusZero 3 : Matrix (Fin 4) (Fin 4) ℕ).IsZeroOnePattern ∧
      (allOnesPlusZero 3 : Matrix (Fin 4) (Fin 4) ℕ).IsStronglyQuadrangular ∧
      ¬ (allOnesPlusZero 3 : Matrix (Fin 4) (Fin 4) ℕ).SupportsUnitary ∧
      ¬ (allOnesPlusZero 3 : Matrix (Fin 4) (Fin 4) ℕ).SupportsRealOrthogonal :=
  ⟨isZeroOnePattern_allOnesPlusZero 3, isStronglyQuadrangular_allOnesPlusZero 3,
    not_supportsUnitary_allOnesPlusZero 3,
    fun h ↦ not_supportsUnitary_allOnesPlusZero 3 h.supportsUnitary⟩

/-- **Unitary and real-orthogonal support up to order `4` (Severini--Szöllősi)**: a `(0,1)`-pattern
`M` of order `n ≤ 4` with no zero row or column supports a unitary matrix (and equivalently a real
orthogonal matrix) if and only if `M` is strongly quadrangular. -/
theorem supportsUnitary_iff_isStronglyQuadrangular_of_le_four {n : ℕ} (hn : n ≤ 4)
    {M : Matrix (Fin n) (Fin n) ℕ} (h01 : M.IsZeroOnePattern) (hNZ : M.HasNoZeroRowOrCol) :
    (M.SupportsUnitary ↔ M.IsStronglyQuadrangular) ∧
      (M.SupportsRealOrthogonal ↔ M.IsStronglyQuadrangular) :=
  ⟨(supportsUnitary_iff_of_le_four hn h01).trans (and_iff_right hNZ),
    (supportsRealOrthogonal_iff_of_le_four hn h01).trans (and_iff_right hNZ)⟩

end UnitarySupportProp

/-! ### 3. Pairwise direct-sum subspaces `L_i ⊕ L_j` -/

section PairSubspaces

private lemma isOrthogonalPermutative_of_mem_sup_zero_one {K : Type*} [Field K] [CharZero K]
    {A : Matrix (Fin 4) (Fin 4) K}
    (hA : A ∈ permSubspaceL K 0 ⊔ permSubspaceL K 1)
    (hOrth : A ∈ Matrix.orthogonalGroup (Fin 4) K) :
    A.IsOrthogonalPermutative := by
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hA
  obtain ⟨b₁, b₂, rfl⟩ := mem_permSubspaceL_one_iff.mp hy
  by_cases hb₁ : b₁ = 0
  · rw [hb₁, zero_smul, zero_add] at hOrth ⊢
    exact isOrthogonalPermutative_add_smul_of_mem_permSubspaceL hx permFour12_34 b₂ hOrth
  obtain ⟨a₁, a₂, a₃, a₄, hxeq⟩ := mem_permSubspaceL_zero_iff_eq_of.mp hx
  rw [hxeq, permSubspaceL_one_linComb_eq] at hOrth ⊢
  let M : Matrix (Fin 4) (Fin 4) K := Matrix.of
    ![![a₂ + b₁, a₁ + b₂, a₃, a₄],
      ![a₁ + b₂, a₂, a₄, a₃ + b₁],
      ![a₃, a₄, a₁ + b₁, a₂ + b₂],
      ![a₄, a₃ + b₁, a₂ + b₂, a₁]]
  have hM : Matrix.of ![![a₂, a₁, a₃, a₄], ![a₁, a₂, a₄, a₃],
      ![a₃, a₄, a₁, a₂], ![a₄, a₃, a₂, a₁]] +
      Matrix.of ![![b₁, b₂, 0, 0], ![b₂, 0, 0, b₁],
        ![0, 0, b₁, b₂], ![0, b₁, b₂, 0]] = M := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  rw [hM] at hOrth ⊢
  refine (isOrthogonalPermutative_iff M).mpr ⟨hOrth, ?_⟩
  have hr0 : (a₂ + b₁) ^ 2 + (a₁ + b₂) ^ 2 + a₃ ^ 2 + a₄ ^ 2 = 1 := by
    simpa [M] using row_norm_sq_four hOrth 0
  have hr1 : (a₁ + b₂) ^ 2 + a₂ ^ 2 + a₄ ^ 2 + (a₃ + b₁) ^ 2 = 1 := by
    simpa [M] using row_norm_sq_four hOrth 1
  have hr2 : a₃ ^ 2 + a₄ ^ 2 + (a₁ + b₁) ^ 2 + (a₂ + b₂) ^ 2 = 1 := by
    simpa [M] using row_norm_sq_four hOrth 2
  have hr3 : a₄ ^ 2 + (a₃ + b₁) ^ 2 + (a₂ + b₂) ^ 2 + a₁ ^ 2 = 1 := by
    simpa [M] using row_norm_sq_four hOrth 3
  have ha₂₃ : a₂ = a₃ := sub_eq_zero.mp ((mul_eq_zero.mp (show (2 : K) * b₁ * (a₂ - a₃) = 0 by
    linear_combination hr0 - hr1)).resolve_left (mul_ne_zero two_ne_zero hb₁))
  have ha₁₃ : a₁ = a₃ := sub_eq_zero.mp ((mul_eq_zero.mp (show (2 : K) * b₁ * (a₁ - a₃) = 0 by
    linear_combination hr2 - hr3)).resolve_left (mul_ne_zero two_ne_zero hb₁))
  exact isPermutative_of_row_perms M permFour1234 permFour13_24 permFour1432
    (by simp [M, ha₂₃, ha₁₃]) (by simp [M, ha₂₃, ha₁₃]) (by simp [M, ha₂₃, ha₁₃])

private lemma isOrthogonalPermutative_of_mem_sup_zero_two {K : Type*} [Field K] [CharZero K]
    {A : Matrix (Fin 4) (Fin 4) K}
    (hA : A ∈ permSubspaceL K 0 ⊔ permSubspaceL K 2)
    (hOrth : A ∈ Matrix.orthogonalGroup (Fin 4) K) :
    A.IsOrthogonalPermutative := by
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hA
  obtain ⟨c₁, c₂, rfl⟩ := mem_permSubspaceL_two_iff.mp hy
  by_cases hc₁ : c₁ = 0
  · rw [hc₁, zero_smul, zero_add] at hOrth ⊢
    exact isOrthogonalPermutative_add_smul_of_mem_permSubspaceL hx permFour234 c₂ hOrth
  by_cases hc₂ : c₂ = 0
  · rw [hc₂, zero_smul, add_zero] at hOrth ⊢
    exact isOrthogonalPermutative_add_smul_of_mem_permSubspaceL hx permFour124 c₁ hOrth
  obtain ⟨a₁, a₂, a₃, a₄, hxeq⟩ := mem_permSubspaceL_zero_iff_eq_of.mp hx
  rw [hxeq, permSubspaceL_two_linComb_eq] at hOrth ⊢
  let M : Matrix (Fin 4) (Fin 4) K := Matrix.of
    ![![a₂ + c₂, a₁ + c₁, a₃, a₄],
      ![a₁, a₂, a₄ + c₂, a₃ + c₁],
      ![a₃, a₄, a₁ + c₁, a₂ + c₂],
      ![a₄ + c₁, a₃ + c₂, a₂, a₁]]
  have hM : Matrix.of ![![a₂, a₁, a₃, a₄], ![a₁, a₂, a₄, a₃],
      ![a₃, a₄, a₁, a₂], ![a₄, a₃, a₂, a₁]] +
      Matrix.of ![![c₂, c₁, 0, 0], ![0, 0, c₂, c₁],
        ![0, 0, c₁, c₂], ![c₁, c₂, 0, 0]] = M := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  rw [hM] at hOrth ⊢
  refine (isOrthogonalPermutative_iff M).mpr ⟨hOrth, ?_⟩
  have hr0 : (a₂ + c₂) ^ 2 + (a₁ + c₁) ^ 2 + a₃ ^ 2 + a₄ ^ 2 = 1 := by
    simpa [M] using row_norm_sq_four hOrth 0
  have hr1 : a₁ ^ 2 + a₂ ^ 2 + (a₄ + c₂) ^ 2 + (a₃ + c₁) ^ 2 = 1 := by
    simpa [M] using row_norm_sq_four hOrth 1
  have hc1 : (a₁ + c₁) ^ 2 + a₂ ^ 2 + a₄ ^ 2 + (a₃ + c₂) ^ 2 = 1 := by
    simpa [M] using col_norm_sq_four hOrth 1
  have hc2 : a₃ ^ 2 + (a₄ + c₂) ^ 2 + (a₁ + c₁) ^ 2 + a₂ ^ 2 = 1 := by
    simpa [M] using col_norm_sq_four hOrth 2
  have hc3 : a₄ ^ 2 + (a₃ + c₁) ^ 2 + (a₂ + c₂) ^ 2 + a₁ ^ 2 = 1 := by
    simpa [M] using col_norm_sq_four hOrth 3
  have ha₂₃ : a₂ = a₃ := sub_eq_zero.mp ((mul_eq_zero.mp (show (2 : K) * c₂ * (a₂ - a₃) = 0 by
    linear_combination hr0 - hc1)).resolve_left (mul_ne_zero two_ne_zero hc₂))
  have ha₄₃ : a₄ = a₃ := (sub_eq_zero.mp ((mul_eq_zero.mp (show (2 : K) * c₂ * (a₄ - a₂) = 0 by
    linear_combination hr1 - hc3)).resolve_left (mul_ne_zero two_ne_zero hc₂))).trans ha₂₃
  have ha₁₃ : a₁ = a₃ := (sub_eq_zero.mp ((mul_eq_zero.mp (show (2 : K) * c₁ * (a₃ - a₁) = 0 by
    linear_combination hr1 - hc2)).resolve_left (mul_ne_zero two_ne_zero hc₁))).symm
  exact isPermutative_of_row_perms M permFour13_24 permFour1324 permFour12
    (by simp [M, ha₂₃, ha₄₃, ha₁₃]) (by simp [M, ha₂₃, ha₄₃, ha₁₃])
    (by simp [M, ha₂₃, ha₄₃, ha₁₃])

private lemma isOrthogonalPermutative_of_mem_sup_one_two {K : Type*} [Field K] [CharZero K]
    {A : Matrix (Fin 4) (Fin 4) K}
    (hA : A ∈ permSubspaceL K 1 ⊔ permSubspaceL K 2)
    (hOrth : A ∈ Matrix.orthogonalGroup (Fin 4) K) :
    A.IsOrthogonalPermutative := by
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hA
  obtain ⟨b₁, b₂, rfl⟩ := mem_permSubspaceL_one_iff_eq_of.mp hx
  obtain ⟨c₁, c₂, rfl⟩ := mem_permSubspaceL_two_iff_eq_of.mp hy
  let M : Matrix (Fin 4) (Fin 4) K := Matrix.of
    ![![b₁ + c₂, b₂ + c₁, 0, 0],
      ![b₂, 0, c₂, b₁ + c₁],
      ![0, 0, b₁ + c₁, b₂ + c₂],
      ![c₁, b₁ + c₂, b₂, 0]]
  have hM : Matrix.of ![![b₁, b₂, 0, 0], ![b₂, 0, 0, b₁],
      ![0, 0, b₁, b₂], ![0, b₁, b₂, 0]] +
      Matrix.of ![![c₂, c₁, 0, 0], ![0, 0, c₂, c₁],
        ![0, 0, c₁, c₂], ![c₁, c₂, 0, 0]] = M := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  rw [hM] at hOrth ⊢
  refine (isOrthogonalPermutative_iff M).mpr ⟨hOrth, ?_⟩
  have h2ne : (2 : K) ≠ 0 := two_ne_zero
  by_cases hb₂ : b₂ = 0
  · have hr0 : (b₁ + c₂) ^ 2 + (0 + c₁) ^ 2 + 0 ^ 2 + 0 ^ 2 = 1 := by
      simpa [M, hb₂] using row_norm_sq_four hOrth 0
    have hr2 : 0 ^ 2 + 0 ^ 2 + (b₁ + c₁) ^ 2 + (0 + c₂) ^ 2 = 1 := by
      simpa [M, hb₂] using row_norm_sq_four hOrth 2
    rcases mul_eq_zero.mp ((mul_eq_zero.mp (show (2 : K) * (b₁ * (c₂ - c₁)) = 0 by
        linear_combination hr0 - hr2)).resolve_left h2ne) with hb₁ | hc₂₁
    · have hM_y : M = Matrix.of ![![c₂, c₁, 0, 0], ![0, 0, c₂, c₁],
          ![0, 0, c₁, c₂], ![c₁, c₂, 0, 0]] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [M, hb₁, hb₂]
      rw [hM_y]
      exact isPermutative_of_mem_permSubspaceL hy
    · have hc₂ : c₂ = c₁ := sub_eq_zero.mp hc₂₁
      exact isPermutative_of_row_perms M permFour14_23 permFour13_24 permFour12
        (by simp [M, hb₂, hc₂]) (by simp [M, hb₂, hc₂]) (by simp [M, hb₂, hc₂])
  · have hc03 : (b₁ + c₂) * 0 + b₂ * (b₁ + c₁) + 0 * (b₂ + c₂) + c₁ * 0 = 0 := by
      simpa [M] using col_orthog_four hOrth (j := 0) (k := 3) (by decide)
    have hc12 : (b₂ + c₁) * 0 + 0 * c₂ + 0 * (b₁ + c₁) + (b₁ + c₂) * b₂ = 0 := by
      simpa [M] using col_orthog_four hOrth (j := 1) (k := 2) (by decide)
    have hc₁ : c₁ = -b₁ := by
      have h := (mul_eq_zero.mp (show b₂ * (b₁ + c₁) = 0 by
        linear_combination hc03)).resolve_left hb₂
      linear_combination h
    have hc₂ : c₂ = -b₁ := by
      have h := (mul_eq_zero.mp (show b₂ * (b₁ + c₂) = 0 by
        linear_combination hc12)).resolve_left hb₂
      linear_combination h
    have ho13 : b₂ * (-b₁) + 0 * (b₁ + -b₁) + (-b₁) * b₂ + (b₁ + -b₁) * 0 = 0 := by
      simpa [M, hc₁, hc₂] using row_orthog_four hOrth (i := 1) (j := 3) (by decide)
    have hb₁0 : b₁ = 0 := (mul_eq_zero.mp (show -(2 : K) * b₂ * b₁ = 0 by
      linear_combination ho13)).resolve_left (mul_ne_zero (neg_ne_zero.mpr h2ne) hb₂)
    have hc₁0 : c₁ = 0 := by rw [hc₁, hb₁0, neg_zero]
    have hc₂0 : c₂ = 0 := by rw [hc₂, hb₁0, neg_zero]
    have hM_x : M = Matrix.of ![![b₁, b₂, 0, 0], ![b₂, 0, 0, b₁],
        ![0, 0, b₁, b₂], ![0, b₁, b₂, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M, hc₁0, hc₂0]
    rw [hM_x]
    exact isPermutative_of_mem_permSubspaceL hx

private lemma isOrthogonalPermutative_of_mem_sup_lt {K : Type*} [Field K] [CharZero K]
    {i j : Fin 5} (hij : i < j) {A : Matrix (Fin 4) (Fin 4) K}
    (hA : A ∈ permSubspaceL K i ⊔ permSubspaceL K j)
    (hOrth : A ∈ Matrix.orthogonalGroup (Fin 4) K) :
    A.IsOrthogonalPermutative := by
  have hsingle3 : ∀ k : Fin 5, A ∈ permSubspaceL K k ⊔ permSubspaceL K 3 →
      A.IsOrthogonalPermutative := fun k hk ↦ by
    obtain ⟨B, hB, y, hy, rfl⟩ := Submodule.mem_sup.mp hk
    obtain ⟨d, rfl⟩ := mem_permSubspaceL_three_iff.mp hy
    exact isOrthogonalPermutative_add_smul_of_mem_permSubspaceL hB permFour123 d hOrth
  have hsingle4 : ∀ k : Fin 5, A ∈ permSubspaceL K k ⊔ permSubspaceL K 4 →
      A.IsOrthogonalPermutative := fun k hk ↦ by
    obtain ⟨B, hB, y, hy, rfl⟩ := Submodule.mem_sup.mp hk
    obtain ⟨e, rfl⟩ := mem_permSubspaceL_four_iff.mp hy
    exact isOrthogonalPermutative_add_smul_of_mem_permSubspaceL hB permFour23 e hOrth
  fin_cases i <;> fin_cases j
  any_goals try exact absurd hij (by decide)
  · exact isOrthogonalPermutative_of_mem_sup_zero_one hA hOrth
  · exact isOrthogonalPermutative_of_mem_sup_zero_two hA hOrth
  · exact hsingle3 0 hA
  · exact hsingle4 0 hA
  · exact isOrthogonalPermutative_of_mem_sup_one_two hA hOrth
  · exact hsingle3 1 hA
  · exact hsingle4 1 hA
  · exact hsingle3 2 hA
  · exact hsingle4 2 hA
  · exact hsingle4 3 hA

/-- **Pairwise direct-sum subspaces `L_i ⊕ L_j`**: over any characteristic-zero field
`K`, every orthogonal matrix in `permSubspaceL K i ⊔ permSubspaceL K j` (`i, j : Fin 5`) is an
orthogonal permutative matrix. -/
theorem isOrthogonalPermutative_of_mem_sup_permSubspaceL {K : Type*} [Field K] [CharZero K]
    (i j : Fin 5) {A : Matrix (Fin 4) (Fin 4) K}
    (hA : A ∈ permSubspaceL K i ⊔ permSubspaceL K j)
    (hOrth : A ∈ Matrix.orthogonalGroup (Fin 4) K) :
    A.IsOrthogonalPermutative := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact isOrthogonalPermutative_of_mem_sup_lt hij hA hOrth
  · rw [sup_idem] at hA
    exact isOrthogonalPermutative_of_mem_permSubspaceL hA hOrth
  · rw [sup_comm] at hA
    exact isOrthogonalPermutative_of_mem_sup_lt hji hA hOrth

/-- Real specialization of `isOrthogonalPermutative_of_mem_sup_permSubspaceL`. -/
theorem isOrthogonalPermutative_of_mem_sup_permSubspaceL_real (i j : Fin 5)
    {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : A ∈ permSubspaceL ℝ i ⊔ permSubspaceL ℝ j)
    (hOrth : A ∈ Matrix.orthogonalGroup (Fin 4) ℝ) :
    A.IsOrthogonalPermutative :=
  isOrthogonalPermutative_of_mem_sup_permSubspaceL i j hA hOrth

end PairSubspaces

/-! ### 4. Triple direct-sum subspaces `L_1 ⊕ L_i ⊕ L_j` (Theorem 3.8) -/

section TripleWithL1

private lemma isOrthogonalPermutative_of_mem_sup_zero_three_four {K : Type*} [Field K] [CharZero K]
    {A : Matrix (Fin 4) (Fin 4) K}
    (hA : A ∈ permSubspaceL K 0 ⊔ permSubspaceL K 3 ⊔ permSubspaceL K 4)
    (hOrth : A ∈ Matrix.orthogonalGroup (Fin 4) K) :
    A.IsOrthogonalPermutative := by
  obtain ⟨xy, hxy, z, hz, rfl⟩ := Submodule.mem_sup.mp hA
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hxy
  by_cases hd0 : y = 0
  · subst hd0; rw [add_zero] at hOrth ⊢
    exact isOrthogonalPermutative_of_mem_sup_permSubspaceL 0 4
      (Submodule.mem_sup.mpr ⟨x, hx, z, hz, rfl⟩) hOrth
  by_cases he0 : z = 0
  · subst he0; rw [add_zero] at hOrth ⊢
    exact isOrthogonalPermutative_of_mem_sup_permSubspaceL 0 3
      (Submodule.mem_sup.mpr ⟨x, hx, y, hy, rfl⟩) hOrth
  obtain ⟨a₁, a₂, a₃, a₄, hxeq⟩ := mem_permSubspaceL_zero_iff_eq_of.mp hx
  obtain ⟨d, hy_smul⟩ := mem_permSubspaceL_three_iff.mp hy
  obtain ⟨e, hz_smul⟩ := mem_permSubspaceL_four_iff.mp hz
  have hd : d ≠ 0 := fun h ↦ hd0 (by simp [hy_smul, h])
  have he : e ≠ 0 := fun h ↦ he0 (by simp [hz_smul, h])
  have hyeq := hy_smul.trans (permSubspaceL_three_linComb_eq d)
  have hzeq := hz_smul.trans (permSubspaceL_four_linComb_eq e)
  let M : Matrix (Fin 4) (Fin 4) K := Matrix.of
    ![![a₂ + e, a₁ + d, a₃, a₄],
      ![a₁, a₂, a₄ + d + e, a₃],
      ![a₃ + d, a₄ + e, a₁, a₂],
      ![a₄, a₃, a₂, a₁ + d + e]]
  refine isOrthogonalPermutative_of_eq_matrix (M := M)
    (by rw [hxeq, hyeq, hzeq]; ext i j; fin_cases i <;> fin_cases j <;> simp [M, add_assoc])
    hOrth fun hOrth ↦ ?_
  have h2ne : (2 : K) ≠ 0 := two_ne_zero
  have hr0 : (a₂ + e) ^ 2 + (a₁ + d) ^ 2 + a₃ ^ 2 + a₄ ^ 2 = 1 := by
    simpa [M] using row_norm_sq_four hOrth 0
  have hc0 : (a₂ + e) ^ 2 + a₁ ^ 2 + (a₃ + d) ^ 2 + a₄ ^ 2 = 1 := by
    simpa [M] using col_norm_sq_four hOrth 0
  have hc1 : (a₁ + d) ^ 2 + a₂ ^ 2 + (a₄ + e) ^ 2 + a₃ ^ 2 = 1 := by
    simpa [M] using col_norm_sq_four hOrth 1
  have ha₁ : a₁ = a₃ := sub_eq_zero.mp ((mul_eq_zero.mp (show (2 : K) * d * (a₁ - a₃) = 0 by
    linear_combination hr0 - hc0)).resolve_left (mul_ne_zero h2ne hd))
  have ha₂ : a₂ = a₄ := sub_eq_zero.mp ((mul_eq_zero.mp (show (2 : K) * e * (a₂ - a₄) = 0 by
    linear_combination hr0 - hc1)).resolve_left (mul_ne_zero h2ne he))
  have hr0' : (a₄ + e) ^ 2 + (a₃ + d) ^ 2 + a₃ ^ 2 + a₄ ^ 2 = 1 := by
    simpa [ha₁, ha₂] using hr0
  have hr1' : a₃ ^ 2 + a₄ ^ 2 + (a₄ + d + e) ^ 2 + a₃ ^ 2 = 1 := by
    simpa [M, ha₁, ha₂] using row_norm_sq_four hOrth 1
  have hr3' : a₄ ^ 2 + a₃ ^ 2 + a₄ ^ 2 + (a₃ + d + e) ^ 2 = 1 := by
    simpa [M, ha₁, ha₂] using row_norm_sq_four hOrth 3
  have he_eq : e = a₃ - a₄ := by
    have h := (mul_eq_zero.mp (show (2 : K) * d * (a₃ - a₄ - e) = 0 by
      linear_combination hr0' - hr1')).resolve_left (mul_ne_zero h2ne hd)
    linear_combination -h
  have hd_eq : d = a₄ - a₃ := by
    have h := (mul_eq_zero.mp (show (2 : K) * e * (a₄ - a₃ - d) = 0 by
      linear_combination hr0' - hr3')).resolve_left (mul_ne_zero h2ne he)
    linear_combination -h
  exact isPermutative_of_row_perms M permFour34 permFour12 permFour12_34
    (by simp [M, ha₁, ha₂, he_eq, hd_eq]; ring)
    (by simp [M, ha₁, ha₂, he_eq, hd_eq])
    (by simp [M, ha₁, ha₂, he_eq, hd_eq])

private lemma isOrthogonalPermutative_of_mem_sup_zero_one_three {K : Type*} [Field K] [CharZero K]
    {A : Matrix (Fin 4) (Fin 4) K}
    (hA : A ∈ permSubspaceL K 0 ⊔ permSubspaceL K 1 ⊔ permSubspaceL K 3)
    (hOrth : A ∈ Matrix.orthogonalGroup (Fin 4) K) :
    A.IsOrthogonalPermutative := by
  obtain ⟨xy, hxy, z, hz, rfl⟩ := Submodule.mem_sup.mp hA
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hxy
  by_cases hd0 : z = 0
  · subst hd0; rw [add_zero] at hOrth ⊢
    exact isOrthogonalPermutative_of_mem_sup_permSubspaceL 0 1
      (Submodule.mem_sup.mpr ⟨x, hx, y, hy, rfl⟩) hOrth
  by_cases hy0 : y = 0
  · subst hy0; rw [add_zero] at hOrth ⊢
    exact isOrthogonalPermutative_of_mem_sup_permSubspaceL 0 3
      (Submodule.mem_sup.mpr ⟨x, hx, z, hz, rfl⟩) hOrth
  obtain ⟨a₁, a₂, a₃, a₄, hxeq⟩ := mem_permSubspaceL_zero_iff_eq_of.mp hx
  obtain ⟨b₁, b₂, hy_smul⟩ := mem_permSubspaceL_one_iff.mp hy
  obtain ⟨d, hz_smul⟩ := mem_permSubspaceL_three_iff.mp hz
  have hd : d ≠ 0 := fun h ↦ hd0 (by simp [hz_smul, h])
  have hyeq := hy_smul.trans (permSubspaceL_one_linComb_eq b₁ b₂)
  have hzeq := hz_smul.trans (permSubspaceL_three_linComb_eq d)
  let M : Matrix (Fin 4) (Fin 4) K := Matrix.of
    ![![a₂ + b₁, a₁ + b₂ + d, a₃, a₄],
      ![a₁ + b₂, a₂, a₄ + d, a₃ + b₁],
      ![a₃ + d, a₄, a₁ + b₁, a₂ + b₂],
      ![a₄, a₃ + b₁, a₂ + b₂, a₁ + d]]
  refine isOrthogonalPermutative_of_eq_matrix (M := M)
    (by rw [hxeq, hyeq, hzeq]; ext i j; fin_cases i <;> fin_cases j <;> simp [M, add_assoc])
    hOrth fun hOrth ↦ ?_
  have h2ne : (2 : K) ≠ 0 := two_ne_zero
  have hr0 : (a₂ + b₁) ^ 2 + (a₁ + b₂ + d) ^ 2 + a₃ ^ 2 + a₄ ^ 2 = 1 := by
    simpa [M] using row_norm_sq_four hOrth 0
  have hc0 : (a₂ + b₁) ^ 2 + (a₁ + b₂) ^ 2 + (a₃ + d) ^ 2 + a₄ ^ 2 = 1 := by
    simpa [M] using col_norm_sq_four hOrth 0
  have ha₃ : a₃ = a₁ + b₂ := by
    have h := (mul_eq_zero.mp (show (2 : K) * d * (a₁ + b₂ - a₃) = 0 by
      linear_combination hr0 - hc0)).resolve_left (mul_ne_zero h2ne hd)
    linear_combination -h
  have hr1 : (a₁ + b₂) ^ 2 + a₂ ^ 2 + (a₄ + d) ^ 2 + (a₁ + b₂ + b₁) ^ 2 = 1 := by
    simpa [M, ha₃] using row_norm_sq_four hOrth 1
  have hr2 : (a₁ + b₂ + d) ^ 2 + a₄ ^ 2 + (a₁ + b₁) ^ 2 + (a₂ + b₂) ^ 2 = 1 := by
    simpa [M, ha₃] using row_norm_sq_four hOrth 2
  have hr3 : a₄ ^ 2 + (a₁ + b₂ + b₁) ^ 2 + (a₂ + b₂) ^ 2 + (a₁ + d) ^ 2 = 1 := by
    simpa [M, ha₃] using row_norm_sq_four hOrth 3
  have hc2 : (a₁ + b₂) ^ 2 + (a₄ + d) ^ 2 + (a₁ + b₁) ^ 2 + (a₂ + b₂) ^ 2 = 1 := by
    simpa [M, ha₃] using col_norm_sq_four hOrth 2
  by_cases hb₂ : b₂ = 0
  · have hb₁ : b₁ ≠ 0 := fun hb₁ ↦ hy0 (by simp [hy_smul, hb₁, hb₂])
    have hr0_b0 : (a₂ + b₁) ^ 2 + (a₁ + d) ^ 2 + a₁ ^ 2 + a₄ ^ 2 = 1 := by
      simpa [ha₃, hb₂] using hr0
    have hr2_b0 : (a₁ + d) ^ 2 + a₄ ^ 2 + (a₁ + b₁) ^ 2 + a₂ ^ 2 = 1 := by
      simpa [hb₂] using hr2
    have ha₂ : a₂ = a₁ := sub_eq_zero.mp ((mul_eq_zero.mp (show (2 : K) * b₁ * (a₂ - a₁) = 0 by
      linear_combination hr0_b0 - hr2_b0)).resolve_left (mul_ne_zero h2ne hb₁))
    have hr0' : (a₁ + b₁) ^ 2 + (a₁ + d) ^ 2 + a₁ ^ 2 + a₄ ^ 2 = 1 := by
      simpa [ha₂] using hr0_b0
    have hr1' : a₁ ^ 2 + a₁ ^ 2 + (a₄ + d) ^ 2 + (a₁ + b₁) ^ 2 = 1 := by
      simpa [hb₂, ha₂] using hr1
    have ha₄ : a₄ = a₁ := (sub_eq_zero.mp ((mul_eq_zero.mp (show (2 : K) * d * (a₁ - a₄) = 0 by
      linear_combination hr0' - hr1')).resolve_left (mul_ne_zero h2ne hd))).symm
    exact isPermutative_of_row_perms M permFour1324 permFour123 permFour1342
      (by simp [M, hb₂, ha₃, ha₂, ha₄]) (by simp [M, hb₂, ha₃, ha₂, ha₄])
      (by simp [M, hb₂, ha₃, ha₂, ha₄])
  · have ha₂ : a₂ = a₁ + b₁ := by
      have h := (mul_eq_zero.mp (show (2 : K) * b₂ * (a₁ + b₁ - a₂) = 0 by
        linear_combination hr1 - hc2)).resolve_left (mul_ne_zero h2ne hb₂)
      linear_combination -h
    have hr0_s : (a₁ + b₁ + b₁) ^ 2 + (a₁ + b₂ + d) ^ 2 + (a₁ + b₂) ^ 2 + a₄ ^ 2 = 1 := by
      simpa [ha₂, ha₃] using hr0
    have hr2_s : (a₁ + b₂ + d) ^ 2 + a₄ ^ 2 + (a₁ + b₁) ^ 2 + (a₁ + b₁ + b₂) ^ 2 = 1 := by
      simpa [ha₂] using hr2
    have hr0_2 : (2 : K) * ((b₁ - b₂) * b₁) = 0 := by linear_combination hr0_s - hr2_s
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hr0_2).resolve_left h2ne) with hb₁₂ | hb₁
    · have hb₁ : b₁ = b₂ := sub_eq_zero.mp hb₁₂
      have hr0' : (a₁ + b₂ + b₂) ^ 2 + (a₁ + b₂ + d) ^ 2 + (a₁ + b₂) ^ 2 + a₄ ^ 2 = 1 := by
        simpa [hb₁] using hr0_s
      have hr1' : (a₁ + b₂) ^ 2 + (a₁ + b₂) ^ 2 + (a₄ + d) ^ 2 + (a₁ + b₂ + b₂) ^ 2 = 1 := by
        simpa [ha₂, hb₁] using hr1
      have ha₄ : a₄ = a₁ + b₂ := by
        have h := (mul_eq_zero.mp (show (2 : K) * d * (a₁ + b₂ - a₄) = 0 by
          linear_combination hr0' - hr1')).resolve_left (mul_ne_zero h2ne hd)
        linear_combination -h
      have hr1'' : (a₁ + b₂) ^ 2 + (a₁ + b₂) ^ 2 + (a₁ + b₂ + d) ^ 2 + (a₁ + b₂ + b₂) ^ 2 = 1 := by
        simpa [ha₄] using hr1'
      have hr3' : (a₁ + b₂) ^ 2 + (a₁ + b₂ + b₂) ^ 2 + (a₁ + b₂ + b₂) ^ 2 + (a₁ + d) ^ 2 = 1 := by
        simpa [ha₂, hb₁, ha₄] using hr3
      have hd_eq : d = b₂ := sub_eq_zero.mp ((mul_eq_zero.mp (show (2 : K) * b₂ * (d - b₂) = 0 by
        linear_combination hr1'' - hr3')).resolve_left (mul_ne_zero h2ne hb₂))
      exact isPermutative_of_row_perms M permFour13_24 permFour234 permFour132
        (by simp [M, ha₃, ha₂, hb₁, ha₄, hd_eq])
        (by simp [M, ha₃, ha₂, hb₁, ha₄, hd_eq])
        (by simp [M, ha₃, ha₂, hb₁, ha₄, hd_eq])
    · have hr1' : (a₁ + b₂) ^ 2 + a₁ ^ 2 + (a₄ + d) ^ 2 + (a₁ + b₂) ^ 2 = 1 := by
        simpa [ha₂, hb₁] using hr1
      have hr3' : a₄ ^ 2 + (a₁ + b₂) ^ 2 + (a₁ + b₂) ^ 2 + (a₁ + d) ^ 2 = 1 := by
        simpa [ha₂, hb₁] using hr3
      have ha₄ : a₄ = a₁ := sub_eq_zero.mp ((mul_eq_zero.mp (show (2 : K) * d * (a₄ - a₁) = 0 by
        linear_combination hr1' - hr3')).resolve_left (mul_ne_zero h2ne hd))
      have hr3'' : a₁ ^ 2 + (a₁ + b₂) ^ 2 + (a₁ + b₂) ^ 2 + (a₁ + d) ^ 2 = 1 := by
        simpa [ha₄] using hr3'
      have hr0' : a₁ ^ 2 + (a₁ + b₂ + d) ^ 2 + (a₁ + b₂) ^ 2 + a₁ ^ 2 = 1 := by
        simpa [hb₁, ha₄] using hr0_s
      exact (mul_ne_zero (mul_ne_zero h2ne hb₂) hd (by linear_combination hr0' - hr3'')).elim

private lemma isOrthogonalPermutative_of_mem_sup_zero_two_four {K : Type*} [Field K] [CharZero K]
    {A : Matrix (Fin 4) (Fin 4) K}
    (hA : A ∈ permSubspaceL K 0 ⊔ permSubspaceL K 2 ⊔ permSubspaceL K 4)
    (hOrth : A ∈ Matrix.orthogonalGroup (Fin 4) K) :
    A.IsOrthogonalPermutative := by
  obtain ⟨xy, hxy, z, hz, rfl⟩ := Submodule.mem_sup.mp hA
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hxy
  by_cases he0 : z = 0
  · subst he0; rw [add_zero] at hOrth ⊢
    exact isOrthogonalPermutative_of_mem_sup_permSubspaceL 0 2
      (Submodule.mem_sup.mpr ⟨x, hx, y, hy, rfl⟩) hOrth
  by_cases hy0 : y = 0
  · subst hy0; rw [add_zero] at hOrth ⊢
    exact isOrthogonalPermutative_of_mem_sup_permSubspaceL 0 4
      (Submodule.mem_sup.mpr ⟨x, hx, z, hz, rfl⟩) hOrth
  obtain ⟨a₁, a₂, a₃, a₄, hxeq⟩ := mem_permSubspaceL_zero_iff_eq_of.mp hx
  obtain ⟨c₁, c₂, hy_smul⟩ := mem_permSubspaceL_two_iff.mp hy
  obtain ⟨e, hz_smul⟩ := mem_permSubspaceL_four_iff.mp hz
  have he : e ≠ 0 := fun h ↦ he0 (by simp [hz_smul, h])
  have hyeq := hy_smul.trans (permSubspaceL_two_linComb_eq c₁ c₂)
  have hzeq := hz_smul.trans (permSubspaceL_four_linComb_eq e)
  let M : Matrix (Fin 4) (Fin 4) K := Matrix.of
    ![![a₂ + c₂ + e, a₁ + c₁, a₃, a₄],
      ![a₁, a₂, a₄ + c₂ + e, a₃ + c₁],
      ![a₃, a₄ + e, a₁ + c₁, a₂ + c₂],
      ![a₄ + c₁, a₃ + c₂, a₂, a₁ + e]]
  refine isOrthogonalPermutative_of_eq_matrix (M := M)
    (by rw [hxeq, hyeq, hzeq]; ext i j; fin_cases i <;> fin_cases j <;> simp [M, add_assoc])
    hOrth fun hOrth ↦ ?_
  have h2ne : (2 : K) ≠ 0 := two_ne_zero
  have hr0 : (a₂ + c₂ + e) ^ 2 + (a₁ + c₁) ^ 2 + a₃ ^ 2 + a₄ ^ 2 = 1 := by
    simpa [M] using row_norm_sq_four hOrth 0
  have hr1 : a₁ ^ 2 + a₂ ^ 2 + (a₄ + c₂ + e) ^ 2 + (a₃ + c₁) ^ 2 = 1 := by
    simpa [M] using row_norm_sq_four hOrth 1
  have hr2 : a₃ ^ 2 + (a₄ + e) ^ 2 + (a₁ + c₁) ^ 2 + (a₂ + c₂) ^ 2 = 1 := by
    simpa [M] using row_norm_sq_four hOrth 2
  have hr3 : (a₄ + c₁) ^ 2 + (a₃ + c₂) ^ 2 + a₂ ^ 2 + (a₁ + e) ^ 2 = 1 := by
    simpa [M] using row_norm_sq_four hOrth 3
  have hc0 : (a₂ + c₂ + e) ^ 2 + a₁ ^ 2 + a₃ ^ 2 + (a₄ + c₁) ^ 2 = 1 := by
    simpa [M] using col_norm_sq_four hOrth 0
  have hc1 : (a₁ + c₁) ^ 2 + a₂ ^ 2 + (a₄ + e) ^ 2 + (a₃ + c₂) ^ 2 = 1 := by
    simpa [M] using col_norm_sq_four hOrth 1
  have hc2 : a₃ ^ 2 + (a₄ + c₂ + e) ^ 2 + (a₁ + c₁) ^ 2 + a₂ ^ 2 = 1 := by
    simpa [M] using col_norm_sq_four hOrth 2
  by_cases hc₁ : c₁ = 0
  · have hc₂ : c₂ ≠ 0 := fun hc₂ ↦ hy0 (by simp [hy_smul, hc₁, hc₂])
    have ha₃ : a₃ = a₂ := (sub_eq_zero.mp ((mul_eq_zero.mp (show (2 : K) * c₂ * (a₂ - a₃) = 0 by
      linear_combination hr2 - hc1)).resolve_left (mul_ne_zero h2ne hc₂))).symm
    have hr2' : a₂ ^ 2 + (a₄ + e) ^ 2 + a₁ ^ 2 + (a₂ + c₂) ^ 2 = 1 := by
      simpa [hc₁, ha₃] using hr2
    have hr3' : a₄ ^ 2 + (a₂ + c₂) ^ 2 + a₂ ^ 2 + (a₁ + e) ^ 2 = 1 := by
      simpa [hc₁, ha₃] using hr3
    have ha₄ : a₄ = a₁ := sub_eq_zero.mp ((mul_eq_zero.mp (show (2 : K) * e * (a₄ - a₁) = 0 by
      linear_combination hr2' - hr3')).resolve_left (mul_ne_zero h2ne he))
    have hr2'' : a₂ ^ 2 + (a₁ + e) ^ 2 + a₁ ^ 2 + (a₂ + c₂) ^ 2 = 1 := by
      simpa [ha₄] using hr2'
    have hr0' : (a₂ + c₂ + e) ^ 2 + a₁ ^ 2 + a₂ ^ 2 + a₁ ^ 2 = 1 := by
      simpa [hc₁, ha₃, ha₄] using hr0
    have ha₁ : a₁ = a₂ + c₂ := by
      have h := (mul_eq_zero.mp (show (2 : K) * e * (a₂ + c₂ - a₁) = 0 by
        linear_combination hr0' - hr2'')).resolve_left (mul_ne_zero h2ne he)
      linear_combination -h
    have hr0'' : (a₂ + c₂ + e) ^ 2 + (a₂ + c₂) ^ 2 + a₂ ^ 2 + (a₂ + c₂) ^ 2 = 1 := by
      simpa [ha₁] using hr0'
    have hr1' : (a₂ + c₂) ^ 2 + a₂ ^ 2 + (a₂ + c₂ + c₂ + e) ^ 2 + a₂ ^ 2 = 1 := by
      simpa [hc₁, ha₃, ha₄, ha₁] using hr1
    have he_eq : e = -c₂ := by
      have h := (mul_eq_zero.mp (show -(2 : K) * c₂ * (e + c₂) = 0 by
        linear_combination hr0'' - hr1')).resolve_left
        (mul_ne_zero (neg_ne_zero.mpr h2ne) hc₂)
      linear_combination h
    exact isPermutative_of_row_perms M permFour12_34 permFour23 permFour1243
      (by simp [M, hc₁, ha₃, ha₄, ha₁, he_eq])
      (by simp [M, hc₁, ha₃, ha₄, ha₁, he_eq])
      (by simp [M, hc₁, ha₃, ha₄, ha₁, he_eq])
  · have ha₄ : a₄ = a₁ := (sub_eq_zero.mp ((mul_eq_zero.mp (show (2 : K) * c₁ * (a₁ - a₄) = 0 by
      linear_combination hr0 - hc0)).resolve_left (mul_ne_zero h2ne hc₁))).symm
    have ha₃ : a₃ = a₁ := sub_eq_zero.mp ((mul_eq_zero.mp (show (2 : K) * c₁ * (a₃ - a₁) = 0 by
      linear_combination hr1 - hc2)).resolve_left (mul_ne_zero h2ne hc₁))
    by_cases hc₂ : c₂ = 0
    · have hr0' : (a₂ + e) ^ 2 + (a₁ + c₁) ^ 2 + a₁ ^ 2 + a₁ ^ 2 = 1 := by
        simpa [hc₂, ha₃, ha₄] using hr0
      have hr1' : a₁ ^ 2 + a₂ ^ 2 + (a₁ + e) ^ 2 + (a₁ + c₁) ^ 2 = 1 := by
        simpa [hc₂, ha₃, ha₄] using hr1
      have ha₂ : a₂ = a₁ := sub_eq_zero.mp ((mul_eq_zero.mp (show (2 : K) * e * (a₂ - a₁) = 0 by
        linear_combination hr0' - hr1')).resolve_left (mul_ne_zero h2ne he))
      exact isPermutative_of_row_perms M permFour13_24 permFour132 permFour1234
        (by simp [M, hc₂, ha₄, ha₃, ha₂]) (by simp [M, hc₂, ha₄, ha₃, ha₂])
        (by simp [M, hc₂, ha₄, ha₃, ha₂])
    · have ha₂ : a₂ = a₁ := (sub_eq_zero.mp ((mul_eq_zero.mp (show (2 : K) * c₂ * (a₂ - a₃) = 0 by
        linear_combination hr2 - hc1)).resolve_left (mul_ne_zero h2ne hc₂))).trans ha₃
      have hr0' : (a₁ + c₂ + e) ^ 2 + (a₁ + c₁) ^ 2 + a₁ ^ 2 + a₁ ^ 2 = 1 := by
        simpa [ha₂, ha₃, ha₄] using hr0
      have hr2' : a₁ ^ 2 + (a₁ + e) ^ 2 + (a₁ + c₁) ^ 2 + (a₁ + c₂) ^ 2 = 1 := by
        simpa [ha₂, ha₃, ha₄] using hr2
      exact (mul_ne_zero (mul_ne_zero h2ne hc₂) he (by linear_combination hr0' - hr2')).elim

private lemma isOrthogonalPermutative_of_mem_sup_zero_one_two {K : Type*} [Field K] [CharZero K]
    {A : Matrix (Fin 4) (Fin 4) K}
    (hA : A ∈ permSubspaceL K 0 ⊔ permSubspaceL K 1 ⊔ permSubspaceL K 2)
    (hOrth : A ∈ Matrix.orthogonalGroup (Fin 4) K) :
    A.IsOrthogonalPermutative := by
  obtain ⟨xy, hxy, z, hz, rfl⟩ := Submodule.mem_sup.mp hA
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hxy
  by_cases hz0 : z = 0
  · subst hz0; rw [add_zero] at hOrth ⊢
    exact isOrthogonalPermutative_of_mem_sup_permSubspaceL 0 1
      (Submodule.mem_sup.mpr ⟨x, hx, y, hy, rfl⟩) hOrth
  by_cases hy0 : y = 0
  · subst hy0; rw [add_zero] at hOrth ⊢
    exact isOrthogonalPermutative_of_mem_sup_permSubspaceL 0 2
      (Submodule.mem_sup.mpr ⟨x, hx, z, hz, rfl⟩) hOrth
  obtain ⟨a₁, a₂, a₃, a₄, hxeq⟩ := mem_permSubspaceL_zero_iff_eq_of.mp hx
  obtain ⟨b₁, b₂, hy_smul⟩ := mem_permSubspaceL_one_iff.mp hy
  obtain ⟨c₁, c₂, hz_smul⟩ := mem_permSubspaceL_two_iff.mp hz
  have hyeq := hy_smul.trans (permSubspaceL_one_linComb_eq b₁ b₂)
  have hzeq := hz_smul.trans (permSubspaceL_two_linComb_eq c₁ c₂)
  let M : Matrix (Fin 4) (Fin 4) K := Matrix.of
    ![![a₂ + b₁ + c₂, a₁ + b₂ + c₁, a₃, a₄],
      ![a₁ + b₂, a₂, a₄ + c₂, a₃ + b₁ + c₁],
      ![a₃, a₄, a₁ + b₁ + c₁, a₂ + b₂ + c₂],
      ![a₄ + c₁, a₃ + b₁ + c₂, a₂ + b₂, a₁]]
  refine isOrthogonalPermutative_of_eq_matrix (M := M)
    (by rw [hxeq, hyeq, hzeq]; ext i j; fin_cases i <;> fin_cases j <;> simp [M, add_assoc])
    hOrth fun hOrth ↦ ?_
  have h2ne : (2 : K) ≠ 0 := two_ne_zero
  have hr0 : (a₂ + b₁ + c₂) ^ 2 + (a₁ + b₂ + c₁) ^ 2 + a₃ ^ 2 + a₄ ^ 2 = 1 := by
    simpa [M] using row_norm_sq_four hOrth 0
  have hr1 : (a₁ + b₂) ^ 2 + a₂ ^ 2 + (a₄ + c₂) ^ 2 + (a₃ + b₁ + c₁) ^ 2 = 1 := by
    simpa [M] using row_norm_sq_four hOrth 1
  have hr2 : a₃ ^ 2 + a₄ ^ 2 + (a₁ + b₁ + c₁) ^ 2 + (a₂ + b₂ + c₂) ^ 2 = 1 := by
    simpa [M] using row_norm_sq_four hOrth 2
  have hr3 : (a₄ + c₁) ^ 2 + (a₃ + b₁ + c₂) ^ 2 + (a₂ + b₂) ^ 2 + a₁ ^ 2 = 1 := by
    simpa [M] using row_norm_sq_four hOrth 3
  have hc0 : (a₂ + b₁ + c₂) ^ 2 + (a₁ + b₂) ^ 2 + a₃ ^ 2 + (a₄ + c₁) ^ 2 = 1 := by
    simpa [M] using col_norm_sq_four hOrth 0
  have hc1 : (a₁ + b₂ + c₁) ^ 2 + a₂ ^ 2 + a₄ ^ 2 + (a₃ + b₁ + c₂) ^ 2 = 1 := by
    simpa [M] using col_norm_sq_four hOrth 1
  have hc2 : a₃ ^ 2 + (a₄ + c₂) ^ 2 + (a₁ + b₁ + c₁) ^ 2 + (a₂ + b₂) ^ 2 = 1 := by
    simpa [M] using col_norm_sq_four hOrth 2
  have hc3 : a₄ ^ 2 + (a₃ + b₁ + c₁) ^ 2 + (a₂ + b₂ + c₂) ^ 2 + a₁ ^ 2 = 1 := by
    simpa [M] using col_norm_sq_four hOrth 3
  have h1 : c₁ = 0 ∨ a₄ = a₁ + b₂ := by
    rcases mul_eq_zero.mp ((mul_eq_zero.mp (show (2 : K) * (c₁ * (a₁ + b₂ - a₄)) = 0 by
        linear_combination hr0 - hc0)).resolve_left h2ne) with h | h
    · exact Or.inl h
    · exact Or.inr (by linear_combination -h)
  have h2 : c₂ = 0 ∨ a₄ = a₂ + b₂ := by
    rcases mul_eq_zero.mp ((mul_eq_zero.mp (show (2 : K) * (c₂ * (a₂ + b₂ - a₄)) = 0 by
        linear_combination hr2 - hc2)).resolve_left h2ne) with h | h
    · exact Or.inl h
    · exact Or.inr (by linear_combination -h)
  have h3 : b₁ + c₁ = 0 ∨ a₃ = a₁ := by
    rcases mul_eq_zero.mp ((mul_eq_zero.mp (show (2 : K) * ((b₁ + c₁) * (a₁ - a₃)) = 0 by
        linear_combination hr2 - hc3)).resolve_left h2ne) with h | h
    · exact Or.inl h
    · exact Or.inr (by linear_combination -h)
  have h4 : b₁ + c₂ = 0 ∨ a₃ = a₂ := by
    rcases mul_eq_zero.mp ((mul_eq_zero.mp (show (2 : K) * ((b₁ + c₂) * (a₂ - a₃)) = 0 by
        linear_combination hr0 - hc1)).resolve_left h2ne) with h | h
    · exact Or.inl h
    · exact Or.inr (by linear_combination -h)
  have h5 : (b₁ - b₂) * (a₂ - a₁ + c₂ - c₁) = 0 := (mul_eq_zero.mp
    (show (2 : K) * ((b₁ - b₂) * (a₂ - a₁ + c₂ - c₁)) = 0 by
      linear_combination hr0 - hr2)).resolve_left h2ne
  by_cases hc₁ : c₁ = 0
  · have hc₂ : c₂ ≠ 0 := fun hc₂ ↦ hz0 (by simp [hz_smul, hc₁, hc₂])
    have ha₄ : a₄ = a₂ + b₂ := h2.resolve_left hc₂
    by_cases hb₁ : b₁ = 0
    · have hb₂ : b₂ ≠ 0 := fun hb₂ ↦ hy0 (by simp [hy_smul, hb₁, hb₂])
      have ha₃ : a₃ = a₂ := h4.resolve_left (by simpa [hb₁] using hc₂)
      have ha₁ : a₁ = a₂ + c₂ := by
        have h : -b₂ * (a₂ - a₁ + c₂) = 0 := by simpa [hb₁, hc₁] using h5
        have h' := (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hb₂)
        linear_combination -h'
      have hr0' : (a₂ + c₂) ^ 2 + (a₂ + c₂ + b₂) ^ 2 + a₂ ^ 2 + (a₂ + b₂) ^ 2 = 1 := by
        simpa [hc₁, hb₁, ha₄, ha₃, ha₁] using hr0
      have hr1' : (a₂ + c₂ + b₂) ^ 2 + a₂ ^ 2 + (a₂ + b₂ + c₂) ^ 2 + a₂ ^ 2 = 1 := by
        simpa [hc₁, hb₁, ha₄, ha₃, ha₁] using hr1
      exact (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h2ne) hb₂) hc₂
        (by linear_combination hr0' - hr1')).elim
    · have ha₃ : a₃ = a₁ := h3.resolve_left (by simpa [hc₁] using hb₁)
      by_cases ha₂₁ : a₂ = a₁
      · have hb₁₂ : b₁ = b₂ := by
          have h : (b₁ - b₂) * c₂ = 0 := by simpa [ha₂₁, hc₁] using h5
          exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hc₂)
        exact isPermutative_of_row_perms M permFour123 permFour134 permFour12_34
          (by simp [M, hc₁, ha₄, ha₃, ha₂₁, hb₁₂])
          (by simp [M, hc₁, ha₄, ha₃, ha₂₁, hb₁₂])
          (by simp [M, hc₁, ha₄, ha₃, ha₂₁, hb₁₂])
      · have hc₂_eq : c₂ = -b₁ := by
          have h := h4.resolve_right fun h' ↦ ha₂₁ (h'.symm.trans ha₃)
          linear_combination h
        have hr0' : a₂ ^ 2 + (a₁ + b₂) ^ 2 + a₁ ^ 2 + (a₂ + b₂) ^ 2 = 1 := by
          simpa [hc₁, hc₂_eq, ha₃, ha₄] using hr0
        have hr3' : (a₂ + b₂) ^ 2 + a₁ ^ 2 + (a₂ + b₂) ^ 2 + a₁ ^ 2 = 1 := by
          simpa [hc₁, hc₂_eq, ha₃, ha₄] using hr3
        have hb₂ : b₂ = 0 := ((mul_eq_zero.mp ((mul_eq_zero.mp (show
          (2 : K) * (b₂ * (a₁ - a₂)) = 0 by linear_combination hr0' - hr3')).resolve_left
          h2ne)).resolve_right fun h ↦ ha₂₁ (sub_eq_zero.mp h).symm)
        have hr0'' : a₂ ^ 2 + a₁ ^ 2 + a₁ ^ 2 + a₂ ^ 2 = 1 := by simpa [hb₂] using hr0'
        have hr1'' : a₁ ^ 2 + a₂ ^ 2 + (a₂ + -b₁) ^ 2 + (a₁ + b₁) ^ 2 = 1 := by
          simpa [hc₁, hc₂_eq, hb₂, ha₃, ha₄] using hr1
        have hb₁_eq : b₁ = a₂ - a₁ := by
          have h := (mul_eq_zero.mp (show (2 : K) * b₁ * (a₂ - a₁ - b₁) = 0 by
            linear_combination hr0'' - hr1'')).resolve_left (mul_ne_zero h2ne hb₁)
          linear_combination -h
        exact isPermutative_of_row_perms M permFour12 permFour12_34 permFour34
          (by simp [M, hc₁, hc₂_eq, hb₂, ha₃, ha₄, hb₁_eq]; ring)
          (by simp [M, hc₁, hc₂_eq, hb₂, ha₃, ha₄, hb₁_eq]; ring)
          (by simp [M, hc₁, hc₂_eq, hb₂, ha₃, ha₄, hb₁_eq]; ring)
  · have ha₄ : a₄ = a₁ + b₂ := h1.resolve_left hc₁
    by_cases hc₂ : c₂ = 0
    · by_cases hb₁ : b₁ = 0
      · have hb₂ : b₂ ≠ 0 := fun hb₂ ↦ hy0 (by simp [hy_smul, hb₁, hb₂])
        have ha₃ : a₃ = a₁ := h3.resolve_left (by simpa [hb₁] using hc₁)
        have ha₂ : a₂ = a₁ + c₁ := by
          have h : -b₂ * (a₂ - a₁ - c₁) = 0 := by simpa [hb₁, hc₂] using h5
          have h' := (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hb₂)
          linear_combination h'
        have hr2' : a₁ ^ 2 + (a₁ + b₂) ^ 2 + (a₁ + c₁) ^ 2 + (a₁ + c₁ + b₂) ^ 2 = 1 := by
          simpa [hc₂, hb₁, ha₄, ha₃, ha₂] using hr2
        have hr3' : (a₁ + b₂ + c₁) ^ 2 + a₁ ^ 2 + (a₁ + c₁ + b₂) ^ 2 + a₁ ^ 2 = 1 := by
          simpa [hc₂, hb₁, ha₄, ha₃, ha₂] using hr3
        exact (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h2ne) hb₂) hc₁
          (by linear_combination hr2' - hr3')).elim
      · have ha₃ : a₃ = a₂ := h4.resolve_left (by simpa [hc₂] using hb₁)
        by_cases ha₁₂ : a₁ = a₂
        · have hb₁₂ : b₁ = b₂ := by
            have h : (b₁ - b₂) * -c₁ = 0 := by simpa [ha₁₂, hc₂] using h5
            exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (neg_ne_zero.mpr hc₁))
          exact isPermutative_of_row_perms M permFour234 permFour132 permFour12_34
            (by simp [M, hc₂, ha₄, ha₃, ha₁₂, hb₁₂])
            (by simp [M, hc₂, ha₄, ha₃, ha₁₂, hb₁₂])
            (by simp [M, hc₂, ha₄, ha₃, ha₁₂, hb₁₂])
        · have hc₁_eq : c₁ = -b₁ := by
            have h := h3.resolve_right fun h' ↦ ha₁₂ (h'.symm.trans ha₃)
            linear_combination h
          have hr1' : (a₁ + b₂) ^ 2 + a₂ ^ 2 + (a₁ + b₂) ^ 2 + a₂ ^ 2 = 1 := by
            simpa [hc₂, hc₁_eq, ha₃, ha₄] using hr1
          have hr2' : a₂ ^ 2 + (a₁ + b₂) ^ 2 + a₁ ^ 2 + (a₂ + b₂) ^ 2 = 1 := by
            simpa [hc₂, hc₁_eq, ha₃, ha₄] using hr2
          have hb₂ : b₂ = 0 := ((mul_eq_zero.mp ((mul_eq_zero.mp (show
            (2 : K) * (b₂ * (a₂ - a₁)) = 0 by linear_combination hr2' - hr1')).resolve_left
            h2ne)).resolve_right fun h ↦ ha₁₂ (sub_eq_zero.mp h).symm)
          have hr2'' : a₂ ^ 2 + a₁ ^ 2 + a₁ ^ 2 + a₂ ^ 2 = 1 := by simpa [hb₂] using hr2'
          have hr3'' : (a₁ + -b₁) ^ 2 + (a₂ + b₁) ^ 2 + a₂ ^ 2 + a₁ ^ 2 = 1 := by
            simpa [hc₂, hc₁_eq, hb₂, ha₃, ha₄] using hr3
          have hb₁_eq : b₁ = a₁ - a₂ := by
            have h := (mul_eq_zero.mp (show (2 : K) * b₁ * (a₁ - a₂ - b₁) = 0 by
              linear_combination hr2'' - hr3'')).resolve_left (mul_ne_zero h2ne hb₁)
            linear_combination -h
          exact isPermutative_of_row_perms M permFour34 permFour12_34 permFour12
            (by simp [M, hc₂, hc₁_eq, hb₂, ha₃, ha₄, hb₁_eq])
            (by simp [M, hc₂, hc₁_eq, hb₂, ha₃, ha₄, hb₁_eq]; ring)
            (by simp [M, hc₂, hc₁_eq, hb₂, ha₃, ha₄, hb₁_eq])
    · have ha₂ : a₂ = a₁ := by
        have h4' := h2.resolve_left hc₂
        linear_combination ha₄ - h4'
      by_cases ha₃₁ : a₃ = a₁
      · have h5' : b₁ - b₂ = 0 ∨ c₂ - c₁ = 0 := by simpa [ha₂] using h5
        rcases h5' with hb₁₂ | hc₂₁
        · have hb₁_eq : b₁ = b₂ := sub_eq_zero.mp hb₁₂
          exact isPermutative_of_row_perms M permFour1423 permFour1324 permFour12_34
            (by simp [M, ha₄, ha₂, ha₃₁, hb₁_eq])
            (by simp [M, ha₄, ha₂, ha₃₁, hb₁_eq])
            (by simp [M, ha₄, ha₂, ha₃₁, hb₁_eq])
        · have hc₂_eq : c₂ = c₁ := sub_eq_zero.mp hc₂₁
          exact isPermutative_of_row_perms M permFour14_23 permFour13_24 permFour12_34
            (by simp [M, ha₄, ha₂, ha₃₁, hc₂_eq])
            (by simp [M, ha₄, ha₂, ha₃₁, hc₂_eq])
            (by simp [M, ha₄, ha₂, ha₃₁, hc₂_eq])
      · have hc₁_eq : c₁ = -b₁ := by linear_combination h3.resolve_right ha₃₁
        have hc₂_eq : c₂ = -b₁ := by
          linear_combination h4.resolve_right fun h ↦ ha₃₁ (h.trans ha₂)
        exact isPermutative_of_row_perms M permFour1432 permFour13_24 permFour1234
          (by simp [M, ha₄, ha₂, hc₁_eq, hc₂_eq])
          (by simp [M, ha₄, ha₂, hc₁_eq, hc₂_eq])
          (by simp [M, ha₄, ha₂, hc₁_eq, hc₂_eq])

/-- **Ordered-pair `i < j` formulation on `L_1 ⊕ L_i ⊕ L_j`**: over any characteristic-zero field
`K`, for `1 ≤ i < j` in `Fin 5` with `(i, j) ≠ (1, 4)` and `(i, j) ≠ (2, 3)`, every orthogonal
matrix in `permSubspaceL K 0 ⊔ permSubspaceL K i ⊔ permSubspaceL K j` is an orthogonal permutative
matrix. -/
theorem isOrthogonalPermutative_of_mem_sup_permSubspaceL_zero_of_lt {K : Type*} [Field K]
    [CharZero K] {i j : Fin 5} (hi : 1 ≤ i) (hij : i < j)
    (h14 : ¬ (i = 1 ∧ j = 4)) (h23 : ¬ (i = 2 ∧ j = 3))
    {A : Matrix (Fin 4) (Fin 4) K}
    (hA : A ∈ permSubspaceL K 0 ⊔ permSubspaceL K i ⊔ permSubspaceL K j)
    (hOrth : A ∈ Matrix.orthogonalGroup (Fin 4) K) :
    A.IsOrthogonalPermutative := by
  fin_cases i <;> fin_cases j
  any_goals try exact absurd hi (by decide)
  any_goals try exact absurd hij (by decide)
  · exact isOrthogonalPermutative_of_mem_sup_zero_one_two hA hOrth
  · exact isOrthogonalPermutative_of_mem_sup_zero_one_three hA hOrth
  · exact (h14 ⟨rfl, rfl⟩).elim
  · exact (h23 ⟨rfl, rfl⟩).elim
  · exact isOrthogonalPermutative_of_mem_sup_zero_two_four hA hOrth
  · exact isOrthogonalPermutative_of_mem_sup_zero_three_four hA hOrth

/-- **Unordered non-exceptional triples `L_1 ⊕ L_i ⊕ L_j`**: over any
characteristic-zero field `K`, for `i, j ∈ {1, 2, 3, 4}` (`L_2, …, L_5`) with unordered pair
`{i, j} ≠ {1, 4}` (`{L_2, L_5}`) and `{i, j} ≠ {2, 3}` (`{L_3, L_4}`), every orthogonal matrix in
`permSubspaceL K 0 ⊔ permSubspaceL K i ⊔ permSubspaceL K j` is an orthogonal permutative matrix. -/
theorem isOrthogonalPermutative_of_mem_sup_permSubspaceL_zero {K : Type*} [Field K] [CharZero K]
    {i j : Fin 5} (hi : i ∈ ({1, 2, 3, 4} : Set (Fin 5)))
    (hj : j ∈ ({1, 2, 3, 4} : Set (Fin 5)))
    (h14 : ({i, j} : Set (Fin 5)) ≠ {1, 4}) (h23 : ({i, j} : Set (Fin 5)) ≠ {2, 3})
    {A : Matrix (Fin 4) (Fin 4) K}
    (hA : A ∈ permSubspaceL K 0 ⊔ permSubspaceL K i ⊔ permSubspaceL K j)
    (hOrth : A ∈ Matrix.orthogonalGroup (Fin 4) K) :
    A.IsOrthogonalPermutative := by
  have hi1 : 1 ≤ i := by rcases hi with rfl | rfl | rfl | rfl <;> decide
  have hj1 : 1 ≤ j := by rcases hj with rfl | rfl | rfl | rfl <;> decide
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact isOrthogonalPermutative_of_mem_sup_permSubspaceL_zero_of_lt hi1 hij
      (by rintro ⟨rfl, rfl⟩; exact h14 rfl) (by rintro ⟨rfl, rfl⟩; exact h23 rfl) hA hOrth
  · rw [sup_assoc, sup_idem] at hA
    exact isOrthogonalPermutative_of_mem_sup_permSubspaceL 0 i hA hOrth
  · have hswap : permSubspaceL K 0 ⊔ permSubspaceL K i ⊔ permSubspaceL K j =
        permSubspaceL K 0 ⊔ permSubspaceL K j ⊔ permSubspaceL K i := by
      rw [sup_assoc, sup_comm (permSubspaceL K i), ← sup_assoc]
    rw [hswap] at hA
    exact isOrthogonalPermutative_of_mem_sup_permSubspaceL_zero_of_lt hj1 hji
      (by rintro ⟨rfl, rfl⟩; exact h14 (Set.pair_comm 4 1))
      (by rintro ⟨rfl, rfl⟩; exact h23 (Set.pair_comm 3 2)) hA hOrth

/-- Real specialization of `isOrthogonalPermutative_of_mem_sup_permSubspaceL_zero`. -/
theorem isOrthogonalPermutative_of_mem_sup_permSubspaceL_zero_real
    {i j : Fin 5} (hi : i ∈ ({1, 2, 3, 4} : Set (Fin 5)))
    (hj : j ∈ ({1, 2, 3, 4} : Set (Fin 5)))
    (h14 : ({i, j} : Set (Fin 5)) ≠ {1, 4}) (h23 : ({i, j} : Set (Fin 5)) ≠ {2, 3})
    {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : A ∈ permSubspaceL ℝ 0 ⊔ permSubspaceL ℝ i ⊔ permSubspaceL ℝ j)
    (hOrth : A ∈ Matrix.orthogonalGroup (Fin 4) ℝ) :
    A.IsOrthogonalPermutative :=
  isOrthogonalPermutative_of_mem_sup_permSubspaceL_zero hi hj h14 h23 hA hOrth

/-- **Counterexample to literal ordered-pair exclusion on `L_1 ⊕ L_i ⊕ L_j`**: for both reversed
ordered pairs `(i, j) = (4, 1)` (`(5, 2) ∉ {(2, 5), (3, 4)}`, `L_1 ⊕ L_5 ⊕ L_2`) and
`(i, j) = (3, 2)` (`(4, 3) ∉ {(2, 5), (3, 4)}`, `L_1 ⊕ L_4 ⊕ L_3`), there exists a real orthogonal
matrix in `permSubspaceL ℝ 0 ⊔ permSubspaceL ℝ i ⊔ permSubspaceL ℝ j` that is not permutative. -/
theorem counterexample_thm1_3L_ordered_pairs :
    ((4 : Fin 5), (1 : Fin 5)) ∉ ({(1, 4), (2, 3)} : Set (Fin 5 × Fin 5)) ∧
      ((3 : Fin 5), (2 : Fin 5)) ∉ ({(1, 4), (2, 3)} : Set (Fin 5 × Fin 5)) ∧
      (∃ A : Matrix (Fin 4) (Fin 4) ℝ,
        A ∈ permSubspaceL ℝ 0 ⊔ permSubspaceL ℝ 4 ⊔ permSubspaceL ℝ 1 ∧
          A ∈ Matrix.orthogonalGroup (Fin 4) ℝ ∧ ¬ A.IsOrthogonalPermutative) ∧
      (∃ B : Matrix (Fin 4) (Fin 4) ℝ,
        B ∈ permSubspaceL ℝ 0 ⊔ permSubspaceL ℝ 3 ⊔ permSubspaceL ℝ 2 ∧
          B ∈ Matrix.orthogonalGroup (Fin 4) ℝ ∧ ¬ B.IsOrthogonalPermutative) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · let A : Matrix (Fin 4) (Fin 4) ℝ :=
      -(1 / 3 : ℝ) • permFour34.permMatrix ℝ + (2 / 3 : ℝ) • permFour23.permMatrix ℝ +
        (2 / 3 : ℝ) • permFour24.permMatrix ℝ
    refine ⟨A, ?_, ?_, ?_⟩
    · refine Submodule.mem_sup.mpr ⟨_, Submodule.mem_sup.mpr ⟨_, ?_, _, ?_, rfl⟩, _, ?_, rfl⟩
      · exact mem_permSubspaceL_zero_iff.mpr ⟨0, -(1 / 3), 0, 0, by simp⟩
      · exact mem_permSubspaceL_four_iff.mpr ⟨2 / 3, rfl⟩
      · exact mem_permSubspaceL_one_iff.mpr ⟨2 / 3, 0, by simp⟩
    · rw [mem_orthogonalGroup_iff]
      ext r s
      simp only [Matrix.mul_apply, Fin.sum_univ_four, transpose_apply, Matrix.one_apply, A]
      fin_cases r <;> fin_cases s <;> simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
        Equiv.toPEquiv_apply] <;> norm_num
    · intro hOPM
      obtain ⟨σ, hσ⟩ := (isPermutative_iff A).mp hOPM.isPermutative 0 1
      have h10 := hσ 1
      have hA11 : A 1 1 = -(1 / 3 : ℝ) := by
        simp [A, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
      rw [hA11] at h10
      generalize σ 1 = k at h10
      fin_cases k <;>
        simp [A, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply] at h10;
        norm_num at h10
  · let B : Matrix (Fin 4) (Fin 4) ℝ :=
      (2 / 3 : ℝ) • permFour14_23.permMatrix ℝ + -(1 / 3 : ℝ) • permFour123.permMatrix ℝ +
        (2 / 3 : ℝ) • permFour234.permMatrix ℝ
    refine ⟨B, ?_, ?_, ?_⟩
    · refine Submodule.mem_sup.mpr ⟨_, Submodule.mem_sup.mpr ⟨_, ?_, _, ?_, rfl⟩, _, ?_, rfl⟩
      · exact mem_permSubspaceL_zero_iff.mpr ⟨0, 0, 0, 2 / 3, by simp⟩
      · exact mem_permSubspaceL_three_iff.mpr ⟨-(1 / 3), rfl⟩
      · exact mem_permSubspaceL_two_iff.mpr ⟨0, 2 / 3, by simp⟩
    · rw [mem_orthogonalGroup_iff]
      ext r s
      simp only [Matrix.mul_apply, Fin.sum_univ_four, transpose_apply, Matrix.one_apply, B]
      fin_cases r <;> fin_cases s <;> simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
        Equiv.toPEquiv_apply] <;> norm_num
    · intro hOPM
      obtain ⟨σ, hσ⟩ := (isPermutative_iff B).mp hOPM.isPermutative 1 0
      have h01 := hσ 1
      have hB01 : B 0 1 = -(1 / 3 : ℝ) := by
        simp [B, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
      rw [hB01] at h01
      generalize σ 1 = k at h01
      fin_cases k <;>
        simp [B, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply] at h01;
        norm_num at h01

end TripleWithL1

/-! ### 5. Triple and quadruple subspaces among `L_2, …, L_5` (Theorem 3.9 and `L_2 ⊕ … ⊕ L_5`) -/

section TripleAndQuadrupleWithoutL1

/-- Explicit orthogonal matrix `-(1 / 3) • P_{(12)(34)} + (2 / 3) • P_{(124)} +
(2 / 3) • P_{(123)}` in `L_2 ⊕ L_3 ⊕ L_4` (and hence in `L_2 ⊕ L_3 ⊕ L_4 ⊕ L_5`) that is neither
permutative nor an orthogonal permutative matrix over any characteristic-zero field. -/
def subspaceL234Counterexample (K : Type*) [Field K] : Matrix (Fin 4) (Fin 4) K :=
  -(1 / 3 : K) • permFour12_34.permMatrix K + (2 / 3 : K) • permFour124.permMatrix K +
    (2 / 3 : K) • permFour123.permMatrix K

theorem subspaceL234Counterexample_def (K : Type*) [Field K] :
    subspaceL234Counterexample K =
      -(1 / 3 : K) • permFour12_34.permMatrix K + (2 / 3 : K) • permFour124.permMatrix K +
        (2 / 3 : K) • permFour123.permMatrix K := by
  rfl

/-- Over any characteristic-zero field `K`, `subspaceL234Counterexample K` belongs to both
`L_2 ⊕ L_3 ⊕ L_4` and `L_2 ⊕ L_3 ⊕ L_4 ⊕ L_5` and is orthogonal, yet is neither permutative nor an
orthogonal permutative matrix. -/
theorem subspaceL234Counterexample_props {K : Type*} [Field K] [CharZero K] :
    subspaceL234Counterexample K ∈
        permSubspaceL K 1 ⊔ permSubspaceL K 2 ⊔ permSubspaceL K 3 ∧
      subspaceL234Counterexample K ∈
        permSubspaceL K 1 ⊔ permSubspaceL K 2 ⊔ permSubspaceL K 3 ⊔ permSubspaceL K 4 ∧
      subspaceL234Counterexample K ∈ Matrix.orthogonalGroup (Fin 4) K ∧
      ¬ (subspaceL234Counterexample K).IsPermutative ∧
      ¬ (subspaceL234Counterexample K).IsOrthogonalPermutative := by
  have hmem123 :
      subspaceL234Counterexample K ∈
        permSubspaceL K 1 ⊔ permSubspaceL K 2 ⊔ permSubspaceL K 3 := by
    refine Submodule.mem_sup.mpr ⟨_, Submodule.mem_sup.mpr ⟨_, ?_, _, ?_, rfl⟩, _, ?_, rfl⟩
    · exact mem_permSubspaceL_one_iff.mpr ⟨0, -(1 / 3), by simp⟩
    · exact mem_permSubspaceL_two_iff.mpr ⟨2 / 3, 0, by simp⟩
    · exact mem_permSubspaceL_three_iff.mpr ⟨2 / 3, rfl⟩
  have hOrth : subspaceL234Counterexample K ∈ Matrix.orthogonalGroup (Fin 4) K := by
    rw [mem_orthogonalGroup_iff]
    ext r s
    simp only [Matrix.mul_apply, Fin.sum_univ_four, transpose_apply, Matrix.one_apply,
      subspaceL234Counterexample]
    fin_cases r <;> fin_cases s <;>
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply] <;> norm_num
  have hNotPerm : ¬ (subspaceL234Counterexample K).IsPermutative := by
    intro hPerm
    obtain ⟨σ, hσ⟩ := (isPermutative_iff (subspaceL234Counterexample K)).mp hPerm 0 1
    have h10 := hσ 0
    have hA10 : subspaceL234Counterexample K 1 0 = -(1 / 3 : K) := by
      simp [subspaceL234Counterexample, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
        Equiv.toPEquiv_apply]
    rw [hA10] at h10
    generalize σ 0 = k at h10
    fin_cases k <;>
      simp [subspaceL234Counterexample, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
        Equiv.toPEquiv_apply] at h10;
      norm_num at h10
  exact ⟨hmem123, Submodule.mem_sup_left hmem123, hOrth, hNotPerm,
    fun hOPM ↦ hNotPerm hOPM.isPermutative⟩

/-- **Shared real counterexample on `L_2 ⊕ L_3 ⊕ L_4` and `L_2 ⊕ L_3 ⊕ L_4 ⊕ L_5`**:
`subspaceL234Counterexample ℝ` belongs to both subspaces and to `Matrix.orthogonalGroup (Fin 4) ℝ`,
yet is neither permutative nor an orthogonal permutative matrix. -/
theorem counterexample_subspace_L2_L3_L4 :
    subspaceL234Counterexample ℝ ∈
        permSubspaceL ℝ 1 ⊔ permSubspaceL ℝ 2 ⊔ permSubspaceL ℝ 3 ∧
      subspaceL234Counterexample ℝ ∈
        permSubspaceL ℝ 1 ⊔ permSubspaceL ℝ 2 ⊔ permSubspaceL ℝ 3 ⊔ permSubspaceL ℝ 4 ∧
      subspaceL234Counterexample ℝ ∈ Matrix.orthogonalGroup (Fin 4) ℝ ∧
      ¬ (subspaceL234Counterexample ℝ).IsPermutative ∧
      ¬ (subspaceL234Counterexample ℝ).IsOrthogonalPermutative :=
  subspaceL234Counterexample_props

/-- Rational (`ℚ`) specialization of `subspaceL234Counterexample_props`. -/
theorem counterexample_subspace_L2_L3_L4_rat :
    subspaceL234Counterexample ℚ ∈
        permSubspaceL ℚ 1 ⊔ permSubspaceL ℚ 2 ⊔ permSubspaceL ℚ 3 ∧
      subspaceL234Counterexample ℚ ∈
        permSubspaceL ℚ 1 ⊔ permSubspaceL ℚ 2 ⊔ permSubspaceL ℚ 3 ⊔ permSubspaceL ℚ 4 ∧
      subspaceL234Counterexample ℚ ∈ Matrix.orthogonalGroup (Fin 4) ℚ ∧
      ¬ (subspaceL234Counterexample ℚ).IsPermutative ∧
      ¬ (subspaceL234Counterexample ℚ).IsOrthogonalPermutative :=
  subspaceL234Counterexample_props

private lemma d_or_e_eq_zero_of_mem_sup_without_zero {K : Type*} [Field K] [CharZero K]
    {y₁ y₂ y₃ y₄ : Matrix (Fin 4) (Fin 4) K}
    (hy₁ : y₁ ∈ permSubspaceL K 1) (hy₂ : y₂ ∈ permSubspaceL K 2)
    (hy₃ : y₃ ∈ permSubspaceL K 3) (hy₄ : y₄ ∈ permSubspaceL K 4)
    (hOrth : y₁ + y₂ + y₃ + y₄ ∈ Matrix.orthogonalGroup (Fin 4) K) :
    y₃ = 0 ∨ y₄ = 0 := by
  obtain ⟨b₁, b₂, hy₁eq⟩ := mem_permSubspaceL_one_iff_eq_of.mp hy₁
  obtain ⟨c₁, c₂, hy₂eq⟩ := mem_permSubspaceL_two_iff_eq_of.mp hy₂
  obtain ⟨d, hy₃smul⟩ := mem_permSubspaceL_three_iff.mp hy₃
  obtain ⟨e, hy₄smul⟩ := mem_permSubspaceL_four_iff.mp hy₄
  have hy₃eq := hy₃smul.trans (permSubspaceL_three_linComb_eq d)
  have hy₄eq := hy₄smul.trans (permSubspaceL_four_linComb_eq e)
  let M : Matrix (Fin 4) (Fin 4) K := Matrix.of
    ![![b₁ + c₂ + e, b₂ + c₁ + d, 0, 0],
      ![b₂, 0, c₂ + d + e, b₁ + c₁],
      ![d, e, b₁ + c₁, b₂ + c₂],
      ![c₁, b₁ + c₂, b₂, d + e]]
  have hM : y₁ + y₂ + y₃ + y₄ = M := by
    rw [hy₁eq, hy₂eq, hy₃eq, hy₄eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, add_assoc]
  rw [hM] at hOrth
  have hr0 : (b₁ + c₂ + e) ^ 2 + (b₂ + c₁ + d) ^ 2 + 0 ^ 2 + 0 ^ 2 = 1 := by
    simpa [M] using row_norm_sq_four hOrth 0
  have hr3 : c₁ ^ 2 + (b₁ + c₂) ^ 2 + b₂ ^ 2 + (d + e) ^ 2 = 1 := by
    simpa [M] using row_norm_sq_four hOrth 3
  have hc0 : (b₁ + c₂ + e) ^ 2 + b₂ ^ 2 + d ^ 2 + c₁ ^ 2 = 1 := by
    simpa [M] using col_norm_sq_four hOrth 0
  have hc1 : (b₂ + c₁ + d) ^ 2 + 0 ^ 2 + e ^ 2 + (b₁ + c₂) ^ 2 = 1 := by
    simpa [M] using col_norm_sq_four hOrth 1
  rcases mul_eq_zero.mp ((mul_eq_zero.mp (show (2 : K) * (d * e) = 0 by
      linear_combination hr0 + hr3 - hc0 - hc1)).resolve_left two_ne_zero) with hd | he
  · exact Or.inl (by simp [hy₃smul, hd])
  · exact Or.inr (by simp [hy₄smul, he])

private lemma isOrthogonalPermutative_of_mem_sup_one_three_four {K : Type*} [Field K] [CharZero K]
    {A : Matrix (Fin 4) (Fin 4) K}
    (hA : A ∈ permSubspaceL K 1 ⊔ permSubspaceL K 3 ⊔ permSubspaceL K 4)
    (hOrth : A ∈ Matrix.orthogonalGroup (Fin 4) K) :
    A.IsOrthogonalPermutative := by
  obtain ⟨xz, hxz, y₄, hy₄, rfl⟩ := Submodule.mem_sup.mp hA
  obtain ⟨y₁, hy₁, y₃, hy₃, rfl⟩ := Submodule.mem_sup.mp hxz
  have hOrth0 : y₁ + 0 + y₃ + y₄ ∈ Matrix.orthogonalGroup (Fin 4) K := by
    simpa [add_zero] using hOrth
  rcases d_or_e_eq_zero_of_mem_sup_without_zero hy₁ (zero_mem _) hy₃ hy₄ hOrth0 with rfl | rfl
  · rw [add_zero] at hOrth ⊢
    exact isOrthogonalPermutative_of_mem_sup_permSubspaceL 1 4
      (Submodule.mem_sup.mpr ⟨y₁, hy₁, y₄, hy₄, rfl⟩) hOrth
  · rw [add_zero] at hOrth ⊢
    exact isOrthogonalPermutative_of_mem_sup_permSubspaceL 1 3 hxz hOrth

private lemma isOrthogonalPermutative_of_mem_sup_two_three_four {K : Type*} [Field K] [CharZero K]
    {A : Matrix (Fin 4) (Fin 4) K}
    (hA : A ∈ permSubspaceL K 2 ⊔ permSubspaceL K 3 ⊔ permSubspaceL K 4)
    (hOrth : A ∈ Matrix.orthogonalGroup (Fin 4) K) :
    A.IsOrthogonalPermutative := by
  obtain ⟨yz, hyz, y₄, hy₄, rfl⟩ := Submodule.mem_sup.mp hA
  obtain ⟨y₂, hy₂, y₃, hy₃, rfl⟩ := Submodule.mem_sup.mp hyz
  have hOrth0 : 0 + y₂ + y₃ + y₄ ∈ Matrix.orthogonalGroup (Fin 4) K := by
    simpa [zero_add] using hOrth
  rcases d_or_e_eq_zero_of_mem_sup_without_zero (zero_mem _) hy₂ hy₃ hy₄ hOrth0 with rfl | rfl
  · rw [add_zero] at hOrth ⊢
    exact isOrthogonalPermutative_of_mem_sup_permSubspaceL 2 4
      (Submodule.mem_sup.mpr ⟨y₂, hy₂, y₄, hy₄, rfl⟩) hOrth
  · rw [add_zero] at hOrth ⊢
    exact isOrthogonalPermutative_of_mem_sup_permSubspaceL 2 3 hyz hOrth

private lemma isOrthogonalPermutative_of_mem_sup_one_two_four {K : Type*} [Field K] [CharZero K]
    {A : Matrix (Fin 4) (Fin 4) K}
    (hA : A ∈ permSubspaceL K 1 ⊔ permSubspaceL K 2 ⊔ permSubspaceL K 4)
    (hOrth : A ∈ Matrix.orthogonalGroup (Fin 4) K) :
    A.IsOrthogonalPermutative := by
  obtain ⟨xy, hxy, z, hz, rfl⟩ := Submodule.mem_sup.mp hA
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hxy
  by_cases hz0 : z = 0
  · subst hz0; rw [add_zero] at hOrth ⊢
    exact isOrthogonalPermutative_of_mem_sup_permSubspaceL 1 2 hxy hOrth
  obtain ⟨b₁, b₂, hxeq⟩ := mem_permSubspaceL_one_iff_eq_of.mp hx
  obtain ⟨c₁, c₂, hyeq⟩ := mem_permSubspaceL_two_iff_eq_of.mp hy
  obtain ⟨e, hz_smul⟩ := mem_permSubspaceL_four_iff.mp hz
  have he : e ≠ 0 := fun h ↦ hz0 (by simp [hz_smul, h])
  have hzeq := hz_smul.trans (permSubspaceL_four_linComb_eq e)
  let M : Matrix (Fin 4) (Fin 4) K := Matrix.of
    ![![b₁ + c₂ + e, b₂ + c₁, 0, 0],
      ![b₂, 0, c₂ + e, b₁ + c₁],
      ![0, e, b₁ + c₁, b₂ + c₂],
      ![c₁, b₁ + c₂, b₂, e]]
  have hM : x + y + z = M := by
    rw [hxeq, hyeq, hzeq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, add_assoc]
  have hOrthM : M ∈ Matrix.orthogonalGroup (Fin 4) K := hM ▸ hOrth
  have ho02 : (b₁ + c₂ + e) * 0 + (b₂ + c₁) * e + 0 * (b₁ + c₁) + 0 * (b₂ + c₂) = 0 := by
    simpa [M] using row_orthog_four hOrthM (i := 0) (j := 2) (by decide)
  have hc₁ : c₁ = -b₂ := by
    have h := (mul_eq_zero.mp (show (b₂ + c₁) * e = 0 by linear_combination ho02)).resolve_right he
    linear_combination h
  have hr0 : (b₁ + c₂ + e) ^ 2 + (b₂ + -b₂) ^ 2 + 0 ^ 2 + 0 ^ 2 = 1 := by
    simpa [M, hc₁] using row_norm_sq_four hOrthM 0
  have hs_ne : b₁ + c₂ + e ≠ 0 := fun h ↦ by rw [h] at hr0; norm_num at hr0
  have ho01 : (b₁ + c₂ + e) * b₂ + (b₂ + -b₂) * 0 + 0 * (c₂ + e) + 0 * (b₁ + -b₂) = 0 := by
    simpa [M, hc₁] using row_orthog_four hOrthM (i := 0) (j := 1) (by decide)
  have hb₂ : b₂ = 0 := (mul_eq_zero.mp (show (b₁ + c₂ + e) * b₂ = 0 by
    linear_combination ho01)).resolve_left hs_ne
  have hc₁0 : c₁ = 0 := by rw [hc₁, hb₂, neg_zero]
  have hc12 : 0 * 0 + 0 * (c₂ + e) + e * b₁ + (b₁ + c₂) * 0 = 0 := by
    simpa [M, hb₂, hc₁0] using col_orthog_four hOrthM (j := 1) (k := 2) (by decide)
  have hb₁ : b₁ = 0 := (mul_eq_zero.mp (show e * b₁ = 0 by linear_combination hc12)).resolve_left he
  have hx0 : x = 0 := by
    rw [hxeq, hb₁, hb₂]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hx0, zero_add] at hOrth ⊢
  exact isOrthogonalPermutative_of_mem_sup_permSubspaceL 2 4
    (Submodule.mem_sup.mpr ⟨y, hy, z, hz, rfl⟩) hOrth

/-- **Ordered-triple `i < j < k` formulation among `L_2, L_3, L_4, L_5`**: over any
characteristic-zero field `K`, for `1 ≤ i < j < k` in `Fin 5` with `(i, j, k) ≠ (1, 2, 3)` (i.e.
the triples `{L_2, L_3, L_5}`, `{L_2, L_4, L_5}`, and `{L_3, L_4, L_5}`), every orthogonal matrix
in `permSubspaceL K i ⊔ permSubspaceL K j ⊔ permSubspaceL K k` is an orthogonal permutative
matrix. -/
theorem isOrthogonalPermutative_of_mem_sup₃_permSubspaceL_of_lt {K : Type*} [Field K]
    [CharZero K] {i j k : Fin 5} (hi : 1 ≤ i) (hij : i < j) (hjk : j < k)
    (h123 : ¬ (i = 1 ∧ j = 2 ∧ k = 3)) {A : Matrix (Fin 4) (Fin 4) K}
    (hA : A ∈ permSubspaceL K i ⊔ permSubspaceL K j ⊔ permSubspaceL K k)
    (hOrth : A ∈ Matrix.orthogonalGroup (Fin 4) K) :
    A.IsOrthogonalPermutative := by
  fin_cases i <;> fin_cases j <;> fin_cases k
  any_goals try exact absurd hi (by decide)
  any_goals try exact absurd hij (by decide)
  any_goals try exact absurd hjk (by decide)
  · exact (h123 ⟨rfl, rfl, rfl⟩).elim
  · exact isOrthogonalPermutative_of_mem_sup_one_two_four hA hOrth
  · exact isOrthogonalPermutative_of_mem_sup_one_three_four hA hOrth
  · exact isOrthogonalPermutative_of_mem_sup_two_three_four hA hOrth

/-- **Orthogonal permutative rigidity on `{L_2, L_3, L_5}`, `{L_2, L_4, L_5}`, and
`{L_3, L_4, L_5}`**: over any characteristic-zero field `K`, for `i, j, k ∈ {1, 2, 3, 4}`
(`L_2, …, L_5`) with `{i, j, k} ≠ {1, 2, 3}` (excluding `L_2 ⊕ L_3 ⊕ L_4`), every orthogonal matrix
in `permSubspaceL K i ⊔ permSubspaceL K j ⊔ permSubspaceL K k` is an orthogonal permutative
matrix. -/
theorem isOrthogonalPermutative_of_mem_sup₃_permSubspaceL {K : Type*} [Field K] [CharZero K]
    {i j k : Fin 5} (hi : i ∈ ({1, 2, 3, 4} : Set (Fin 5)))
    (hj : j ∈ ({1, 2, 3, 4} : Set (Fin 5))) (hk : k ∈ ({1, 2, 3, 4} : Set (Fin 5)))
    (h123 : ({i, j, k} : Set (Fin 5)) ≠ {1, 2, 3}) {A : Matrix (Fin 4) (Fin 4) K}
    (hA : A ∈ permSubspaceL K i ⊔ permSubspaceL K j ⊔ permSubspaceL K k)
    (hOrth : A ∈ Matrix.orthogonalGroup (Fin 4) K) :
    A.IsOrthogonalPermutative := by
  have hle : ∀ {p a b c : Fin 5}, p ∈ ({a, b, c} : Set (Fin 5)) →
      permSubspaceL K p ≤ permSubspaceL K a ⊔ permSubspaceL K b ⊔ permSubspaceL K c := by
    rintro p a b c (rfl | rfl | rfl)
    · exact le_sup_of_le_left le_sup_left
    · exact le_sup_of_le_left le_sup_right
    · exact le_sup_right
  have hnot : (1 : Fin 5) ∉ ({i, j, k} : Set (Fin 5)) ∨
      (2 : Fin 5) ∉ ({i, j, k} : Set (Fin 5)) ∨
      (3 : Fin 5) ∉ ({i, j, k} : Set (Fin 5)) := by
    by_contra! hall
    apply h123
    have hsub : ({1, 2, 3} : Finset (Fin 5)) ⊆ {i, j, k} := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      have hx' : x ∈ ({i, j, k} : Set (Fin 5)) := by
        rcases hx with rfl | rfl | rfl; exacts [hall.1, hall.2.1, hall.2.2]
      simpa using hx'
    have hcard : ({i, j, k} : Finset (Fin 5)).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ (by simp))))
    have heq := (Finset.eq_of_subset_of_card_le hsub (by simpa using hcard)).symm
    simpa using congrArg (fun s : Finset (Fin 5) ↦ (s : Set (Fin 5))) heq
  rcases hnot with h1 | h2 | h3
  · have hmem : ∀ {p : Fin 5}, p ∈ ({1, 2, 3, 4} : Set (Fin 5)) → (1 = p → False) →
        p ∈ ({2, 3, 4} : Set (Fin 5)) := by
      rintro p (rfl | hp) hp1
      · exact (hp1 rfl).elim
      · exact hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h1
    exact isOrthogonalPermutative_of_mem_sup_two_three_four
      (sup_le (sup_le (hle (hmem hi h1.1)) (hle (hmem hj h1.2.1)))
        (hle (hmem hk h1.2.2)) hA) hOrth
  · have hmem : ∀ {p : Fin 5}, p ∈ ({1, 2, 3, 4} : Set (Fin 5)) → (2 = p → False) →
        p ∈ ({1, 3, 4} : Set (Fin 5)) := by
      rintro p (rfl | rfl | hp) hp2
      · exact Or.inl rfl
      · exact (hp2 rfl).elim
      · exact Or.inr hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h2
    exact isOrthogonalPermutative_of_mem_sup_one_three_four
      (sup_le (sup_le (hle (hmem hi h2.1)) (hle (hmem hj h2.2.1)))
        (hle (hmem hk h2.2.2)) hA) hOrth
  · have hmem : ∀ {p : Fin 5}, p ∈ ({1, 2, 3, 4} : Set (Fin 5)) → (3 = p → False) →
        p ∈ ({1, 2, 4} : Set (Fin 5)) := by
      rintro p (rfl | rfl | rfl | rfl) hp3
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact (hp3 rfl).elim
      · exact Or.inr (Or.inr rfl)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h3
    exact isOrthogonalPermutative_of_mem_sup_one_two_four
      (sup_le (sup_le (hle (hmem hi h3.1)) (hle (hmem hj h3.2.1)))
        (hle (hmem hk h3.2.2)) hA) hOrth

/-- Real specialization of `isOrthogonalPermutative_of_mem_sup₃_permSubspaceL`. -/
theorem isOrthogonalPermutative_of_mem_sup₃_permSubspaceL_real
    {i j k : Fin 5} (hi : i ∈ ({1, 2, 3, 4} : Set (Fin 5)))
    (hj : j ∈ ({1, 2, 3, 4} : Set (Fin 5))) (hk : k ∈ ({1, 2, 3, 4} : Set (Fin 5)))
    (h123 : ({i, j, k} : Set (Fin 5)) ≠ {1, 2, 3}) {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : A ∈ permSubspaceL ℝ i ⊔ permSubspaceL ℝ j ⊔ permSubspaceL ℝ k)
    (hOrth : A ∈ Matrix.orthogonalGroup (Fin 4) ℝ) :
    A.IsOrthogonalPermutative :=
  isOrthogonalPermutative_of_mem_sup₃_permSubspaceL hi hj hk h123 hA hOrth

/-- **Sharp dichotomy on `L_2 ⊕ L_3 ⊕ L_4`**: over any
characteristic-zero field `K`, every orthogonal matrix `A` in
`permSubspaceL K 1 ⊔ permSubspaceL K 2 ⊔ permSubspaceL K 3` either is an orthogonal permutative
matrix or satisfies `A * P_{(12)} = s ⊕ B` (`blockOneThree s B`) for `s ∈ {1, -1}` and an order-`3`
orthogonal permutative matrix `B`. -/
theorem isOrthogonalPermutative_or_blockOneThree_of_mem_sup_one_two_three
    {K : Type*} [Field K] [CharZero K] {A : Matrix (Fin 4) (Fin 4) K}
    (hA : A ∈ permSubspaceL K 1 ⊔ permSubspaceL K 2 ⊔ permSubspaceL K 3)
    (hOrth : A ∈ Matrix.orthogonalGroup (Fin 4) K) :
    A.IsOrthogonalPermutative ∨
      ∃ (s : K) (B : Matrix (Fin 3) (Fin 3) K),
        (s = 1 ∨ s = -1) ∧ B.IsOrthogonalPermutative ∧
          A * permFour12.permMatrix K = blockOneThree s B := by
  obtain ⟨xy, hxy, z, hz, rfl⟩ := Submodule.mem_sup.mp hA
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hxy
  obtain ⟨b₁, b₂, hxeq⟩ := mem_permSubspaceL_one_iff_eq_of.mp hx
  obtain ⟨c₁, c₂, hyeq⟩ := mem_permSubspaceL_two_iff_eq_of.mp hy
  obtain ⟨d, hz_smul⟩ := mem_permSubspaceL_three_iff.mp hz
  have hzeq := hz_smul.trans (permSubspaceL_three_linComb_eq d)
  let M : Matrix (Fin 4) (Fin 4) K := Matrix.of
    ![![b₁ + c₂, b₂ + c₁ + d, 0, 0],
      ![b₂, 0, c₂ + d, b₁ + c₁],
      ![d, 0, b₁ + c₁, b₂ + c₂],
      ![c₁, b₁ + c₂, b₂, d]]
  have hM : x + y + z = M := by
    rw [hxeq, hyeq, hzeq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, add_assoc]
  by_cases hbc : b₁ + c₂ = 0
  · let s : K := b₂ + c₁ + d
    let B : Matrix (Fin 3) (Fin 3) K := Matrix.of
      ![![b₂, c₂ + d, b₁ + c₁],
        ![d, b₁ + c₁, b₂ + c₂],
        ![c₁, b₂, d]]
    have hblk : (x + y + z) * permFour12.permMatrix K = blockOneThree s B := by
      rw [hM, blockOneThree_eq_of]
      ext i j
      simp only [Matrix.mul_apply, Fin.sum_univ_four, Equiv.Perm.permMatrix,
        PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
      fin_cases i <;> fin_cases j <;> simp [M, B, s, hbc]
    have hA_span : x + y + z ∈ permSpan (Fin 4) K :=
      sup_le (sup_le (permSubspaceL_le_permSpan K 1) (permSubspaceL_le_permSpan K 2))
        (permSubspaceL_le_permSpan K 3) hA
    have hBlkSpan : blockOneThree s B ∈ permSpan (Fin 4) K :=
      hblk ▸ mul_mem_permSpan hA_span (permMatrix_mem_permSpan permFour12)
    have hBlkOrth : blockOneThree s B ∈ Matrix.orthogonalGroup (Fin 4) K :=
      hblk ▸ Submonoid.mul_mem _ hOrth (permMatrix_mem_orthogonalGroup K permFour12)
    let _ : NeZero (2 : K) := ⟨two_ne_zero⟩
    obtain ⟨hs, hB⟩ := blockOneThree_isOrthogonalPermutative_of_mem_permSpan hBlkSpan hBlkOrth
    exact Or.inr ⟨s, B, hs, hB, hblk⟩
  · have hOrthM : M ∈ Matrix.orthogonalGroup (Fin 4) K := hM ▸ hOrth
    have ho02 : (b₁ + c₂) * d + (b₂ + c₁ + d) * 0 + 0 * (b₁ + c₁) + 0 * (b₂ + c₂) = 0 := by
      simpa [M] using row_orthog_four hOrthM (i := 0) (j := 2) (by decide)
    have hd0 : d = 0 := (mul_eq_zero.mp (show (b₁ + c₂) * d = 0 by
      linear_combination ho02)).resolve_left hbc
    have hz0 : z = 0 := by simp [hz_smul, hd0]
    rw [hz0, add_zero] at hOrth ⊢
    exact Or.inl (isOrthogonalPermutative_of_mem_sup_permSubspaceL 1 2 hxy hOrth)

/-- Real specialization of `isOrthogonalPermutative_or_blockOneThree_of_mem_sup_one_two_three`. -/
theorem isOrthogonalPermutative_or_blockOneThree_of_mem_sup_one_two_three_real
    {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : A ∈ permSubspaceL ℝ 1 ⊔ permSubspaceL ℝ 2 ⊔ permSubspaceL ℝ 3)
    (hOrth : A ∈ Matrix.orthogonalGroup (Fin 4) ℝ) :
    A.IsOrthogonalPermutative ∨
      ∃ (s : ℝ) (B : Matrix (Fin 3) (Fin 3) ℝ),
        (s = 1 ∨ s = -1) ∧ B.IsOrthogonalPermutative ∧
          A * permFour12.permMatrix ℝ = blockOneThree s B :=
  isOrthogonalPermutative_or_blockOneThree_of_mem_sup_one_two_three hA hOrth

/-- **Sharp dichotomy on `L_2 ⊕ L_3 ⊕ L_4 ⊕ L_5` (repaired `L_2 ⊕ L_3 ⊕ L_4 ⊕ L_5` theorem)**: over
any characteristic-zero field `K`, every orthogonal matrix `A` in
`permSubspaceL K 1 ⊔ permSubspaceL K 2 ⊔ permSubspaceL K 3 ⊔ permSubspaceL K 4` either is an
orthogonal permutative matrix or satisfies `A * P_{(12)} = s ⊕ B` (`blockOneThree s B`) for
`s ∈ {1, -1}` and an order-`3` orthogonal permutative matrix `B`. -/
theorem isOrthogonalPermutative_or_blockOneThree_of_mem_sup₄_permSubspaceL
    {K : Type*} [Field K] [CharZero K] {A : Matrix (Fin 4) (Fin 4) K}
    (hA : A ∈ permSubspaceL K 1 ⊔ permSubspaceL K 2 ⊔ permSubspaceL K 3 ⊔ permSubspaceL K 4)
    (hOrth : A ∈ Matrix.orthogonalGroup (Fin 4) K) :
    A.IsOrthogonalPermutative ∨
      ∃ (s : K) (B : Matrix (Fin 3) (Fin 3) K),
        (s = 1 ∨ s = -1) ∧ B.IsOrthogonalPermutative ∧
          A * permFour12.permMatrix K = blockOneThree s B := by
  obtain ⟨xyz, hxyz, y₄, hy₄, rfl⟩ := Submodule.mem_sup.mp hA
  obtain ⟨xy, hxy, y₃, hy₃, rfl⟩ := Submodule.mem_sup.mp hxyz
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hxy
  rcases d_or_e_eq_zero_of_mem_sup_without_zero hy₁ hy₂ hy₃ hy₄ hOrth with rfl | rfl
  · rw [add_zero] at hOrth ⊢
    exact Or.inl (isOrthogonalPermutative_of_mem_sup_one_two_four
      (Submodule.mem_sup.mpr ⟨y₁ + y₂, hxy, y₄, hy₄, rfl⟩) hOrth)
  · rw [add_zero] at hOrth ⊢
    exact isOrthogonalPermutative_or_blockOneThree_of_mem_sup_one_two_three hxyz hOrth

/-- Real specialization of `isOrthogonalPermutative_or_blockOneThree_of_mem_sup₄_permSubspaceL`. -/
theorem isOrthogonalPermutative_or_blockOneThree_of_mem_sup₄_permSubspaceL_real
    {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : A ∈ permSubspaceL ℝ 1 ⊔ permSubspaceL ℝ 2 ⊔ permSubspaceL ℝ 3 ⊔ permSubspaceL ℝ 4)
    (hOrth : A ∈ Matrix.orthogonalGroup (Fin 4) ℝ) :
    A.IsOrthogonalPermutative ∨
      ∃ (s : ℝ) (B : Matrix (Fin 3) (Fin 3) ℝ),
        (s = 1 ∨ s = -1) ∧ B.IsOrthogonalPermutative ∧
          A * permFour12.permMatrix ℝ = blockOneThree s B :=
  isOrthogonalPermutative_or_blockOneThree_of_mem_sup₄_permSubspaceL hA hOrth

end TripleAndQuadrupleWithoutL1

end Papers.arxiv_2303_06467
