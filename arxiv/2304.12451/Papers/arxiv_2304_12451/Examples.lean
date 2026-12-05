module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał P. Karpowicz, "The secret life of
   matrix factorizations: how matrix decompositions reveal and keep secrets of linear equations
   and what we can do about it", arXiv:2304.12451, https://arxiv.org/abs/2304.12451. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12451.Projectors
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Permutation

import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Reduced Factorization Models, CUR Reconstruction, and Mixing-Matrix Examples

This module formalizes the general reduced factorization models and worked numerical examples from
Sections 3 and 8 of Michał P. Karpowicz's preprint *The secret life of matrix factorizations: how
matrix decompositions reveal and keep secrets of linear equations and what we can do about it*
(`arXiv:2304.12451`), working under standard Lean axioms:

1. **CUR reconstruction and outer-product expansions**: exact CUR reconstruction
   `C * (C.pinv * A * R₀.pinv) * R₀ = A` under column/row range inclusion, full-rank submatrix
   conditions `C.rank = A.rank` and `R₀.rank = A.rank`, or mixing-matrix rank preservation
   `(C.pinv * A * R₀.pinv).rank = A.rank`, together with rank-one outer-product sum formulas for
   `F * Matrix.diagonal g * Hᴴ` and `B * D`.
2. **Numerical examples of matrix factorizations**: explicit rational and real verifications of
   the similarity transformation, reduced SVD, column-pivoted QR, pivoted LU, and rank-two CUR
   examples.
3. **Mixing-matrix parameterization and reconstruction**: explicit rational verifications of the
   arbitrary-parameter mixing matrix `G = Ystar * A * X + W - Ystar * F * W * Hᴴ * X` and exact
   reconstruction `F * G * Hᴴ = A` for all perturbation matrices `W`, in both the full-rank CUR
   case and the rank-deficient case.

## Main declarations

* `Papers.«arxiv-2304.12451».cur_pinv_exact_of_range_le`
* `Papers.«arxiv-2304.12451».cur_pinv_exact_of_rank_eq`
* `Papers.«arxiv-2304.12451».cur_pinv_exact_of_rank_mixing_eq`
* `Papers.«arxiv-2304.12451».outer_product_diagonal_eq_sum`
* `Papers.«arxiv-2304.12451».mul_eq_sum_outer_product`
* `Papers.«arxiv-2304.12451».sectionThree_similarity_example`
* `Papers.«arxiv-2304.12451».sectionThree_svd_example`
* `Papers.«arxiv-2304.12451».sectionThree_cpqr_example`
* `Papers.«arxiv-2304.12451».sectionThree_lu_example`
* `Papers.«arxiv-2304.12451».sectionThree_cur_example`
* `Papers.«arxiv-2304.12451».sectionEight_fullRank_cur_example`
* `Papers.«arxiv-2304.12451».sectionEight_rankDeficient_example`

## Source correspondence

* Section `\label{sec:One form to rule them all}` (Section 3):
  - Similarity transformation `\label{eq:genfactorization}` and numerical example:
    `Papers.«arxiv-2304.12451».sectionThree_similarity_example`.
  - Reduced SVD numerical example: `Papers.«arxiv-2304.12451».sectionThree_svd_example`.
  - Column-pivoted QR numerical example: `Papers.«arxiv-2304.12451».sectionThree_cpqr_example`.
  - Pivoted LU numerical example: `Papers.«arxiv-2304.12451».sectionThree_lu_example`.
  - CUR decomposition `\label{eq:CUR}`, exact reconstruction `G = C⁺ A R⁺`, and numerical
    example: `Papers.«arxiv-2304.12451».cur_pinv_exact_of_range_le`,
    `Papers.«arxiv-2304.12451».cur_pinv_exact_of_rank_eq`,
    `Papers.«arxiv-2304.12451».cur_pinv_exact_of_rank_mixing_eq`,
    `Papers.«arxiv-2304.12451».sectionThree_cur_example`.
  - Outer-product decomposition `\label{eq:outer-product}`:
    `Papers.«arxiv-2304.12451».outer_product_diagonal_eq_sum`,
    `Papers.«arxiv-2304.12451».mul_eq_sum_outer_product`.
* Section `\label{sec:Making it all work}` (Section 8):
  - Full-rank CUR mixing-matrix parameterization for arbitrary `W`:
    `Papers.«arxiv-2304.12451».sectionEight_fullRank_cur_example`.
  - Rank-deficient mixing-matrix parameterization for arbitrary `W`:
    `Papers.«arxiv-2304.12451».sectionEight_rankDeficient_example`.
-/

@[expose] public section

namespace Papers.arxiv_2304_12451

open scoped Matrix

/-! ### 1. General CUR reconstruction and outer-product decompositions -/

section ReducedFactorizations

/-- **Exact CUR reconstruction from column and row range inclusion.** Over a star-ordered field
`R`, let `C = A.submatrix id J` and `R₀ = A.submatrix I id` be column and row submatrices of `A`.
If the column range of `A` lies in the column range of `C` and the column range of `Aᴴ` lies in
the column range of `R₀ᴴ`, then `C * (C.pinv * A * R₀.pinv) * R₀ = A`. -/
theorem cur_pinv_exact_of_range_le {R m n p q : Type*} [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (A : Matrix m n R) (I : p → m) (J : q → n)
    (hC : LinearMap.range A.mulVecLin ≤ LinearMap.range (A.submatrix id J).mulVecLin)
    (hR : LinearMap.range Aᴴ.mulVecLin ≤ LinearMap.range (A.submatrix I id)ᴴ.mulVecLin) :
    A.submatrix id J * ((A.submatrix id J).pinv * A * (A.submatrix I id).pinv) *
      A.submatrix I id = A := by
  have hCA : A.submatrix id J * (A.submatrix id J).pinv * A = A := by
    obtain ⟨U, hU⟩ := Matrix.exists_mul_eq_of_range_le fun j ↦
      hC (Matrix.col_mem_range_mulVecLin A j)
    calc A.submatrix id J * (A.submatrix id J).pinv * A
        = A.submatrix id J * (A.submatrix id J).pinv * (A.submatrix id J * U) := by rw [hU]
      _ = (A.submatrix id J * (A.submatrix id J).pinv * A.submatrix id J) * U := by
          simp only [Matrix.mul_assoc]
      _ = A.submatrix id J * U := by rw [Matrix.mul_pinv_mul_self]
      _ = A := hU
  have hRA' : (A.submatrix I id)ᴴ * (A.submatrix I id)ᴴ.pinv * Aᴴ = Aᴴ := by
    obtain ⟨V, hV⟩ := Matrix.exists_mul_eq_of_range_le fun i ↦
      hR (Matrix.col_mem_range_mulVecLin Aᴴ i)
    calc (A.submatrix I id)ᴴ * (A.submatrix I id)ᴴ.pinv * Aᴴ
        = (A.submatrix I id)ᴴ * (A.submatrix I id)ᴴ.pinv * ((A.submatrix I id)ᴴ * V) := by
          rw [hV]
      _ = ((A.submatrix I id)ᴴ * (A.submatrix I id)ᴴ.pinv * (A.submatrix I id)ᴴ) * V := by
          simp only [Matrix.mul_assoc]
      _ = (A.submatrix I id)ᴴ * V := by rw [Matrix.mul_pinv_mul_self]
      _ = Aᴴ := hV
  have hAR : A * (A.submatrix I id).pinv * A.submatrix I id = A := by
    have hct := congrArg Matrix.conjTranspose hRA'
    simpa only [Matrix.conjTranspose_mul, Matrix.pinv_conjTranspose,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using hct
  calc A.submatrix id J * ((A.submatrix id J).pinv * A * (A.submatrix I id).pinv) *
        A.submatrix I id
      = (A.submatrix id J * (A.submatrix id J).pinv * A) * (A.submatrix I id).pinv *
          A.submatrix I id := by simp only [Matrix.mul_assoc]
    _ = A * (A.submatrix I id).pinv * A.submatrix I id := by rw [hCA]
    _ = A := hAR

/-- **Exact CUR reconstruction from submatrix rank equality.** Over a star-ordered field `R`, if
the column submatrix `C = A.submatrix id J` and row submatrix `R₀ = A.submatrix I id` both have
rank equal to `A.rank`, then `C * (C.pinv * A * R₀.pinv) * R₀ = A`. -/
theorem cur_pinv_exact_of_rank_eq {R m n p q : Type*} [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (A : Matrix m n R) (I : p → m) (J : q → n)
    (hC : (A.submatrix id J).rank = A.rank) (hR : (A.submatrix I id).rank = A.rank) :
    A.submatrix id J * ((A.submatrix id J).pinv * A * (A.submatrix I id).pinv) *
      A.submatrix I id = A := by
  have hC_le : LinearMap.range (A.submatrix id J).mulVecLin ≤ LinearMap.range A.mulVecLin := by
    rw [Matrix.range_mulVecLin, Submodule.span_le, Set.range_subset_iff]
    intro j
    exact Matrix.col_mem_range_mulVecLin A (J j)
  have hC_eq : LinearMap.range (A.submatrix id J).mulVecLin = LinearMap.range A.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hC_le hC
  have hR_le :
      LinearMap.range (A.submatrix I id)ᴴ.mulVecLin ≤ LinearMap.range Aᴴ.mulVecLin := by
    rw [Matrix.range_mulVecLin, Submodule.span_le, Set.range_subset_iff]
    intro i
    have hcol : (A.submatrix I id)ᴴ.col i = Aᴴ.col (I i) := rfl
    rw [hcol]
    exact Matrix.col_mem_range_mulVecLin Aᴴ (I i)
  have hR_fin : (A.submatrix I id)ᴴ.rank = Aᴴ.rank := by
    rw [Matrix.rank_conjTranspose, Matrix.rank_conjTranspose, hR]
  have hR_eq :
      LinearMap.range (A.submatrix I id)ᴴ.mulVecLin = LinearMap.range Aᴴ.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hR_le hR_fin
  exact cur_pinv_exact_of_range_le A I J hC_eq.ge hR_eq.ge

/-- **Exact CUR reconstruction when the mixing matrix preserves the rank.** Over a star-ordered
field `R`, if `U = C.pinv * A * R₀.pinv` satisfies `U.rank = A.rank` for `C = A.submatrix id J`
and `R₀ = A.submatrix I id`, then `C.rank = A.rank`, `R₀.rank = A.rank`, and
`C * (C.pinv * A * R₀.pinv) * R₀ = A`. -/
theorem cur_pinv_exact_of_rank_mixing_eq {R m n p q : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (A : Matrix m n R) (I : p → m) (J : q → n)
    (hU : ((A.submatrix id J).pinv * A * (A.submatrix I id).pinv).rank = A.rank) :
    A.submatrix id J * ((A.submatrix id J).pinv * A * (A.submatrix I id).pinv) *
      A.submatrix I id = A := by
  have hC : (A.submatrix id J).rank = A.rank := by
    refine le_antisymm (Matrix.rank_submatrix_le A id J) ?_
    calc A.rank = ((A.submatrix id J).pinv * (A * (A.submatrix I id).pinv)).rank := by
          rw [← Matrix.mul_assoc, hU]
      _ ≤ (A.submatrix id J).pinv.rank := Matrix.rank_mul_le_left _ _
      _ = (A.submatrix id J).rank := Matrix.rank_pinv _
  have hR : (A.submatrix I id).rank = A.rank := by
    refine le_antisymm (Matrix.rank_submatrix_le A I id) ?_
    calc A.rank = (((A.submatrix id J).pinv * A) * (A.submatrix I id).pinv).rank := hU.symm
      _ ≤ (A.submatrix I id).pinv.rank := Matrix.rank_mul_le_right _ _
      _ = (A.submatrix I id).rank := Matrix.rank_pinv _
  exact cur_pinv_exact_of_rank_eq A I J hC hR

/-- **Outer-product expansion of a diagonal reduced factorization.** Over any commutative
star-ring `R`, `F * Matrix.diagonal g * Hᴴ` decomposes as the weighted sum of rank-one outer
products `∑ i : k, g i • Matrix.vecMulVec (F.col i) (fun j ↦ star (H j i))`. -/
theorem outer_product_diagonal_eq_sum {R m n k : Type*} [CommRing R] [StarRing R]
    [Fintype k] [DecidableEq k] (F : Matrix m k R) (g : k → R) (H : Matrix n k R) :
    F * Matrix.diagonal g * Hᴴ =
      ∑ i : k, g i • Matrix.vecMulVec (F.col i) (fun j ↦ star (H j i)) := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.col_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Outer-product expansion of a matrix product.** Over any ring `R`, `B * D` equals the sum of
rank-one outer products of columns of `B` and rows of `D`:
`B * D = ∑ i : k, Matrix.vecMulVec (B.col i) (D.row i)`. -/
theorem mul_eq_sum_outer_product {R m n k : Type*} [CommRing R] [Fintype k]
    (B : Matrix m k R) (D : Matrix k n R) :
    B * D = ∑ i : k, Matrix.vecMulVec (B.col i) (D.row i) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.col_apply,
    Matrix.row_apply]

end ReducedFactorizations

/-! ### 2. Numerical examples from Section 3 -/

section SectionThreeExamples

/-- Verification of the `2 × 2` similarity transformation example from Section 3 over `ℚ`:
`M * Minv = 1`, `Minv * M = 1`, and `A = M * B * Minv`. -/
theorem sectionThree_similarity_example :
    let A : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![1, 2], ![3, 4]]
    let M : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![0, 1], ![1, 1]]
    let B : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![2, 4], ![2, 3]]
    let Minv : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![-1, 1], ![1, 0]]
    M * Minv = 1 ∧ Minv * M = 1 ∧ A = M * B * Minv := by
  intro A M B Minv
  refine ⟨?_, ?_, ?_⟩ <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [A, M, B, Minv, Matrix.mul_apply, Fin.sum_univ_two]

/-- Verification of the `3 × 2` reduced SVD example from Section 3 over `ℝ`:
`Ukᴴ * Uk = 1`, `Vkstar * Vkstarᴴ = 1`, and `A = Uk * Sk * Vkstar`. -/
theorem sectionThree_svd_example :
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, -1], ![1, 1]]
    let Uk : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of ![![-Real.sqrt 2 / 2, 0], ![0, -1], ![-Real.sqrt 2 / 2, 0]]
    let Sk : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, Real.sqrt 2]
    let Vkstar : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![-Real.sqrt 2 / 2, -Real.sqrt 2 / 2], ![-Real.sqrt 2 / 2, Real.sqrt 2 / 2]]
    Ukᴴ * Uk = 1 ∧ Vkstar * Vkstarᴴ = 1 ∧ A = Uk * Sk * Vkstar := by
  intro A Uk Sk Vkstar
  have hmul : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Uk, Fin.sum_univ_three]
    linarith [hmul]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Vkstar, Fin.sum_univ_two]
    all_goals linarith [hmul]
  · ext i j
    rw [Matrix.mul_apply]
    dsimp only [Sk]
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_diagonal, A, Uk, Vkstar, Fin.sum_univ_two]
    all_goals linarith [hmul]

/-- Verification of the `3 × 2` column-pivoted QR example from Section 3 over `ℝ`:
`Qkᴴ * Qk = 1`, `Pi * Piᵀ = 1`, `Rk 1 0 = 0`, and `A = Qk * 1 * (Rk * Piᵀ)`. -/
theorem sectionThree_cpqr_example :
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, -1], ![0, 0]]
    let Qk : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of ![![-Real.sqrt 2 / 2, Real.sqrt 2 / 2],
        ![Real.sqrt 2 / 2, Real.sqrt 2 / 2], ![0, 0]]
    let Rk : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![-Real.sqrt 2, -Real.sqrt 2 / 2], ![0, Real.sqrt 2 / 2]]
    let Pi : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    Qkᴴ * Qk = 1 ∧ Pi * Piᵀ = 1 ∧ Rk 1 0 = 0 ∧
      A = Qk * (1 : Matrix (Fin 2) (Fin 2) ℝ) * (Rk * Piᵀ) := by
  intro A Qk Rk Pi
  have hmul : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Qk, Fin.sum_univ_three]
    all_goals linarith [hmul]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Pi, Matrix.mul_apply, Fin.sum_univ_two]
  · norm_num [Rk]
  · rw [Matrix.mul_one]
    have hRPi : Rk * Piᵀ =
        Matrix.of ![![-Real.sqrt 2 / 2, -Real.sqrt 2], ![Real.sqrt 2 / 2, 0]] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Rk, Pi, Fin.sum_univ_two]
    rw [hRPi]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, A, Qk, Fin.sum_univ_two]
    all_goals linarith [hmul]

/-- Verification of the `3 × 3` pivoted LU example from Section 3 over `ℚ`:
`L` is unit lower triangular, `U` is upper triangular, `Pi_t` is the swap permutation matrix
reversing rows `0` and `2`, and `A = Pi_t * L * U`. -/
theorem sectionThree_lu_example :
    let A : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![0, 1, 1], ![1, 2, 1], ![2, 7, 9]]
    let Pi_t : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]]
    let L : Matrix (Fin 3) (Fin 3) ℚ :=
      Matrix.of ![![1, 0, 0], ![1 / 2, 1, 0], ![0, -2 / 3, 1]]
    let U : Matrix (Fin 3) (Fin 3) ℚ :=
      Matrix.of ![![2, 7, 9], ![0, -3 / 2, -7 / 2], ![0, 0, -4 / 3]]
    L.IsLowerTriangular ∧ (∀ i, L i i = 1) ∧ U.IsUpperTriangular ∧
      Pi_t = (Equiv.swap (0 : Fin 3) 2).permMatrix ℚ ∧ A = Pi_t * L * U := by
  intro A Pi_t L U
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    have hlt : i < j := OrderDual.toDual_lt_toDual.mp hij
    fin_cases i <;> fin_cases j <;> simp at hlt <;> norm_num [L]
  · intro i
    fin_cases i <;> norm_num [L]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [U]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Pi_t, Equiv.Perm.permMatrix, Equiv.toPEquiv, PEquiv.toMatrix, Equiv.swap_apply_def]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, Pi_t, L, U, Matrix.mul_apply, Fin.sum_univ_three]

/-- Verification of the `3 × 3` rank-2 CUR decomposition example from Section 3 over `ℚ`:
`C = A.submatrix id ![0, 1]`, `R = A.submatrix ![0, 1] id`, `A = C * U * R`, all three matrices
have rank `2`, and `U = C.pinv * A * R.pinv`. -/
theorem sectionThree_cur_example :
    let A : Matrix (Fin 3) (Fin 3) ℚ :=
      Matrix.of ![![0, 1, 1 / 2], ![1, 2, 3 / 2], ![2, 7, 9 / 2]]
    let C : Matrix (Fin 3) (Fin 2) ℚ := Matrix.of ![![0, 1], ![1, 2], ![2, 7]]
    let U : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![-2, 1], ![1, 0]]
    let R : Matrix (Fin 2) (Fin 3) ℚ := Matrix.of ![![0, 1, 1 / 2], ![1, 2, 3 / 2]]
    C = A.submatrix id ![0, 1] ∧ R = A.submatrix ![0, 1] id ∧ A = C * U * R ∧
      A.rank = 2 ∧ C.rank = 2 ∧ R.rank = 2 ∧ U = C.pinv * A * R.pinv := by
  intro A C U R
  have hCA : C = A.submatrix id ![0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hRA : R = A.submatrix ![0, 1] id := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hCUR : A = C * U * R := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, C, U, R, Matrix.mul_apply, Fin.sum_univ_two]
  have hC_inj : Function.Injective C.mulVec := by
    intro u v huv
    have h0 := congrFun huv 0
    have h1 := congrFun huv 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, C, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add, one_mul] at h0 h1
    ext k
    fin_cases k <;> dsimp <;> linarith
  have hC_rank : C.rank = 2 := by
    simpa only [Fintype.card_fin] using (Matrix.rank_eq_card_iff_mulVec_injective C).mpr hC_inj
  have hR_inj : Function.Injective R.vecMul := by
    intro u v huv
    have h0 := congrFun huv 0
    have h1 := congrFun huv 1
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, R, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add, mul_one] at h0 h1
    ext k
    fin_cases k <;> dsimp <;> linarith
  have hR_rank : R.rank = 2 := by
    simpa only [Fintype.card_fin] using (Matrix.rank_eq_card_iff_vecMul_injective R).mpr hR_inj
  have hA_rank : A.rank = 2 := by
    refine le_antisymm ?_ ?_
    · calc A.rank = (C * U * R).rank := by rw [hCUR]
        _ ≤ (C * U).rank := Matrix.rank_mul_le_left _ R
        _ ≤ C.rank := Matrix.rank_mul_le_left C U
        _ = 2 := hC_rank
    · calc 2 = C.rank := hC_rank.symm
        _ = (A.submatrix id ![0, 1]).rank := by rw [hCA]
        _ ≤ A.rank := Matrix.rank_submatrix_le A id ![0, 1]
  have hRH_rank : Rᴴ.rank = Fintype.card (Fin 2) := by
    simpa only [Matrix.rank_conjTranspose, Fintype.card_fin] using hR_rank
  have hC_card : C.rank = Fintype.card (Fin 2) := by
    simpa only [Fintype.card_fin] using hC_rank
  have hCUR_ct : A = C * U * (Rᴴ)ᴴ := by
    simpa only [Matrix.conjTranspose_conjTranspose] using hCUR
  have hU_pinv : U = C.pinv * A * R.pinv := by
    simpa only [Matrix.conjTranspose_conjTranspose] using
      mixingMatrix_eq_pinv_mul_pinv_of_rank_eq_card hCUR_ct hC_card hRH_rank
  exact ⟨hCA, hRA, hCUR, hA_rank, hC_rank, hR_rank, hU_pinv⟩

end SectionThreeExamples

/-! ### 3. Mixing-matrix parameterization and reconstruction in Section 8 -/

section SectionEightExamples

/-- Verification of the full-rank CUR mixing-matrix parameterization from Section 8 over `ℚ`:
with `F`, `H`, `B`, `D` as in the full-rank oblique sketch example, `Ystar = leftSketchInverse B F`
and `X = rightSketchInverse H D` yield `Ystar * A * X = ![![-2, 1], ![1, 0]]`, and for every
matrix `W : Matrix (Fin 2) (Fin 2) ℚ`, the parameterized mixing matrix
`Ystar * A * X + W - Ystar * F * W * Hᴴ * X` collapses to `![![-2, 1], ![1, 0]]` and
reconstructs `A` via `F * G * Hᴴ = A`. -/
theorem sectionEight_fullRank_cur_example :
    let A : Matrix (Fin 3) (Fin 3) ℚ :=
      Matrix.of ![![0, 1, 1 / 2], ![1, 2, 3 / 2], ![2, 7, 9 / 2]]
    let F : Matrix (Fin 3) (Fin 2) ℚ := Matrix.of ![![0, 1], ![1, 2], ![2, 7]]
    let H : Matrix (Fin 3) (Fin 2) ℚ := (Matrix.of ![![0, 1, 1 / 2], ![1, 2, 3 / 2]])ᴴ
    let B : Matrix (Fin 3) (Fin 2) ℚ := Matrix.of ![![1, 0], ![0, 1], ![1, 1]]
    let D : Matrix (Fin 3) (Fin 2) ℚ := Matrix.of ![![1, 0], ![0, 1], ![0, 1]]
    let Ystar := leftSketchInverse B F
    let X := rightSketchInverse H D
    Ystar * A * X = Matrix.of ![![-2, 1], ![1, 0]] ∧
      ∀ W : Matrix (Fin 2) (Fin 2) ℚ,
        Ystar * A * X + W - Ystar * F * W * Hᴴ * X = Matrix.of ![![-2, 1], ![1, 0]] ∧
          F * (Ystar * A * X + W - Ystar * F * W * Hᴴ * X) * Hᴴ = A := by
  intro A F H B D Ystar X
  obtain ⟨_, _, hYF, hHX, hY, hX⟩ := sectionSix_fullRank_example
  have hYAX : Ystar * A * X = Matrix.of ![![-2, 1], ![1, 0]] := by
    change leftSketchInverse B F * A * rightSketchInverse H D = _
    rw [hY, hX]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
  have hFAH : F * (Matrix.of ![![-2, 1], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℚ) * Hᴴ = A := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, F, H, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hYAX, fun W ↦ ?_⟩
  have hG : Ystar * A * X + W - Ystar * F * W * Hᴴ * X = Matrix.of ![![-2, 1], ![1, 0]] := by
    calc Ystar * A * X + W - Ystar * F * W * Hᴴ * X
        = Matrix.of ![![-2, 1], ![1, 0]] + W - (Ystar * F) * W * (Hᴴ * X) := by
            rw [hYAX]; simp only [Matrix.mul_assoc]
      _ = Matrix.of ![![-2, 1], ![1, 0]] + W - W := by
            rw [hYF, hHX, Matrix.one_mul, Matrix.mul_one]
      _ = Matrix.of ![![-2, 1], ![1, 0]] := add_sub_cancel_right _ W
  exact ⟨hG, by rw [hG, hFAH]⟩

/-- Verification of the rank-deficient mixing-matrix parameterization from Section 8 over `ℚ`:
with the rank-`1` matrices `A = F = Hᴴ`, `B`, and `D` from the rank-deficient oblique sketch
example, `Ystar * A * X = ![![0, 0], ![4 / 25, 8 / 25], ![2 / 25, 4 / 25]]` and for every
perturbation `W : Matrix (Fin 3) (Fin 2) ℚ`,
`F * (Ystar * A * X + W - Ystar * F * W * Hᴴ * X) * Hᴴ = A`. -/
theorem sectionEight_rankDeficient_example :
    let A : Matrix (Fin 2) (Fin 3) ℚ := Matrix.of ![![0, 1, 1 / 2], ![0, 2, 1]]
    let F : Matrix (Fin 2) (Fin 3) ℚ := A
    let H : Matrix (Fin 3) (Fin 2) ℚ := Fᴴ
    let B : Matrix (Fin 2) (Fin 3) ℚ := Matrix.of ![![1, 0, 1], ![2, 0, 2]]
    let D : Matrix (Fin 3) (Fin 2) ℚ := Matrix.of ![![1, 1], ![0, 0], ![1, 1]]
    let Ystar := leftSketchInverse B F
    let X := rightSketchInverse H D
    Ystar * A * X = Matrix.of ![![0, 0], ![4 / 25, 8 / 25], ![2 / 25, 4 / 25]] ∧
      ∀ W : Matrix (Fin 3) (Fin 2) ℚ,
        F * (Ystar * A * X + W - Ystar * F * W * Hᴴ * X) * Hᴴ = A := by
  intro A F H B D Ystar X
  obtain ⟨_, _, _, _, hInF, hInH, _, _, hY, hX⟩ := sectionSix_rankDeficient_example
  have hYAX : Ystar * A * X = Matrix.of ![![0, 0], ![4 / 25, 8 / 25], ![2 / 25, 4 / 25]] := by
    change leftSketchInverse B F * A * rightSketchInverse H D = _
    rw [hY, hX]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
  have hFYAXH : F * (Ystar * A * X) * Hᴴ = A := by
    rw [hYAX]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, F, H, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
  refine ⟨hYAX, fun W ↦ ?_⟩
  have hhom : F * (Ystar * F * W * Hᴴ * X) * Hᴴ = F * W * Hᴴ := by
    calc F * (Ystar * F * W * Hᴴ * X) * Hᴴ
        = (F * Ystar * F) * W * (Hᴴ * X * Hᴴ) := by simp only [Matrix.mul_assoc]
      _ = F * W * Hᴴ := by rw [hInF.mul_mul_eq_self, hInH.mul_mul_eq_self]
  calc F * (Ystar * A * X + W - Ystar * F * W * Hᴴ * X) * Hᴴ
      = F * (Ystar * A * X) * Hᴴ + F * W * Hᴴ - F * (Ystar * F * W * Hᴴ * X) * Hᴴ := by
          rw [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul]
    _ = A + F * W * Hᴴ - F * W * Hᴴ := by rw [hFYAXH, hhom]
    _ = A := add_sub_cancel_right A _

end SectionEightExamples

end Papers.arxiv_2304_12451
