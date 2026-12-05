module

public import Papers.arxiv_2305_04932.OperatorPreliminaries
public import Papers.arxiv_2305_04932.ZOperatorsAndStability

import Mathlib.Data.Matrix.Block
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Counterexamples for Range Monotonicity of Lyapunov and Stein Operators

This module formalizes Section 4 (`\label{cex}`, lines 1088–1302) of A. M. Encinas, Samir Mondal,
and K. C. Sivakumar, "On an Analogue of a Property of Singular $M$-matrices, for the Lyapunov and
the Stein Operators" (`arXiv:2305.04932v1`) under standard Lean axioms:

1. **Block-diagonal embedding and index-equivalence transport**: upper-left embedding
   `Matrix.fromBlocks X.toMatrix 0 0 0` into `Matrix.SymmFrobenius (m ⊕ k)` and reindexing along
   `α ≃ β`, showing that failure of range monotonicity for `lyapunovSymmMap` and failure of
   trivial range monotonicity for `steinSymmMap` are preserved under `Matrix.fromBlocks A 0 0 D`
   and index reindexing.
2. **Example 4.1 (`\label{invlyo}`) and higher-order involutory extensions**: for
   `A = !![0, 1; 1, 0]` on `Fin 2`, `A ^ 2 = 1`, `Aᵀ = A`, `lyapunovSymmMap A` is singular, and
   `Y = A = L_A(diag(1, 0))` satisfies `L_A(Y) = 2 • 1 ⪰ 0` while `¬ Y.toMatrix.PosSemidef`;
   block extension `Matrix.fromBlocks A 0 0 D` (in particular `D = ±1` on `Fin 1`) yields
   involutory symmetric counterexamples for all orders `n ≥ 2`.
3. **Example 4.2 (`\label{skewssteinorder2}`)**: for skew-symmetric `A` on `Fin 1`, `A = 0` and
   `steinSymmMap A = 1` is monotone and range monotone (though not trivially range monotone); for
   normalized skew-symmetric `A = ±!![0, 1; -1, 0]` on `Fin 2`, `steinSymmMap A` is singular
   (`S_A(1) = 0`) and trivially range monotone.
4. **Example 4.3 (`\label{skewsstein1}`)**: for `A = (1 / Real.sqrt 2) • !![0, 1, 0; -1, 0, 1;
   0, -1, 0]` on `Fin 3`, `steinSymmMap A` is singular and `Y = S_A(U) = (1 / 2) • !![3, 0, 3;
   0, 0, 0; 3, 0, 3]` satisfies `Y ≠ 0`, `Y ⪰ 0`, and `S_A(Y) = Y ⪰ 0`, disproving trivial
   range monotonicity.
5. **Example 4.4 (`\label{skewsstein2}`)**: for `A = !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 2;
   0, 0, -2, 0]` on `Fin 4`, `steinSymmMap A` is singular and `Y = S_A(diag(0, 0, 1, 1)) =
   diag(0, 0, -3, -3)` satisfies `S_A(Y) = diag(0, 0, 9, 9) ⪰ 0` while `¬ Y.toMatrix.PosSemidef`,
   disproving both range monotonicity and trivial range monotonicity.
6. **Example 4.5 (`\label{skewsstein3}`) and all orders `n ≥ 3`**: block diagonal extension
   `Matrix.fromBlocks A₃ 0 0 !![0, -1; 1, 0]` on `Fin 5` and inductive `1 × 1` zero-block padding
   establishing skew-symmetric counterexamples to trivial range monotonicity of `steinSymmMap` for
   every `n ≥ 3`.
7. **Example 4.6 (`\label{symstein}`)**: for `A = Matrix.diagonal ![1, 2]` on `Fin 2`,
   `steinSymmMap A` is singular and `Y = S_A(diag(0, 1 / 3)) = diag(0, -1)` satisfies
   `S_A(Y) = diag(0, 3) ⪰ 0` while `¬ Y.toMatrix.PosSemidef`, disproving both range monotonicity
   and trivial range monotonicity.

## Main declarations

* Example 4.1 (`\label{invlyo}`) & involutory block extensions (lines 1091–1119):
  `Matrix.involutorySwapFinTwo`, `Matrix.involutorySwapFinTwo_sq`,
  `Matrix.involutorySwapFinTwo_transpose`, `Matrix.toMatrix_lyapunovSymmMap_involutorySwapFinTwo`,
  `Matrix.not_isUnit_lyapunovSymmMap_involutorySwapFinTwo`,
  `Matrix.not_isRangeMonotoneOp_lyapunovSymmMap_involutorySwapFinTwo`,
  `Matrix.not_isTriviallyRangeMonotoneOp_lyapunovSymmMap_involutorySwapFinTwo`,
  `Matrix.exists_involutory_lyapunov_not_rangeMonotone_fin_two`,
  `Matrix.fromBlocks_involutory_not_isRangeMonotoneOp_lyapunovSymmMap`,
  `Matrix.fromBlocks_pm_one_fin_one_involutory_not_rangeMonotone`,
  `Matrix.exists_involutory_lyapunov_not_rangeMonotone`.
* Example 4.2 (`\label{skewssteinorder2}`, lines 1122–1140):
  `Matrix.eq_zero_of_transpose_eq_neg_fin_one`,
  `Matrix.steinSymmMap_eq_one_of_transpose_eq_neg_fin_one`,
  `Matrix.steinSymmMap_monotone_and_rangeMonotone_fin_one`,
  `Matrix.skewFinTwoPos`, `Matrix.skewFinTwoNeg`, `Matrix.toMatrix_steinSymmMap_skewFinTwo`,
  `Matrix.not_isUnit_and_isTriviallyRangeMonotoneOp_steinSymmMap_skewFinTwo`.
* Example 4.3 (`\label{skewsstein1}`, lines 1144–1183): `Matrix.skewSteinFinThree`,
  `Matrix.skewSteinFinThree_transpose`, `Matrix.toMatrix_steinSymmMap_skewSteinFinThree`,
  `Matrix.not_isUnit_steinSymmMap_skewSteinFinThree`,
  `Matrix.not_isTriviallyRangeMonotoneOp_steinSymmMap_skewSteinFinThree`,
  `Matrix.exists_skew_stein_not_triviallyRangeMonotone_fin_three`.
* Example 4.4 (`\label{skewsstein2}`, lines 1186–1231): `Matrix.skewSteinFinFour`,
  `Matrix.skewSteinFinFour_transpose`, `Matrix.toMatrix_steinSymmMap_skewSteinFinFour`,
  `Matrix.not_isUnit_steinSymmMap_skewSteinFinFour`,
  `Matrix.not_isRangeMonotoneOp_steinSymmMap_skewSteinFinFour`,
  `Matrix.not_isTriviallyRangeMonotoneOp_steinSymmMap_skewSteinFinFour`,
  `Matrix.exists_skew_stein_not_rangeMonotone_fin_four`.
* Example 4.5 (`\label{skewsstein3}`, lines 1233–1239) & `n ≥ 3` extension:
  `Matrix.skewSteinFinFive`, `Matrix.skewSteinFinFive_transpose`,
  `Matrix.not_isTriviallyRangeMonotoneOp_steinSymmMap_skewSteinFinFive`,
  `Matrix.exists_skew_stein_not_triviallyRangeMonotone`.
* Example 4.6 (`\label{symstein}`, lines 1245–1276): `Matrix.symmSteinFinTwo`,
  `Matrix.symmSteinFinTwo_transpose`, `Matrix.toMatrix_steinSymmMap_symmSteinFinTwo`,
  `Matrix.not_isUnit_steinSymmMap_symmSteinFinTwo`,
  `Matrix.not_isRangeMonotoneOp_steinSymmMap_symmSteinFinTwo`,
  `Matrix.not_isTriviallyRangeMonotoneOp_steinSymmMap_symmSteinFinTwo`,
  `Matrix.exists_symm_stein_not_rangeMonotone_fin_two`.

## Source correspondence

Corresponds to `main.tex`, Section 4 (`\label{cex}`,
lines 1088–1302) of `arXiv:2305.04932v1`: Examples 4.1 (`\label{invlyo}`), 4.2
(`\label{skewssteinorder2}`), 4.3 (`\label{skewsstein1}`), 4.4 (`\label{skewsstein2}`), 4.5
(`\label{skewsstein3}`), and 4.6 (`\label{symstein}`), together with the higher-order block
extensions for involutory Lyapunov operators (`n ≥ 2`) and skew-symmetric Stein operators
(`n ≥ 3`).
-/

public section

namespace Papers.arxiv_2305_04932

open scoped _root_.Matrix
open _root_.Matrix

namespace Matrix

/-! ### 1. Block-diagonal embedding and index-equivalence transport -/

section BlockTransport

private def embedTopLeftSymm {m k : Type*} (X : SymmFrobenius m) : SymmFrobenius (m ⊕ k) :=
  SymmFrobenius.ofIsSymm (Matrix.fromBlocks X.toMatrix 0 0 0) (by
    simp only [IsSymm, Matrix.fromBlocks_transpose, X.transpose_toMatrix, Matrix.transpose_zero])

private lemma toMatrix_embedTopLeftSymm {m k : Type*} (X : SymmFrobenius m) :
    (embedTopLeftSymm (k := k) X).toMatrix = Matrix.fromBlocks X.toMatrix 0 0 0 := rfl

private lemma embedTopLeftSymm_ne_zero_of_ne_zero {m k : Type*} {X : SymmFrobenius m}
    (hX : X ≠ 0) : embedTopLeftSymm (k := k) X ≠ 0 := fun h0 ↦ hX <|
  SymmFrobenius.toMatrix_injective <| Matrix.ext fun i j ↦ by
    simpa [toMatrix_embedTopLeftSymm] using
      congrFun (congrFun (congrArg SymmFrobenius.toMatrix h0) (Sum.inl i)) (Sum.inl j)

private lemma posSemidef_fromBlocks_zero_iff {m k : Type*} [Finite m] [Finite k]
    {M : Matrix m m ℝ} (hM : M.IsHermitian) :
    (Matrix.fromBlocks M 0 0 (0 : Matrix k k ℝ)).PosSemidef ↔ M.PosSemidef := by
  have : Fintype m := Fintype.ofFinite m
  have : Fintype k := Fintype.ofFinite k
  have hquad : ∀ v : m ⊕ k → ℝ,
      star v ⬝ᵥ (Matrix.fromBlocks M 0 0 (0 : Matrix k k ℝ) *ᵥ v) =
        star (v ∘ Sum.inl) ⬝ᵥ (M *ᵥ (v ∘ Sum.inl)) := fun v ↦ by
    simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks]
  refine ⟨fun hB ↦ Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM fun x ↦ ?_,
    fun hMpsd ↦ Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_⟩
  · have hv := hB.dotProduct_mulVec_nonneg (Sum.elim x 0)
    have hcomp : Sum.elim x (0 : k → ℝ) ∘ Sum.inl = x := by ext i; rfl
    rwa [hquad, hcomp] at hv
  · rw [Matrix.isHermitian_iff_isSymm]
    simp only [IsSymm, Matrix.fromBlocks_transpose, Matrix.transpose_zero]
    rw [Matrix.isHermitian_iff_isSymm.mp hM]
  · rw [hquad]
    exact hMpsd.dotProduct_mulVec_nonneg (v ∘ Sum.inl)

private lemma lyapunovSymmMap_fromBlocks_embedTopLeftSymm {m k : Type*} [Fintype m] [Fintype k]
    (A : Matrix m m ℝ) (D : Matrix k k ℝ) (X : SymmFrobenius m) :
    lyapunovSymmMap (Matrix.fromBlocks A 0 0 D) (embedTopLeftSymm (k := k) X) =
      embedTopLeftSymm (lyapunovSymmMap A X) := by
  apply SymmFrobenius.toMatrix_injective
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [toMatrix_lyapunovSymmMap, toMatrix_embedTopLeftSymm, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_multiply]

private lemma steinSymmMap_fromBlocks_embedTopLeftSymm {m k : Type*} [Fintype m] [Fintype k]
    (A : Matrix m m ℝ) (D : Matrix k k ℝ) (X : SymmFrobenius m) :
    steinSymmMap (Matrix.fromBlocks A 0 0 D) (embedTopLeftSymm (k := k) X) =
      embedTopLeftSymm (steinSymmMap A X) := by
  apply SymmFrobenius.toMatrix_injective
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [toMatrix_steinSymmMap, toMatrix_embedTopLeftSymm, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_multiply]

private lemma not_isUnit_of_map_eq_zero {ι : Type*}
    {T : Module.End ℝ (SymmFrobenius ι)} {X₀ : SymmFrobenius ι}
    (hTX : T X₀ = 0) (hX₀ : X₀ ≠ 0) : ¬ IsUnit T := fun hunit ↦
  hX₀ (((Module.End.isUnit_iff T).mp hunit).1 (hTX.trans (map_zero T).symm))

private lemma not_isRangeMonotoneOp_of_conj {α β : Type*}
    {T₁ : Module.End ℝ (SymmFrobenius α)} {T₂ : Module.End ℝ (SymmFrobenius β)}
    (φ : SymmFrobenius α → SymmFrobenius β)
    (hcomm : ∀ X, T₂ (φ X) = φ (T₁ X))
    (hpsd : ∀ X, (φ X).toMatrix.PosSemidef ↔ X.toMatrix.PosSemidef)
    (hnot : ¬ SymmFrobenius.IsRangeMonotoneOp T₁) :
    ¬ SymmFrobenius.IsRangeMonotoneOp T₂ := by
  rw [SymmFrobenius.isRangeMonotoneOp_iff] at hnot ⊢
  push Not at hnot ⊢
  obtain ⟨_, hTY, ⟨U, rfl⟩, hYnpsd⟩ := hnot
  exact ⟨φ (T₁ U), by rw [hcomm, hpsd]; exact hTY, ⟨φ U, hcomm U⟩, (hpsd _).not.mpr hYnpsd⟩

private lemma not_isTriviallyRangeMonotoneOp_of_conj {α β : Type*}
    {T₁ : Module.End ℝ (SymmFrobenius α)} {T₂ : Module.End ℝ (SymmFrobenius β)}
    (φ : SymmFrobenius α → SymmFrobenius β)
    (hcomm : ∀ X, T₂ (φ X) = φ (T₁ X))
    (hpsd : ∀ X, (φ X).toMatrix.PosSemidef ↔ X.toMatrix.PosSemidef)
    (hne : ∀ {X}, X ≠ 0 → φ X ≠ 0)
    (hnot : ¬ SymmFrobenius.IsTriviallyRangeMonotoneOp T₁) :
    ¬ SymmFrobenius.IsTriviallyRangeMonotoneOp T₂ := by
  rw [SymmFrobenius.isTriviallyRangeMonotoneOp_iff] at hnot ⊢
  push Not at hnot ⊢
  obtain ⟨_, hTY, ⟨U, rfl⟩, hYne⟩ := hnot
  exact ⟨φ (T₁ U), by rw [hcomm, hpsd]; exact hTY, ⟨φ U, hcomm U⟩, hne hYne⟩

private lemma not_isRangeMonotoneOp_lyapunovSymmMap_fromBlocks {m k : Type*} [Fintype m]
    [Fintype k] {A : Matrix m m ℝ} (D : Matrix k k ℝ)
    (hnot : ¬ SymmFrobenius.IsRangeMonotoneOp (lyapunovSymmMap A)) :
    ¬ SymmFrobenius.IsRangeMonotoneOp (lyapunovSymmMap (Matrix.fromBlocks A 0 0 D)) :=
  not_isRangeMonotoneOp_of_conj (embedTopLeftSymm (k := k))
    (lyapunovSymmMap_fromBlocks_embedTopLeftSymm A D)
    (fun X ↦ posSemidef_fromBlocks_zero_iff X.isHermitian_toMatrix) hnot

private lemma not_isTriviallyRangeMonotoneOp_steinSymmMap_fromBlocks {m k : Type*} [Fintype m]
    [Fintype k] {A : Matrix m m ℝ} (D : Matrix k k ℝ)
    (hnot : ¬ SymmFrobenius.IsTriviallyRangeMonotoneOp (steinSymmMap A)) :
    ¬ SymmFrobenius.IsTriviallyRangeMonotoneOp (steinSymmMap (Matrix.fromBlocks A 0 0 D)) :=
  not_isTriviallyRangeMonotoneOp_of_conj (embedTopLeftSymm (k := k))
    (steinSymmMap_fromBlocks_embedTopLeftSymm A D)
    (fun X ↦ posSemidef_fromBlocks_zero_iff X.isHermitian_toMatrix)
    embedTopLeftSymm_ne_zero_of_ne_zero hnot

private lemma sq_fromBlocks_diag_eq_one {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m]
    [DecidableEq k] {A : Matrix m m ℝ} {D : Matrix k k ℝ} (hA : A ^ 2 = 1) (hD : D ^ 2 = 1) :
    (Matrix.fromBlocks A 0 0 D) ^ 2 = 1 := by
  rw [sq, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← sq, hA, hD]
  exact Matrix.fromBlocks_one

private lemma transpose_fromBlocks_diag_eq_self {m k : Type*} {A : Matrix m m ℝ}
    {D : Matrix k k ℝ} (hA : Aᵀ = A) (hD : Dᵀ = D) :
    (Matrix.fromBlocks A 0 0 D)ᵀ = Matrix.fromBlocks A 0 0 D := by
  simp only [Matrix.fromBlocks_transpose, Matrix.transpose_zero, hA, hD]

private lemma transpose_fromBlocks_diag_eq_neg {m k : Type*} {A : Matrix m m ℝ}
    {D : Matrix k k ℝ} (hA : Aᵀ = -A) (hD : Dᵀ = -D) :
    (Matrix.fromBlocks A 0 0 D)ᵀ = -(Matrix.fromBlocks A 0 0 D) := by
  simp only [Matrix.fromBlocks_transpose, Matrix.transpose_zero, hA, hD, Matrix.fromBlocks_neg,
    neg_zero]

private def reindexSymm {α β : Type*} (e : α ≃ β) (X : SymmFrobenius α) : SymmFrobenius β :=
  SymmFrobenius.ofIsSymm (Matrix.reindex e e X.toMatrix) (by
    ext i j
    simp [Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      X.toMatrix_apply_comm])

private lemma toMatrix_reindexSymm {α β : Type*} (e : α ≃ β) (X : SymmFrobenius α) :
    (reindexSymm e X).toMatrix = Matrix.reindex e e X.toMatrix := rfl

private lemma reindexSymm_ne_zero_of_ne_zero {α β : Type*} (e : α ≃ β) {X : SymmFrobenius α}
    (hX : X ≠ 0) : reindexSymm e X ≠ 0 := fun h0 ↦ hX <|
  SymmFrobenius.toMatrix_injective <| Matrix.ext fun i j ↦ by
    simpa [toMatrix_reindexSymm] using
      congrFun (congrFun (congrArg SymmFrobenius.toMatrix h0) (e i)) (e j)

private lemma posSemidef_reindex_iff {α β : Type*} [Finite α] [Finite β] (e : α ≃ β)
    {M : Matrix α α ℝ} (hM : M.IsHermitian) :
    (Matrix.reindex e e M).PosSemidef ↔ M.PosSemidef := by
  have : Fintype α := Fintype.ofFinite α
  have : Fintype β := Fintype.ofFinite β
  have hquad : ∀ v : β → ℝ,
      star v ⬝ᵥ (Matrix.reindex e e M *ᵥ v) = star (v ∘ e) ⬝ᵥ (M *ᵥ (v ∘ e)) := fun v ↦ by
    simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply,
      Function.comp_apply]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  refine ⟨fun hB ↦ Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM fun x ↦ ?_,
    fun hMpsd ↦ Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_⟩
  · have hv := hB.dotProduct_mulVec_nonneg (x ∘ e.symm)
    have hcomp : (x ∘ e.symm) ∘ e = x := by ext i; simp
    rwa [hquad, hcomp] at hv
  · rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    simp only [Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact congrFun (congrFun (Matrix.isHermitian_iff_isSymm.mp hM) (e.symm i)) (e.symm j)
  · rw [hquad]
    exact hMpsd.dotProduct_mulVec_nonneg (v ∘ e)

private lemma lyapunovSymmMap_reindex {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (A : Matrix α α ℝ) (X : SymmFrobenius α) :
    lyapunovSymmMap (Matrix.reindex e e A) (reindexSymm e X) =
      reindexSymm e (lyapunovSymmMap A X) := by
  apply SymmFrobenius.toMatrix_injective
  ext i j
  simp only [toMatrix_lyapunovSymmMap, toMatrix_reindexSymm, Matrix.add_apply, Matrix.mul_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply]
  rw [← e.sum_comp, ← e.sum_comp]
  simp

private lemma steinSymmMap_reindex {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (A : Matrix α α ℝ) (X : SymmFrobenius α) :
    steinSymmMap (Matrix.reindex e e A) (reindexSymm e X) =
      reindexSymm e (steinSymmMap A X) := by
  apply SymmFrobenius.toMatrix_injective
  ext i j
  simp only [toMatrix_steinSymmMap, toMatrix_reindexSymm, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply]
  congr 1
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← e.sum_comp]
  simp

private lemma not_isRangeMonotoneOp_lyapunovSymmMap_reindex {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) {A : Matrix α α ℝ}
    (hnot : ¬ SymmFrobenius.IsRangeMonotoneOp (lyapunovSymmMap A)) :
    ¬ SymmFrobenius.IsRangeMonotoneOp (lyapunovSymmMap (Matrix.reindex e e A)) :=
  not_isRangeMonotoneOp_of_conj (reindexSymm e) (lyapunovSymmMap_reindex e A)
    (fun X ↦ posSemidef_reindex_iff e X.isHermitian_toMatrix) hnot

private lemma not_isTriviallyRangeMonotoneOp_steinSymmMap_reindex {α β : Type*} [Fintype α]
    [Fintype β] (e : α ≃ β) {A : Matrix α α ℝ}
    (hnot : ¬ SymmFrobenius.IsTriviallyRangeMonotoneOp (steinSymmMap A)) :
    ¬ SymmFrobenius.IsTriviallyRangeMonotoneOp (steinSymmMap (Matrix.reindex e e A)) :=
  not_isTriviallyRangeMonotoneOp_of_conj (reindexSymm e) (steinSymmMap_reindex e A)
    (fun X ↦ posSemidef_reindex_iff e X.isHermitian_toMatrix)
    (reindexSymm_ne_zero_of_ne_zero e) hnot

end BlockTransport

/-! ### 2. Example 4.1 (`\label{invlyo}`) and higher-order involutory extensions -/

section Example41

/-- The `2 × 2` involutory swap matrix `A = !![0, 1; 1, 0]` of Example 4.1. -/
@[expose] def involutorySwapFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; 1, 0]

@[simp, grind =] lemma involutorySwapFinTwo_apply (i j : Fin 2) :
    involutorySwapFinTwo i j = !![(0 : ℝ), 1; 1, 0] i j := rfl

/-- `involutorySwapFinTwo ^ 2 = 1`. -/
theorem involutorySwapFinTwo_sq : involutorySwapFinTwo ^ 2 = 1 := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `involutorySwapFinTwoᵀ = involutorySwapFinTwo`. -/
theorem involutorySwapFinTwo_transpose : involutorySwapFinTwoᵀ = involutorySwapFinTwo := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit matrix formula for `lyapunovSymmMap involutorySwapFinTwo X` on
`SymmFrobenius (Fin 2)`. -/
theorem toMatrix_lyapunovSymmMap_involutorySwapFinTwo (X : SymmFrobenius (Fin 2)) :
    (lyapunovSymmMap involutorySwapFinTwo X).toMatrix =
      !![2 * X.toMatrix 0 1, X.toMatrix 0 0 + X.toMatrix 1 1;
         X.toMatrix 0 0 + X.toMatrix 1 1, 2 * X.toMatrix 0 1] := by
  ext i j
  have h10 : X.toMatrix 1 0 = X.toMatrix 0 1 := X.toMatrix_apply_comm 1 0
  fin_cases i <;> fin_cases j <;>
    simp [toMatrix_lyapunovSymmMap, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, h10]
  all_goals ring

/-- For `A = !![0, 1; 1, 0]`, `lyapunovSymmMap A` is singular (`L_A(diag(1, -1)) = 0`). -/
theorem not_isUnit_lyapunovSymmMap_involutorySwapFinTwo :
    ¬ IsUnit (lyapunovSymmMap involutorySwapFinTwo) := by
  let X₀ : SymmFrobenius (Fin 2) :=
    SymmFrobenius.ofIsSymm (Matrix.diagonal ![1, -1]) (Matrix.diagonal_transpose _)
  have hX₀ : X₀.toMatrix = Matrix.diagonal ![1, -1] := rfl
  refine not_isUnit_of_map_eq_zero (X₀ := X₀) ?_ fun h0 ↦ by
    have h00 : X₀.toMatrix 0 0 = 0 := by rw [h0]; rfl
    simp [hX₀] at h00
  apply SymmFrobenius.toMatrix_injective
  rw [toMatrix_lyapunovSymmMap_involutorySwapFinTwo, hX₀]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- For `A = !![0, 1; 1, 0]`, `lyapunovSymmMap A` is not range monotone:
`Y = A = L_A(diag(1, 0))` satisfies `L_A(Y) = 2 • 1 ⪰ 0` while `¬ Y.toMatrix.PosSemidef`. -/
theorem not_isRangeMonotoneOp_lyapunovSymmMap_involutorySwapFinTwo :
    ¬ SymmFrobenius.IsRangeMonotoneOp (lyapunovSymmMap involutorySwapFinTwo) := by
  rw [SymmFrobenius.isRangeMonotoneOp_iff]
  push Not
  let U : SymmFrobenius (Fin 2) :=
    SymmFrobenius.ofIsSymm (Matrix.diagonal ![1, 0]) (Matrix.diagonal_transpose _)
  let Y : SymmFrobenius (Fin 2) :=
    SymmFrobenius.ofIsSymm involutorySwapFinTwo involutorySwapFinTwo_transpose
  have hU : U.toMatrix = Matrix.diagonal ![1, 0] := rfl
  have hY : Y.toMatrix = involutorySwapFinTwo := rfl
  have hLU : lyapunovSymmMap involutorySwapFinTwo U = Y := by
    apply SymmFrobenius.toMatrix_injective
    rw [toMatrix_lyapunovSymmMap_involutorySwapFinTwo, hU, hY]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hLY : (lyapunovSymmMap involutorySwapFinTwo Y).toMatrix = (2 : ℝ) • 1 := by
    rw [toMatrix_lyapunovSymmMap_involutorySwapFinTwo, hY]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  refine ⟨Y, ?_, ⟨U, hLU⟩, fun hYpsd ↦ ?_⟩
  · rw [hLY]; exact Matrix.PosSemidef.one.smul (by norm_num)
  · have hv := hYpsd.dotProduct_mulVec_nonneg ![1, -1]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hY] at hv
    linarith

/-- For `A = !![0, 1; 1, 0]`, `lyapunovSymmMap A` is not trivially range monotone. -/
theorem not_isTriviallyRangeMonotoneOp_lyapunovSymmMap_involutorySwapFinTwo :
    ¬ SymmFrobenius.IsTriviallyRangeMonotoneOp (lyapunovSymmMap involutorySwapFinTwo) :=
  fun h ↦ not_isRangeMonotoneOp_lyapunovSymmMap_involutorySwapFinTwo
    (SymmFrobenius.IsTriviallyRangeMonotoneOp.isRangeMonotoneOp h)

/-- Combined summary of Example 4.1 (`\label{invlyo}`) on `Fin 2`. -/
theorem exists_involutory_lyapunov_not_rangeMonotone_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A ^ 2 = 1 ∧ Aᵀ = A ∧ ¬ IsUnit (lyapunovSymmMap A) ∧
        ¬ SymmFrobenius.IsRangeMonotoneOp (lyapunovSymmMap A) ∧
        ¬ SymmFrobenius.IsTriviallyRangeMonotoneOp (lyapunovSymmMap A) :=
  ⟨involutorySwapFinTwo, involutorySwapFinTwo_sq, involutorySwapFinTwo_transpose,
    not_isUnit_lyapunovSymmMap_involutorySwapFinTwo,
    not_isRangeMonotoneOp_lyapunovSymmMap_involutorySwapFinTwo,
    not_isTriviallyRangeMonotoneOp_lyapunovSymmMap_involutorySwapFinTwo⟩

/-- Block-diagonal extension `Matrix.fromBlocks A 0 0 D` of an involutory symmetric matrix `A`
with an involutory symmetric matrix `D` remains involutory, symmetric, and fails both range
monotonicity and trivial range monotonicity for `lyapunovSymmMap`. -/
theorem fromBlocks_involutory_not_isRangeMonotoneOp_lyapunovSymmMap {m k : Type*} [Fintype m]
    [Fintype k] [DecidableEq m] [DecidableEq k] {A : Matrix m m ℝ} {D : Matrix k k ℝ}
    (hA2 : A ^ 2 = 1) (hD2 : D ^ 2 = 1) (hAT : Aᵀ = A) (hDT : Dᵀ = D)
    (hnot : ¬ SymmFrobenius.IsRangeMonotoneOp (lyapunovSymmMap A)) :
    (Matrix.fromBlocks A 0 0 D) ^ 2 = 1 ∧
      (Matrix.fromBlocks A 0 0 D)ᵀ = Matrix.fromBlocks A 0 0 D ∧
      ¬ SymmFrobenius.IsRangeMonotoneOp (lyapunovSymmMap (Matrix.fromBlocks A 0 0 D)) ∧
      ¬ SymmFrobenius.IsTriviallyRangeMonotoneOp
          (lyapunovSymmMap (Matrix.fromBlocks A 0 0 D)) := by
  have hnot' := not_isRangeMonotoneOp_lyapunovSymmMap_fromBlocks D hnot
  exact ⟨sq_fromBlocks_diag_eq_one hA2 hD2, transpose_fromBlocks_diag_eq_self hAT hDT,
    hnot', fun h ↦ hnot' (SymmFrobenius.IsTriviallyRangeMonotoneOp.isRangeMonotoneOp h)⟩

/-- Specialization of the block-diagonal involutory extension to `D = ±1` on `Fin 1`. -/
theorem fromBlocks_pm_one_fin_one_involutory_not_rangeMonotone {m : Type*} [Fintype m]
    [DecidableEq m] {A : Matrix m m ℝ} (hA2 : A ^ 2 = 1) (hAT : Aᵀ = A)
    (hnot : ¬ SymmFrobenius.IsRangeMonotoneOp (lyapunovSymmMap A))
    {D : Matrix (Fin 1) (Fin 1) ℝ} (hD : D = 1 ∨ D = -1) :
    (Matrix.fromBlocks A 0 0 D) ^ 2 = 1 ∧
      (Matrix.fromBlocks A 0 0 D)ᵀ = Matrix.fromBlocks A 0 0 D ∧
      ¬ SymmFrobenius.IsRangeMonotoneOp (lyapunovSymmMap (Matrix.fromBlocks A 0 0 D)) ∧
      ¬ SymmFrobenius.IsTriviallyRangeMonotoneOp
          (lyapunovSymmMap (Matrix.fromBlocks A 0 0 D)) := by
  have hD2 : D ^ 2 = 1 := by rcases hD with rfl | rfl <;> simp [sq]
  have hDT : Dᵀ = D := by rcases hD with rfl | rfl <;> simp
  exact fromBlocks_involutory_not_isRangeMonotoneOp_lyapunovSymmMap hA2 hD2 hAT hDT hnot

/-- For every `n ≥ 2`, there exists a real symmetric involutory `n × n` matrix `A` such that
`lyapunovSymmMap A` is neither range monotone nor trivially range monotone. -/
theorem exists_involutory_lyapunov_not_rangeMonotone :
    ∀ n ≥ 2, ∃ A : Matrix (Fin n) (Fin n) ℝ,
      A ^ 2 = 1 ∧ Aᵀ = A ∧
        ¬ SymmFrobenius.IsRangeMonotoneOp (lyapunovSymmMap A) ∧
        ¬ SymmFrobenius.IsTriviallyRangeMonotoneOp (lyapunovSymmMap A) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    exact ⟨involutorySwapFinTwo, involutorySwapFinTwo_sq, involutorySwapFinTwo_transpose,
      not_isRangeMonotoneOp_lyapunovSymmMap_involutorySwapFinTwo,
      not_isTriviallyRangeMonotoneOp_lyapunovSymmMap_involutorySwapFinTwo⟩
  | succ m hm ih =>
    obtain ⟨A, hA2, hAT, hnot, _⟩ := ih
    let e : Fin m ⊕ Fin 1 ≃ Fin (m + 1) := finSumFinEquiv
    let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      Matrix.reindex e e (Matrix.fromBlocks A 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))
    have hblk := fromBlocks_pm_one_fin_one_involutory_not_rangeMonotone hA2 hAT hnot (.inl rfl)
    have hB2 : B ^ 2 = 1 := by
      rw [sq]
      ext i j
      simp only [B, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.one_apply]
      rw [← e.sum_comp]
      simp only [Equiv.symm_apply_apply]
      have hmul : ∑ x, Matrix.fromBlocks A 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) (e.symm i) x *
          Matrix.fromBlocks A 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) x (e.symm j) =
          ((Matrix.fromBlocks A 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) ^ 2)
            (e.symm i) (e.symm j) := by
        rw [sq, Matrix.mul_apply]
      rw [hmul, hblk.1]
      simp [Matrix.one_apply]
    have hBT : Bᵀ = B := by
      ext i j
      simp only [B, Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact congrFun (congrFun hblk.2.1 (e.symm i)) (e.symm j)
    have hBnot : ¬ SymmFrobenius.IsRangeMonotoneOp (lyapunovSymmMap B) :=
      not_isRangeMonotoneOp_lyapunovSymmMap_reindex e hblk.2.2.1
    exact ⟨B, hB2, hBT, hBnot,
      fun h ↦ hBnot (SymmFrobenius.IsTriviallyRangeMonotoneOp.isRangeMonotoneOp h)⟩

end Example41

/-! ### 3. Example 4.2 (`\label{skewssteinorder2}`) — Skew-symmetric Stein operator (n = 1, 2) -/

section Example42

/-- Every skew-symmetric `1 × 1` real matrix is zero. -/
theorem eq_zero_of_transpose_eq_neg_fin_one {A : Matrix (Fin 1) (Fin 1) ℝ} (hA : Aᵀ = -A) :
    A = 0 := by
  ext i j
  have hij := congrFun (congrFun hA i) j
  fin_cases i; fin_cases j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.zero_apply] at hij ⊢
  linarith

/-- For any skew-symmetric `1 × 1` real matrix `A`, `steinSymmMap A = 1`. -/
theorem steinSymmMap_eq_one_of_transpose_eq_neg_fin_one {A : Matrix (Fin 1) (Fin 1) ℝ}
    (hA : Aᵀ = -A) :
    steinSymmMap A = 1 := by
  rw [eq_zero_of_transpose_eq_neg_fin_one hA, steinSymmMap_zero]
  rfl

/-- For `n = 1` and `Aᵀ = -A`, `steinSymmMap A` is monotone and range monotone, while failing
trivial range monotonicity since `steinSymmMap A 1 = 1 ⪰ 0` with `1 ≠ 0`. -/
theorem steinSymmMap_monotone_and_rangeMonotone_fin_one {A : Matrix (Fin 1) (Fin 1) ℝ}
    (hA : Aᵀ = -A) :
    (∀ X : SymmFrobenius (Fin 1),
        (steinSymmMap A X).toMatrix.PosSemidef → X.toMatrix.PosSemidef) ∧
      SymmFrobenius.IsRangeMonotoneOp (steinSymmMap A) ∧
      ¬ SymmFrobenius.IsTriviallyRangeMonotoneOp (steinSymmMap A) := by
  have hS : steinSymmMap A = 1 := steinSymmMap_eq_one_of_transpose_eq_neg_fin_one hA
  refine ⟨fun X hX ↦ ?_, ?_, ?_⟩
  · rw [hS] at hX; exact hX
  · exact SymmFrobenius.isRangeMonotoneOp_of_sq_eq_self (by rw [hS, one_pow])
  · rw [SymmFrobenius.isTriviallyRangeMonotoneOp_iff]
    push Not
    let I₁ : SymmFrobenius (Fin 1) := SymmFrobenius.ofIsSymm 1 Matrix.isSymm_one
    have hI₁ : I₁.toMatrix = 1 := rfl
    refine ⟨I₁, ?_, ⟨I₁, by rw [hS]; rfl⟩, fun h0 ↦ ?_⟩
    · rw [hS]; exact Matrix.PosSemidef.one
    · have h00 : I₁.toMatrix 0 0 = 0 := by rw [h0]; rfl
      simp [hI₁] at h00

/-- Positive normalized `2 × 2` skew-symmetric matrix `!![0, 1; -1, 0]` of Example 4.2. -/
@[expose] def skewFinTwoPos : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; -1, 0]

/-- Negative normalized `2 × 2` skew-symmetric matrix `!![0, -1; 1, 0]` of Example 4.2. -/
@[expose] def skewFinTwoNeg : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -1; 1, 0]

@[simp, grind =] lemma skewFinTwoPos_apply (i j : Fin 2) :
    skewFinTwoPos i j = !![(0 : ℝ), 1; -1, 0] i j := rfl

@[simp, grind =] lemma skewFinTwoNeg_apply (i j : Fin 2) :
    skewFinTwoNeg i j = !![(0 : ℝ), -1; 1, 0] i j := rfl

/-- Explicit matrix formula for `steinSymmMap A X` when `A = !![0, 1; -1, 0]` or
`A = !![0, -1; 1, 0]`. -/
theorem toMatrix_steinSymmMap_skewFinTwo {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A = skewFinTwoPos ∨ A = skewFinTwoNeg) (X : SymmFrobenius (Fin 2)) :
    (steinSymmMap A X).toMatrix =
      !![X.toMatrix 0 0 - X.toMatrix 1 1, 2 * X.toMatrix 0 1;
         2 * X.toMatrix 0 1, X.toMatrix 1 1 - X.toMatrix 0 0] := by
  have h10 : X.toMatrix 1 0 = X.toMatrix 0 1 := X.toMatrix_apply_comm 1 0
  rcases hA with rfl | rfl <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [toMatrix_steinSymmMap, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_two, h10];
     all_goals ring)

/-- For `n = 2` and normalized skew-symmetric `A = ±!![0, 1; -1, 0]`, `steinSymmMap A` is singular
(`S_A(1) = 0`) and trivially range monotone. -/
theorem not_isUnit_and_isTriviallyRangeMonotoneOp_steinSymmMap_skewFinTwo
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A = skewFinTwoPos ∨ A = skewFinTwoNeg) :
    ¬ IsUnit (steinSymmMap A) ∧ SymmFrobenius.IsTriviallyRangeMonotoneOp (steinSymmMap A) := by
  refine ⟨?_, ?_⟩
  · let I₂ : SymmFrobenius (Fin 2) := SymmFrobenius.ofIsSymm 1 Matrix.isSymm_one
    have hI₂ : I₂.toMatrix = 1 := rfl
    refine not_isUnit_of_map_eq_zero (X₀ := I₂) ?_ fun h0 ↦ by
      have h00 : I₂.toMatrix 0 0 = 0 := by rw [h0]; rfl
      simp [hI₂] at h00
    apply SymmFrobenius.toMatrix_injective
    rw [toMatrix_steinSymmMap_skewFinTwo hA, hI₂]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · rw [SymmFrobenius.isTriviallyRangeMonotoneOp_iff]
    rintro X hSX ⟨U, rfl⟩
    have hU := toMatrix_steinSymmMap_skewFinTwo hA U
    have hSU := toMatrix_steinSymmMap_skewFinTwo hA (steinSymmMap A U)
    rw [hSU] at hSX
    have hv0 := hSX.dotProduct_mulVec_nonneg ![1, 0]
    have hv1 := hSX.dotProduct_mulVec_nonneg ![0, 1]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, star_trivial,
      mul_one, mul_zero, add_zero, zero_add] at hv0 hv1
    have hdiag : (steinSymmMap A U).toMatrix 0 0 = (steinSymmMap A U).toMatrix 1 1 := by linarith
    have hvoff := hSX.dotProduct_mulVec_nonneg ![1, -(steinSymmMap A U).toMatrix 0 1]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, star_trivial,
      mul_one, one_mul, hdiag] at hvoff
    have hb : (steinSymmMap A U).toMatrix 0 1 = 0 := by nlinarith
    have ha : (steinSymmMap A U).toMatrix 0 0 = 0 := by
      have h00 : (steinSymmMap A U).toMatrix 0 0 = U.toMatrix 0 0 - U.toMatrix 1 1 :=
        congrFun (congrFun hU 0) 0
      have h11 : (steinSymmMap A U).toMatrix 1 1 = U.toMatrix 1 1 - U.toMatrix 0 0 :=
        congrFun (congrFun hU 1) 1
      linarith
    have hd : (steinSymmMap A U).toMatrix 1 1 = 0 := by linarith
    apply SymmFrobenius.toMatrix_injective
    ext i j
    have hsym : (steinSymmMap A U).toMatrix 1 0 = (steinSymmMap A U).toMatrix 0 1 :=
      (steinSymmMap A U).toMatrix_apply_comm 1 0
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hd, hsym]

end Example42

/-! ### 4. Example 4.3 (`\label{skewsstein1}`) — Skew-symmetric Stein counterexample for n = 3 -/

section Example43

/-- The `3 × 3` skew-symmetric matrix
`A = (1 / Real.sqrt 2) • !![0, 1, 0; -1, 0, 1; 0, -1, 0]` of Example 4.3. -/
@[expose] noncomputable def skewSteinFinThree : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / Real.sqrt 2) • !![0, 1, 0; -1, 0, 1; 0, -1, 0]

@[simp, grind =] lemma skewSteinFinThree_apply (i j : Fin 3) :
    skewSteinFinThree i j = (1 / Real.sqrt 2) * !![(0 : ℝ), 1, 0; -1, 0, 1; 0, -1, 0] i j := rfl

/-- `skewSteinFinThreeᵀ = -skewSteinFinThree`. -/
theorem skewSteinFinThree_transpose : skewSteinFinThreeᵀ = -skewSteinFinThree := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit matrix formula for `steinSymmMap skewSteinFinThree X` on
`SymmFrobenius (Fin 3)`. -/
theorem toMatrix_steinSymmMap_skewSteinFinThree (X : SymmFrobenius (Fin 3)) :
    (steinSymmMap skewSteinFinThree X).toMatrix =
      (1 / 2 : ℝ) •
        !![2 * X.toMatrix 0 0 - X.toMatrix 1 1,
           3 * X.toMatrix 0 1 - X.toMatrix 1 2,
           2 * X.toMatrix 0 2 + X.toMatrix 1 1;
           3 * X.toMatrix 0 1 - X.toMatrix 1 2,
           2 * X.toMatrix 1 1 + 2 * X.toMatrix 0 2 - X.toMatrix 0 0 - X.toMatrix 2 2,
           3 * X.toMatrix 1 2 - X.toMatrix 0 1;
           2 * X.toMatrix 0 2 + X.toMatrix 1 1,
           3 * X.toMatrix 1 2 - X.toMatrix 0 1,
           2 * X.toMatrix 2 2 - X.toMatrix 1 1] := by
  have hsq : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have h10 : X.toMatrix 1 0 = X.toMatrix 0 1 := X.toMatrix_apply_comm 1 0
  have h20 : X.toMatrix 2 0 = X.toMatrix 0 2 := X.toMatrix_apply_comm 2 0
  have h21 : X.toMatrix 2 1 = X.toMatrix 1 2 := X.toMatrix_apply_comm 2 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, toMatrix_steinSymmMap,
      Matrix.sub_apply, one_div, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_fin_one,
      smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      skewSteinFinThree_apply, h10, h20, h21]
  all_goals (ring_nf; rw [hsq]; ring)

/-- For `A = skewSteinFinThree`, `steinSymmMap A` is singular (`S_A(X₀) = 0` for
`X₀ = !![-1, 0, 1; 0, -2, 0; 1, 0, -1]`). -/
theorem not_isUnit_steinSymmMap_skewSteinFinThree :
    ¬ IsUnit (steinSymmMap skewSteinFinThree) := by
  let X₀ : SymmFrobenius (Fin 3) :=
    SymmFrobenius.ofIsSymm !![-1, 0, 1; 0, -2, 0; 1, 0, -1] (by
      ext i j; fin_cases i <;> fin_cases j <;> simp)
  have hX₀ : X₀.toMatrix = !![-1, 0, 1; 0, -2, 0; 1, 0, -1] := rfl
  refine not_isUnit_of_map_eq_zero (X₀ := X₀) ?_ fun h0 ↦ by
    have h00 : X₀.toMatrix 0 0 = 0 := by rw [h0]; rfl
    simp [hX₀] at h00
  apply SymmFrobenius.toMatrix_injective
  rw [toMatrix_steinSymmMap_skewSteinFinThree, hX₀]
  ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num

/-- For `A = skewSteinFinThree`, `steinSymmMap A` is not trivially range monotone:
`Y = S_A(U) = (1 / 2) • !![3, 0, 3; 0, 0, 0; 3, 0, 3]` satisfies `Y ≠ 0`, `Y.toMatrix.PosSemidef`,
and `(steinSymmMap A Y).toMatrix.PosSemidef`. -/
theorem not_isTriviallyRangeMonotoneOp_steinSymmMap_skewSteinFinThree :
    ¬ SymmFrobenius.IsTriviallyRangeMonotoneOp (steinSymmMap skewSteinFinThree) := by
  rw [SymmFrobenius.isTriviallyRangeMonotoneOp_iff]
  push Not
  let U : SymmFrobenius (Fin 3) :=
    SymmFrobenius.ofIsSymm !![2, 0, 1; 0, 1, 0; 1, 0, 2] (by
      ext i j; fin_cases i <;> fin_cases j <;> simp)
  let Y : SymmFrobenius (Fin 3) :=
    SymmFrobenius.ofIsSymm ((1 / 2 : ℝ) • !![3, 0, 3; 0, 0, 0; 3, 0, 3]) (by
      ext i j; fin_cases i <;> fin_cases j <;> simp)
  have hU : U.toMatrix = !![2, 0, 1; 0, 1, 0; 1, 0, 2] := rfl
  have hY : Y.toMatrix = (1 / 2 : ℝ) • !![3, 0, 3; 0, 0, 0; 3, 0, 3] := rfl
  have hSU : steinSymmMap skewSteinFinThree U = Y := by
    apply SymmFrobenius.toMatrix_injective
    rw [toMatrix_steinSymmMap_skewSteinFinThree, hU, hY]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hSY : steinSymmMap skewSteinFinThree Y = Y := by
    apply SymmFrobenius.toMatrix_injective
    rw [toMatrix_steinSymmMap_skewSteinFinThree, hY]
    ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
  have hYpsd : Y.toMatrix.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg Y.isHermitian_toMatrix fun x ↦ ?_
    have hquad : star x ⬝ᵥ (Y.toMatrix *ᵥ x) = (3 / 2 : ℝ) * (x 0 + x 2) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hY]
      ring
    rw [hquad]
    positivity
  refine ⟨Y, ?_, ⟨U, hSU⟩, fun h0 ↦ ?_⟩
  · rwa [hSY]
  · have h00 : Y.toMatrix 0 0 = 0 := by rw [h0]; rfl
    simp [hY] at h00

/-- Combined summary of Example 4.3 (`\label{skewsstein1}`) on `Fin 3`. -/
theorem exists_skew_stein_not_triviallyRangeMonotone_fin_three :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      Aᵀ = -A ∧ ¬ IsUnit (steinSymmMap A) ∧
        ¬ SymmFrobenius.IsTriviallyRangeMonotoneOp (steinSymmMap A) :=
  ⟨skewSteinFinThree, skewSteinFinThree_transpose, not_isUnit_steinSymmMap_skewSteinFinThree,
    not_isTriviallyRangeMonotoneOp_steinSymmMap_skewSteinFinThree⟩

/-- Counterexample to the printed `(2, 3)` entry `(1 / 2) * (3 * e - 2 * b)` of
`S_A(X)` in Example 4.3 (`\label{skewsstein1}`, `main.tex:1158`): for `X = E_{01} + E_{10}`
(`b = 1, e = 0`), `(steinSymmMap skewSteinFinThree X).toMatrix 1 2 = -1 / 2 ≠ -1`. -/
theorem exists_skewSteinFinThree_entry_one_two_ne_printed :
    ∃ X : SymmFrobenius (Fin 3),
      (steinSymmMap skewSteinFinThree X).toMatrix 1 2 ≠
        (1 / 2 : ℝ) * (3 * X.toMatrix 1 2 - 2 * X.toMatrix 0 1) := by
  let X : SymmFrobenius (Fin 3) :=
    SymmFrobenius.ofIsSymm !![0, 1, 0; 1, 0, 0; 0, 0, 0] (by
      ext i j; fin_cases i <;> fin_cases j <;> simp)
  have hX : X.toMatrix = !![0, 1, 0; 1, 0, 0; 0, 0, 0] := rfl
  refine ⟨X, ?_⟩
  rw [toMatrix_steinSymmMap_skewSteinFinThree, hX]
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_fin_one, smul_eq_mul]
  norm_num

end Example43

/-! ### 5. Example 4.4 (`\label{skewsstein2}`) — Skew-symmetric Stein counterexample for n = 4 -/

section Example44

/-- The `4 × 4` block skew-symmetric matrix
`A = !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 2; 0, 0, -2, 0]` of Example 4.4. -/
@[expose] def skewSteinFinFour : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 2; 0, 0, -2, 0]

@[simp, grind =] lemma skewSteinFinFour_apply (i j : Fin 4) :
    skewSteinFinFour i j = !![(0 : ℝ), 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 2; 0, 0, -2, 0] i j := rfl

/-- `skewSteinFinFourᵀ = -skewSteinFinFour`. -/
theorem skewSteinFinFour_transpose : skewSteinFinFourᵀ = -skewSteinFinFour := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit matrix formula for `steinSymmMap skewSteinFinFour X` on
`SymmFrobenius (Fin 4)`. -/
theorem toMatrix_steinSymmMap_skewSteinFinFour (X : SymmFrobenius (Fin 4)) :
    (steinSymmMap skewSteinFinFour X).toMatrix =
      !![X.toMatrix 0 0 - X.toMatrix 1 1,
         2 * X.toMatrix 0 1,
         X.toMatrix 0 2 - 2 * X.toMatrix 1 3,
         X.toMatrix 0 3 + 2 * X.toMatrix 1 2;
         2 * X.toMatrix 0 1,
         X.toMatrix 1 1 - X.toMatrix 0 0,
         X.toMatrix 1 2 + 2 * X.toMatrix 0 3,
         X.toMatrix 1 3 - 2 * X.toMatrix 0 2;
         X.toMatrix 0 2 - 2 * X.toMatrix 1 3,
         X.toMatrix 1 2 + 2 * X.toMatrix 0 3,
         X.toMatrix 2 2 - 4 * X.toMatrix 3 3,
         5 * X.toMatrix 2 3;
         X.toMatrix 0 3 + 2 * X.toMatrix 1 2,
         X.toMatrix 1 3 - 2 * X.toMatrix 0 2,
         5 * X.toMatrix 2 3,
         X.toMatrix 3 3 - 4 * X.toMatrix 2 2] := by
  have h10 : X.toMatrix 1 0 = X.toMatrix 0 1 := X.toMatrix_apply_comm 1 0
  have h20 : X.toMatrix 2 0 = X.toMatrix 0 2 := X.toMatrix_apply_comm 2 0
  have h21 : X.toMatrix 2 1 = X.toMatrix 1 2 := X.toMatrix_apply_comm 2 1
  have h30 : X.toMatrix 3 0 = X.toMatrix 0 3 := X.toMatrix_apply_comm 3 0
  have h31 : X.toMatrix 3 1 = X.toMatrix 1 3 := X.toMatrix_apply_comm 3 1
  have h32 : X.toMatrix 3 2 = X.toMatrix 2 3 := X.toMatrix_apply_comm 3 2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toMatrix_steinSymmMap, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_four, h10, h20, h21, h30, h31, h32]
  all_goals ring

/-- For `A = skewSteinFinFour`, `steinSymmMap A` is singular (`S_A(diag(1, 1, 0, 0)) = 0`). -/
theorem not_isUnit_steinSymmMap_skewSteinFinFour :
    ¬ IsUnit (steinSymmMap skewSteinFinFour) := by
  let X₀ : SymmFrobenius (Fin 4) :=
    SymmFrobenius.ofIsSymm (Matrix.diagonal ![1, 1, 0, 0]) (Matrix.diagonal_transpose _)
  have hX₀ : X₀.toMatrix = Matrix.diagonal ![1, 1, 0, 0] := rfl
  refine not_isUnit_of_map_eq_zero (X₀ := X₀) ?_ fun h0 ↦ by
    have h00 : X₀.toMatrix 0 0 = 0 := by rw [h0]; rfl
    simp [hX₀] at h00
  apply SymmFrobenius.toMatrix_injective
  rw [toMatrix_steinSymmMap_skewSteinFinFour, hX₀]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- For `A = skewSteinFinFour`, `steinSymmMap A` is not range monotone:
`Y = S_A(diag(0, 0, 1, 1)) = diag(0, 0, -3, -3)` satisfies `S_A(Y) = diag(0, 0, 9, 9) ⪰ 0`
while `¬ Y.toMatrix.PosSemidef`. -/
theorem not_isRangeMonotoneOp_steinSymmMap_skewSteinFinFour :
    ¬ SymmFrobenius.IsRangeMonotoneOp (steinSymmMap skewSteinFinFour) := by
  rw [SymmFrobenius.isRangeMonotoneOp_iff]
  push Not
  let U : SymmFrobenius (Fin 4) :=
    SymmFrobenius.ofIsSymm (Matrix.diagonal ![0, 0, 1, 1]) (Matrix.diagonal_transpose _)
  let Y : SymmFrobenius (Fin 4) :=
    SymmFrobenius.ofIsSymm (Matrix.diagonal ![0, 0, -3, -3]) (Matrix.diagonal_transpose _)
  have hU : U.toMatrix = Matrix.diagonal ![0, 0, 1, 1] := rfl
  have hY : Y.toMatrix = Matrix.diagonal ![0, 0, -3, -3] := rfl
  have hSU : steinSymmMap skewSteinFinFour U = Y := by
    apply SymmFrobenius.toMatrix_injective
    rw [toMatrix_steinSymmMap_skewSteinFinFour, hU, hY]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hSY : (steinSymmMap skewSteinFinFour Y).toMatrix = Matrix.diagonal ![0, 0, 9, 9] := by
    rw [toMatrix_steinSymmMap_skewSteinFinFour, hY]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  refine ⟨Y, ?_, ⟨U, hSU⟩, fun hYpsd ↦ ?_⟩
  · rw [hSY, Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> simp
  · have hv := hYpsd.dotProduct_mulVec_nonneg ![0, 0, 1, 0]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, hY] at hv
    linarith

/-- For `A = skewSteinFinFour`, `steinSymmMap A` is not trivially range monotone. -/
theorem not_isTriviallyRangeMonotoneOp_steinSymmMap_skewSteinFinFour :
    ¬ SymmFrobenius.IsTriviallyRangeMonotoneOp (steinSymmMap skewSteinFinFour) :=
  fun h ↦ not_isRangeMonotoneOp_steinSymmMap_skewSteinFinFour
    (SymmFrobenius.IsTriviallyRangeMonotoneOp.isRangeMonotoneOp h)

/-- Combined summary of Example 4.4 (`\label{skewsstein2}`) on `Fin 4`. -/
theorem exists_skew_stein_not_rangeMonotone_fin_four :
    ∃ A : Matrix (Fin 4) (Fin 4) ℝ,
      Aᵀ = -A ∧ ¬ IsUnit (steinSymmMap A) ∧
        ¬ SymmFrobenius.IsRangeMonotoneOp (steinSymmMap A) ∧
        ¬ SymmFrobenius.IsTriviallyRangeMonotoneOp (steinSymmMap A) :=
  ⟨skewSteinFinFour, skewSteinFinFour_transpose, not_isUnit_steinSymmMap_skewSteinFinFour,
    not_isRangeMonotoneOp_steinSymmMap_skewSteinFinFour,
    not_isTriviallyRangeMonotoneOp_steinSymmMap_skewSteinFinFour⟩

end Example44

/-! ### 6. Example 4.5 (`\label{skewsstein3}`) — n = 5 block extension and all orders n ≥ 3 -/

section Example45

/-- The `5 × 5` block-diagonal skew-symmetric matrix
`fromBlocks skewSteinFinThree 0 0 skewFinTwoNeg` reindexed to `Fin 5` via `finSumFinEquiv`,
from Example 4.5. -/
@[expose] noncomputable def skewSteinFinFive : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks skewSteinFinThree 0 0 skewFinTwoNeg)

@[simp, grind =] lemma skewSteinFinFive_apply (i j : Fin 5) :
    skewSteinFinFive i j =
      Matrix.fromBlocks skewSteinFinThree 0 0 skewFinTwoNeg
        (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) := rfl

/-- `skewSteinFinFiveᵀ = -skewSteinFinFive`. -/
theorem skewSteinFinFive_transpose : skewSteinFinFiveᵀ = -skewSteinFinFive := by
  have hJ₂ : skewFinTwoNegᵀ = -skewFinTwoNeg := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hblk := transpose_fromBlocks_diag_eq_neg skewSteinFinThree_transpose hJ₂
  ext i j
  have hij := congrFun (congrFun hblk (finSumFinEquiv.symm i)) (finSumFinEquiv.symm j)
  simpa [skewSteinFinFive, Matrix.transpose_apply, Matrix.neg_apply] using hij

/-- For `B = skewSteinFinFive`, `steinSymmMap B` is not trivially range monotone. -/
theorem not_isTriviallyRangeMonotoneOp_steinSymmMap_skewSteinFinFive :
    ¬ SymmFrobenius.IsTriviallyRangeMonotoneOp (steinSymmMap skewSteinFinFive) :=
  not_isTriviallyRangeMonotoneOp_steinSymmMap_reindex finSumFinEquiv
    (not_isTriviallyRangeMonotoneOp_steinSymmMap_fromBlocks skewFinTwoNeg
      not_isTriviallyRangeMonotoneOp_steinSymmMap_skewSteinFinThree)

/-- For every `n ≥ 3`, there exists a skew-symmetric `n × n` real matrix `A` such that
`steinSymmMap A` is not trivially range monotone. -/
theorem exists_skew_stein_not_triviallyRangeMonotone :
    ∀ n ≥ 3, ∃ A : Matrix (Fin n) (Fin n) ℝ,
      Aᵀ = -A ∧ ¬ SymmFrobenius.IsTriviallyRangeMonotoneOp (steinSymmMap A) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    exact ⟨skewSteinFinThree, skewSteinFinThree_transpose,
      not_isTriviallyRangeMonotoneOp_steinSymmMap_skewSteinFinThree⟩
  | succ m hm ih =>
    obtain ⟨A, hAT, hnot⟩ := ih
    let e : Fin m ⊕ Fin 1 ≃ Fin (m + 1) := finSumFinEquiv
    let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      Matrix.reindex e e (Matrix.fromBlocks A 0 0 (0 : Matrix (Fin 1) (Fin 1) ℝ))
    have hblk := transpose_fromBlocks_diag_eq_neg hAT (by simp :
      (0 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ = -0)
    have hBT : Bᵀ = -B := by
      ext i j
      have hij := congrFun (congrFun hblk (e.symm i)) (e.symm j)
      simpa [B, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
        Matrix.neg_apply] using hij
    exact ⟨B, hBT, not_isTriviallyRangeMonotoneOp_steinSymmMap_reindex e
      (not_isTriviallyRangeMonotoneOp_steinSymmMap_fromBlocks
        (0 : Matrix (Fin 1) (Fin 1) ℝ) hnot)⟩

end Example45

/-! ### 7. Example 4.6 (`\label{symstein}`) — Symmetric Stein counterexample for n = 2 -/

section Example46

/-- The `2 × 2` symmetric diagonal matrix `A = Matrix.diagonal ![1, 2]` of Example 4.6. -/
@[expose] def symmSteinFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, 2]

@[simp, grind =] lemma symmSteinFinTwo_apply (i j : Fin 2) :
    symmSteinFinTwo i j = Matrix.diagonal (![(1 : ℝ), 2]) i j := rfl

/-- `symmSteinFinTwoᵀ = symmSteinFinTwo`. -/
theorem symmSteinFinTwo_transpose : symmSteinFinTwoᵀ = symmSteinFinTwo :=
  Matrix.diagonal_transpose _

/-- Explicit matrix formula for `steinSymmMap symmSteinFinTwo X` on `SymmFrobenius (Fin 2)`. -/
theorem toMatrix_steinSymmMap_symmSteinFinTwo (X : SymmFrobenius (Fin 2)) :
    (steinSymmMap symmSteinFinTwo X).toMatrix =
      !![0, -X.toMatrix 0 1; -X.toMatrix 0 1, -3 * X.toMatrix 1 1] := by
  have h10 : X.toMatrix 1 0 = X.toMatrix 0 1 := X.toMatrix_apply_comm 1 0
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toMatrix_steinSymmMap, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, h10]
  all_goals ring

/-- For `A = Matrix.diagonal ![1, 2]`, `steinSymmMap A` is singular (`S_A(diag(1, 0)) = 0`). -/
theorem not_isUnit_steinSymmMap_symmSteinFinTwo :
    ¬ IsUnit (steinSymmMap symmSteinFinTwo) := by
  let X₀ : SymmFrobenius (Fin 2) :=
    SymmFrobenius.ofIsSymm (Matrix.diagonal ![1, 0]) (Matrix.diagonal_transpose _)
  have hX₀ : X₀.toMatrix = Matrix.diagonal ![1, 0] := rfl
  refine not_isUnit_of_map_eq_zero (X₀ := X₀) ?_ fun h0 ↦ by
    have h00 : X₀.toMatrix 0 0 = 0 := by rw [h0]; rfl
    simp [hX₀] at h00
  apply SymmFrobenius.toMatrix_injective
  rw [toMatrix_steinSymmMap_symmSteinFinTwo, hX₀]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- For `A = Matrix.diagonal ![1, 2]`, `steinSymmMap A` is not range monotone:
`Y = S_A(diag(0, 1 / 3)) = diag(0, -1)` satisfies `S_A(Y) = diag(0, 3) ⪰ 0` while
`¬ Y.toMatrix.PosSemidef`. -/
theorem not_isRangeMonotoneOp_steinSymmMap_symmSteinFinTwo :
    ¬ SymmFrobenius.IsRangeMonotoneOp (steinSymmMap symmSteinFinTwo) := by
  rw [SymmFrobenius.isRangeMonotoneOp_iff]
  push Not
  let U : SymmFrobenius (Fin 2) :=
    SymmFrobenius.ofIsSymm (Matrix.diagonal ![0, 1 / 3]) (Matrix.diagonal_transpose _)
  let Y : SymmFrobenius (Fin 2) :=
    SymmFrobenius.ofIsSymm (Matrix.diagonal ![0, -1]) (Matrix.diagonal_transpose _)
  have hU : U.toMatrix = Matrix.diagonal ![0, 1 / 3] := rfl
  have hY : Y.toMatrix = Matrix.diagonal ![0, -1] := rfl
  have hSU : steinSymmMap symmSteinFinTwo U = Y := by
    apply SymmFrobenius.toMatrix_injective
    rw [toMatrix_steinSymmMap_symmSteinFinTwo, hU, hY]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hSY : (steinSymmMap symmSteinFinTwo Y).toMatrix = Matrix.diagonal ![0, 3] := by
    rw [toMatrix_steinSymmMap_symmSteinFinTwo, hY]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  refine ⟨Y, ?_, ⟨U, hSU⟩, fun hYpsd ↦ ?_⟩
  · rw [hSY, Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> simp
  · have hv := hYpsd.dotProduct_mulVec_nonneg ![0, 1]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hY] at hv
    linarith

/-- For `A = Matrix.diagonal ![1, 2]`, `steinSymmMap A` is not trivially range monotone. -/
theorem not_isTriviallyRangeMonotoneOp_steinSymmMap_symmSteinFinTwo :
    ¬ SymmFrobenius.IsTriviallyRangeMonotoneOp (steinSymmMap symmSteinFinTwo) :=
  fun h ↦ not_isRangeMonotoneOp_steinSymmMap_symmSteinFinTwo
    (SymmFrobenius.IsTriviallyRangeMonotoneOp.isRangeMonotoneOp h)

/-- Combined summary of Example 4.6 (`\label{symstein}`) on `Fin 2`. -/
theorem exists_symm_stein_not_rangeMonotone_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      Aᵀ = A ∧ ¬ IsUnit (steinSymmMap A) ∧
        ¬ SymmFrobenius.IsRangeMonotoneOp (steinSymmMap A) ∧
        ¬ SymmFrobenius.IsTriviallyRangeMonotoneOp (steinSymmMap A) :=
  ⟨symmSteinFinTwo, symmSteinFinTwo_transpose, not_isUnit_steinSymmMap_symmSteinFinTwo,
    not_isRangeMonotoneOp_steinSymmMap_symmSteinFinTwo,
    not_isTriviallyRangeMonotoneOp_steinSymmMap_symmSteinFinTwo⟩

end Example46

end Matrix

end Papers.arxiv_2305_04932
