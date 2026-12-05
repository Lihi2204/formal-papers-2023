module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaerdan Shataer, Amos S. Lawless, Nancy K.
   Nichols, "The Conditioning of Hybrid Variational Data Assimilation", arXiv:2306.11869,
   https://arxiv.org/abs/2306.11869. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11869.SpectralBounds
public import Papers.arxiv_2306_11869.ProblemFormulation
public import PaperLib.NumericalAnalysis.LinearAlgebra.HessianConditioning

/-! # Condition Number Bounds for Preconditioned Hybrid 4D-Var with CVT

Formalization of Section 3.3 and the analytical switching-weight properties
in Section 5 of Shaerdan Shataer, Amos S.
Lawless, and Nancy K. Nichols, *"The Conditioning of Hybrid Variational Data Assimilation"*
(`arXiv:2306.11869v1`) on canonical `PaperLib`/`TauCeti` spectral carriers.

## Main declarations

* `sumFinEquiv`, `cvtObsGramianFin`, `hessianP4DFin`, `hessianP4DFin_posDef`,
  `hessianP4DFin_l2CondNumber_eq`: reindexing `S_{P4D} = I_{n+m} + U_hᵀ K U_h` onto `Fin (n + m)`,
  positive definiteness, and condition-number invariance.
* `cvtObsGramian_posSemidef`, `minEigenvalue_cvtObsGramian_eq_zero`, `preconditioned_4dvar_cond_eq`,
  `preconditioned_4dvar_cond_fin_eq`: rank deficiency of `U_hᵀ K U_h` and exact formula
  `κ₂(S_{P4D}) = 1 + λ₁(U_hᵀ K U_h)` (`\label{condition number equality}`, Eq. (21)) for `m > 0`.
* `cvtDiagBlock`, `cvtOffDiagBlock`, `cvt_hessian_split`, `maxEigenvalue_cvtDiagBlock`,
  `maxEigenvalue_cvtOffDiagBlock`: block splitting `U_hᵀ K U_h = A₁ + A₂` (Eq. (23)) and extreme
  eigenvalues of `A₁` and `A₂`.
* `preconditioned_4dvar_cond_upper`, `preconditioned_4dvar_cond_upper_sq`,
  `preconditioned_4dvar_cond_lower`, `preconditioned_4dvar_cond_lower_of_rank_lt`: Theorem 5
  (`\label{thm preconditioned main}`, Eq. `(\ref{ineq preconditioned main})`).
* `preconditioned_4dvar_direct_cond_bounds`: Theorem 6.
* `preconditioned_4dvar_cond_at_one`, `switchingWeight`, `preconditionedUpperBound`: bound at
  `β = 1`, switching weight `β* = λ₁(B₀) / (λ₁(B₀) + λ₁(P_f))`, and branch simplification.

## Formalization notes

In Theorem 5 (`\label{thm preconditioned main}`, Eq. `(\ref{ineq preconditioned main})`), the
printed lower bound of `arXiv:2306.11869v1` writes `√((β - β²) λₙ(B₀) λ₁(P_f) λ₁(K²))` with
`λ₁(P_f)`. Applying Theorem 2 (Eq. `(\ref{ineq product})`) twice to `B₀ P_f K²` pairs each `λ₁`
factor with `λₙ` on the remaining factors, yielding the sharp lower bound with `λₙ(P_f)` in
`preconditioned_4dvar_cond_lower`, which simplifies to `preconditioned_4dvar_cond_lower_of_rank_lt`
when `Pf.rank < n`.
-/

public section

namespace Papers.arxiv_2306_11869

open Matrix

section ReindexingAndExactConditionNumber

private theorem maxEigenvalue_congr {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.maxEigenvalue = hB.maxEigenvalue := by subst h; rfl

/-- Canonical equivalence between `Fin n ⊕ Fin m` and `Fin (n + m)`. -/
@[expose] def sumFinEquiv (n m : ℕ) : Fin n ⊕ Fin m ≃ Fin (n + m) := finSumFinEquiv

/-- Unfolding lemma for `sumFinEquiv`. -/
theorem sumFinEquiv_def (n m : ℕ) : sumFinEquiv n m = finSumFinEquiv := rfl

/-- The transformed observation Gramian `U_hᵀ K U_h` reindexed onto `Fin (n + m)`. -/
noncomputable def cvtObsGramianFin {n m : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (Xf : Matrix (Fin n) (Fin m) ℝ) (β : ℝ) (K : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n + m)) (Fin (n + m)) ℝ :=
  ((cvtTransform U Xf β)ᵀ * K * cvtTransform U Xf β).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm

/-- Unfolding lemma for `cvtObsGramianFin`. -/
theorem cvtObsGramianFin_def {n m : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (Xf : Matrix (Fin n) (Fin m) ℝ) (β : ℝ) (K : Matrix (Fin n) (Fin n) ℝ) :
    cvtObsGramianFin U Xf β K = ((cvtTransform U Xf β)ᵀ * K * cvtTransform U Xf β).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm := by rfl

/-- The CVT preconditioned Hessian `S_{P4D} = I_{n+m} + U_hᵀ K U_h` on `Fin (n + m)`. -/
noncomputable def hessianP4DFin {n m : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (Xf : Matrix (Fin n) (Fin m) ℝ) (β : ℝ) (K : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n + m)) (Fin (n + m)) ℝ :=
  (hessianP4D U Xf β K).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- Unfolding lemma for `hessianP4DFin`. -/
theorem hessianP4DFin_def {n m : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (Xf : Matrix (Fin n) (Fin m) ℝ) (β : ℝ) (K : Matrix (Fin n) (Fin n) ℝ) :
    hessianP4DFin U Xf β K =
      (hessianP4D U Xf β K).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by rfl

/-- Decomposition `S_{P4D} = I_{n+m} + cvtObsGramianFin U Xf β K` on `Fin (n + m)`. -/
theorem hessianP4DFin_eq_one_add {n m : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (Xf : Matrix (Fin n) (Fin m) ℝ) (β : ℝ) (K : Matrix (Fin n) (Fin n) ℝ) :
    hessianP4DFin U Xf β K = 1 + cvtObsGramianFin U Xf β K := by
  ext i j; simp [hessianP4DFin_def, hessianP4D_def, cvtObsGramianFin_def, Matrix.one_apply]

/-- The transformed observation Gramian `U_hᵀ K U_h` on `Fin n ⊕ Fin m` is PSD. -/
theorem cvtObsGramian_posSemidef {n m : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (Xf : Matrix (Fin n) (Fin m) ℝ) (β : ℝ) {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef) :
    ((cvtTransform U Xf β)ᵀ * K * cvtTransform U Xf β).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hK.conjTranspose_mul_mul_same (cvtTransform U Xf β)

/-- The reindexed transformed observation Gramian `U_hᵀ K U_h` on `Fin (n + m)` is PSD. -/
theorem cvtObsGramianFin_posSemidef {n m : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (Xf : Matrix (Fin n) (Fin m) ℝ) (β : ℝ) {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef) :
    (cvtObsGramianFin U Xf β K).PosSemidef :=
  (cvtObsGramian_posSemidef U Xf β hK).submatrix finSumFinEquiv.symm

/-- The reindexed CVT preconditioned Hessian `S_{P4D}` on `Fin (n + m)` is positive definite. -/
theorem hessianP4DFin_posDef {n m : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (Xf : Matrix (Fin n) (Fin m) ℝ) (β : ℝ) {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef) :
    (hessianP4DFin U Xf β K).PosDef :=
  (hessianP4D_posDef U Xf β hK).submatrix finSumFinEquiv.symm.injective

/-- Reindexing invariance of `l2CondNumber` between `hessianP4DFin` and `hessianP4D`. -/
theorem hessianP4DFin_l2CondNumber_eq {n m : ℕ} [NeZero m]
    (U : Matrix (Fin n) (Fin n) ℝ) (Xf : Matrix (Fin n) (Fin m) ℝ) (β : ℝ)
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef) :
    (hessianP4DFin U Xf β K).l2CondNumber = (hessianP4D U Xf β K).l2CondNumber := by
  have _ := NeZero.pos m; exact (hessianP4D_posDef U Xf β hK).l2CondNumber_reindex finSumFinEquiv

/-- For `m > 0`, `U_hᵀ K U_h` has rank at most `n < n + m`, so `λ_{n+m}(U_hᵀ K U_h) = 0`. -/
theorem minEigenvalue_cvtObsGramian_eq_zero {n m : ℕ} [NeZero m]
    (U : Matrix (Fin n) (Fin n) ℝ) (Xf : Matrix (Fin n) (Fin m) ℝ) (β : ℝ)
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef) :
    (cvtObsGramian_posSemidef U Xf β hK).isHermitian.minEigenvalue = 0 := by
  refine (cvtObsGramian_posSemidef U Xf β hK).minEigenvalue_eq_zero_of_rank_lt ?_
  have hm : 0 < m := NeZero.pos m
  calc ((cvtTransform U Xf β)ᵀ * K * cvtTransform U Xf β).rank
      ≤ (cvtTransform U Xf β).rank := Matrix.rank_mul_le_right _ _
    _ ≤ Fintype.card (Fin n) := Matrix.rank_le_card_height _
    _ = n := Fintype.card_fin n
    _ < Fintype.card (Fin n ⊕ Fin m) := by simp [hm]

/-- Exact condition number formula (`\label{condition number equality}`, Eq. (21)):
`κ₂(S_{P4D}) = 1 + λ₁(U_hᵀ K U_h)` on `Fin n ⊕ Fin m` for `m > 0` and PSD `K`. -/
theorem preconditioned_4dvar_cond_eq {n m : ℕ} [NeZero m]
    (U : Matrix (Fin n) (Fin n) ℝ) (Xf : Matrix (Fin n) (Fin m) ℝ) (β : ℝ)
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef) :
    (hessianP4D U Xf β K).l2CondNumber =
      1 + (cvtObsGramian_posSemidef U Xf β hK).isHermitian.maxEigenvalue := by
  rw [hessianP4D_def]
  exact (cvtObsGramian_posSemidef U Xf β hK).l2CondNumber_one_add_of_minEigenvalue_eq_zero
    (minEigenvalue_cvtObsGramian_eq_zero U Xf β hK)

/-- Exact condition number formula on `Fin (n + m)`:
`κ₂(hessianP4DFin U Xf β K) = 1 + λ₁(cvtObsGramianFin U Xf β K)` for `m > 0` and PSD `K`. -/
theorem preconditioned_4dvar_cond_fin_eq {n m : ℕ} [NeZero m]
    (U : Matrix (Fin n) (Fin n) ℝ) (Xf : Matrix (Fin n) (Fin m) ℝ) (β : ℝ)
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef) :
    (hessianP4DFin U Xf β K).l2CondNumber =
      1 + (cvtObsGramianFin_posSemidef U Xf β hK).isHermitian.maxEigenvalue := by
  rw [hessianP4DFin_l2CondNumber_eq U Xf β hK, preconditioned_4dvar_cond_eq U Xf β hK]
  exact congrArg (1 + ·)
    ((cvtObsGramian_posSemidef U Xf β hK).isHermitian.maxEigenvalue_reindex finSumFinEquiv).symm

end ReindexingAndExactConditionNumber

section BlockSplitting

/-- Block-diagonal summand `A₁ = diag((1 - β) Uᵀ K U, β X_fᵀ K X_f)` of `U_hᵀ K U_h` (Eq. (23)). -/
def cvtDiagBlock {n m : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (Xf : Matrix (Fin n) (Fin m) ℝ)
    (β : ℝ) (K : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (n + m)) (Fin (n + m)) ℝ :=
  (Matrix.fromBlocks ((1 - β) • (Uᵀ * K * U)) 0 0 (β • (Xfᵀ * K * Xf))).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm

/-- Unfolding lemma for `cvtDiagBlock`. -/
theorem cvtDiagBlock_def {n m : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (Xf : Matrix (Fin n) (Fin m) ℝ) (β : ℝ) (K : Matrix (Fin n) (Fin n) ℝ) :
    cvtDiagBlock U Xf β K = (Matrix.fromBlocks ((1 - β) • (Uᵀ * K * U)) 0 0
      (β • (Xfᵀ * K * Xf))).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by rfl

/-- Block-off-diagonal summand `A₂` of `U_hᵀ K U_h` with off-diagonal blocks
`√(β - β²) Uᵀ K X_f` and `√(β - β²) X_fᵀ K U` (Eq. (23)). -/
noncomputable def cvtOffDiagBlock {n m : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (Xf : Matrix (Fin n) (Fin m) ℝ) (β : ℝ) (K : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n + m)) (Fin (n + m)) ℝ :=
  (Matrix.fromBlocks 0 (Real.sqrt (β - β ^ 2) • (Uᵀ * K * Xf))
    (Real.sqrt (β - β ^ 2) • (Xfᵀ * K * U)) 0).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm

/-- Unfolding lemma for `cvtOffDiagBlock`. -/
theorem cvtOffDiagBlock_def {n m : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (Xf : Matrix (Fin n) (Fin m) ℝ) (β : ℝ) (K : Matrix (Fin n) (Fin n) ℝ) :
    cvtOffDiagBlock U Xf β K = (Matrix.fromBlocks 0 (Real.sqrt (β - β ^ 2) • (Uᵀ * K * Xf))
      (Real.sqrt (β - β ^ 2) • (Xfᵀ * K * U)) 0).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm := by rfl

/-- Block splitting `U_hᵀ K U_h = A₁ + A₂` for `0 ≤ β ≤ 1` (Eq. (23)). -/
theorem cvt_hessian_split {n m : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (Xf : Matrix (Fin n) (Fin m) ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (K : Matrix (Fin n) (Fin n) ℝ) :
    cvtObsGramianFin U Xf β K = cvtDiagBlock U Xf β K + cvtOffDiagBlock U Xf β K := by
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ₁
  have hsqrt12 : Real.sqrt (1 - β) * Real.sqrt β = Real.sqrt (β - β ^ 2) := by
    rw [← Real.sqrt_mul h1β β]; congr 1; ring
  have hprod : (cvtTransform U Xf β)ᵀ * K * cvtTransform U Xf β =
      Matrix.fromBlocks ((1 - β) • (Uᵀ * K * U)) (Real.sqrt (β - β ^ 2) • (Uᵀ * K * Xf))
        (Real.sqrt (β - β ^ 2) • (Xfᵀ * K * U)) (β • (Xfᵀ * K * Xf)) := by
    rw [cvtTransform_def, Matrix.transpose_fromCols, Matrix.mul_assoc, Matrix.mul_fromCols,
      Matrix.fromRows_mul_fromCols]
    congr 1 <;> simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Real.mul_self_sqrt h1β, Real.mul_self_sqrt hβ₀, hsqrt12,
      mul_comm (Real.sqrt β) (Real.sqrt (1 - β)), Matrix.mul_assoc]
  rw [cvtObsGramianFin_def, hprod]; ext i j
  simp only [cvtDiagBlock, cvtOffDiagBlock, Matrix.submatrix_apply, Matrix.add_apply]
  rcases finSumFinEquiv.symm i with i' | i' <;> rcases finSumFinEquiv.symm j with j' | j' <;> simp

private theorem isHermitian_fromBlocks_fin {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} {D : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (hD : D.IsHermitian) (hBC : Bᵀ = C) :
    ((Matrix.fromBlocks A B C D).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm] at hA hD ⊢; ext i j
  simp only [transpose_apply, submatrix_apply]
  rcases finSumFinEquiv.symm i with i' | i' <;> rcases finSumFinEquiv.symm j with j' | j'
  · exact (congrFun (congrFun hA j') i').symm
  · exact (congrFun (congrFun hBC j') i').symm
  · exact congrFun (congrFun hBC i') j'
  · exact (congrFun (congrFun hD j') i').symm

/-- Symmetry of the block-diagonal summand `A₁ = cvtDiagBlock U Xf β K`. -/
theorem cvtDiagBlock_isHermitian {n m : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (Xf : Matrix (Fin n) (Fin m) ℝ) (β : ℝ) {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsHermitian) :
    (cvtDiagBlock U Xf β K).IsHermitian := by
  refine isHermitian_fromBlocks_fin ?_ ?_ Matrix.transpose_zero <;>
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  · exact IsSelfAdjoint.smul (star_trivial (1 - β)) (Matrix.isHermitian_conjTranspose_mul_mul U hK)
  · exact IsSelfAdjoint.smul (star_trivial β) (Matrix.isHermitian_conjTranspose_mul_mul Xf hK)

/-- Symmetry of the block-off-diagonal summand `A₂ = cvtOffDiagBlock U Xf β K`. -/
theorem cvtOffDiagBlock_isHermitian {n m : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (Xf : Matrix (Fin n) (Fin m) ℝ) (β : ℝ) {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsHermitian) :
    (cvtOffDiagBlock U Xf β K).IsHermitian := by
  refine isHermitian_fromBlocks_fin Matrix.isHermitian_zero Matrix.isHermitian_zero ?_
  rw [Matrix.isHermitian_iff_isSymm] at hK
  simp only [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc]; rw [hK]

private theorem vec_eq_elim_symm {n m : ℕ} (w : Fin (n + m) → ℝ) :
    w = Sum.elim (fun i ↦ w (finSumFinEquiv (Sum.inl i)))
      (fun j ↦ w (finSumFinEquiv (Sum.inr j))) ∘ finSumFinEquiv.symm := by
  ext i; conv_lhs => rw [← finSumFinEquiv.apply_symm_apply i]
  simp only [Function.comp_apply]; rcases finSumFinEquiv.symm i with j | j <;> rfl

private theorem dotProduct_elim_symm {n m : ℕ} (u : Fin n → ℝ) (v : Fin m → ℝ) :
    (Sum.elim u v ∘ finSumFinEquiv.symm) ⬝ᵥ (Sum.elim u v ∘ finSumFinEquiv.symm) =
      u ⬝ᵥ u + v ⬝ᵥ v := by
  simp only [dotProduct, Function.comp_apply]
  rw [← Fintype.sum_equiv finSumFinEquiv (fun x ↦ Sum.elim u v x * Sum.elim u v x) _
    (fun _ ↦ by rw [Equiv.symm_apply_apply]), Fintype.sum_sum_type]; simp

private theorem dotProduct_fromBlocks_elim {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (D : Matrix (Fin m) (Fin m) ℝ) (u : Fin n → ℝ) (v : Fin m → ℝ) :
    (Sum.elim u v ∘ finSumFinEquiv.symm) ⬝ᵥ (((Matrix.fromBlocks A B C D).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm) *ᵥ (Sum.elim u v ∘ finSumFinEquiv.symm)) =
      u ⬝ᵥ (A *ᵥ u + B *ᵥ v) + v ⬝ᵥ (C *ᵥ u + D *ᵥ v) := by
  simp only [dotProduct, mulVec, submatrix_apply, Function.comp_apply]
  rw [← Fintype.sum_equiv finSumFinEquiv (fun x ↦ Sum.elim u v x *
    ∑ y, Matrix.fromBlocks A B C D x y * Sum.elim u v y) _ (fun x ↦ by
      rw [Equiv.symm_apply_apply]; exact congrArg (_ * ·) (Fintype.sum_equiv finSumFinEquiv
        (fun y ↦ Matrix.fromBlocks A B C D x y * Sum.elim u v y) _
        (fun _ ↦ by rw [Equiv.symm_apply_apply]))), Fintype.sum_sum_type]
  simp [Fintype.sum_sum_type, mulVec, dotProduct]

private theorem dotProduct_cvtDiagBlock_elim {n m : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (Xf : Matrix (Fin n) (Fin m) ℝ) (β : ℝ) (K : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin n → ℝ) (v : Fin m → ℝ) :
    (Sum.elim u v ∘ finSumFinEquiv.symm) ⬝ᵥ
        (cvtDiagBlock U Xf β K *ᵥ (Sum.elim u v ∘ finSumFinEquiv.symm)) =
      u ⬝ᵥ (((1 - β) • (Uᵀ * K * U)) *ᵥ u) + v ⬝ᵥ ((β • (Xfᵀ * K * Xf)) *ᵥ v) := by
  rw [cvtDiagBlock, dotProduct_fromBlocks_elim]; simp

private theorem dotProduct_cvtOffDiagBlock_elim {n m : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (Xf : Matrix (Fin n) (Fin m) ℝ) (β : ℝ) {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsHermitian)
    (u : Fin n → ℝ) (v : Fin m → ℝ) :
    (Sum.elim u v ∘ finSumFinEquiv.symm) ⬝ᵥ
        (cvtOffDiagBlock U Xf β K *ᵥ (Sum.elim u v ∘ finSumFinEquiv.symm)) =
      2 * Real.sqrt (β - β ^ 2) * (((Uᵀ * K * Xf)ᴴ *ᵥ u) ⬝ᵥ v) := by
  rw [cvtOffDiagBlock, dotProduct_fromBlocks_elim]
  simp only [zero_mulVec, zero_add, add_zero, smul_mulVec, dotProduct_smul, smul_eq_mul]
  let B := Uᵀ * K * Xf
  have hBt : Xfᵀ * K * U = Bᵀ := by
    rw [Matrix.isHermitian_iff_isSymm] at hK
    simp only [B, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]; rw [hK]
  have h1 : u ⬝ᵥ (B *ᵥ v) = (Bᴴ *ᵥ u) ⬝ᵥ v := by
    rw [dotProduct_mulVec]; conv_lhs => rw [← Matrix.transpose_transpose B]
    rw [Matrix.vecMul_transpose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have h2 : v ⬝ᵥ (Bᵀ *ᵥ u) = (Bᴴ *ᵥ u) ⬝ᵥ v := by
    rw [dotProduct_comm, Matrix.conjTranspose_eq_transpose_of_trivial]
  change Real.sqrt (β - β ^ 2) * (u ⬝ᵥ (B *ᵥ v)) +
    Real.sqrt (β - β ^ 2) * (v ⬝ᵥ ((Xfᵀ * K * U) *ᵥ u)) = _
  rw [hBt, h1, h2]; ring

/-- Positive semidefiniteness of `A₁ = cvtDiagBlock U Xf β K` for `0 ≤ β ≤ 1` and `K ≥ 0`. -/
theorem cvtDiagBlock_posSemidef {n m : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (Xf : Matrix (Fin n) (Fin m) ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef) :
    (cvtDiagBlock U Xf β K).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (cvtDiagBlock_isHermitian U Xf β hK.isHermitian) fun w ↦ ?_
  rw [star_trivial, vec_eq_elim_symm w, dotProduct_cvtDiagBlock_elim]
  have h1 : ((1 - β) • (Uᵀ * K * U)).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hK.conjTranspose_mul_mul_same U).smul (sub_nonneg.mpr hβ₁)
  have h2 : (β • (Xfᵀ * K * Xf)).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hK.conjTranspose_mul_mul_same Xf).smul hβ₀
  exact add_nonneg (by simpa using h1.dotProduct_mulVec_nonneg _)
    (by simpa using h2.dotProduct_mulVec_nonneg _)

/-- Largest eigenvalue of `A₁ = cvtDiagBlock U Xf β K` for `0 ≤ β ≤ 1` (Eq. (26)):
`λ₁(A₁) = max ((1 - β) λ₁(Uᵀ K U)) (β λ₁(X_fᵀ K X_f))`. -/
theorem maxEigenvalue_cvtDiagBlock {n m : ℕ} [NeZero n] [NeZero m]
    (U : Matrix (Fin n) (Fin n) ℝ) (Xf : Matrix (Fin n) (Fin m) ℝ)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef) :
    (cvtDiagBlock_isHermitian U Xf β hK.isHermitian).maxEigenvalue =
      max ((1 - β) * (hK.conjTranspose_mul_mul_same U).isHermitian.maxEigenvalue)
        (β * (hK.conjTranspose_mul_mul_same Xf).isHermitian.maxEigenvalue) := by
  have hU_h : (Uᵀ * K * U).IsHermitian := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hK.conjTranspose_mul_mul_same U).isHermitian
  have hXf_h : (Xfᵀ * K * Xf).IsHermitian := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hK.conjTranspose_mul_mul_same Xf).isHermitian
  have hD₁ : ((1 - β) • (Uᵀ * K * U)).IsHermitian := IsSelfAdjoint.smul (star_trivial (1 - β)) hU_h
  have hD₂ : (β • (Xfᵀ * K * Xf)).IsHermitian := IsSelfAdjoint.smul (star_trivial β) hXf_h
  have hmax_eq : max hD₁.maxEigenvalue hD₂.maxEigenvalue =
      max ((1 - β) * (hK.conjTranspose_mul_mul_same U).isHermitian.maxEigenvalue)
        (β * (hK.conjTranspose_mul_mul_same Xf).isHermitian.maxEigenvalue) := by
    rw [maxEigenvalue_smul_of_nonneg hU_h (sub_nonneg.mpr hβ₁) hD₁,
      maxEigenvalue_smul_of_nonneg hXf_h hβ₀ hD₂,
      maxEigenvalue_congr (by simp [Matrix.conjTranspose_eq_transpose_of_trivial])
        hU_h (hK.conjTranspose_mul_mul_same U).isHermitian,
      maxEigenvalue_congr (by simp [Matrix.conjTranspose_eq_transpose_of_trivial])
        hXf_h (hK.conjTranspose_mul_mul_same Xf).isHermitian]
  rw [← hmax_eq]; refine le_antisymm ?_ ?_
  · refine maxEigenvalue_le_of_forall (cvtDiagBlock_isHermitian U Xf β hK.isHermitian) fun w ↦ ?_
    rw [vec_eq_elim_symm w, dotProduct_cvtDiagBlock_elim, dotProduct_elim_symm]
    calc _ ≤ hD₁.maxEigenvalue * _ + hD₂.maxEigenvalue * _ :=
          add_le_add (dotProduct_mulVec_le_maxEigenvalue hD₁ _)
            (dotProduct_mulVec_le_maxEigenvalue hD₂ _)
      _ ≤ max hD₁.maxEigenvalue hD₂.maxEigenvalue * (_ + _) := by
          rw [mul_add]; exact add_le_add
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (dotProduct_self_star_nonneg _))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (dotProduct_self_star_nonneg _))
  · refine max_le ?_ ?_
    · obtain ⟨u, hu1, huD⟩ := exists_unit_vec_maxEigenvalue hD₁
      have hle := dotProduct_mulVec_le_maxEigenvalue
        (cvtDiagBlock_isHermitian U Xf β hK.isHermitian) (Sum.elim u 0 ∘ finSumFinEquiv.symm)
      rw [dotProduct_cvtDiagBlock_elim, dotProduct_elim_symm, hu1, huD] at hle; simpa using hle
    · obtain ⟨v, hv1, hvD⟩ := exists_unit_vec_maxEigenvalue hD₂
      have hle := dotProduct_mulVec_le_maxEigenvalue
        (cvtDiagBlock_isHermitian U Xf β hK.isHermitian) (Sum.elim 0 v ∘ finSumFinEquiv.symm)
      rw [dotProduct_cvtDiagBlock_elim, dotProduct_elim_symm, hv1, hvD] at hle; simpa using hle

private theorem conjTranspose_mulVec_normSq {n m : ℕ}
    (B : Matrix (Fin n) (Fin m) ℝ) (u : Fin n → ℝ) :
    (Bᴴ *ᵥ u) ⬝ᵥ (Bᴴ *ᵥ u) = u ⬝ᵥ ((B * Bᴴ) *ᵥ u) := by
  have h1 : Bᴴ *ᵥ u = u ᵥ* B := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    conv_rhs => rw [← Matrix.transpose_transpose B, Matrix.vecMul_transpose]
  calc
    (Bᴴ *ᵥ u) ⬝ᵥ (Bᴴ *ᵥ u) = (u ᵥ* B) ⬝ᵥ (Bᴴ *ᵥ u) := by rw [h1]
    _ = u ⬝ᵥ ((B * Bᴴ) *ᵥ u) := by rw [← dotProduct_mulVec, mulVec_mulVec]

/-- Largest eigenvalue of `A₂ = cvtOffDiagBlock U Xf β K` for `0 ≤ β ≤ 1` and `m > 0` (Eq. (27)):
`λ₁(A₂) = √((β - β²) λ₁((Uᵀ K X_f) (Uᵀ K X_f)ᵀ))`. -/
theorem maxEigenvalue_cvtOffDiagBlock {n m : ℕ} [NeZero n] [NeZero m]
    (U : Matrix (Fin n) (Fin n) ℝ) (Xf : Matrix (Fin n) (Fin m) ℝ)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef) :
    (cvtOffDiagBlock_isHermitian U Xf β hK.isHermitian).maxEigenvalue =
      Real.sqrt ((β - β ^ 2) *
        (Matrix.posSemidef_self_mul_conjTranspose (Uᵀ * K * Xf)).isHermitian.maxEigenvalue) := by
  have _ := NeZero.pos m; have hβ_quad : 0 ≤ β - β ^ 2 := by nlinarith
  let B := Uᵀ * K * Xf; let hM := (Matrix.posSemidef_self_mul_conjTranspose B).isHermitian
  let μ := hM.maxEigenvalue; let c := Real.sqrt (β - β ^ 2)
  have hμ_nn : 0 ≤ μ := maxEigenvalue_nonneg (Matrix.posSemidef_self_mul_conjTranspose B)
  rw [Real.sqrt_mul hβ_quad]
  change (cvtOffDiagBlock_isHermitian U Xf β hK.isHermitian).maxEigenvalue = c * Real.sqrt μ
  refine le_antisymm ?_ ?_
  · refine maxEigenvalue_le_of_forall (cvtOffDiagBlock_isHermitian U Xf β hK.isHermitian) fun w ↦ ?_
    rw [vec_eq_elim_symm w, dotProduct_cvtOffDiagBlock_elim U Xf β hK.isHermitian,
      dotProduct_elim_symm]
    set u := fun i ↦ w (finSumFinEquiv (Sum.inl i)); set v := fun j ↦ w (finSumFinEquiv (Sum.inr j))
    let x : Fin m → ℝ := Bᴴ *ᵥ u
    have hx_le : x ⬝ᵥ x ≤ μ * (u ⬝ᵥ u) := by
      rw [conjTranspose_mulVec_normSq]; exact dotProduct_mulVec_le_maxEigenvalue hM u
    rcases eq_or_lt_of_le hμ_nn with hμ0 | hμ_pos
    · have hxx0 : x ⬝ᵥ x = 0 :=
        le_antisymm (by rw [← hμ0, zero_mul] at hx_le; exact hx_le) (dotProduct_self_star_nonneg x)
      have hx0 : (Uᵀ * K * Xf)ᴴ *ᵥ u = 0 := dotProduct_self_eq_zero.mp hxx0
      rw [hx0, zero_dotProduct, mul_zero, ← hμ0, Real.sqrt_zero, mul_zero, zero_mul]
    · let s := Real.sqrt μ; have hs_pos : 0 < s := Real.sqrt_pos.mpr hμ_pos
      have hs_sq : s ^ 2 = μ := Real.sq_sqrt hμ_nn
      have hsq_nn : 0 ≤ (x - s • v) ⬝ᵥ (x - s • v) := dotProduct_self_star_nonneg _
      have hexp : (x - s • v) ⬝ᵥ (x - s • v) = x ⬝ᵥ x - 2 * s * (x ⬝ᵥ v) + s ^ 2 * (v ⬝ᵥ v) := by
        simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        rw [dotProduct_comm v x]; ring
      have h2xv : 2 * (x ⬝ᵥ v) ≤ s * (u ⬝ᵥ u + v ⬝ᵥ v) := by
        rw [hexp, hs_sq] at hsq_nn
        have h1 := mul_le_mul_of_nonneg_left hsq_nn (inv_nonneg.mpr hs_pos.le)
        have hid : s⁻¹ * (x ⬝ᵥ x - 2 * s * (x ⬝ᵥ v) + μ * (v ⬝ᵥ v)) =
            s⁻¹ * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ v) + s * (v ⬝ᵥ v) := by
          rw [← hs_sq]; field_simp [hs_pos.ne']
        have h2 : s⁻¹ * (x ⬝ᵥ x) ≤ s * (u ⬝ᵥ u) :=
          (mul_le_mul_of_nonneg_left hx_le (inv_nonneg.mpr hs_pos.le)).trans_eq
            (by rw [← hs_sq]; field_simp [hs_pos.ne'])
        linarith
      linarith [mul_le_mul_of_nonneg_left h2xv (Real.sqrt_nonneg (β - β ^ 2))]
  · obtain ⟨u₀, hu₀1, hu₀M⟩ := exists_unit_vec_maxEigenvalue hM
    rcases eq_or_lt_of_le hμ_nn with hμ0 | hμ_pos
    · rw [← hμ0, Real.sqrt_zero, mul_zero]
      have hle := dotProduct_mulVec_le_maxEigenvalue
        (cvtOffDiagBlock_isHermitian U Xf β hK.isHermitian) (Sum.elim u₀ 0 ∘ finSumFinEquiv.symm)
      rw [dotProduct_cvtOffDiagBlock_elim U Xf β hK.isHermitian, dotProduct_elim_symm, hu₀1] at hle
      simpa using hle
    · let s := Real.sqrt μ; have hs_pos : 0 < s := Real.sqrt_pos.mpr hμ_pos
      have hs_sq : s ^ 2 = μ := Real.sq_sqrt hμ_nn
      have hx₀ : (Bᴴ *ᵥ u₀) ⬝ᵥ (Bᴴ *ᵥ u₀) = μ := by
        rw [conjTranspose_mulVec_normSq]; exact hu₀M
      let v : Fin m → ℝ := s⁻¹ • (Bᴴ *ᵥ u₀)
      have hv_norm : v ⬝ᵥ v = 1 := by
        simp only [v, smul_dotProduct, dotProduct_smul, smul_eq_mul, hx₀]
        rw [← hs_sq]; field_simp [hs_pos.ne']
      have hle := dotProduct_mulVec_le_maxEigenvalue
        (cvtOffDiagBlock_isHermitian U Xf β hK.isHermitian) (Sum.elim u₀ v ∘ finSumFinEquiv.symm)
      rw [dotProduct_cvtOffDiagBlock_elim U Xf β hK.isHermitian, dotProduct_elim_symm,
        hu₀1, hv_norm] at hle
      have hquad : 2 * Real.sqrt (β - β ^ 2) * (((Uᵀ * K * Xf)ᴴ *ᵥ u₀) ⬝ᵥ v) = 2 * (c * s) := by
        simp only [v, dotProduct_smul, smul_eq_mul, B, hx₀]
        change 2 * c * (s⁻¹ * μ) = 2 * (c * s); rw [← hs_sq]; field_simp [hs_pos.ne']
      linarith

end BlockSplitting

section MainConditioningTheorems

private theorem offDiagFactor_eq {n m : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    {Xf : Matrix (Fin n) (Fin m) ℝ} {Pf : Matrix (Fin n) (Fin n) ℝ} (hXf : Xf * Xfᵀ = Pf)
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef) :
    (Uᵀ * K * Xf) * (Uᵀ * K * Xf)ᴴ = Uᴴ * (Kᴴ * Pf * K) * U := by
  have hKt : Kᵀ = K := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hK.isHermitian.eq
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    Matrix.transpose_transpose, hKt, Matrix.mul_assoc, ← hXf]

private theorem maxEigenvalue_offDiagFactor_le {n m : ℕ} [NeZero n]
    {U : Matrix (Fin n) (Fin n) ℝ} {Xf : Matrix (Fin n) (Fin m) ℝ}
    {B₀ Pf : Matrix (Fin n) (Fin n) ℝ} (hB₀ : B₀.PosDef) (hPf : Pf.PosSemidef)
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef) (hU : U * Uᵀ = B₀) (hXf : Xf * Xfᵀ = Pf) :
    (Matrix.posSemidef_self_mul_conjTranspose (Uᵀ * K * Xf)).isHermitian.maxEigenvalue ≤
      hB₀.isHermitian.maxEigenvalue * hPf.isHermitian.maxEigenvalue *
        (hK.pow 2).isHermitian.maxEigenvalue := by
  have hKt : Kᵀ = K := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hK.isHermitian.eq
  have hstep1 : (Matrix.posSemidef_self_mul_conjTranspose (Uᵀ * K * Xf)).isHermitian.maxEigenvalue ≤
      (Matrix.posSemidef_self_mul_conjTranspose (K * U)).isHermitian.maxEigenvalue *
        hPf.isHermitian.maxEigenvalue := by
    rw [maxEigenvalue_congr (by rw [offDiagFactor_eq U hXf hK]; simp [Matrix.mul_assoc]) _
      (hPf.conjTranspose_mul_mul_same (K * U)).isHermitian]
    exact maxEigenvalue_transpose_mul_mul_le hPf (K * U)
  have hstep2 : (Matrix.posSemidef_self_mul_conjTranspose (K * U)).isHermitian.maxEigenvalue ≤
      (hK.pow 2).isHermitian.maxEigenvalue * hB₀.isHermitian.maxEigenvalue := by
    rw [maxEigenvalue_congr (by simp only [Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul, hKt, Matrix.mul_assoc, ← hU]) _
        (hB₀.posSemidef.conjTranspose_mul_mul_same K).isHermitian,
      maxEigenvalue_congr (by rw [hK.isHermitian.eq, sq]) (hK.pow 2).isHermitian
        (Matrix.posSemidef_self_mul_conjTranspose K).isHermitian]
    exact maxEigenvalue_transpose_mul_mul_le hB₀.posSemidef K
  calc _ ≤ (Matrix.posSemidef_self_mul_conjTranspose (K * U)).isHermitian.maxEigenvalue *
          hPf.isHermitian.maxEigenvalue := hstep1
    _ ≤ (hK.pow 2).isHermitian.maxEigenvalue * hB₀.isHermitian.maxEigenvalue *
          hPf.isHermitian.maxEigenvalue :=
            mul_le_mul_of_nonneg_right hstep2 (maxEigenvalue_nonneg hPf)
    _ = _ := by ring

private theorem maxEigenvalue_offDiagFactor_ge {n m : ℕ} [NeZero n]
    {U : Matrix (Fin n) (Fin n) ℝ} {Xf : Matrix (Fin n) (Fin m) ℝ}
    {B₀ Pf : Matrix (Fin n) (Fin n) ℝ} (hB₀ : B₀.PosDef) (hPf : Pf.PosSemidef)
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef) (hU : U * Uᵀ = B₀) (hXf : Xf * Xfᵀ = Pf) :
    hB₀.isHermitian.minEigenvalue * hPf.isHermitian.minEigenvalue *
        (hK.pow 2).isHermitian.maxEigenvalue ≤
      (Matrix.posSemidef_self_mul_conjTranspose (Uᵀ * K * Xf)).isHermitian.maxEigenvalue := by
  obtain ⟨w, hw1, hwK⟩ := exists_unit_vec_maxEigenvalue (hK.pow 2).isHermitian
  have hK_herm : Kᴴ = K := hK.isHermitian.eq
  have hU_eq : U * Uᴴ = B₀ := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hU
  have hstep1 : hB₀.isHermitian.minEigenvalue *
      (hPf.conjTranspose_mul_mul_same K).isHermitian.maxEigenvalue ≤
      (Matrix.posSemidef_self_mul_conjTranspose (Uᵀ * K * Xf)).isHermitian.maxEigenvalue := by
    rw [maxEigenvalue_congr (offDiagFactor_eq U hXf hK) _
        ((hPf.conjTranspose_mul_mul_same K).conjTranspose_mul_mul_same U).isHermitian,
      IsHermitian.minEigenvalue_congr hU_eq.symm hB₀.isHermitian
        (Matrix.posSemidef_self_mul_conjTranspose U).isHermitian]
    exact le_trans (le_max_right _ _)
      (maxEigenvalue_transpose_mul_mul_ge (hPf.conjTranspose_mul_mul_same K) U)
  have hqK : (K *ᵥ w) ⬝ᵥ (K *ᵥ w) = w ⬝ᵥ ((K ^ 2) *ᵥ w) := by
    calc (K *ᵥ w) ⬝ᵥ (K *ᵥ w) = (Kᴴ *ᵥ w) ⬝ᵥ (Kᴴ *ᵥ w) := by rw [hK_herm]
      _ = w ⬝ᵥ ((K * Kᴴ) *ᵥ w) := conjTranspose_mulVec_normSq K w
      _ = w ⬝ᵥ ((K ^ 2) *ᵥ w) := by rw [hK_herm, ← sq]
  have hqPf : w ⬝ᵥ ((Kᴴ * Pf * K) *ᵥ w) = (K *ᵥ w) ⬝ᵥ (Pf *ᵥ (K *ᵥ w)) := by
    simpa [Matrix.toQuadraticForm'_apply, Matrix.conjTranspose_eq_transpose_of_trivial, hK_herm]
      using toQuadraticForm'_transpose_mul_mul Pf K w
  have hstep2 : hPf.isHermitian.minEigenvalue * (hK.pow 2).isHermitian.maxEigenvalue ≤
      (hPf.conjTranspose_mul_mul_same K).isHermitian.maxEigenvalue := by
    have hle := dotProduct_mulVec_le_maxEigenvalue (hPf.conjTranspose_mul_mul_same K).isHermitian w
    rw [hw1, mul_one, hqPf] at hle
    calc hPf.isHermitian.minEigenvalue * (hK.pow 2).isHermitian.maxEigenvalue
        = hPf.isHermitian.minEigenvalue * ((K *ᵥ w) ⬝ᵥ (K *ᵥ w)) := by rw [hqK, hwK]
      _ ≤ (K *ᵥ w) ⬝ᵥ (Pf *ᵥ (K *ᵥ w)) := minEigenvalue_mul_dotProduct_le hPf.isHermitian _
      _ ≤ (hPf.conjTranspose_mul_mul_same K).isHermitian.maxEigenvalue := hle
  calc _ = hB₀.isHermitian.minEigenvalue *
          (hPf.isHermitian.minEigenvalue * (hK.pow 2).isHermitian.maxEigenvalue) := by ring
    _ ≤ hB₀.isHermitian.minEigenvalue *
          (hPf.conjTranspose_mul_mul_same K).isHermitian.maxEigenvalue :=
        mul_le_mul_of_nonneg_left hstep2 (minEigenvalue_nonneg hB₀.posSemidef)
    _ ≤ _ := hstep1

/-- Theorem 5 upper bound (`\label{thm preconditioned main}`,
Eq. `(\ref{ineq preconditioned main})`):
`κ₂(S_{P4D}) ≤ 1 + √((β - β²) λ₁(B₀) λ₁(P_f) λ₁(K²)) + max((1 - β) λ₁(B₀) λ₁(K), β λ₁(P_f) λ₁(K))`.
-/
theorem preconditioned_4dvar_cond_upper {n m : ℕ} [NeZero n] [NeZero m]
    {B₀ Pf K : Matrix (Fin n) (Fin n) ℝ} (hB₀ : B₀.PosDef) (hPf : Pf.PosSemidef)
    (hK : K.PosSemidef) {U : Matrix (Fin n) (Fin n) ℝ} {Xf : Matrix (Fin n) (Fin m) ℝ}
    (hU : U * Uᵀ = B₀) (hXf : Xf * Xfᵀ = Pf) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    (hessianP4D U Xf β K).l2CondNumber ≤
      1 + Real.sqrt ((β - β ^ 2) * hB₀.isHermitian.maxEigenvalue *
          hPf.isHermitian.maxEigenvalue * (hK.pow 2).isHermitian.maxEigenvalue) +
        max ((1 - β) * hB₀.isHermitian.maxEigenvalue * hK.isHermitian.maxEigenvalue)
          (β * hPf.isHermitian.maxEigenvalue * hK.isHermitian.maxEigenvalue) := by
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ₁
  have hA1 := cvtDiagBlock_isHermitian U Xf β hK.isHermitian
  have hA2 := cvtOffDiagBlock_isHermitian U Xf β hK.isHermitian
  have hweyl : (cvtObsGramianFin_posSemidef U Xf β hK).isHermitian.maxEigenvalue ≤
      hA1.maxEigenvalue + hA2.maxEigenvalue := by
    rw [maxEigenvalue_congr (cvt_hessian_split U Xf hβ₀ hβ₁ K) _ (hA1.add hA2)]
    exact weyl_maxEigenvalue_le hA1 hA2
  have hU_eq : U * Uᴴ = B₀ := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hU
  have hXf_eq : Xf * Xfᴴ = Pf := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hXf
  have hdiag_le : hA1.maxEigenvalue ≤
      max ((1 - β) * hB₀.isHermitian.maxEigenvalue * hK.isHermitian.maxEigenvalue)
        (β * hPf.isHermitian.maxEigenvalue * hK.isHermitian.maxEigenvalue) := by
    rw [maxEigenvalue_cvtDiagBlock U Xf hβ₀ hβ₁ hK]; refine max_le (le_max_of_le_left ?_)
      (le_max_of_le_right ?_)
    · have hU_le := maxEigenvalue_transpose_mul_mul_le hK U
      rw [← maxEigenvalue_congr hU_eq.symm hB₀.isHermitian _] at hU_le
      nlinarith [mul_le_mul_of_nonneg_left hU_le h1β]
    · have hXf_le := maxEigenvalue_transpose_mul_mul_le hK Xf
      rw [← maxEigenvalue_congr hXf_eq.symm hPf.isHermitian _] at hXf_le
      nlinarith [mul_le_mul_of_nonneg_left hXf_le hβ₀]
  have hoff_le : hA2.maxEigenvalue ≤ Real.sqrt ((β - β ^ 2) * hB₀.isHermitian.maxEigenvalue *
      hPf.isHermitian.maxEigenvalue * (hK.pow 2).isHermitian.maxEigenvalue) := by
    rw [maxEigenvalue_cvtOffDiagBlock U Xf hβ₀ hβ₁ hK]; refine Real.sqrt_le_sqrt ?_
    have hβ_quad : 0 ≤ β - β ^ 2 := by nlinarith
    exact (mul_le_mul_of_nonneg_left (maxEigenvalue_offDiagFactor_le hB₀ hPf hK hU hXf)
      hβ_quad).trans_eq (by ring)
  rw [← hessianP4DFin_l2CondNumber_eq U Xf β hK, preconditioned_4dvar_cond_fin_eq U Xf β hK]
  linarith

/-- Theorem 5 upper bound with `λ₁(K²) = λ₁(K)²`. -/
theorem preconditioned_4dvar_cond_upper_sq {n m : ℕ} [NeZero n] [NeZero m]
    {B₀ Pf K : Matrix (Fin n) (Fin n) ℝ} (hB₀ : B₀.PosDef) (hPf : Pf.PosSemidef)
    (hK : K.PosSemidef) {U : Matrix (Fin n) (Fin n) ℝ} {Xf : Matrix (Fin n) (Fin m) ℝ}
    (hU : U * Uᵀ = B₀) (hXf : Xf * Xfᵀ = Pf) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    (hessianP4D U Xf β K).l2CondNumber ≤
      1 + Real.sqrt ((β - β ^ 2) * hB₀.isHermitian.maxEigenvalue *
          hPf.isHermitian.maxEigenvalue * hK.isHermitian.maxEigenvalue ^ 2) +
        max ((1 - β) * hB₀.isHermitian.maxEigenvalue * hK.isHermitian.maxEigenvalue)
          (β * hPf.isHermitian.maxEigenvalue * hK.isHermitian.maxEigenvalue) := by
  simpa only [hK.maxEigenvalue_pow_two] using
    preconditioned_4dvar_cond_upper hB₀ hPf hK hU hXf hβ₀ hβ₁

private theorem rayleigh_cvtObsGramianFin_le {n m : ℕ} [NeZero n]
    (U : Matrix (Fin n) (Fin n) ℝ) (Xf : Matrix (Fin n) (Fin m) ℝ)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef) (u : Fin n → ℝ) (v : Fin m → ℝ) :
    u ⬝ᵥ (((1 - β) • (Uᵀ * K * U)) *ᵥ u) + v ⬝ᵥ ((β • (Xfᵀ * K * Xf)) *ᵥ v) +
      2 * Real.sqrt (β - β ^ 2) * (((Uᵀ * K * Xf)ᴴ *ᵥ u) ⬝ᵥ v) ≤
    (cvtObsGramianFin_posSemidef U Xf β hK).isHermitian.maxEigenvalue * (u ⬝ᵥ u + v ⬝ᵥ v) := by
  let w : Fin (n + m) → ℝ := Sum.elim u v ∘ finSumFinEquiv.symm
  have hquad : w ⬝ᵥ (cvtObsGramianFin U Xf β K *ᵥ w) =
      w ⬝ᵥ (cvtDiagBlock U Xf β K *ᵥ w) + w ⬝ᵥ (cvtOffDiagBlock U Xf β K *ᵥ w) := by
    rw [cvt_hessian_split U Xf hβ₀ hβ₁ K, add_mulVec, dotProduct_add]
  have hle := dotProduct_mulVec_le_maxEigenvalue
    (cvtObsGramianFin_posSemidef U Xf β hK).isHermitian w
  rwa [hquad, dotProduct_cvtDiagBlock_elim,
    dotProduct_cvtOffDiagBlock_elim U Xf β hK.isHermitian, dotProduct_elim_symm] at hle

/-- Theorem 5 sharp lower bound:
`1 + max((1 - β) λ₁(K) λₙ(B₀), √((β - β²) λₙ(B₀) λₙ(P_f) λ₁(K²))) ≤ κ₂(S_{P4D})`. -/
theorem preconditioned_4dvar_cond_lower {n m : ℕ} [NeZero n] [NeZero m]
    {B₀ Pf K : Matrix (Fin n) (Fin n) ℝ} (hB₀ : B₀.PosDef) (hPf : Pf.PosSemidef)
    (hK : K.PosSemidef) {U : Matrix (Fin n) (Fin n) ℝ} {Xf : Matrix (Fin n) (Fin m) ℝ}
    (hU : U * Uᵀ = B₀) (hXf : Xf * Xfᵀ = Pf) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    1 + max ((1 - β) * hK.isHermitian.maxEigenvalue * hB₀.isHermitian.minEigenvalue)
        (Real.sqrt ((β - β ^ 2) * hB₀.isHermitian.minEigenvalue *
          hPf.isHermitian.minEigenvalue * (hK.pow 2).isHermitian.maxEigenvalue)) ≤
      (hessianP4D U Xf β K).l2CondNumber := by
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ₁
  have hA1 := cvtDiagBlock_isHermitian U Xf β hK.isHermitian
  have hA2 := cvtOffDiagBlock_isHermitian U Xf β hK.isHermitian
  have hU_eq : U * Uᴴ = B₀ := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hU
  have hA1_le_sum : hA1.maxEigenvalue ≤
      (cvtObsGramianFin_posSemidef U Xf β hK).isHermitian.maxEigenvalue := by
    rw [maxEigenvalue_cvtDiagBlock U Xf hβ₀ hβ₁ hK]; refine max_le ?_ ?_
    · obtain ⟨u, hu1, huU⟩ := exists_unit_vec_maxEigenvalue
        (hK.conjTranspose_mul_mul_same U).isHermitian
      have h := rayleigh_cvtObsGramianFin_le U Xf hβ₀ hβ₁ hK u 0
      have huU' : u ⬝ᵥ ((Uᵀ * K * U) *ᵥ u) =
          (hK.conjTranspose_mul_mul_same U).isHermitian.maxEigenvalue := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using huU
      simp only [smul_mulVec, dotProduct_smul, smul_eq_mul, huU', hu1, mulVec_zero, dotProduct_zero,
        mul_zero, add_zero] at h; simpa using h
    · obtain ⟨v, hv1, hvXf⟩ := exists_unit_vec_maxEigenvalue
        (hK.conjTranspose_mul_mul_same Xf).isHermitian
      have h := rayleigh_cvtObsGramianFin_le U Xf hβ₀ hβ₁ hK 0 v
      have hvXf' : v ⬝ᵥ ((Xfᵀ * K * Xf) *ᵥ v) =
          (hK.conjTranspose_mul_mul_same Xf).isHermitian.maxEigenvalue := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hvXf
      simp only [smul_mulVec, dotProduct_smul, smul_eq_mul, hvXf', hv1, mulVec_zero,
        dotProduct_zero, zero_dotProduct, mul_zero, zero_add, add_zero] at h; simpa using h
  have hA2_le_sum : hA2.maxEigenvalue ≤
      (cvtObsGramianFin_posSemidef U Xf β hK).isHermitian.maxEigenvalue := by
    have hweyl := weyl_le_maxEigenvalue hA1 hA2
    rw [← maxEigenvalue_congr (cvt_hessian_split U Xf hβ₀ hβ₁ K)
      (cvtObsGramianFin_posSemidef U Xf β hK).isHermitian (hA1.add hA2)] at hweyl
    have hmin_nn := minEigenvalue_nonneg (cvtDiagBlock_posSemidef U Xf hβ₀ hβ₁ hK)
    linarith [le_max_right (hA1.maxEigenvalue + hA2.minEigenvalue)
      (hA1.minEigenvalue + hA2.maxEigenvalue)]
  have hdiag_ge : (1 - β) * hK.isHermitian.maxEigenvalue * hB₀.isHermitian.minEigenvalue ≤
      hA1.maxEigenvalue := by
    rw [maxEigenvalue_cvtDiagBlock U Xf hβ₀ hβ₁ hK]; refine le_max_of_le_left ?_
    have hU_ge := le_trans (le_max_right _ _) (maxEigenvalue_transpose_mul_mul_ge hK U)
    rw [← IsHermitian.minEigenvalue_congr hU_eq.symm hB₀.isHermitian _] at hU_ge
    nlinarith [mul_le_mul_of_nonneg_left hU_ge h1β]
  have hoff_ge : Real.sqrt ((β - β ^ 2) * hB₀.isHermitian.minEigenvalue *
      hPf.isHermitian.minEigenvalue * (hK.pow 2).isHermitian.maxEigenvalue) ≤
        hA2.maxEigenvalue := by
    rw [maxEigenvalue_cvtOffDiagBlock U Xf hβ₀ hβ₁ hK]; refine Real.sqrt_le_sqrt ?_
    have hβ_quad : 0 ≤ β - β ^ 2 := by nlinarith
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left
      (maxEigenvalue_offDiagFactor_ge hB₀ hPf hK hU hXf) hβ_quad)
  rw [← hessianP4DFin_l2CondNumber_eq U Xf β hK, preconditioned_4dvar_cond_fin_eq U Xf β hK]
  linarith [max_le (le_trans hdiag_ge hA1_le_sum) (le_trans hoff_ge hA2_le_sum)]

/-- Simplified Theorem 5 lower bound when `P_f` is rank deficient (`Pf.rank < n`, so
`λₙ(P_f) = 0`): `1 + (1 - β) λ₁(K) λₙ(B₀) ≤ κ₂(S_{P4D})`. -/
theorem preconditioned_4dvar_cond_lower_of_rank_lt {n m : ℕ} [NeZero n] [NeZero m]
    {B₀ Pf K : Matrix (Fin n) (Fin n) ℝ} (hB₀ : B₀.PosDef) (hPf : Pf.PosSemidef)
    (hK : K.PosSemidef) (hPf_rank : Pf.rank < n)
    {U : Matrix (Fin n) (Fin n) ℝ} {Xf : Matrix (Fin n) (Fin m) ℝ}
    (hU : U * Uᵀ = B₀) (hXf : Xf * Xfᵀ = Pf) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    1 + (1 - β) * hK.isHermitian.maxEigenvalue * hB₀.isHermitian.minEigenvalue ≤
      (hessianP4D U Xf β K).l2CondNumber := by
  have hmin_zero : hPf.isHermitian.minEigenvalue = 0 :=
    hPf.minEigenvalue_eq_zero_of_rank_lt (by simpa using hPf_rank)
  have hnonneg : 0 ≤ (1 - β) * hK.isHermitian.maxEigenvalue * hB₀.isHermitian.minEigenvalue :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hβ₁) (maxEigenvalue_nonneg hK)) hB₀.minEigenvalue_pos.le
  simpa only [hmin_zero, mul_zero, zero_mul, Real.sqrt_zero, max_eq_left hnonneg] using
    preconditioned_4dvar_cond_lower hB₀ hPf hK hU hXf hβ₀ hβ₁

/-- Theorem 6:
`1 ≤ κ₂(S_{P4D}) ≤ 1 + ((1 - β) λ₁(B₀) + β λ₁(P_f)) λ₁(K)`. -/
theorem preconditioned_4dvar_direct_cond_bounds {n m : ℕ} [NeZero n] [NeZero m]
    {B₀ Pf K : Matrix (Fin n) (Fin n) ℝ} (hB₀ : B₀.PosDef) (hPf : Pf.PosSemidef)
    (hK : K.PosSemidef) {U : Matrix (Fin n) (Fin n) ℝ} {Xf : Matrix (Fin n) (Fin m) ℝ}
    (hU : U * Uᵀ = B₀) (hXf : Xf * Xfᵀ = Pf) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    1 ≤ (hessianP4D U Xf β K).l2CondNumber ∧
      (hessianP4D U Xf β K).l2CondNumber ≤
        1 + ((1 - β) * hB₀.isHermitian.maxEigenvalue + β * hPf.isHermitian.maxEigenvalue) *
          hK.isHermitian.maxEigenvalue := by
  refine ⟨one_le_condNumber (hessianP4D_posDef U Xf β hK), ?_⟩
  have hUh_prod : cvtTransform U Xf β * (cvtTransform U Xf β)ᴴ = hybridCov B₀ Pf β := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact cvtTransform_mul_transpose hU hXf hβ₀ hβ₁
  have hgram : (cvtTransform U Xf β)ᵀ * K * cvtTransform U Xf β =
      (cvtTransform U Xf β)ᴴ * K * cvtTransform U Xf β := by
    simp [Matrix.conjTranspose_eq_transpose_of_trivial]
  have hstep1 : (cvtObsGramian_posSemidef U Xf β hK).isHermitian.maxEigenvalue ≤
      (hybridCov_isHermitian hB₀.isHermitian hPf.isHermitian β).maxEigenvalue *
        hK.isHermitian.maxEigenvalue := by
    rw [maxEigenvalue_congr hgram (cvtObsGramian_posSemidef U Xf β hK).isHermitian
        (hK.conjTranspose_mul_mul_same (cvtTransform U Xf β)).isHermitian,
      maxEigenvalue_congr hUh_prod.symm (hybridCov_isHermitian hB₀.isHermitian hPf.isHermitian β)
        (Matrix.posSemidef_self_mul_conjTranspose (cvtTransform U Xf β)).isHermitian]
    exact maxEigenvalue_transpose_mul_mul_le hK (cvtTransform U Xf β)
  have hB_le : (hybridCov_isHermitian hB₀.isHermitian hPf.isHermitian β).maxEigenvalue ≤
      (1 - β) * hB₀.isHermitian.maxEigenvalue + β * hPf.isHermitian.maxEigenvalue := by
    have h1 : ((1 - β) • B₀).IsHermitian :=
      IsSelfAdjoint.smul (star_trivial (1 - β)) hB₀.isHermitian
    have h2 : (β • Pf).IsHermitian := IsSelfAdjoint.smul (star_trivial β) hPf.isHermitian
    calc (hybridCov_isHermitian hB₀.isHermitian hPf.isHermitian β).maxEigenvalue
        ≤ h1.maxEigenvalue + h2.maxEigenvalue := weyl_maxEigenvalue_le h1 h2
      _ = (1 - β) * hB₀.isHermitian.maxEigenvalue + β * hPf.isHermitian.maxEigenvalue := by
          rw [maxEigenvalue_smul_of_nonneg hB₀.isHermitian (sub_nonneg.mpr hβ₁) h1,
            maxEigenvalue_smul_of_nonneg hPf.isHermitian hβ₀ h2]
  rw [preconditioned_4dvar_cond_eq U Xf β hK]
  linarith [mul_le_mul_of_nonneg_right hB_le (maxEigenvalue_nonneg hK)]

end MainConditioningTheorems

section AnalyticalCorollaries

/-- At `β = 1`, CVT preconditioning yields `κ₂(S_{P4D}) ≤ 1 + λ₁(P_f) λ₁(K)` (Sections 3.3 & 5).
-/
theorem preconditioned_4dvar_cond_at_one {n m : ℕ} [NeZero n] [NeZero m]
    {B₀ Pf K : Matrix (Fin n) (Fin n) ℝ} (hB₀ : B₀.PosDef) (hPf : Pf.PosSemidef)
    (hK : K.PosSemidef) {U : Matrix (Fin n) (Fin n) ℝ} {Xf : Matrix (Fin n) (Fin m) ℝ}
    (hU : U * Uᵀ = B₀) (hXf : Xf * Xfᵀ = Pf) :
    (hessianP4D U Xf 1 K).l2CondNumber ≤
      1 + hPf.isHermitian.maxEigenvalue * hK.isHermitian.maxEigenvalue := by
  simpa using (preconditioned_4dvar_direct_cond_bounds hB₀ hPf hK hU hXf zero_le_one le_rfl).2

/-- Switching weight `β* = λ₁(B₀) / (λ₁(B₀) + λ₁(P_f))` balancing `(1 - β) λ₁(B₀)` and
`β λ₁(P_f)` in Theorem 5 (Sections 3.3 and 5). -/
noncomputable def switchingWeight (lamB₀ lamPf : ℝ) : ℝ := lamB₀ / (lamB₀ + lamPf)

/-- Unfolding lemma for `switchingWeight`. -/
theorem switchingWeight_def (lamB₀ lamPf : ℝ) :
    switchingWeight lamB₀ lamPf = lamB₀ / (lamB₀ + lamPf) := by rfl

/-- Positivity of `β*` when `λ₁(B₀) > 0` and `λ₁(P_f) ≥ 0`. -/
theorem switchingWeight_pos {lamB₀ lamPf : ℝ} (hB₀ : 0 < lamB₀) (hPf : 0 ≤ lamPf) :
    0 < switchingWeight lamB₀ lamPf := div_pos hB₀ (add_pos_of_pos_of_nonneg hB₀ hPf)

/-- Strict upper bound `β* < 1` when `λ₁(B₀) ≥ 0` and `λ₁(P_f) > 0`. -/
theorem switchingWeight_lt_one {lamB₀ lamPf : ℝ} (hB₀ : 0 ≤ lamB₀) (hPf : 0 < lamPf) :
    switchingWeight lamB₀ lamPf < 1 :=
  (div_lt_one (add_pos_of_nonneg_of_pos hB₀ hPf)).mpr (lt_add_of_pos_right lamB₀ hPf)

/-- Dominance characterization: `(1 - β) λ₁(B₀) ≥ β λ₁(P_f)` iff `β ≤ β*`. -/
theorem switchingWeight_iff {lamB₀ lamPf : ℝ} (hsum : 0 < lamB₀ + lamPf) (β : ℝ) :
    (1 - β) * lamB₀ ≥ β * lamPf ↔ β ≤ switchingWeight lamB₀ lamPf := by
  rw [switchingWeight, le_div_iff₀ hsum]; constructor <;> intro h <;> linarith

/-- Monotonicity of `β*` with respect to `λ₁(B₀)`. -/
theorem switchingWeight_mono_left {lamB₀₁ lamB₀₂ lamPf : ℝ}
    (hB₀₁ : 0 < lamB₀₁) (hPf : 0 ≤ lamPf) (hle : lamB₀₁ ≤ lamB₀₂) :
    switchingWeight lamB₀₁ lamPf ≤ switchingWeight lamB₀₂ lamPf := by
  have h1 : 0 < lamB₀₁ + lamPf := add_pos_of_pos_of_nonneg hB₀₁ hPf
  have h2 : 0 < lamB₀₂ + lamPf := by linarith
  rw [switchingWeight, switchingWeight, div_le_div_iff₀ h1 h2]; nlinarith

/-- Antitonicity of `β*` with respect to `λ₁(P_f)`. -/
theorem switchingWeight_anti_right {lamB₀ lamPf₁ lamPf₂ : ℝ}
    (hB₀ : 0 ≤ lamB₀) (hsum : 0 < lamB₀ + lamPf₁) (hle : lamPf₁ ≤ lamPf₂) :
    switchingWeight lamB₀ lamPf₂ ≤ switchingWeight lamB₀ lamPf₁ :=
  div_le_div_of_nonneg_left hB₀ hsum (by linarith)

/-- Analytical upper bound from Theorem 5 (`preconditioned_4dvar_cond_upper_sq`) expressed as a
function of `lamB₀ = λ₁(B₀)`, `lamPf = λ₁(P_f)`, `lamK = λ₁(K)`, and weight `β`. -/
noncomputable def preconditionedUpperBound (lamB₀ lamPf lamK β : ℝ) : ℝ :=
  1 + Real.sqrt ((β - β ^ 2) * lamB₀ * lamPf * lamK ^ 2) +
    max ((1 - β) * lamB₀ * lamK) (β * lamPf * lamK)

/-- Unfolding lemma for `preconditionedUpperBound`. -/
theorem preconditionedUpperBound_def (lamB₀ lamPf lamK β : ℝ) :
    preconditionedUpperBound lamB₀ lamPf lamK β =
      1 + Real.sqrt ((β - β ^ 2) * lamB₀ * lamPf * lamK ^ 2) +
        max ((1 - β) * lamB₀ * lamK) (β * lamPf * lamK) := by rfl

/-- On `β ≤ β*`, `preconditionedUpperBound` reduces to the static background branch (Section 5).
-/
theorem preconditionedUpperBound_eq_left_of_le {lamB₀ lamPf lamK β : ℝ}
    (hsum : 0 < lamB₀ + lamPf) (hK : 0 ≤ lamK) (hβ : β ≤ switchingWeight lamB₀ lamPf) :
    preconditionedUpperBound lamB₀ lamPf lamK β =
      1 + Real.sqrt ((β - β ^ 2) * lamB₀ * lamPf * lamK ^ 2) + (1 - β) * lamB₀ * lamK := by
  have hdom : β * lamPf ≤ (1 - β) * lamB₀ := (switchingWeight_iff hsum β).mpr hβ
  rw [preconditionedUpperBound_def, max_eq_left (mul_le_mul_of_nonneg_right hdom hK)]

/-- On `β* ≤ β`, `preconditionedUpperBound` reduces to the ensemble covariance branch (Section 5).
-/
theorem preconditionedUpperBound_eq_right_of_ge {lamB₀ lamPf lamK β : ℝ}
    (hsum : 0 < lamB₀ + lamPf) (hK : 0 ≤ lamK) (hβ : switchingWeight lamB₀ lamPf ≤ β) :
    preconditionedUpperBound lamB₀ lamPf lamK β =
      1 + Real.sqrt ((β - β ^ 2) * lamB₀ * lamPf * lamK ^ 2) + β * lamPf * lamK := by
  have hdom : (1 - β) * lamB₀ ≤ β * lamPf := by
    rw [switchingWeight, div_le_iff₀ hsum] at hβ; linarith
  rw [preconditionedUpperBound_def, max_eq_right (mul_le_mul_of_nonneg_right hdom hK)]

end AnalyticalCorollaries

end Papers.arxiv_2306_11869
