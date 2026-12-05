module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik Christensen, "Bilinear forms, Schur
   multipliers, complete boundedness and duality", arXiv:2301.05005,
   https://arxiv.org/abs/2301.05005, DOI: https://doi.org/10.7146/math.scand.a-140205. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05005.Operators
public import Papers.arxiv_2301_05005.RankReduction

import PaperLib.Analysis.Matrix.GrothendieckFactorization

/-!
# Complete Boundedness and Optimal Exact-Rank Factorization of Schur Multipliers

This module formalizes the Schur-multiplier norm and factorization results from Section 2 of
Erik Christensen, *Bilinear forms, Schur multipliers, complete boundedness and duality*
(`arXiv:2301.05005`, `main.tex`), proved constructively under
standard Lean axioms:

1. **Square-padding infrastructure**: invariance of `maxColEuclideanNorm`,
   `maxRowEuclideanNorm`, `Matrix.l2OpNorm`, `Matrix.schurMultiplierNorm`, and conjugate-transpose
   factorization `(padMatrix hk hm L)ᴴ * padMatrix hk hn R = padMatrix hm hn (Lᴴ * R)` under
   `OperatorSpace.padMatrix`.
2. **Smith's theorem for Schur multipliers**: every Schur multiplier map `schurS X` is completely
   bounded with `(schurS X).cbNorm = ‖schurS X‖ = X.schurMultiplierNorm`, proved via an isometric
   identification of `OpMatrix ℂ N N (ℂ^n →L[ℂ] ℂ^m)` with `(Fin N × Fin m) × (Fin N × Fin n)`
   scalar matrices and `Matrix.schurMultiplierNorm_submatrix_le`.
3. **Christensen's column-norm bound**: `(Lᴴ * R).schurMultiplierNorm ≤ ‖L‖_c ‖R‖_c`, proved via
   the Stinespring compression `stinespring_schurS_identity` and tensor-factor bounds.
4. **Exact-rank norm-optimal factorization**: every `X : Matrix (Fin m) (Fin n) ℂ` admits exact-rank
   factors `L : Matrix (Fin X.rank) (Fin m) ℂ` and `R : Matrix (Fin X.rank) (Fin n) ℂ` of rank
   `X.rank` satisfying `Lᴴ * R = X` and `‖L‖_c ‖R‖_c = (schurS X).cbNorm = ‖schurS X‖`, together
   with the norm-optimal Stinespring representation on `ℂ^{max m n}` and the unit-ball
   factorization equivalence on inner dimension `min m n`.

## Main declarations

- `Papers.arxiv_2301_05005.maxColEuclideanNorm_padMatrix`
- `Papers.arxiv_2301_05005.maxRowEuclideanNorm_padMatrix`
- `Papers.arxiv_2301_05005.l2OpNorm_padMatrix`
- `Papers.arxiv_2301_05005.schurMultiplierNorm_padMatrix`
- `Papers.arxiv_2301_05005.padMatrix_conjTranspose_mul`
- `Papers.arxiv_2301_05005.isCompletelyBounded_schurS`
- `Papers.arxiv_2301_05005.cbNorm_schurS_eq_norm_schurS`
- `Papers.arxiv_2301_05005.cbNorm_schurS_eq`
- `Papers.arxiv_2301_05005.stinespring_schurS_conjTranspose_mul`
- `Papers.arxiv_2301_05005.schurMultiplierNorm_conjTranspose_mul_le`
- `Papers.arxiv_2301_05005.norm_schurS_conjTranspose_mul_le`
- `Papers.arxiv_2301_05005.cbNorm_schurS_conjTranspose_mul_le`
- `Papers.arxiv_2301_05005.exists_exact_rank_schur_factorization`
- `Papers.arxiv_2301_05005.exists_exact_rank_schur_factorization_stinespring`
- `Papers.arxiv_2301_05005.schurMultiplierNorm_le_one_iff_exists_conjTranspose_mul`
- `Papers.arxiv_2301_05005.cbNorm_schurS_le_one_iff_exists_conjTranspose_mul`
- `Papers.arxiv_2301_05005.livshitsCorner_schur_factorization_check`
- `Papers.arxiv_2301_05005.hadamardTwo_schur_factorization_check`

## Source correspondence

- `main.tex`:
  - Section 2 (`M_{(m,n)}(\mathbb{C}) \hookrightarrow M_k(\mathbb{C})` padding):
    `maxColEuclideanNorm_padMatrix`, `maxRowEuclideanNorm_padMatrix`, `l2OpNorm_padMatrix`,
    `schurMultiplierNorm_padMatrix`, `padMatrix_conjTranspose_mul`.
  - Section 2 (Smith's norm = cb-norm theorem for Schur multipliers):
    `isCompletelyBounded_schurS`, `cbNorm_schurS_eq_norm_schurS`, `cbNorm_schurS_eq`.
  - Proposition : `schurMultiplierNorm_conjTranspose_mul_le`,
    `norm_schurS_conjTranspose_mul_le`, `cbNorm_schurS_conjTranspose_mul_le`.
  - Theorem : `exists_exact_rank_schur_factorization`,
    `exists_exact_rank_schur_factorization_stinespring`.
  - Proposition  (unit-ball Schur multiplier factorization):
    `schurMultiplierNorm_le_one_iff_exists_conjTranspose_mul`,
    `cbNorm_schurS_le_one_iff_exists_conjTranspose_mul`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2301_05005

noncomputable section

/-! ### Square-Padding Infrastructure via `OperatorSpace.padMatrix` -/

section PadMatrix

private lemma padMatrix_transpose {α : Type*} [AddCommMonoid α] {m m' n n' : ℕ}
    (hm : m ≤ m') (hn : n ≤ n') (X : Matrix (Fin m) (Fin n) α) :
    (OperatorSpace.padMatrix hm hn X)ᵀ = OperatorSpace.padMatrix hn hm Xᵀ := by
  ext j' i'
  simp only [Matrix.transpose_apply, OperatorSpace.padMatrix_apply]
  by_cases hi : i'.1 < m <;> by_cases hj : j'.1 < n <;> simp [hi, hj]

private lemma padMatrix_conjTranspose {α : Type*} [AddCommMonoid α] [StarAddMonoid α]
    {m m' n n' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (X : Matrix (Fin m) (Fin n) α) :
    (OperatorSpace.padMatrix hm hn X)ᴴ = OperatorSpace.padMatrix hn hm Xᴴ := by
  ext j' i'
  simp only [Matrix.conjTranspose_apply, OperatorSpace.padMatrix_apply]
  by_cases hi : i'.1 < m <;> by_cases hj : j'.1 < n <;> simp [hi, hj]

private lemma padMatrix_mul {α : Type*} [NonUnitalNonAssocSemiring α]
    {l l' m m' n n' : ℕ} (hl : l ≤ l') (hm : m ≤ m') (hn : n ≤ n')
    (A : Matrix (Fin l) (Fin m) α) (B : Matrix (Fin m) (Fin n) α) :
    OperatorSpace.padMatrix hl hm A * OperatorSpace.padMatrix hm hn B =
      OperatorSpace.padMatrix hl hn (A * B) := by
  ext i' j'
  simp only [Matrix.mul_apply, OperatorSpace.padMatrix_apply]
  by_cases hi : i'.1 < l
  · by_cases hj : j'.1 < n
    · simp only [hi, hj, ↓reduceDIte]
      have hsplit :
          (∑ t' : Fin m',
            (if ht : t'.1 < m then A ⟨i'.1, hi⟩ ⟨t'.1, ht⟩ else 0) *
              (if ht : t'.1 < m then B ⟨t'.1, ht⟩ ⟨j'.1, hj⟩ else 0)) =
            ∑ t' : Fin m',
              if ht : t'.1 < m then A ⟨i'.1, hi⟩ ⟨t'.1, ht⟩ * B ⟨t'.1, ht⟩ ⟨j'.1, hj⟩ else 0 := by
        refine Finset.sum_congr rfl fun t' _ ↦ ?_
        split_ifs <;> simp
      rw [hsplit]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hm))) ?_,
        Finset.sum_map]
      · refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp
      · intro t' _ ht'
        have hnot : ¬ t'.1 < m := fun hlt ↦
          ht' (Finset.mem_map.mpr ⟨⟨t'.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [hnot]
    · simp only [hi, hj, ↓reduceDIte]
      exact Finset.sum_eq_zero fun t' _ ↦ by split_ifs <;> simp
  · simp only [hi, ↓reduceDIte]
    exact Finset.sum_eq_zero fun t' _ ↦ by simp

private lemma sum_sq_col_padMatrix {α : Type*} [SeminormedAddCommGroup α]
    {m m' n n' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (X : Matrix (Fin m) (Fin n) α)
    {j' : Fin n'} (hj : j'.1 < n) :
    ∑ i' : Fin m', ‖OperatorSpace.padMatrix hm hn X i' j'‖ ^ 2 =
      ∑ i : Fin m, ‖X i ⟨j'.1, hj⟩‖ ^ 2 := by
  have hterm (i' : Fin m') :
      ‖OperatorSpace.padMatrix hm hn X i' j'‖ ^ 2 =
        if hi : i'.1 < m then ‖X ⟨i'.1, hi⟩ ⟨j'.1, hj⟩‖ ^ 2 else 0 := by
    rw [OperatorSpace.padMatrix_apply]
    split_ifs with hi
    · rfl
    · simp
  simp_rw [hterm]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hm))) ?_,
    Finset.sum_map]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  · intro i' _ hi'
    have hnot : ¬ i'.1 < m := fun hlt ↦
      hi' (Finset.mem_map.mpr ⟨⟨i'.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [hnot]

/-- Upper-left zero-padding preserves `Matrix.maxColEuclideanNorm`. -/
lemma maxColEuclideanNorm_padMatrix {α : Type*} [SeminormedAddCommGroup α]
    {m m' n n' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (X : Matrix (Fin m) (Fin n) α) :
    (OperatorSpace.padMatrix hm hn X).maxColEuclideanNorm = X.maxColEuclideanNorm := by
  refine le_antisymm ?_ ?_
  · rw [Matrix.maxColEuclideanNorm_le_iff _ X.maxColEuclideanNorm_nonneg]
    intro j'
    by_cases hj : j'.1 < n
    · rw [sum_sq_col_padMatrix hm hn X hj]
      exact X.sqrt_sum_norm_sq_col_le_maxColEuclideanNorm ⟨j'.1, hj⟩
    · have hzero : ∑ i' : Fin m', ‖OperatorSpace.padMatrix hm hn X i' j'‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun i' _ ↦ by
          rw [OperatorSpace.padMatrix_apply]
          simp [hj]
      rw [hzero, Real.sqrt_zero]
      exact X.maxColEuclideanNorm_nonneg
  · rw [Matrix.maxColEuclideanNorm_le_iff _
      (OperatorSpace.padMatrix hm hn X).maxColEuclideanNorm_nonneg]
    intro j
    let j' : Fin n' := Fin.castLE hn j
    have hj : j'.1 < n := j.isLt
    have hcol : ∑ i : Fin m, ‖X i j‖ ^ 2 =
        ∑ i' : Fin m', ‖OperatorSpace.padMatrix hm hn X i' j'‖ ^ 2 := by
      simpa [j'] using (sum_sq_col_padMatrix hm hn X hj).symm
    rw [hcol]
    exact (OperatorSpace.padMatrix hm hn X).sqrt_sum_norm_sq_col_le_maxColEuclideanNorm j'

/-- Upper-left zero-padding preserves `Matrix.maxRowEuclideanNorm`. -/
lemma maxRowEuclideanNorm_padMatrix {α : Type*} [SeminormedAddCommGroup α]
    {m m' n n' : ℕ} (hm : m ≤ m') (hn : n ≤ n') (X : Matrix (Fin m) (Fin n) α) :
    (OperatorSpace.padMatrix hm hn X).maxRowEuclideanNorm = X.maxRowEuclideanNorm := by
  rw [← Matrix.maxColEuclideanNorm_transpose, padMatrix_transpose,
    maxColEuclideanNorm_padMatrix, Matrix.maxColEuclideanNorm_transpose]

/-- Upper-left zero-padding preserves `Matrix.l2OpNorm`. -/
lemma l2OpNorm_padMatrix {𝕜 : Type*} [RCLike 𝕜] {m m' n n' : ℕ}
    (hm : m ≤ m') (hn : n ≤ n') (X : Matrix (Fin m) (Fin n) 𝕜) :
    Matrix.l2OpNorm (OperatorSpace.padMatrix hm hn X) = Matrix.l2OpNorm X := by
  rw [← OperatorSpace.matrixNorm_self (𝕜 := 𝕜), OperatorSpace.matrixNorm_padMatrix,
    OperatorSpace.matrixNorm_self]

/-- Upper-left zero-padding preserves `Matrix.schurMultiplierNorm`. -/
lemma schurMultiplierNorm_padMatrix {𝕜 : Type*} [RCLike 𝕜] {m m' n n' : ℕ}
    (hm : m ≤ m') (hn : n ≤ n') (X : Matrix (Fin m) (Fin n) 𝕜) :
    (OperatorSpace.padMatrix hm hn X).schurMultiplierNorm = X.schurMultiplierNorm := by
  refine le_antisymm ?_ ?_
  · open scoped Matrix.Norms.L2Operator in
    refine (Matrix.schurMultiplierNorm_le_iff _).mpr fun B' hB' ↦ ?_
    let B : Matrix (Fin m) (Fin n) 𝕜 := B'.submatrix (Fin.castLE hm) (Fin.castLE hn)
    have hhad :
        OperatorSpace.padMatrix hm hn X ⊙ B' = OperatorSpace.padMatrix hm hn (X ⊙ B) := by
      ext i' j'
      simp only [Matrix.hadamard_apply, OperatorSpace.padMatrix_apply]
      by_cases hi : i'.1 < m
      · by_cases hj : j'.1 < n
        · have hi_eq : Fin.castLE hm ⟨i'.1, hi⟩ = i' := Fin.ext rfl
          have hj_eq : Fin.castLE hn ⟨j'.1, hj⟩ = j' := Fin.ext rfl
          simp [hi, hj, B, hi_eq, hj_eq]
        · simp [hi, hj]
      · simp [hi]
    have hB_le : Matrix.l2OpNorm B ≤ Matrix.l2OpNorm B' := by
      rw [← OperatorSpace.matrixNorm_self (𝕜 := 𝕜), ← OperatorSpace.matrixNorm_self (𝕜 := 𝕜)]
      exact OperatorSpace.matrixNorm_submatrix_embedding_le
        (Fin.castLEEmb hm) (Fin.castLEEmb hn) B'
    have hB1 : open scoped Matrix.Norms.L2Operator in ‖B‖ ≤ 1 := by
      open scoped Matrix.Norms.L2Operator in
      rw [Matrix.l2_opNorm_def]
      change Matrix.l2OpNorm B ≤ 1
      exact hB_le.trans (by
        rw [Matrix.l2OpNorm_def]
        open scoped Matrix.Norms.L2Operator in
        simpa only [← Matrix.l2_opNorm_def] using hB')
    have hnorm : open scoped Matrix.Norms.L2Operator in
        ‖OperatorSpace.padMatrix hm hn (X ⊙ B)‖ = ‖X ⊙ B‖ := by
      open scoped Matrix.Norms.L2Operator in
      rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
      exact l2OpNorm_padMatrix hm hn (X ⊙ B)
    rw [hhad, hnorm]
    exact Matrix.l2_opNorm_hadamard_le_schurMultiplierNorm hB1
  · have hsub :
        (OperatorSpace.padMatrix hm hn X).submatrix (Fin.castLE hm) (Fin.castLE hn) = X :=
      OperatorSpace.submatrix_embedMatrix (Fin.castLEEmb hm) (Fin.castLEEmb hn) X
    simpa only [hsub] using
      Matrix.schurMultiplierNorm_submatrix_le (OperatorSpace.padMatrix hm hn X)
        (Fin.castLE hm) (Fin.castLE hn)

/-- Upper-left zero-padding commutes with conjugate-transpose matrix products:
`(padMatrix hk hm L)ᴴ * padMatrix hk hn R = padMatrix hm hn (Lᴴ * R)`. -/
lemma padMatrix_conjTranspose_mul {α : Type*} [NonUnitalNonAssocSemiring α] [StarRing α]
    {l m n k₁ k₂ k₃ : ℕ} (hk : l ≤ k₁) (hm : m ≤ k₂) (hn : n ≤ k₃)
    (L : Matrix (Fin l) (Fin m) α) (R : Matrix (Fin l) (Fin n) α) :
    (OperatorSpace.padMatrix hk hm L)ᴴ * OperatorSpace.padMatrix hk hn R =
      OperatorSpace.padMatrix hm hn (Lᴴ * R) := by
  rw [padMatrix_conjTranspose, padMatrix_mul]

end PadMatrix

/-! ### Complete Boundedness of `schurS X` (Smith's Theorem for Schur Multipliers) -/

section SmithSchur

private def flattenPiLp (d N : ℕ) :
    PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin d)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N × Fin d) where
  toFun ξ := WithLp.toLp 2 fun p : Fin N × Fin d ↦ (ξ p.1).ofLp p.2
  invFun v := WithLp.toLp 2 fun i : Fin N ↦ WithLp.toLp 2 fun a : Fin d ↦ v.ofLp (i, a)
  left_inv ξ := by
    ext i a
    rfl
  right_inv v := by
    ext ⟨i, a⟩
    rfl
  map_add' ξ₁ ξ₂ := by
    ext ⟨i, a⟩
    rfl
  map_smul' c ξ := by
    ext ⟨i, a⟩
    rfl
  norm_map' ξ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, PiLp.norm_sq_eq_of_L2,
      ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    rfl

private lemma flattenPiLp_apply (d N : ℕ)
    (ξ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin d))) (p : Fin N × Fin d) :
    (flattenPiLp d N ξ).ofLp p = (ξ p.1).ofLp p.2 := rfl

private def blockScalarMat {m n N : ℕ}
    (Y : Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m))) :
    Matrix (Fin N × Fin m) (Fin N × Fin n) ℂ :=
  Matrix.of fun p q ↦ rectMat (Y p.1 q.1) p.2 q.2

private lemma flattenPiLp_blockCLM {m n N : ℕ}
    (Y : Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m)))
    (ξ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin n))) :
    flattenPiLp m N (ContinuousLinearMap.blockCLM Y ξ) =
      Matrix.toEuclideanRectCLM (blockScalarMat Y) (flattenPiLp n N ξ) := by
  ext ⟨i, a⟩
  rw [flattenPiLp_apply, ContinuousLinearMap.blockCLM_apply]
  have hsum :
      (∑ j : Fin N, Y i j (ξ j)).ofLp a = ∑ j : Fin N, (Y i j (ξ j)).ofLp a := by
    simp [WithLp.ofLp_sum]
  rw [hsum]
  have hRHS :
      (Matrix.toEuclideanRectCLM (blockScalarMat Y) (flattenPiLp n N ξ)).ofLp (i, a) =
        ∑ j : Fin N, ∑ b : Fin n, rectMat (Y i j) a b * (ξ j).ofLp b := by
    change ((blockScalarMat Y) *ᵥ (flattenPiLp n N ξ).ofLp) (i, a) = _
    simp only [Matrix.mulVec, dotProduct, ← Finset.univ_product_univ, Finset.sum_product,
      blockScalarMat, Matrix.of_apply, flattenPiLp_apply]
  rw [hRHS]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hact : Y i j (ξ j) = rectCLM (rectMat (Y i j)) (ξ j) := by
    rw [rectCLM_rectMat]
  rw [hact, rectCLM_apply]

private lemma norm_blockCLM_eq_l2OpNorm_blockScalarMat {m n N : ℕ}
    (Y : Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m))) :
    ‖ContinuousLinearMap.blockCLM Y‖ = Matrix.l2OpNorm (blockScalarMat Y) := by
  rw [Matrix.l2OpNorm_def]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ξ ↦ ?_
    rw [← (flattenPiLp m N).norm_map, flattenPiLp_blockCLM, ← (flattenPiLp n N).norm_map ξ]
    exact (Matrix.toEuclideanRectCLM (blockScalarMat Y)).le_opNorm (flattenPiLp n N ξ)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    let ξ := (flattenPiLp n N).symm v
    have hξ_norm : ‖ξ‖ = ‖v‖ := (flattenPiLp n N).symm.norm_map v
    have hv_eq : flattenPiLp n N ξ = v := (flattenPiLp n N).apply_symm_apply v
    conv_lhs => rw [← hv_eq, ← flattenPiLp_blockCLM]
    rw [(flattenPiLp m N).norm_map, ← hξ_norm]
    exact (ContinuousLinearMap.blockCLM Y).le_opNorm ξ

private lemma blockScalarMat_map_schurS {m n N : ℕ} (X : Matrix (Fin m) (Fin n) ℂ)
    (Y : Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m))) :
    blockScalarMat (Y.map (schurS X)) =
      X.submatrix (Prod.snd : Fin N × Fin m → Fin m) (Prod.snd : Fin N × Fin n → Fin n) ⊙
        blockScalarMat Y := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [blockScalarMat, schurS_apply]

private lemma matrixNorm_map_schurS_le {m n N : ℕ} (X : Matrix (Fin m) (Fin n) ℂ)
    (Y : Matrix (Fin N) (Fin N) (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m))) :
    OperatorSpace.matrixNorm ℂ N N (Y.map (schurS X)) ≤
      X.schurMultiplierNorm * OperatorSpace.matrixNorm ℂ N N Y := by
  rw [ContinuousLinearMap.matrixNorm_apply, ContinuousLinearMap.matrixNorm_apply,
    norm_blockCLM_eq_l2OpNorm_blockScalarMat, norm_blockCLM_eq_l2OpNorm_blockScalarMat,
    blockScalarMat_map_schurS, Matrix.l2OpNorm_def, Matrix.l2OpNorm_def]
  open scoped Matrix.Norms.L2Operator in
  calc
    ‖X.submatrix (Prod.snd : Fin N × Fin m → Fin m) (Prod.snd : Fin N × Fin n → Fin n) ⊙
        blockScalarMat Y‖
        ≤ (X.submatrix (Prod.snd : Fin N × Fin m → Fin m)
            (Prod.snd : Fin N × Fin n → Fin n)).schurMultiplierNorm * ‖blockScalarMat Y‖ :=
          Matrix.l2_opNorm_hadamard_le_schurMultiplierNorm_mul _ _
    _ ≤ X.schurMultiplierNorm * ‖blockScalarMat Y‖ :=
          mul_le_mul_of_nonneg_right
            (Matrix.schurMultiplierNorm_submatrix_le X Prod.snd Prod.snd) (norm_nonneg _)

/-- Every finite Schur multiplier `schurS X` is completely bounded. -/
theorem isCompletelyBounded_schurS {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    (schurS X).IsCompletelyBounded ℂ :=
  ((schurS X).isCompletelyBounded_iff_exists_bound).mpr
    ⟨X.schurMultiplierNorm, X.schurMultiplierNorm_nonneg, fun _ Y ↦ matrixNorm_map_schurS_le X Y⟩

/-- The completely bounded norm of `schurS X` equals the Schur multiplier norm
`X.schurMultiplierNorm`. -/
@[simp] theorem cbNorm_schurS_eq {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    (schurS X).cbNorm = X.schurMultiplierNorm := by
  refine le_antisymm ?_ ?_
  · refine ((schurS X).cbNorm_le_iff (isCompletelyBounded_schurS X)
      X.schurMultiplierNorm_nonneg).mpr fun N ↦ ?_
    exact ((schurS X).norm_opAmplify_le_iff X.schurMultiplierNorm_nonneg).mpr
      fun Y ↦ matrixNorm_map_schurS_le X Y
  · rw [← norm_schurS_eq X]
    exact ContinuousLinearMap.norm_le_cbNorm (isCompletelyBounded_schurS X)

/-- Smith's norm-equals-cb-norm theorem for Schur multipliers: `(schurS X).cbNorm = ‖schurS X‖`. -/
theorem cbNorm_schurS_eq_norm_schurS {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    (schurS X).cbNorm = ‖schurS X‖ := by
  rw [cbNorm_schurS_eq, norm_schurS_eq]

end SmithSchur

/-! ### Christensen's Column-Norm Upper Bound for `Lᴴ * R` -/

section ColumnNormBound

/-- Stinespring factorization of `schurS (Lkᴴ * Rk)` on square `k × k` matrices:
`schurS (Lkᴴ * Rk) (rectCLM A) = (V^* ∘ λ(Lkᴴ)) ∘ ρ(A) ∘ (λ(Rk) ∘ V)`. -/
lemma stinespring_schurS_conjTranspose_mul (k : ℕ) (Lk Rk A : Matrix (Fin k) (Fin k) ℂ) :
    schurS (Lkᴴ * Rk) (rectCLM A) =
      ((ContinuousLinearMap.adjoint (stinespringV k)).comp (stinespringLam k Lkᴴ)).comp
        ((stinespringRho k A).comp ((stinespringLam k Rk).comp (stinespringV k))) := by
  rw [stinespring_schurS_identity, ← stinespringLam_mul]
  ext ξ i
  simp only [ContinuousLinearMap.comp_apply]
  have hcomm :=
    DFunLike.congr_fun (stinespringLam_comm_stinespringRho k Rk A) (stinespringV k ξ)
  simp only [ContinuousLinearMap.comp_apply] at hcomm
  change (ContinuousLinearMap.adjoint (stinespringV k))
      ((stinespringLam k Lkᴴ) ((stinespringLam k Rk) ((stinespringRho k A) (stinespringV k ξ)))) i =
    (ContinuousLinearMap.adjoint (stinespringV k))
      ((stinespringLam k Lkᴴ) ((stinespringRho k A) ((stinespringLam k Rk) (stinespringV k ξ)))) i
  rw [← hcomm]

/-- Christensen's column-norm upper bound for Schur multipliers: for `L : Matrix (Fin l) (Fin m) ℂ`
and `R : Matrix (Fin l) (Fin n) ℂ`, `(Lᴴ * R).schurMultiplierNorm ≤ ‖L‖_c * ‖R‖_c`. -/
theorem schurMultiplierNorm_conjTranspose_mul_le {l m n : ℕ}
    (L : Matrix (Fin l) (Fin m) ℂ) (R : Matrix (Fin l) (Fin n) ℂ) :
    (Lᴴ * R).schurMultiplierNorm ≤ L.maxColEuclideanNorm * R.maxColEuclideanNorm := by
  let k := max l (max m n)
  have hl : l ≤ k := le_max_left l (max m n)
  have hm : m ≤ k := (le_max_left m n).trans (le_max_right l (max m n))
  have hn : n ≤ k := (le_max_right m n).trans (le_max_right l (max m n))
  let Lk : Matrix (Fin k) (Fin k) ℂ := OperatorSpace.padMatrix hl hm L
  let Rk : Matrix (Fin k) (Fin k) ℂ := OperatorSpace.padMatrix hl hn R
  have hmul : Lkᴴ * Rk = OperatorSpace.padMatrix hm hn (Lᴴ * R) :=
    padMatrix_conjTranspose_mul hl hm hn L R
  rw [← schurMultiplierNorm_padMatrix hm hn (Lᴴ * R), ← hmul]
  open scoped Matrix.Norms.L2Operator in
  refine (Matrix.schurMultiplierNorm_le_iff _).mpr fun A hA ↦ ?_
  have hA_l2 : Matrix.l2OpNorm A ≤ 1 := by
    rw [Matrix.l2OpNorm_def]
    simpa only [Matrix.l2_opNorm_def] using hA
  have hS : ‖(Lkᴴ * Rk) ⊙ A‖ = ‖schurS (Lkᴴ * Rk) (rectCLM A)‖ := by
    rw [schurS_apply, rectMat_rectCLM, norm_rectCLM_eq_l2OpNorm, Matrix.l2OpNorm_def]
    rfl
  rw [hS, stinespring_schurS_conjTranspose_mul k Lk Rk A]
  have hcomp₁ := ((ContinuousLinearMap.adjoint (stinespringV k)).comp
    (stinespringLam k Lkᴴ)).opNorm_comp_le
    ((stinespringRho k A).comp ((stinespringLam k Rk).comp (stinespringV k)))
  have hcomp₂ := (stinespringRho k A).opNorm_comp_le ((stinespringLam k Rk).comp (stinespringV k))
  have h1 :
      ‖(ContinuousLinearMap.adjoint (stinespringV k)).comp (stinespringLam k Lkᴴ)‖ =
        L.maxColEuclideanNorm := by
    rw [norm_stinespringV_adjoint_comp_stinespringLam]
    exact maxColEuclideanNorm_padMatrix hl hm L
  have h2 : ‖stinespringRho k A‖ ≤ 1 := (norm_stinespringRho_le k A).trans hA_l2
  have h3 : ‖(stinespringLam k Rk).comp (stinespringV k)‖ = R.maxColEuclideanNorm := by
    rw [norm_stinespringLam_comp_stinespringV]
    exact maxColEuclideanNorm_padMatrix hl hn R
  calc
    ‖((ContinuousLinearMap.adjoint (stinespringV k)).comp (stinespringLam k Lkᴴ)).comp
        ((stinespringRho k A).comp ((stinespringLam k Rk).comp (stinespringV k)))‖
        ≤ ‖(ContinuousLinearMap.adjoint (stinespringV k)).comp (stinespringLam k Lkᴴ)‖ *
            ‖(stinespringRho k A).comp ((stinespringLam k Rk).comp (stinespringV k))‖ := hcomp₁
    _ ≤ L.maxColEuclideanNorm * (‖stinespringRho k A‖ * ‖(stinespringLam k Rk).comp
          (stinespringV k)‖) := by
          rw [h1]
          exact mul_le_mul_of_nonneg_left hcomp₂ L.maxColEuclideanNorm_nonneg
    _ ≤ L.maxColEuclideanNorm * (1 * R.maxColEuclideanNorm) := by
          rw [h3]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h2 R.maxColEuclideanNorm_nonneg)
            L.maxColEuclideanNorm_nonneg
    _ = L.maxColEuclideanNorm * R.maxColEuclideanNorm := by ring

/-- Operator norm bound `‖schurS (Lᴴ * R)‖ ≤ ‖L‖_c * ‖R‖_c`. -/
theorem norm_schurS_conjTranspose_mul_le {l m n : ℕ}
    (L : Matrix (Fin l) (Fin m) ℂ) (R : Matrix (Fin l) (Fin n) ℂ) :
    ‖schurS (Lᴴ * R)‖ ≤ L.maxColEuclideanNorm * R.maxColEuclideanNorm := by
  rw [norm_schurS_eq]
  exact schurMultiplierNorm_conjTranspose_mul_le L R

/-- Completely bounded norm bound `(schurS (Lᴴ * R)).cbNorm ≤ ‖L‖_c * ‖R‖_c`. -/
theorem cbNorm_schurS_conjTranspose_mul_le {l m n : ℕ}
    (L : Matrix (Fin l) (Fin m) ℂ) (R : Matrix (Fin l) (Fin n) ℂ) :
    (schurS (Lᴴ * R)).cbNorm ≤ L.maxColEuclideanNorm * R.maxColEuclideanNorm := by
  rw [cbNorm_schurS_eq]
  exact schurMultiplierNorm_conjTranspose_mul_le L R

end ColumnNormBound

/-! ### Exact-Rank Norm-Optimal Factorization and Stinespring Realization -/

section ExactRankFactorization

/-- Every complex matrix `X : Matrix (Fin m) (Fin n) ℂ` admits an exact-rank factorization
`X = Lᴴ * R` with `L : Matrix (Fin X.rank) (Fin m) ℂ`, `R : Matrix (Fin X.rank) (Fin n) ℂ`,
`L.rank = X.rank`, `R.rank = X.rank`, and norm optimality
`L.maxColEuclideanNorm * R.maxColEuclideanNorm = (schurS X).cbNorm = ‖schurS X‖`. -/
theorem exists_exact_rank_schur_factorization {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ) :
    ∃ (L : Matrix (Fin X.rank) (Fin m) ℂ) (R : Matrix (Fin X.rank) (Fin n) ℂ),
      L.rank = X.rank ∧ R.rank = X.rank ∧ Lᴴ * R = X ∧
      L.maxColEuclideanNorm * R.maxColEuclideanNorm = (schurS X).cbNorm ∧
      (schurS X).cbNorm = ‖schurS X‖ := by
  obtain ⟨X₀, Y₀, hXY₀, hX₀, hY₀⟩ := Matrix.exists_gammaTwo_factorization X
  let A := X₀ᴴ
  let B := Y₀
  have hAB : Aᴴ * B = X := by
    simpa [A, B] using hXY₀
  have hred := exists_rank_reduction_conjTranspose_mul A B
  rw [hAB] at hred
  obtain ⟨L, R, hmul, hLr, hRr, hLc, hRc, -, -⟩ := hred
  have hA_col : A.maxColEuclideanNorm ≤ Real.sqrt X.gammaTwoNorm := by
    simpa [A] using hX₀
  have hL_le : L.maxColEuclideanNorm ≤ Real.sqrt X.gammaTwoNorm := hLc.trans hA_col
  have hR_le : R.maxColEuclideanNorm ≤ Real.sqrt X.gammaTwoNorm := hRc.trans hY₀
  have hupper : L.maxColEuclideanNorm * R.maxColEuclideanNorm ≤ (schurS X).cbNorm := by
    rw [cbNorm_schurS_eq, Matrix.schurMultiplierNorm_eq_gammaTwoNorm X]
    calc
      L.maxColEuclideanNorm * R.maxColEuclideanNorm
          ≤ Real.sqrt X.gammaTwoNorm * Real.sqrt X.gammaTwoNorm :=
            mul_le_mul hL_le hR_le R.maxColEuclideanNorm_nonneg (Real.sqrt_nonneg _)
      _ = X.gammaTwoNorm := Real.mul_self_sqrt (Matrix.gammaTwoNorm_nonneg X)
  have hlower : (schurS X).cbNorm ≤ L.maxColEuclideanNorm * R.maxColEuclideanNorm := by
    calc
      (schurS X).cbNorm = (schurS (Lᴴ * R)).cbNorm := by rw [hmul]
      _ ≤ L.maxColEuclideanNorm * R.maxColEuclideanNorm := cbNorm_schurS_conjTranspose_mul_le L R
  exact ⟨L, R, hLr, hRr, hmul, le_antisymm hupper hlower, cbNorm_schurS_eq_norm_schurS X⟩

/-- Exact-rank norm-optimal factorization together with the norm-optimal Stinespring representation
of the padded square Schur multiplier on `ℂ^{max m n}`. -/
theorem exists_exact_rank_schur_factorization_stinespring {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) ℂ) :
    ∃ (L : Matrix (Fin X.rank) (Fin m) ℂ) (R : Matrix (Fin X.rank) (Fin n) ℂ)
      (Xk Lk Rk : Matrix (Fin (max m n)) (Fin (max m n)) ℂ),
      L.rank = X.rank ∧ R.rank = X.rank ∧ Lᴴ * R = X ∧
      L.maxColEuclideanNorm * R.maxColEuclideanNorm = (schurS X).cbNorm ∧
      (schurS X).cbNorm = ‖schurS X‖ ∧
      Xk = OperatorSpace.padMatrix (le_max_left m n) (le_max_right m n) X ∧
      Lk = OperatorSpace.padMatrix
        ((X.rank_le_card_height.trans_eq (Fintype.card_fin m)).trans (le_max_left m n))
        (le_max_left m n) L ∧
      Rk = OperatorSpace.padMatrix
        ((X.rank_le_card_height.trans_eq (Fintype.card_fin m)).trans (le_max_left m n))
        (le_max_right m n) R ∧
      (∀ A : Matrix (Fin (max m n)) (Fin (max m n)) ℂ,
        schurS Xk (rectCLM A) =
          ((ContinuousLinearMap.adjoint (stinespringV (max m n))).comp
              (stinespringLam (max m n) Lkᴴ)).comp
            ((stinespringRho (max m n) A).comp
              ((stinespringLam (max m n) Rk).comp (stinespringV (max m n))))) ∧
      ‖(ContinuousLinearMap.adjoint (stinespringV (max m n))).comp
          (stinespringLam (max m n) Lkᴴ)‖ *
        ‖(stinespringLam (max m n) Rk).comp (stinespringV (max m n))‖ = (schurS Xk).cbNorm ∧
      (schurS Xk).cbNorm = (schurS X).cbNorm := by
  obtain ⟨L, R, hLr, hRr, hmul, hnorm, hcb⟩ := exists_exact_rank_schur_factorization X
  let k := max m n
  have hk : X.rank ≤ k :=
    (X.rank_le_card_height.trans_eq (Fintype.card_fin m)).trans (le_max_left m n)
  let Xk : Matrix (Fin k) (Fin k) ℂ :=
    OperatorSpace.padMatrix (le_max_left m n) (le_max_right m n) X
  let Lk : Matrix (Fin k) (Fin k) ℂ := OperatorSpace.padMatrix hk (le_max_left m n) L
  let Rk : Matrix (Fin k) (Fin k) ℂ := OperatorSpace.padMatrix hk (le_max_right m n) R
  have hXk_mul : Lkᴴ * Rk = Xk := by
    rw [padMatrix_conjTranspose_mul hk (le_max_left m n) (le_max_right m n) L R, hmul]
  have hcb_pad : (schurS Xk).cbNorm = (schurS X).cbNorm := by
    rw [cbNorm_schurS_eq, cbNorm_schurS_eq]
    exact schurMultiplierNorm_padMatrix (le_max_left m n) (le_max_right m n) X
  refine ⟨L, R, Xk, Lk, Rk, hLr, hRr, hmul, hnorm, hcb, rfl, rfl, rfl, ?_, ?_, hcb_pad⟩
  · intro A
    rw [← hXk_mul]
    exact stinespring_schurS_conjTranspose_mul k Lk Rk A
  · rw [norm_stinespringV_adjoint_comp_stinespringLam, norm_stinespringLam_comp_stinespringV,
      maxColEuclideanNorm_padMatrix, maxColEuclideanNorm_padMatrix, hnorm, hcb_pad]

end ExactRankFactorization

/-! ### Unit-Ball Schur Multiplier Factorization Equivalence -/

section UnitBall

private lemma maxColEuclideanNorm_smul {m n : ℕ} (c : ℂ) (M : Matrix (Fin m) (Fin n) ℂ) :
    (c • M).maxColEuclideanNorm = ‖c‖ * M.maxColEuclideanNorm := by
  have hle (d : ℂ) (A : Matrix (Fin m) (Fin n) ℂ) :
      (d • A).maxColEuclideanNorm ≤ ‖d‖ * A.maxColEuclideanNorm := by
    rw [Matrix.maxColEuclideanNorm_le_iff _
      (mul_nonneg (norm_nonneg d) A.maxColEuclideanNorm_nonneg)]
    intro j
    have hcol : Real.sqrt (∑ i : Fin m, ‖(d • A) i j‖ ^ 2) =
        ‖d‖ * Real.sqrt (∑ i : Fin m, ‖A i j‖ ^ 2) := by
      simp_rw [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg d)]
    rw [hcol]
    exact mul_le_mul_of_nonneg_left (A.sqrt_sum_norm_sq_col_le_maxColEuclideanNorm j)
      (norm_nonneg d)
  by_cases hc : c = 0
  · simp [hc]
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    refine le_antisymm (hle c M) ?_
    have hback := hle c⁻¹ (c • M)
    rw [inv_smul_smul₀ hc, norm_inv] at hback
    exact (le_inv_mul_iff₀ hc_pos).mp hback

private lemma eq_zero_of_maxColEuclideanNorm_eq_zero {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (hM : M.maxColEuclideanNorm = 0) : M = 0 := by
  ext i j
  have hsum : ∑ i' : Fin m, ‖M i' j‖ ^ 2 ≤ 0 := by
    have h := M.sum_norm_sq_col_le_maxColEuclideanNorm_sq j
    rwa [hM, zero_pow two_ne_zero] at h
  have hle : ‖M i j‖ ^ 2 ≤ 0 :=
    (Finset.single_le_sum (fun i' _ ↦ sq_nonneg ‖M i' j‖) (Finset.mem_univ i)).trans hsum
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))

/-- Unit-ball factorization characterization of Schur multipliers: `X.schurMultiplierNorm ≤ 1` iff
`X = Lᴴ * R` for matrices `L : Matrix (Fin (min m n)) (Fin m) ℂ` and
`R : Matrix (Fin (min m n)) (Fin n) ℂ` with `L.maxColEuclideanNorm ≤ 1` and
`R.maxColEuclideanNorm ≤ 1`. -/
theorem schurMultiplierNorm_le_one_iff_exists_conjTranspose_mul {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) ℂ) :
    X.schurMultiplierNorm ≤ 1 ↔
      ∃ (L : Matrix (Fin (min m n)) (Fin m) ℂ) (R : Matrix (Fin (min m n)) (Fin n) ℂ),
        Lᴴ * R = X ∧ L.maxColEuclideanNorm ≤ 1 ∧ R.maxColEuclideanNorm ≤ 1 := by
  refine ⟨fun hX ↦ ?_, fun ⟨L, R, hmul, hL, hR⟩ ↦ ?_⟩
  · obtain ⟨L₀, R₀, -, -, hmul₀, hnorm₀, -⟩ := exists_exact_rank_schur_factorization X
    rw [cbNorm_schurS_eq] at hnorm₀
    have hprod : L₀.maxColEuclideanNorm * R₀.maxColEuclideanNorm ≤ 1 := hnorm₀.symm ▸ hX
    have hex_unpadded :
        ∃ (L₁ : Matrix (Fin X.rank) (Fin m) ℂ) (R₁ : Matrix (Fin X.rank) (Fin n) ℂ),
          L₁ᴴ * R₁ = X ∧ L₁.maxColEuclideanNorm ≤ 1 ∧ R₁.maxColEuclideanNorm ≤ 1 := by
      by_cases hL0 : L₀.maxColEuclideanNorm = 0
      · have hLzero : L₀ = 0 := eq_zero_of_maxColEuclideanNorm_eq_zero L₀ hL0
        have hXzero : X = 0 := by
          rw [← hmul₀, hLzero, Matrix.conjTranspose_zero, Matrix.zero_mul]
        exact ⟨0, 0, by simp [hXzero], by simp, by simp⟩
      · by_cases hR0 : R₀.maxColEuclideanNorm = 0
        · have hRzero : R₀ = 0 := eq_zero_of_maxColEuclideanNorm_eq_zero R₀ hR0
          have hXzero : X = 0 := by
            rw [← hmul₀, hRzero, Matrix.mul_zero]
          exact ⟨0, 0, by simp [hXzero], by simp, by simp⟩
        · have ha_pos : 0 < L₀.maxColEuclideanNorm :=
            lt_of_le_of_ne L₀.maxColEuclideanNorm_nonneg (Ne.symm hL0)
          have hb_pos : 0 < R₀.maxColEuclideanNorm :=
            lt_of_le_of_ne R₀.maxColEuclideanNorm_nonneg (Ne.symm hR0)
          let t : ℝ := Real.sqrt (R₀.maxColEuclideanNorm / L₀.maxColEuclideanNorm)
          have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hb_pos ha_pos)
          let L₁ : Matrix (Fin X.rank) (Fin m) ℂ := (t : ℂ) • L₀
          let R₁ : Matrix (Fin X.rank) (Fin n) ℂ := ((t⁻¹ : ℝ) : ℂ) • R₀
          have hL₁R₁ : L₁ᴴ * R₁ = X := by
            simp only [L₁, R₁, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
              Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul]
            rw [inv_mul_cancel₀ ht_pos.ne', Complex.ofReal_one, one_smul, hmul₀]
          have hL₁_col : L₁.maxColEuclideanNorm ≤ 1 := by
            rw [maxColEuclideanNorm_smul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
            have hsq : (t * L₀.maxColEuclideanNorm) ^ 2 ≤ 1 := by
              rw [mul_pow, Real.sq_sqrt (div_nonneg hb_pos.le ha_pos.le)]
              have heq : R₀.maxColEuclideanNorm / L₀.maxColEuclideanNorm *
                  L₀.maxColEuclideanNorm ^ 2 =
                  L₀.maxColEuclideanNorm * R₀.maxColEuclideanNorm := by
                field_simp [ha_pos.ne']
              rw [heq]
              exact hprod
            exact (sq_le_one_iff_abs_le_one _).mp hsq |>.trans' (le_abs_self _)
          have hR₁_col : R₁.maxColEuclideanNorm ≤ 1 := by
            rw [maxColEuclideanNorm_smul, Complex.norm_real,
              Real.norm_of_nonneg (inv_pos.mpr ht_pos).le]
            have hsq : (t⁻¹ * R₀.maxColEuclideanNorm) ^ 2 ≤ 1 := by
              rw [mul_pow, inv_pow, Real.sq_sqrt (div_nonneg hb_pos.le ha_pos.le)]
              have heq : (R₀.maxColEuclideanNorm / L₀.maxColEuclideanNorm)⁻¹ *
                  R₀.maxColEuclideanNorm ^ 2 =
                  L₀.maxColEuclideanNorm * R₀.maxColEuclideanNorm := by
                field_simp [ha_pos.ne', hb_pos.ne']
              rw [heq]
              exact hprod
            exact (sq_le_one_iff_abs_le_one _).mp hsq |>.trans' (le_abs_self _)
          exact ⟨L₁, R₁, hL₁R₁, hL₁_col, hR₁_col⟩
    obtain ⟨L₁, R₁, hmul₁, hL₁, hR₁⟩ := hex_unpadded
    have hrank_le : X.rank ≤ min m n :=
      le_min (X.rank_le_card_height.trans_eq (Fintype.card_fin m))
        (X.rank_le_card_width.trans_eq (Fintype.card_fin n))
    let L := OperatorSpace.padMatrix hrank_le (le_refl m) L₁
    let R := OperatorSpace.padMatrix hrank_le (le_refl n) R₁
    refine ⟨L, R, ?_, ?_, ?_⟩
    · rw [padMatrix_conjTranspose_mul hrank_le (le_refl m) (le_refl n) L₁ R₁,
        OperatorSpace.padMatrix_refl, hmul₁]
    · rwa [maxColEuclideanNorm_padMatrix]
    · rwa [maxColEuclideanNorm_padMatrix]
  · calc
      X.schurMultiplierNorm = (Lᴴ * R).schurMultiplierNorm := by rw [hmul]
      _ ≤ L.maxColEuclideanNorm * R.maxColEuclideanNorm :=
            schurMultiplierNorm_conjTranspose_mul_le L R
      _ ≤ 1 * 1 := mul_le_mul hL hR R.maxColEuclideanNorm_nonneg zero_le_one
      _ = 1 := one_mul 1

/-- Unit-ball factorization characterization in terms of `(schurS X).cbNorm ≤ 1`. -/
theorem cbNorm_schurS_le_one_iff_exists_conjTranspose_mul {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) ℂ) :
    (schurS X).cbNorm ≤ 1 ↔
      ∃ (L : Matrix (Fin (min m n)) (Fin m) ℂ) (R : Matrix (Fin (min m n)) (Fin n) ℂ),
        Lᴴ * R = X ∧ L.maxColEuclideanNorm ≤ 1 ∧ R.maxColEuclideanNorm ≤ 1 := by
  rw [cbNorm_schurS_eq]
  exact schurMultiplierNorm_le_one_iff_exists_conjTranspose_mul X

end UnitBall

/-! ### Concrete 2 × 2 Nontrivial Verification Witnesses -/

section ConcreteChecks

/-- Concrete `2 × 2` nontrivial check on the Livshits corner matrix
`[[1, 0], [1, 1]]`: full rank `2`, `(schurS X).cbNorm = ‖schurS X‖ = 2 / Real.sqrt 3 > 1`, and
existence of rank-2 factors `L, R` satisfying `Lᴴ * R = X` and
`L.maxColEuclideanNorm * R.maxColEuclideanNorm = 2 / Real.sqrt 3`. -/
theorem livshitsCorner_schur_factorization_check :
    (let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 0 else 1
    X.rank = 2 ∧
      (schurS X).cbNorm = ‖schurS X‖ ∧
      ‖schurS X‖ = 2 / Real.sqrt 3 ∧
      1 < (schurS X).cbNorm ∧
      ∃ (L R : Matrix (Fin 2) (Fin 2) ℂ),
        L.rank = 2 ∧ R.rank = 2 ∧ Lᴴ * R = X ∧
        L.maxColEuclideanNorm * R.maxColEuclideanNorm = 2 / Real.sqrt 3) := by
  let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 0 else 1
  have hdet : X.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp [X]
  have hrank : X.rank = 2 := by
    simpa using Matrix.rank_of_det_ne_zero hdet
  have hX_eq : X = !![(1 : ℂ), 0; 1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X]
  have hschur : X.schurMultiplierNorm = 2 / Real.sqrt 3 := by
    rw [hX_eq]
    exact Matrix.schurMultiplierNorm_livshitsCorner ℂ
  have hgt : 1 < (schurS X).cbNorm := by
    rw [cbNorm_schurS_eq, hschur]
    have h3 : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    exact (one_lt_div h3_pos).mpr h3
  have hcb_norm : (schurS X).cbNorm = ‖schurS X‖ := cbNorm_schurS_eq_norm_schurS X
  have hnorm_val : ‖schurS X‖ = 2 / Real.sqrt 3 := by
    rw [norm_schurS_eq, hschur]
  have hex := exists_exact_rank_schur_factorization X
  rw [hrank] at hex
  obtain ⟨L, R, hLr, hRr, hmul, hopt, -⟩ := hex
  rw [hcb_norm, hnorm_val] at hopt
  exact ⟨hrank, hcb_norm, hnorm_val, hgt, L, R, hLr, hRr, hmul, hopt⟩

/-- Concrete `2 × 2` nontrivial check on the `2 × 2` Hadamard matrix
`[[1, 1], [1, -1]]`: full rank `2`, `(schurS H).cbNorm = ‖schurS H‖ = Real.sqrt 2 > 1`, and
existence of rank-2 factors `L, R` satisfying `Lᴴ * R = H` and
`L.maxColEuclideanNorm * R.maxColEuclideanNorm = Real.sqrt 2`. -/
theorem hadamardTwo_schur_factorization_check :
    (let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1
    H.rank = 2 ∧
      (schurS H).cbNorm = ‖schurS H‖ ∧
      ‖schurS H‖ = Real.sqrt 2 ∧
      1 < (schurS H).cbNorm ∧
      ∃ (L R : Matrix (Fin 2) (Fin 2) ℂ),
        L.rank = 2 ∧ R.rank = 2 ∧ Lᴴ * R = H ∧
        L.maxColEuclideanNorm * R.maxColEuclideanNorm = Real.sqrt 2) := by
  let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1
  have hdet : H.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp only [H, Matrix.of_apply]
    norm_num
  have hrank : H.rank = 2 := by
    simpa using Matrix.rank_of_det_ne_zero hdet
  have hH_eq : H = Matrix.hadamardTwoMatrix ℂ := by
    ext i j
    rfl
  have hschur : H.schurMultiplierNorm = Real.sqrt 2 := by
    rw [hH_eq, Matrix.schurMultiplierNorm_eq_gammaTwoNorm]
    exact (Matrix.gammaTwoNorm_hadamardTwoMatrix ℂ).2.1
  have hgt : 1 < (schurS H).cbNorm := by
    rw [cbNorm_schurS_eq, hschur]
    exact (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  have hcb_norm : (schurS H).cbNorm = ‖schurS H‖ := cbNorm_schurS_eq_norm_schurS H
  have hnorm_val : ‖schurS H‖ = Real.sqrt 2 := by
    rw [norm_schurS_eq, hschur]
  have hex := exists_exact_rank_schur_factorization H
  rw [hrank] at hex
  obtain ⟨L, R, hLr, hRr, hmul, hopt, -⟩ := hex
  rw [hcb_norm, hnorm_val] at hopt
  exact ⟨hrank, hcb_norm, hnorm_val, hgt, L, R, hLr, hRr, hmul, hopt⟩

end ConcreteChecks

end

end Papers.arxiv_2301_05005
