module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibo Li, "The Joint Bidiagonalization of a
   Matrix Pair with Inaccurate Inner Iterations", arXiv:2303.06943,
   https://arxiv.org/abs/2303.06943, DOI: https://doi.org/10.1137/22m1541083. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.GeneralizedSVD
public import PaperLib.NumericalAnalysis.LinearAlgebra.Bidiagonal
public import PaperLib.NumericalAnalysis.LinearAlgebra.PaigeUnitary

/-!
# Column Assembly, Block Slices, and Upper Bidiagonal Helpers

Matrix-vector bridges and bidiagonal Gram identities supporting the formalization of
Haibo Li, *The Joint Bidiagonalization of a Matrix Pair with Inaccurate Inner Iterations*
(`arXiv:2303.06943`):

1. `colsMatrix`: assembling a family of column vectors into a matrix, matrix-vector action,
   coordinate projection, and column-orthonormality equivalence.
2. `topBlock`, `botBlock`, `projTopMatrix`, `projBotMatrix`: block slicing and `(I_m, 0)`,
   `(0, I_p)` selector matrices with Euclidean 2-norm bounds.
3. `upperBidiagOf`: `k × k` upper bidiagonal matrix constructor, column expansions, outer-product
   action, and off-diagonal cancellation in `B_kᵀ B_k + (Bhat_k P)ᵀ (Bhat_k P)`.

## Main declarations

* `Papers.arxiv_2303_06943.colsMatrix`,
  `Papers.arxiv_2303_06943.colsMatrix_isOrthonormalCols_iff`
* `Papers.arxiv_2303_06943.topBlock`, `Papers.arxiv_2303_06943.botBlock`
* `Papers.arxiv_2303_06943.projTopMatrix`, `Papers.arxiv_2303_06943.projBotMatrix`,
  `Papers.arxiv_2303_06943.norm_toLp_sq_eq_dotProduct`,
  `Papers.arxiv_2303_06943.inner_toLp_eq_dotProduct`
* `Papers.arxiv_2303_06943.upperBidiagOf`,
  `Papers.arxiv_2303_06943.upperBidiag_gram_offDiag_cancel`

## Source correspondence

Supports Sections 2–5 of `manuscript.tex` (`arXiv:2303.06943`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2303_06943

/-! ### 1. Column Assembly and Matrix-Vector Action -/

section ColsMatrix

/-- Assemble `k` column vectors `v : Fin k → (Fin m → ℝ)` into an `m × k` matrix whose `j`-th
column is `v j`. -/
def colsMatrix {m k : ℕ} (v : Fin k → (Fin m → ℝ)) : Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of fun i j ↦ v j i

/-- Definitional expansion of `colsMatrix`. -/
theorem colsMatrix_def {m k : ℕ} (v : Fin k → (Fin m → ℝ)) :
    colsMatrix v = Matrix.of fun i j ↦ v j i := rfl

@[simp, grind =]
theorem colsMatrix_apply {m k : ℕ} (v : Fin k → (Fin m → ℝ)) (i : Fin m) (j : Fin k) :
    colsMatrix v i j = v j i := rfl

@[simp, grind =]
theorem colsMatrix_col {m k : ℕ} (v : Fin k → (Fin m → ℝ)) (j : Fin k) :
    (colsMatrix v).col j = v j := rfl

/-- Left multiplication of `colsMatrix v` by `A` maps columns pointwise by `A *ᵥ v j`. -/
@[simp, grind =]
theorem mul_colsMatrix {l m k : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (v : Fin k → (Fin m → ℝ)) :
    A * colsMatrix v = colsMatrix fun j ↦ A *ᵥ v j := by
  ext i j
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- Action of `colsMatrix v` on a coordinate vector `y` as a linear combination of columns. -/
theorem colsMatrix_mulVec {m k : ℕ} (v : Fin k → (Fin m → ℝ)) (y : Fin k → ℝ) :
    colsMatrix v *ᵥ y = ∑ j : Fin k, y j • v j := by
  ext i
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Right multiplication of `colsMatrix v` by `Pi.single j 1` selects the `j`-th column `v j`. -/
theorem colsMatrix_mulVec_single {m k : ℕ} (v : Fin k → (Fin m → ℝ)) (j : Fin k) :
    colsMatrix v *ᵥ Pi.single j (1 : ℝ) = v j := by
  rw [colsMatrix_mulVec, Finset.sum_eq_single j]
  · simp
  · intro r _ hr; simp [Pi.single_eq_of_ne hr]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Entrywise Gram identity `(colsMatrix u)ᵀ * colsMatrix v`. -/
theorem transpose_colsMatrix_mul_colsMatrix {m k l : ℕ}
    (u : Fin k → (Fin m → ℝ)) (v : Fin l → (Fin m → ℝ)) :
    (colsMatrix u)ᵀ * colsMatrix v = Matrix.of fun i j ↦ dotProduct (u i) (v j) := by
  ext i j
  simp [Matrix.mul_apply, dotProduct]

/-- `colsMatrix v` has orthonormal columns iff its columns are pairwise orthonormal under
`dotProduct`. -/
theorem colsMatrix_isOrthonormalCols_iff {m k : ℕ} (v : Fin k → (Fin m → ℝ)) :
    (colsMatrix v).IsOrthonormalCols ↔
      ∀ i j : Fin k, dotProduct (v i) (v j) = if i = j then 1 else 0 := by
  rw [Matrix.isOrthonormalCols_iff, transpose_colsMatrix_mul_colsMatrix]
  constructor
  · intro h i j
    simpa [Matrix.one_apply] using congrFun (congrFun h i) j
  · intro h
    ext i j
    simpa [Matrix.one_apply] using h i j

/-- Transpose of `colsMatrix v` acting on `w` yields coordinate dot products. -/
@[simp, grind =]
theorem transpose_colsMatrix_mulVec {m k : ℕ} (v : Fin k → (Fin m → ℝ)) (w : Fin m → ℝ)
    (i : Fin k) :
    ((colsMatrix v)ᵀ *ᵥ w) i = dotProduct (v i) w := by
  simp [Matrix.mulVec, dotProduct]

end ColsMatrix

/-! ### 2. Block Vector Slicing, Selector Matrices, and Euclidean Norms -/

section BlockVectors

/-- Top `m`-coordinate slice of a stacked vector in `Fin (m + p) → ℝ`. -/
def topBlock {m p : ℕ} (w : Fin (m + p) → ℝ) : Fin m → ℝ :=
  fun i ↦ w (Fin.castAdd p i)

/-- Bottom `p`-coordinate slice of a stacked vector in `Fin (m + p) → ℝ`. -/
def botBlock {m p : ℕ} (w : Fin (m + p) → ℝ) : Fin p → ℝ :=
  fun i ↦ w (Fin.natAdd m i)

/-- Definitional expansion of `topBlock`. -/
theorem topBlock_def {m p : ℕ} (w : Fin (m + p) → ℝ) :
    topBlock w = fun i ↦ w (Fin.castAdd p i) := rfl

/-- Definitional expansion of `botBlock`. -/
theorem botBlock_def {m p : ℕ} (w : Fin (m + p) → ℝ) :
    botBlock w = fun i ↦ w (Fin.natAdd m i) := rfl

@[simp, grind =]
theorem topBlock_apply {m p : ℕ} (w : Fin (m + p) → ℝ) (i : Fin m) :
    topBlock w i = w (Fin.castAdd p i) := rfl

@[simp, grind =]
theorem botBlock_apply {m p : ℕ} (w : Fin (m + p) → ℝ) (i : Fin p) :
    botBlock w i = w (Fin.natAdd m i) := rfl

/-- Coordinate evaluation of `Fin.append a b` on the top block `k.1 < m`. -/
theorem append_apply_lt {m p : ℕ} (a : Fin m → ℝ) (b : Fin p → ℝ) {k : Fin (m + p)}
    (hk : k.1 < m) : Fin.append a b k = a ⟨k.1, hk⟩ :=
  have hk_eq : k = Fin.castAdd p ⟨k.1, hk⟩ := Fin.ext rfl
  (congrArg (Fin.append a b) hk_eq).trans (Fin.append_left a b ⟨k.1, hk⟩)

/-- Coordinate evaluation of `Fin.append a b` on the bottom block `m ≤ k.1`. -/
theorem append_apply_ge {m p : ℕ} (a : Fin m → ℝ) (b : Fin p → ℝ) {k : Fin (m + p)}
    (hk : m ≤ k.1) : Fin.append a b k = b ⟨k.1 - m, by omega⟩ :=
  have hk_eq : k = Fin.natAdd m ⟨k.1 - m, by omega⟩ :=
    Fin.ext (by simp only [Fin.val_natAdd]; omega)
  (congrArg (Fin.append a b) hk_eq).trans (Fin.append_right a b ⟨k.1 - m, by omega⟩)

/-- Addition distributes over `Fin.append`. -/
theorem append_add {m p : ℕ} (a₁ a₂ : Fin m → ℝ) (b₁ b₂ : Fin p → ℝ) :
    Fin.append a₁ b₁ + Fin.append a₂ b₂ = Fin.append (a₁ + a₂) (b₁ + b₂) := by
  ext k
  by_cases hk : k.1 < m
  · simp [append_apply_lt, hk]
  · have hge : m ≤ k.1 := not_lt.mp hk
    simp [append_apply_ge _ _ hge]

/-- Subtraction distributes over `Fin.append`. -/
theorem append_sub {m p : ℕ} (a₁ a₂ : Fin m → ℝ) (b₁ b₂ : Fin p → ℝ) :
    Fin.append a₁ b₁ - Fin.append a₂ b₂ = Fin.append (a₁ - a₂) (b₁ - b₂) := by
  ext k
  by_cases hk : k.1 < m
  · simp [append_apply_lt, hk]
  · have hge : m ≤ k.1 := not_lt.mp hk
    simp [append_apply_ge _ _ hge]

/-- Scalar multiplication distributes over `Fin.append`. -/
theorem append_smul {m p : ℕ} (c : ℝ) (a : Fin m → ℝ) (b : Fin p → ℝ) :
    c • Fin.append a b = Fin.append (c • a) (c • b) := by
  ext k
  by_cases hk : k.1 < m
  · simp [append_apply_lt, hk]
  · have hge : m ≤ k.1 := not_lt.mp hk
    simp [append_apply_ge _ _ hge]

@[simp, grind =]
theorem topBlock_append {m p : ℕ} (a : Fin m → ℝ) (b : Fin p → ℝ) :
    topBlock (Fin.append a b) = a := by
  ext i
  exact Fin.append_left a b i

@[simp, grind =]
theorem botBlock_append {m p : ℕ} (a : Fin m → ℝ) (b : Fin p → ℝ) :
    botBlock (Fin.append a b) = b := by
  ext i
  exact Fin.append_right a b i

/-- Reassembling `topBlock w` and `botBlock w` via `Fin.append` recovers `w`. -/
theorem append_topBlock_botBlock {m p : ℕ} (w : Fin (m + p) → ℝ) :
    Fin.append (topBlock w) (botBlock w) = w := by
  ext k
  by_cases hk : k.1 < m
  · rw [append_apply_lt _ _ hk, topBlock_apply]
    exact congrArg w (Fin.ext rfl)
  · have hge : m ≤ k.1 := not_lt.mp hk
    rw [append_apply_ge _ _ hge, botBlock_apply]
    exact congrArg w (Fin.ext (by simp; omega))

@[simp, grind =]
theorem topBlock_add {m p : ℕ} (w₁ w₂ : Fin (m + p) → ℝ) :
    topBlock (w₁ + w₂) = topBlock w₁ + topBlock w₂ := rfl

@[simp, grind =]
theorem topBlock_sub {m p : ℕ} (w₁ w₂ : Fin (m + p) → ℝ) :
    topBlock (w₁ - w₂) = topBlock w₁ - topBlock w₂ := rfl

@[simp, grind =]
theorem topBlock_smul {m p : ℕ} (c : ℝ) (w : Fin (m + p) → ℝ) :
    topBlock (c • w) = c • topBlock w := rfl

@[simp, grind =]
theorem botBlock_add {m p : ℕ} (w₁ w₂ : Fin (m + p) → ℝ) :
    botBlock (w₁ + w₂) = botBlock w₁ + botBlock w₂ := rfl

@[simp, grind =]
theorem botBlock_sub {m p : ℕ} (w₁ w₂ : Fin (m + p) → ℝ) :
    botBlock (w₁ - w₂) = botBlock w₁ - botBlock w₂ := rfl

@[simp, grind =]
theorem botBlock_smul {m p : ℕ} (c : ℝ) (w : Fin (m + p) → ℝ) :
    botBlock (c • w) = c • botBlock w := rfl

/-- Top block slice of `(stackRows A L) *ᵥ v` equals `A *ᵥ v`. -/
theorem topBlock_stackRows_mulVec {m p n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin p) (Fin n) ℝ) (v : Fin n → ℝ) :
    topBlock (Matrix.stackRows A L *ᵥ v) = A *ᵥ v := by
  rw [Matrix.stackRows_mulVec, topBlock_append]

/-- Bottom block slice of `(stackRows A L) *ᵥ v` equals `L *ᵥ v`. -/
theorem botBlock_stackRows_mulVec {m p n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin p) (Fin n) ℝ) (v : Fin n → ℝ) :
    botBlock (Matrix.stackRows A L *ᵥ v) = L *ᵥ v := by
  rw [Matrix.stackRows_mulVec, botBlock_append]

/-- Top block selector `(I_m, 0_{m × p})` of size `m × (m + p)`. -/
def projTopMatrix (m p : ℕ) : Matrix (Fin m) (Fin (m + p)) ℝ :=
  Matrix.of fun i j ↦ if (j : ℕ) = (i : ℕ) then 1 else 0

/-- Bottom block selector `(0_{p × m}, I_p)` of size `p × (m + p)`. -/
def projBotMatrix (m p : ℕ) : Matrix (Fin p) (Fin (m + p)) ℝ :=
  Matrix.of fun i j ↦ if (j : ℕ) = m + (i : ℕ) then 1 else 0

/-- Definitional expansion of `projTopMatrix`. -/
theorem projTopMatrix_def (m p : ℕ) :
    projTopMatrix m p =
      Matrix.of fun (i : Fin m) (j : Fin (m + p)) ↦ if (j : ℕ) = (i : ℕ) then 1 else 0 := rfl

/-- Definitional expansion of `projBotMatrix`. -/
theorem projBotMatrix_def (m p : ℕ) :
    projBotMatrix m p =
      Matrix.of fun (i : Fin p) (j : Fin (m + p)) ↦
        if (j : ℕ) = m + (i : ℕ) then 1 else 0 := rfl

@[simp, grind =]
theorem projTopMatrix_mulVec {m p : ℕ} (w : Fin (m + p) → ℝ) :
    projTopMatrix m p *ᵥ w = topBlock w := by
  ext i
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (Fin.castAdd p i)]
  · simp [projTopMatrix]
  · intro j _ hj
    have hne : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hj (Fin.ext (by simpa using h))
    simp [projTopMatrix, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

@[simp, grind =]
theorem projBotMatrix_mulVec {m p : ℕ} (w : Fin (m + p) → ℝ) :
    projBotMatrix m p *ᵥ w = botBlock w := by
  ext i
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (Fin.natAdd m i)]
  · simp [projBotMatrix]
  · intro j _ hj
    have hne : (j : ℕ) ≠ m + (i : ℕ) := fun h ↦ hj (Fin.ext (by simpa using h))
    simp [projBotMatrix, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Left-multiplying `colsMatrix v` by `projTopMatrix m p` slices each column to `topBlock`. -/
theorem projTopMatrix_mul_colsMatrix {m p k : ℕ} (v : Fin k → (Fin (m + p) → ℝ)) :
    projTopMatrix m p * colsMatrix v = colsMatrix fun j ↦ topBlock (v j) := by
  simp [mul_colsMatrix]

/-- Left-multiplying `colsMatrix v` by `projBotMatrix m p` slices each column to `botBlock`. -/
theorem projBotMatrix_mul_colsMatrix {m p k : ℕ} (v : Fin k → (Fin (m + p) → ℝ)) :
    projBotMatrix m p * colsMatrix v = colsMatrix fun j ↦ botBlock (v j) := by
  simp [mul_colsMatrix]

/-- Reassembling the top and bottom block column slices recovers `colsMatrix v`. -/
theorem stackRows_colsMatrix_topBlock_botBlock {m p k : ℕ}
    (v : Fin k → (Fin (m + p) → ℝ)) :
    Matrix.stackRows (colsMatrix fun j ↦ topBlock (v j))
        (colsMatrix fun j ↦ botBlock (v j)) =
      colsMatrix v := by
  ext i j
  rw [Matrix.stackRows_apply, colsMatrix_apply]
  by_cases hi : i.1 < m
  · simp only [hi, ↓reduceDIte, colsMatrix_apply, topBlock_apply]
    exact congrArg (v j) (Fin.ext rfl)
  · simp only [hi, ↓reduceDIte, colsMatrix_apply, botBlock_apply]
    exact congrArg (v j) (Fin.ext (by simp; omega))

/-- Transpose of `(stackRows Q_A Q_L)` acting on a zero-padded vector `Fin.append u 0` equals
`Q_Aᵀ *ᵥ u`. -/
theorem transpose_stackRows_mulVec_zero_bot {m p n : ℕ}
    (Q_A : Matrix (Fin m) (Fin n) ℝ) (Q_L : Matrix (Fin p) (Fin n) ℝ) (u : Fin m → ℝ) :
    (Matrix.stackRows Q_A Q_L)ᵀ *ᵥ Fin.append u (0 : Fin p → ℝ) = Q_Aᵀ *ᵥ u := by
  ext j
  simp only [Matrix.mulVec, Matrix.transpose_apply, Matrix.stackRows_apply]
  dsimp only [dotProduct]
  rw [← Equiv.sum_comp finSumFinEquiv]
  simp only [Fintype.sum_sum_type, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
    Fin.val_castAdd, Fin.is_lt, ↓reduceDIte, Fin.append_left, Fin.val_natAdd,
    show ∀ x : Fin p, ¬ m + x.1 < m from fun x ↦ by omega, Fin.append_right,
    Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]

/-- Transpose of `(stackRows Q_A Q_L)` acting on `colsMatrix (fun j ↦ Fin.append (u j) 0)` equals
`Q_Aᵀ * colsMatrix u`. -/
theorem transpose_stackRows_mul_colsMatrix_zero_bot {m p n k : ℕ}
    (Q_A : Matrix (Fin m) (Fin n) ℝ) (Q_L : Matrix (Fin p) (Fin n) ℝ)
    (u : Fin k → (Fin m → ℝ)) :
    (Matrix.stackRows Q_A Q_L)ᵀ *
        colsMatrix (fun j ↦ Fin.append (u j) (0 : Fin p → ℝ)) =
      Q_Aᵀ * colsMatrix u := by
  rw [mul_colsMatrix, mul_colsMatrix]
  congr 1
  funext j
  exact transpose_stackRows_mulVec_zero_bot Q_A Q_L (u j)

/-- Euclidean 2-norm squared equals `dotProduct v v`. -/
theorem norm_toLp_sq_eq_dotProduct {d : ℕ} (v : Fin d → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = dotProduct v v := by
  rw [EuclideanSpace.norm_sq_eq, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

/-- Inner product of `WithLp.toLp 2` vectors equals `dotProduct`. -/
theorem inner_toLp_eq_dotProduct {d : ℕ} (u v : Fin d → ℝ) :
    ⟪(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d)), WithLp.toLp 2 v⟫_ℝ = dotProduct u v := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]

/-- Dot product of concatenated vectors equals the sum of block dot products. -/
theorem dotProduct_append {m p : ℕ} (a₁ a₂ : Fin m → ℝ) (b₁ b₂ : Fin p → ℝ) :
    dotProduct (Fin.append a₁ b₁) (Fin.append a₂ b₂) =
      dotProduct a₁ a₂ + dotProduct b₁ b₂ := by
  rw [dotProduct, ← Equiv.sum_comp finSumFinEquiv]
  simp [Fintype.sum_sum_type, dotProduct]

/-- Squared Euclidean 2-norm of a concatenated vector equals the sum of block squared norms. -/
theorem norm_sq_append {m p : ℕ} (a : Fin m → ℝ) (b : Fin p → ℝ) :
    ‖WithLp.toLp 2 (Fin.append a b)‖ ^ 2 =
      ‖WithLp.toLp 2 a‖ ^ 2 + ‖WithLp.toLp 2 b‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [← Equiv.sum_comp finSumFinEquiv]
  simp [Fintype.sum_sum_type]

/-- Top-block Euclidean norm is at most full Euclidean norm. -/
theorem norm_topBlock_le {m p : ℕ} (w : Fin (m + p) → ℝ) :
    ‖WithLp.toLp 2 (topBlock w)‖ ≤ ‖WithLp.toLp 2 w‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hw := norm_sq_append (topBlock w) (botBlock w)
  rw [append_topBlock_botBlock] at hw
  linarith [sq_nonneg ‖WithLp.toLp 2 (botBlock w)‖]

/-- Bottom-block Euclidean norm is at most full Euclidean norm. -/
theorem norm_botBlock_le {m p : ℕ} (w : Fin (m + p) → ℝ) :
    ‖WithLp.toLp 2 (botBlock w)‖ ≤ ‖WithLp.toLp 2 w‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hw := norm_sq_append (topBlock w) (botBlock w)
  rw [append_topBlock_botBlock] at hw
  linarith [sq_nonneg ‖WithLp.toLp 2 (topBlock w)‖]

/-- Zero-padding on the bottom preserves the Euclidean 2-norm. -/
theorem norm_append_zero_bot {m p : ℕ} (a : Fin m → ℝ) :
    ‖WithLp.toLp 2 (Fin.append a (0 : Fin p → ℝ))‖ = ‖WithLp.toLp 2 a‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_append]
  have h0 : ‖WithLp.toLp 2 (0 : Fin p → ℝ)‖ = 0 := by simp
  rw [h0, zero_pow two_ne_zero, add_zero]

/-- An orthonormal-column matrix `Q` preserves dot products `dotProduct (Q *ᵥ x) (Q *ᵥ y)`. -/
theorem dotProduct_mulVec_of_isOrthonormalCols {m n : ℕ} {Q : Matrix (Fin m) (Fin n) ℝ}
    (hQ : Q.IsOrthonormalCols) (x y : Fin n → ℝ) :
    dotProduct (Q *ᵥ x) (Q *ᵥ y) = dotProduct x y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    Matrix.isOrthonormalCols_iff.mp hQ, Matrix.one_mulVec]

/-- An orthonormal-column matrix `Q` preserves Euclidean 2-norms on vectors. -/
theorem norm_mulVec_of_isOrthonormalCols {m n : ℕ} {Q : Matrix (Fin m) (Fin n) ℝ}
    (hQ : Q.IsOrthonormalCols) (x : Fin n → ℝ) :
    ‖WithLp.toLp 2 (Q *ᵥ x)‖ = ‖WithLp.toLp 2 x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_toLp_sq_eq_dotProduct, norm_toLp_sq_eq_dotProduct,
    dotProduct_mulVec_of_isOrthonormalCols hQ]

/-- Orthogonal projection `(Q * Qᵀ) *ᵥ g = g` whenever `g = Q *ᵥ z` and `Q.IsOrthonormalCols`. -/
theorem mulVec_transpose_mul_of_range {m n : ℕ} {Q : Matrix (Fin m) (Fin n) ℝ}
    (hQ : Q.IsOrthonormalCols) {g : Fin m → ℝ} {z : Fin n → ℝ} (hg : g = Q *ᵥ z) :
    (Q * Qᵀ) *ᵥ g = g := by
  rw [hg, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.isOrthonormalCols_iff.mp hQ,
    Matrix.mul_one]

end BlockVectors

/-! ### 3. Square Upper Bidiagonal Constructor and Gram Identities -/

section UpperBidiagOf

/-- Assemble an upper bidiagonal `k × k` matrix from diagonal `α` and superdiagonal `β`. -/
def upperBidiagOf {k : ℕ} (α β : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.upperBidiag α fun i : Fin (k - 1) ↦ β ⟨i.1, by omega⟩

/-- Definitional expansion of `upperBidiagOf`. -/
theorem upperBidiagOf_def {k : ℕ} (α β : Fin k → ℝ) :
    upperBidiagOf α β = Matrix.upperBidiag α fun i : Fin (k - 1) ↦ β ⟨i.1, by omega⟩ := rfl

theorem upperBidiagOf_isUpperBidiagonal {k : ℕ} (α β : Fin k → ℝ) :
    (upperBidiagOf α β).IsUpperBidiagonal :=
  Matrix.isUpperBidiagonal_upperBidiag _ _

theorem upperBidiagOf_isUpperTriangular {k : ℕ} (α β : Fin k → ℝ) :
    (upperBidiagOf α β).IsUpperTriangular := by
  intro i j hij
  exact upperBidiagOf_isUpperBidiagonal α β i j ⟨by have : j.1 < i.1 := hij; omega,
    by have : j.1 < i.1 := hij; omega⟩

@[simp]
theorem det_upperBidiagOf {k : ℕ} (α β : Fin k → ℝ) :
    (upperBidiagOf α β).det = ∏ i : Fin k, α i :=
  Matrix.det_upperBidiag _ _

theorem isUnit_upperBidiagOf_iff {k : ℕ} {α β : Fin k → ℝ} :
    IsUnit (upperBidiagOf α β) ↔ ∀ i : Fin k, α i ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, det_upperBidiagOf, isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, forall_true_left]

/-- Column `i` of `colsMatrix u * (upperBidiagOf α β)ᵀ`. -/
theorem colsMatrix_mul_upperBidiagOf_transpose_col {m k : ℕ} (u : Fin k → (Fin m → ℝ))
    (α β : Fin k → ℝ) (i : Fin k) :
    (colsMatrix u * (upperBidiagOf α β)ᵀ).col i =
      α i • u i + if h : i.1 + 1 < k then β i • u ⟨i.1 + 1, h⟩ else 0 := by
  ext r
  rw [Matrix.col_apply, Matrix.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  let β' : Fin (k - 1) → ℝ := fun t ↦ β ⟨t.1, by omega⟩
  by_cases hi : i.1 + 1 < k
  · let i' : Fin k := ⟨i.1 + 1, hi⟩
    have hne : i ≠ i' := fun h ↦ by have := congrArg Fin.val h; dsimp [i'] at this; omega
    have hsum : ∑ x : Fin k, colsMatrix u r x * (upperBidiagOf α β)ᵀ x i =
        colsMatrix u r i * (upperBidiagOf α β)ᵀ i i +
          colsMatrix u r i' * (upperBidiagOf α β)ᵀ i' i := by
      refine Finset.sum_eq_add i i' hne ?_ (fun h ↦ absurd (Finset.mem_univ i) h)
        (fun h ↦ absurd (Finset.mem_univ i') h)
      intro j _ ⟨hj1, hj2⟩
      have h1 : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hj1 (Fin.ext h)
      have h2 : (j : ℕ) ≠ (i : ℕ) + 1 := fun h ↦ hj2 (Fin.ext (by simpa [i'] using h))
      rw [Matrix.transpose_apply, upperBidiagOf_def,
        Matrix.upperBidiag_apply_of_ne α β' ⟨h1, h2⟩, mul_zero]
    rw [hsum]
    simp only [hi, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, colsMatrix_apply,
      Matrix.transpose_apply, upperBidiagOf_def, Matrix.upperBidiag_apply_self]
    rw [Matrix.upperBidiag_apply_of_eq_add_one α β' (show (i' : ℕ) = (i : ℕ) + 1 from rfl)]
    dsimp [β', i']
    ring
  · simp only [hi, ↓reduceDIte, Pi.zero_apply, add_zero]
    rw [Finset.sum_eq_single i]
    · simp only [colsMatrix_apply, Matrix.transpose_apply, upperBidiagOf_def,
        Matrix.upperBidiag_apply_self]
      ring
    · intro j _ hj
      have h1 : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hj (Fin.ext h)
      have h2 : (j : ℕ) ≠ (i : ℕ) + 1 := fun h ↦ hi (h ▸ j.2)
      rw [Matrix.transpose_apply, upperBidiagOf_def,
        Matrix.upperBidiag_apply_of_ne α β' ⟨h1, h2⟩, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h

/-- Column `i` of `colsMatrix u * upperBidiagOf α β`. -/
theorem colsMatrix_mul_upperBidiagOf_col {m k : ℕ} (u : Fin k → (Fin m → ℝ))
    (α β : Fin k → ℝ) (i : Fin k) :
    (colsMatrix u * upperBidiagOf α β).col i =
      α i • u i +
        if h : 0 < i.1 then β ⟨i.1 - 1, by omega⟩ • u ⟨i.1 - 1, by omega⟩ else 0 := by
  ext r
  rw [Matrix.col_apply, Matrix.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  let β' : Fin (k - 1) → ℝ := fun t ↦ β ⟨t.1, by omega⟩
  by_cases hi : 0 < i.1
  · let i' : Fin k := ⟨i.1 - 1, by omega⟩
    have hne : i' ≠ i := fun h ↦ by have := congrArg Fin.val h; dsimp [i'] at this; omega
    have hsum : ∑ x : Fin k, colsMatrix u r x * upperBidiagOf α β x i =
        colsMatrix u r i' * upperBidiagOf α β i' i +
          colsMatrix u r i * upperBidiagOf α β i i := by
      refine Finset.sum_eq_add i' i hne ?_ (fun h ↦ absurd (Finset.mem_univ i') h)
        (fun h ↦ absurd (Finset.mem_univ i) h)
      intro j _ ⟨hj1, hj2⟩
      have h1 : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hj2 (Fin.ext h.symm)
      have h2 : (i : ℕ) ≠ (j : ℕ) + 1 := fun h ↦ hj1 (Fin.ext (by dsimp [i']; omega))
      rw [upperBidiagOf_def, Matrix.upperBidiag_apply_of_ne α β' ⟨h1, h2⟩, mul_zero]
    rw [hsum]
    simp only [hi, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, colsMatrix_apply,
      upperBidiagOf_def, Matrix.upperBidiag_apply_self]
    rw [Matrix.upperBidiag_apply_of_eq_add_one α β' (show (i : ℕ) = (i' : ℕ) + 1 by
      dsimp [i']; omega)]
    dsimp [β', i']
    ring
  · simp only [hi, ↓reduceDIte, Pi.zero_apply, add_zero]
    rw [Finset.sum_eq_single i]
    · simp only [colsMatrix_apply, upperBidiagOf_def, Matrix.upperBidiag_apply_self]
      ring
    · intro j _ hj
      have h1 : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
      have h2 : (i : ℕ) ≠ (j : ℕ) + 1 := fun h ↦ hi (by omega)
      rw [upperBidiagOf_def, Matrix.upperBidiag_apply_of_ne α β' ⟨h1, h2⟩, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h

/-- Outer product `(Matrix.vecMulVec u (Pi.single ⟨k - 1, _⟩ 1)) * upperBidiagOf α β`. -/
theorem vecMulVec_single_last_mul_upperBidiagOf {m k : ℕ} (hk : 0 < k) (u : Fin m → ℝ)
    (α β : Fin k → ℝ) :
    Matrix.vecMulVec u (Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ (1 : ℝ)) *
        upperBidiagOf α β =
      α ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ •
        Matrix.vecMulVec u (Pi.single ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩ (1 : ℝ)) := by
  set last : Fin k := ⟨k - 1, Nat.sub_one_lt_of_lt hk⟩
  let β' : Fin (k - 1) → ℝ := fun t ↦ β ⟨t.1, by omega⟩
  ext r c
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single last]
  · simp only [Pi.single_eq_same, mul_one]
    by_cases hc : c = last
    · subst hc
      rw [upperBidiagOf_def, Matrix.upperBidiag_apply_self, Pi.single_eq_same, mul_one]
      ring
    · have hc1 : (c : ℕ) ≠ (last : ℕ) := fun h ↦ hc (Fin.ext h)
      have hc2 : (c : ℕ) ≠ (last : ℕ) + 1 := by dsimp [last]; omega
      rw [upperBidiagOf_def, Matrix.upperBidiag_apply_of_ne α β' ⟨hc1, hc2⟩,
        Pi.single_eq_of_ne hc, mul_zero, mul_zero]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj]
    simp
  · intro h; exact absurd (Finset.mem_univ last) h

/-- Off-diagonal entries of `(upperBidiagOf a b)ᵀ * upperBidiagOf a b`. -/
private theorem upperBidiagOf_transpose_mul_self_offDiag {k : ℕ} (a b : Fin k → ℝ)
    {r s : Fin k} (hrs : r ≠ s) :
    ((upperBidiagOf a b)ᵀ * upperBidiagOf a b) r s =
      if (s : ℕ) = (r : ℕ) + 1 then a r * b r
      else if (r : ℕ) = (s : ℕ) + 1 then a s * b s
      else 0 := by
  let b' : Fin (k - 1) → ℝ := fun t ↦ b ⟨t.1, by omega⟩
  rw [Matrix.mul_apply]
  by_cases h1 : (s : ℕ) = (r : ℕ) + 1
  · simp only [h1, ↓reduceIte]
    rw [Finset.sum_eq_single r]
    · simp only [Matrix.transpose_apply, upperBidiagOf_def, Matrix.upperBidiag_apply_self]
      rw [Matrix.upperBidiag_apply_of_eq_add_one a b' h1]
    · intro t _ htr
      have ht1 : (r : ℕ) ≠ (t : ℕ) := fun h ↦ htr (Fin.ext h.symm)
      by_cases ht2 : (r : ℕ) = (t : ℕ) + 1
      · have hs1 : (s : ℕ) ≠ (t : ℕ) := by omega
        have hs2 : (s : ℕ) ≠ (t : ℕ) + 1 := by omega
        rw [upperBidiagOf_def, Matrix.upperBidiag_apply_of_ne a b' ⟨hs1, hs2⟩, mul_zero]
      · rw [Matrix.transpose_apply, upperBidiagOf_def,
          Matrix.upperBidiag_apply_of_ne a b' ⟨ht1, ht2⟩, zero_mul]
    · intro h; exact absurd (Finset.mem_univ r) h
  · by_cases h2 : (r : ℕ) = (s : ℕ) + 1
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
      rw [Finset.sum_eq_single s]
      · simp only [Matrix.transpose_apply, upperBidiagOf_def, Matrix.upperBidiag_apply_self]
        rw [Matrix.upperBidiag_apply_of_eq_add_one a b' h2]
        dsimp [b']
        ring
      · intro t _ hts
        have ht1 : (s : ℕ) ≠ (t : ℕ) := fun h ↦ hts (Fin.ext h.symm)
        by_cases ht2 : (s : ℕ) = (t : ℕ) + 1
        · have hr1 : (r : ℕ) ≠ (t : ℕ) := by omega
          have hr2 : (r : ℕ) ≠ (t : ℕ) + 1 := by omega
          rw [Matrix.transpose_apply, upperBidiagOf_def,
            Matrix.upperBidiag_apply_of_ne a b' ⟨hr1, hr2⟩, zero_mul]
        · rw [upperBidiagOf_def, Matrix.upperBidiag_apply_of_ne a b' ⟨ht1, ht2⟩, mul_zero]
      · intro h; exact absurd (Finset.mem_univ s) h
    · simp only [h1, h2, ↓reduceIte]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have hne_val : (r : ℕ) ≠ (s : ℕ) := fun h ↦ hrs (Fin.ext h)
      by_cases htr : (r : ℕ) = (t : ℕ)
      · rw [upperBidiagOf_def, Matrix.upperBidiag_apply_of_ne a b'
          ⟨by omega, by omega⟩, mul_zero]
      · by_cases htr1 : (r : ℕ) = (t : ℕ) + 1
        · rw [upperBidiagOf_def, Matrix.upperBidiag_apply_of_ne a b'
            ⟨by omega, by omega⟩, mul_zero]
        · rw [Matrix.transpose_apply, upperBidiagOf_def,
            Matrix.upperBidiag_apply_of_ne a b' ⟨htr, htr1⟩, zero_mul]

/-- Entrywise cancellation of off-diagonal entries of `B_kᵀ * B_k + (Bhat_k * P)ᵀ * (Bhat_k * P)`
when `αhat i * βhat i = α i * β i`. -/
theorem upperBidiag_gram_offDiag_cancel {k : ℕ} (α β αhat βhat : Fin k → ℝ)
    (hcouple : ∀ i : Fin k, αhat i * βhat i = α i * β i) {i j : Fin k} (hij : i ≠ j) :
    ((upperBidiagOf α β)ᵀ * upperBidiagOf α β +
      (upperBidiagOf αhat βhat * Matrix.gkSignMatrix k ℝ)ᵀ *
        (upperBidiagOf αhat βhat * Matrix.gkSignMatrix k ℝ)) i j = 0 := by
  let Bhat := upperBidiagOf αhat βhat
  let P := Matrix.gkSignMatrix k ℝ
  have hPconj : ((Bhat * P)ᵀ * (Bhat * P)) i j =
      (-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (j : ℕ) * (Bhatᵀ * Bhat) i j := by
    have hmul : (Bhat * P)ᵀ * (Bhat * P) = P * (Bhatᵀ * Bhat) * P := by
      rw [Matrix.transpose_mul, show Pᵀ = P from Matrix.gkSignMatrix_transpose k ℝ]
      simp only [Matrix.mul_assoc]
    rw [hmul, show P = Matrix.diagonal fun t : Fin k ↦ (-1 : ℝ) ^ (t : ℕ) from
        Matrix.gkSignMatrix_def k ℝ,
      Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring
  rw [Matrix.add_apply, upperBidiagOf_transpose_mul_self_offDiag α β hij, hPconj,
    upperBidiagOf_transpose_mul_self_offDiag αhat βhat hij]
  by_cases h1 : (j : ℕ) = (i : ℕ) + 1
  · simp only [h1, ↓reduceIte, pow_succ]
    have hpow : (-1 : ℝ) ^ (i : ℕ) * ((-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ)) = -1 := by
      calc (-1 : ℝ) ^ (i : ℕ) * ((-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ))
          = ((-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (i : ℕ)) * (-1) := by ring
        _ = (-1 : ℝ) ^ ((i : ℕ) + (i : ℕ)) * (-1) := by rw [pow_add]
        _ = 1 * (-1) := by rw [Even.neg_one_pow ⟨(i : ℕ), rfl⟩]
        _ = -1 := by norm_num
    calc α i * β i + (-1 : ℝ) ^ (i : ℕ) * ((-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ)) *
            (αhat i * βhat i)
        = α i * β i + (-1) * (αhat i * βhat i) := by rw [hpow]
      _ = 0 := by linarith [hcouple i]
  · by_cases h2 : (i : ℕ) = (j : ℕ) + 1
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
      have hpow : (-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (j : ℕ) = -1 := by
        rw [h2, pow_succ, mul_assoc, mul_comm (-1 : ℝ) ((-1 : ℝ) ^ (j : ℕ)), ← mul_assoc,
          ← pow_add, Even.neg_one_pow ⟨(j : ℕ), rfl⟩, one_mul]
      calc α j * β j + (-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (j : ℕ) * (αhat j * βhat j)
          = α j * β j + (-1) * (αhat j * βhat j) := by rw [hpow]
        _ = 0 := by linarith [hcouple j]
    · simp [h1, h2]

end UpperBidiagOf

end Papers.arxiv_2303_06943
