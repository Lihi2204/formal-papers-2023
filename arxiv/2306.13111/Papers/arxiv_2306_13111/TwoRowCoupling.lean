module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Balan, Efstratios Tsoukanis,
   "Relationships between the Phase Retrieval Problem and Permutation Invariant Embeddings",
   arXiv:2306.13111 (v1), https://arxiv.org/abs/2306.13111. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13111.Defs

/-!
# Two-Row Matrix Representation and Hadamard Coupling Identity

Row representation (`twoRowMatrix`, `rowVec`), $(\mathbb{R}, +, \min, \max)$ lattice identities,
$2 \times 2$ Hadamard coupling matrices (`hadamardDiffSumMatrix`, `hadamardReconMatrix`), Equation
(5), and the squared Frobenius norm difference formula for `betaRaw` from
`main.tex` (`arXiv:2306.13111v1`, §2 Proof of Theorem 3 lines
214–257 and Remark 8 Equation (5) lines 356–380) under standard Lean axioms.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2306_13111

/-! ### Two-row matrix representation `twoRowMatrix` and row extraction `rowVec` -/

/-- Two-row matrix $\begin{bmatrix} x_1^T \\ x_2^T \end{bmatrix} \in \mathbb{R}^{2 \times d}$
formed from vectors $x_1, x_2 \in \mathbb{R}^d$. -/
def twoRowMatrix {d : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin d)) : Matrix (Fin 2) (Fin d) ℝ :=
  Matrix.of ![fun j ↦ x₁ j, fun j ↦ x₂ j]

theorem twoRowMatrix_def {d : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    twoRowMatrix x₁ x₂ = Matrix.of ![fun j ↦ x₁ j, fun j ↦ x₂ j] := by rfl

@[simp, grind =]
theorem twoRowMatrix_apply {d : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin d)) (i : Fin 2) (j : Fin d) :
    twoRowMatrix x₁ x₂ i j = (![fun j ↦ x₁ j, fun j ↦ x₂ j] : Fin 2 → Fin d → ℝ) i j := by
  rfl

theorem twoRowMatrix_zero_apply {d : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    twoRowMatrix x₁ x₂ 0 j = x₁ j := by rfl

theorem twoRowMatrix_one_apply {d : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    twoRowMatrix x₁ x₂ 1 j = x₂ j := by rfl

@[simp]
theorem twoRowMatrix_zero_zero {d : ℕ} :
    twoRowMatrix (0 : EuclideanSpace ℝ (Fin d)) 0 = 0 := by
  ext i j
  fin_cases i <;> simp

theorem twoRowMatrix_sub {d : ℕ} (x₁ x₂ y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    twoRowMatrix (x₁ - y₁) (x₂ - y₂) = twoRowMatrix x₁ x₂ - twoRowMatrix y₁ y₂ := by
  ext i j
  fin_cases i <;> simp

theorem twoRowMatrix_add {d : ℕ} (x₁ x₂ y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    twoRowMatrix (x₁ + y₁) (x₂ + y₂) = twoRowMatrix x₁ x₂ + twoRowMatrix y₁ y₂ := by
  ext i j
  fin_cases i <;> simp

theorem twoRowMatrix_smul {d : ℕ} (c : ℝ) (x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    twoRowMatrix (c • x₁) (c • x₂) = c • twoRowMatrix x₁ x₂ := by
  ext i j
  fin_cases i <;> simp

/-- Extract row `i` of a $2 \times d$ real matrix `X` as a vector in `EuclideanSpace ℝ (Fin d)`. -/
def rowVec {d : ℕ} (X : Matrix (Fin 2) (Fin d) ℝ) (i : Fin 2) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (X i)

theorem rowVec_def {d : ℕ} (X : Matrix (Fin 2) (Fin d) ℝ) (i : Fin 2) :
    rowVec X i = WithLp.toLp 2 (X i) := by rfl

@[simp, grind =]
theorem rowVec_apply {d : ℕ} (X : Matrix (Fin 2) (Fin d) ℝ) (i : Fin 2) (j : Fin d) :
    rowVec X i j = X i j := by rfl

@[simp]
theorem rowVec_twoRowMatrix_zero {d : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    rowVec (twoRowMatrix x₁ x₂) 0 = x₁ := by
  ext j
  simp

@[simp]
theorem rowVec_twoRowMatrix_one {d : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    rowVec (twoRowMatrix x₁ x₂) 1 = x₂ := by
  ext j
  simp

@[simp]
theorem twoRowMatrix_rowVec {d : ℕ} (X : Matrix (Fin 2) (Fin d) ℝ) :
    twoRowMatrix (rowVec X 0) (rowVec X 1) = X := by
  ext i j
  fin_cases i <;> simp

@[simp]
theorem twoRowMatrix_inj {d : ℕ} {x₁ x₂ y₁ y₂ : EuclideanSpace ℝ (Fin d)} :
    twoRowMatrix x₁ x₂ = twoRowMatrix y₁ y₂ ↔ x₁ = y₁ ∧ x₂ = y₂ :=
  ⟨fun h ↦ ⟨by rw [← rowVec_twoRowMatrix_zero x₁ x₂, h, rowVec_twoRowMatrix_zero],
      by rw [← rowVec_twoRowMatrix_one x₁ x₂, h, rowVec_twoRowMatrix_one]⟩,
    fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩

/-- Squared Frobenius norm of a $2 \times d$ matrix decomposed into the squared Euclidean norms
of its two rows. -/
theorem frobenius_norm_sq_eq_rowVec {d : ℕ} (X : Matrix (Fin 2) (Fin d) ℝ) :
    ‖X‖ ^ 2 = ‖rowVec X 0‖ ^ 2 + ‖rowVec X 1‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast,
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  norm_num [Fin.sum_univ_two, EuclideanSpace.norm_sq_eq]

/-- Squared Frobenius norm of `twoRowMatrix x₁ x₂` equals `‖x₁‖ ^ 2 + ‖x₂‖ ^ 2`. -/
theorem frobenius_norm_sq_twoRowMatrix {d : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    ‖twoRowMatrix x₁ x₂‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_rowVec, rowVec_twoRowMatrix_zero, rowVec_twoRowMatrix_one]

/-- Left multiplication by `swapMatrix` swaps the two rows of `twoRowMatrix x₁ x₂`. -/
@[simp]
theorem swapMatrix_mul_twoRowMatrix {d : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    swapMatrix * twoRowMatrix x₁ x₂ = twoRowMatrix x₂ x₁ := by
  ext i j
  fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-! ### $(\mathbb{R}, +, \min, \max)$ lattice identities -/

/-- Lattice identity $|u - v| = \max(u, v) - \min(u, v)$ on $\mathbb{R}$. -/
theorem abs_sub_eq_max_sub_min (u v : ℝ) : |u - v| = max u v - min u v := by
  rcases le_total u v with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right h, min_eq_left h]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left h, min_eq_right h]

/-- Lattice identity $u + v = \max(u, v) + \min(u, v)$ on $\mathbb{R}$. -/
theorem add_eq_max_add_min (u v : ℝ) : u + v = max u v + min u v :=
  (max_add_min u v).symm

/-- Lattice identity $\max(u, v) = \frac{1}{2}(u + v + |u - v|)$ on $\mathbb{R}$. -/
theorem max_eq_half_add_add_abs_sub (u v : ℝ) :
    max u v = (1 / 2 : ℝ) * (u + v + |u - v|) := by
  rw [add_eq_max_add_min u v, abs_sub_eq_max_sub_min u v]
  ring

/-- Lattice identity $\min(u, v) = \frac{1}{2}(u + v - |u - v|)$ on $\mathbb{R}$. -/
theorem min_eq_half_add_sub_abs_sub (u v : ℝ) :
    min u v = (1 / 2 : ℝ) * (u + v - |u - v|) := by
  rw [add_eq_max_add_min u v, abs_sub_eq_max_sub_min u v]
  ring

/-- Squared absolute difference identity $(|u| - |v|)^2 = \min((u - v)^2, (u + v)^2)$. -/
theorem sq_abs_sub_abs_eq_min_sq (u v : ℝ) :
    (|u| - |v|) ^ 2 = min ((u - v) ^ 2) ((u + v) ^ 2) := by
  rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
  · rw [abs_of_nonneg hu, abs_of_nonneg hv, min_eq_left (by nlinarith)]
  · rw [abs_of_nonneg hu, abs_of_nonpos hv, sub_neg_eq_add, min_eq_right (by nlinarith)]
  · rw [abs_of_nonpos hu, abs_of_nonneg hv, min_eq_right (by nlinarith)]
    ring
  · rw [abs_of_nonpos hu, abs_of_nonpos hv, min_eq_left (by nlinarith)]
    ring

/-- Absolute difference identity $||u| - |v|| = \min(|u - v|, |u + v|)$. -/
theorem abs_abs_sub_abs_eq_min_abs (u v : ℝ) :
    |(|u| - |v|)| = min |u - v| |u + v| := by
  refine (sq_eq_sq₀ (abs_nonneg _) (le_min (abs_nonneg _) (abs_nonneg _))).mp ?_
  rw [sq_abs, sq_abs_sub_abs_eq_min_sq, ← sq_abs (u - v), ← sq_abs (u + v)]
  rcases le_total |u - v| |u + v| with h | h
  · rw [min_eq_left (pow_le_pow_left₀ (abs_nonneg _) h 2), min_eq_left h]
  · rw [min_eq_right (pow_le_pow_left₀ (abs_nonneg _) h 2), min_eq_right h]

/-! ### Hadamard coupling matrices and Equation (5) -/

/-- The $2 \times 2$ difference-sum Hadamard matrix
$\begin{bmatrix} 1 & -1 \\ 1 & 1 \end{bmatrix}$. -/
def hadamardDiffSumMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![1, 1]]

theorem hadamardDiffSumMatrix_def :
    hadamardDiffSumMatrix = Matrix.of ![![1, -1], ![1, 1]] := by rfl

@[simp, grind =]
theorem hadamardDiffSumMatrix_apply (i j : Fin 2) :
    hadamardDiffSumMatrix i j = (![![1, -1], ![1, 1]] : Matrix (Fin 2) (Fin 2) ℝ) i j := by rfl

/-- The $2 \times 2$ reconstruction Hadamard matrix
$\begin{bmatrix} 1 & 1 \\ -1 & 1 \end{bmatrix}$. -/
def hadamardReconMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![-1, 1]]

theorem hadamardReconMatrix_def :
    hadamardReconMatrix = Matrix.of ![![1, 1], ![-1, 1]] := by rfl

@[simp, grind =]
theorem hadamardReconMatrix_apply (i j : Fin 2) :
    hadamardReconMatrix i j = (![![1, 1], ![-1, 1]] : Matrix (Fin 2) (Fin 2) ℝ) i j := by rfl

@[simp]
theorem hadamardReconMatrix_mul_hadamardDiffSumMatrix :
    hadamardReconMatrix * hadamardDiffSumMatrix = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

@[simp]
theorem hadamardDiffSumMatrix_mul_hadamardReconMatrix :
    hadamardDiffSumMatrix * hadamardReconMatrix = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma twoRowMatrix_mul_apply_zero {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) (k : Fin D) :
    (twoRowMatrix x₁ x₂ * A) 0 k = ⟪x₁, Matrix.frameCol A k⟫_ℝ := by
  simp [Matrix.mul_apply, PiLp.inner_apply, mul_comm]

private lemma twoRowMatrix_mul_apply_one {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) (k : Fin D) :
    (twoRowMatrix x₁ x₂ * A) 1 k = ⟪x₂, Matrix.frameCol A k⟫_ℝ := by
  simp [Matrix.mul_apply, PiLp.inner_apply, mul_comm]

theorem betaRaw_twoRowMatrix_zero_apply {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) (k : Fin D) :
    betaRaw A (twoRowMatrix x₁ x₂) 0 k =
      max ⟪x₁, Matrix.frameCol A k⟫_ℝ ⟪x₂, Matrix.frameCol A k⟫_ℝ := by
  rw [betaRaw_apply, sortDescVec_two_zero, twoRowMatrix_mul_apply_zero,
    twoRowMatrix_mul_apply_one]

theorem betaRaw_twoRowMatrix_one_apply {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) (k : Fin D) :
    betaRaw A (twoRowMatrix x₁ x₂) 1 k =
      min ⟪x₁, Matrix.frameCol A k⟫_ℝ ⟪x₂, Matrix.frameCol A k⟫_ℝ := by
  rw [betaRaw_apply, sortDescVec_two_one, twoRowMatrix_mul_apply_zero,
    twoRowMatrix_mul_apply_one]

/-- Left multiplication of `betaRaw A (twoRowMatrix x₁ x₂)` by `hadamardDiffSumMatrix` decouples
into the phaseless difference $\alpha_A(x_1 - x_2)$ and linear sum $T_A(x_1 + x_2)$. -/
theorem hadamardDiffSumMatrix_mul_betaRaw {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    hadamardDiffSumMatrix * betaRaw A (twoRowMatrix x₁ x₂) =
      twoRowMatrix (alphaRaw A (x₁ - x₂)) (analysisOp A (x₁ + x₂)) := by
  ext i k
  fin_cases i
  · change (hadamardDiffSumMatrix * betaRaw A (twoRowMatrix x₁ x₂)) 0 k =
      twoRowMatrix (alphaRaw A (x₁ - x₂)) (analysisOp A (x₁ + x₂)) 0 k
    simp [Matrix.mul_apply, Fin.sum_univ_two, PiLp.inner_apply, mul_comm,
      ← sub_eq_add_neg, ← abs_sub_eq_max_sub_min, inner_sub_left]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, PiLp.inner_apply, mul_comm]

/-- Equation (5): explicit Hadamard coupling representation
$$\beta_A \begin{bmatrix} x_1^T \\ x_2^T \end{bmatrix} = \frac{1}{2}
\begin{bmatrix} 1 & 1 \\ -1 & 1 \end{bmatrix}
\begin{bmatrix} \alpha_A(x_1 - x_2)^T \\ T_A(x_1 + x_2)^T \end{bmatrix}.$$ -/
theorem betaRaw_twoRowMatrix_eq {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    betaRaw A (twoRowMatrix x₁ x₂) =
      (1 / 2 : ℝ) •
        (hadamardReconMatrix *
          twoRowMatrix (alphaRaw A (x₁ - x₂)) (analysisOp A (x₁ + x₂))) := by
  have h := congrArg (hadamardReconMatrix * ·) (hadamardDiffSumMatrix_mul_betaRaw A x₁ x₂)
  rw [← Matrix.mul_assoc, hadamardReconMatrix_mul_hadamardDiffSumMatrix, Matrix.smul_mul,
    Matrix.one_mul] at h
  rw [← h, smul_smul]
  norm_num

private lemma hadamardReconMatrix_mul_twoRowMatrix {d : ℕ}
    (u v : EuclideanSpace ℝ (Fin d)) :
    hadamardReconMatrix * twoRowMatrix u v = twoRowMatrix (u + v) (-u + v) := by
  ext i j
  fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma norm_sq_add_add_norm_sq_neg_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : E) :
    ‖u + v‖ ^ 2 + ‖-u + v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  rw [neg_add_eq_sub, norm_add_sq_real, norm_sub_sq_real, real_inner_comm v u]
  ring

/-- Squared Frobenius norm of the difference of two `betaRaw` outputs on two-row matrices
decouples into the squared Euclidean norms of $\alpha_A(x_1 - x_2) - \alpha_A(y_1 - y_2)$ and
$T_A(x_1 + x_2 - y_1 - y_2)$. -/
theorem frobenius_norm_sq_betaRaw_sub_twoRowMatrix {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ)
    (x₁ x₂ y₁ y₂ : EuclideanSpace ℝ (Fin d)) :
    ‖betaRaw A (twoRowMatrix x₁ x₂) - betaRaw A (twoRowMatrix y₁ y₂)‖ ^ 2 =
      (1 / 2 : ℝ) *
        (‖alphaRaw A (x₁ - x₂) - alphaRaw A (y₁ - y₂)‖ ^ 2 +
          ‖analysisOp A (x₁ + x₂ - y₁ - y₂)‖ ^ 2) := by
  set u := alphaRaw A (x₁ - x₂) - alphaRaw A (y₁ - y₂)
  set v := analysisOp A (x₁ + x₂ - y₁ - y₂)
  have hv : analysisOp A (x₁ + x₂) - analysisOp A (y₁ + y₂) = v := by
    rw [← map_sub]
    congr 1
    abel
  have hdiff : betaRaw A (twoRowMatrix x₁ x₂) - betaRaw A (twoRowMatrix y₁ y₂) =
      (1 / 2 : ℝ) • twoRowMatrix (u + v) (-u + v) := by
    rw [betaRaw_twoRowMatrix_eq A x₁ x₂, betaRaw_twoRowMatrix_eq A y₁ y₂, ← smul_sub,
      ← Matrix.mul_sub, ← twoRowMatrix_sub, hv, hadamardReconMatrix_mul_twoRowMatrix]
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
    frobenius_norm_sq_twoRowMatrix, norm_sq_add_add_norm_sq_neg_add]
  ring

/-- Squared Frobenius norm of `betaRaw A X - betaRaw A Y` expressed in terms of the row vectors
of `X` and `Y`. -/
theorem frobenius_norm_sq_betaRaw_sub {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ)
    (X Y : Matrix (Fin 2) (Fin d) ℝ) :
    ‖betaRaw A X - betaRaw A Y‖ ^ 2 =
      (1 / 2 : ℝ) *
        (‖alphaRaw A (rowVec X 0 - rowVec X 1) - alphaRaw A (rowVec Y 0 - rowVec Y 1)‖ ^ 2 +
          ‖analysisOp A (rowVec X 0 + rowVec X 1 - rowVec Y 0 - rowVec Y 1)‖ ^ 2) := by
  conv_lhs => rw [← twoRowMatrix_rowVec X, ← twoRowMatrix_rowVec Y]
  exact frobenius_norm_sq_betaRaw_sub_twoRowMatrix A
    (rowVec X 0) (rowVec X 1) (rowVec Y 0) (rowVec Y 1)

end Papers.arxiv_2306_13111
