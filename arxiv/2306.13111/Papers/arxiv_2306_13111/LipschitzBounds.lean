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

public import PaperLib.Analysis.InnerProductSpace.PhaseRetrieval.Basic
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Papers.arxiv_2306_13111.Defs
public import Papers.arxiv_2306_13111.TwoRowCoupling

/-!
# Optimal Bi-Lipschitz Bounds for Phase Retrieval and Permutation-Invariant Embeddings

Explicit optimal lower and upper Lipschitz constants $A_0$ and $B_0$ for the real phaseless
encoder $\alpha_A : \widehat{\mathbb{R}^d} \to \mathbb{R}^D$ and the two-row column-sorting
encoder $\beta_A : \widehat{\mathbb{R}^{2 \times d}} \to \mathbb{R}^{2 \times D}$, frame-bound
and spectral-norm equivalences, and global bi-Lipschitz and stable phase-retrieval theorems
from `main.tex` (`arXiv:2306.13111v1`, §2 Equation (9) and
Theorem 10, lines 418–433, 459–485, 494–534) under standard Lean axioms.
-/

public section

noncomputable section

open PaperLib
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2306_13111

/-! ### Column submatrices, singular values, and frame Rayleigh bounds -/

/-- The column-indexed submatrix $A[J] \in \mathbb{R}^{d \times |J|}$ obtained by restricting the
columns of `A : Matrix (Fin d) (Fin D) ℝ` to `J : Finset (Fin D)`. -/
@[expose] def colSubmatrix {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ) (J : Finset (Fin D)) :
    Matrix (Fin d) J ℝ :=
  A.submatrix id Subtype.val

theorem colSubmatrix_def {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ) (J : Finset (Fin D)) :
    colSubmatrix A J = A.submatrix id Subtype.val := rfl

@[simp, grind =]
theorem colSubmatrix_apply {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ) (J : Finset (Fin D))
    (i : Fin d) (j : J) : colSubmatrix A J i j = A i j.1 := rfl

/-- Each column vector of `colSubmatrix A J` coincides with the corresponding column of `A`. -/
@[simp]
theorem frameCol_colSubmatrix {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ) (J : Finset (Fin D))
    (j : J) : Matrix.frameCol (colSubmatrix A J) j = Matrix.frameCol A j.1 := by
  ext i; simp

/-- The range of `Matrix.frameCol (colSubmatrix A J)` equals the image of `J` under
`Matrix.frameCol A`. -/
theorem range_frameCol_colSubmatrix {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ)
    (J : Finset (Fin D)) :
    Set.range (Matrix.frameCol (colSubmatrix A J)) = Matrix.frameCol A '' (J : Set (Fin D)) := by
  ext x; simp [frameCol_colSubmatrix]

/-- Sum of squared inner products against the columns of `colSubmatrix A J` equals the finset sum
over `J`. -/
theorem sum_inner_frameCol_colSubmatrix_sq {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ)
    (J : Finset (Fin D)) (x : EuclideanSpace ℝ (Fin d)) :
    (∑ j : J, ⟪x, Matrix.frameCol (colSubmatrix A J) j⟫_ℝ ^ 2) =
      ∑ k ∈ J, ⟪x, Matrix.frameCol A k⟫_ℝ ^ 2 := by
  simp_rw [frameCol_colSubmatrix]
  exact Finset.sum_coe_sort J fun k ↦ ⟪x, Matrix.frameCol A k⟫_ℝ ^ 2

/-- The largest singular value $\sigma_1(M)$ of a $d \times |\kappa|$ real matrix `M`, given by
`Matrix.singularValue M 0`. -/
@[expose] def topSingularValue {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix (Fin d) κ ℝ) : ℝ :=
  Matrix.singularValue M 0

theorem topSingularValue_def {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix (Fin d) κ ℝ) :
    topSingularValue M = Matrix.singularValue M 0 := rfl

/-- The largest singular value `topSingularValue M` coincides with `Matrix.spectralNorm M`. -/
theorem topSingularValue_eq_spectralNorm {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix (Fin d) κ ℝ) :
    topSingularValue M = Matrix.spectralNorm M :=
  Matrix.singularValue_zero_eq_spectralNorm M

/-- The $d$-th singular value $\sigma_d(M)$ of a $d \times |\kappa|$ real matrix `M`, given for
$d \ge 1$ by `Matrix.singularValue M (d - 1)`. -/
@[expose] def dthSingularValue {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix (Fin d) κ ℝ) : ℝ :=
  Matrix.singularValue M (d - 1)

theorem dthSingularValue_def {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix (Fin d) κ ℝ) :
    dthSingularValue M = Matrix.singularValue M (d - 1) := rfl

/-- The largest singular value $\sigma_1(M)$ is nonnegative. -/
theorem topSingularValue_nonneg {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix (Fin d) κ ℝ) : 0 ≤ topSingularValue M :=
  Matrix.singularValue_nonneg M 0

/-- The $d$-th singular value $\sigma_d(M)$ is nonnegative. -/
theorem dthSingularValue_nonneg {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix (Fin d) κ ℝ) : 0 ≤ dthSingularValue M :=
  Matrix.singularValue_nonneg M (d - 1)

/-- Monotonicity $\sigma_d(M) \le \sigma_1(M)$ between the $d$-th and largest singular values. -/
theorem dthSingularValue_le_topSingularValue {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix (Fin d) κ ℝ) : dthSingularValue M ≤ topSingularValue M :=
  Matrix.singularValue_antitone M (Nat.zero_le (d - 1))

/-- The initial singular value of $M^T$ equals `topSingularValue M`. -/
theorem topSingularValue_eq_singularValues_transpose {d : ℕ} {κ : Type*} [Fintype κ]
    [DecidableEq κ] (M : Matrix (Fin d) κ ℝ) :
    (Matrix.toEuclideanLin Mᵀ).singularValues 0 = topSingularValue M := by
  rw [topSingularValue_def, ← Matrix.singularValue_transpose M 0, Matrix.singularValue_def]

/-- The $(d - 1)$-indexed singular value of $M^T$ equals `dthSingularValue M`. -/
theorem dthSingularValue_eq_singularValues_transpose {d : ℕ} {κ : Type*} [Fintype κ]
    [DecidableEq κ] (M : Matrix (Fin d) κ ℝ) :
    (Matrix.toEuclideanLin Mᵀ).singularValues (d - 1) = dthSingularValue M := by
  rw [dthSingularValue_def, ← Matrix.singularValue_transpose M (d - 1), Matrix.singularValue_def]

private lemma toEuclideanLin_transpose_apply {d : ℕ} {κ : Type*}
    (M : Matrix (Fin d) κ ℝ) (x : EuclideanSpace ℝ (Fin d)) (j : κ) :
    Matrix.toEuclideanLin Mᵀ x j = ⟪x, Matrix.frameCol M j⟫_ℝ := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.inner_apply]

/-- Squared Euclidean norm of `Matrix.toEuclideanLin Mᵀ x` as the sum of squared inner products
against the columns of `M`. -/
theorem norm_toEuclideanLin_transpose_sq {d : ℕ} {κ : Type*} [Fintype κ]
    (M : Matrix (Fin d) κ ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.toEuclideanLin Mᵀ x‖ ^ 2 = ∑ j : κ, ⟪x, Matrix.frameCol M j⟫_ℝ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [toEuclideanLin_transpose_apply, Real.norm_eq_abs, sq_abs]

/-- Norm upper bound $\|M^T x\| \le \sigma_1(M) \|x\|$ for every vector $x \in \mathbb{R}^d$. -/
theorem norm_toEuclideanLin_transpose_le {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix (Fin d) κ ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.toEuclideanLin Mᵀ x‖ ≤ topSingularValue M * ‖x‖ := by
  rw [topSingularValue_eq_spectralNorm, ← Matrix.spectralNorm_transpose M]
  exact Matrix.norm_toEuclideanLin_le_spectralNorm Mᵀ x

/-- Quadratic-form upper Rayleigh bound $\sum_j \langle x, m_j \rangle^2 \le \sigma_1(M)^2 \|x\|^2$
for the columns of `M`. -/
theorem sum_inner_frameCol_sq_le_topSingularValue_sq {d : ℕ} {κ : Type*} [Fintype κ]
    [DecidableEq κ] (M : Matrix (Fin d) κ ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (∑ j : κ, ⟪x, Matrix.frameCol M j⟫_ℝ ^ 2) ≤ topSingularValue M ^ 2 * ‖x‖ ^ 2 := by
  rw [← norm_toEuclideanLin_transpose_sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_transpose_le M x) 2

/-- Upper frame bound equivalence for nonnegative `B`: $B$ is an upper frame bound for the
columns of `A` if and only if $\sigma_1(A)^2 \le B$. -/
theorem sum_inner_frameCol_sq_le_iff_topSingularValue_sq_le_of_nonneg {d D : ℕ}
    (A : Matrix (Fin d) (Fin D) ℝ) {B : ℝ} (hB : 0 ≤ B) :
    (∀ x : EuclideanSpace ℝ (Fin d),
        ∑ k : Fin D, ⟪x, Matrix.frameCol A k⟫_ℝ ^ 2 ≤ B * ‖x‖ ^ 2) ↔
      topSingularValue A ^ 2 ≤ B := by
  constructor
  · intro h
    have hnorm : ∀ x : EuclideanSpace ℝ (Fin d),
        ‖Matrix.toEuclideanLin Aᵀ x‖ ≤ √B * ‖x‖ := by
      intro x
      have hsq : ‖Matrix.toEuclideanLin Aᵀ x‖ ^ 2 ≤ (√B * ‖x‖) ^ 2 := by
        rw [norm_toEuclideanLin_transpose_sq, mul_pow, Real.sq_sqrt hB]
        exact h x
      exact (pow_le_pow_iff_left₀ (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg B) (norm_nonneg x)) two_ne_zero).mp hsq
    have hspec : topSingularValue A ≤ √B := by
      rw [topSingularValue_eq_spectralNorm, ← Matrix.spectralNorm_transpose A]
      exact (Matrix.spectralNorm_le_iff (Real.sqrt_nonneg B)).mpr hnorm
    have hpow := pow_le_pow_left₀ (topSingularValue_nonneg A) hspec 2
    rwa [Real.sq_sqrt hB] at hpow
  · intro hAB x
    exact (sum_inner_frameCol_sq_le_topSingularValue_sq A x).trans
      (mul_le_mul_of_nonneg_right hAB (sq_nonneg ‖x‖))

/-- Upper frame bound equivalence when $d \ge 1$: $B$ is an upper frame bound for the columns of
`A` if and only if $\sigma_1(A)^2 \le B$. -/
theorem sum_inner_frameCol_sq_le_iff_topSingularValue_sq_le {d D : ℕ} (hd : 1 ≤ d)
    (A : Matrix (Fin d) (Fin D) ℝ) (B : ℝ) :
    (∀ x : EuclideanSpace ℝ (Fin d),
        ∑ k : Fin D, ⟪x, Matrix.frameCol A k⟫_ℝ ^ 2 ≤ B * ‖x‖ ^ 2) ↔
      topSingularValue A ^ 2 ≤ B := by
  constructor
  · intro h
    have hB0 : 0 ≤ B := by
      let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
      have he_norm_sq : ‖e‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [e, Real.norm_eq_abs, sq_abs]
      have he := h e
      rw [he_norm_sq, mul_one] at he
      exact (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans he
    exact (sum_inner_frameCol_sq_le_iff_topSingularValue_sq_le_of_nonneg A hB0).mp h
  · intro hB x
    exact (sum_inner_frameCol_sq_le_topSingularValue_sq A x).trans
      (mul_le_mul_of_nonneg_right hB (sq_nonneg ‖x‖))

/-- Every upper frame bound $U$ of the columns of `A` satisfies $\sigma_1(A)^2 \le U$. -/
theorem topSingularValue_sq_le_of_hasBounds {d D : ℕ} {A : Matrix (Fin d) (Fin D) ℝ}
    {L U : ℝ} (h : FiniteFrame.HasBounds ℝ L U (Matrix.frameCol A)) :
    topSingularValue A ^ 2 ≤ U := by
  refine (sum_inner_frameCol_sq_le_iff_topSingularValue_sq_le_of_nonneg A
    h.pos_upper.le).mp fun x ↦ ?_
  simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm] using h.upper_bound x

/-- When $d \ge 1$, the exact infimum of upper frame bounds for the columns of `A` equals
$\sigma_1(A)^2$. -/
theorem sInf_upperFrameBound_eq_topSingularValue_sq {d D : ℕ} (hd : 1 ≤ d)
    (A : Matrix (Fin d) (Fin D) ℝ) :
    sInf {B : ℝ | ∀ x : EuclideanSpace ℝ (Fin d),
      ∑ k : Fin D, ⟪x, Matrix.frameCol A k⟫_ℝ ^ 2 ≤ B * ‖x‖ ^ 2} =
      topSingularValue A ^ 2 := by
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨topSingularValue A ^ 2, fun B hB ↦
        (sum_inner_frameCol_sq_le_iff_topSingularValue_sq_le hd A B).mp hB⟩ ?_
    exact sum_inner_frameCol_sq_le_topSingularValue_sq A
  · refine le_csInf ⟨topSingularValue A ^ 2,
        sum_inner_frameCol_sq_le_topSingularValue_sq A⟩ ?_
    intro B hB
    exact (sum_inner_frameCol_sq_le_iff_topSingularValue_sq_le hd A B).mp hB

/-- Norm lower bound $\sigma_d(M) \|x\| \le \|M^T x\|$ for every vector $x \in \mathbb{R}^d$. -/
theorem dthSingularValue_mul_norm_le {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix (Fin d) κ ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dthSingularValue M * ‖x‖ ≤ ‖Matrix.toEuclideanLin Mᵀ x‖ := by
  by_cases hd0 : d = 0
  · subst hd0
    rw [Subsingleton.elim x 0, norm_zero, mul_zero]
    exact norm_nonneg _
  · have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
    rw [dthSingularValue_def, ← Matrix.singularValue_transpose M (d - 1)]
    exact Matrix.singularValue_min_mul_norm_le_norm_apply hd1 Mᵀ x

/-- Quadratic-form lower Rayleigh bound
$\sigma_d(M)^2 \|x\|^2 \le \sum_j \langle x, m_j \rangle^2$ for the columns of `M`. -/
theorem dthSingularValue_sq_mul_norm_sq_le_sum_inner_frameCol_sq {d : ℕ} {κ : Type*} [Fintype κ]
    [DecidableEq κ] (M : Matrix (Fin d) κ ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dthSingularValue M ^ 2 * ‖x‖ ^ 2 ≤ ∑ j : κ, ⟪x, Matrix.frameCol M j⟫_ℝ ^ 2 := by
  rw [← norm_toEuclideanLin_transpose_sq, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (dthSingularValue_nonneg M) (norm_nonneg x))
    (dthSingularValue_mul_norm_le M x) 2

private lemma span_range_frameCol_eq_top_iff_injective_transpose {d : ℕ} {κ : Type*}
    (M : Matrix (Fin d) κ ℝ) :
    Submodule.span ℝ (Set.range (Matrix.frameCol M)) = ⊤ ↔
      Function.Injective (Matrix.toEuclideanLin Mᵀ) := by
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff, ← LinearMap.ker_eq_bot,
    Submodule.eq_bot_iff]
  refine forall_congr' fun v ↦ ?_
  have hker : v ∈ LinearMap.ker (Matrix.toEuclideanLin Mᵀ) ↔
      ∀ j : κ, ⟪v, Matrix.frameCol M j⟫_ℝ = 0 := by
    simp [LinearMap.mem_ker, PiLp.ext_iff, toEuclideanLin_transpose_apply]
  rw [Submodule.mem_orthogonal, hker]
  refine imp_congr_left ⟨fun hv j ↦ (real_inner_comm (Matrix.frameCol M j) v).trans
      (hv _ (Submodule.subset_span ⟨j, rfl⟩)),
    fun hv u hu ↦ Submodule.span_induction ?_ (by simp)
      (fun w₁ w₂ _ _ hw₁ hw₂ ↦ by rw [inner_add_left, hw₁, hw₂, add_zero])
      (fun c w _ hw ↦ by rw [inner_smul_left, hw, mul_zero]) hu⟩
  rintro _ ⟨j, rfl⟩
  rw [real_inner_comm]
  exact hv j

/-- For $d \ge 1$, the $d$-th singular value $\sigma_d(M)$ is strictly positive if and only if the
columns of `M` span $\mathbb{R}^d$. -/
theorem dthSingularValue_pos_iff_span_eq_top {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hd : 1 ≤ d) (M : Matrix (Fin d) κ ℝ) :
    0 < dthSingularValue M ↔ Submodule.span ℝ (Set.range (Matrix.frameCol M)) = ⊤ := by
  rw [span_range_frameCol_eq_top_iff_injective_transpose,
    LinearMap.injective_iff_forall_lt_finrank_singularValues_pos,
    finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d), dthSingularValue_def,
    ← Matrix.singularValue_transpose M (d - 1), Matrix.singularValue_def]
  refine ⟨fun h i hi ↦
      h.trans_le ((Matrix.toEuclideanLin Mᵀ).singularValues_antitone (by omega)),
    fun h ↦ h (d - 1) (by omega)⟩

/-! ### Optimal lower and upper Lipschitz constants $A_0$ and $B_0$ -/

/-- The optimal lower Lipschitz constant
$A_0 = \min_{I \subseteq [D]} \sqrt{\sigma_d^2(A[I]) + \sigma_d^2(A[I^c])}$ for $\alpha_A$ and
$\beta_A$. -/
@[expose] def optimalLowerConst {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun I : Finset (Fin D) ↦
      √(dthSingularValue (colSubmatrix A I) ^ 2 +
        dthSingularValue (colSubmatrix A Iᶜ) ^ 2))

theorem optimalLowerConst_def {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ) :
    optimalLowerConst A =
      Finset.univ.inf' Finset.univ_nonempty
        (fun I : Finset (Fin D) ↦
          √(dthSingularValue (colSubmatrix A I) ^ 2 +
            dthSingularValue (colSubmatrix A Iᶜ) ^ 2)) := rfl

/-- The optimal upper Lipschitz constant $B_0 = \sigma_1(A)$ for $\alpha_A$ and $\beta_A$. -/
@[expose] def optimalUpperConst {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ) : ℝ :=
  topSingularValue A

theorem optimalUpperConst_def {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ) :
    optimalUpperConst A = topSingularValue A := rfl

/-- `optimalLowerConst A` is nonnegative for every matrix `A`. -/
theorem optimalLowerConst_nonneg {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ) :
    0 ≤ optimalLowerConst A :=
  Finset.le_inf' Finset.univ_nonempty _ fun _ _ ↦ Real.sqrt_nonneg _

/-- `optimalUpperConst A` is nonnegative for every matrix `A`. -/
theorem optimalUpperConst_nonneg {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ) :
    0 ≤ optimalUpperConst A :=
  topSingularValue_nonneg A

/-- For every subset `I : Finset (Fin D)`, `optimalLowerConst A` is bounded above by
$\sqrt{\sigma_d^2(A[I]) + \sigma_d^2(A[I^c])}$. -/
theorem optimalLowerConst_le_sqrt {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ)
    (I : Finset (Fin D)) :
    optimalLowerConst A ≤
      √(dthSingularValue (colSubmatrix A I) ^ 2 +
        dthSingularValue (colSubmatrix A Iᶜ) ^ 2) :=
  Finset.inf'_le _ (Finset.mem_univ I)

/-- Squared upper bound $A_0^2 \le \sigma_d^2(A[I]) + \sigma_d^2(A[I^c])$ for every subset
`I : Finset (Fin D)`. -/
theorem optimalLowerConst_sq_le {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ)
    (I : Finset (Fin D)) :
    optimalLowerConst A ^ 2 ≤
      dthSingularValue (colSubmatrix A I) ^ 2 +
        dthSingularValue (colSubmatrix A Iᶜ) ^ 2 := by
  have hle := pow_le_pow_left₀ (optimalLowerConst_nonneg A) (optimalLowerConst_le_sqrt A I) 2
  rwa [Real.sq_sqrt (by positivity)] at hle

/-- Ordering $A_0 \le \sigma_d(A)$ between the optimal lower constant and the $d$-th singular
value of `A`. -/
theorem optimalLowerConst_le_dthSingularValue {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ) :
    optimalLowerConst A ≤ dthSingularValue A := by
  have hempty : dthSingularValue (colSubmatrix A (∅ : Finset (Fin D))) = 0 := by
    rw [dthSingularValue_def, Matrix.singularValue_def]
    have hzero : Matrix.toEuclideanLin (colSubmatrix A (∅ : Finset (Fin D))) = 0 :=
      LinearMap.ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
    rw [hzero, LinearMap.singularValues_zero, Finsupp.zero_apply]
  have huniv_sv :
      (Matrix.toEuclideanLin (colSubmatrix A (∅ᶜ : Finset (Fin D)))ᵀ).singularValues =
        (Matrix.toEuclideanLin Aᵀ).singularValues := by
    refine LinearMap.singularValues_eq_of_norm_apply_eq fun x ↦ ?_
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_toEuclideanLin_transpose_sq, norm_toEuclideanLin_transpose_sq,
      sum_inner_frameCol_colSubmatrix_sq, Finset.compl_empty]
  have huniv : dthSingularValue (colSubmatrix A (∅ᶜ : Finset (Fin D))) = dthSingularValue A := by
    rw [← dthSingularValue_eq_singularValues_transpose, huniv_sv,
      dthSingularValue_eq_singularValues_transpose]
  calc optimalLowerConst A
      ≤ √(dthSingularValue (colSubmatrix A (∅ : Finset (Fin D))) ^ 2 +
          dthSingularValue (colSubmatrix A (∅ᶜ : Finset (Fin D))) ^ 2) :=
        optimalLowerConst_le_sqrt A ∅
    _ = dthSingularValue A := by
        rw [hempty, huniv, zero_pow two_ne_zero, zero_add,
          Real.sqrt_sq (dthSingularValue_nonneg A)]

/-- Ordering $A_0 \le B_0$ between the optimal lower and upper Lipschitz constants. -/
theorem optimalLowerConst_le_optimalUpperConst {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ) :
    optimalLowerConst A ≤ optimalUpperConst A :=
  (optimalLowerConst_le_dthSingularValue A).trans (dthSingularValue_le_topSingularValue A)

/-- When $d \ge 1$ and `A` is a phase retrievable frame, the optimal lower Lipschitz constant
`optimalLowerConst A` is strictly positive. -/
theorem optimalLowerConst_pos_of_isPhaseRetrievableFrame {d D : ℕ} (hd : 1 ≤ d)
    {A : Matrix (Fin d) (Fin D) ℝ} (hA : IsPhaseRetrievableFrame A) :
    0 < optimalLowerConst A := by
  rw [optimalLowerConst_def, Finset.lt_inf'_iff]
  intro I _
  rw [Real.sqrt_pos]
  have hcp := (isPhaseRetrievableFrame_iff_hasComplementProperty.mp hA) I
  rw [← Finset.coe_compl, ← range_frameCol_colSubmatrix A I,
    ← range_frameCol_colSubmatrix A Iᶜ,
    ← dthSingularValue_pos_iff_span_eq_top hd,
    ← dthSingularValue_pos_iff_span_eq_top hd] at hcp
  rcases hcp with hpos | hpos
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hpos) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hpos)

/-- When $d \ge 1$ and `A` is a phase retrievable frame, the optimal upper Lipschitz constant
`optimalUpperConst A` is strictly positive. -/
theorem optimalUpperConst_pos_of_isPhaseRetrievableFrame {d D : ℕ} (hd : 1 ≤ d)
    {A : Matrix (Fin d) (Fin D) ℝ} (hA : IsPhaseRetrievableFrame A) :
    0 < optimalUpperConst A :=
  (optimalLowerConst_pos_of_isPhaseRetrievableFrame hd hA).trans_le
    (optimalLowerConst_le_optimalUpperConst A)

/-- When $d \ge 1$ and `A` is a phase retrievable frame, its columns admit frame bounds
$(A_0^2, B_0^2) = (\mathrm{optimalLowerConst}\,A^2, \mathrm{topSingularValue}\,A^2)$. -/
theorem hasBounds_optimalLowerConst_sq_topSingularValue_sq {d D : ℕ} (hd : 1 ≤ d)
    {A : Matrix (Fin d) (Fin D) ℝ} (hA : IsPhaseRetrievableFrame A) :
    FiniteFrame.HasBounds ℝ (optimalLowerConst A ^ 2) (topSingularValue A ^ 2)
      (Matrix.frameCol A) := by
  have hpos := optimalLowerConst_pos_of_isPhaseRetrievableFrame hd hA
  have hle := optimalLowerConst_le_optimalUpperConst A
  have hdth := optimalLowerConst_le_dthSingularValue A
  rw [FiniteFrame.hasBounds_iff]
  refine ⟨sq_pos_of_pos hpos, pow_le_pow_left₀ hpos.le hle 2, fun x ↦ ⟨?_, ?_⟩⟩
  · have hmul : optimalLowerConst A ^ 2 * ‖x‖ ^ 2 ≤ dthSingularValue A ^ 2 * ‖x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpos.le hdth 2) (sq_nonneg ‖x‖)
    have hlow := dthSingularValue_sq_mul_norm_sq_le_sum_inner_frameCol_sq A x
    simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm] using hmul.trans hlow
  · simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm] using
      sum_inner_frameCol_sq_le_topSingularValue_sq A x

private lemma isPhaseRetrievableFrame_of_isUniversalKey_two_aux {d D : ℕ}
    {A : Matrix (Fin d) (Fin D) ℝ} (hA : IsUniversalKey 2 A) :
    IsPhaseRetrievableFrame A := by
  rw [isPhaseRetrievableFrame_iff_forall]
  intro x y hxy
  have hsub (v : EuclideanSpace ℝ (Fin d)) : v - -v = (2 : ℝ) • v := by
    ext i; simp [sub_neg_eq_add, two_mul]
  have hbeta : betaRaw A (twoRowMatrix x (-x)) = betaRaw A (twoRowMatrix y (-y)) := by
    rw [betaRaw_twoRowMatrix_eq, betaRaw_twoRowMatrix_eq, hsub x, hsub y,
      alphaRaw_smul, alphaRaw_smul, hxy, add_neg_cancel, add_neg_cancel]
  have hmk : permQuotientMk (twoRowMatrix x (-x)) = permQuotientMk (twoRowMatrix y (-y)) :=
    (isUniversalKey_iff.mp hA) (by rw [betaMap_mk, betaMap_mk, hbeta])
  rcases permQuotientMk_two_eq_iff.mp hmk with heq | hswap
  · exact Or.inl (twoRowMatrix_inj.mp heq).1
  · rw [swapMatrix_mul_twoRowMatrix] at hswap
    exact Or.inr (twoRowMatrix_inj.mp hswap).1

/-- When $d \ge 1$ and `A` is a universal key for $\mathbb{R}^{2 \times d}$, the optimal lower
Lipschitz constant `optimalLowerConst A` is strictly positive. -/
theorem optimalLowerConst_pos_of_isUniversalKey_two {d D : ℕ} (hd : 1 ≤ d)
    {A : Matrix (Fin d) (Fin D) ℝ} (hA : IsUniversalKey 2 A) :
    0 < optimalLowerConst A :=
  optimalLowerConst_pos_of_isPhaseRetrievableFrame hd
    (isPhaseRetrievableFrame_of_isUniversalKey_two_aux hA)

/-! ### Global upper and lower Lipschitz inequalities and bi-Lipschitz equivalence -/

/-- The quotient distance on `PhaseQuotient d` agrees with `InnerProductSpace.phaseDist ℝ`. -/
theorem dist_phaseQuotientMk_eq_phaseDist {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    dist (phaseQuotientMk x) (phaseQuotientMk y) = InnerProductSpace.phaseDist ℝ x y := by
  rw [dist_phaseQuotientMk, InnerProductSpace.phaseDist_def]
  refine le_antisymm (le_ciInf fun α ↦ ?_) (le_min ?_ ?_)
  · have hα : (α : ℝ) = 1 ∨ (α : ℝ) = -1 := by
      have hnorm : |(α : ℝ)| = 1 := by
        have h := mem_sphere_zero_iff_norm.mp α.2
        rwa [Real.norm_eq_abs] at h
      exact (abs_eq (by norm_num)).mp hnorm
    rcases hα with hα | hα
    · simp only [hα, one_smul]
      exact min_le_left _ _
    · simp only [hα, neg_smul, one_smul, sub_neg_eq_add]
      exact min_le_right _ _
  · rw [← InnerProductSpace.phaseDist_def]
    exact InnerProductSpace.phaseDist_le_norm_sub_self (𝕜 := ℝ) x y
  · rw [← InnerProductSpace.phaseDist_def]
    simpa [neg_smul, one_smul, sub_neg_eq_add] using
      InnerProductSpace.phaseDist_le_norm_sub (𝕜 := ℝ) (f := x) (g := y) (α := (-1 : ℝ))
        (by norm_num)

/-- Representative-level upper Lipschitz bound
$\|\alpha_A(x) - \alpha_A(y)\| \le B_0 \, \mathbf{d}_{\mathrm{PR}}([x], [y])$. -/
theorem norm_alphaRaw_sub_le_optimalUpperConst {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖alphaRaw A x - alphaRaw A y‖ ≤
      optimalUpperConst A * dist (phaseQuotientMk x) (phaseQuotientMk y) := by
  have hterm (k : Fin D) :
      (|⟪x, Matrix.frameCol A k⟫_ℝ| - |⟪y, Matrix.frameCol A k⟫_ℝ|) ^ 2 =
        min (⟪x - y, Matrix.frameCol A k⟫_ℝ ^ 2) (⟪x + y, Matrix.frameCol A k⟫_ℝ ^ 2) := by
    rw [sq_abs_sub_abs_eq_min_sq, inner_sub_left, inner_add_left]
  have hsub : ‖alphaRaw A x - alphaRaw A y‖ ^ 2 ≤ optimalUpperConst A ^ 2 * ‖x - y‖ ^ 2 := by
    rw [norm_alphaRaw_sub_sq, optimalUpperConst_def]
    calc (∑ k : Fin D, (|⟪x, Matrix.frameCol A k⟫_ℝ| - |⟪y, Matrix.frameCol A k⟫_ℝ|) ^ 2)
        ≤ ∑ k : Fin D, ⟪x - y, Matrix.frameCol A k⟫_ℝ ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ by rw [hterm k]; exact min_le_left _ _
      _ ≤ topSingularValue A ^ 2 * ‖x - y‖ ^ 2 :=
          sum_inner_frameCol_sq_le_topSingularValue_sq A (x - y)
  have hadd : ‖alphaRaw A x - alphaRaw A y‖ ^ 2 ≤ optimalUpperConst A ^ 2 * ‖x + y‖ ^ 2 := by
    rw [norm_alphaRaw_sub_sq, optimalUpperConst_def]
    calc (∑ k : Fin D, (|⟪x, Matrix.frameCol A k⟫_ℝ| - |⟪y, Matrix.frameCol A k⟫_ℝ|) ^ 2)
        ≤ ∑ k : Fin D, ⟪x + y, Matrix.frameCol A k⟫_ℝ ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ by rw [hterm k]; exact min_le_right _ _
      _ ≤ topSingularValue A ^ 2 * ‖x + y‖ ^ 2 :=
          sum_inner_frameCol_sq_le_topSingularValue_sq A (x + y)
  have hsq : ‖alphaRaw A x - alphaRaw A y‖ ^ 2 ≤
      (optimalUpperConst A * dist (phaseQuotientMk x) (phaseQuotientMk y)) ^ 2 := by
    rw [mul_pow, dist_phaseQuotientMk]
    rcases le_total ‖x - y‖ ‖x + y‖ with hle | hle
    · rwa [min_eq_left hle]
    · rwa [min_eq_right hle]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (optimalUpperConst_nonneg A) dist_nonneg) two_ne_zero).mp hsq

/-- Quotient-level upper Lipschitz bound
$\|\alpha_A(p) - \alpha_A(q)\| \le B_0 \, \mathbf{d}_{\mathrm{PR}}(p, q)$ on `PhaseQuotient d`. -/
theorem norm_alphaMap_sub_le_optimalUpperConst {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ)
    (p q : PhaseQuotient d) :
    ‖alphaMap A p - alphaMap A q‖ ≤ optimalUpperConst A * dist p q := by
  obtain ⟨x, rfl⟩ := phaseQuotientMk_surjective p
  obtain ⟨y, rfl⟩ := phaseQuotientMk_surjective q
  simpa using norm_alphaRaw_sub_le_optimalUpperConst A x y

private lemma norm_analysisOp_sq_le_optimalUpperConst_sq {d D : ℕ}
    (A : Matrix (Fin d) (Fin D) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ‖analysisOp A v‖ ^ 2 ≤ optimalUpperConst A ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_analysisOp_sq, optimalUpperConst_def]
  exact sum_inner_frameCol_sq_le_topSingularValue_sq A v

private lemma frobenius_norm_sq_sub_eq_rowVec {d : ℕ} (X Y : Matrix (Fin 2) (Fin d) ℝ) :
    ‖X - Y‖ ^ 2 = ‖rowVec X 0 - rowVec Y 0‖ ^ 2 + ‖rowVec X 1 - rowVec Y 1‖ ^ 2 := by
  have hXY : X - Y = twoRowMatrix (rowVec X 0 - rowVec Y 0) (rowVec X 1 - rowVec Y 1) := by
    rw [twoRowMatrix_sub, twoRowMatrix_rowVec, twoRowMatrix_rowVec]
  rw [hXY, frobenius_norm_sq_twoRowMatrix]

private lemma frobenius_norm_sq_sub_swapMatrix_mul_eq_rowVec {d : ℕ}
    (X Y : Matrix (Fin 2) (Fin d) ℝ) :
    ‖X - swapMatrix * Y‖ ^ 2 =
      ‖rowVec X 0 - rowVec Y 1‖ ^ 2 + ‖rowVec X 1 - rowVec Y 0‖ ^ 2 := by
  have hXY : X - swapMatrix * Y =
      twoRowMatrix (rowVec X 0 - rowVec Y 1) (rowVec X 1 - rowVec Y 0) := by
    conv_lhs => rw [← twoRowMatrix_rowVec X, ← twoRowMatrix_rowVec Y]
    rw [swapMatrix_mul_twoRowMatrix, twoRowMatrix_sub]
  rw [hXY, frobenius_norm_sq_twoRowMatrix]

private lemma parallelogram_norm_sq_real {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a b : E) :
    ‖a - b‖ ^ 2 + ‖a + b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  rw [norm_sub_sq_real, norm_add_sq_real]; ring

/-- Representative-level upper Lipschitz bound
$\|\beta_A(X) - \beta_A(Y)\|_F \le B_0 \, \mathbf{d}([X], [Y])$ for $2 \times d$ matrices. -/
theorem norm_betaRaw_sub_le_optimalUpperConst {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ)
    (X Y : Matrix (Fin 2) (Fin d) ℝ) :
    ‖betaRaw A X - betaRaw A Y‖ ≤
      optimalUpperConst A * dist (permQuotientMk X) (permQuotientMk Y) := by
  set x₁ := rowVec X 0
  set x₂ := rowVec X 1
  set y₁ := rowVec Y 0
  set y₂ := rowVec Y 1
  have halpha := pow_le_pow_left₀ (norm_nonneg _)
    (norm_alphaRaw_sub_le_optimalUpperConst A (x₁ - x₂) (y₁ - y₂)) 2
  rw [mul_pow, dist_phaseQuotientMk] at halpha
  have hlin := norm_analysisOp_sq_le_optimalUpperConst_sq A (x₁ + x₂ - y₁ - y₂)
  have hsub_id : (x₁ - x₂) - (y₁ - y₂) = (x₁ - y₁) - (x₂ - y₂) := by abel
  have hadd_id : (x₁ - x₂) + (y₁ - y₂) = (x₁ - y₂) - (x₂ - y₁) := by abel
  have hsum_id₁ : x₁ + x₂ - y₁ - y₂ = (x₁ - y₁) + (x₂ - y₂) := by abel
  have hsum_id₂ : x₁ + x₂ - y₁ - y₂ = (x₁ - y₂) + (x₂ - y₁) := by abel
  have hmin_sq (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) : min u v ^ 2 = min (u ^ 2) (v ^ 2) := by
    rcases le_total u v with h | h
    · rw [min_eq_left h, min_eq_left (pow_le_pow_left₀ hu h 2)]
    · rw [min_eq_right h, min_eq_right (pow_le_pow_left₀ hv h 2)]
  rw [hmin_sq _ _ (norm_nonneg _) (norm_nonneg _)] at halpha
  have hbound₁ : ‖betaRaw A X - betaRaw A Y‖ ^ 2 ≤ optimalUpperConst A ^ 2 * ‖X - Y‖ ^ 2 := by
    have ha₁ : ‖alphaRaw A (x₁ - x₂) - alphaRaw A (y₁ - y₂)‖ ^ 2 ≤
        optimalUpperConst A ^ 2 * ‖(x₁ - y₁) - (x₂ - y₂)‖ ^ 2 :=
      halpha.trans (mul_le_mul_of_nonneg_left
        (by rw [← hsub_id]; exact min_le_left _ _) (sq_nonneg _))
    have hl₁ : ‖analysisOp A (x₁ + x₂ - y₁ - y₂)‖ ^ 2 ≤
        optimalUpperConst A ^ 2 * ‖(x₁ - y₁) + (x₂ - y₂)‖ ^ 2 := by
      rwa [← hsum_id₁]
    rw [frobenius_norm_sq_betaRaw_sub, frobenius_norm_sq_sub_eq_rowVec]
    have hpar := parallelogram_norm_sq_real (x₁ - y₁) (x₂ - y₂)
    nlinarith
  have hbound₂ :
      ‖betaRaw A X - betaRaw A Y‖ ^ 2 ≤ optimalUpperConst A ^ 2 * ‖X - swapMatrix * Y‖ ^ 2 := by
    have ha₂ : ‖alphaRaw A (x₁ - x₂) - alphaRaw A (y₁ - y₂)‖ ^ 2 ≤
        optimalUpperConst A ^ 2 * ‖(x₁ - y₂) - (x₂ - y₁)‖ ^ 2 :=
      halpha.trans (mul_le_mul_of_nonneg_left
        (by rw [← hadd_id]; exact min_le_right _ _) (sq_nonneg _))
    have hl₂ : ‖analysisOp A (x₁ + x₂ - y₁ - y₂)‖ ^ 2 ≤
        optimalUpperConst A ^ 2 * ‖(x₁ - y₂) + (x₂ - y₁)‖ ^ 2 := by
      rwa [← hsum_id₂]
    rw [frobenius_norm_sq_betaRaw_sub, frobenius_norm_sq_sub_swapMatrix_mul_eq_rowVec]
    have hpar := parallelogram_norm_sq_real (x₁ - y₂) (x₂ - y₁)
    nlinarith
  have hsq : ‖betaRaw A X - betaRaw A Y‖ ^ 2 ≤
      (optimalUpperConst A * dist (permQuotientMk X) (permQuotientMk Y)) ^ 2 := by
    rw [mul_pow, dist_permQuotientMk_two]
    rcases le_total ‖X - Y‖ ‖X - swapMatrix * Y‖ with hle | hle
    · rwa [min_eq_left hle]
    · rwa [min_eq_right hle]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (optimalUpperConst_nonneg A) dist_nonneg) two_ne_zero).mp hsq

/-- Quotient-level upper Lipschitz bound
$\|\beta_A(P) - \beta_A(Q)\|_F \le B_0 \, \mathbf{d}(P, Q)$ on `PermQuotient 2 d`. -/
theorem norm_betaMap_two_sub_le_optimalUpperConst {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ)
    (P Q : PermQuotient 2 d) :
    ‖betaMap (n := 2) A P - betaMap (n := 2) A Q‖ ≤ optimalUpperConst A * dist P Q := by
  obtain ⟨X, rfl⟩ := permQuotientMk_surjective P
  obtain ⟨Y, rfl⟩ := permQuotientMk_surjective Q
  simpa using norm_betaRaw_sub_le_optimalUpperConst A X Y

/-- Representative-level lower Lipschitz bound
$A_0 \, \mathbf{d}_{\mathrm{PR}}([x], [y]) \le \|\alpha_A(x) - \alpha_A(y)\|$. -/
theorem optimalLowerConst_mul_dist_le_norm_alphaRaw_sub {d D : ℕ}
    (A : Matrix (Fin d) (Fin D) ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    optimalLowerConst A * dist (phaseQuotientMk x) (phaseQuotientMk y) ≤
      ‖alphaRaw A x - alphaRaw A y‖ := by
  let S : Finset (Fin D) :=
    Finset.univ.filter fun j ↦
      |⟪x - y, Matrix.frameCol A j⟫_ℝ| ≤ |⟪x + y, Matrix.frameCol A j⟫_ℝ|
  have hsplit : ‖alphaRaw A x - alphaRaw A y‖ ^ 2 =
      (∑ j ∈ S, ⟪x - y, Matrix.frameCol A j⟫_ℝ ^ 2) +
        (∑ j ∈ Sᶜ, ⟪x + y, Matrix.frameCol A j⟫_ℝ ^ 2) := by
    rw [norm_alphaRaw_sub_sq, ← Finset.sum_add_sum_compl S]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : |⟪x - y, Matrix.frameCol A j⟫_ℝ| ≤ |⟪x + y, Matrix.frameCol A j⟫_ℝ| :=
        (Finset.mem_filter.mp hj).2
      rw [sq_abs_sub_abs_eq_min_sq, ← inner_sub_left, ← inner_add_left]
      exact min_eq_left (sq_le_sq.mpr hj')
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : |⟪x + y, Matrix.frameCol A j⟫_ℝ| ≤ |⟪x - y, Matrix.frameCol A j⟫_ℝ| := by
        have hnot : ¬ |⟪x - y, Matrix.frameCol A j⟫_ℝ| ≤ |⟪x + y, Matrix.frameCol A j⟫_ℝ| := by
          simpa [S] using Finset.mem_compl.mp hj
        exact le_of_not_ge hnot
      rw [sq_abs_sub_abs_eq_min_sq, ← inner_sub_left, ← inner_add_left]
      exact min_eq_right (sq_le_sq.mpr hj')
  have hrayS : dthSingularValue (colSubmatrix A S) ^ 2 * ‖x - y‖ ^ 2 ≤
      ∑ j ∈ S, ⟪x - y, Matrix.frameCol A j⟫_ℝ ^ 2 := by
    rw [← sum_inner_frameCol_colSubmatrix_sq]
    exact dthSingularValue_sq_mul_norm_sq_le_sum_inner_frameCol_sq (colSubmatrix A S) (x - y)
  have hraySc : dthSingularValue (colSubmatrix A Sᶜ) ^ 2 * ‖x + y‖ ^ 2 ≤
      ∑ j ∈ Sᶜ, ⟪x + y, Matrix.frameCol A j⟫_ℝ ^ 2 := by
    rw [← sum_inner_frameCol_colSubmatrix_sq]
    exact dthSingularValue_sq_mul_norm_sq_le_sum_inner_frameCol_sq (colSubmatrix A Sᶜ) (x + y)
  have hd_sub : dist (phaseQuotientMk x) (phaseQuotientMk y) ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [dist_phaseQuotientMk]
    exact pow_le_pow_left₀ (le_min (norm_nonneg _) (norm_nonneg _)) (min_le_left _ _) 2
  have hd_add : dist (phaseQuotientMk x) (phaseQuotientMk y) ^ 2 ≤ ‖x + y‖ ^ 2 := by
    rw [dist_phaseQuotientMk]
    exact pow_le_pow_left₀ (le_min (norm_nonneg _) (norm_nonneg _)) (min_le_right _ _) 2
  have hsq : (optimalLowerConst A * dist (phaseQuotientMk x) (phaseQuotientMk y)) ^ 2 ≤
      ‖alphaRaw A x - alphaRaw A y‖ ^ 2 := by
    rw [mul_pow, hsplit]
    calc optimalLowerConst A ^ 2 * dist (phaseQuotientMk x) (phaseQuotientMk y) ^ 2
        ≤ (dthSingularValue (colSubmatrix A S) ^ 2 +
            dthSingularValue (colSubmatrix A Sᶜ) ^ 2) *
          dist (phaseQuotientMk x) (phaseQuotientMk y) ^ 2 :=
          mul_le_mul_of_nonneg_right (optimalLowerConst_sq_le A S) (sq_nonneg _)
      _ = dthSingularValue (colSubmatrix A S) ^ 2 *
            dist (phaseQuotientMk x) (phaseQuotientMk y) ^ 2 +
          dthSingularValue (colSubmatrix A Sᶜ) ^ 2 *
            dist (phaseQuotientMk x) (phaseQuotientMk y) ^ 2 := add_mul _ _ _
      _ ≤ dthSingularValue (colSubmatrix A S) ^ 2 * ‖x - y‖ ^ 2 +
          dthSingularValue (colSubmatrix A Sᶜ) ^ 2 * ‖x + y‖ ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hd_sub (sq_nonneg _))
            (mul_le_mul_of_nonneg_left hd_add (sq_nonneg _))
      _ ≤ (∑ j ∈ S, ⟪x - y, Matrix.frameCol A j⟫_ℝ ^ 2) +
          (∑ j ∈ Sᶜ, ⟪x + y, Matrix.frameCol A j⟫_ℝ ^ 2) := add_le_add hrayS hraySc
  exact (pow_le_pow_iff_left₀
    (mul_nonneg (optimalLowerConst_nonneg A) dist_nonneg) (norm_nonneg _) two_ne_zero).mp hsq

/-- Quotient-level lower Lipschitz bound
$A_0 \, \mathbf{d}_{\mathrm{PR}}(p, q) \le \|\alpha_A(p) - \alpha_A(q)\|$ on `PhaseQuotient d`. -/
theorem optimalLowerConst_mul_dist_le_norm_alphaMap_sub {d D : ℕ}
    (A : Matrix (Fin d) (Fin D) ℝ) (p q : PhaseQuotient d) :
    optimalLowerConst A * dist p q ≤ ‖alphaMap A p - alphaMap A q‖ := by
  obtain ⟨x, rfl⟩ := phaseQuotientMk_surjective p
  obtain ⟨y, rfl⟩ := phaseQuotientMk_surjective q
  simpa using optimalLowerConst_mul_dist_le_norm_alphaRaw_sub A x y

/-- Representative-level lower Lipschitz bound
$A_0 \, \mathbf{d}([X], [Y]) \le \|\beta_A(X) - \beta_A(Y)\|_F$ for $2 \times d$ matrices. -/
theorem optimalLowerConst_mul_dist_le_norm_betaRaw_sub {d D : ℕ}
    (A : Matrix (Fin d) (Fin D) ℝ) (X Y : Matrix (Fin 2) (Fin d) ℝ) :
    optimalLowerConst A * dist (permQuotientMk X) (permQuotientMk Y) ≤
      ‖betaRaw A X - betaRaw A Y‖ := by
  set x₁ := rowVec X 0
  set x₂ := rowVec X 1
  set y₁ := rowVec Y 0
  set y₂ := rowVec Y 1
  let S : Finset (Fin D) :=
    Finset.univ.filter fun j ↦
      |⟪(x₁ - x₂) - (y₁ - y₂), Matrix.frameCol A j⟫_ℝ| ≤
        |⟪(x₁ - x₂) + (y₁ - y₂), Matrix.frameCol A j⟫_ℝ|
  have hdecomp : ‖betaRaw A X - betaRaw A Y‖ ^ 2 =
      ((∑ j ∈ S, ⟪x₁ - y₁, Matrix.frameCol A j⟫_ℝ ^ 2) +
        (∑ j ∈ S, ⟪x₂ - y₂, Matrix.frameCol A j⟫_ℝ ^ 2)) +
      ((∑ j ∈ Sᶜ, ⟪x₁ - y₂, Matrix.frameCol A j⟫_ℝ ^ 2) +
        (∑ j ∈ Sᶜ, ⟪x₂ - y₁, Matrix.frameCol A j⟫_ℝ ^ 2)) := by
    rw [frobenius_norm_sq_betaRaw_sub, norm_alphaRaw_sub_sq, norm_analysisOp_sq,
      ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_sum_compl S,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : |⟪(x₁ - x₂) - (y₁ - y₂), Matrix.frameCol A j⟫_ℝ| ≤
          |⟪(x₁ - x₂) + (y₁ - y₂), Matrix.frameCol A j⟫_ℝ| := (Finset.mem_filter.mp hj).2
      have hmin : (|⟪x₁ - x₂, Matrix.frameCol A j⟫_ℝ| -
          |⟪y₁ - y₂, Matrix.frameCol A j⟫_ℝ|) ^ 2 =
            ⟪(x₁ - x₂) - (y₁ - y₂), Matrix.frameCol A j⟫_ℝ ^ 2 := by
        rw [sq_abs_sub_abs_eq_min_sq, ← inner_sub_left, ← inner_add_left]
        exact min_eq_left (sq_le_sq.mpr hj')
      rw [hmin]
      have hi₁ : ⟪(x₁ - x₂) - (y₁ - y₂), Matrix.frameCol A j⟫_ℝ =
          ⟪x₁ - y₁, Matrix.frameCol A j⟫_ℝ - ⟪x₂ - y₂, Matrix.frameCol A j⟫_ℝ := by
        simp only [inner_sub_left]; ring
      have hi₂ : ⟪x₁ + x₂ - y₁ - y₂, Matrix.frameCol A j⟫_ℝ =
          ⟪x₁ - y₁, Matrix.frameCol A j⟫_ℝ + ⟪x₂ - y₂, Matrix.frameCol A j⟫_ℝ := by
        simp only [inner_add_left, inner_sub_left]; ring
      rw [hi₁, hi₂]; ring
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : |⟪(x₁ - x₂) + (y₁ - y₂), Matrix.frameCol A j⟫_ℝ| ≤
          |⟪(x₁ - x₂) - (y₁ - y₂), Matrix.frameCol A j⟫_ℝ| := by
        have hnot : ¬ |⟪(x₁ - x₂) - (y₁ - y₂), Matrix.frameCol A j⟫_ℝ| ≤
            |⟪(x₁ - x₂) + (y₁ - y₂), Matrix.frameCol A j⟫_ℝ| := by
          simpa [S] using Finset.mem_compl.mp hj
        exact le_of_not_ge hnot
      have hmin : (|⟪x₁ - x₂, Matrix.frameCol A j⟫_ℝ| -
          |⟪y₁ - y₂, Matrix.frameCol A j⟫_ℝ|) ^ 2 =
            ⟪(x₁ - x₂) + (y₁ - y₂), Matrix.frameCol A j⟫_ℝ ^ 2 := by
        rw [sq_abs_sub_abs_eq_min_sq, ← inner_sub_left, ← inner_add_left]
        exact min_eq_right (sq_le_sq.mpr hj')
      rw [hmin]
      have hi₁ : ⟪(x₁ - x₂) + (y₁ - y₂), Matrix.frameCol A j⟫_ℝ =
          ⟪x₁ - y₂, Matrix.frameCol A j⟫_ℝ - ⟪x₂ - y₁, Matrix.frameCol A j⟫_ℝ := by
        simp only [inner_add_left, inner_sub_left]; ring
      have hi₂ : ⟪x₁ + x₂ - y₁ - y₂, Matrix.frameCol A j⟫_ℝ =
          ⟪x₁ - y₂, Matrix.frameCol A j⟫_ℝ + ⟪x₂ - y₁, Matrix.frameCol A j⟫_ℝ := by
        simp only [inner_add_left, inner_sub_left]; ring
      rw [hi₁, hi₂]; ring
  have hrayS₁ : dthSingularValue (colSubmatrix A S) ^ 2 * ‖x₁ - y₁‖ ^ 2 ≤
      ∑ j ∈ S, ⟪x₁ - y₁, Matrix.frameCol A j⟫_ℝ ^ 2 := by
    rw [← sum_inner_frameCol_colSubmatrix_sq]
    exact dthSingularValue_sq_mul_norm_sq_le_sum_inner_frameCol_sq (colSubmatrix A S) (x₁ - y₁)
  have hrayS₂ : dthSingularValue (colSubmatrix A S) ^ 2 * ‖x₂ - y₂‖ ^ 2 ≤
      ∑ j ∈ S, ⟪x₂ - y₂, Matrix.frameCol A j⟫_ℝ ^ 2 := by
    rw [← sum_inner_frameCol_colSubmatrix_sq]
    exact dthSingularValue_sq_mul_norm_sq_le_sum_inner_frameCol_sq (colSubmatrix A S) (x₂ - y₂)
  have hraySc₁ : dthSingularValue (colSubmatrix A Sᶜ) ^ 2 * ‖x₁ - y₂‖ ^ 2 ≤
      ∑ j ∈ Sᶜ, ⟪x₁ - y₂, Matrix.frameCol A j⟫_ℝ ^ 2 := by
    rw [← sum_inner_frameCol_colSubmatrix_sq]
    exact dthSingularValue_sq_mul_norm_sq_le_sum_inner_frameCol_sq (colSubmatrix A Sᶜ) (x₁ - y₂)
  have hraySc₂ : dthSingularValue (colSubmatrix A Sᶜ) ^ 2 * ‖x₂ - y₁‖ ^ 2 ≤
      ∑ j ∈ Sᶜ, ⟪x₂ - y₁, Matrix.frameCol A j⟫_ℝ ^ 2 := by
    rw [← sum_inner_frameCol_colSubmatrix_sq]
    exact dthSingularValue_sq_mul_norm_sq_le_sum_inner_frameCol_sq (colSubmatrix A Sᶜ) (x₂ - y₁)
  have hd₁ : dist (permQuotientMk X) (permQuotientMk Y) ^ 2 ≤ ‖X - Y‖ ^ 2 := by
    rw [dist_permQuotientMk_two]
    exact pow_le_pow_left₀ (le_min (norm_nonneg _) (norm_nonneg _)) (min_le_left _ _) 2
  have hd₂ : dist (permQuotientMk X) (permQuotientMk Y) ^ 2 ≤ ‖X - swapMatrix * Y‖ ^ 2 := by
    rw [dist_permQuotientMk_two]
    exact pow_le_pow_left₀ (le_min (norm_nonneg _) (norm_nonneg _)) (min_le_right _ _) 2
  have hsq : (optimalLowerConst A * dist (permQuotientMk X) (permQuotientMk Y)) ^ 2 ≤
      ‖betaRaw A X - betaRaw A Y‖ ^ 2 := by
    rw [mul_pow, hdecomp]
    have hf₁ := frobenius_norm_sq_sub_eq_rowVec X Y
    have hf₂ := frobenius_norm_sq_sub_swapMatrix_mul_eq_rowVec X Y
    have hA₀ := optimalLowerConst_sq_le A S
    calc optimalLowerConst A ^ 2 * dist (permQuotientMk X) (permQuotientMk Y) ^ 2
        ≤ (dthSingularValue (colSubmatrix A S) ^ 2 +
            dthSingularValue (colSubmatrix A Sᶜ) ^ 2) *
          dist (permQuotientMk X) (permQuotientMk Y) ^ 2 :=
          mul_le_mul_of_nonneg_right hA₀ (sq_nonneg _)
      _ = dthSingularValue (colSubmatrix A S) ^ 2 *
            dist (permQuotientMk X) (permQuotientMk Y) ^ 2 +
          dthSingularValue (colSubmatrix A Sᶜ) ^ 2 *
            dist (permQuotientMk X) (permQuotientMk Y) ^ 2 := add_mul _ _ _
      _ ≤ dthSingularValue (colSubmatrix A S) ^ 2 * ‖X - Y‖ ^ 2 +
          dthSingularValue (colSubmatrix A Sᶜ) ^ 2 * ‖X - swapMatrix * Y‖ ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hd₁ (sq_nonneg _))
            (mul_le_mul_of_nonneg_left hd₂ (sq_nonneg _))
      _ = (dthSingularValue (colSubmatrix A S) ^ 2 * ‖x₁ - y₁‖ ^ 2 +
            dthSingularValue (colSubmatrix A S) ^ 2 * ‖x₂ - y₂‖ ^ 2) +
          (dthSingularValue (colSubmatrix A Sᶜ) ^ 2 * ‖x₁ - y₂‖ ^ 2 +
            dthSingularValue (colSubmatrix A Sᶜ) ^ 2 * ‖x₂ - y₁‖ ^ 2) := by
          rw [hf₁, hf₂]; ring
      _ ≤ ((∑ j ∈ S, ⟪x₁ - y₁, Matrix.frameCol A j⟫_ℝ ^ 2) +
            (∑ j ∈ S, ⟪x₂ - y₂, Matrix.frameCol A j⟫_ℝ ^ 2)) +
          ((∑ j ∈ Sᶜ, ⟪x₁ - y₂, Matrix.frameCol A j⟫_ℝ ^ 2) +
            (∑ j ∈ Sᶜ, ⟪x₂ - y₁, Matrix.frameCol A j⟫_ℝ ^ 2)) :=
          add_le_add (add_le_add hrayS₁ hrayS₂) (add_le_add hraySc₁ hraySc₂)
  exact (pow_le_pow_iff_left₀
    (mul_nonneg (optimalLowerConst_nonneg A) dist_nonneg) (norm_nonneg _) two_ne_zero).mp hsq

/-- Quotient-level lower Lipschitz bound
$A_0 \, \mathbf{d}(P, Q) \le \|\beta_A(P) - \beta_A(Q)\|_F$ on `PermQuotient 2 d`. -/
theorem optimalLowerConst_mul_dist_le_norm_betaMap_two_sub {d D : ℕ}
    (A : Matrix (Fin d) (Fin D) ℝ) (P Q : PermQuotient 2 d) :
    optimalLowerConst A * dist P Q ≤ ‖betaMap (n := 2) A P - betaMap (n := 2) A Q‖ := by
  obtain ⟨X, rfl⟩ := permQuotientMk_surjective P
  obtain ⟨Y, rfl⟩ := permQuotientMk_surjective Q
  simpa using optimalLowerConst_mul_dist_le_norm_betaRaw_sub A X Y

/-- When $d \ge 1$ and `A` is a phase retrievable frame, both $\alpha_A$ and $\beta_A$ are
$(A_0, B_0)$-bi-Lipschitz embeddings with identical constants `optimalLowerConst A` and
`optimalUpperConst A`. -/
theorem isBiLipschitzMap_alphaMap_and_betaMap_of_isPhaseRetrievableFrame {d D : ℕ} (hd : 1 ≤ d)
    {A : Matrix (Fin d) (Fin D) ℝ} (hA : IsPhaseRetrievableFrame A) :
    IsBiLipschitzMap (alphaMap A) (optimalLowerConst A) (optimalUpperConst A) ∧
      IsBiLipschitzMap (betaMap (n := 2) A) (optimalLowerConst A) (optimalUpperConst A) := by
  have hpos := optimalLowerConst_pos_of_isPhaseRetrievableFrame hd hA
  have hle := optimalLowerConst_le_optimalUpperConst A
  refine ⟨isBiLipschitzMap_iff.mpr ⟨hpos, hle, fun p q ↦ ?_⟩,
    isBiLipschitzMap_iff.mpr ⟨hpos, hle, fun P Q ↦ ?_⟩⟩
  · rw [dist_eq_norm]
    exact ⟨optimalLowerConst_mul_dist_le_norm_alphaMap_sub A p q,
      norm_alphaMap_sub_le_optimalUpperConst A p q⟩
  · rw [dist_eq_norm]
    exact ⟨optimalLowerConst_mul_dist_le_norm_betaMap_two_sub A P Q,
      norm_betaMap_two_sub_le_optimalUpperConst A P Q⟩

/-- When $d \ge 1$ and `A` is a universal key for $\mathbb{R}^{2 \times d}$, both $\alpha_A$ and
$\beta_A$ are $(A_0, B_0)$-bi-Lipschitz embeddings with identical constants `optimalLowerConst A`
and `optimalUpperConst A`. -/
theorem isBiLipschitzMap_alphaMap_and_betaMap_of_isUniversalKey {d D : ℕ} (hd : 1 ≤ d)
    {A : Matrix (Fin d) (Fin D) ℝ} (hA : IsUniversalKey 2 A) :
    IsBiLipschitzMap (alphaMap A) (optimalLowerConst A) (optimalUpperConst A) ∧
      IsBiLipschitzMap (betaMap (n := 2) A) (optimalLowerConst A) (optimalUpperConst A) :=
  isBiLipschitzMap_alphaMap_and_betaMap_of_isPhaseRetrievableFrame hd
    (isPhaseRetrievableFrame_of_isUniversalKey_two_aux hA)

/-- When $d \ge 1$ and `A` is a phase retrievable frame, the columns of `A` satisfy
`InnerProductSpace.DoesStablePhaseRetrievalOn ℝ (Matrix.frameCol A) Set.univ` with constant
`(optimalLowerConst A)⁻¹`. -/
theorem doesStablePhaseRetrievalOn_of_isPhaseRetrievableFrame {d D : ℕ} (hd : 1 ≤ d)
    {A : Matrix (Fin d) (Fin D) ℝ} (hA : IsPhaseRetrievableFrame A) :
    InnerProductSpace.DoesStablePhaseRetrievalOn ℝ (Matrix.frameCol A) Set.univ
      (optimalLowerConst A)⁻¹ := by
  have hpos := optimalLowerConst_pos_of_isPhaseRetrievableFrame hd hA
  rw [InnerProductSpace.doesStablePhaseRetrievalOn_iff]
  refine ⟨inv_pos.mpr hpos, fun x _ y _ ↦ ?_⟩
  have hsum : Summable (fun k : Fin D ↦
      (‖⟪Matrix.frameCol A k, x⟫_ℝ‖ - ‖⟪Matrix.frameCol A k, y⟫_ℝ‖) ^ 2) :=
    Summable.of_finite
  refine ⟨hsum, ?_⟩
  rw [tsum_fintype, ← dist_phaseQuotientMk_eq_phaseDist]
  have hlow := pow_le_pow_left₀
    (mul_nonneg hpos.le dist_nonneg)
    (optimalLowerConst_mul_dist_le_norm_alphaRaw_sub A x y) 2
  rw [mul_pow, norm_alphaRaw_sub_sq] at hlow
  have hsum_eq : (∑ k : Fin D, (|⟪x, Matrix.frameCol A k⟫_ℝ| - |⟪y, Matrix.frameCol A k⟫_ℝ|) ^ 2) =
      ∑ k : Fin D, (‖⟪Matrix.frameCol A k, x⟫_ℝ‖ - ‖⟪Matrix.frameCol A k, y⟫_ℝ‖) ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Real.norm_eq_abs, real_inner_comm]
  rw [hsum_eq] at hlow
  have hinv_le : (optimalLowerConst A)⁻¹ ^ 2 *
      (optimalLowerConst A ^ 2 * dist (phaseQuotientMk x) (phaseQuotientMk y) ^ 2) ≤
      (optimalLowerConst A)⁻¹ ^ 2 *
        ∑ k : Fin D, (‖⟪Matrix.frameCol A k, x⟫_ℝ‖ - ‖⟪Matrix.frameCol A k, y⟫_ℝ‖) ^ 2 :=
    mul_le_mul_of_nonneg_left hlow (sq_nonneg _)
  have hcancel : (optimalLowerConst A)⁻¹ ^ 2 *
      (optimalLowerConst A ^ 2 * dist (phaseQuotientMk x) (phaseQuotientMk y) ^ 2) =
      dist (phaseQuotientMk x) (phaseQuotientMk y) ^ 2 := by
    field_simp [hpos.ne']
  rwa [hcancel] at hinv_le

end Papers.arxiv_2306_13111
