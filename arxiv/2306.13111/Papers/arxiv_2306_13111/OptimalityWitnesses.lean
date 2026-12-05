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
public import Papers.arxiv_2306_13111.TwoRowCoupling
public import Papers.arxiv_2306_13111.EquivalenceAndSpark
public import Papers.arxiv_2306_13111.LipschitzBounds
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Extremal Singular Vectors and Optimality of Bi-Lipschitz Constants

Optimal partition $I_0 \subseteq [D]$ and normalized left singular vectors $u, u_1, u_2$,
exact attainment of $B_0 = \sigma_1(A)$ and $A_0$ on the extremal pairs of $\alpha_A$ and
$\beta_A$, sharp iff optimality characterizations, joint universal and existential attainment
theorems, and concrete $2 \times 3$ full-spark witnesses (`stdFullSparkFrame2x3`) from
`main.tex` (`arXiv:2306.13111v1`, §2 Theorem 10,
lines 423–549) under standard Lean axioms.
-/

public section

noncomputable section

open PaperLib
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2306_13111

/-! ### Optimal partitions and normalized left singular vectors -/

/-- A subset `I₀ : Finset (Fin D)` is an optimal partition for `A` if it achieves the minimum in
$A_0 = \min_{I \subseteq [D]} \sqrt{\sigma_d^2(A[I]) + \sigma_d^2(A[I^c])}$. -/
@[expose] def IsOptimalPartition {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ)
    (I₀ : Finset (Fin D)) : Prop :=
  optimalLowerConst A =
    √(dthSingularValue (colSubmatrix A I₀) ^ 2 +
      dthSingularValue (colSubmatrix A I₀ᶜ) ^ 2)

theorem isOptimalPartition_def {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ)
    (I₀ : Finset (Fin D)) :
    IsOptimalPartition A I₀ =
      (optimalLowerConst A =
        √(dthSingularValue (colSubmatrix A I₀) ^ 2 +
          dthSingularValue (colSubmatrix A I₀ᶜ) ^ 2)) := rfl

@[simp, grind =]
theorem isOptimalPartition_iff {d D : ℕ} {A : Matrix (Fin d) (Fin D) ℝ}
    {I₀ : Finset (Fin D)} :
    IsOptimalPartition A I₀ ↔
      optimalLowerConst A =
        √(dthSingularValue (colSubmatrix A I₀) ^ 2 +
          dthSingularValue (colSubmatrix A I₀ᶜ) ^ 2) := Iff.rfl

/-- Squared attainment identity $A_0^2 = \sigma_d^2(A[I_0]) + \sigma_d^2(A[I_0^c])$ for an
optimal partition `I₀`. -/
theorem IsOptimalPartition.sq_eq {d D : ℕ} {A : Matrix (Fin d) (Fin D) ℝ}
    {I₀ : Finset (Fin D)} (hI : IsOptimalPartition A I₀) :
    optimalLowerConst A ^ 2 =
      dthSingularValue (colSubmatrix A I₀) ^ 2 +
        dthSingularValue (colSubmatrix A I₀ᶜ) ^ 2 := by
  rw [isOptimalPartition_iff.mp hI, Real.sq_sqrt (by positivity)]

/-- Every matrix `A : Matrix (Fin d) (Fin D) ℝ` admits an optimal partition `I₀`. -/
theorem exists_isOptimalPartition {d D : ℕ} (A : Matrix (Fin d) (Fin D) ℝ) :
    ∃ I₀ : Finset (Fin D), IsOptimalPartition A I₀ := by
  let f : Finset (Fin D) → ℝ := fun I ↦
    √(dthSingularValue (colSubmatrix A I) ^ 2 +
      dthSingularValue (colSubmatrix A Iᶜ) ^ 2)
  obtain ⟨I₀, -, hmin⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  refine ⟨I₀, isOptimalPartition_iff.mpr (le_antisymm (optimalLowerConst_le_sqrt A I₀) ?_)⟩
  rw [optimalLowerConst_def]
  exact Finset.le_inf' Finset.univ_nonempty f fun I _ ↦ hmin I (Finset.mem_univ I)

/-- A vector `u : EuclideanSpace ℝ (Fin d)` is a normalized $k$-th left singular vector of `M`
if $\|u\| = 1$ and $(M M^T) u = \sigma_k(M)^2 u$. -/
@[expose] def IsUnitLeftSingularVector {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix (Fin d) κ ℝ) (k : ℕ) (u : EuclideanSpace ℝ (Fin d)) : Prop :=
  ‖u‖ = 1 ∧ Matrix.toEuclideanLin (M * Mᵀ) u = (Matrix.singularValue M k ^ 2) • u

theorem isUnitLeftSingularVector_def {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix (Fin d) κ ℝ) (k : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    IsUnitLeftSingularVector M k u =
      (‖u‖ = 1 ∧ Matrix.toEuclideanLin (M * Mᵀ) u = (Matrix.singularValue M k ^ 2) • u) := rfl

@[simp, grind =]
theorem isUnitLeftSingularVector_iff {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : Matrix (Fin d) κ ℝ} {k : ℕ} {u : EuclideanSpace ℝ (Fin d)} :
    IsUnitLeftSingularVector M k u ↔
      ‖u‖ = 1 ∧ Matrix.toEuclideanLin (M * Mᵀ) u = (Matrix.singularValue M k ^ 2) • u :=
  Iff.rfl

/-- Norm of a normalized left singular vector equals `1`. -/
theorem IsUnitLeftSingularVector.norm_eq_one {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : Matrix (Fin d) κ ℝ} {k : ℕ} {u : EuclideanSpace ℝ (Fin d)}
    (hu : IsUnitLeftSingularVector M k u) : ‖u‖ = 1 := hu.1

/-- For a normalized $k$-th left singular vector `u` of `M`,
$\sum_j \langle u, m_j \rangle^2 = \sigma_k(M)^2$. -/
theorem IsUnitLeftSingularVector.sum_inner_sq_eq {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : Matrix (Fin d) κ ℝ} {k : ℕ} {u : EuclideanSpace ℝ (Fin d)}
    (hu : IsUnitLeftSingularVector M k u) :
    (∑ j : κ, ⟪u, Matrix.frameCol M j⟫_ℝ ^ 2) = Matrix.singularValue M k ^ 2 := by
  rw [← norm_toEuclideanLin_transpose_sq]
  have hmul : Matrix.toEuclideanLin (M * Mᵀ) =
      Matrix.toEuclideanLin M ∘ₗ Matrix.toEuclideanLin Mᵀ :=
    Matrix.toLpLin_mul 2 2 2 M Mᵀ
  have hinner : ⟪u, Matrix.toEuclideanLin (M * Mᵀ) u⟫_ℝ = ‖Matrix.toEuclideanLin Mᵀ u‖ ^ 2 := by
    rw [hmul, LinearMap.comp_apply]
    have hadj : Matrix.toEuclideanLin M = (Matrix.toEuclideanLin Mᵀ).adjoint := by
      have h : M = (Mᵀ)ᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
      conv_lhs => rw [h]
      exact Matrix.toEuclideanLin_conjTranspose_eq_adjoint Mᵀ
    rw [hadj, LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  rw [← hinner, hu.2, inner_smul_right, real_inner_self_eq_norm_sq, hu.1, one_pow, mul_one]

/-- Existence of a normalized $k$-th left singular vector `u` for every matrix
`M : Matrix (Fin d) κ ℝ` when $k < d$. -/
theorem exists_isUnitLeftSingularVector {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix (Fin d) κ ℝ) {k : ℕ} (hk : k < d) :
    ∃ u : EuclideanSpace ℝ (Fin d), IsUnitLeftSingularVector M k u := by
  let T : EuclideanSpace ℝ κ →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := Matrix.toEuclideanLin M
  let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) :=
    ⟨k, by simpa [finrank_euclideanSpace_fin] using hk⟩
  let u : EuclideanSpace ℝ (Fin d) := T.adjoint.rightSingularBasis idx
  refine ⟨u, ?_, ?_⟩
  · exact T.adjoint.rightSingularBasis.norm_eq_one idx
  · have hadj : LinearMap.adjoint T = Matrix.toEuclideanLin Mᵀ := by
      have h : Mᵀ = Mᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
      rw [h]
      exact (Matrix.toEuclideanLin_conjTranspose_eq_adjoint M).symm
    have heig := T.adjoint.adjoint_comp_self_rightSingularBasis idx
    rw [LinearMap.adjoint_adjoint, LinearMap.comp_apply] at heig
    have hsv : T.adjoint.singularValues idx = Matrix.singularValue M k := by
      rw [LinearMap.singularValues_adjoint, Matrix.singularValue_def]
    rw [hsv] at heig
    rwa [Matrix.toLpLin_mul 2 2 2 M Mᵀ, LinearMap.comp_apply, ← hadj]

/-! ### Exact extremal attainment for $\alpha_A$ and $\beta_A$ -/

/-- For any unit vector $u \in \mathbb{R}^d$, $\mathbf{d}_{\mathrm{PR}}([u], [0]) = 1$. -/
theorem dist_phaseQuotientMk_unit_zero {d : ℕ} {u : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) : dist (phaseQuotientMk u) (phaseQuotientMk 0) = 1 := by
  rw [dist_phaseQuotientMk, sub_zero, add_zero, hu, min_self]

/-- Representative-level upper bound attainment for $\alpha_A$:
$\|\alpha_A(u) - \alpha_A(0)\| = B_0$ for any unit principal left singular vector `u`. -/
theorem norm_alphaRaw_unit_sub_zero_eq_optimalUpperConst {d D : ℕ}
    {A : Matrix (Fin d) (Fin D) ℝ} {u : EuclideanSpace ℝ (Fin d)}
    (hu : IsUnitLeftSingularVector A 0 u) :
    ‖alphaRaw A u - alphaRaw A 0‖ = optimalUpperConst A := by
  refine (sq_eq_sq₀ (norm_nonneg _) (optimalUpperConst_nonneg A)).mp ?_
  rw [alphaRaw_zero, sub_zero, EuclideanSpace.norm_sq_eq]
  simp only [alphaRaw_apply, Real.norm_eq_abs, sq_abs]
  rw [hu.sum_inner_sq_eq, optimalUpperConst_def, topSingularValue_def]

/-- For any unit vector $u \in \mathbb{R}^d$,
$\mathbf{d}\left(\left[\begin{smallmatrix} u^T \\ 0 \end{smallmatrix}\right], [0]\right) = 1$. -/
theorem dist_permQuotientMk_twoRowMatrix_unit_zero {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    dist (permQuotientMk (twoRowMatrix u 0)) (permQuotientMk 0) = 1 := by
  rw [dist_permQuotientMk_two, Matrix.mul_zero, sub_zero]
  have hnorm : ‖twoRowMatrix u 0‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [frobenius_norm_sq_twoRowMatrix, hu, norm_zero, one_pow, zero_pow two_ne_zero, add_zero]
  rw [hnorm, min_self]

/-- Representative-level upper bound attainment for $\beta_A$:
$\|\beta_A(\left[\begin{smallmatrix} u^T \\ 0 \end{smallmatrix}\right]) - \beta_A(0)\|_F = B_0$
for any unit principal left singular vector `u`. -/
theorem norm_betaRaw_twoRowMatrix_unit_sub_zero_eq_optimalUpperConst {d D : ℕ}
    {A : Matrix (Fin d) (Fin D) ℝ} {u : EuclideanSpace ℝ (Fin d)}
    (hu : IsUnitLeftSingularVector A 0 u) :
    ‖betaRaw A (twoRowMatrix u 0) - betaRaw A 0‖ = optimalUpperConst A := by
  refine (sq_eq_sq₀ (norm_nonneg _) (optimalUpperConst_nonneg A)).mp ?_
  have halpha : ‖alphaRaw A u‖ = optimalUpperConst A := by
    simpa [alphaRaw_zero] using norm_alphaRaw_unit_sub_zero_eq_optimalUpperConst hu
  rw [betaRaw_zero, sub_zero]
  conv_lhs => rw [← sub_zero (betaRaw A (twoRowMatrix u 0)), ← betaRaw_zero A,
    ← twoRowMatrix_zero_zero, frobenius_norm_sq_betaRaw_sub_twoRowMatrix]
  rw [sub_zero, add_zero, sub_zero, alphaRaw_zero, sub_zero, halpha, norm_analysisOp_sq,
    sub_zero, sub_zero, hu.sum_inner_sq_eq, optimalUpperConst_def, topSingularValue_def]
  ring

/-- For unit vectors $u_1, u_2 \in \mathbb{R}^d$,
$\mathbf{d}_{\mathrm{PR}}([u_1 + u_2], [u_1 - u_2]) = 2$. -/
theorem dist_phaseQuotientMk_add_sub_eq_two {d : ℕ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin d)} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) :
    dist (phaseQuotientMk (u₁ + u₂)) (phaseQuotientMk (u₁ - u₂)) = 2 := by
  have hsub : (u₁ + u₂) - (u₁ - u₂) = (2 : ℝ) • u₂ := by
    ext i; simp [two_mul]
  have hadd : (u₁ + u₂) + (u₁ - u₂) = (2 : ℝ) • u₁ := by
    ext i; simp [two_mul]
  rw [dist_phaseQuotientMk, hsub, hadd, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    hu₁, hu₂, mul_one, min_self]

/-- Representative-level lower bound attainment for $\alpha_A$:
$\|\alpha_A(u_1 + u_2) - \alpha_A(u_1 - u_2)\| = 2 A_0$ when $I_0$ is an optimal partition and
$u_1, u_2$ are unit $d$-th left singular vectors of $A[I_0]$ and $A[I_0^c]$. -/
theorem norm_alphaRaw_add_sub_sub_eq_optimalLowerConst {d D : ℕ}
    {A : Matrix (Fin d) (Fin D) ℝ} {I₀ : Finset (Fin D)}
    (hI : IsOptimalPartition A I₀) {u₁ u₂ : EuclideanSpace ℝ (Fin d)}
    (hu₁ : IsUnitLeftSingularVector (colSubmatrix A I₀) (d - 1) u₁)
    (hu₂ : IsUnitLeftSingularVector (colSubmatrix A I₀ᶜ) (d - 1) u₂) :
    ‖alphaRaw A (u₁ + u₂) - alphaRaw A (u₁ - u₂)‖ = 2 * optimalLowerConst A := by
  have hle : 2 * optimalLowerConst A ≤ ‖alphaRaw A (u₁ + u₂) - alphaRaw A (u₁ - u₂)‖ := by
    have hlow := optimalLowerConst_mul_dist_le_norm_alphaRaw_sub A (u₁ + u₂) (u₁ - u₂)
    rwa [dist_phaseQuotientMk_add_sub_eq_two hu₁.norm_eq_one hu₂.norm_eq_one, mul_comm] at hlow
  have hge : ‖alphaRaw A (u₁ + u₂) - alphaRaw A (u₁ - u₂)‖ ≤ 2 * optimalLowerConst A := by
    have hsq : ‖alphaRaw A (u₁ + u₂) - alphaRaw A (u₁ - u₂)‖ ^ 2 ≤
        (2 * optimalLowerConst A) ^ 2 := by
      rw [norm_alphaRaw_sub_sq, ← Finset.sum_add_sum_compl I₀]
      have hterm₁ (k : Fin D) :
          (|⟪u₁ + u₂, Matrix.frameCol A k⟫_ℝ| -
              |⟪u₁ - u₂, Matrix.frameCol A k⟫_ℝ|) ^ 2 ≤
            4 * ⟪u₁, Matrix.frameCol A k⟫_ℝ ^ 2 := by
        rw [sq_abs_sub_abs_eq_min_sq, ← inner_sub_left, ← inner_add_left]
        have hid : (u₁ + u₂) - (u₁ - u₂) = (2 : ℝ) • u₂ := by ext i; simp [two_mul]
        have hid' : (u₁ + u₂) + (u₁ - u₂) = (2 : ℝ) • u₁ := by ext i; simp [two_mul]
        rw [hid, hid', real_inner_smul_left, real_inner_smul_left, mul_pow, mul_pow]
        have hmin := min_le_right ((2 : ℝ) ^ 2 * ⟪u₂, Matrix.frameCol A k⟫_ℝ ^ 2)
          ((2 : ℝ) ^ 2 * ⟪u₁, Matrix.frameCol A k⟫_ℝ ^ 2)
        linarith
      have hterm₂ (k : Fin D) :
          (|⟪u₁ + u₂, Matrix.frameCol A k⟫_ℝ| -
              |⟪u₁ - u₂, Matrix.frameCol A k⟫_ℝ|) ^ 2 ≤
            4 * ⟪u₂, Matrix.frameCol A k⟫_ℝ ^ 2 := by
        rw [sq_abs_sub_abs_eq_min_sq, ← inner_sub_left, ← inner_add_left]
        have hid : (u₁ + u₂) - (u₁ - u₂) = (2 : ℝ) • u₂ := by ext i; simp [two_mul]
        have hid' : (u₁ + u₂) + (u₁ - u₂) = (2 : ℝ) • u₁ := by ext i; simp [two_mul]
        rw [hid, hid', real_inner_smul_left, real_inner_smul_left, mul_pow, mul_pow]
        have hmin := min_le_left ((2 : ℝ) ^ 2 * ⟪u₂, Matrix.frameCol A k⟫_ℝ ^ 2)
          ((2 : ℝ) ^ 2 * ⟪u₁, Matrix.frameCol A k⟫_ℝ ^ 2)
        linarith
      have hs₁ : (∑ k ∈ I₀, (|⟪u₁ + u₂, Matrix.frameCol A k⟫_ℝ| -
            |⟪u₁ - u₂, Matrix.frameCol A k⟫_ℝ|) ^ 2) ≤
          4 * dthSingularValue (colSubmatrix A I₀) ^ 2 := by
        calc (∑ k ∈ I₀, (|⟪u₁ + u₂, Matrix.frameCol A k⟫_ℝ| -
              |⟪u₁ - u₂, Matrix.frameCol A k⟫_ℝ|) ^ 2)
            ≤ ∑ k ∈ I₀, 4 * ⟪u₁, Matrix.frameCol A k⟫_ℝ ^ 2 :=
              Finset.sum_le_sum fun k _ ↦ hterm₁ k
          _ = 4 * ∑ k ∈ I₀, ⟪u₁, Matrix.frameCol A k⟫_ℝ ^ 2 := by rw [← Finset.mul_sum]
          _ = 4 * ∑ j : I₀, ⟪u₁, Matrix.frameCol (colSubmatrix A I₀) j⟫_ℝ ^ 2 := by
              rw [sum_inner_frameCol_colSubmatrix_sq]
          _ = 4 * dthSingularValue (colSubmatrix A I₀) ^ 2 := by
              rw [hu₁.sum_inner_sq_eq, dthSingularValue_def]
      have hs₂ : (∑ k ∈ I₀ᶜ, (|⟪u₁ + u₂, Matrix.frameCol A k⟫_ℝ| -
            |⟪u₁ - u₂, Matrix.frameCol A k⟫_ℝ|) ^ 2) ≤
          4 * dthSingularValue (colSubmatrix A I₀ᶜ) ^ 2 := by
        calc (∑ k ∈ I₀ᶜ, (|⟪u₁ + u₂, Matrix.frameCol A k⟫_ℝ| -
              |⟪u₁ - u₂, Matrix.frameCol A k⟫_ℝ|) ^ 2)
            ≤ ∑ k ∈ I₀ᶜ, 4 * ⟪u₂, Matrix.frameCol A k⟫_ℝ ^ 2 :=
              Finset.sum_le_sum fun k _ ↦ hterm₂ k
          _ = 4 * ∑ k ∈ I₀ᶜ, ⟪u₂, Matrix.frameCol A k⟫_ℝ ^ 2 := by rw [← Finset.mul_sum]
          _ = 4 * ∑ j : (I₀ᶜ : Finset (Fin D)),
                ⟪u₂, Matrix.frameCol (colSubmatrix A I₀ᶜ) j⟫_ℝ ^ 2 := by
              rw [sum_inner_frameCol_colSubmatrix_sq]
          _ = 4 * dthSingularValue (colSubmatrix A I₀ᶜ) ^ 2 := by
              rw [hu₂.sum_inner_sq_eq, dthSingularValue_def]
      calc (∑ k ∈ I₀, (|⟪u₁ + u₂, Matrix.frameCol A k⟫_ℝ| -
              |⟪u₁ - u₂, Matrix.frameCol A k⟫_ℝ|) ^ 2) +
            (∑ k ∈ I₀ᶜ, (|⟪u₁ + u₂, Matrix.frameCol A k⟫_ℝ| -
              |⟪u₁ - u₂, Matrix.frameCol A k⟫_ℝ|) ^ 2)
          ≤ 4 * dthSingularValue (colSubmatrix A I₀) ^ 2 +
              4 * dthSingularValue (colSubmatrix A I₀ᶜ) ^ 2 := add_le_add hs₁ hs₂
        _ = (2 * optimalLowerConst A) ^ 2 := by
            rw [mul_pow, hI.sq_eq]; ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _)
      (mul_nonneg (by positivity) (optimalLowerConst_nonneg A)) two_ne_zero).mp hsq
  exact le_antisymm hge hle

/-- For unit vectors $u_1, u_2 \in \mathbb{R}^d$,
$\mathbf{d}\left(\left[\begin{smallmatrix} (u_1 + u_2)^T \\ 0 \end{smallmatrix}\right],
\left[\begin{smallmatrix} u_1^T \\ u_2^T \end{smallmatrix}\right]\right) = \sqrt{2}$. -/
theorem dist_permQuotientMk_xmin_ymin_eq_sqrt_two {d : ℕ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin d)} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) :
    dist (permQuotientMk (twoRowMatrix (u₁ + u₂) 0))
      (permQuotientMk (twoRowMatrix u₁ u₂)) = √2 := by
  refine (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg 2)).mp ?_
  rw [Real.sq_sqrt (by positivity), dist_permQuotientMk_two, swapMatrix_mul_twoRowMatrix]
  have hnorm₁ : ‖twoRowMatrix (u₁ + u₂) 0 - twoRowMatrix u₁ u₂‖ = √2 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp ?_
    rw [← twoRowMatrix_sub, frobenius_norm_sq_twoRowMatrix, Real.sq_sqrt (by positivity)]
    have h1 : (u₁ + u₂) - u₁ = u₂ := by ext i; simp
    have h2 : (0 : EuclideanSpace ℝ (Fin d)) - u₂ = -u₂ := zero_sub u₂
    rw [h1, h2, norm_neg, hu₂]
    norm_num
  have hnorm₂ : ‖twoRowMatrix (u₁ + u₂) 0 - twoRowMatrix u₂ u₁‖ = √2 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp ?_
    rw [← twoRowMatrix_sub, frobenius_norm_sq_twoRowMatrix, Real.sq_sqrt (by positivity)]
    have h1 : (u₁ + u₂) - u₂ = u₁ := by ext i; simp
    have h2 : (0 : EuclideanSpace ℝ (Fin d)) - u₁ = -u₁ := zero_sub u₁
    rw [h1, h2, norm_neg, hu₁]
    norm_num
  rw [hnorm₁, hnorm₂, min_self, Real.sq_sqrt (by positivity)]

/-- Representative-level lower bound attainment for $\beta_A$:
$\|\beta_A(X_{\min}) - \beta_A(Y_{\min})\|_F = \sqrt{2} A_0$ when $I_0$ is an optimal partition
and $u_1, u_2$ are unit $d$-th left singular vectors of $A[I_0]$ and $A[I_0^c]$. -/
theorem norm_betaRaw_xmin_sub_ymin_eq_optimalLowerConst {d D : ℕ}
    {A : Matrix (Fin d) (Fin D) ℝ} {I₀ : Finset (Fin D)}
    (hI : IsOptimalPartition A I₀) {u₁ u₂ : EuclideanSpace ℝ (Fin d)}
    (hu₁ : IsUnitLeftSingularVector (colSubmatrix A I₀) (d - 1) u₁)
    (hu₂ : IsUnitLeftSingularVector (colSubmatrix A I₀ᶜ) (d - 1) u₂) :
    ‖betaRaw A (twoRowMatrix (u₁ + u₂) 0) - betaRaw A (twoRowMatrix u₁ u₂)‖ =
      √2 * optimalLowerConst A := by
  refine (sq_eq_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg 2) (optimalLowerConst_nonneg A))).mp ?_
  rw [frobenius_norm_sq_betaRaw_sub_twoRowMatrix, add_zero, sub_zero]
  have hzero : (u₁ + u₂) - u₁ - u₂ = 0 := by ext i; simp [add_sub_cancel_left]
  rw [hzero, map_zero, norm_zero, zero_pow two_ne_zero, add_zero,
    norm_alphaRaw_add_sub_sub_eq_optimalLowerConst hI hu₁ hu₂]
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  ring

/-! ### Sharp iff optimality characterizations for $\alpha_A$ and $\beta_A$ -/

/-- When $1 \le d$, `B` is a global Lipschitz upper bound for $\alpha_A$ on `PhaseQuotient d`
if and only if `optimalUpperConst A ≤ B`. -/
theorem forall_norm_alphaMap_sub_le_iff {d D : ℕ} (hd : 1 ≤ d)
    (A : Matrix (Fin d) (Fin D) ℝ) (B : ℝ) :
    (∀ p q : PhaseQuotient d, ‖alphaMap A p - alphaMap A q‖ ≤ B * dist p q) ↔
      optimalUpperConst A ≤ B := by
  refine ⟨fun h ↦ ?_, fun hB p q ↦
    (norm_alphaMap_sub_le_optimalUpperConst A p q).trans
      (mul_le_mul_of_nonneg_right hB dist_nonneg)⟩
  obtain ⟨u, hu⟩ := exists_isUnitLeftSingularVector A (k := 0) hd
  have hpt := h (phaseQuotientMk u) (phaseQuotientMk 0)
  rw [alphaMap_mk, alphaMap_mk, norm_alphaRaw_unit_sub_zero_eq_optimalUpperConst hu,
    dist_phaseQuotientMk_unit_zero hu.norm_eq_one, mul_one] at hpt
  exact hpt

/-- When $1 \le d$, `B` is a global Lipschitz upper bound for $\beta_A$ on `PermQuotient 2 d`
if and only if `optimalUpperConst A ≤ B`. -/
theorem forall_norm_betaMap_two_sub_le_iff {d D : ℕ} (hd : 1 ≤ d)
    (A : Matrix (Fin d) (Fin D) ℝ) (B : ℝ) :
    (∀ P Q : PermQuotient 2 d, ‖betaMap (n := 2) A P - betaMap (n := 2) A Q‖ ≤ B * dist P Q) ↔
      optimalUpperConst A ≤ B := by
  refine ⟨fun h ↦ ?_, fun hB P Q ↦
    (norm_betaMap_two_sub_le_optimalUpperConst A P Q).trans
      (mul_le_mul_of_nonneg_right hB dist_nonneg)⟩
  obtain ⟨u, hu⟩ := exists_isUnitLeftSingularVector A (k := 0) hd
  have hpt := h (permQuotientMk (twoRowMatrix u 0)) (permQuotientMk 0)
  rw [betaMap_mk, betaMap_mk, norm_betaRaw_twoRowMatrix_unit_sub_zero_eq_optimalUpperConst hu,
    dist_permQuotientMk_twoRowMatrix_unit_zero hu.norm_eq_one, mul_one] at hpt
  exact hpt

/-- When $1 \le d$, `L` is a global Lipschitz lower bound for $\alpha_A$ on `PhaseQuotient d`
if and only if `L ≤ optimalLowerConst A`. -/
theorem forall_le_norm_alphaMap_sub_iff {d D : ℕ} (hd : 1 ≤ d)
    (A : Matrix (Fin d) (Fin D) ℝ) (L : ℝ) :
    (∀ p q : PhaseQuotient d, L * dist p q ≤ ‖alphaMap A p - alphaMap A q‖) ↔
      L ≤ optimalLowerConst A := by
  refine ⟨fun h ↦ ?_, fun hL p q ↦
    (mul_le_mul_of_nonneg_right hL dist_nonneg).trans
      (optimalLowerConst_mul_dist_le_norm_alphaMap_sub A p q)⟩
  obtain ⟨I₀, hI⟩ := exists_isOptimalPartition A
  have hk : d - 1 < d := Nat.sub_lt hd Nat.one_pos
  obtain ⟨u₁, hu₁⟩ := exists_isUnitLeftSingularVector (colSubmatrix A I₀) hk
  obtain ⟨u₂, hu₂⟩ := exists_isUnitLeftSingularVector (colSubmatrix A I₀ᶜ) hk
  have hpt := h (phaseQuotientMk (u₁ + u₂)) (phaseQuotientMk (u₁ - u₂))
  rw [alphaMap_mk, alphaMap_mk, norm_alphaRaw_add_sub_sub_eq_optimalLowerConst hI hu₁ hu₂,
    dist_phaseQuotientMk_add_sub_eq_two hu₁.norm_eq_one hu₂.norm_eq_one] at hpt
  linarith

/-- When $1 \le d$, `L` is a global Lipschitz lower bound for $\beta_A$ on `PermQuotient 2 d`
if and only if `L ≤ optimalLowerConst A`. -/
theorem forall_le_norm_betaMap_two_sub_iff {d D : ℕ} (hd : 1 ≤ d)
    (A : Matrix (Fin d) (Fin D) ℝ) (L : ℝ) :
    (∀ P Q : PermQuotient 2 d, L * dist P Q ≤ ‖betaMap (n := 2) A P - betaMap (n := 2) A Q‖) ↔
      L ≤ optimalLowerConst A := by
  refine ⟨fun h ↦ ?_, fun hL P Q ↦
    (mul_le_mul_of_nonneg_right hL dist_nonneg).trans
      (optimalLowerConst_mul_dist_le_norm_betaMap_two_sub A P Q)⟩
  obtain ⟨I₀, hI⟩ := exists_isOptimalPartition A
  have hk : d - 1 < d := Nat.sub_lt hd Nat.one_pos
  obtain ⟨u₁, hu₁⟩ := exists_isUnitLeftSingularVector (colSubmatrix A I₀) hk
  obtain ⟨u₂, hu₂⟩ := exists_isUnitLeftSingularVector (colSubmatrix A I₀ᶜ) hk
  have hpt := h (permQuotientMk (twoRowMatrix (u₁ + u₂) 0))
    (permQuotientMk (twoRowMatrix u₁ u₂))
  rw [betaMap_mk, betaMap_mk, norm_betaRaw_xmin_sub_ymin_eq_optimalLowerConst hI hu₁ hu₂,
    dist_permQuotientMk_xmin_ymin_eq_sqrt_two hu₁.norm_eq_one hu₂.norm_eq_one,
    mul_comm √2 _] at hpt
  have hsqrt : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  exact le_of_mul_le_mul_right hpt hsqrt

/-! ### Joint universal and existential attainment theorems -/

/-- Joint attainment predicate for Theorem 10: given partition `I₀` and
vectors `u, u₁, u₂`, the pairs `([u], [0])`, `([uᵀ; 0], [0])`, `([u₁ + u₂], [u₁ - u₂])`, and
`([(u₁ + u₂)ᵀ; 0], [u₁ᵀ; u₂ᵀ])` have strictly positive quotient distances and attain the
upper and lower Lipschitz bounds $B_0$ and $A_0$ for both $\alpha_A$ and $\beta_A$. -/
abbrev AchievesOptimalLipschitzBounds {d D : ℕ}
    (A : Matrix (Fin d) (Fin D) ℝ) (u u₁ u₂ : EuclideanSpace ℝ (Fin d)) : Prop :=
  0 < dist (phaseQuotientMk u) (phaseQuotientMk 0) ∧
    ‖alphaMap A (phaseQuotientMk u) - alphaMap A (phaseQuotientMk 0)‖ =
      optimalUpperConst A * dist (phaseQuotientMk u) (phaseQuotientMk 0) ∧
    0 < dist (permQuotientMk (twoRowMatrix u 0)) (permQuotientMk 0) ∧
    ‖betaMap (n := 2) A (permQuotientMk (twoRowMatrix u 0)) -
        betaMap (n := 2) A (permQuotientMk 0)‖ =
      optimalUpperConst A * dist (permQuotientMk (twoRowMatrix u 0)) (permQuotientMk 0) ∧
    0 < dist (phaseQuotientMk (u₁ + u₂)) (phaseQuotientMk (u₁ - u₂)) ∧
    ‖alphaMap A (phaseQuotientMk (u₁ + u₂)) - alphaMap A (phaseQuotientMk (u₁ - u₂))‖ =
      optimalLowerConst A * dist (phaseQuotientMk (u₁ + u₂)) (phaseQuotientMk (u₁ - u₂)) ∧
    0 < dist (permQuotientMk (twoRowMatrix (u₁ + u₂) 0)) (permQuotientMk (twoRowMatrix u₁ u₂)) ∧
    ‖betaMap (n := 2) A (permQuotientMk (twoRowMatrix (u₁ + u₂) 0)) -
        betaMap (n := 2) A (permQuotientMk (twoRowMatrix u₁ u₂))‖ =
      optimalLowerConst A *
        dist (permQuotientMk (twoRowMatrix (u₁ + u₂) 0)) (permQuotientMk (twoRowMatrix u₁ u₂))

theorem achievesOptimalLipschitzBounds_def {d D : ℕ}
    (A : Matrix (Fin d) (Fin D) ℝ) (u u₁ u₂ : EuclideanSpace ℝ (Fin d)) :
    AchievesOptimalLipschitzBounds A u u₁ u₂ =
      (0 < dist (phaseQuotientMk u) (phaseQuotientMk 0) ∧
        ‖alphaMap A (phaseQuotientMk u) - alphaMap A (phaseQuotientMk 0)‖ =
          optimalUpperConst A * dist (phaseQuotientMk u) (phaseQuotientMk 0) ∧
        0 < dist (permQuotientMk (twoRowMatrix u 0)) (permQuotientMk 0) ∧
        ‖betaMap (n := 2) A (permQuotientMk (twoRowMatrix u 0)) -
            betaMap (n := 2) A (permQuotientMk 0)‖ =
          optimalUpperConst A * dist (permQuotientMk (twoRowMatrix u 0)) (permQuotientMk 0) ∧
        0 < dist (phaseQuotientMk (u₁ + u₂)) (phaseQuotientMk (u₁ - u₂)) ∧
        ‖alphaMap A (phaseQuotientMk (u₁ + u₂)) - alphaMap A (phaseQuotientMk (u₁ - u₂))‖ =
          optimalLowerConst A * dist (phaseQuotientMk (u₁ + u₂)) (phaseQuotientMk (u₁ - u₂)) ∧
        0 < dist (permQuotientMk (twoRowMatrix (u₁ + u₂) 0))
          (permQuotientMk (twoRowMatrix u₁ u₂)) ∧
        ‖betaMap (n := 2) A (permQuotientMk (twoRowMatrix (u₁ + u₂) 0)) -
            betaMap (n := 2) A (permQuotientMk (twoRowMatrix u₁ u₂))‖ =
          optimalLowerConst A *
            dist (permQuotientMk (twoRowMatrix (u₁ + u₂) 0))
              (permQuotientMk (twoRowMatrix u₁ u₂))) := rfl

/-- Universal extremal attainment for Theorem 10: given any optimal partition
`I₀`, normalized principal left singular vector `u` of `A`, and normalized $d$-th left singular
vectors `u₁`, `u₂` of `A[I₀]` and `A[I₀ᶜ]`, all four Lipschitz attainment equalities and strictly
positive quotient distances hold. -/
theorem forall_optimal_singular_vectors_achieving_lipschitz_bounds {d D : ℕ}
    (A : Matrix (Fin d) (Fin D) ℝ) (I₀ : Finset (Fin D)) (hI : IsOptimalPartition A I₀)
    (u : EuclideanSpace ℝ (Fin d)) (hu : IsUnitLeftSingularVector A 0 u)
    (u₁ : EuclideanSpace ℝ (Fin d))
    (hu₁ : IsUnitLeftSingularVector (colSubmatrix A I₀) (d - 1) u₁)
    (u₂ : EuclideanSpace ℝ (Fin d))
    (hu₂ : IsUnitLeftSingularVector (colSubmatrix A I₀ᶜ) (d - 1) u₂) :
    AchievesOptimalLipschitzBounds A u u₁ u₂ := by
  have hd1 := dist_phaseQuotientMk_unit_zero hu.norm_eq_one
  have hn1 := norm_alphaRaw_unit_sub_zero_eq_optimalUpperConst hu
  have hd2 := dist_permQuotientMk_twoRowMatrix_unit_zero hu.norm_eq_one
  have hn2 := norm_betaRaw_twoRowMatrix_unit_sub_zero_eq_optimalUpperConst hu
  have hd3 := dist_phaseQuotientMk_add_sub_eq_two hu₁.norm_eq_one hu₂.norm_eq_one
  have hn3 := norm_alphaRaw_add_sub_sub_eq_optimalLowerConst hI hu₁ hu₂
  have hd4 := dist_permQuotientMk_xmin_ymin_eq_sqrt_two hu₁.norm_eq_one hu₂.norm_eq_one
  have hn4 := norm_betaRaw_xmin_sub_ymin_eq_optimalLowerConst hI hu₁ hu₂
  refine ⟨by rw [hd1]; exact zero_lt_one, ?_, by rw [hd2]; exact zero_lt_one, ?_,
    by rw [hd3]; norm_num, ?_, by rw [hd4]; exact Real.sqrt_pos.mpr (by norm_num), ?_⟩
  · rw [alphaMap_mk, alphaMap_mk, hn1, hd1, mul_one]
  · rw [betaMap_mk, betaMap_mk, hn2, hd2, mul_one]
  · rw [alphaMap_mk, alphaMap_mk, hn3, hd3, mul_comm]
  · rw [betaMap_mk, betaMap_mk, hn4, hd4, mul_comm]

/-- Existential extremal attainment for Theorem 10: when $1 \le d$, there exist
an optimal partition `I₀`, normalized principal left singular vector `u`, and normalized $d$-th left
singular vectors `u₁`, `u₂` simultaneously achieving the upper and lower Lipschitz bounds of both
$\alpha_A$ and $\beta_A$. -/
theorem exists_optimal_singular_vectors_achieving_lipschitz_bounds {d D : ℕ} (hd : 1 ≤ d)
    (A : Matrix (Fin d) (Fin D) ℝ) :
    ∃ (I₀ : Finset (Fin D)) (u u₁ u₂ : EuclideanSpace ℝ (Fin d)),
      IsOptimalPartition A I₀ ∧
      IsUnitLeftSingularVector A 0 u ∧
      IsUnitLeftSingularVector (colSubmatrix A I₀) (d - 1) u₁ ∧
      IsUnitLeftSingularVector (colSubmatrix A I₀ᶜ) (d - 1) u₂ ∧
      AchievesOptimalLipschitzBounds A u u₁ u₂ := by
  obtain ⟨I₀, hI⟩ := exists_isOptimalPartition A
  obtain ⟨u, hu⟩ := exists_isUnitLeftSingularVector A (k := 0) hd
  have hk : d - 1 < d := Nat.sub_lt hd Nat.one_pos
  obtain ⟨u₁, hu₁⟩ := exists_isUnitLeftSingularVector (colSubmatrix A I₀) hk
  obtain ⟨u₂, hu₂⟩ := exists_isUnitLeftSingularVector (colSubmatrix A I₀ᶜ) hk
  exact ⟨I₀, u, u₁, u₂, hI, hu, hu₁, hu₂,
    forall_optimal_singular_vectors_achieving_lipschitz_bounds A I₀ hI u hu u₁ hu₁ u₂ hu₂⟩

/-! ### Non-degenerate $2 \times 3$ full-spark witnesses (`stdFullSparkFrame2x3`) -/

/-- Non-degenerate $2 \times 3$ witness: `stdFullSparkFrame2x3` has strictly positive
`optimalLowerConst` and induces bi-Lipschitz embeddings `alphaMap` and `betaMap (n := 2)` with
identical constants `optimalLowerConst stdFullSparkFrame2x3` and
`optimalUpperConst stdFullSparkFrame2x3`. -/
theorem isBiLipschitzMap_stdFullSparkFrame2x3 :
    0 < optimalLowerConst stdFullSparkFrame2x3 ∧
      IsBiLipschitzMap (alphaMap stdFullSparkFrame2x3)
        (optimalLowerConst stdFullSparkFrame2x3) (optimalUpperConst stdFullSparkFrame2x3) ∧
      IsBiLipschitzMap (betaMap (n := 2) stdFullSparkFrame2x3)
        (optimalLowerConst stdFullSparkFrame2x3) (optimalUpperConst stdFullSparkFrame2x3) := by
  have hd : 1 ≤ (2 : ℕ) := by decide
  refine ⟨optimalLowerConst_pos_of_isPhaseRetrievableFrame hd
      isPhaseRetrievableFrame_stdFullSparkFrame2x3,
    isBiLipschitzMap_alphaMap_and_betaMap_of_isPhaseRetrievableFrame hd
      isPhaseRetrievableFrame_stdFullSparkFrame2x3⟩

/-- Non-degenerate $2 \times 3$ witness: the columns of `stdFullSparkFrame2x3` satisfy
`InnerProductSpace.DoesStablePhaseRetrievalOn ℝ (Matrix.frameCol stdFullSparkFrame2x3) Set.univ`
with constant `(optimalLowerConst stdFullSparkFrame2x3)⁻¹`. -/
theorem doesStablePhaseRetrievalOn_stdFullSparkFrame2x3 :
    InnerProductSpace.DoesStablePhaseRetrievalOn ℝ (Matrix.frameCol stdFullSparkFrame2x3)
      Set.univ (optimalLowerConst stdFullSparkFrame2x3)⁻¹ :=
  doesStablePhaseRetrievalOn_of_isPhaseRetrievableFrame (by decide)
    isPhaseRetrievableFrame_stdFullSparkFrame2x3

/-- Non-degenerate $2 \times 3$ witness: `stdFullSparkFrame2x3` admits an optimal partition and
normalized left singular vectors simultaneously attaining its optimal upper and lower bi-Lipschitz
bounds. -/
theorem exists_optimal_singular_vectors_stdFullSparkFrame2x3 :
    ∃ (I₀ : Finset (Fin 3)) (u u₁ u₂ : EuclideanSpace ℝ (Fin 2)),
      IsOptimalPartition stdFullSparkFrame2x3 I₀ ∧
      IsUnitLeftSingularVector stdFullSparkFrame2x3 0 u ∧
      IsUnitLeftSingularVector (colSubmatrix stdFullSparkFrame2x3 I₀) 1 u₁ ∧
      IsUnitLeftSingularVector (colSubmatrix stdFullSparkFrame2x3 I₀ᶜ) 1 u₂ ∧
      AchievesOptimalLipschitzBounds stdFullSparkFrame2x3 u u₁ u₂ :=
  exists_optimal_singular_vectors_achieving_lipschitz_bounds (by decide) stdFullSparkFrame2x3

end Papers.arxiv_2306_13111
