module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangmin Jiao, "Optimal Solutions of
   Well-Posed Linear Systems via Low-Precision Right-Preconditioned GMRES with Forward and
   Backward Stabilization", arXiv:2303.04251, https://arxiv.org/abs/2303.04251. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04251.WellPosednessAndICN

import TauCeti.Analysis.Matrix.SingularValues

/-!
# SVD Conditioning Formulas and Condition-Number Conservation Law

Formalization of the Section 2.2 singular-value conditioning theorems and conservation law of
Xiangmin Jiao, *Optimal Solutions of Well-Posed Linear Systems via Low-Precision
Right-Preconditioned GMRES with Forward and Backward Stabilization* (`arXiv:2303.04251v1`),
built on `Papers.«arxiv-2303.04251».WellPosednessAndICN` under standard Lean axioms:

1. **SVD existence and singular-vector orthonormal expansion**: existence and uniqueness of
   `IsMatrixSVD`, positivity of singular values for nonsingular matrices, formulas for `‖A‖`,
   `‖A⁻¹‖`, and `A.l2CondNumber`, orthonormality and Parseval identities for `svdVec`, and action
   of `A` and `A⁻¹` on singular vectors.
2. **Intrinsic condition numbers from SVD and conservation law**: exact SVD formulas for
   $\kappa_{\delta b}(A, b)$ (`thm_condition_number_instance`), the upper bound
   `linearIntrinsicCondRhs A b ≤ A.l2CondNumber`, the repaired matrix-vector intrinsic condition
   number (`cor_cond_mat_vec`), $\kappa_{\delta x}(A, A^{-1} b)$ (`thm_cond_inv`), and the
   conservation law $\kappa_{\delta b}(A, b)\,\kappa_{\delta x}(A, A^{-1} b) = \kappa(A)$
   (`thm_conservation_condition_number`).

## Main declarations

- `Papers.«arxiv-2303.04251».exists_isMatrixSVD`,
  `Papers.«arxiv-2303.04251».isMatrixSVD_singularValues`,
  `Papers.«arxiv-2303.04251».isMatrixSVD_pos`,
  `Papers.«arxiv-2303.04251».isMatrixSVD_norms_and_l2CondNumber`
- `Papers.«arxiv-2303.04251».orthonormal_svdVec`,
  `Papers.«arxiv-2303.04251».norm_sum_smul_svdVec_sq`,
  `Papers.«arxiv-2303.04251».norm_sum_smul_svdVec`,
  `Papers.«arxiv-2303.04251».exists_svdVec_coeffs`
- `Papers.«arxiv-2303.04251».isMatrixSVD_toEuclideanLin_svdVec`,
  `Papers.«arxiv-2303.04251».isMatrixSVD_inv_toEuclideanLin_svdVec`,
  `Papers.«arxiv-2303.04251».isMatrixSVD_inv_apply_expansion`
- `Papers.«arxiv-2303.04251».thm_condition_number_instance`,
  `Papers.«arxiv-2303.04251».linearIntrinsicCondRhs_le_l2CondNumber`,
  `Papers.«arxiv-2303.04251».cor_cond_mat_vec`,
  `Papers.«arxiv-2303.04251».thm_cond_inv`,
  `Papers.«arxiv-2303.04251».thm_conservation_condition_number`

## Source correspondence

- `fbsmr.tex` (`arXiv:2303.04251v1`):
  - `\label{thm:condition-number-instance}` (lines 566–584): `thm_condition_number_instance`.
  - Line 585: `linearIntrinsicCondRhs_le_l2CondNumber`.
  - `\label{cor:cond-mat-vec}` (lines 589–593, repaired with right singular vectors
    `svdVec V i` in place of `u_i`): `cor_cond_mat_vec`.
  - `\label{thm:cond-inv}` (lines 597–613): `thm_cond_inv`.
  - `\label{thm:conservation-condition-number}` (lines 617–623):
    `thm_conservation_condition_number`.
-/

public section

namespace Papers.arxiv_2303_04251

open Filter Matrix
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator Topology

private lemma toEuclideanLin_inv_mul_self {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : IsUnit A) (v : EuclideanSpace 𝕜 n) :
    A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v := by
  apply WithLp.ofLp_injective 2
  change A⁻¹ *ᵥ (A *ᵥ v.ofLp) = v.ofLp
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA),
    Matrix.one_mulVec]

private lemma toEuclideanLin_mul_inv_self {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : IsUnit A) (v : EuclideanSpace 𝕜 n) :
    A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
  apply WithLp.ofLp_injective 2
  change A *ᵥ (A⁻¹ *ᵥ v.ofLp) = v.ofLp
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA),
    Matrix.one_mulVec]

private lemma norm_toEuclideanLin_le_l2OpNorm {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix m n 𝕜) (v : EuclideanSpace 𝕜 n) :
    ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ := by
  have h := M.l2_opNorm_mulVec v
  have heq : (EuclideanSpace.equiv m 𝕜).symm (M *ᵥ v.ofLp) = M.toEuclideanLin v := rfl
  rwa [heq] at h

/-! ### Section 2.2: SVD Conditioning Formulas and Conservation Law -/

section SVDConditioning

/-- Existence of an `IsMatrixSVD` factorization for any square matrix over an `RCLike` field. -/
theorem exists_isMatrixSVD {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (A : Matrix (Fin n) (Fin n) 𝕜) :
    ∃ U V : unitaryGroup (Fin n) 𝕜,
      IsMatrixSVD A U V (fun i : Fin n ↦ (toEuclideanLin A).singularValues i) := by
  obtain ⟨U, V, hSVD⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary A
  refine ⟨U, star V, isMatrixSVD_iff.mpr ⟨fun _ ↦ LinearMap.singularValues_nonneg _ _,
    fun _ _ h ↦ (toEuclideanLin A).singularValues_antitone h, ?_⟩⟩
  simpa only [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_conjTranspose] using hSVD

/-- In any `IsMatrixSVD A U V σ`, `σ i` agrees with `(toEuclideanLin A).singularValues i`. -/
theorem isMatrixSVD_singularValues {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} {U V : unitaryGroup (Fin n) 𝕜} {σ : Fin n → ℝ}
    (hSVD : IsMatrixSVD A U V σ) (i : Fin n) :
    σ i = (toEuclideanLin A).singularValues i := by
  rw [isMatrixSVD_iff] at hSVD
  rcases hSVD with ⟨hnn, hanti, hfac⟩
  have hfac' : A = (U : Matrix (Fin n) (Fin n) 𝕜) * diagonal (fun j ↦ (σ j : 𝕜)) *
      (star V : unitaryGroup (Fin n) 𝕜) := by
    simpa only [Unitary.coe_star, star_eq_conjTranspose] using hfac
  exact (Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary A σ hnn hanti
    U (star V) hfac' i).symm

/-- Positivity of all singular values in an `IsMatrixSVD` of a nonsingular matrix. -/
theorem isMatrixSVD_pos {n : ℕ} [NeZero n] {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) {U V : unitaryGroup (Fin n) 𝕜}
    {σ : Fin n → ℝ} (hSVD : IsMatrixSVD A U V σ) (i : Fin n) : 0 < σ i := by
  rw [isMatrixSVD_singularValues hSVD i]
  have hle : (toEuclideanLin A).singularValues (n - 1) ≤
      (toEuclideanLin A).singularValues i :=
    (toEuclideanLin A).singularValues_antitone (Nat.le_sub_one_of_lt i.isLt)
  exact lt_of_lt_of_le (Matrix.singularValues_pred_pos_of_isUnit hA) hle

/-- Identification of `‖A‖`, `‖A⁻¹‖`, and `A.l2CondNumber` from `IsMatrixSVD` when `IsUnit A`. -/
theorem isMatrixSVD_norms_and_l2CondNumber {n : ℕ} [NeZero n] {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) {U V : unitaryGroup (Fin n) 𝕜}
    {σ : Fin n → ℝ} (hSVD : IsMatrixSVD A U V σ) :
    let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
    ‖A‖ = σ 0 ∧ ‖A⁻¹‖ = (σ last)⁻¹ ∧ A.l2CondNumber = σ 0 / σ last := by
  intro last
  have h0 : σ 0 = (toEuclideanLin A).singularValues 0 := isMatrixSVD_singularValues hSVD 0
  have hl : σ last = (toEuclideanLin A).singularValues (n - 1) :=
    isMatrixSVD_singularValues hSVD last
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.l2_opNorm_eq_singularValues_zero, h0]
  · rw [Matrix.l2_opNorm_inv_eq_inv_singularValues_pred hA, hl]
  · rw [Matrix.l2CondNumber_eq_div_singularValues hA, h0, hl]

/-- Singular vectors `svdVec W` of any unitary matrix `W` form an orthonormal family in
`EuclideanSpace 𝕜 (Fin n)`. -/
theorem orthonormal_svdVec {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (W : unitaryGroup (Fin n) 𝕜) :
    Orthonormal 𝕜 (svdVec W) := by
  rw [orthonormal_iff_ite]
  intro i k
  have hW : (W : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (W : Matrix (Fin n) (Fin n) 𝕜) = 1 :=
    (Matrix.mem_unitaryGroup_iff'.mp W.2)
  calc ⟪svdVec W i, svdVec W k⟫_𝕜
      = ∑ j : Fin n, ⟪(svdVec W i).ofLp j, (svdVec W k).ofLp j⟫_𝕜 := PiLp.inner_apply _ _
    _ = ∑ j : Fin n, (W : Matrix (Fin n) (Fin n) 𝕜)ᴴ i j *
          (W : Matrix (Fin n) (Fin n) 𝕜) j k := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [svdVec_ofLp_apply, RCLike.inner_apply, conjTranspose_apply, starRingEnd_apply]
        ring
    _ = ((W : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (W : Matrix (Fin n) (Fin n) 𝕜)) i k := by
        rw [Matrix.mul_apply]
    _ = if i = k then 1 else 0 := by rw [hW, Matrix.one_apply]

/-- Parseval squared-norm identity for a linear combination of unitary singular vectors. -/
theorem norm_sum_smul_svdVec_sq {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (W : unitaryGroup (Fin n) 𝕜)
    (d : Fin n → 𝕜) :
    ‖∑ i : Fin n, d i • svdVec W i‖ ^ 2 = ∑ i : Fin n, ‖d i‖ ^ 2 := by
  let x := ∑ i : Fin n, d i • svdVec W i
  have hsq : ((‖x‖ ^ 2 : ℝ) : 𝕜) = ⟪x, x⟫_𝕜 := by
    rw [RCLike.ofReal_pow]
    exact (inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) x).symm
  have hinner : ⟪x, x⟫_𝕜 = ((∑ i : Fin n, ‖d i‖ ^ 2 : ℝ) : 𝕜) := by
    have hsum : ⟪x, x⟫_𝕜 = ∑ i : Fin n, ((‖d i‖ ^ 2 : ℝ) : 𝕜) := by
      simp only [x, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        orthonormal_iff_ite.mp (orthonormal_svdVec W), mul_ite, mul_one, mul_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i
        (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hj)
        (fun hi ↦ absurd (Finset.mem_univ i) hi),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_comm, RCLike.conj_mul]
      norm_cast
    rw [hsum]
    push_cast
    rfl
  exact RCLike.ofReal_injective (hsq.trans hinner)

/-- Parseval norm identity for a linear combination of unitary singular vectors. -/
theorem norm_sum_smul_svdVec {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (W : unitaryGroup (Fin n) 𝕜)
    (d : Fin n → 𝕜) :
    ‖∑ i : Fin n, d i • svdVec W i‖ = Real.sqrt (∑ i : Fin n, ‖d i‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sum_smul_svdVec_sq]

/-- Expansion of any nonzero vector `b` in the orthonormal singular-vector basis `svdVec W` with
normalized coefficients `∑ i, ‖c i‖ ^ 2 = 1`. -/
theorem exists_svdVec_coeffs {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (W : unitaryGroup (Fin n) 𝕜)
    {b : EuclideanSpace 𝕜 (Fin n)} (hb : b ≠ 0) :
    ∃ c : Fin n → 𝕜, (∑ i : Fin n, ‖c i‖ ^ 2 = 1) ∧
      b = (‖b‖ : 𝕜) • ∑ i : Fin n, c i • svdVec W i := by
  let y := b - ∑ i : Fin n, ⟪svdVec W i, b⟫_𝕜 • svdVec W i
  have hy_orth : ∀ k : Fin n, ⟪svdVec W k, y⟫_𝕜 = 0 := by
    intro k
    dsimp [y]
    rw [inner_sub_right, inner_sum]
    simp only [inner_smul_right, orthonormal_iff_ite.mp (orthonormal_svdVec W),
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single k
      (fun i _ hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hi)
      (fun hk ↦ absurd (Finset.mem_univ k) hk),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, sub_self]
  have hy_mul : (W : Matrix (Fin n) (Fin n) 𝕜)ᴴ *ᵥ y.ofLp = 0 := by
    ext k
    have hk := hy_orth k
    rw [PiLp.inner_apply] at hk
    have hsum : (W : Matrix (Fin n) (Fin n) 𝕜)ᴴ *ᵥ y.ofLp =
        fun k ↦ ∑ j : Fin n, star ((W : Matrix (Fin n) (Fin n) 𝕜) j k) * y.ofLp j := by
      ext i; simp [Matrix.mulVec, dotProduct]
    rw [hsum]
    calc ∑ j : Fin n, star ((W : Matrix (Fin n) (Fin n) 𝕜) j k) * y.ofLp j
        = ∑ j : Fin n, y.ofLp j * star ((W : Matrix (Fin n) (Fin n) 𝕜) j k) :=
          Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      _ = 0 := by simpa [svdVec_ofLp_apply, RCLike.inner_apply] using hk
  have hy0 : y = 0 := by
    apply WithLp.ofLp_injective 2
    have hW : (W : Matrix (Fin n) (Fin n) 𝕜) * (W : Matrix (Fin n) (Fin n) 𝕜)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp W.2
    calc y.ofLp = (1 : Matrix (Fin n) (Fin n) 𝕜) *ᵥ y.ofLp := (Matrix.one_mulVec _).symm
      _ = ((W : Matrix (Fin n) (Fin n) 𝕜) * (W : Matrix (Fin n) (Fin n) 𝕜)ᴴ) *ᵥ y.ofLp := by
          rw [hW]
      _ = (W : Matrix (Fin n) (Fin n) 𝕜) *ᵥ ((W : Matrix (Fin n) (Fin n) 𝕜)ᴴ *ᵥ y.ofLp) := by
          rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hy_mul, Matrix.mulVec_zero]
  have hb_exp : b = ∑ i : Fin n, ⟪svdVec W i, b⟫_𝕜 • svdVec W i := (sub_eq_zero.mp hy0)
  let c : Fin n → 𝕜 := fun i ↦ ((‖b‖⁻¹ : ℝ) : 𝕜) * ⟪svdVec W i, b⟫_𝕜
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hc_exp : b = (‖b‖ : 𝕜) • ∑ i : Fin n, c i • svdVec W i := by
    rw [Finset.smul_sum]
    conv_lhs => rw [hb_exp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [c]
    rw [smul_smul, ← mul_assoc, ← RCLike.ofReal_mul, mul_inv_cancel₀ hb_pos.ne',
      RCLike.ofReal_one, one_mul]
  refine ⟨c, ?_, hc_exp⟩
  have hnorm_b : ‖b‖ ^ 2 = ‖b‖ ^ 2 * ∑ i : Fin n, ‖c i‖ ^ 2 := by
    conv_lhs => rw [hc_exp]
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hb_pos, mul_pow, norm_sum_smul_svdVec_sq]
  have hsq_ne : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero 2 hb_pos.ne'
  exact (mul_left_cancel₀ hsq_ne ((mul_one (‖b‖ ^ 2)).trans hnorm_b)).symm

private lemma toEuclideanLin_svdVec {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (M : Matrix (Fin n) (Fin n) 𝕜) (W : unitaryGroup (Fin n) 𝕜) (i r : Fin n) :
    (M.toEuclideanLin (svdVec W i)).ofLp r = (M * (W : Matrix (Fin n) (Fin n) 𝕜)) r i := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, svdVec_ofLp_apply]

/-- Action of `A` on the $i$-th right singular vector: `A v_i = σ_i u_i`. -/
theorem isMatrixSVD_toEuclideanLin_svdVec {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} {U V : unitaryGroup (Fin n) 𝕜} {σ : Fin n → ℝ}
    (hSVD : IsMatrixSVD A U V σ) (i : Fin n) :
    A.toEuclideanLin (svdVec V i) = (σ i : 𝕜) • svdVec U i := by
  rw [isMatrixSVD_iff] at hSVD
  rcases hSVD with ⟨-, -, hfac⟩
  have hAV : A * (V : Matrix (Fin n) (Fin n) 𝕜) =
      (U : Matrix (Fin n) (Fin n) 𝕜) * diagonal (fun j ↦ (σ j : 𝕜)) := by
    have hVV : (V : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (V : Matrix (Fin n) (Fin n) 𝕜) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp V.2
    rw [hfac, Matrix.mul_assoc, hVV, Matrix.mul_one]
  apply WithLp.ofLp_injective 2
  ext r
  rw [toEuclideanLin_svdVec, hAV, Matrix.mul_diagonal, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, svdVec_ofLp_apply, mul_comm]

/-- Action of `A⁻¹` on the $i$-th left singular vector: `A⁻¹ u_i = σ_i⁻¹ v_i`. -/
theorem isMatrixSVD_inv_toEuclideanLin_svdVec {n : ℕ} [NeZero n] {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) {U V : unitaryGroup (Fin n) 𝕜}
    {σ : Fin n → ℝ} (hSVD : IsMatrixSVD A U V σ) (i : Fin n) :
    A⁻¹.toEuclideanLin (svdVec U i) = ((σ i)⁻¹ : 𝕜) • svdVec V i := by
  have hpos := isMatrixSVD_pos hA hSVD
  rw [isMatrixSVD_iff] at hSVD
  rcases hSVD with ⟨-, -, hfac⟩
  have hAinv_eq : A⁻¹ = (V : Matrix (Fin n) (Fin n) 𝕜) *
      diagonal (fun j ↦ (((σ j)⁻¹ : ℝ) : 𝕜)) * (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
    refine Matrix.inv_eq_right_inv ?_
    have hD : diagonal (fun j ↦ (σ j : 𝕜)) *
        diagonal (fun j ↦ (((σ j)⁻¹ : ℝ) : 𝕜)) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      have h1 : (fun j : Fin n ↦ (σ j : 𝕜) * (((σ j)⁻¹ : ℝ) : 𝕜)) = 1 := funext fun j ↦ by
        rw [← RCLike.ofReal_mul, mul_inv_cancel₀ (hpos j).ne', RCLike.ofReal_one, Pi.one_apply]
      rw [h1]; rfl
    have hVV : (V : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (V : Matrix (Fin n) (Fin n) 𝕜) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp V.2
    have hUU : (U : Matrix (Fin n) (Fin n) 𝕜) * (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp U.2
    calc A * ((V : Matrix (Fin n) (Fin n) 𝕜) * diagonal (fun j ↦ (((σ j)⁻¹ : ℝ) : 𝕜)) *
            (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ)
        = (U : Matrix (Fin n) (Fin n) 𝕜) * diagonal (fun j ↦ (σ j : 𝕜)) *
            ((V : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (V : Matrix (Fin n) (Fin n) 𝕜)) *
            diagonal (fun j ↦ (((σ j)⁻¹ : ℝ) : 𝕜)) * (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
          rw [hfac]; simp only [Matrix.mul_assoc]
      _ = (U : Matrix (Fin n) (Fin n) 𝕜) *
            (diagonal (fun j ↦ (σ j : 𝕜)) * diagonal (fun j ↦ (((σ j)⁻¹ : ℝ) : 𝕜))) *
            (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ := by
          rw [hVV, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hD, Matrix.mul_one, hUU]
  have hAinvU : A⁻¹ * (U : Matrix (Fin n) (Fin n) 𝕜) =
      (V : Matrix (Fin n) (Fin n) 𝕜) * diagonal (fun j ↦ (((σ j)⁻¹ : ℝ) : 𝕜)) := by
    have hUU' : (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ * (U : Matrix (Fin n) (Fin n) 𝕜) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp U.2
    rw [hAinv_eq, Matrix.mul_assoc, hUU', Matrix.mul_one]
  apply WithLp.ofLp_injective 2
  ext r
  rw [toEuclideanLin_svdVec, hAinvU, Matrix.mul_diagonal, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, svdVec_ofLp_apply, mul_comm, RCLike.ofReal_inv]

/-- SVD expansion and exact norm of `x = A⁻¹ b` when `b = ‖b‖ ∑ c_i u_i`. -/
theorem isMatrixSVD_inv_apply_expansion {n : ℕ} [NeZero n] {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) {U V : unitaryGroup (Fin n) 𝕜}
    {σ : Fin n → ℝ} (hSVD : IsMatrixSVD A U V σ) {b : EuclideanSpace 𝕜 (Fin n)}
    {c : Fin n → 𝕜} (hc : b = (‖b‖ : 𝕜) • ∑ i : Fin n, c i • svdVec U i) :
    A⁻¹.toEuclideanLin b = (‖b‖ : 𝕜) • ∑ i : Fin n, (c i / (σ i : 𝕜)) • svdVec V i ∧
      ‖A⁻¹.toEuclideanLin b‖ = ‖b‖ * Real.sqrt (∑ i : Fin n, ‖c i‖ ^ 2 / σ i ^ 2) := by
  have hpos := isMatrixSVD_pos hA hSVD
  have hx_eq : A⁻¹.toEuclideanLin b =
      (‖b‖ : 𝕜) • ∑ i : Fin n, (c i / (σ i : 𝕜)) • svdVec V i := by
    conv_lhs => rw [hc]
    rw [map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, isMatrixSVD_inv_toEuclideanLin_svdVec hA hSVD i, smul_smul, div_eq_mul_inv]
  have hnorm_eq : ‖A⁻¹.toEuclideanLin b‖ =
      ‖b‖ * Real.sqrt (∑ i : Fin n, ‖c i‖ ^ 2 / σ i ^ 2) := by
    rw [hx_eq, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
      norm_sum_smul_svdVec]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_div, RCLike.norm_ofReal, abs_of_pos (hpos i), div_pow]
  exact ⟨hx_eq, hnorm_eq⟩

/-- SVD intrinsic condition number formula (`thm:condition-number-instance`): given an SVD
$A = U \Sigma V^H$ of nonsingular $A$ and $b = \|b\| \sum_i c_i u_i \neq 0$, the intrinsic
condition number $\kappa_{\delta b}(A, b)$ equals
`1 / √(∑ i, ‖c i * (σ_{n-1} / σ_i)‖ ^ 2)`. -/
theorem thm_condition_number_instance {n : ℕ} [NeZero n] {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) {U V : unitaryGroup (Fin n) 𝕜}
    {σ : Fin n → ℝ} (hSVD : IsMatrixSVD A U V σ) {b : EuclideanSpace 𝕜 (Fin n)}
    (hb : b ≠ 0) {c : Fin n → 𝕜} (hc : b = (‖b‖ : 𝕜) • ∑ i : Fin n, c i • svdVec U i) :
    let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
    let κ : ℝ := 1 / Real.sqrt (∑ i : Fin n, ‖c i * ((σ last : 𝕜) / (σ i : 𝕜))‖ ^ 2)
    HasIntrinsicCondNumber A⁻¹.toEuclideanLin b κ ∧ linearIntrinsicCondRhs A b = κ := by
  intro last κ
  have hpos := isMatrixSVD_pos hA hSVD
  obtain ⟨-, hnorm_inv, -⟩ := isMatrixSVD_norms_and_l2CondNumber hA hSVD
  obtain ⟨-, hnorm_x⟩ := isMatrixSVD_inv_apply_expansion hA hSVD hc
  have hAb : A⁻¹.toEuclideanLin b ≠ 0 := by
    intro h0
    apply hb
    rw [← toEuclideanLin_mul_inv_self hA b, h0, map_zero]
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hAb_pos : 0 < ‖A⁻¹.toEuclideanLin b‖ := norm_pos_iff.mpr hAb
  let S : ℝ := ∑ i : Fin n, ‖c i‖ ^ 2 / σ i ^ 2
  have hS_pos : 0 < S := by
    have hx_eq' : ‖b‖ * Real.sqrt S = ‖A⁻¹.toEuclideanLin b‖ := hnorm_x.symm
    have hsqrt_pos : 0 < Real.sqrt S := by
      nlinarith [hx_eq', hb_pos, hAb_pos]
    exact Real.sqrt_pos.mp hsqrt_pos
  have hsum_eq :
      (∑ i : Fin n, ‖c i * ((σ last : 𝕜) / (σ i : 𝕜))‖ ^ 2) = σ last ^ 2 * S := by
    dsimp [S]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_mul, norm_div, RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_pos (hpos last),
      abs_of_pos (hpos i)]
    ring
  have hκ_eq : ‖A⁻¹‖ * ‖b‖ / ‖A⁻¹.toEuclideanLin b‖ = κ := by
    dsimp [κ]
    rw [hnorm_inv, hnorm_x, hsum_eq, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (hpos last).le]
    dsimp [last, S]
    have h1 : ‖b‖ ≠ 0 := hb_pos.ne'
    have h2 : σ ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ ≠ 0 := (hpos last).ne'
    have h3 : Real.sqrt (∑ i : Fin n, ‖c i‖ ^ 2 / σ i ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr hS_pos).ne'
    field_simp
  have hhas : HasIntrinsicCondNumber A⁻¹.toEuclideanLin b κ := by
    rw [← hκ_eq]
    exact hasIntrinsicCondNumber_linear A⁻¹ hb hAb
  exact ⟨hhas, by rw [linearIntrinsicCondRhs_def, intrinsicCondNumber_eq_of_has hhas]⟩

/-- Upper bound `linearIntrinsicCondRhs A b ≤ A.l2CondNumber` for nonsingular `A` and
`b ≠ 0`. -/
theorem linearIntrinsicCondRhs_le_l2CondNumber {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) {b : EuclideanSpace 𝕜 (Fin n)}
    (hb : b ≠ 0) :
    linearIntrinsicCondRhs A b ≤ A.l2CondNumber := by
  have hAb : A⁻¹.toEuclideanLin b ≠ 0 := by
    intro h0
    apply hb
    rw [← toEuclideanLin_mul_inv_self hA b, h0, map_zero]
  have hAb_pos : 0 < ‖A⁻¹.toEuclideanLin b‖ := norm_pos_iff.mpr hAb
  have hb_le : ‖b‖ ≤ ‖A‖ * ‖A⁻¹.toEuclideanLin b‖ := by
    conv_lhs => rw [← toEuclideanLin_mul_inv_self hA b]
    exact norm_toEuclideanLin_le_l2OpNorm A _
  rw [linearIntrinsicCondRhs_eq hA hb, Matrix.l2CondNumber_def]
  calc ‖A⁻¹‖ * ‖b‖ / ‖A⁻¹.toEuclideanLin b‖
      ≤ ‖A⁻¹‖ * (‖A‖ * ‖A⁻¹.toEuclideanLin b‖) / ‖A⁻¹.toEuclideanLin b‖ := by gcongr
    _ = ‖A‖ * ‖A⁻¹‖ := by
        have hne : ‖A⁻¹.toEuclideanLin b‖ ≠ 0 := hAb_pos.ne'
        field_simp

/-- Matrix-vector intrinsic condition number (`cor:cond-mat-vec`, repaired with right singular
vectors `svdVec V i`): for `x = ‖x‖ ∑ d_i v_i ≠ 0`,
`κ_{δx}(A, x) = 1 / √(∑ i, ‖d i * (σ_i / σ_0)‖ ^ 2)`. -/
theorem cor_cond_mat_vec {n : ℕ} [NeZero n] {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) {U V : unitaryGroup (Fin n) 𝕜}
    {σ : Fin n → ℝ} (hSVD : IsMatrixSVD A U V σ) {x : EuclideanSpace 𝕜 (Fin n)}
    (hx : x ≠ 0) {d : Fin n → 𝕜} (hd : x = (‖x‖ : 𝕜) • ∑ i : Fin n, d i • svdVec V i) :
    let κ : ℝ := 1 / Real.sqrt (∑ i : Fin n, ‖d i * ((σ i : 𝕜) / (σ 0 : 𝕜))‖ ^ 2)
    HasIntrinsicCondNumber A.toEuclideanLin x κ ∧ linearIntrinsicCondMatVec A x = κ := by
  intro κ
  have hpos := isMatrixSVD_pos hA hSVD
  obtain ⟨hnorm_A, -, -⟩ := isMatrixSVD_norms_and_l2CondNumber hA hSVD
  have hAx_ne : A.toEuclideanLin x ≠ 0 := by
    intro h0
    apply hx
    rw [← toEuclideanLin_inv_mul_self hA x, h0, map_zero]
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hAx_pos : 0 < ‖A.toEuclideanLin x‖ := norm_pos_iff.mpr hAx_ne
  have hAx_eq : A.toEuclideanLin x =
      (‖x‖ : 𝕜) • ∑ i : Fin n, (d i * (σ i : 𝕜)) • svdVec U i := by
    conv_lhs => rw [hd]
    rw [map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, isMatrixSVD_toEuclideanLin_svdVec hSVD i, smul_smul]
  have hnorm_Ax : ‖A.toEuclideanLin x‖ =
      ‖x‖ * Real.sqrt (∑ i : Fin n, ‖d i‖ ^ 2 * σ i ^ 2) := by
    rw [hAx_eq, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
      norm_sum_smul_svdVec]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (hpos i), mul_pow]
  let S : ℝ := ∑ i : Fin n, ‖d i‖ ^ 2 * σ i ^ 2
  have hS_pos : 0 < S := by
    have h1 : ‖x‖ * Real.sqrt S = ‖A.toEuclideanLin x‖ := hnorm_Ax.symm
    have hsqrt_pos : 0 < Real.sqrt S := by nlinarith [h1, hx_pos, hAx_pos]
    exact Real.sqrt_pos.mp hsqrt_pos
  have hsum_eq : (∑ i : Fin n, ‖d i * ((σ i : 𝕜) / (σ 0 : 𝕜))‖ ^ 2) = (σ 0)⁻¹ ^ 2 * S := by
    dsimp [S]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_mul, norm_div, RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_pos (hpos 0),
      abs_of_pos (hpos i)]
    ring
  have hκ_eq : ‖A‖ * ‖x‖ / ‖A.toEuclideanLin x‖ = κ := by
    dsimp [κ]
    rw [hnorm_A, hnorm_Ax, hsum_eq, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (inv_nonneg.mpr (hpos 0).le)]
    dsimp [S]
    have h1 : ‖x‖ ≠ 0 := hx_pos.ne'
    have h2 : σ 0 ≠ 0 := (hpos 0).ne'
    have h3 : Real.sqrt (∑ i : Fin n, ‖d i‖ ^ 2 * σ i ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr hS_pos).ne'
    field_simp
  have hhas : HasIntrinsicCondNumber A.toEuclideanLin x κ := by
    rw [← hκ_eq]
    exact hasIntrinsicCondNumber_linear A hx hAx_ne
  exact ⟨hhas, by rw [linearIntrinsicCondMatVec_def, intrinsicCondNumber_eq_of_has hhas]⟩

/-- Intrinsic condition number of matrix-vector multiplication at `x = A⁻¹ b` (`thm:cond-inv`):
under the hypotheses of `thm_condition_number_instance`,
`κ_{δx}(A, x) = √(∑ i, ‖c i * (σ_0 / σ_i)‖ ^ 2)`. -/
theorem thm_cond_inv {n : ℕ} [NeZero n] {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) {U V : unitaryGroup (Fin n) 𝕜}
    {σ : Fin n → ℝ} (hSVD : IsMatrixSVD A U V σ) {b : EuclideanSpace 𝕜 (Fin n)}
    (hb : b ≠ 0) {c : Fin n → 𝕜} (hc : b = (‖b‖ : 𝕜) • ∑ i : Fin n, c i • svdVec U i) :
    let κ : ℝ := Real.sqrt (∑ i : Fin n, ‖c i * ((σ 0 : 𝕜) / (σ i : 𝕜))‖ ^ 2)
    HasIntrinsicCondNumber A.toEuclideanLin (A⁻¹.toEuclideanLin b) κ ∧
      linearIntrinsicCondMatVec A (A⁻¹.toEuclideanLin b) = κ := by
  intro κ
  have hpos := isMatrixSVD_pos hA hSVD
  obtain ⟨hnorm_A, -, -⟩ := isMatrixSVD_norms_and_l2CondNumber hA hSVD
  obtain ⟨-, hnorm_x⟩ := isMatrixSVD_inv_apply_expansion hA hSVD hc
  have hAb : A⁻¹.toEuclideanLin b ≠ 0 := by
    intro h0
    apply hb
    rw [← toEuclideanLin_mul_inv_self hA b, h0, map_zero]
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hAx_eq : A.toEuclideanLin (A⁻¹.toEuclideanLin b) = b := toEuclideanLin_mul_inv_self hA b
  have hsum_eq : (∑ i : Fin n, ‖c i * ((σ 0 : 𝕜) / (σ i : 𝕜))‖ ^ 2) =
      σ 0 ^ 2 * ∑ i : Fin n, ‖c i‖ ^ 2 / σ i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_mul, norm_div, RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_pos (hpos 0),
      abs_of_pos (hpos i)]
    ring
  have hκ_eq :
      ‖A‖ * ‖A⁻¹.toEuclideanLin b‖ / ‖A.toEuclideanLin (A⁻¹.toEuclideanLin b)‖ = κ := by
    dsimp [κ]
    rw [hAx_eq, hnorm_A, hnorm_x, hsum_eq, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (hpos 0).le]
    have h1 : ‖b‖ ≠ 0 := hb_pos.ne'
    field_simp
  have hhas : HasIntrinsicCondNumber A.toEuclideanLin (A⁻¹.toEuclideanLin b) κ := by
    rw [← hκ_eq]
    exact hasIntrinsicCondNumber_linear A hAb (hAx_eq.symm ▸ hb)
  exact ⟨hhas, by rw [linearIntrinsicCondMatVec_def, intrinsicCondNumber_eq_of_has hhas]⟩

/-- Condition-number conservation law (`thm:conservation-condition-number`): for every
nonsingular matrix `A` and `b ≠ 0`, `κ_{δb}(A, b) * κ_{δx}(A, A⁻¹ b) = κ(A)`. -/
theorem thm_conservation_condition_number {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) {b : EuclideanSpace 𝕜 (Fin n)}
    (hb : b ≠ 0) :
    linearIntrinsicCondRhs A b * linearIntrinsicCondMatVec A (A⁻¹.toEuclideanLin b) =
      A.l2CondNumber := by
  have hAb : A⁻¹.toEuclideanLin b ≠ 0 := by
    intro h0
    apply hb
    rw [← toEuclideanLin_mul_inv_self hA b, h0, map_zero]
  rw [linearIntrinsicCondRhs_eq hA hb, linearIntrinsicCondMatVec_eq hA hAb,
    toEuclideanLin_mul_inv_self hA b, Matrix.l2CondNumber_def]
  have hb_ne : ‖b‖ ≠ 0 := (norm_pos_iff.mpr hb).ne'
  have hAb_ne : ‖A⁻¹.toEuclideanLin b‖ ≠ 0 := (norm_pos_iff.mpr hAb).ne'
  field_simp

end SVDConditioning

end Papers.arxiv_2303_04251
