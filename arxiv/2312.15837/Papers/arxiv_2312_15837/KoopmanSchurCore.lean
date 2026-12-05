module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zlatko Drmač, Igor Mezić, "A Data Driven
   Koopman–Schur Decomposition for Computational Analysis of Nonlinear Dynamics",
   arXiv:2312.15837, https://arxiv.org/abs/2312.15837, DOI: https://doi.org/10.1137/24m1672584.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.OrderedSchur
public import Papers.arxiv_2312_15837.ExtendedDMD

import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Koopman–Schur Decomposition, Ordered Schur Functions, and Snapshot Reconstruction

This module formalizes the Koopman–Schur decomposition framework under standard Lean axioms from
Sections 4.0–4.4 (through Algorithm 4.1) of Zlatko Drmač and Igor Mezić, *A Data Driven
Koopman–Schur Decomposition for Computational Analysis of Nonlinear Dynamics*
(`arXiv:2312.15837`). It covers defective Jordan-block eigenvector rank collapse, partial Schur
decompositions of the EDMD compression matrix, approximate Koopman Schur functions and nested
invariant-flag residuals, inner-product orthonormality transfer and Gram–Schmidt upper-triangular
re-orthogonalization, ordered unitary Schur reordering, arbitrary-point kernel evaluation and SVD
snapshot tabulation, least-squares observable and full-state snapshot reconstruction, and the
end-to-end `koopmanSchurSSMD` DMD algorithm.

## Main declarations

- `Papers.arxiv_2312_15837.superdiagShift`,
  `Papers.arxiv_2312_15837.superdiagShift_eigenvector_matrix_singular`,
  `Papers.arxiv_2312_15837.conjTranspose_superdiagShift_eigenvector_matrix_singular`:
  superdiagonal nilpotent Jordan shift matrix, one-dimensional support of all right and adjoint
  eigenvectors, rank-at-most-one collapse and singularity (`det = 0`, `¬ IsUnit`) of every candidate
  eigenvector matrix for `r ≥ 2`, with explicit `r = 10` and `r = 11` instantiations.
- `Papers.arxiv_2312_15837.schurVectors`, `Papers.arxiv_2312_15837.schurFunction`,
  `Papers.arxiv_2312_15837.schurFunctionVec`,
  `Papers.arxiv_2312_15837.edmdCompression_mul_schurVectors`,
  `Papers.arxiv_2312_15837.koopmanOp_schurFunction_eq`,
  `Papers.arxiv_2312_15837.koopmanOp_schurFunction_submatrix_castLE_eq`:
  orthonormal Schur vectors $Z = V Q$, partial Schur intertwining $U_N Z = Z T$, power and
  polynomial functional-calculus covariance, Koopman residual identity on Schur functions, nested
  partial triangulations across $i \le r$, Hilbert-space orthonormality transfer, and
  upper-triangular Gram–Schmidt similarity.
- `Papers.arxiv_2312_15837.exists_reordered_schur_complex`,
  `Papers.arxiv_2312_15837.edmdCompression_mul_reordered_schurVectors`,
  `Papers.arxiv_2312_15837.koopmanOp_reordered_schurFunction_eq`:
  unitary Schur reordering $\widetilde{T} = \Theta^* T \Theta$ realizing any prescribed ordering of
  the Rayleigh-quotient eigenvalues over `ℂ`, reordered partial Schur intertwining, Koopman residual
  equation, and leading `ℓ ≤ r` truncation.
- `Papers.arxiv_2312_15837.schurSnapshotMatrix`,
  `Papers.arxiv_2312_15837.schurFunctionVec_eq_featureKernel_vecMul`,
  `Papers.arxiv_2312_15837.isEconomySVD_schurSnapshotMatrix`:
  kernel-trick evaluation of Schur functions at arbitrary state-space points and snapshot evaluation
  matrix $\zeta_x = \Psi_x Z = W \Sigma Q$ with its explicit economy SVD.
- `Papers.arxiv_2312_15837.schurObservableMatrix`,
  `Papers.arxiv_2312_15837.transpose_pinv_schurSnapshotMatrix_mul_transpose_eq_map_star`,
  `Papers.arxiv_2312_15837.dmd_schurSnapshotMatrix_reconstruction_eq`,
  `Papers.arxiv_2312_15837.KoopmanSchurDMD`, `Papers.arxiv_2312_15837.koopmanSchurSSMD`:
  column-wise least-squares observable matrix $\Xi = \zeta_x^\dagger G = Q^* \Sigma^{-1} W^* G$,
  full-state coordinate observable formulas, exact canonical-dictionary DMD simplification
  $\Xi^T = \overline{Z}$ and $\zeta_x^T = Z^T X$ with exact reconstruction $\overline{Z} \zeta_x^T =
  X$, end-to-end Algorithm 4.1 (`koopmanSchurSSMD`), and a non-degenerate defective `Fin 2` witness.

## Source correspondence

- Section 4.0 & Example 4.1 (`\label{S=KSD}`, `KSD.tex:623–657` in
  `arXiv:2312.15837`): `superdiagShift`, `isUpperTriangular_superdiagShift`,
  `superdiagShift_pow_eq_zero`, `superdiagShift_eigenvector_eq_zero_and_support`,
  `conjTranspose_superdiagShift_eigenvector_eq_zero_and_support`,
  `superdiagShift_eigenvector_matrix_singular`,
  `conjTranspose_superdiagShift_eigenvector_matrix_singular`,
  `superdiagShift_ten_eigenvector_singular`, `superdiagShift_eleven_eigenvector_singular`.
- Section 4.1 & Remark 4.2 (`\label{eq:Schur-hat-U}`,
  `KSD.tex:660–790` in `arXiv:2312.15837`): `exists_edmdRayleighQuotient_schur_complex`,
  `schurVectors`, `conjTranspose_schurVectors_mul_self`, `edmdCompression_mul_schurVectors`,
  `conjTranspose_schurVectors_mul_edmdCompression_mul_schurVectors`,
  `edmdCompression_pow_mul_schurVectors`, `aeval_edmdCompression_mul_schurVectors`, `schurFunction`,
  `schurFunctionVec`, `koopmanOp_schurVectors_eq_residual`, `koopmanOp_schurFunction_eq`,
  `edmdCompression_mul_schurVectors_submatrix_castLE`,
  `koopmanOp_schurFunction_submatrix_castLE_eq`,
  `inner_schurLinearComb_eq`, `orthonormal_schurLinearComb`,
  `isUpperTriangular_inv_of_isUpperTriangular`, `isUpperTriangular_conj_inv`,
  `koopmanOp_schurFunction_reorth_eq`.
- Section 4.2 (`\label{SS=ordered-Schur}`, `KSD.tex:794–830` in `arXiv:2312.15837`):
  `charpoly_eq_of_edmdRayleighQuotient_schur`, `exists_reordered_schur_complex`,
  `exists_reordered_schur_of_pred`, `mem_unitaryGroup_mul_reordering`,
  `conjTranspose_reordered_schurVectors_mul_self`, `edmdCompression_mul_reordered_schurVectors`,
  `schurFunctionVec_reordered_eq`, `koopmanOp_reordered_schurFunction_eq`,
  `edmdCompression_mul_reordered_schurVectors_submatrix_castLE`,
  `koopmanOp_reordered_schurFunction_submatrix_castLE_eq`.
- Section 4.3 (`\label{SS:eval-Schur-f}`, `KSD.tex:835–856` in
  `arXiv:2312.15837`): `schurFunctionVec_eq_featureKernel_vecMul`,
  `schurFunction_eq_featureKernel_vecMul`, `schurSnapshotMatrix`,
  `mul_schurVectors_eq_schurSnapshotMatrix`, `psiMatrix_mul_schurVectors_eq_schurSnapshotMatrix`,
  `psiMatrix_mul_schurVectors_apply`, `schurSnapshotMatrix_apply_eq_schurFunction`,
  `isEconomySVD_schurSnapshotMatrix`.
- Section 4.4, Propositions 4.4–4.5 & Algorithm 4.1 (`\label{SS=Observ_Representation_Schur_f}`,
  `KSD.tex:860–947` in `arXiv:2312.15837`):
  `schurObservableMatrix`, `isLeastSquaresSol_schurObservableMatrix_col`,
  `existsUnique_isLeastSquaresSol_schurObservableMatrix_col`, `pinv_schurSnapshotMatrix`,
  `schurObservableMatrix_eq`, `pinv_schurSnapshotMatrix_mul_transpose`,
  `transpose_pinv_schurSnapshotMatrix_mul_transpose`, `transpose_schurSnapshotMatrix`,
  `transpose_pinv_schurSnapshotMatrix_mul_transpose_schurSnapshotMatrix`,
  `snapshot_approx_col_sum_eq`, `transpose_pinv_schurSnapshotMatrix_mul_transpose_eq_map_star`,
  `conjTranspose_map_star_schurVectors_mul_self`, `dmd_transpose_schurSnapshotMatrix_eq`,
  `dmd_schurSnapshotMatrix_reconstruction_eq`, `KoopmanSchurDMD`, `koopmanSchurSSMD`,
  `koopmanSchurSSMD_spec`, `defective_jordan_koopman_schur_fin_two_witness`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_15837

open Matrix Polynomial
open scoped ComplexOrder InnerProductSpace Matrix

/-! ### 1. Defective Jordan shift eigenvector singularity (Example 4.1) -/

section DefectiveJordanShift

/-- Superdiagonal $r \times r$ nilpotent Jordan shift matrix with ones on the first superdiagonal
`i + 1 = j` and zeros elsewhere. -/
def superdiagShift {𝕜 : Type*} [Zero 𝕜] [One 𝕜] (r : ℕ) : Matrix (Fin r) (Fin r) 𝕜 :=
  Matrix.of fun i j ↦ if i.1 + 1 = j.1 then 1 else 0

theorem superdiagShift_def {𝕜 : Type*} [Zero 𝕜] [One 𝕜] (r : ℕ) :
    superdiagShift (𝕜 := 𝕜) r = Matrix.of fun i j ↦ if i.1 + 1 = j.1 then 1 else 0 := rfl

@[simp, grind =]
theorem superdiagShift_apply {𝕜 : Type*} [Zero 𝕜] [One 𝕜] (r : ℕ) (i j : Fin r) :
    superdiagShift (𝕜 := 𝕜) r i j = if i.1 + 1 = j.1 then 1 else 0 := rfl

/-- The superdiagonal shift matrix is upper triangular. -/
theorem isUpperTriangular_superdiagShift {𝕜 : Type*} [Zero 𝕜] [One 𝕜] (r : ℕ) :
    (superdiagShift (𝕜 := 𝕜) r).IsUpperTriangular := by
  intro i j hji; change j < i at hji; simp [Nat.ne_of_gt (Nat.lt_succ_of_lt hji)]

/-- Every diagonal entry of `superdiagShift r` is zero. -/
theorem superdiagShift_diag {𝕜 : Type*} [Zero 𝕜] [One 𝕜] (r : ℕ) (i : Fin r) :
    superdiagShift (𝕜 := 𝕜) r i i = 0 := by simp

/-- The $r \times r$ superdiagonal Jordan shift matrix is nilpotent of index at most $r$. -/
theorem superdiagShift_pow_eq_zero {𝕜 : Type*} [Semiring 𝕜] (r : ℕ) :
    (superdiagShift (𝕜 := 𝕜) r) ^ r = 0 := by
  simpa only [Fintype.card_fin] using
    Matrix.pow_card_eq_zero_of_isUpperTriangular_of_diag_eq_zero
      (isUpperTriangular_superdiagShift r) (superdiagShift_diag r)

private lemma superdiagShift_mulVec_of_lt {𝕜 : Type*} [NonAssocSemiring 𝕜] {r : ℕ}
    (v : Fin r → 𝕜) {i : Fin r} (hi : i.1 + 1 < r) :
    (superdiagShift r *ᵥ v) i = v ⟨i.1 + 1, hi⟩ := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨i.1 + 1, hi⟩]
  · simp
  · intro j _ hj; simp [show i.1 + 1 ≠ j.1 from fun heq ↦ hj (Fin.ext heq.symm)]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma superdiagShift_mulVec_of_not_lt {𝕜 : Type*} [NonAssocSemiring 𝕜] {r : ℕ}
    (v : Fin r → 𝕜) {i : Fin r} (hi : ¬ i.1 + 1 < r) :
    (superdiagShift r *ᵥ v) i = 0 := by
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_eq_zero fun j _ ↦ by simp [show i.1 + 1 ≠ j.1 by omega]

private lemma conjTranspose_superdiagShift_mulVec_zero {𝕜 : Type*} [NonAssocSemiring 𝕜]
    [StarRing 𝕜] {r : ℕ} (v : Fin r → 𝕜) {i : Fin r} (hi : i.1 = 0) :
    ((superdiagShift r)ᴴ *ᵥ v) i = 0 := by
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_eq_zero fun j _ ↦ by simp [show j.1 + 1 ≠ i.1 by omega]

private lemma conjTranspose_superdiagShift_mulVec_of_pos {𝕜 : Type*} [NonAssocSemiring 𝕜]
    [StarRing 𝕜] {r : ℕ} (v : Fin r → 𝕜) {i : Fin r} (hi : 0 < i.1) :
    ((superdiagShift r)ᴴ *ᵥ v) i = v ⟨i.1 - 1, by omega⟩ := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
  · simp [show (i.1 - 1) + 1 = i.1 by omega]
  · intro j _ hj; simp [show j.1 + 1 ≠ i.1 from fun heq ↦ hj (Fin.ext (by dsimp; omega))]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Any vector satisfying `superdiagShift r *ᵥ v = μ • v` over an integral domain vanishes at all
positive coordinates `0 < k.1`. -/
theorem superdiagShift_coord_eq_zero_of_mulVec_eq_smul {𝕜 : Type*} [CommRing 𝕜] [IsDomain 𝕜]
    {r : ℕ} {v : Fin r → 𝕜} {μ : 𝕜} (hv : superdiagShift r *ᵥ v = μ • v) :
    ∀ k : Fin r, 0 < k.1 → v k = 0 := by
  by_cases hμ : μ = 0
  · intro k hk
    let i : Fin r := ⟨k.1 - 1, by omega⟩
    have hi : i.1 + 1 < r := by dsimp [i]; omega
    have hik : (⟨i.1 + 1, hi⟩ : Fin r) = k := Fin.ext (by dsimp [i]; omega)
    have hrow := congrFun hv i
    rw [superdiagShift_mulVec_of_lt v hi, hik, hμ, zero_smul, Pi.zero_apply] at hrow
    exact hrow
  · suffices hall : ∀ n : ℕ, ∀ k : Fin r, r - 1 - k.1 = n → v k = 0 from
      fun k _ ↦ hall (r - 1 - k.1) k rfl
    intro n; induction n with
    | zero =>
      intro k hk
      have hrow := congrFun hv k
      rw [superdiagShift_mulVec_of_not_lt v (by omega), Pi.smul_apply, smul_eq_mul] at hrow
      exact (mul_eq_zero.mp hrow.symm).resolve_left hμ
    | succ n ih =>
      intro k hk
      have hlt : k.1 + 1 < r := by omega
      have hnext : v ⟨k.1 + 1, hlt⟩ = 0 := ih ⟨k.1 + 1, hlt⟩ (by simp; omega)
      have hrow := congrFun hv k
      rw [superdiagShift_mulVec_of_lt v hlt, hnext, Pi.smul_apply, smul_eq_mul] at hrow
      exact (mul_eq_zero.mp hrow.symm).resolve_left hμ

/-- **Right-eigenvector collapse of `superdiagShift r`**: every nonzero eigenvector `v` of
`superdiagShift r` has eigenvalue `μ = 0` and is supported solely on coordinate `0`. -/
theorem superdiagShift_eigenvector_eq_zero_and_support {𝕜 : Type*} [CommRing 𝕜] [IsDomain 𝕜]
    {r : ℕ} {v : Fin r → 𝕜} {μ : 𝕜} (hv_ne : v ≠ 0) (hv : superdiagShift r *ᵥ v = μ • v) :
    μ = 0 ∧ ∀ k : Fin r, 0 < k.1 → v k = 0 := by
  have hsupp := superdiagShift_coord_eq_zero_of_mulVec_eq_smul hv
  refine ⟨?_, hsupp⟩
  by_contra hμ; apply hv_ne; ext k
  by_cases hk : k.1 = 0
  · by_cases hlt : k.1 + 1 < r
    · have hrow := congrFun hv k
      rw [superdiagShift_mulVec_of_lt v hlt, hsupp ⟨k.1 + 1, hlt⟩ (by simp), Pi.smul_apply,
        smul_eq_mul] at hrow
      exact (mul_eq_zero.mp hrow.symm).resolve_left hμ
    · have hrow := congrFun hv k
      rw [superdiagShift_mulVec_of_not_lt v hlt, Pi.smul_apply, smul_eq_mul] at hrow
      exact (mul_eq_zero.mp hrow.symm).resolve_left hμ
  · exact hsupp k (Nat.pos_of_ne_zero hk)

/-- Any vector satisfying `(superdiagShift r)ᴴ *ᵥ v = μ • v` over a star integral domain vanishes
at all coordinates `k.1 + 1 < r`. -/
theorem conjTranspose_superdiagShift_coord_eq_zero_of_mulVec_eq_smul {𝕜 : Type*} [CommRing 𝕜]
    [IsDomain 𝕜] [StarRing 𝕜] {r : ℕ} {v : Fin r → 𝕜} {μ : 𝕜}
    (hv : (superdiagShift r)ᴴ *ᵥ v = μ • v) :
    ∀ k : Fin r, k.1 + 1 < r → v k = 0 := by
  by_cases hμ : μ = 0
  · intro k hk
    let i : Fin r := ⟨k.1 + 1, hk⟩
    have hi : 0 < i.1 := Nat.succ_pos k.1
    have hik : (⟨i.1 - 1, by omega⟩ : Fin r) = k := Fin.ext rfl
    have hrow := congrFun hv i
    rw [conjTranspose_superdiagShift_mulVec_of_pos v hi, hik, hμ, zero_smul, Pi.zero_apply] at hrow
    exact hrow
  · suffices hall : ∀ n : ℕ, ∀ k : Fin r, k.1 = n → v k = 0 from fun k _ ↦ hall k.1 k rfl
    intro n; induction n with
    | zero =>
      intro k hk; have hrow := congrFun hv k
      rw [conjTranspose_superdiagShift_mulVec_zero v hk, Pi.smul_apply, smul_eq_mul] at hrow
      exact (mul_eq_zero.mp hrow.symm).resolve_left hμ
    | succ n ih =>
      intro k hk; have hpos : 0 < k.1 := by omega
      have hprev : v ⟨k.1 - 1, by omega⟩ = 0 := ih ⟨k.1 - 1, by omega⟩ (by simp; omega)
      have hrow := congrFun hv k
      rw [conjTranspose_superdiagShift_mulVec_of_pos v hpos, hprev, Pi.smul_apply,
        smul_eq_mul] at hrow
      exact (mul_eq_zero.mp hrow.symm).resolve_left hμ

/-- **Adjoint-eigenvector collapse of `(superdiagShift r)ᴴ`**: every nonzero eigenvector `v` of
`(superdiagShift r)ᴴ` has eigenvalue `μ = 0` and vanishes outside the last coordinate `r - 1`. -/
theorem conjTranspose_superdiagShift_eigenvector_eq_zero_and_support {𝕜 : Type*} [CommRing 𝕜]
    [IsDomain 𝕜] [StarRing 𝕜] {r : ℕ} {v : Fin r → 𝕜} {μ : 𝕜} (hv_ne : v ≠ 0)
    (hv : (superdiagShift r)ᴴ *ᵥ v = μ • v) :
    μ = 0 ∧ ∀ k : Fin r, k.1 + 1 < r → v k = 0 := by
  have hsupp := conjTranspose_superdiagShift_coord_eq_zero_of_mulVec_eq_smul hv
  refine ⟨?_, hsupp⟩
  by_contra hμ; apply hv_ne; ext k
  by_cases hlt : k.1 + 1 < r
  · exact hsupp k hlt
  · by_cases hpos : 0 < k.1
    · have hprev : v ⟨k.1 - 1, by omega⟩ = 0 := hsupp ⟨k.1 - 1, by omega⟩ (by simp; omega)
      have hrow := congrFun hv k
      rw [conjTranspose_superdiagShift_mulVec_of_pos v hpos, hprev, Pi.smul_apply,
        smul_eq_mul] at hrow
      exact (mul_eq_zero.mp hrow.symm).resolve_left hμ
    · have hrow := congrFun hv k
      rw [conjTranspose_superdiagShift_mulVec_zero v (by omega), Pi.smul_apply, smul_eq_mul] at hrow
      exact (mul_eq_zero.mp hrow.symm).resolve_left hμ

private lemma rank_le_one_of_eq_zero_off_coord {𝕜 : Type*} [Field 𝕜] {r : ℕ}
    (M : Matrix (Fin r) (Fin r) 𝕜) (i₀ : Fin r) (hM : ∀ i j : Fin r, i ≠ i₀ → M i j = 0) :
    M.rank ≤ 1 := by
  rw [Matrix.rank]
  have hsub : LinearMap.range M.mulVecLin ≤ Submodule.span 𝕜 {Pi.single i₀ (1 : 𝕜)} := by
    rintro y ⟨x, rfl⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨(M *ᵥ x) i₀, ?_⟩
    ext i; by_cases hi : i = i₀
    · subst hi; simp
    · simp only [Pi.smul_apply, Pi.single_eq_of_ne hi, smul_zero, mulVecLin_apply, Matrix.mulVec,
        dotProduct]
      exact (Finset.sum_eq_zero fun j _ ↦ by rw [hM i j hi, zero_mul]).symm
  exact (Submodule.finrank_mono hsub).trans (finrank_span_le_card _)

/-- **Singularity and rank collapse of right-eigenvector matrices for `superdiagShift r`**: for
every `r ≥ 2`, any `r × r` matrix `S` whose columns satisfy the eigenvalue equation
`superdiagShift r *ᵥ (fun i ↦ S i j) = μ j • (fun i ↦ S i j)` has `S.rank ≤ 1`, `S.det = 0`, and
`¬ IsUnit S`. -/
theorem superdiagShift_eigenvector_matrix_singular {𝕜 : Type*} [Field 𝕜] {r : ℕ} (hr : 2 ≤ r)
    (S : Matrix (Fin r) (Fin r) 𝕜) (μ : Fin r → 𝕜)
    (hS : ∀ j : Fin r, superdiagShift r *ᵥ (fun i ↦ S i j) = μ j • (fun i ↦ S i j)) :
    S.rank ≤ 1 ∧ S.det = 0 ∧ ¬ IsUnit S := by
  have hzero : ∀ i j : Fin r, 0 < i.1 → S i j = 0 := fun i j hi ↦
    superdiagShift_coord_eq_zero_of_mulVec_eq_smul (hS j) i hi
  have hrank : S.rank ≤ 1 :=
    rank_le_one_of_eq_zero_off_coord S ⟨0, by omega⟩ fun i j hi ↦
      hzero i j (Nat.pos_of_ne_zero fun h0 ↦ hi (Fin.ext h0))
  have hdet : S.det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero ⟨1, hr⟩ fun j ↦ hzero ⟨1, hr⟩ j Nat.one_pos
  exact ⟨hrank, hdet, by rw [isUnit_iff_isUnit_det, hdet]; exact not_isUnit_zero⟩

/-- **Singularity and rank collapse of adjoint-eigenvector matrices for `(superdiagShift r)ᴴ`**:
for every `r ≥ 2`, any `r × r` matrix `G` whose columns satisfy
`(superdiagShift r)ᴴ *ᵥ (fun i ↦ G i j) = ν j • (fun i ↦ G i j)` has `G.rank ≤ 1`, `G.det = 0`,
and `¬ IsUnit G`. -/
theorem conjTranspose_superdiagShift_eigenvector_matrix_singular {𝕜 : Type*} [Field 𝕜]
    [StarRing 𝕜] {r : ℕ} (hr : 2 ≤ r) (G : Matrix (Fin r) (Fin r) 𝕜) (ν : Fin r → 𝕜)
    (hG : ∀ j : Fin r, (superdiagShift r)ᴴ *ᵥ (fun i ↦ G i j) = ν j • (fun i ↦ G i j)) :
    G.rank ≤ 1 ∧ G.det = 0 ∧ ¬ IsUnit G := by
  have hzero : ∀ i j : Fin r, i.1 + 1 < r → G i j = 0 := fun i j hi ↦
    conjTranspose_superdiagShift_coord_eq_zero_of_mulVec_eq_smul (hG j) i hi
  have hrank : G.rank ≤ 1 :=
    rank_le_one_of_eq_zero_off_coord G ⟨r - 1, by omega⟩ fun i j hi ↦
      hzero i j (by have := i.isLt; have : i.1 ≠ r - 1 := fun h ↦ hi (Fin.ext h); omega)
  have hdet : G.det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero ⟨0, by omega⟩ fun j ↦
      hzero ⟨0, by omega⟩ j (by dsimp; omega)
  exact ⟨hrank, hdet, by rw [isUnit_iff_isUnit_det, hdet]; exact not_isUnit_zero⟩

/-- Explicit dimension-`10` Jordan-block instantiation: every candidate right-eigenvector matrix `S`
and adjoint-eigenvector matrix `G` of `superdiagShift 10` has rank at most `1`, determinant `0`, and
is non-invertible. -/
theorem superdiagShift_ten_eigenvector_singular {𝕜 : Type*} [Field 𝕜] [StarRing 𝕜]
    (S G : Matrix (Fin 10) (Fin 10) 𝕜) (μ ν : Fin 10 → 𝕜)
    (hS : ∀ j : Fin 10, superdiagShift 10 *ᵥ (fun i ↦ S i j) = μ j • (fun i ↦ S i j))
    (hG : ∀ j : Fin 10, (superdiagShift 10)ᴴ *ᵥ (fun i ↦ G i j) = ν j • (fun i ↦ G i j)) :
    (S.rank ≤ 1 ∧ S.det = 0 ∧ ¬ IsUnit S) ∧ (G.rank ≤ 1 ∧ G.det = 0 ∧ ¬ IsUnit G) :=
  ⟨superdiagShift_eigenvector_matrix_singular (by decide) S μ hS,
    conjTranspose_superdiagShift_eigenvector_matrix_singular (by decide) G ν hG⟩

/-- Explicit dimension-`11` (`diag(ones(10, 1), 1)`) instantiation: every candidate
right-eigenvector matrix `S` and adjoint-eigenvector matrix `G` of `superdiagShift 11` has rank at
most `1`, determinant `0`, and is non-invertible. -/
theorem superdiagShift_eleven_eigenvector_singular {𝕜 : Type*} [Field 𝕜] [StarRing 𝕜]
    (S G : Matrix (Fin 11) (Fin 11) 𝕜) (μ ν : Fin 11 → 𝕜)
    (hS : ∀ j : Fin 11, superdiagShift 11 *ᵥ (fun i ↦ S i j) = μ j • (fun i ↦ S i j))
    (hG : ∀ j : Fin 11, (superdiagShift 11)ᴴ *ᵥ (fun i ↦ G i j) = ν j • (fun i ↦ G i j)) :
    (S.rank ≤ 1 ∧ S.det = 0 ∧ ¬ IsUnit S) ∧ (G.rank ≤ 1 ∧ G.det = 0 ∧ ¬ IsUnit G) :=
  ⟨superdiagShift_eigenvector_matrix_singular (by decide) S μ hS,
    conjTranspose_superdiagShift_eigenvector_matrix_singular (by decide) G ν hG⟩

end DefectiveJordanShift

/-! ### 2. Partial Schur decomposition and Koopman Schur functions (Section 4.1) -/

section SchurDefs

variable {ι κ α 𝕜 : Type*}

/-- Matrix of orthonormal Schur vectors $Z = V Q \in \mathrm{Matrix}\,\kappa\,(\mathrm{Fin}\,r)\,
\mathbb{k}$ lifting a unitary Schur factor $Q$ of the Rayleigh quotient via the right singular
vectors $V$ of an economy SVD. -/
def schurVectors [Semiring 𝕜] {r : ℕ} (D : Matrix.EconomySVD ι κ r 𝕜)
    (Q : Matrix (Fin r) (Fin r) 𝕜) : Matrix κ (Fin r) 𝕜 :=
  D.V * Q

theorem schurVectors_def [Semiring 𝕜] {r : ℕ} (D : Matrix.EconomySVD ι κ r 𝕜)
    (Q : Matrix (Fin r) (Fin r) 𝕜) : schurVectors D Q = D.V * Q := rfl

@[simp, grind =]
theorem schurVectors_apply [Semiring 𝕜] {r : ℕ} (D : Matrix.EconomySVD ι κ r 𝕜)
    (Q : Matrix (Fin r) (Fin r) 𝕜) (k : κ) (j : Fin r) :
    schurVectors D Q k j = ∑ i : Fin r, D.V k i * Q i j := rfl

@[simp, grind =]
theorem schurVectors_one [Semiring 𝕜] {r : ℕ} (D : Matrix.EconomySVD ι κ r 𝕜) :
    schurVectors D 1 = D.V := Matrix.mul_one D.V

theorem schurVectors_mul [Semiring 𝕜] {r : ℕ} (D : Matrix.EconomySVD ι κ r 𝕜)
    (Q Θ : Matrix (Fin r) (Fin r) 𝕜) :
    schurVectors D (Q * Θ) = schurVectors D Q * Θ :=
  (Matrix.mul_assoc D.V Q Θ).symm

/-- Approximate Koopman Schur function $\zeta_j(\mathrm{pt}) = \sum_{k} \psi_k(\mathrm{pt}) Z_{k, j}
= (\psi(\mathrm{pt})^T Z)_j$ associated with the $j$-th column of a Schur vector matrix $Z$. -/
def schurFunction [Semiring 𝕜] [Fintype κ] {r : ℕ} (ψ : κ → α → 𝕜)
    (Z : Matrix κ (Fin r) 𝕜) (j : Fin r) (pt : α) : 𝕜 :=
  ∑ k : κ, ψ k pt * Z k j

theorem schurFunction_def [Semiring 𝕜] [Fintype κ] {r : ℕ} (ψ : κ → α → 𝕜)
    (Z : Matrix κ (Fin r) 𝕜) (j : Fin r) :
    schurFunction ψ Z j = fun pt ↦ ∑ k : κ, ψ k pt * Z k j := rfl

@[simp, grind =]
theorem schurFunction_apply [Semiring 𝕜] [Fintype κ] {r : ℕ} (ψ : κ → α → 𝕜)
    (Z : Matrix κ (Fin r) 𝕜) (j : Fin r) (pt : α) :
    schurFunction ψ Z j pt = ∑ k : κ, ψ k pt * Z k j := rfl

/-- Row vector of Schur functions $\zeta(\mathrm{pt}) = (\zeta_1(\mathrm{pt}), \ldots,
\zeta_r(\mathrm{pt})) = \psi(\mathrm{pt})^T Z$ evaluated at state $\mathrm{pt}$. -/
def schurFunctionVec [Semiring 𝕜] [Fintype κ] {r : ℕ} (ψ : κ → α → 𝕜)
    (Z : Matrix κ (Fin r) 𝕜) (pt : α) : Fin r → 𝕜 :=
  fun j ↦ schurFunction ψ Z j pt

theorem schurFunctionVec_def [Semiring 𝕜] [Fintype κ] {r : ℕ} (ψ : κ → α → 𝕜)
    (Z : Matrix κ (Fin r) 𝕜) (pt : α) :
    schurFunctionVec ψ Z pt = fun j ↦ schurFunction ψ Z j pt := rfl

@[simp, grind =]
theorem schurFunctionVec_apply [Semiring 𝕜] [Fintype κ] {r : ℕ} (ψ : κ → α → 𝕜)
    (Z : Matrix κ (Fin r) 𝕜) (pt : α) (j : Fin r) :
    schurFunctionVec ψ Z pt j = schurFunction ψ Z j pt := rfl

/-- `schurFunctionVec ψ Z pt` equals the row-vector matrix product `(fun k ↦ ψ k pt) ᵥ* Z`. -/
theorem schurFunctionVec_eq_vecMul [Semiring 𝕜] [Fintype κ] {r : ℕ} (ψ : κ → α → 𝕜)
    (Z : Matrix κ (Fin r) 𝕜) (pt : α) :
    schurFunctionVec ψ Z pt = (fun k ↦ ψ k pt) ᵥ* Z := rfl

/-- Right-multiplying the coefficient matrix $Z$ transforms `schurFunctionVec` by `ᵥ*`. -/
theorem schurFunctionVec_mul [Semiring 𝕜] [Fintype κ] {r s : ℕ} (ψ : κ → α → 𝕜)
    (Z : Matrix κ (Fin r) 𝕜) (M : Matrix (Fin r) (Fin s) 𝕜) (pt : α) :
    schurFunctionVec ψ (Z * M) pt = schurFunctionVec ψ Z pt ᵥ* M := by
  rw [schurFunctionVec_eq_vecMul, schurFunctionVec_eq_vecMul, Matrix.vecMul_vecMul]

/-- Reordered Schur functions satisfy `schurFunctionVec ψ (schurVectors D Q * Θ) pt =
schurFunctionVec ψ (schurVectors D Q) pt ᵥ* Θ`. -/
theorem schurFunctionVec_reordered_eq [Semiring 𝕜] [Fintype κ] {r : ℕ} (ψ : κ → α → 𝕜)
    (D : Matrix.EconomySVD ι κ r 𝕜) (Q Θ : Matrix (Fin r) (Fin r) 𝕜) (pt : α) :
    schurFunctionVec ψ (schurVectors D Q * Θ) pt =
      schurFunctionVec ψ (schurVectors D Q) pt ᵥ* Θ :=
  schurFunctionVec_mul ψ (schurVectors D Q) Θ pt

/-- Each Schur function built from `schurVectors D Q` agrees with `edmdEigenfunction` evaluated on
the corresponding column of `Q`. -/
theorem schurFunction_schurVectors_eq_edmdEigenfunction [CommSemiring 𝕜] [Fintype κ] {r : ℕ}
    (ψ : κ → α → 𝕜) (D : Matrix.EconomySVD ι κ r 𝕜) (Q : Matrix (Fin r) (Fin r) 𝕜)
    (j : Fin r) (pt : α) :
    schurFunction ψ (schurVectors D Q) j pt = edmdEigenfunction ψ D (Q.col j) pt := by
  rw [schurFunction_apply, edmdEigenfunction_apply]; congr 1

end SchurDefs

section PartialSchurAndFunctions

variable {ι κ α 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ]

/-- Over `ℂ`, every reduced EDMD Rayleigh quotient admits a unitary Schur decomposition
`edmdRayleighQuotient D Ψ_y = Q * T * Qᴴ` with `Q` unitary and `T` upper triangular. -/
theorem exists_edmdRayleighQuotient_schur_complex {ι' κ' : Type*} [Fintype ι'] [Fintype κ']
    {r : ℕ} (D : Matrix.EconomySVD ι' κ' r ℂ) (Ψ_y : Matrix ι' κ' ℂ) :
    ∃ Q ∈ Matrix.unitaryGroup (Fin r) ℂ, ∃ T : Matrix (Fin r) (Fin r) ℂ,
      T.IsUpperTriangular ∧ edmdRayleighQuotient D Ψ_y = Q * T * Qᴴ := by
  obtain ⟨Q, hQ, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular
    (edmdRayleighQuotient D Ψ_y)
  refine ⟨Q, hQ, Qᴴ * edmdRayleighQuotient D Ψ_y * Q, hT, ?_⟩
  have hQQ : Q * Qᴴ = 1 := by simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hQ
  calc edmdRayleighQuotient D Ψ_y
      = (Q * Qᴴ) * edmdRayleighQuotient D Ψ_y * (Q * Qᴴ) := by
          rw [hQQ, Matrix.one_mul, Matrix.mul_one]
    _ = Q * (Qᴴ * edmdRayleighQuotient D Ψ_y * Q) * Qᴴ := by simp only [Matrix.mul_assoc]

/-- **Orthonormality of Schur vectors**: if `D` is an economy SVD of `Ψ_x` and `Q` is unitary, then
`(schurVectors D Q)ᴴ * schurVectors D Q = 1`. -/
theorem conjTranspose_schurVectors_mul_self {r : ℕ} {D : Matrix.EconomySVD ι κ r 𝕜}
    {Ψ_x : Matrix ι κ 𝕜} (hD : D.IsEconomySVD Ψ_x) {Q : Matrix (Fin r) (Fin r) 𝕜}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin r) 𝕜) :
    (schurVectors D Q)ᴴ * schurVectors D Q = 1 := by
  have hV : D.Vᴴ * D.V = 1 := ((EconomySVD.isEconomySVD_iff D Ψ_x).mp hD).2.1
  have hQQ : Qᴴ * Q = 1 := by
    simpa only [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hQ
  calc (D.V * Q)ᴴ * (D.V * Q)
      = Qᴴ * (D.Vᴴ * D.V) * Q := by rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hV, Matrix.mul_one, hQQ]

/-- **Partial Schur decomposition of $U_N$**: if `D` is an economy SVD of `Ψ_x`, `Q` is unitary, and
`edmdRayleighQuotient D Ψ_y = Q * T * Qᴴ`, then `edmdCompression Ψ_x Ψ_y * Z = Z * T` for
`Z = schurVectors D Q`. -/
theorem edmdCompression_mul_schurVectors {r : ℕ} {D : Matrix.EconomySVD ι κ r 𝕜}
    {Ψ_x Ψ_y : Matrix ι κ 𝕜} (hD : D.IsEconomySVD Ψ_x) {Q T : Matrix (Fin r) (Fin r) 𝕜}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin r) 𝕜)
    (hSchur : edmdRayleighQuotient D Ψ_y = Q * T * Qᴴ) :
    edmdCompression Ψ_x Ψ_y * schurVectors D Q = schurVectors D Q * T := by
  have hQQ : Qᴴ * Q = 1 := by
    simpa only [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hQ
  calc edmdCompression Ψ_x Ψ_y * (D.V * Q)
      = (edmdCompression Ψ_x Ψ_y * D.V) * Q := (Matrix.mul_assoc _ _ _).symm
    _ = D.V * edmdRayleighQuotient D Ψ_y * Q := by
          rw [edmdCompression_mul_V_eq_mul_edmdRayleighQuotient hD Ψ_y]
    _ = (D.V * Q) * T * (Qᴴ * Q) := by rw [hSchur]; simp only [Matrix.mul_assoc]
    _ = (D.V * Q) * T := by rw [hQQ, Matrix.mul_one]

/-- Compressing `edmdCompression Ψ_x Ψ_y` onto the orthonormal Schur basis `schurVectors D Q`
recovers the upper-triangular Schur factor `T`. -/
theorem conjTranspose_schurVectors_mul_edmdCompression_mul_schurVectors {r : ℕ}
    {D : Matrix.EconomySVD ι κ r 𝕜} {Ψ_x Ψ_y : Matrix ι κ 𝕜} (hD : D.IsEconomySVD Ψ_x)
    {Q T : Matrix (Fin r) (Fin r) 𝕜} (hQ : Q ∈ Matrix.unitaryGroup (Fin r) 𝕜)
    (hSchur : edmdRayleighQuotient D Ψ_y = Q * T * Qᴴ) :
    (schurVectors D Q)ᴴ * edmdCompression Ψ_x Ψ_y * schurVectors D Q = T := by
  rw [Matrix.mul_assoc, edmdCompression_mul_schurVectors hD hQ hSchur, ← Matrix.mul_assoc,
    conjTranspose_schurVectors_mul_self hD hQ, Matrix.one_mul]

private lemma pow_mul_of_intertwine {m n R : Type*} [Semiring R] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m m R} {Z : Matrix m n R} {B : Matrix n n R}
    (h : A * Z = Z * B) (k : ℕ) : A ^ k * Z = Z * B ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, Matrix.one_mul, Matrix.mul_one]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, h, Matrix.mul_assoc, ← pow_succ']

/-- **Power covariance of the partial Schur decomposition**: `(edmdCompression Ψ_x Ψ_y) ^ k * Z =
Z * T ^ k` for every `k : ℕ`. -/
theorem edmdCompression_pow_mul_schurVectors [DecidableEq κ] {r : ℕ}
    {D : Matrix.EconomySVD ι κ r 𝕜} {Ψ_x Ψ_y : Matrix ι κ 𝕜} (hD : D.IsEconomySVD Ψ_x)
    {Q T : Matrix (Fin r) (Fin r) 𝕜} (hQ : Q ∈ Matrix.unitaryGroup (Fin r) 𝕜)
    (hSchur : edmdRayleighQuotient D Ψ_y = Q * T * Qᴴ) (k : ℕ) :
    edmdCompression Ψ_x Ψ_y ^ k * schurVectors D Q = schurVectors D Q * T ^ k :=
  pow_mul_of_intertwine (edmdCompression_mul_schurVectors hD hQ hSchur) k

/-- **Polynomial functional calculus covariance**: for every polynomial `p : Polynomial 𝕜`,
`aeval (edmdCompression Ψ_x Ψ_y) p * schurVectors D Q = schurVectors D Q * aeval T p`. -/
theorem aeval_edmdCompression_mul_schurVectors [DecidableEq κ] {r : ℕ}
    {D : Matrix.EconomySVD ι κ r 𝕜} {Ψ_x Ψ_y : Matrix ι κ 𝕜} (hD : D.IsEconomySVD Ψ_x)
    {Q T : Matrix (Fin r) (Fin r) 𝕜} (hQ : Q ∈ Matrix.unitaryGroup (Fin r) 𝕜)
    (hSchur : edmdRayleighQuotient D Ψ_y = Q * T * Qᴴ) (p : Polynomial 𝕜) :
    Polynomial.aeval (edmdCompression Ψ_x Ψ_y) p * schurVectors D Q =
      schurVectors D Q * Polynomial.aeval T p := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => rw [map_add, Matrix.add_mul, ih₁, ih₂, map_add, Matrix.mul_add]
  | monomial k c =>
    rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, Matrix.one_mul, smul_mul_assoc,
      Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
      edmdCompression_pow_mul_schurVectors hD hQ hSchur k]

/-- **Operator-level Koopman residual identity on `ψ(·)ᵀ Z`**: applying `koopmanOp F` componentwise
to `(fun k ↦ ψ k ·) ᵥ* Z` yields `((fun k ↦ ψ k pt) ᵥ* Z) ᵥ* T + edmdResidual F ψ Ψ_x Ψ_y pt ᵥ* Z`.
-/
theorem koopmanOp_schurVectors_eq_residual {r : ℕ} {D : Matrix.EconomySVD ι κ r 𝕜}
    {Ψ_x Ψ_y : Matrix ι κ 𝕜} (hD : D.IsEconomySVD Ψ_x) {Q T : Matrix (Fin r) (Fin r) 𝕜}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin r) 𝕜)
    (hSchur : edmdRayleighQuotient D Ψ_y = Q * T * Qᴴ)
    (F : α → α) (ψ : κ → α → 𝕜) (pt : α) :
    (fun j ↦ koopmanOp F (fun q ↦ ((fun k ↦ ψ k q) ᵥ* schurVectors D Q) j) pt) =
      ((fun k ↦ ψ k pt) ᵥ* schurVectors D Q) ᵥ* T +
        edmdResidual F ψ Ψ_x Ψ_y pt ᵥ* schurVectors D Q := by
  ext j
  rw [Pi.add_apply, koopmanOp_vecMul_eq_edmdCompression_add_residual F ψ Ψ_x Ψ_y
    (schurVectors D Q) pt j, edmdCompression_mul_schurVectors hD hQ hSchur, Matrix.vecMul_vecMul]

/-- **Exact Koopman residual identity for Schur functions**:
`koopmanOp F (schurFunction ψ (schurVectors D Q) ·) pt = schurFunctionVec ψ (schurVectors D Q) pt ᵥ*
T + edmdResidual F ψ Ψ_x Ψ_y pt ᵥ* schurVectors D Q`. -/
theorem koopmanOp_schurFunction_eq {r : ℕ} {D : Matrix.EconomySVD ι κ r 𝕜}
    {Ψ_x Ψ_y : Matrix ι κ 𝕜} (hD : D.IsEconomySVD Ψ_x) {Q T : Matrix (Fin r) (Fin r) 𝕜}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin r) 𝕜)
    (hSchur : edmdRayleighQuotient D Ψ_y = Q * T * Qᴴ)
    (F : α → α) (ψ : κ → α → 𝕜) (pt : α) :
    (fun j ↦ koopmanOp F (schurFunction ψ (schurVectors D Q) j) pt) =
      schurFunctionVec ψ (schurVectors D Q) pt ᵥ* T +
        edmdResidual F ψ Ψ_x Ψ_y pt ᵥ* schurVectors D Q :=
  koopmanOp_schurVectors_eq_residual hD hQ hSchur F ψ pt

/-- Pointwise coordinate version of `koopmanOp_schurFunction_eq` at mode index `j : Fin r`. -/
theorem koopmanOp_schurFunction_apply {r : ℕ} {D : Matrix.EconomySVD ι κ r 𝕜}
    {Ψ_x Ψ_y : Matrix ι κ 𝕜} (hD : D.IsEconomySVD Ψ_x) {Q T : Matrix (Fin r) (Fin r) 𝕜}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin r) 𝕜)
    (hSchur : edmdRayleighQuotient D Ψ_y = Q * T * Qᴴ)
    (F : α → α) (ψ : κ → α → 𝕜) (pt : α) (j : Fin r) :
    koopmanOp F (schurFunction ψ (schurVectors D Q) j) pt =
      (schurFunctionVec ψ (schurVectors D Q) pt ᵥ* T) j +
        (edmdResidual F ψ Ψ_x Ψ_y pt ᵥ* schurVectors D Q) j :=
  congrFun (koopmanOp_schurFunction_eq hD hQ hSchur F ψ pt) j

private lemma mul_submatrix_castLE_of_isUpperTriangular {m : Type*} {i r : ℕ}
    (Z : Matrix m (Fin r) 𝕜) {T : Matrix (Fin r) (Fin r) 𝕜} (hT : T.IsUpperTriangular)
    (hi : i ≤ r) :
    (Z * T).submatrix id (Fin.castLE hi) =
      Z.submatrix id (Fin.castLE hi) * T.submatrix (Fin.castLE hi) (Fin.castLE hi) := by
  ext k j
  simp only [submatrix_apply, id_eq, Matrix.mul_apply]
  have hsub :
      (∑ a : Fin r, Z k a * T a (Fin.castLE hi j)) =
        ∑ a ∈ Finset.univ.image (Fin.castLE hi), Z k a * T a (Fin.castLE hi j) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_
    have hge : i ≤ a.1 := by
      by_contra hlt
      exact ha (Finset.mem_image.mpr ⟨⟨a.1, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    rw [hT (Fin.lt_def.mpr (lt_of_lt_of_le j.isLt hge)), mul_zero]
  rw [hsub, Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective hi h]

/-- **Nested partial Schur triangulation of $U_N$**: when `T` is upper triangular, the first
`i ≤ r` columns of `schurVectors D Q` span a `U_N`-invariant subspace with upper-triangular
compression `T.submatrix (Fin.castLE hi) (Fin.castLE hi)`. -/
theorem edmdCompression_mul_schurVectors_submatrix_castLE {i r : ℕ}
    {D : Matrix.EconomySVD ι κ r 𝕜} {Ψ_x Ψ_y : Matrix ι κ 𝕜} (hD : D.IsEconomySVD Ψ_x)
    {Q T : Matrix (Fin r) (Fin r) 𝕜} (hQ : Q ∈ Matrix.unitaryGroup (Fin r) 𝕜)
    (hT : T.IsUpperTriangular) (hSchur : edmdRayleighQuotient D Ψ_y = Q * T * Qᴴ) (hi : i ≤ r) :
    edmdCompression Ψ_x Ψ_y * (schurVectors D Q).submatrix id (Fin.castLE hi) =
      (schurVectors D Q).submatrix id (Fin.castLE hi) *
        T.submatrix (Fin.castLE hi) (Fin.castLE hi) := by
  have hmul :
      edmdCompression Ψ_x Ψ_y * (schurVectors D Q).submatrix id (Fin.castLE hi) =
        (edmdCompression Ψ_x Ψ_y * schurVectors D Q).submatrix id (Fin.castLE hi) := by
    ext k j; simp [Matrix.mul_apply]
  rw [hmul, edmdCompression_mul_schurVectors hD hQ hSchur,
    mul_submatrix_castLE_of_isUpperTriangular _ hT hi]

/-- **Nested operator-level Koopman Schur triangulation**: for every truncation order `i ≤ r`,
applying `koopmanOp F` to the leading `i` Schur functions yields the leading `i × i` submatrix
`T(1:i, 1:i)` plus the projected EDMD residual. -/
theorem koopmanOp_schurFunction_submatrix_castLE_eq {i r : ℕ}
    {D : Matrix.EconomySVD ι κ r 𝕜} {Ψ_x Ψ_y : Matrix ι κ 𝕜} (hD : D.IsEconomySVD Ψ_x)
    {Q T : Matrix (Fin r) (Fin r) 𝕜} (hQ : Q ∈ Matrix.unitaryGroup (Fin r) 𝕜)
    (hT : T.IsUpperTriangular) (hSchur : edmdRayleighQuotient D Ψ_y = Q * T * Qᴴ) (hi : i ≤ r)
    (F : α → α) (ψ : κ → α → 𝕜) (pt : α) :
    (fun j : Fin i ↦ koopmanOp F (schurFunction ψ (schurVectors D Q) (Fin.castLE hi j)) pt) =
      (fun j : Fin i ↦ schurFunction ψ (schurVectors D Q) (Fin.castLE hi j) pt) ᵥ*
        T.submatrix (Fin.castLE hi) (Fin.castLE hi) +
        edmdResidual F ψ Ψ_x Ψ_y pt ᵥ* (schurVectors D Q).submatrix id (Fin.castLE hi) := by
  ext j
  have hfn : schurFunction ψ (schurVectors D Q) (Fin.castLE hi j) =
      fun q ↦ ((fun k ↦ ψ k q) ᵥ* (schurVectors D Q).submatrix id (Fin.castLE hi)) j := rfl
  rw [hfn, Pi.add_apply, koopmanOp_vecMul_eq_edmdCompression_add_residual F ψ Ψ_x Ψ_y
    ((schurVectors D Q).submatrix id (Fin.castLE hi)) pt j,
    edmdCompression_mul_schurVectors_submatrix_castLE hD hQ hT hSchur hi, ← Matrix.vecMul_vecMul]
  rfl

/-- **Approximate Koopman subspace flag**: every observable `f` in the span of the first `i ≤ r`
Schur functions maps under `koopmanOp F` to an element of that same `i`-dimensional span plus an
EDMD residual term `(fun pt ↦ edmdResidual F ψ Ψ_x Ψ_y pt ⬝ᵥ (Z_{:, 1:i} *ᵥ c))`. -/
theorem koopmanOp_mem_span_schurFunction_castLE_add_residual {i r : ℕ}
    {D : Matrix.EconomySVD ι κ r 𝕜} {Ψ_x Ψ_y : Matrix ι κ 𝕜} (hD : D.IsEconomySVD Ψ_x)
    {Q T : Matrix (Fin r) (Fin r) 𝕜} (hQ : Q ∈ Matrix.unitaryGroup (Fin r) 𝕜)
    (hT : T.IsUpperTriangular) (hSchur : edmdRayleighQuotient D Ψ_y = Q * T * Qᴴ) (hi : i ≤ r)
    (F : α → α) (ψ : κ → α → 𝕜) (c : Fin i → 𝕜) :
    let ζ_i : Fin i → α → 𝕜 := fun j ↦ schurFunction ψ (schurVectors D Q) (Fin.castLE hi j)
    let Z_i : Matrix κ (Fin i) 𝕜 := (schurVectors D Q).submatrix id (Fin.castLE hi)
    let T_i : Matrix (Fin i) (Fin i) 𝕜 := T.submatrix (Fin.castLE hi) (Fin.castLE hi)
    koopmanOp F (∑ j : Fin i, c j • ζ_i j) =
      (∑ j : Fin i, (T_i *ᵥ c) j • ζ_i j) +
        fun pt ↦ dotProduct (edmdResidual F ψ Ψ_x Ψ_y pt) (Z_i *ᵥ c) := by
  intro ζ_i Z_i T_i; ext pt
  have hstep := koopmanOp_schurFunction_submatrix_castLE_eq hD hQ hT hSchur hi F ψ pt
  have hlhs : koopmanOp F (∑ j : Fin i, c j • ζ_i j) pt =
      ∑ j : Fin i, c j * koopmanOp F (ζ_i j) pt := by
    simp [koopmanOp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hlhs, Pi.add_apply]
  have hsub : (∑ j : Fin i, c j * koopmanOp F (ζ_i j) pt) =
      ∑ j : Fin i, c j * ((fun l ↦ ζ_i l pt) ᵥ* T_i + edmdResidual F ψ Ψ_x Ψ_y pt ᵥ* Z_i) j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [← congrFun hstep j]
  rw [hsub]
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.vecMul, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

end PartialSchurAndFunctions

section RemarkOrthogonalityAndGS

variable {ι κ ν α 𝕜 H : Type*} [RCLike 𝕜]

/-- **Inner-product Gram transfer**: if `ψ_vec : κ → H` is an orthonormal family in an inner product
space `H`, then the linear combinations `ζ_vec j = ∑ k, Z k j • ψ_vec k` satisfy
`⟪ζ_vec i, ζ_vec j⟫_𝕜 = (Zᴴ * Z) i j`. -/
theorem inner_schurLinearComb_eq [Fintype κ] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {ψ_vec : κ → H} (hψ : Orthonormal 𝕜 ψ_vec) (Z : Matrix κ ν 𝕜) (i j : ν) :
    ⟪∑ k : κ, Z k i • ψ_vec k, ∑ l : κ, Z l j • ψ_vec l⟫_𝕜 = (Zᴴ * Z) i j := by
  rw [sum_inner, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_smul_left, inner_sum, Finset.sum_eq_single k]
  · have hkk : ⟪ψ_vec k, ψ_vec k⟫_𝕜 = 1 := by simp [inner_self_eq_norm_sq_to_K, hψ.1 k]
    rw [inner_smul_right, hkk, mul_one, conjTranspose_apply, RCLike.star_def]
  · intro l _ hlk
    rw [inner_smul_right, hψ.2 (Ne.symm hlk), mul_zero]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- **Orthonormality transfer to Schur functions**: if `ψ_vec : κ → H` is orthonormal in `H` and
`Zᴴ * Z = 1`, then `fun j ↦ ∑ k, Z k j • ψ_vec k` is orthonormal in `H`. -/
theorem orthonormal_schurLinearComb [Fintype κ] [DecidableEq ν]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {ψ_vec : κ → H} (hψ : Orthonormal 𝕜 ψ_vec)
    {Z : Matrix κ ν 𝕜} (hZ : Zᴴ * Z = 1) :
    Orthonormal 𝕜 (fun j : ν ↦ ∑ k : κ, Z k j • ψ_vec k) := by
  rw [orthonormal_iff_ite]; intro i j; rw [inner_schurLinearComb_eq hψ Z i j, hZ, Matrix.one_apply]

/-- Specialization of `orthonormal_schurLinearComb` to `Z = schurVectors D Q`. -/
theorem orthonormal_schurVectors_linearComb [Fintype ι] [Fintype κ] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {r : ℕ} {D : Matrix.EconomySVD ι κ r 𝕜} {Ψ_x : Matrix ι κ 𝕜}
    (hD : D.IsEconomySVD Ψ_x) {Q : Matrix (Fin r) (Fin r) 𝕜}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin r) 𝕜) {ψ_vec : κ → H} (hψ : Orthonormal 𝕜 ψ_vec) :
    Orthonormal 𝕜 (fun j : Fin r ↦ ∑ k : κ, schurVectors D Q k j • ψ_vec k) :=
  orthonormal_schurLinearComb hψ (conjTranspose_schurVectors_mul_self hD hQ)

/-- The inverse of an invertible upper-triangular square matrix is upper triangular. -/
theorem isUpperTriangular_inv_of_isUpperTriangular {m R : Type*} [Fintype m] [LinearOrder m]
    [CommRing R] {M : Matrix m m R} (hM : M.IsUpperTriangular) (hM_unit : IsUnit M) :
    M⁻¹.IsUpperTriangular := by
  let _ : Invertible M := hM_unit.invertible
  exact blockTriangular_inv_of_blockTriangular hM

/-- Conjugating an upper-triangular matrix `T` by an invertible upper-triangular matrix `R` yields
an upper-triangular matrix `R⁻¹ * T * R`. -/
theorem isUpperTriangular_conj_inv {m R : Type*} [Fintype m] [LinearOrder m] [CommRing R]
    {T R_mat : Matrix m m R} (hT : T.IsUpperTriangular) (hR : R_mat.IsUpperTriangular)
    (hR_unit : IsUnit R_mat) :
    (R_mat⁻¹ * T * R_mat).IsUpperTriangular :=
  ((isUpperTriangular_inv_of_isUpperTriangular hR hR_unit).mul hT).mul hR

/-- **Gram–Schmidt upper-triangular re-orthogonalization of Schur functions**: for any invertible
upper-triangular factor `R`, `R⁻¹` and `R⁻¹ * T * R` are upper triangular, and `Z_hat =
schurVectors D Q * R` satisfies the exact Koopman residual equation with upper-triangular factor
`R⁻¹ * T * R`. -/
theorem koopmanOp_schurFunction_reorth_eq [Fintype ι] [Fintype κ] {r : ℕ}
    {D : Matrix.EconomySVD ι κ r 𝕜} {Ψ_x Ψ_y : Matrix ι κ 𝕜} (hD : D.IsEconomySVD Ψ_x)
    {Q T R : Matrix (Fin r) (Fin r) 𝕜} (hQ : Q ∈ Matrix.unitaryGroup (Fin r) 𝕜)
    (hT : T.IsUpperTriangular) (hSchur : edmdRayleighQuotient D Ψ_y = Q * T * Qᴴ)
    (hR : R.IsUpperTriangular) (hR_unit : IsUnit R) (F : α → α) (ψ : κ → α → 𝕜) (pt : α) :
    R⁻¹.IsUpperTriangular ∧
      (R⁻¹ * T * R).IsUpperTriangular ∧
      edmdCompression Ψ_x Ψ_y * (schurVectors D Q * R) =
        (schurVectors D Q * R) * (R⁻¹ * T * R) ∧
      (fun j ↦ koopmanOp F (schurFunction ψ (schurVectors D Q * R) j) pt) =
        schurFunctionVec ψ (schurVectors D Q * R) pt ᵥ* (R⁻¹ * T * R) +
          edmdResidual F ψ Ψ_x Ψ_y pt ᵥ* (schurVectors D Q * R) := by
  have hR_det : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hR_unit
  have hintertwine :
      edmdCompression Ψ_x Ψ_y * (schurVectors D Q * R) =
        (schurVectors D Q * R) * (R⁻¹ * T * R) := by
    calc edmdCompression Ψ_x Ψ_y * (schurVectors D Q * R)
        = (edmdCompression Ψ_x Ψ_y * schurVectors D Q) * R := (Matrix.mul_assoc _ _ _).symm
      _ = schurVectors D Q * T * R := by rw [edmdCompression_mul_schurVectors hD hQ hSchur]
      _ = schurVectors D Q * (R * R⁻¹) * T * R := by
            rw [Matrix.mul_nonsing_inv R hR_det, Matrix.mul_one]
      _ = (schurVectors D Q * R) * (R⁻¹ * T * R) := by simp only [Matrix.mul_assoc]
  refine ⟨isUpperTriangular_inv_of_isUpperTriangular hR hR_unit,
    isUpperTriangular_conj_inv hT hR hR_unit, hintertwine, ?_⟩
  ext j
  have hfn : schurFunction ψ (schurVectors D Q * R) j =
      fun q ↦ ((fun k ↦ ψ k q) ᵥ* (schurVectors D Q * R)) j := rfl
  rw [hfn, Pi.add_apply, koopmanOp_vecMul_eq_edmdCompression_add_residual F ψ Ψ_x Ψ_y
    (schurVectors D Q * R) pt j, hintertwine, ← Matrix.vecMul_vecMul]
  rfl

end RemarkOrthogonalityAndGS

/-! ### 3. Ordered partial Schur form and unitary reordering (Section 4.2) -/

section OrderedPartialSchur

variable {ι κ α 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ]

/-- A unitary Schur factor `T` satisfying `edmdRayleighQuotient D Ψ_y = Q * T * Qᴴ` has the same
characteristic polynomial as `edmdRayleighQuotient D Ψ_y`. -/
theorem charpoly_eq_of_edmdRayleighQuotient_schur {r : ℕ} {D : Matrix.EconomySVD ι κ r 𝕜}
    {Ψ_y : Matrix ι κ 𝕜} {Q T : Matrix (Fin r) (Fin r) 𝕜}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin r) 𝕜)
    (hSchur : edmdRayleighQuotient D Ψ_y = Q * T * Qᴴ) :
    T.charpoly = (edmdRayleighQuotient D Ψ_y).charpoly := by
  have hQQ : Qᴴ * Q = 1 := by
    simpa only [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hQ
  rw [hSchur, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQQ, Matrix.one_mul]

/-- **Existence of unitary Schur reordering over `ℂ`**: for any Schur factorization
`edmdRayleighQuotient D Ψ_y = Q * T * Qᴴ` and any ordering `L : List ℂ` of the eigenvalues of
`edmdRayleighQuotient D Ψ_y`, there exists `Θ ∈ Matrix.unitaryGroup (Fin r) ℂ` such that
`Θᴴ * T * Θ` is upper triangular with diagonal entries `L[i.val]`. -/
theorem exists_reordered_schur_complex {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] {r : ℕ}
    {D : Matrix.EconomySVD ι' κ' r ℂ} {Ψ_y : Matrix ι' κ' ℂ}
    {Q T : Matrix (Fin r) (Fin r) ℂ} (hQ : Q ∈ Matrix.unitaryGroup (Fin r) ℂ)
    (hSchur : edmdRayleighQuotient D Ψ_y = Q * T * Qᴴ) {L : List ℂ}
    (hL : (L : Multiset ℂ) = (edmdRayleighQuotient D Ψ_y).charpoly.roots) :
    ∃ Θ ∈ Matrix.unitaryGroup (Fin r) ℂ,
      (Θᴴ * T * Θ).IsUpperTriangular ∧
      ∀ i : Fin r, (Θᴴ * T * Θ) i i =
        L[i.val]'(i.isLt.trans_eq
          (Matrix.length_eq_of_coe_eq_roots_charpoly
            (IsAlgClosed.splits (edmdRayleighQuotient D Ψ_y).charpoly) hL).symm) := by
  have hL_T : (L : Multiset ℂ) = T.charpoly.roots := by
    rwa [charpoly_eq_of_edmdRayleighQuotient_schur hQ hSchur]
  exact Matrix.exists_mem_unitaryGroup_isUpperTriangular_diag_eq_complex T hL_T

/-- **Predicate-selected Schur reordering**: when `T.charpoly.Splits`, any eigenvalue selection
predicate `P : 𝕜 → Prop` admits a unitary reordering `Θ` placing all eigenvalues satisfying `P`
in the leading diagonal positions of `Θᴴ * T * Θ`. -/
theorem exists_reordered_schur_of_pred {r : ℕ} {T : Matrix (Fin r) (Fin r) 𝕜}
    (hSplits : T.charpoly.Splits) (P : 𝕜 → Prop) :
    ∃ Θ ∈ Matrix.unitaryGroup (Fin r) 𝕜,
      (Θᴴ * T * Θ).IsUpperTriangular ∧
      ∀ i j : Fin r, P ((Θᴴ * T * Θ) j j) → ¬ P ((Θᴴ * T * Θ) i i) → j < i :=
  Matrix.exists_mem_unitaryGroup_isUpperTriangular_of_pred hSplits P

/-- Multiplying `Q` on the right by a unitary reordering `Θ` preserves membership in
`Matrix.unitaryGroup`. -/
theorem mem_unitaryGroup_mul_reordering {r : ℕ} {Q Θ : Matrix (Fin r) (Fin r) 𝕜}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin r) 𝕜) (hΘ : Θ ∈ Matrix.unitaryGroup (Fin r) 𝕜) :
    Q * Θ ∈ Matrix.unitaryGroup (Fin r) 𝕜 :=
  Submonoid.mul_mem _ hQ hΘ

/-- Unitary reordering identity expressing `edmdRayleighQuotient D Ψ_y` via `Q * Θ` and
`Θᴴ * T * Θ`. -/
theorem edmdRayleighQuotient_eq_reordered_schur {r : ℕ} {D : Matrix.EconomySVD ι κ r 𝕜}
    {Ψ_y : Matrix ι κ 𝕜} {Q T Θ : Matrix (Fin r) (Fin r) 𝕜}
    (hΘ : Θ ∈ Matrix.unitaryGroup (Fin r) 𝕜)
    (hSchur : edmdRayleighQuotient D Ψ_y = Q * T * Qᴴ) :
    edmdRayleighQuotient D Ψ_y = (Q * Θ) * (Θᴴ * T * Θ) * (Q * Θ)ᴴ := by
  have hΘΘ : Θ * Θᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hΘ
  rw [hSchur, conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Θ Θᴴ (T * (Θ * (Θᴴ * Qᴴ))), hΘΘ, Matrix.one_mul,
    ← Matrix.mul_assoc Θ Θᴴ Qᴴ, hΘΘ, Matrix.one_mul]

/-- Reordered Schur vectors `Z_tilde = schurVectors D Q * Θ` remain orthonormal:
`(schurVectors D Q * Θ)ᴴ * (schurVectors D Q * Θ) = 1`. -/
theorem conjTranspose_reordered_schurVectors_mul_self {r : ℕ} {D : Matrix.EconomySVD ι κ r 𝕜}
    {Ψ_x : Matrix ι κ 𝕜} (hD : D.IsEconomySVD Ψ_x) {Q Θ : Matrix (Fin r) (Fin r) 𝕜}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin r) 𝕜) (hΘ : Θ ∈ Matrix.unitaryGroup (Fin r) 𝕜) :
    (schurVectors D Q * Θ)ᴴ * (schurVectors D Q * Θ) = 1 := by
  rw [← schurVectors_mul]
  exact conjTranspose_schurVectors_mul_self hD (mem_unitaryGroup_mul_reordering hQ hΘ)

/-- **Reordered partial Schur intertwining**: `edmdCompression Ψ_x Ψ_y * (schurVectors D Q * Θ) =
(schurVectors D Q * Θ) * (Θᴴ * T * Θ)`. -/
theorem edmdCompression_mul_reordered_schurVectors {r : ℕ} {D : Matrix.EconomySVD ι κ r 𝕜}
    {Ψ_x Ψ_y : Matrix ι κ 𝕜} (hD : D.IsEconomySVD Ψ_x) {Q T Θ : Matrix (Fin r) (Fin r) 𝕜}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin r) 𝕜) (hΘ : Θ ∈ Matrix.unitaryGroup (Fin r) 𝕜)
    (hSchur : edmdRayleighQuotient D Ψ_y = Q * T * Qᴴ) :
    edmdCompression Ψ_x Ψ_y * (schurVectors D Q * Θ) =
      (schurVectors D Q * Θ) * (Θᴴ * T * Θ) := by
  rw [← schurVectors_mul]
  exact edmdCompression_mul_schurVectors hD (mem_unitaryGroup_mul_reordering hQ hΘ)
    (edmdRayleighQuotient_eq_reordered_schur hΘ hSchur)

/-- **Reordered Koopman Schur residual equation**: for `Z_tilde = schurVectors D Q * Θ`,
`koopmanOp F (schurFunction ψ Z_tilde ·) pt = schurFunctionVec ψ Z_tilde pt ᵥ* (Θᴴ * T * Θ) +
edmdResidual F ψ Ψ_x Ψ_y pt ᵥ* Z_tilde`. -/
theorem koopmanOp_reordered_schurFunction_eq {r : ℕ} {D : Matrix.EconomySVD ι κ r 𝕜}
    {Ψ_x Ψ_y : Matrix ι κ 𝕜} (hD : D.IsEconomySVD Ψ_x) {Q T Θ : Matrix (Fin r) (Fin r) 𝕜}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin r) 𝕜) (hΘ : Θ ∈ Matrix.unitaryGroup (Fin r) 𝕜)
    (hSchur : edmdRayleighQuotient D Ψ_y = Q * T * Qᴴ)
    (F : α → α) (ψ : κ → α → 𝕜) (pt : α) :
    (fun j ↦ koopmanOp F (schurFunction ψ (schurVectors D Q * Θ) j) pt) =
      schurFunctionVec ψ (schurVectors D Q * Θ) pt ᵥ* (Θᴴ * T * Θ) +
        edmdResidual F ψ Ψ_x Ψ_y pt ᵥ* (schurVectors D Q * Θ) := by
  simp only [← schurVectors_mul]
  exact koopmanOp_schurFunction_eq hD (mem_unitaryGroup_mul_reordering hQ hΘ)
    (edmdRayleighQuotient_eq_reordered_schur hΘ hSchur) F ψ pt

/-- **Leading `ℓ ≤ r` truncation of the reordered partial Schur decomposition**. -/
theorem edmdCompression_mul_reordered_schurVectors_submatrix_castLE {ℓ r : ℕ}
    {D : Matrix.EconomySVD ι κ r 𝕜} {Ψ_x Ψ_y : Matrix ι κ 𝕜} (hD : D.IsEconomySVD Ψ_x)
    {Q T Θ : Matrix (Fin r) (Fin r) 𝕜} (hQ : Q ∈ Matrix.unitaryGroup (Fin r) 𝕜)
    (hΘ : Θ ∈ Matrix.unitaryGroup (Fin r) 𝕜) (hT_tilde : (Θᴴ * T * Θ).IsUpperTriangular)
    (hSchur : edmdRayleighQuotient D Ψ_y = Q * T * Qᴴ) (hℓ : ℓ ≤ r) :
    edmdCompression Ψ_x Ψ_y * (schurVectors D Q * Θ).submatrix id (Fin.castLE hℓ) =
      (schurVectors D Q * Θ).submatrix id (Fin.castLE hℓ) *
        (Θᴴ * T * Θ).submatrix (Fin.castLE hℓ) (Fin.castLE hℓ) := by
  simp only [← schurVectors_mul]
  exact edmdCompression_mul_schurVectors_submatrix_castLE hD
    (mem_unitaryGroup_mul_reordering hQ hΘ) hT_tilde
    (edmdRayleighQuotient_eq_reordered_schur hΘ hSchur) hℓ

/-- **Leading `ℓ ≤ r` operator-level truncation of reordered Koopman Schur functions**. -/
theorem koopmanOp_reordered_schurFunction_submatrix_castLE_eq {ℓ r : ℕ}
    {D : Matrix.EconomySVD ι κ r 𝕜} {Ψ_x Ψ_y : Matrix ι κ 𝕜} (hD : D.IsEconomySVD Ψ_x)
    {Q T Θ : Matrix (Fin r) (Fin r) 𝕜} (hQ : Q ∈ Matrix.unitaryGroup (Fin r) 𝕜)
    (hΘ : Θ ∈ Matrix.unitaryGroup (Fin r) 𝕜) (hT_tilde : (Θᴴ * T * Θ).IsUpperTriangular)
    (hSchur : edmdRayleighQuotient D Ψ_y = Q * T * Qᴴ) (hℓ : ℓ ≤ r)
    (F : α → α) (ψ : κ → α → 𝕜) (pt : α) :
    (fun j : Fin ℓ ↦ koopmanOp F (schurFunction ψ (schurVectors D Q * Θ) (Fin.castLE hℓ j)) pt) =
      (fun j : Fin ℓ ↦ schurFunction ψ (schurVectors D Q * Θ) (Fin.castLE hℓ j) pt) ᵥ*
        (Θᴴ * T * Θ).submatrix (Fin.castLE hℓ) (Fin.castLE hℓ) +
        edmdResidual F ψ Ψ_x Ψ_y pt ᵥ* (schurVectors D Q * Θ).submatrix id (Fin.castLE hℓ) := by
  simp only [← schurVectors_mul]
  exact koopmanOp_schurFunction_submatrix_castLE_eq hD
    (mem_unitaryGroup_mul_reordering hQ hΘ) hT_tilde
    (edmdRayleighQuotient_eq_reordered_schur hΘ hSchur) hℓ F ψ pt

end OrderedPartialSchur

/-! ### 4. Kernel and snapshot evaluation of Schur functions (Section 4.3) -/

section KernelAndSnapshotEval

variable {ι κ α 𝕜 : Type*} [RCLike 𝕜]

/-- Snapshot Schur evaluation matrix $\zeta_x = W \Sigma Q \in \mathrm{Matrix}\,\iota\,
(\mathrm{Fin}\,r)\,\mathbb{k}$ storing the values of the Schur functions tabulated at the training
snapshots in SVD-factored form. -/
def schurSnapshotMatrix {r : ℕ} (D : Matrix.EconomySVD ι κ r 𝕜)
    (Q : Matrix (Fin r) (Fin r) 𝕜) : Matrix ι (Fin r) 𝕜 :=
  D.W * Matrix.diagonal (fun i ↦ (D.σ i : 𝕜)) * Q

theorem schurSnapshotMatrix_def {r : ℕ} (D : Matrix.EconomySVD ι κ r 𝕜)
    (Q : Matrix (Fin r) (Fin r) 𝕜) :
    schurSnapshotMatrix D Q = D.W * Matrix.diagonal (fun i ↦ (D.σ i : 𝕜)) * Q := rfl

@[simp, grind =]
theorem schurSnapshotMatrix_apply {r : ℕ} (D : Matrix.EconomySVD ι κ r 𝕜)
    (Q : Matrix (Fin r) (Fin r) 𝕜) (j : ι) (i : Fin r) :
    schurSnapshotMatrix D Q j i = ∑ k : Fin r, D.W j k * (D.σ k : 𝕜) * Q k i := by
  rw [schurSnapshotMatrix_def, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.mul_diagonal]

/-- **Transposed Schur snapshot evaluation matrix**:
`(schurSnapshotMatrix D Q)ᵀ = Qᵀ * diagonal σ * D.Wᵀ`. -/
theorem transpose_schurSnapshotMatrix {r : ℕ} (D : Matrix.EconomySVD ι κ r 𝕜)
    (Q : Matrix (Fin r) (Fin r) 𝕜) :
    (schurSnapshotMatrix D Q)ᵀ =
      Qᵀ * Matrix.diagonal (fun i ↦ (D.σ i : 𝕜)) * D.Wᵀ := by
  rw [schurSnapshotMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul, diagonal_transpose,
    Matrix.mul_assoc]

/-- The `(j, i)` entry of `psiMatrix ψ pts * schurVectors D Q` evaluates the `i`-th Schur function
at snapshot `pts j`. -/
theorem psiMatrix_mul_schurVectors_apply [Fintype κ] {r : ℕ} (ψ : κ → α → 𝕜) (pts : ι → α)
    (D : Matrix.EconomySVD ι κ r 𝕜) (Q : Matrix (Fin r) (Fin r) 𝕜) (j : ι) (i : Fin r) :
    (psiMatrix ψ pts * schurVectors D Q) j i =
      schurFunction ψ (schurVectors D Q) i (pts j) := by
  simp [Matrix.mul_apply]

variable [Fintype ι] [Fintype κ]

/-- **Kernel-trick evaluation of Schur functions at an arbitrary point**: if `D` is an economy SVD
of `psiMatrix ψ pts`, then `schurFunctionVec ψ (schurVectors D Q) pt` equals
`(fun j ↦ featureKernel ψ pt (pts j)) ᵥ* (D.W * diagonal σ⁻¹ * Q)` without forming vectors of
ambient dictionary dimension `κ`. -/
theorem schurFunctionVec_eq_featureKernel_vecMul {r : ℕ} (ψ : κ → α → 𝕜) (pts : ι → α)
    {D : Matrix.EconomySVD ι κ r 𝕜} (hD : D.IsEconomySVD (psiMatrix ψ pts))
    (Q : Matrix (Fin r) (Fin r) 𝕜) (pt : α) :
    schurFunctionVec ψ (schurVectors D Q) pt =
      (fun j ↦ featureKernel ψ pt (pts j)) ᵥ*
        (D.W * Matrix.diagonal (fun i ↦ ((D.σ i : 𝕜))⁻¹) * Q) := by
  have hZ : schurVectors D Q =
      (psiMatrix ψ pts)ᴴ * (D.W * Matrix.diagonal (fun i ↦ ((D.σ i : 𝕜))⁻¹) * Q) := by
    rw [schurVectors_def, rightFactor_V_eq hD]; simp only [Matrix.mul_assoc]
  have hker : (fun k ↦ ψ k pt) ᵥ* (psiMatrix ψ pts)ᴴ = fun j ↦ featureKernel ψ pt (pts j) := by
    ext j; simp [Matrix.vecMul, dotProduct]
  rw [schurFunctionVec_eq_vecMul, hZ, ← Matrix.vecMul_vecMul, hker]

/-- Coordinatewise version of `schurFunctionVec_eq_featureKernel_vecMul` at mode `i : Fin r`. -/
theorem schurFunction_eq_featureKernel_vecMul {r : ℕ} (ψ : κ → α → 𝕜) (pts : ι → α)
    {D : Matrix.EconomySVD ι κ r 𝕜} (hD : D.IsEconomySVD (psiMatrix ψ pts))
    (Q : Matrix (Fin r) (Fin r) 𝕜) (i : Fin r) (pt : α) :
    schurFunction ψ (schurVectors D Q) i pt =
      ((fun j ↦ featureKernel ψ pt (pts j)) ᵥ*
        (D.W * Matrix.diagonal (fun k ↦ ((D.σ k : 𝕜))⁻¹) * Q)) i :=
  congrFun (schurFunctionVec_eq_featureKernel_vecMul ψ pts hD Q pt) i

/-- If `D` is an economy SVD of `Ψ_x`, then `Ψ_x * schurVectors D Q = schurSnapshotMatrix D Q`. -/
theorem mul_schurVectors_eq_schurSnapshotMatrix {r : ℕ} {D : Matrix.EconomySVD ι κ r 𝕜}
    {Ψ_x : Matrix ι κ 𝕜} (hD : D.IsEconomySVD Ψ_x) (Q : Matrix (Fin r) (Fin r) 𝕜) :
    Ψ_x * schurVectors D Q = schurSnapshotMatrix D Q := by
  rw [schurVectors_def, ← Matrix.mul_assoc, mul_V_mul_eq_W_mul_diagonal hD Q,
    schurSnapshotMatrix_def]

/-- **Snapshot evaluation identity**: if `D` is an economy SVD of `psiMatrix ψ pts`, then
`psiMatrix ψ pts * schurVectors D Q = schurSnapshotMatrix D Q`. -/
theorem psiMatrix_mul_schurVectors_eq_schurSnapshotMatrix {r : ℕ} (ψ : κ → α → 𝕜) (pts : ι → α)
    {D : Matrix.EconomySVD ι κ r 𝕜} (hD : D.IsEconomySVD (psiMatrix ψ pts))
    (Q : Matrix (Fin r) (Fin r) 𝕜) :
    psiMatrix ψ pts * schurVectors D Q = schurSnapshotMatrix D Q :=
  mul_schurVectors_eq_schurSnapshotMatrix hD Q

/-- When `D` is an economy SVD of `psiMatrix ψ pts`, entry `(j, i)` of `schurSnapshotMatrix D Q`
equals `schurFunction ψ (schurVectors D Q) i (pts j)`. -/
theorem schurSnapshotMatrix_apply_eq_schurFunction {r : ℕ} (ψ : κ → α → 𝕜) (pts : ι → α)
    {D : Matrix.EconomySVD ι κ r 𝕜} (hD : D.IsEconomySVD (psiMatrix ψ pts))
    (Q : Matrix (Fin r) (Fin r) 𝕜) (j : ι) (i : Fin r) :
    schurSnapshotMatrix D Q j i = schurFunction ψ (schurVectors D Q) i (pts j) := by
  rw [← psiMatrix_mul_schurVectors_eq_schurSnapshotMatrix ψ pts hD Q,
    psiMatrix_mul_schurVectors_apply]

/-- **Ready-made economy SVD of `schurSnapshotMatrix D Q`**: if `D` is an economy SVD of `Ψ_x` and
`Q ∈ Matrix.unitaryGroup (Fin r) 𝕜`, then `⟨D.W, D.σ, Qᴴ⟩` is an economy SVD of
`schurSnapshotMatrix D Q`. -/
theorem isEconomySVD_schurSnapshotMatrix {r : ℕ} {D : Matrix.EconomySVD ι κ r 𝕜}
    {Ψ_x : Matrix ι κ 𝕜} (hD : D.IsEconomySVD Ψ_x) {Q : Matrix (Fin r) (Fin r) 𝕜}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin r) 𝕜) :
    (⟨D.W, D.σ, Qᴴ⟩ : Matrix.EconomySVD ι (Fin r) r 𝕜).IsEconomySVD
      (schurSnapshotMatrix D Q) := by
  rcases (EconomySVD.isEconomySVD_iff D Ψ_x).mp hD with ⟨hW, _, hσ, _⟩
  rw [EconomySVD.isEconomySVD_iff]
  refine ⟨hW, ?_, hσ, ?_⟩
  · rw [conjTranspose_conjTranspose]
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hQ
  · rw [EconomySVD.eval_def, conjTranspose_conjTranspose, schurSnapshotMatrix_def]

end KernelAndSnapshotEval

/-! ### 5. Observable and snapshot representation & Algorithm 4.1 (Section 4.4) -/

section ObservableAndSnapshotRepresentation

variable {ι κ ν μ α 𝕜 : Type*} [RCLike 𝕜] [Fintype ι]

private lemma conjTranspose_transpose_eq_map_star' {m n R : Type*} [Star R] (M : Matrix m n R) :
    Mᴴᵀ = M.map star := rfl

private lemma map_star_mul_eq {m n p R : Type*} [CommSemiring R] [StarRing R] [Fintype n]
    (A : Matrix m n R) (B : Matrix n p R) :
    (A * B).map star = A.map star * B.map star := by
  ext i j; simp [Matrix.map_apply, Matrix.mul_apply, star_sum, star_mul']

/-- Least-squares observable representation matrix $\Xi = \zeta_x^\dagger G \in \mathrm{Matrix}\,
(\mathrm{Fin}\,r)\,\mu\,\mathbb{k}$ expressing tabulated observables $G$ in the Schur basis
$\zeta_x$. -/
noncomputable def schurObservableMatrix {r : ℕ} (D : Matrix.EconomySVD ι κ r 𝕜)
    (Q : Matrix (Fin r) (Fin r) 𝕜) (G : Matrix ι μ 𝕜) : Matrix (Fin r) μ 𝕜 :=
  (schurSnapshotMatrix D Q).pinv * G

theorem schurObservableMatrix_def {r : ℕ} (D : Matrix.EconomySVD ι κ r 𝕜)
    (Q : Matrix (Fin r) (Fin r) 𝕜) (G : Matrix ι μ 𝕜) :
    schurObservableMatrix D Q G = (schurSnapshotMatrix D Q).pinv * G := rfl

@[simp, grind =]
theorem schurObservableMatrix_zero {r : ℕ} (D : Matrix.EconomySVD ι κ r 𝕜)
    (Q : Matrix (Fin r) (Fin r) 𝕜) :
    schurObservableMatrix D Q (0 : Matrix ι μ 𝕜) = 0 := by
  rw [schurObservableMatrix_def, Matrix.mul_zero]

/-- **Column-wise Euclidean least-squares optimality of `schurObservableMatrix`**: for each
observable index `i : μ`, column `i` of `schurObservableMatrix D Q G` minimizes
`‖G_{:, i} - ζ_x h‖₂`. -/
theorem isLeastSquaresSol_schurObservableMatrix_col {r : ℕ} (D : Matrix.EconomySVD ι κ r 𝕜)
    (Q : Matrix (Fin r) (Fin r) 𝕜) (G : Matrix ι μ 𝕜) (i : μ) :
    (schurSnapshotMatrix D Q).IsLeastSquaresSol (WithLp.toLp 2 (G.col i))
      (WithLp.toLp 2 ((schurObservableMatrix D Q G).col i)) :=
  isLeastSquaresSol_pinv_mul_col (schurSnapshotMatrix D Q) G i

variable [Fintype κ]

/-- When `D` is an economy SVD of `Ψ_x` and `Q` is unitary, each column of
`schurObservableMatrix D Q G` is the **unique** Euclidean least-squares minimizer of
`‖G_{:, i} - ζ_x h‖₂`. -/
theorem existsUnique_isLeastSquaresSol_schurObservableMatrix_col {r : ℕ}
    {D : Matrix.EconomySVD ι κ r 𝕜} {Ψ_x : Matrix ι κ 𝕜} (hD : D.IsEconomySVD Ψ_x)
    {Q : Matrix (Fin r) (Fin r) 𝕜} (hQ : Q ∈ Matrix.unitaryGroup (Fin r) 𝕜)
    (G : Matrix ι μ 𝕜) (i : μ) :
    ∃! h : EuclideanSpace 𝕜 (Fin r),
      (schurSnapshotMatrix D Q).IsLeastSquaresSol (WithLp.toLp 2 (G.col i)) h := by
  have hQ_unit : IsUnit Q := Unitary.isUnit_coe (U := (⟨Q, hQ⟩ : Matrix.unitaryGroup (Fin r) 𝕜))
  simpa only [schurSnapshotMatrix_def] using
    existsUnique_isLeastSquaresSol_phi_of_isUnit hD hQ_unit G i

/-- **Factored Moore–Penrose pseudoinverse of `schurSnapshotMatrix`**: if `D` is an economy SVD of
`Ψ_x` and `Q` is unitary, then `(schurSnapshotMatrix D Q).pinv = Qᴴ * diagonal σ⁻¹ * D.Wᴴ`. -/
theorem pinv_schurSnapshotMatrix {r : ℕ} {D : Matrix.EconomySVD ι κ r 𝕜}
    {Ψ_x : Matrix ι κ 𝕜} (hD : D.IsEconomySVD Ψ_x) {Q : Matrix (Fin r) (Fin r) 𝕜}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin r) 𝕜) :
    (schurSnapshotMatrix D Q).pinv =
      Qᴴ * Matrix.diagonal (fun i ↦ ((D.σ i : 𝕜))⁻¹) * D.Wᴴ := by
  rcases (EconomySVD.isEconomySVD_iff D Ψ_x).mp hD with ⟨hW, _, hσ, _⟩
  rw [schurSnapshotMatrix_def]
  exact Matrix.pinv_mul_diagonal_mul_of_mem_unitaryGroup hW hσ hQ

/-- **SVD-factored closed form for `schurObservableMatrix`**:
`schurObservableMatrix D Q G = Qᴴ * diagonal σ⁻¹ * D.Wᴴ * G`. -/
theorem schurObservableMatrix_eq {r : ℕ} {D : Matrix.EconomySVD ι κ r 𝕜}
    {Ψ_x : Matrix ι κ 𝕜} (hD : D.IsEconomySVD Ψ_x) {Q : Matrix (Fin r) (Fin r) 𝕜}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin r) 𝕜) (G : Matrix ι μ 𝕜) :
    schurObservableMatrix D Q G =
      Qᴴ * Matrix.diagonal (fun i ↦ ((D.σ i : 𝕜))⁻¹) * D.Wᴴ * G := by
  rw [schurObservableMatrix_def, pinv_schurSnapshotMatrix hD hQ]

/-- **Full-state coordinate observable matrix**: for full-state observables `G = Xᵀ`,
`(schurSnapshotMatrix D Q).pinv * Xᵀ = Qᴴ * diagonal σ⁻¹ * D.Wᴴ * Xᵀ`. -/
theorem pinv_schurSnapshotMatrix_mul_transpose {r : ℕ} {D : Matrix.EconomySVD ι κ r 𝕜}
    {Ψ_x : Matrix ι κ 𝕜} (hD : D.IsEconomySVD Ψ_x) {Q : Matrix (Fin r) (Fin r) 𝕜}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin r) 𝕜) (X : Matrix ν ι 𝕜) :
    (schurSnapshotMatrix D Q).pinv * Xᵀ =
      Qᴴ * Matrix.diagonal (fun i ↦ ((D.σ i : 𝕜))⁻¹) * D.Wᴴ * Xᵀ := by
  rw [pinv_schurSnapshotMatrix hD hQ]

/-- **Transposed Schur mode matrix formula**:
`((schurSnapshotMatrix D Q).pinv * Xᵀ)ᵀ = X * D.W.map star * diagonal σ⁻¹ * Q.map star`. -/
theorem transpose_pinv_schurSnapshotMatrix_mul_transpose {r : ℕ} {D : Matrix.EconomySVD ι κ r 𝕜}
    {Ψ_x : Matrix ι κ 𝕜} (hD : D.IsEconomySVD Ψ_x) {Q : Matrix (Fin r) (Fin r) 𝕜}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin r) 𝕜) (X : Matrix ν ι 𝕜) :
    ((schurSnapshotMatrix D Q).pinv * Xᵀ)ᵀ =
      X * D.W.map star * Matrix.diagonal (fun i ↦ ((D.σ i : 𝕜))⁻¹) * Q.map star := by
  rw [pinv_schurSnapshotMatrix_mul_transpose hD hQ X]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, diagonal_transpose,
    conjTranspose_transpose_eq_map_star', Matrix.mul_assoc]

/-- **Full-state Schur snapshot reconstruction product**:
`((schurSnapshotMatrix D Q).pinv * Xᵀ)ᵀ * (schurSnapshotMatrix D Q)ᵀ = X * D.W.map star * D.Wᵀ`. -/
theorem transpose_pinv_schurSnapshotMatrix_mul_transpose_schurSnapshotMatrix {r : ℕ}
    {D : Matrix.EconomySVD ι κ r 𝕜} {Ψ_x : Matrix ι κ 𝕜} (hD : D.IsEconomySVD Ψ_x)
    {Q : Matrix (Fin r) (Fin r) 𝕜} (hQ : Q ∈ Matrix.unitaryGroup (Fin r) 𝕜) (X : Matrix ν ι 𝕜) :
    ((schurSnapshotMatrix D Q).pinv * Xᵀ)ᵀ * (schurSnapshotMatrix D Q)ᵀ =
      X * D.W.map star * D.Wᵀ := by
  have hQ_orth : Q.map star * Qᵀ = 1 := by
    have htr := congrArg Matrix.transpose
      (by simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hQ : Q * Qᴴ = 1)
    simpa only [Matrix.transpose_mul, Matrix.transpose_one, conjTranspose_transpose_eq_map_star']
      using htr
  have hσ_pos := ((EconomySVD.isEconomySVD_iff D Ψ_x).mp hD).2.2.1
  have hdiag :
      Matrix.diagonal (fun i ↦ ((D.σ i : 𝕜))⁻¹) * Matrix.diagonal (fun i ↦ (D.σ i : 𝕜)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i
    exact inv_mul_cancel₀ (RCLike.ofReal_ne_zero.mpr (hσ_pos i).ne')
  rw [transpose_pinv_schurSnapshotMatrix_mul_transpose hD hQ X, transpose_schurSnapshotMatrix]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Q.map star) Qᵀ, hQ_orth, Matrix.one_mul,
    ← Matrix.mul_assoc (Matrix.diagonal _), hdiag, Matrix.one_mul]

/-- **Columnwise Schur mode expansion at snapshot `pts i`**: the `i`-th column of
`((schurSnapshotMatrix D Q).pinv * Xᵀ)ᵀ * (schurSnapshotMatrix D Q)ᵀ` equals
`∑ j : Fin r, schurFunction ψ (schurVectors D Q) j (pts i) • η_j` where `η_j` is the `j`-th column
of `((schurSnapshotMatrix D Q).pinv * Xᵀ)ᵀ`. -/
theorem snapshot_approx_col_sum_eq {r : ℕ} (ψ : κ → α → 𝕜) (pts : ι → α)
    {D : Matrix.EconomySVD ι κ r 𝕜} (hD : D.IsEconomySVD (psiMatrix ψ pts))
    (Q : Matrix (Fin r) (Fin r) 𝕜) (X : Matrix ν ι 𝕜) (i : ι) :
    let Ξ := (schurSnapshotMatrix D Q).pinv * Xᵀ
    (Ξᵀ * (schurSnapshotMatrix D Q)ᵀ).col i =
      ∑ j : Fin r, schurFunction ψ (schurVectors D Q) j (pts i) • (Ξᵀ).col j := by
  intro Ξ; rw [modal_col_sum_eq Ξ (schurSnapshotMatrix D Q) i]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [schurSnapshotMatrix_apply_eq_schurFunction ψ pts hD Q i j]

/-- Scalar entry `(k, i)` form of `snapshot_approx_col_sum_eq`. -/
theorem snapshot_approx_apply_eq {r : ℕ} (ψ : κ → α → 𝕜) (pts : ι → α)
    {D : Matrix.EconomySVD ι κ r 𝕜} (hD : D.IsEconomySVD (psiMatrix ψ pts))
    (Q : Matrix (Fin r) (Fin r) 𝕜) (X : Matrix ν ι 𝕜) (k : ν) (i : ι) :
    let Ξ := (schurSnapshotMatrix D Q).pinv * Xᵀ
    (Ξᵀ * (schurSnapshotMatrix D Q)ᵀ) k i =
      ∑ j : Fin r, Ξᵀ k j * schurFunction ψ (schurVectors D Q) j (pts i) := by
  have hcol := congrFun (snapshot_approx_col_sum_eq ψ pts hD Q X i) k
  simpa only [Matrix.col_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hcol

/-- **Canonical-dictionary DMD Schur mode simplification**: when `D` is an economy SVD of `Xᵀ` and
`Q` is unitary, the transposed Schur mode matrix `((schurSnapshotMatrix D Q).pinv * Xᵀ)ᵀ` simplifies
to `(schurVectors D Q).map star` (`\overline{Z}`). -/
theorem transpose_pinv_schurSnapshotMatrix_mul_transpose_eq_map_star {r : ℕ}
    {D : Matrix.EconomySVD ι κ r 𝕜} {X : Matrix κ ι 𝕜} (hD : D.IsEconomySVD Xᵀ)
    {Q : Matrix (Fin r) (Fin r) 𝕜} (hQ : Q ∈ Matrix.unitaryGroup (Fin r) 𝕜) :
    ((schurSnapshotMatrix D Q).pinv * Xᵀ)ᵀ = (schurVectors D Q).map star := by
  rcases (EconomySVD.isEconomySVD_iff D Xᵀ).mp hD with ⟨hW, _, hσ, _⟩
  have hWW : D.Wᵀ * D.W.map star = 1 := by
    have htr := congrArg Matrix.transpose hW
    simpa only [Matrix.transpose_mul, Matrix.transpose_one, conjTranspose_transpose_eq_map_star']
      using htr
  have hdiag :
      Matrix.diagonal (fun i ↦ (D.σ i : 𝕜)) * Matrix.diagonal (fun i ↦ ((D.σ i : 𝕜))⁻¹) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i
    exact mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr (hσ i).ne')
  rw [transpose_pinv_schurSnapshotMatrix_mul_transpose hD hQ X]
  conv_lhs => rw [eq_map_star_mul_diagonal_mul_transpose_of_isEconomySVD_transpose hD]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc D.Wᵀ (D.W.map star), hWW, Matrix.one_mul,
    ← Matrix.mul_assoc (Matrix.diagonal _), hdiag, Matrix.one_mul, ← map_star_mul_eq,
    schurVectors_def]

/-- **Orthonormality of the canonical DMD Schur mode matrix `\overline{Z}`**:
`((schurVectors D Q).map star)ᴴ * (schurVectors D Q).map star = 1`. -/
theorem conjTranspose_map_star_schurVectors_mul_self {r : ℕ} {D : Matrix.EconomySVD ι κ r 𝕜}
    {Ψ_x : Matrix ι κ 𝕜} (hD : D.IsEconomySVD Ψ_x) {Q : Matrix (Fin r) (Fin r) 𝕜}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin r) 𝕜) :
    ((schurVectors D Q).map star)ᴴ * (schurVectors D Q).map star = 1 := by
  have htr : ((schurVectors D Q).map star)ᴴ * (schurVectors D Q).map star =
      ((schurVectors D Q)ᴴ * schurVectors D Q)ᵀ := by
    ext i j; simp [Matrix.mul_apply, mul_comm]
  rw [htr, conjTranspose_schurVectors_mul_self hD hQ, Matrix.transpose_one]

/-- **Canonical-dictionary DMD snapshot Schur evaluation**: when `D` is an economy SVD of `Xᵀ`,
`(schurSnapshotMatrix D Q)ᵀ = (schurVectors D Q)ᵀ * X` (`ζ_xᵀ = Zᵀ X`). -/
theorem dmd_transpose_schurSnapshotMatrix_eq {r : ℕ}
    {D : Matrix.EconomySVD ι κ r 𝕜} {X : Matrix κ ι 𝕜} (hD : D.IsEconomySVD Xᵀ)
    (Q : Matrix (Fin r) (Fin r) 𝕜) :
    (schurSnapshotMatrix D Q)ᵀ = (schurVectors D Q)ᵀ * X := by
  have h := congrArg Matrix.transpose (mul_schurVectors_eq_schurSnapshotMatrix hD Q)
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using h.symm

/-- **Exact DMD snapshot reconstruction via Schur functions**: when `D` is an economy SVD of `Xᵀ`
and `Q` is unitary, `((schurSnapshotMatrix D Q).pinv * Xᵀ)ᵀ * (schurSnapshotMatrix D Q)ᵀ = X` (and
equivalently `(schurVectors D Q).map star * (schurSnapshotMatrix D Q)ᵀ = X`). -/
theorem dmd_schurSnapshotMatrix_reconstruction_eq {r : ℕ}
    {D : Matrix.EconomySVD ι κ r 𝕜} {X : Matrix κ ι 𝕜} (hD : D.IsEconomySVD Xᵀ)
    {Q : Matrix (Fin r) (Fin r) 𝕜} (hQ : Q ∈ Matrix.unitaryGroup (Fin r) 𝕜) :
    ((schurSnapshotMatrix D Q).pinv * Xᵀ)ᵀ * (schurSnapshotMatrix D Q)ᵀ = X ∧
      (schurVectors D Q).map star * (schurSnapshotMatrix D Q)ᵀ = X := by
  have h2 : (schurVectors D Q).map star * (schurSnapshotMatrix D Q)ᵀ = X := by
    rcases (EconomySVD.isEconomySVD_iff D Xᵀ).mp hD with ⟨_, hV, _, _⟩
    have hVV : D.Vᵀ * D.V.map star = 1 := by
      have htr := congrArg Matrix.transpose hV
      simpa only [Matrix.transpose_mul, Matrix.transpose_one, conjTranspose_transpose_eq_map_star']
        using htr
    have hQQ : Q.map star * Qᵀ = 1 := by
      have htr := congrArg Matrix.transpose
        (by simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hQ : Q * Qᴴ = 1)
      simpa only [Matrix.transpose_mul, Matrix.transpose_one, conjTranspose_transpose_eq_map_star']
        using htr
    rw [dmd_transpose_schurSnapshotMatrix_eq hD Q, schurVectors_def, map_star_mul_eq,
      Matrix.transpose_mul]
    conv_lhs =>
      arg 2
      rw [eq_map_star_mul_diagonal_mul_transpose_of_isEconomySVD_transpose hD]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Q.map star) Qᵀ, hQQ, Matrix.one_mul,
      ← Matrix.mul_assoc D.Vᵀ (D.V.map star), hVV, Matrix.one_mul, ← Matrix.mul_assoc,
      ← eq_map_star_mul_diagonal_mul_transpose_of_isEconomySVD_transpose hD]
  exact ⟨by rw [transpose_pinv_schurSnapshotMatrix_mul_transpose_eq_map_star hD hQ, h2], h2⟩

end ObservableAndSnapshotRepresentation

section KoopmanSchurAlgorithm

/-- Output triple `(T, Z, zetaTranspose)` of the canonical-dictionary Koopman–Schur Subspace Modal
Decomposition (`koopmanSchurSSMD`), storing the `r × r` upper-triangular Schur factor `T`, the
`n × r` orthonormal Schur vectors `Z = V Q`, and the `r × m` tabulated Schur function matrix
`zetaTranspose = Qᵀ Σ Wᵀ`. -/
@[ext]
structure KoopmanSchurDMD (n m : Type*) (r : ℕ) (𝕜 : Type*) where
  /-- Upper-triangular reduced Schur factor $T \in \mathrm{Matrix}\,(\mathrm{Fin}\,r)\,
  (\mathrm{Fin}\,r)\,\mathbb{k}$. -/
  T : Matrix (Fin r) (Fin r) 𝕜
  /-- Orthonormal Schur vector matrix $Z = V Q \in \mathrm{Matrix}\,n\,(\mathrm{Fin}\,r)\,
  \mathbb{k}$. -/
  Z : Matrix n (Fin r) 𝕜
  /-- Tabulated Schur function snapshot matrix $\zeta_x^T = Q^T \Sigma W^T \in
  \mathrm{Matrix}\,(\mathrm{Fin}\,r)\,m\,\mathbb{k}$. -/
  zetaTranspose : Matrix (Fin r) m 𝕜

/-- Explicit assembly of `KoopmanSchurDMD` from a given economy SVD `D` of `Xᵀ`, unitary Schur
factor `Q`, and upper-triangular Schur matrix `T`. -/
def koopmanSchurFromSVD {n m 𝕜 : Type*} {r : ℕ} [RCLike 𝕜]
    (D : Matrix.EconomySVD m n r 𝕜) (Q T : Matrix (Fin r) (Fin r) 𝕜) :
    KoopmanSchurDMD n m r 𝕜 where
  T := T
  Z := schurVectors D Q
  zetaTranspose := Qᵀ * Matrix.diagonal (fun i ↦ (D.σ i : 𝕜)) * D.Wᵀ

@[simp, grind =]
theorem koopmanSchurFromSVD_T {n m 𝕜 : Type*} {r : ℕ} [RCLike 𝕜]
    (D : Matrix.EconomySVD m n r 𝕜) (Q T : Matrix (Fin r) (Fin r) 𝕜) :
    (koopmanSchurFromSVD D Q T).T = T := rfl

@[simp, grind =]
theorem koopmanSchurFromSVD_Z {n m 𝕜 : Type*} {r : ℕ} [RCLike 𝕜]
    (D : Matrix.EconomySVD m n r 𝕜) (Q T : Matrix (Fin r) (Fin r) 𝕜) :
    (koopmanSchurFromSVD D Q T).Z = schurVectors D Q := rfl

@[simp, grind =]
theorem koopmanSchurFromSVD_zetaTranspose {n m 𝕜 : Type*} {r : ℕ} [RCLike 𝕜]
    (D : Matrix.EconomySVD m n r 𝕜) (Q T : Matrix (Fin r) (Fin r) 𝕜) :
    (koopmanSchurFromSVD D Q T).zetaTranspose =
      Qᵀ * Matrix.diagonal (fun i ↦ (D.σ i : 𝕜)) * D.Wᵀ := rfl

/-- End-to-end properties of `koopmanSchurFromSVD D Q T` for any economy SVD `D` of `Xᵀ` and any
unitary Schur factorization `diagonal σ⁻¹ * D.Wᴴ * (Yᵀ * D.V) = Q * T * Qᴴ`. -/
theorem koopmanSchurFromSVD_spec {n m 𝕜 : Type*} {r : ℕ} [RCLike 𝕜] [Fintype m] [Fintype n]
    {X : Matrix n m 𝕜} (Y : Matrix n m 𝕜) {D : Matrix.EconomySVD m n r 𝕜}
    (hD : D.IsEconomySVD Xᵀ) {Q T : Matrix (Fin r) (Fin r) 𝕜}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin r) 𝕜) (hT : T.IsUpperTriangular)
    (hSchur : Matrix.diagonal (fun i ↦ ((D.σ i : 𝕜))⁻¹) * D.Wᴴ * (Yᵀ * D.V) = Q * T * Qᴴ) :
    let out := koopmanSchurFromSVD D Q T
    out.Zᴴ * out.Z = 1 ∧
      out.T.IsUpperTriangular ∧
      (Xᵀ.pinv * Yᵀ) * out.Z = out.Z * out.T ∧
      out.Z.map star * out.zetaTranspose = X ∧
      out.zetaTranspose = out.Zᵀ * X := by
  intro out
  have hRQ : edmdRayleighQuotient D Yᵀ = Q * T * Qᴴ := by
    rw [edmdRayleighQuotient_eq_inv_sigma_mul hD Yᵀ, Matrix.mul_assoc _ Yᵀ D.V, hSchur]
  have hzeta : out.zetaTranspose = (schurSnapshotMatrix D Q)ᵀ :=
    (transpose_schurSnapshotMatrix D Q).symm
  refine ⟨conjTranspose_schurVectors_mul_self hD hQ, hT, ?_, ?_, ?_⟩
  · rw [← edmdCompression_def]; exact edmdCompression_mul_schurVectors hD hQ hRQ
  · rw [hzeta]; exact (dmd_schurSnapshotMatrix_reconstruction_eq hD hQ).2
  · rw [hzeta]; exact dmd_transpose_schurSnapshotMatrix_eq hD Q

/-- **Canonical-dictionary Koopman–Schur Subspace Modal Decomposition (`koopmanSchurSSMD`)**:
given complex snapshot matrices `X, Y : Matrix (Fin n) (Fin m) ℂ`, computes
1. an economy SVD `Xᵀ = W Σ Vᴴ` of inner rank `r = Xᵀ.rank`,
2. the reduced Rayleigh quotient `U_hat = Σ⁻¹ Wᴴ (Yᵀ V)`,
3. a unitary Schur decomposition `U_hat = Q T Qᴴ` with `T` upper triangular,
4. the orthonormal Schur vectors `Z = V Q`, and
5. the tabulated Schur function snapshot matrix `ζ_xᵀ = Qᵀ Σ Wᵀ`. -/
noncomputable def koopmanSchurSSMD {n m : ℕ} (X Y : Matrix (Fin n) (Fin m) ℂ) :
    KoopmanSchurDMD (Fin n) (Fin m) Xᵀ.rank ℂ :=
  let D := (Matrix.exists_isEconomySVD Xᵀ).choose
  let U_hat := Matrix.diagonal (fun i ↦ ((D.σ i : ℂ))⁻¹) * D.Wᴴ * (Yᵀ * D.V)
  let Q := (Matrix.exists_mem_unitaryGroup_isUpperTriangular U_hat).choose
  let T := Qᴴ * U_hat * Q
  koopmanSchurFromSVD D Q T

/-- **Unconditional end-to-end correctness of `koopmanSchurSSMD`**: for every pair of complex
snapshot matrices `X, Y : Matrix (Fin n) (Fin m) ℂ`, the output `(T, Z, ζ_xᵀ) =
koopmanSchurSSMD X Y` satisfies `Zᴴ * Z = 1`, `T.IsUpperTriangular`, `(Xᵀ.pinv * Yᵀ) * Z = Z * T`,
`Z.map star * ζ_xᵀ = X`, and `ζ_xᵀ = Zᵀ * X`. -/
theorem koopmanSchurSSMD_spec {n m : ℕ} (X Y : Matrix (Fin n) (Fin m) ℂ) :
    let out := koopmanSchurSSMD X Y
    out.Zᴴ * out.Z = 1 ∧
      out.T.IsUpperTriangular ∧
      (Xᵀ.pinv * Yᵀ) * out.Z = out.Z * out.T ∧
      out.Z.map star * out.zetaTranspose = X ∧
      out.zetaTranspose = out.Zᵀ * X := by
  dsimp only [koopmanSchurSSMD]
  set D := (Matrix.exists_isEconomySVD Xᵀ).choose
  have hD : D.IsEconomySVD Xᵀ := (Matrix.exists_isEconomySVD Xᵀ).choose_spec
  set U_hat := Matrix.diagonal (fun i ↦ ((D.σ i : ℂ))⁻¹) * D.Wᴴ * (Yᵀ * D.V)
  set Q := (Matrix.exists_mem_unitaryGroup_isUpperTriangular U_hat).choose
  rcases (Matrix.exists_mem_unitaryGroup_isUpperTriangular U_hat).choose_spec with ⟨hQ, hT⟩
  have hQQ : Q * Qᴴ = 1 := by simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hQ
  have hSchur : U_hat = Q * (Qᴴ * U_hat * Q) * Qᴴ := by
    calc U_hat = (Q * Qᴴ) * U_hat * (Q * Qᴴ) := by rw [hQQ, Matrix.one_mul, Matrix.mul_one]
      _ = Q * (Qᴴ * U_hat * Q) * Qᴴ := by simp only [Matrix.mul_assoc]
  exact koopmanSchurFromSVD_spec Y hD hQ hT hSchur

end KoopmanSchurAlgorithm

/-! ### 6. Non-degenerate defective `Fin 2` Koopman–Schur witness -/

section DefectiveKoopmanSchurWitness

/-- **Non-degenerate defective `Fin 2` Koopman–Schur pipeline witness**: on the defective shear
system $F(x_0, x_1) = (x_0 + x_1, x_1)$ over $\mathbb{C}$ with snapshots $x^{(0)} = (2, 0)$ and
$x^{(1)} = (0, 1)$, the EDMD Rayleigh quotient has a nontrivial Jordan block, so **every**
candidate eigenvector matrix `S` is singular (`S.det = 0`, `¬ IsUnit S`, breaking eigenvector-based
DMD modal inversion), whereas the Koopman–Schur decomposition yields orthonormal Schur vectors `Z`,
upper-triangular `T`, exact `edmdCompression Ψ_x Ψ_y * Z = Z * T`, and exact zero-error snapshot
reconstruction `Z.map star * ζ_xᵀ = X`. -/
theorem defective_jordan_koopman_schur_fin_two_witness :
    let F : (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun v ↦ ![v 0 + v 1, v 1]
    let x : Fin 2 → Fin 2 → ℂ := ![![2, 0], ![0, 1]]
    let Ψ_x : Matrix (Fin 2) (Fin 2) ℂ := psiMatrix coordBasis x
    let Ψ_y : Matrix (Fin 2) (Fin 2) ℂ := psiMatrix coordBasis (F ∘ x)
    let X : Matrix (Fin 2) (Fin 2) ℂ := snapshotColMatrix x
    let Y : Matrix (Fin 2) (Fin 2) ℂ := snapshotColMatrix (F ∘ x)
    let D : Matrix.EconomySVD (Fin 2) (Fin 2) 2 ℂ := ⟨1, ![2, 1], 1⟩
    let Q : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]
    let T : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![0, 1]]
    let out := koopmanSchurSSMD X Y
    D.IsEconomySVD Xᵀ ∧
      Q ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      T.IsUpperTriangular ∧
      edmdRayleighQuotient D Ψ_y = Q * T * Qᴴ ∧
      (∀ (S : Matrix (Fin 2) (Fin 2) ℂ) (μ : Fin 2 → ℂ),
        (∀ j : Fin 2, edmdRayleighQuotient D Ψ_y *ᵥ (fun i ↦ S i j) = μ j • (fun i ↦ S i j)) →
          S.rank ≤ 1 ∧ S.det = 0 ∧ ¬ IsUnit S) ∧
      (schurVectors D Q)ᴴ * schurVectors D Q = 1 ∧
      edmdCompression Ψ_x Ψ_y * schurVectors D Q = schurVectors D Q * T ∧
      (schurVectors D Q).map star * (schurSnapshotMatrix D Q)ᵀ = X ∧
      (out.Zᴴ * out.Z = 1 ∧ out.T.IsUpperTriangular ∧ out.Z.map star * out.zetaTranspose = X) := by
  intro F x Ψ_x Ψ_y X Y D Q T out
  have hΨx_diag : Ψ_x = Matrix.diagonal ![(2 : ℂ), 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ψ_x, x]
  have hXT_eq : Xᵀ = Ψ_x := rfl
  have hSVD : D.IsEconomySVD Ψ_x := by
    refine ⟨by simp [D], by simp [D], fun i ↦ by fin_cases i <;> norm_num [D], ?_⟩
    rw [hΨx_diag, EconomySVD.eval_def]; ext i j; fin_cases i <;> fin_cases j <;> simp [D]
  have hQ_unit : Q ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff']
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_two]
  have hT_tri : T.IsUpperTriangular := by
    intro i j hji; fin_cases i <;> fin_cases j <;> simp_all [T]
  have hpinv : Ψ_x.pinv = Matrix.diagonal ![(2 : ℂ)⁻¹, 1] := by
    rw [hSVD.pinv_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [D]
  have hRQ_val : edmdRayleighQuotient D Ψ_y = Matrix.of ![![(1 : ℂ), 0], ![1, 1]] := by
    rw [edmdRayleighQuotient_eq_of_isEconomySVD hSVD, edmdCompression_def, hpinv]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [D, Ψ_y, F, x, Matrix.diagonal_mul, Matrix.mul_one, Matrix.one_mul]
  have hSchur : edmdRayleighQuotient D Ψ_y = Q * T * Qᴴ := by
    rw [hRQ_val]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, T, Matrix.mul_apply, Fin.sum_univ_two]
  have hSing : ∀ (S : Matrix (Fin 2) (Fin 2) ℂ) (μ : Fin 2 → ℂ),
      (∀ j : Fin 2, edmdRayleighQuotient D Ψ_y *ᵥ (fun i ↦ S i j) = μ j • (fun i ↦ S i j)) →
        S.rank ≤ 1 ∧ S.det = 0 ∧ ¬ IsUnit S := by
    intro S μ hS
    have hRQ_sub : (superdiagShift (𝕜 := ℂ) 2)ᴴ = edmdRayleighQuotient D Ψ_y - 1 := by
      rw [hRQ_val]; ext a b; fin_cases a <;> fin_cases b <;> simp
    have hshift : ∀ j : Fin 2,
        (superdiagShift (𝕜 := ℂ) 2)ᴴ *ᵥ (fun i ↦ S i j) = (μ j - 1) • (fun i ↦ S i j) := fun j ↦ by
      rw [hRQ_sub, Matrix.sub_mulVec, hS j, Matrix.one_mulVec, sub_smul, one_smul]
    exact conjTranspose_superdiagShift_eigenvector_matrix_singular (by decide) S
      (fun j ↦ μ j - 1) hshift
  refine ⟨hXT_eq.symm ▸ hSVD, hQ_unit, hT_tri, hSchur, hSing,
    conjTranspose_schurVectors_mul_self hSVD hQ_unit,
    edmdCompression_mul_schurVectors hSVD hQ_unit hSchur,
    (dmd_schurSnapshotMatrix_reconstruction_eq (hXT_eq.symm ▸ hSVD) hQ_unit).2, ?_⟩
  rcases koopmanSchurSSMD_spec X Y with ⟨h1, h2, _, h4, _⟩
  exact ⟨h1, h2, h4⟩

end DefectiveKoopmanSchurWitness

end Papers.arxiv_2312_15837
end
