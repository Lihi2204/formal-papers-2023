module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangshuo Liao, Junhyung Lyle Kim, Cruz
   Barnum, Anastasios Kyrillidis, "On the Error-Propagation of Inexact Hotelling's Deflation for
   Principal Component Analysis", arXiv:2310.04283 (v2), https://arxiv.org/abs/2310.04283.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04283.Setup

/-!
# Sub-routine Agnostic Error Propagation for Hotelling's Deflation

This module formalizes the sub-routine agnostic error-propagation analysis for inexact Hotelling's
deflation in Principal Component Analysis (Section 3 and Appendix A of arXiv:2310.04283v2) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_04283.empiricalTopEigenvalue`,
  `Papers.arxiv_2310_04283.empiricalTopEigenvector`, and
  `Papers.arxiv_2310_04283.empiricalPcaError`: the top eigenvalue `λ_k` of the `k`-th empirical
  deflation matrix `Σ_k`, its sign-aligned unit top eigenvector `u_k` satisfying `⟪u_k, u_k*⟫ ≥ 0`,
  and the numerical PCA sub-routine error vector `δ_k = v_k - u_k`.
* `Papers.arxiv_2310_04283.frobNorm_rankOne_self_sub_eq_sqrt_two_mul_sinTheta`,
  `Papers.arxiv_2310_04283.frobNorm_empiricalDeflation_sub_idealDeflation_succ_le_poly`,
  `Papers.arxiv_2310_04283.poly_factor_at_one_sixth`,
  `Papers.arxiv_2310_04283.counterexample_matrix_diff_propagate_unnormalized`,
  `Papers.arxiv_2310_04283.matrix_diff_propagate_of_unit`,
  `Papers.arxiv_2310_04283.matrix_diff_propagate_of_le_three_twentieths`, and
  `Papers.arxiv_2310_04283.frobNorm_empiricalDeflation_sub_idealDeflation_succ_le`: exact
  rank-one `sin Θ` Frobenius identity, one-step Frobenius error propagation for
  `‖Σ_{k+1} - Σ_{k+1}*‖_F`, and a 3-dimensional unnormalized counterexample at `‖δ_0‖ = 1 / 6`.
* `Papers.arxiv_2310_04283.sinTheta_empiricalTopEigenvector_uStar_le` and
  `Papers.arxiv_2310_04283.norm_empiricalTopEigenvector_sub_uStar_le`: Davis-Kahan `sin Θ` and
  `ℓ²` perturbation bounds for the sign-aligned top eigenvector `‖u_k - u_k*‖₂`.
* `Papers.arxiv_2310_04283.agnosticGrowthFactor`,
  `Papers.arxiv_2310_04283.frobNorm_empiricalDeflation_sub_idealDeflation_succ_le_growthFactor`,
  and `Papers.arxiv_2310_04283.agnostic_deflation_error_bound`: the per-step error amplification
  factor `3 + 2 λ_j* / 𝒯_j` and the sub-routine agnostic error-propagation theorem bounding both
  `‖Σ_k - Σ_k*‖_F` and `‖v_k - u_k*‖₂` across the first `K` deflation steps.
* `Papers.arxiv_2310_04283.agnostic_requirement_of_pointwise_bound`,
  `Papers.arxiv_2310_04283.powerLaw_agnosticGrowthFactor`, and
  `Papers.arxiv_2310_04283.agnostic_summand_le_eps_iff`: sufficient pointwise sub-routine error
  condition, power-law spectrum specialization, and per-summand accuracy characterization.
* `Papers.arxiv_2310_04283.agnostic_deflation_eps_accuracy_of_delta_bound`,
  `Papers.arxiv_2310_04283.agnostic_deflation_eps_accuracy_of_iteration_lower_bound`, and
  `Papers.arxiv_2310_04283.agnostic_deflation_eps_accuracy_of_iteration_lower_bound_pointwise`:
  sufficient sub-routine accuracy and linear-convergence iteration complexity lower bounds
  guaranteeing `‖v_k - u_k*‖₂ ≤ ε` for all `k < K`.
* `Papers.arxiv_2310_04283.seqWithPcaError` and
  `Papers.arxiv_2310_04283.exampleSpectrumSetupFinThree_agnostic_witness`: explicit realization
  of prescribed sub-routine error vectors and a concrete 3-dimensional non-vacuity witness with
  strictly positive numerical errors satisfying the agnostic error-propagation bounds.

## Source correspondence

* Sign-aligned empirical top eigenvector and error decomposition: `empiricalTopEigenvalue`,
  `empiricalTopEigenvector`, `empiricalPcaError`, `norm_sub_uStar_le_add_norm_empiricalPcaError`.
* Matrix difference propagation lemma (Lemma 3.4, Appendix A.1):
  `frobNorm_rankOne_self_sub_sq_of_unit`, `frobNorm_rankOne_self_sub_eq_sqrt_two_mul_sinTheta`,
  `frobNorm_empiricalDeflation_sub_idealDeflation_succ_le_poly`,
  `frobNorm_empiricalDeflation_sub_idealDeflation_succ_le_of_unit_poly`,
  `matrix_diff_propagate_of_unit`, `matrix_diff_propagate_of_le_three_twentieths`,
  `frobNorm_empiricalDeflation_sub_idealDeflation_succ_le`,
  `frobNorm_empiricalDeflation_sub_idealDeflation_succ_le_of_unit`, `poly_factor_at_one_sixth`,
  `counterexample_matrix_diff_propagate_unnormalized`.
* Top eigenvector perturbation lemma: `top_eig_diff_of_aligned`,
  `sinTheta_empiricalTopEigenvector_uStar_le`, `norm_empiricalTopEigenvector_sub_uStar_le`.
* Main sub-routine agnostic error-propagation theorem:
  `agnosticGrowthFactor`, `norm_empiricalPcaError_le_one_twentieth_of_requirement`,
  `frobNorm_empiricalDeflation_sub_idealDeflation_succ_le_growthFactor`,
  `agnostic_deflation_matrix_error_bound`, `agnostic_deflation_error_bound`.
* Pointwise requirement and power-law remarks (Section 3, Remarks 1–2):
  `agnostic_requirement_of_pointwise_bound`, `powerLaw_agnosticGrowthFactor`,
  `agnostic_summand_le_eps_iff`.
* Target `ε`-accuracy corollaries:
  `agnostic_deflation_eps_accuracy_of_delta_bound`,
  `agnostic_deflation_eps_accuracy_of_iteration_lower_bound`,
  `agnostic_deflation_eps_accuracy_of_iteration_lower_bound_pointwise`.

## Formalization Notes

* In Appendix A.1 (`arXiv:2310.04283v2`), the unnormalized cubic
  polynomial evaluation `(2 + 1 / 6) (1 + (7 / 6)²)` is stated as `1014 / 216 ≤ 5`, whereas the
  exact value is `1105 / 216 > 5` (`poly_factor_at_one_sixth`). The inequality holds unconditionally
  for unit iterates `‖v_k‖ = 1` when `‖δ_k‖ ≤ 1 / 6` (`matrix_diff_propagate_of_unit`), and
  without normalization when `‖δ_k‖ ≤ 3 / 20` (`matrix_diff_propagate_of_le_three_twentieths`),
  while an unnormalized vector with `‖δ_0‖ = 1 / 6` violates the step bound
  (`counterexample_matrix_diff_propagate_unnormalized`).
* In Corollary 3.3 (`arXiv:2310.04283v2`), replacing `λ_K*` inside the logarithm by
  `λ_k*` requires squaring the outer logarithmic ratio (`2 * Real.log (...)`) because `λ_k* ≤ 1`
  (`agnostic_deflation_eps_accuracy_of_iteration_lower_bound_pointwise`).
-/

public section

namespace Papers.arxiv_2310_04283

open Matrix
open scoped RealInnerProductSpace BigOperators

/-! ### Empirical Top Eigenvalue, Sign-Aligned Top Eigenvector, and Error Decomposition -/

/-- The top eigenvalue `λ_k = λ₁(Σ_k)` of `Σ_k = empiricalDeflation S.sigma v k` when `0 < d`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def empiricalTopEigenvalue {d : ℕ} (S : SpectrumSetup d)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) (hd : 0 < d) (k : ℕ) : ℝ :=
  sortedEigenvalue (isHermitian_empiricalDeflation S.isHermitian_sigma v k) ⟨0, hd⟩

/-- Unfolding lemma for `empiricalTopEigenvalue`. -/
theorem empiricalTopEigenvalue_def {d : ℕ} (S : SpectrumSetup d)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) (hd : 0 < d) (k : ℕ) :
    empiricalTopEigenvalue S v hd k =
      sortedEigenvalue (isHermitian_empiricalDeflation S.isHermitian_sigma v k) ⟨0, hd⟩ := rfl

/-- The sign-aligned unit top eigenvector `u_k` of `Σ_k = empiricalDeflation S.sigma v k`,
oriented so that `⟪u_k, u_k*⟫ ≥ 0` for `k < d` (and `0` for `k ≥ d`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def empiricalTopEigenvector {d : ℕ} (S : SpectrumSetup d)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  if hk : k < d then
    alignedUnitVec
      (sortedEigenvectorBasis (isHermitian_empiricalDeflation S.isHermitian_sigma v k)
        ⟨0, Nat.zero_lt_of_lt hk⟩) (S.uStar ⟨k, hk⟩)
  else 0

/-- Unfolding lemma for `empiricalTopEigenvector` when `k < d`. -/
theorem empiricalTopEigenvector_of_lt {d : ℕ} (S : SpectrumSetup d)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k < d) :
    empiricalTopEigenvector S v k =
      alignedUnitVec
        (sortedEigenvectorBasis (isHermitian_empiricalDeflation S.isHermitian_sigma v k)
          ⟨0, Nat.zero_lt_of_lt hk⟩) (S.uStar ⟨k, hk⟩) := by
  change (if hk' : k < d then alignedUnitVec
      (sortedEigenvectorBasis (isHermitian_empiricalDeflation S.isHermitian_sigma v k)
        ⟨0, Nat.zero_lt_of_lt hk'⟩) (S.uStar ⟨k, hk'⟩) else 0) = _
  simp [hk]

/-- The numerical PCA sub-routine error vector `δ_k = v_k - u_k` at deflation step `k`, where
`v_k = v k` is the sub-routine output and `u_k = empiricalTopEigenvector S v k`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def empiricalPcaError {d : ℕ} (S : SpectrumSetup d)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  pcaErrorVec (v k) (empiricalTopEigenvector S v k)

/-- Unfolding lemma for `empiricalPcaError`. -/
theorem empiricalPcaError_def {d : ℕ} (S : SpectrumSetup d)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    empiricalPcaError S v k = v k - empiricalTopEigenvector S v k := rfl

/-- Additive decomposition `v_k = u_k + δ_k` into `u_k` and the numerical error vector `δ_k`. -/
@[simp]
theorem empiricalTopEigenvector_add_empiricalPcaError {d : ℕ} (S : SpectrumSetup d)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    empiricalTopEigenvector S v k + empiricalPcaError S v k = v k :=
  add_sub_cancel (empiricalTopEigenvector S v k) (v k)

/-- For `k < d`, `empiricalTopEigenvector S v k` is an eigenvector of `Σ_k` with eigenvalue
`empiricalTopEigenvalue S v (Nat.zero_lt_of_lt hk) k`. -/
theorem toEuclideanLin_empiricalTopEigenvector {d : ℕ} (S : SpectrumSetup d)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k < d) :
    (empiricalDeflation S.sigma v k).toEuclideanLin (empiricalTopEigenvector S v k) =
      empiricalTopEigenvalue S v (Nat.zero_lt_of_lt hk) k • empiricalTopEigenvector S v k := by
  rw [empiricalTopEigenvector_of_lt S v hk, empiricalTopEigenvalue]
  exact toEuclideanLin_alignedUnitVec
    (toEuclideanLin_sortedEigenvectorBasis
      (isHermitian_empiricalDeflation S.isHermitian_sigma v k) ⟨0, Nat.zero_lt_of_lt hk⟩)
    (S.uStar ⟨k, hk⟩)

/-- For `k < d`, the sign-aligned empirical top eigenvector `u_k` has unit Euclidean norm. -/
@[simp]
theorem norm_empiricalTopEigenvector {d : ℕ} (S : SpectrumSetup d)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k < d) :
    ‖empiricalTopEigenvector S v k‖ = 1 := by
  rw [empiricalTopEigenvector_of_lt S v hk, norm_alignedUnitVec]
  exact (sortedEigenvectorBasis
    (isHermitian_empiricalDeflation S.isHermitian_sigma v k)).orthonormal.1
    ⟨0, Nat.zero_lt_of_lt hk⟩

/-- For `k < d`, the sign-aligned empirical top eigenvector `u_k` satisfies `⟪u_k, u_k*⟫ ≥ 0`. -/
theorem inner_empiricalTopEigenvector_uStar_nonneg {d : ℕ} (S : SpectrumSetup d)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k < d) :
    0 ≤ ⟪empiricalTopEigenvector S v k, S.uStar ⟨k, hk⟩⟫ := by
  rw [empiricalTopEigenvector_of_lt S v hk]; exact inner_alignedUnitVec_nonneg _ _

/-- Commuted form of `inner_empiricalTopEigenvector_uStar_nonneg`: `0 ≤ ⟪u_k*, u_k⟫`. -/
theorem inner_uStar_empiricalTopEigenvector_nonneg {d : ℕ} (S : SpectrumSetup d)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k < d) :
    0 ≤ ⟪S.uStar ⟨k, hk⟩, empiricalTopEigenvector S v k⟫ := by
  rw [real_inner_comm]; exact inner_empiricalTopEigenvector_uStar_nonneg S v hk

/-- `u_k` minimizes the Euclidean distance to `u_k*` over signs `s ∈ {1, -1}` applied to the
leading basis eigenvector of `Σ_k`. -/
theorem norm_empiricalTopEigenvector_sub_uStar_le_sign {d : ℕ} (S : SpectrumSetup d)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k < d) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ‖empiricalTopEigenvector S v k - S.uStar ⟨k, hk⟩‖ ≤
      ‖s • sortedEigenvectorBasis (isHermitian_empiricalDeflation S.isHermitian_sigma v k)
          ⟨0, Nat.zero_lt_of_lt hk⟩ - S.uStar ⟨k, hk⟩‖ := by
  rw [empiricalTopEigenvector_of_lt S v hk]; exact norm_alignedUnitVec_sub_le _ _ hs

/-- Triangle decomposition `‖v_k - u_k*‖ ≤ ‖u_k - u_k*‖ + ‖δ_k‖`. -/
theorem norm_sub_uStar_le_add_norm_empiricalPcaError {d : ℕ} (S : SpectrumSetup d)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k < d) :
    ‖v k - S.uStar ⟨k, hk⟩‖ ≤
      ‖empiricalTopEigenvector S v k - S.uStar ⟨k, hk⟩‖ + ‖empiricalPcaError S v k‖ :=
  norm_sub_le_norm_sub_add_norm_pcaErrorVec (v k) (empiricalTopEigenvector S v k) (S.uStar ⟨k, hk⟩)

/-- Weyl perturbation bound for the top eigenvalue of `Σ_k` in spectral norm:
`|λ_k - λ_k*| ≤ ‖Σ_k - Σ_k*‖₂`. -/
theorem abs_empiricalTopEigenvalue_sub_lamStar_le_spectralNorm {d : ℕ} (S : SpectrumSetup d)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k < d) :
    |empiricalTopEigenvalue S v (Nat.zero_lt_of_lt hk) k - S.lamStar ⟨k, hk⟩| ≤
      spectralNorm (empiricalDeflation S.sigma v k - idealDeflation S k) := by
  rw [empiricalTopEigenvalue, ← sortedEigenvalue_idealDeflation_zero S hk, abs_sub_comm,
    spectralNorm_sub_comm]
  exact abs_sortedEigenvalue_sub_le_spectralNorm
    (isHermitian_empiricalDeflation S.isHermitian_sigma v k)
    (isHermitian_idealDeflation S k) ⟨0, Nat.zero_lt_of_lt hk⟩

/-- Weyl perturbation bound for the top eigenvalue of `Σ_k` in Frobenius norm:
`|λ_k - λ_k*| ≤ ‖Σ_k - Σ_k*‖_F`. -/
theorem abs_empiricalTopEigenvalue_sub_lamStar_le_frobNorm {d : ℕ} (S : SpectrumSetup d)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k < d) :
    |empiricalTopEigenvalue S v (Nat.zero_lt_of_lt hk) k - S.lamStar ⟨k, hk⟩| ≤
      frobNorm (empiricalDeflation S.sigma v k - idealDeflation S k) :=
  (abs_empiricalTopEigenvalue_sub_lamStar_le_spectralNorm S v hk).trans (spectralNorm_le_frobNorm _)

/-- Upper bound `|λ_k| ≤ λ_k* + ‖Σ_k - Σ_k*‖_F` via Weyl's inequality. -/
theorem abs_empiricalTopEigenvalue_le {d : ℕ} (S : SpectrumSetup d)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k < d) :
    |empiricalTopEigenvalue S v (Nat.zero_lt_of_lt hk) k| ≤
      S.lamStar ⟨k, hk⟩ + frobNorm (empiricalDeflation S.sigma v k - idealDeflation S k) := by
  have hweyl := abs_empiricalTopEigenvalue_sub_lamStar_le_frobNorm S v hk
  have htri := abs_add_le
    (empiricalTopEigenvalue S v (Nat.zero_lt_of_lt hk) k - S.lamStar ⟨k, hk⟩) (S.lamStar ⟨k, hk⟩)
  rw [sub_add_cancel, abs_of_nonneg (S.lamStar_nonneg ⟨k, hk⟩)] at htri
  linarith

/-- Spectral norm upper bound `‖Σ_k‖₂ ≤ λ_k* + ‖Σ_k - Σ_k*‖_F`. -/
theorem spectralNorm_empiricalDeflation_le {d : ℕ} (S : SpectrumSetup d)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k < d) :
    spectralNorm (empiricalDeflation S.sigma v k) ≤
      S.lamStar ⟨k, hk⟩ + frobNorm (empiricalDeflation S.sigma v k - idealDeflation S k) := by
  have h1 := spectralNorm_add_le (idealDeflation S k)
    (empiricalDeflation S.sigma v k - idealDeflation S k)
  rw [add_sub_cancel, spectralNorm_idealDeflation S hk] at h1
  linarith [spectralNorm_le_frobNorm (empiricalDeflation S.sigma v k - idealDeflation S k)]

/-! ### One-Step Matrix Difference Propagation (Appendix A.1) -/

private theorem rayleighQuotient_add_of_eigenvector {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) {u : EuclideanSpace ℝ (Fin d)} {lam : ℝ}
    (heig : M.toEuclideanLin u = lam • u) (hu : ‖u‖ = 1) (δ : EuclideanSpace ℝ (Fin d)) :
    rayleighQuotient M (u + δ) = lam + (2 * lam * ⟪u, δ⟫ + rayleighQuotient M δ) := by
  have hSymm : M.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_mul_norm, hu, mul_one]
  have h1 : ⟪u, M.toEuclideanLin u⟫ = lam := by rw [heig, inner_smul_right, huu, mul_one]
  have h2 : ⟪δ, M.toEuclideanLin u⟫ = lam * ⟪u, δ⟫ := by
    rw [heig, inner_smul_right, real_inner_comm]
  have h3 : ⟪u, M.toEuclideanLin δ⟫ = lam * ⟪u, δ⟫ := by
    rw [← hSymm u δ, heig, inner_smul_left, RCLike.conj_to_real]
  calc rayleighQuotient M (u + δ)
      = ⟪u + δ, M.toEuclideanLin u + M.toEuclideanLin δ⟫ := by rw [rayleighQuotient_def, map_add]
    _ = ⟪u, M.toEuclideanLin u⟫ + ⟪δ, M.toEuclideanLin u⟫ +
          (⟪u, M.toEuclideanLin δ⟫ + ⟪δ, M.toEuclideanLin δ⟫) := by
        rw [inner_add_right, inner_add_left, inner_add_left]
    _ = lam + (2 * lam * ⟪u, δ⟫ + rayleighQuotient M δ) := by
        rw [h1, h2, h3, rayleighQuotient_def]; ring

private theorem rankOne_add_self {d : ℕ} (u δ : EuclideanSpace ℝ (Fin d)) :
    rankOne (u + δ) (u + δ) = rankOne u u + (rankOne δ u + rankOne u δ + rankOne δ δ) := by
  ext i j; simp only [rankOne_apply, Matrix.add_apply, PiLp.add_apply]; ring

private theorem frobNorm_rankOne_perturbation_le {d : ℕ} {u : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) (δ : EuclideanSpace ℝ (Fin d)) :
    frobNorm (rankOne δ u + rankOne u δ + rankOne δ δ) ≤ ‖δ‖ * (2 + ‖δ‖) := by
  have h1 := frobNorm_add_le (rankOne δ u + rankOne u δ) (rankOne δ δ)
  have h2 := frobNorm_add_le (rankOne δ u) (rankOne u δ)
  have h3 : frobNorm (rankOne δ u) = ‖δ‖ * 1 := by rw [frobNorm_rankOne, hu]
  have h4 : frobNorm (rankOne u δ) = 1 * ‖δ‖ := by rw [frobNorm_rankOne, hu]
  have h5 : frobNorm (rankOne δ δ) = ‖δ‖ * ‖δ‖ := frobNorm_rankOne δ δ
  linarith

private theorem deflateStep_add_eq_sub_errors {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) {u : EuclideanSpace ℝ (Fin d)} {lam : ℝ}
    (heig : M.toEuclideanLin u = lam • u) (hu : ‖u‖ = 1) (δ : EuclideanSpace ℝ (Fin d)) :
    deflateStep M (u + δ) =
      (M - lam • rankOne u u) - lam • (rankOne δ u + rankOne u δ + rankOne δ δ) -
        (2 * lam * ⟪u, δ⟫ + rayleighQuotient M δ) • rankOne (u + δ) (u + δ) := by
  rw [deflateStep_def, rayleighQuotient_add_of_eigenvector hM heig hu δ, add_smul]
  nth_rw 1 [rankOne_add_self u δ]
  rw [smul_add]; abel

/-- Squared Frobenius norm of the difference of two rank-one projections `u uᵀ - u* (u*)ᵀ` for
unit vectors `‖u‖ = 1` and `‖u*‖ = 1`:
`frobNorm (rankOne u u - rankOne uStar uStar) ^ 2 = 2 * (1 - ⟪uStar, u⟫ ^ 2)`. -/
theorem frobNorm_rankOne_self_sub_sq_of_unit {d : ℕ} {u uStar : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) (huStar : ‖uStar‖ = 1) :
    frobNorm (rankOne u u - rankOne uStar uStar) ^ 2 = 2 * (1 - ⟪uStar, u⟫ ^ 2) := by
  have hu_sq : ∑ i : Fin d, (u.ofLp i) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq u; rw [hu, one_pow] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have huStar_sq : ∑ i : Fin d, (uStar.ofLp i) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq uStar; rw [huStar, one_pow] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have hinner : ∑ i : Fin d, u.ofLp i * uStar.ofLp i = ⟪uStar, u⟫ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [frobNorm_sq_eq]
  have hentry : ∀ i j : Fin d, ((rankOne u u - rankOne uStar uStar) i j) ^ 2 =
      (u.ofLp i) ^ 2 * (u.ofLp j) ^ 2 -
        2 * ((u.ofLp i * uStar.ofLp i) * (u.ofLp j * uStar.ofLp j)) +
        (uStar.ofLp i) ^ 2 * (uStar.ofLp j) ^ 2 := by
    intro i j; simp only [Matrix.sub_apply, rankOne_apply]; ring
  simp_rw [hentry, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hu_sq, huStar_sq, hinner]
  ring

/-- Exact `sin Θ` formula for the Frobenius norm of `u uᵀ - u* (u*)ᵀ` for unit vectors `‖u‖ = 1`
and `‖u*‖ = 1`: `frobNorm (rankOne u u - rankOne uStar uStar) = √2 * √(1 - ⟪uStar, u⟫²)`. -/
theorem frobNorm_rankOne_self_sub_eq_sqrt_two_mul_sinTheta {d : ℕ}
    {u uStar : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (huStar : ‖uStar‖ = 1) :
    frobNorm (rankOne u u - rankOne uStar uStar) =
      Real.sqrt 2 * Real.sqrt (1 - ⟪uStar, u⟫ ^ 2) := by
  rw [← Real.sqrt_sq (frobNorm_nonneg _), frobNorm_rankOne_self_sub_sq_of_unit hu huStar,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]

private theorem frobNorm_deflate_sub_ideal_succ_le_raw {d : ℕ} (S : SpectrumSetup d)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k < d) {u : EuclideanSpace ℝ (Fin d)}
    (heig : (empiricalDeflation S.sigma v k).toEuclideanLin u =
      empiricalTopEigenvalue S v (Nat.zero_lt_of_lt hk) k • u) (hu : ‖u‖ = 1) :
    let Δ := frobNorm (empiricalDeflation S.sigma v k - idealDeflation S k)
    let δ := v k - u
    frobNorm (empiricalDeflation S.sigma v (k + 1) - idealDeflation S (k + 1)) ≤
      2 * Δ +
        S.lamStar ⟨k, hk⟩ * frobNorm (rankOne u u - rankOne (S.uStar ⟨k, hk⟩) (S.uStar ⟨k, hk⟩)) +
        (S.lamStar ⟨k, hk⟩ + Δ) * ‖δ‖ * (2 + ‖δ‖) * (1 + ‖v k‖ ^ 2) := by
  intro Δ δ
  set Mk := empiricalDeflation S.sigma v k
  set MkStar := idealDeflation S k
  set lamk := empiricalTopEigenvalue S v (Nat.zero_lt_of_lt hk) k
  set lamStar := S.lamStar ⟨k, hk⟩
  set uStar := S.uStar ⟨k, hk⟩
  have hMk : Mk.IsHermitian := isHermitian_empiricalDeflation S.isHermitian_sigma v k
  have hvk : v k = u + δ := (add_sub_cancel u (v k)).symm
  have hstep : empiricalDeflation S.sigma v (k + 1) =
      (Mk - lamk • rankOne u u) - lamk • (rankOne δ u + rankOne u δ + rankOne δ δ) -
        (2 * lamk * ⟪u, δ⟫ + rayleighQuotient Mk δ) • rankOne (u + δ) (u + δ) := by
    rw [empiricalDeflation_succ, hvk]; exact deflateStep_add_eq_sub_errors hMk heig hu δ
  have hideal : idealDeflation S (k + 1) = MkStar - lamStar • rankOne uStar uStar :=
    idealDeflation_succ_eq_sub S hk
  set T0 := (Mk - lamk • rankOne u u) - (MkStar - lamStar • rankOne uStar uStar)
  set E1 := lamk • (rankOne δ u + rankOne u δ + rankOne δ δ)
  set E2 := (2 * lamk * ⟪u, δ⟫ + rayleighQuotient Mk δ) • rankOne (u + δ) (u + δ)
  have hdiff : empiricalDeflation S.sigma v (k + 1) - idealDeflation S (k + 1) =
      T0 + (-E1) + (-E2) := by rw [hstep, hideal]; dsimp [T0, E1, E2]; abel
  have htri_total : frobNorm (empiricalDeflation S.sigma v (k + 1) - idealDeflation S (k + 1)) ≤
      frobNorm T0 + frobNorm E1 + frobNorm E2 := by
    rw [hdiff]
    have h1 := frobNorm_add_le (T0 + -E1) (-E2); have h2 := frobNorm_add_le T0 (-E1)
    rw [frobNorm_neg] at h1 h2; linarith
  have hT0_eq : T0 = (Mk - MkStar) + (-(lamk - lamStar) • rankOne u u) +
      ((-lamStar) • (rankOne u u - rankOne uStar uStar)) := by
    dsimp [T0]; ext i j; simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]; ring
  have hweyl : |lamk - lamStar| ≤ Δ := abs_empiricalTopEigenvalue_sub_lamStar_le_frobNorm S v hk
  have hlamk_abs : |lamk| ≤ lamStar + Δ := abs_empiricalTopEigenvalue_le S v hk
  have hspec_Mk : spectralNorm Mk ≤ lamStar + Δ := spectralNorm_empiricalDeflation_le S v hk
  have hlamStar_nonneg : 0 ≤ lamStar := S.lamStar_nonneg ⟨k, hk⟩
  have hT0_le : frobNorm T0 ≤ 2 * Δ + lamStar * frobNorm (rankOne u u - rankOne uStar uStar) := by
    have h1 := frobNorm_add_le ((Mk - MkStar) + (-(lamk - lamStar) • rankOne u u))
      ((-lamStar) • (rankOne u u - rankOne uStar uStar))
    have h2 := frobNorm_add_le (Mk - MkStar) (-(lamk - lamStar) • rankOne u u)
    rw [← hT0_eq] at h1
    have h3 : frobNorm (-(lamk - lamStar) • rankOne u u) ≤ Δ := by
      rw [frobNorm_smul, abs_neg, frobNorm_rankOne, hu, mul_one, mul_one]; exact hweyl
    have h4 : frobNorm ((-lamStar) • (rankOne u u - rankOne uStar uStar)) =
        lamStar * frobNorm (rankOne u u - rankOne uStar uStar) := by
      rw [frobNorm_smul, abs_neg, abs_of_nonneg hlamStar_nonneg]
    have hΔ_def : frobNorm (Mk - MkStar) = Δ := rfl
    linarith
  have hE1_le : frobNorm E1 ≤ (lamStar + Δ) * ‖δ‖ * (2 + ‖δ‖) := by
    dsimp [E1]; rw [frobNorm_smul]
    calc |lamk| * frobNorm (rankOne δ u + rankOne u δ + rankOne δ δ)
        ≤ (lamStar + Δ) * (‖δ‖ * (2 + ‖δ‖)) :=
          mul_le_mul hlamk_abs (frobNorm_rankOne_perturbation_le hu δ)
            (frobNorm_nonneg _) (by linarith [frobNorm_nonneg (Mk - MkStar)])
      _ = (lamStar + Δ) * ‖δ‖ * (2 + ‖δ‖) := by ring
  have hray_coef_le :
      |2 * lamk * ⟪u, δ⟫ + rayleighQuotient Mk δ| ≤ (lamStar + Δ) * ‖δ‖ * (2 + ‖δ‖) := by
    have h2 : 2 * |lamk| * |⟪u, δ⟫| ≤ 2 * (lamStar + Δ) * (1 * ‖δ‖) := by
      rw [← hu]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hlamk_abs (by norm_num))
        (abs_real_inner_le_norm u δ) (abs_nonneg _) (by linarith [frobNorm_nonneg (Mk - MkStar)])
    have h3 : |⟪δ, Mk.toEuclideanLin δ⟫| ≤ (lamStar + Δ) * ‖δ‖ * ‖δ‖ :=
      (abs_inner_toEuclideanLin_le_spectralNorm Mk δ δ).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hspec_Mk (norm_nonneg δ)) (norm_nonneg δ))
    calc |2 * lamk * ⟪u, δ⟫ + rayleighQuotient Mk δ|
        ≤ |2 * lamk * ⟪u, δ⟫| + |⟪δ, Mk.toEuclideanLin δ⟫| := by
          rw [rayleighQuotient_def]; exact abs_add_le _ _
      _ ≤ 2 * (lamStar + Δ) * (1 * ‖δ‖) + (lamStar + Δ) * ‖δ‖ * ‖δ‖ := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      _ = (lamStar + Δ) * ‖δ‖ * (2 + ‖δ‖) := by ring
  have hE2_le : frobNorm E2 ≤ (lamStar + Δ) * ‖δ‖ * (2 + ‖δ‖) * ‖v k‖ ^ 2 := by
    dsimp [E2]; rw [frobNorm_smul, frobNorm_rankOne, ← hvk, ← sq]
    calc |2 * lamk * ⟪u, δ⟫ + rayleighQuotient Mk δ| * ‖v k‖ ^ 2
        ≤ ((lamStar + Δ) * ‖δ‖ * (2 + ‖δ‖)) * ‖v k‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hray_coef_le (sq_nonneg _)
      _ = (lamStar + Δ) * ‖δ‖ * (2 + ‖δ‖) * ‖v k‖ ^ 2 := by ring
  linarith

/-- General polynomial one-step Frobenius error bound for Hotelling's deflation around any unit
eigenvector `u` of `Σ_k` with eigenvalue `empiricalTopEigenvalue S v (Nat.zero_lt_of_lt hk) k`
and error `δ = v k - u`:
`‖Σ_{k+1} - Σ_{k+1}*‖_F ≤ 2 Δ_k + 2 λ_k* ‖u - u_k*‖`
`+ (λ_k* + Δ_k) ‖δ‖ (2 + ‖δ‖) (1 + (1 + ‖δ‖)²)`. -/
theorem frobNorm_empiricalDeflation_sub_idealDeflation_succ_le_poly {d : ℕ} (S : SpectrumSetup d)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k < d) {u : EuclideanSpace ℝ (Fin d)}
    (heig : (empiricalDeflation S.sigma v k).toEuclideanLin u =
      empiricalTopEigenvalue S v (Nat.zero_lt_of_lt hk) k • u) (hu : ‖u‖ = 1) :
    let Δ := frobNorm (empiricalDeflation S.sigma v k - idealDeflation S k)
    let δ := v k - u
    frobNorm (empiricalDeflation S.sigma v (k + 1) - idealDeflation S (k + 1)) ≤
      2 * Δ + 2 * S.lamStar ⟨k, hk⟩ * ‖u - S.uStar ⟨k, hk⟩‖ +
        (S.lamStar ⟨k, hk⟩ + Δ) * ‖δ‖ * (2 + ‖δ‖) * (1 + (1 + ‖δ‖) ^ 2) := by
  intro Δ δ
  have hraw := frobNorm_deflate_sub_ideal_succ_le_raw S v hk heig hu
  dsimp only at hraw
  have huStar : ‖S.uStar ⟨k, hk⟩‖ = 1 := S.uStar.orthonormal.1 ⟨k, hk⟩
  have hrank : S.lamStar ⟨k, hk⟩ *
      frobNorm (rankOne u u - rankOne (S.uStar ⟨k, hk⟩) (S.uStar ⟨k, hk⟩)) ≤
        2 * S.lamStar ⟨k, hk⟩ * ‖u - S.uStar ⟨k, hk⟩‖ := by
    have h := mul_le_mul_of_nonneg_left (frobNorm_rankOne_self_sub_le u (S.uStar ⟨k, hk⟩))
      (S.lamStar_nonneg ⟨k, hk⟩)
    rw [hu, huStar] at h; linarith
  have hvk_sq : ‖v k‖ ^ 2 ≤ (1 + ‖δ‖) ^ 2 := by
    have hvk : v k = u + δ := (add_sub_cancel u (v k)).symm
    have h1 : ‖v k‖ ≤ 1 + ‖δ‖ := by rw [hvk]; simpa [hu] using norm_add_le u δ
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hcoef_nonneg : 0 ≤ (S.lamStar ⟨k, hk⟩ + Δ) * ‖δ‖ * (2 + ‖δ‖) :=
    mul_nonneg (mul_nonneg (add_nonneg (S.lamStar_nonneg ⟨k, hk⟩) (frobNorm_nonneg _))
      (norm_nonneg δ)) (by linarith [norm_nonneg δ])
  have hpert : (S.lamStar ⟨k, hk⟩ + Δ) * ‖δ‖ * (2 + ‖δ‖) * (1 + ‖v k‖ ^ 2) ≤
      (S.lamStar ⟨k, hk⟩ + Δ) * ‖δ‖ * (2 + ‖δ‖) * (1 + (1 + ‖δ‖) ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hcoef_nonneg
  linarith

/-- Sharper polynomial one-step Frobenius error bound when `‖v k‖ = 1`:
`‖Σ_{k+1} - Σ_{k+1}*‖_F ≤ 2 Δ_k + 2 λ_k* ‖u - u_k*‖ + 2 (λ_k* + Δ_k) ‖δ‖ (2 + ‖δ‖)`. -/
theorem frobNorm_empiricalDeflation_sub_idealDeflation_succ_le_of_unit_poly {d : ℕ}
    (S : SpectrumSetup d) (v : ℕ → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k < d)
    {u : EuclideanSpace ℝ (Fin d)}
    (heig : (empiricalDeflation S.sigma v k).toEuclideanLin u =
      empiricalTopEigenvalue S v (Nat.zero_lt_of_lt hk) k • u)
    (hu : ‖u‖ = 1) (hvk_unit : ‖v k‖ = 1) :
    let Δ := frobNorm (empiricalDeflation S.sigma v k - idealDeflation S k)
    let δ := v k - u
    frobNorm (empiricalDeflation S.sigma v (k + 1) - idealDeflation S (k + 1)) ≤
      2 * Δ + 2 * S.lamStar ⟨k, hk⟩ * ‖u - S.uStar ⟨k, hk⟩‖ +
        2 * (S.lamStar ⟨k, hk⟩ + Δ) * ‖δ‖ * (2 + ‖δ‖) := by
  intro Δ δ
  have hraw := frobNorm_deflate_sub_ideal_succ_le_raw S v hk heig hu
  dsimp only at hraw; rw [hvk_unit] at hraw
  have huStar : ‖S.uStar ⟨k, hk⟩‖ = 1 := S.uStar.orthonormal.1 ⟨k, hk⟩
  have h := mul_le_mul_of_nonneg_left (frobNorm_rankOne_self_sub_le u (S.uStar ⟨k, hk⟩))
    (S.lamStar_nonneg ⟨k, hk⟩)
  rw [hu, huStar] at h; linarith

/-- One-step matrix difference propagation for a normalized PCA sub-routine (`‖v k‖ = 1`) with
`‖v k - u‖ ≤ 1 / 6`:
`‖Σ_{k+1} - Σ_{k+1}*‖_F ≤ 3 ‖Σ_k - Σ_k*‖_F + 5 λ_k* ‖v k - u‖ + 2 λ_k* ‖u - u_k*‖`. -/
theorem matrix_diff_propagate_of_unit {d : ℕ} (S : SpectrumSetup d)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k < d) {u : EuclideanSpace ℝ (Fin d)}
    (heig : (empiricalDeflation S.sigma v k).toEuclideanLin u =
      empiricalTopEigenvalue S v (Nat.zero_lt_of_lt hk) k • u)
    (hu : ‖u‖ = 1) (hvk_unit : ‖v k‖ = 1) (hδ : ‖v k - u‖ ≤ (1 / 6 : ℝ)) :
    frobNorm (empiricalDeflation S.sigma v (k + 1) - idealDeflation S (k + 1)) ≤
      3 * frobNorm (empiricalDeflation S.sigma v k - idealDeflation S k) +
        5 * S.lamStar ⟨k, hk⟩ * ‖v k - u‖ + 2 * S.lamStar ⟨k, hk⟩ * ‖u - S.uStar ⟨k, hk⟩‖ := by
  have hpoly := frobNorm_empiricalDeflation_sub_idealDeflation_succ_le_of_unit_poly
    S v hk heig hu hvk_unit
  dsimp only at hpoly
  set Δ := frobNorm (empiricalDeflation S.sigma v k - idealDeflation S k)
  set δ := ‖v k - u‖
  have hΔ : 0 ≤ Δ := frobNorm_nonneg _; have hδ0 : 0 ≤ δ := norm_nonneg _
  have hlam : 0 ≤ S.lamStar ⟨k, hk⟩ := S.lamStar_nonneg ⟨k, hk⟩
  have h1 : 0 ≤ (S.lamStar ⟨k, hk⟩ + Δ) * δ := mul_nonneg (by linarith) hδ0
  have hterm : 2 * (S.lamStar ⟨k, hk⟩ + Δ) * δ * (2 + δ) ≤ 5 * (S.lamStar ⟨k, hk⟩ + Δ) * δ := by
    calc 2 * (S.lamStar ⟨k, hk⟩ + Δ) * δ * (2 + δ)
        = ((S.lamStar ⟨k, hk⟩ + Δ) * δ) * (2 * (2 + δ)) := by ring
      _ ≤ ((S.lamStar ⟨k, hk⟩ + Δ) * δ) * 5 := mul_le_mul_of_nonneg_left (by linarith) h1
      _ = 5 * (S.lamStar ⟨k, hk⟩ + Δ) * δ := by ring
  linarith [mul_le_mul_of_nonneg_left hδ hΔ]

/-- One-step matrix difference propagation without assuming `‖v k‖ = 1`, valid whenever
`‖v k - u‖ ≤ 3 / 20`:
`‖Σ_{k+1} - Σ_{k+1}*‖_F ≤ 3 ‖Σ_k - Σ_k*‖_F + 5 λ_k* ‖v k - u‖ + 2 λ_k* ‖u - u_k*‖`. -/
theorem matrix_diff_propagate_of_le_three_twentieths {d : ℕ} (S : SpectrumSetup d)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k < d) {u : EuclideanSpace ℝ (Fin d)}
    (heig : (empiricalDeflation S.sigma v k).toEuclideanLin u =
      empiricalTopEigenvalue S v (Nat.zero_lt_of_lt hk) k • u)
    (hu : ‖u‖ = 1) (hδ : ‖v k - u‖ ≤ (3 / 20 : ℝ)) :
    frobNorm (empiricalDeflation S.sigma v (k + 1) - idealDeflation S (k + 1)) ≤
      3 * frobNorm (empiricalDeflation S.sigma v k - idealDeflation S k) +
        5 * S.lamStar ⟨k, hk⟩ * ‖v k - u‖ + 2 * S.lamStar ⟨k, hk⟩ * ‖u - S.uStar ⟨k, hk⟩‖ := by
  have hpoly := frobNorm_empiricalDeflation_sub_idealDeflation_succ_le_poly S v hk heig hu
  dsimp only at hpoly
  set Δ := frobNorm (empiricalDeflation S.sigma v k - idealDeflation S k)
  set δ := ‖v k - u‖
  have hΔ : 0 ≤ Δ := frobNorm_nonneg _; have hδ0 : 0 ≤ δ := norm_nonneg _
  have hlam : 0 ≤ S.lamStar ⟨k, hk⟩ := S.lamStar_nonneg ⟨k, hk⟩
  have hsq : (1 + δ) ^ 2 ≤ (23 / 20 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hfac : (2 + δ) * (1 + (1 + δ) ^ 2) ≤ 5 := by
    calc (2 + δ) * (1 + (1 + δ) ^ 2)
        ≤ (2 + (3 / 20 : ℝ)) * (1 + (23 / 20 : ℝ) ^ 2) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
      _ ≤ 5 := by norm_num
  have h1 : 0 ≤ (S.lamStar ⟨k, hk⟩ + Δ) * δ := mul_nonneg (by linarith) hδ0
  have hterm : (S.lamStar ⟨k, hk⟩ + Δ) * δ * (2 + δ) * (1 + (1 + δ) ^ 2) ≤
      5 * (S.lamStar ⟨k, hk⟩ + Δ) * δ := by
    calc (S.lamStar ⟨k, hk⟩ + Δ) * δ * (2 + δ) * (1 + (1 + δ) ^ 2)
        = ((S.lamStar ⟨k, hk⟩ + Δ) * δ) * ((2 + δ) * (1 + (1 + δ) ^ 2)) := by ring
      _ ≤ ((S.lamStar ⟨k, hk⟩ + Δ) * δ) * 5 := mul_le_mul_of_nonneg_left hfac h1
      _ = 5 * (S.lamStar ⟨k, hk⟩ + Δ) * δ := by ring
  linarith [mul_le_mul_of_nonneg_left hδ hΔ]

/-- Specialization of `matrix_diff_propagate_of_le_three_twentieths` to `u_k` and `δ_k`. -/
theorem frobNorm_empiricalDeflation_sub_idealDeflation_succ_le {d : ℕ} (S : SpectrumSetup d)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k < d)
    (hδ : ‖empiricalPcaError S v k‖ ≤ (3 / 20 : ℝ)) :
    frobNorm (empiricalDeflation S.sigma v (k + 1) - idealDeflation S (k + 1)) ≤
      3 * frobNorm (empiricalDeflation S.sigma v k - idealDeflation S k) +
        5 * S.lamStar ⟨k, hk⟩ * ‖empiricalPcaError S v k‖ +
        2 * S.lamStar ⟨k, hk⟩ * ‖empiricalTopEigenvector S v k - S.uStar ⟨k, hk⟩‖ :=
  matrix_diff_propagate_of_le_three_twentieths S v hk
    (toEuclideanLin_empiricalTopEigenvector S v hk) (norm_empiricalTopEigenvector S v hk) hδ

/-- Specialization of `matrix_diff_propagate_of_unit` to `u_k` and `δ_k` when `‖v k‖ = 1` and
`‖δ_k‖ ≤ 1 / 6`. -/
theorem frobNorm_empiricalDeflation_sub_idealDeflation_succ_le_of_unit {d : ℕ}
    (S : SpectrumSetup d) (v : ℕ → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k < d)
    (hvk_unit : ‖v k‖ = 1) (hδ : ‖empiricalPcaError S v k‖ ≤ (1 / 6 : ℝ)) :
    frobNorm (empiricalDeflation S.sigma v (k + 1) - idealDeflation S (k + 1)) ≤
      3 * frobNorm (empiricalDeflation S.sigma v k - idealDeflation S k) +
        5 * S.lamStar ⟨k, hk⟩ * ‖empiricalPcaError S v k‖ +
        2 * S.lamStar ⟨k, hk⟩ * ‖empiricalTopEigenvector S v k - S.uStar ⟨k, hk⟩‖ :=
  matrix_diff_propagate_of_unit S v hk (toEuclideanLin_empiricalTopEigenvector S v hk)
    (norm_empiricalTopEigenvector S v hk) hvk_unit hδ

/-! ### Top Eigenvector Perturbation Bound (Appendix A.2) -/

/-- Davis-Kahan `sin Θ` and Euclidean distance bounds for the sign-aligned leading eigenvector of
any symmetric matrix `M` satisfying
`frobNorm (M - idealDeflation S k) ≤ (1 / 4) * S.eigengap ⟨k, hk⟩`. -/
theorem top_eig_diff_of_aligned {d : ℕ} (S : SpectrumSetup d) {k : ℕ} (hk : k < d)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian)
    (hΔ : frobNorm (M - idealDeflation S k) ≤ (1 / 4 : ℝ) * S.eigengap ⟨k, hk⟩) :
    let u := alignedUnitVec (sortedEigenvectorBasis hM ⟨0, Nat.zero_lt_of_lt hk⟩) (S.uStar ⟨k, hk⟩)
    Real.sqrt (1 - ⟪S.uStar ⟨k, hk⟩, u⟫ ^ 2) ≤
        (4 / (3 * S.eigengap ⟨k, hk⟩)) * frobNorm (M - idealDeflation S k) ∧
      ‖u - S.uStar ⟨k, hk⟩‖ ≤
        (2 / S.eigengap ⟨k, hk⟩) * frobNorm (M - idealDeflation S k) := by
  intro u
  have hd : 0 < d := Nat.zero_lt_of_lt hk
  set MStar := idealDeflation S k
  set H := M - MStar
  set gap := S.eigengap ⟨k, hk⟩
  have hgap_pos : 0 < gap := S.eigengap_pos ⟨k, hk⟩
  have h34_pos : 0 < (3 / 4 : ℝ) * gap := by positivity
  have hdecomp : M = MStar + H := (add_sub_cancel MStar M).symm
  have ha1Star : MStar.toEuclideanLin (S.uStar ⟨k, hk⟩) = S.lamStar ⟨k, hk⟩ • S.uStar ⟨k, hk⟩ := by
    simp [MStar, toEuclideanLin_idealDeflation_uStar]
  have hnorm_uStar : ‖S.uStar ⟨k, hk⟩‖ = 1 := S.uStar.orthonormal.1 ⟨k, hk⟩
  have hgap_cond : ∀ j : Fin d, j ≠ ⟨0, hd⟩ →
      (3 / 4 : ℝ) * gap ≤ |S.lamStar ⟨k, hk⟩ - sortedEigenvalue hM j| := by
    intro j hj
    have h1 := eigengap_le_lamStar_sub_sortedEigenvalue_idealDeflation S hk hj
    have h2 : |sortedEigenvalue (isHermitian_idealDeflation S k) j - sortedEigenvalue hM j| ≤
        frobNorm H := by
      rw [frobNorm_sub_comm]
      exact abs_sortedEigenvalue_sub_le_frobNorm hM (isHermitian_idealDeflation S k) j
    have h3 := neg_le_of_abs_le h2
    exact (by linarith : (3 / 4 : ℝ) * gap ≤ S.lamStar ⟨k, hk⟩ - sortedEigenvalue hM j).trans
      (le_abs_self _)
  have hdk := davis_kahan_sinTheta_top hM hdecomp ha1Star hnorm_uStar
    (sortedEigenvectorBasis hM) (sortedEigenvalue hM) (toEuclideanLin_sortedEigenvectorBasis hM)
    ⟨0, hd⟩ h34_pos hgap_cond
  have hinner_sq : ⟪S.uStar ⟨k, hk⟩, u⟫ ^ 2 =
      ⟪S.uStar ⟨k, hk⟩, sortedEigenvectorBasis hM ⟨0, hd⟩⟫ ^ 2 := by
    dsimp [u]
    rw [real_inner_comm (alignedUnitVec _ _) (S.uStar ⟨k, hk⟩), inner_alignedUnitVec_eq_abs,
      sq_abs, real_inner_comm (S.uStar ⟨k, hk⟩)]
  have hsin : Real.sqrt (1 - ⟪S.uStar ⟨k, hk⟩, u⟫ ^ 2) ≤ (4 / (3 * gap)) * frobNorm H := by
    rw [hinner_sq]
    refine hdk.trans ?_
    calc spectralNorm H / ((3 / 4 : ℝ) * gap)
        ≤ frobNorm H / ((3 / 4 : ℝ) * gap) :=
          div_le_div_of_nonneg_right (spectralNorm_le_frobNorm H) h34_pos.le
      _ = (4 / (3 * gap)) * frobNorm H := by ring
  refine ⟨hsin, ?_⟩
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]; rw [norm_alignedUnitVec]; exact (sortedEigenvectorBasis hM).orthonormal.1 ⟨0, hd⟩
  have hdist := norm_sub_le_sqrt_two_mul_sinTheta hu_norm hnorm_uStar
    (inner_alignedUnitVec_nonneg _ _)
  rw [real_inner_comm (S.uStar ⟨k, hk⟩) u] at hdist
  have hsqrt2 : Real.sqrt 2 ≤ (3 / 2 : ℝ) := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
  calc ‖u - S.uStar ⟨k, hk⟩‖
      ≤ Real.sqrt 2 * Real.sqrt (1 - ⟪S.uStar ⟨k, hk⟩, u⟫ ^ 2) := hdist
    _ ≤ (3 / 2 : ℝ) * ((4 / (3 * gap)) * frobNorm H) :=
        mul_le_mul hsqrt2 hsin (Real.sqrt_nonneg _) (by norm_num)
    _ = (2 / gap) * frobNorm H := by ring

/-- Davis-Kahan `sin Θ` bound for `u_k` when `‖Σ_k - Σ_k*‖_F ≤ (1 / 4) * 𝒯_k`:
`√(1 - ⟪u_k*, u_k⟫²) ≤ (4 / (3 * 𝒯_k)) * ‖Σ_k - Σ_k*‖_F`. -/
theorem sinTheta_empiricalTopEigenvector_uStar_le {d : ℕ} (S : SpectrumSetup d)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k < d)
    (hΔ : frobNorm (empiricalDeflation S.sigma v k - idealDeflation S k) ≤
      (1 / 4 : ℝ) * S.eigengap ⟨k, hk⟩) :
    Real.sqrt (1 - ⟪S.uStar ⟨k, hk⟩, empiricalTopEigenvector S v k⟫ ^ 2) ≤
      (4 / (3 * S.eigengap ⟨k, hk⟩)) *
        frobNorm (empiricalDeflation S.sigma v k - idealDeflation S k) := by
  rw [empiricalTopEigenvector_of_lt S v hk]
  exact (top_eig_diff_of_aligned S hk
    (isHermitian_empiricalDeflation S.isHermitian_sigma v k) hΔ).1

/-- Euclidean perturbation bound for `u_k` when `‖Σ_k - Σ_k*‖_F ≤ (1 / 4) * 𝒯_k`:
`‖u_k - u_k*‖₂ ≤ (2 / 𝒯_k) * ‖Σ_k - Σ_k*‖_F`. -/
theorem norm_empiricalTopEigenvector_sub_uStar_le {d : ℕ} (S : SpectrumSetup d)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k < d)
    (hΔ : frobNorm (empiricalDeflation S.sigma v k - idealDeflation S k) ≤
      (1 / 4 : ℝ) * S.eigengap ⟨k, hk⟩) :
    ‖empiricalTopEigenvector S v k - S.uStar ⟨k, hk⟩‖ ≤
      (2 / S.eigengap ⟨k, hk⟩) *
        frobNorm (empiricalDeflation S.sigma v k - idealDeflation S k) := by
  rw [empiricalTopEigenvector_of_lt S v hk]
  exact (top_eig_diff_of_aligned S hk
    (isHermitian_empiricalDeflation S.isHermitian_sigma v k) hΔ).2

/-- Exact value of the unnormalized cubic error-amplification polynomial `(2 + x) (1 + (1 + x)²)`
at `x = 1 / 6`: `(13 / 6) * (1 + (7 / 6)²) = 1105 / 216` (whereas at `x = 3 / 20` it is `≤ 5`). -/
theorem poly_factor_at_one_sixth :
    (2 + (1 / 6 : ℝ)) * (1 + (1 + (1 / 6 : ℝ)) ^ 2) = 1105 / 216 ∧
      (2 + (3 / 20 : ℝ)) * (1 + (1 + (3 / 20 : ℝ)) ^ 2) ≤ 5 := by
  constructor <;> norm_num

/-- Explicit 3-dimensional counterexample showing that without `‖v k‖ = 1` (e.g., for
`v 0 = (7 / 6) • u₀*`, where `‖δ₀‖ = 1 / 6`), the matrix difference bound
`3 Δ₀ + 5 λ₀* ‖δ₀‖ + 2 λ₀* ‖u₀ - u₀*‖` of Lemma 3.4 fails
(`1105 / 1296 > 5 / 6`), matching `poly_factor_at_one_sixth` (`1105 / 216 > 5`). -/
theorem counterexample_matrix_diff_propagate_unnormalized :
    let S := exampleSpectrumSetupFinThree
    let v : ℕ → EuclideanSpace ℝ (Fin 3) := fun _ ↦ (7 / 6 : ℝ) • S.uStar 0
    ‖empiricalPcaError S v 0‖ = 1 / 6 ∧
      3 * frobNorm (empiricalDeflation S.sigma v 0 - idealDeflation S 0) +
          5 * S.lamStar ⟨0, by decide⟩ * ‖empiricalPcaError S v 0‖ +
          2 * S.lamStar ⟨0, by decide⟩ *
            ‖empiricalTopEigenvector S v 0 - S.uStar ⟨0, by decide⟩‖ <
        frobNorm (empiricalDeflation S.sigma v 1 - idealDeflation S 1) := by
  dsimp only
  let S := exampleSpectrumSetupFinThree
  let v : ℕ → EuclideanSpace ℝ (Fin 3) := fun _ ↦ (7 / 6 : ℝ) • S.uStar 0
  have hu0_le := norm_empiricalTopEigenvector_sub_uStar_le S v (k := 0) (by decide) (by
    rw [empiricalDeflation_zero, idealDeflation_zero, sub_self, frobNorm_zero]
    exact mul_nonneg (by norm_num) (S.eigengap_nonneg ⟨0, by decide⟩))
  rw [empiricalDeflation_zero, idealDeflation_zero, sub_self, frobNorm_zero, mul_zero] at hu0_le
  have hu0_zero : ‖empiricalTopEigenvector S v 0 - S.uStar ⟨0, by decide⟩‖ = 0 :=
    le_antisymm hu0_le (norm_nonneg _)
  have hu0 : empiricalTopEigenvector S v 0 = S.uStar 0 :=
    sub_eq_zero.mp (norm_eq_zero.mp hu0_zero)
  have hδ0_eq : empiricalPcaError S v 0 = (1 / 6 : ℝ) • S.uStar 0 := by
    rw [empiricalPcaError_def, hu0]; dsimp only [v]
    nth_rw 2 [← one_smul ℝ (S.uStar 0)]; rw [← sub_smul]; norm_num
  have hδ0 : ‖empiricalPcaError S v 0‖ = 1 / 6 := by
    rw [hδ0_eq, norm_smul, Real.norm_eq_abs, S.uStar.orthonormal.1 0, mul_one]; norm_num
  have hlam0 : S.lamStar ⟨0, by decide⟩ = 1 := S.lamStar_zero (by decide)
  have hray : rayleighQuotient S.sigma (v 0) = 49 / 36 := by
    dsimp only [v]
    rw [rayleighQuotient_def, map_smul, S.toEuclideanLin_sigma_uStar 0,
      show S.lamStar 0 = 1 from hlam0, one_smul, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_mul_norm, S.uStar.orthonormal.1 0]
    norm_num
  have hrank : rankOne (v 0) (v 0) = (49 / 36 : ℝ) • rankOne (S.uStar 0) (S.uStar 0) := by
    ext i j; dsimp only [v]
    simp only [rankOne_apply, Matrix.smul_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hdiff : empiricalDeflation S.sigma v 1 - idealDeflation S 1 =
      (-(1105 / 1296 : ℝ)) • rankOne (S.uStar 0) (S.uStar 0) := by
    rw [empiricalDeflation_succ, empiricalDeflation_zero, deflateStep_def, hray, hrank, smul_smul,
      idealDeflation_succ_eq_sub S (by decide : 0 < 3), idealDeflation_zero,
      show S.lamStar ⟨0, by decide⟩ = 1 from hlam0, one_smul,
      show S.uStar ⟨0, (by decide : 0 < 3)⟩ = S.uStar 0 from rfl]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hfrob1 : frobNorm (empiricalDeflation S.sigma v 1 - idealDeflation S 1) = 1105 / 1296 := by
    rw [hdiff, frobNorm_smul, frobNorm_rankOne, S.uStar.orthonormal.1 0]; norm_num
  refine ⟨hδ0, ?_⟩
  change 3 * frobNorm (empiricalDeflation S.sigma v 0 - idealDeflation S 0) +
      5 * S.lamStar ⟨0, by decide⟩ * ‖empiricalPcaError S v 0‖ +
      2 * S.lamStar ⟨0, by decide⟩ *
        ‖empiricalTopEigenvector S v 0 - S.uStar ⟨0, by decide⟩‖ <
    frobNorm (empiricalDeflation S.sigma v 1 - idealDeflation S 1)
  rw [empiricalDeflation_zero, idealDeflation_zero, sub_self, frobNorm_zero, hu0_zero, hδ0, hlam0,
    hfrob1]
  norm_num

/-! ### Sub-routine Agnostic Error Propagation, Remarks, and Corollaries -/

/-- The step-`j` agnostic error amplification factor `3 + 2 λ_j* / 𝒯_j` for `j < d` (and `3` for
`j ≥ d`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def agnosticGrowthFactor {d : ℕ} (S : SpectrumSetup d) (j : ℕ) : ℝ :=
  if hj : j < d then 3 + 2 * S.lamStar ⟨j, hj⟩ / S.eigengap ⟨j, hj⟩ else 3

/-- Evaluation of `agnosticGrowthFactor` for `j < d`. -/
theorem agnosticGrowthFactor_of_lt {d : ℕ} (S : SpectrumSetup d) {j : ℕ} (hj : j < d) :
    agnosticGrowthFactor S j = 3 + 2 * S.lamStar ⟨j, hj⟩ / S.eigengap ⟨j, hj⟩ := by
  change (if hj' : j < d then 3 + 2 * S.lamStar ⟨j, hj'⟩ / S.eigengap ⟨j, hj'⟩ else 3) = _
  simp [hj]

/-- For `j < d`, `agnosticGrowthFactor S j ≥ 5` because `λ_j* ≥ 𝒯_j > 0`. -/
theorem five_le_agnosticGrowthFactor_of_lt {d : ℕ} (S : SpectrumSetup d) {j : ℕ} (hj : j < d) :
    5 ≤ agnosticGrowthFactor S j := by
  rw [agnosticGrowthFactor_of_lt S hj, mul_div_assoc]
  have hdiv : 1 ≤ S.lamStar ⟨j, hj⟩ / S.eigengap ⟨j, hj⟩ :=
    (one_le_div (S.eigengap_pos ⟨j, hj⟩)).mpr (S.eigengap_le_lamStar ⟨j, hj⟩)
  linarith

/-- For every `j : ℕ`, `3 ≤ agnosticGrowthFactor S j`. -/
theorem three_le_agnosticGrowthFactor {d : ℕ} (S : SpectrumSetup d) (j : ℕ) :
    3 ≤ agnosticGrowthFactor S j := by
  unfold agnosticGrowthFactor; split_ifs with hj
  · linarith [div_pos (mul_pos two_pos (S.lamStar_pos ⟨j, hj⟩)) (S.eigengap_pos ⟨j, hj⟩)]
  · exact le_rfl

/-- For every `j : ℕ`, `1 ≤ agnosticGrowthFactor S j`. -/
theorem one_le_agnosticGrowthFactor {d : ℕ} (S : SpectrumSetup d) (j : ℕ) :
    1 ≤ agnosticGrowthFactor S j :=
  (by norm_num : (1 : ℝ) ≤ 3).trans (three_le_agnosticGrowthFactor S j)

/-- For every `j : ℕ`, `0 < agnosticGrowthFactor S j`. -/
theorem agnosticGrowthFactor_pos {d : ℕ} (S : SpectrumSetup d) (j : ℕ) :
    0 < agnosticGrowthFactor S j :=
  zero_lt_one.trans_le (one_le_agnosticGrowthFactor S j)

/-- For every `j : ℕ`, `0 ≤ agnosticGrowthFactor S j`. -/
theorem agnosticGrowthFactor_nonneg {d : ℕ} (S : SpectrumSetup d) (j : ℕ) :
    0 ≤ agnosticGrowthFactor S j :=
  (agnosticGrowthFactor_pos S j).le

/-- Any product of `agnosticGrowthFactor S j` over an interval `Finset.Ico a b` is at least `1`. -/
theorem one_le_prod_agnosticGrowthFactor {d : ℕ} (S : SpectrumSetup d) (a b : ℕ) :
    1 ≤ ∏ j ∈ Finset.Ico a b, agnosticGrowthFactor S j := by
  induction b with
  | zero => simp
  | succ b ih =>
    by_cases hab : a ≤ b
    · rw [Finset.prod_Ico_succ_top hab]; nlinarith [one_le_agnosticGrowthFactor S b]
    · simp [Finset.Ico_eq_empty (by omega : ¬ a < b + 1)]

/-- Any product of `agnosticGrowthFactor S j` over `Finset.Ico a b` is strictly positive. -/
theorem prod_agnosticGrowthFactor_pos {d : ℕ} (S : SpectrumSetup d) (a b : ℕ) :
    0 < ∏ j ∈ Finset.Ico a b, agnosticGrowthFactor S j :=
  zero_lt_one.trans_le (one_le_prod_agnosticGrowthFactor S a b)

/-- Monotonicity of `∏ j ∈ Finset.Ico a b, agnosticGrowthFactor S j` for `a ≤ b ≤ c`. -/
theorem prod_agnosticGrowthFactor_le_of_le {d : ℕ} (S : SpectrumSetup d) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    (∏ j ∈ Finset.Ico a b, agnosticGrowthFactor S j) ≤
      ∏ j ∈ Finset.Ico a c, agnosticGrowthFactor S j := by
  rw [← Finset.prod_Ico_consecutive _ hab hbc]
  exact le_mul_of_one_le_right (prod_agnosticGrowthFactor_pos S a b).le
    (one_le_prod_agnosticGrowthFactor S b c)

private theorem prod_agnosticGrowthFactor_le_of_right_le {d : ℕ} (S : SpectrumSetup d) (a : ℕ)
    {b c : ℕ} (hbc : b ≤ c) :
    (∏ j ∈ Finset.Ico a b, agnosticGrowthFactor S j) ≤
      ∏ j ∈ Finset.Ico a c, agnosticGrowthFactor S j := by
  by_cases hab : a ≤ b
  · exact prod_agnosticGrowthFactor_le_of_le S hab hbc
  · rw [Finset.Ico_eq_empty (by omega : ¬ a < b), Finset.prod_empty]
    exact one_le_prod_agnosticGrowthFactor S a c

private theorem prod_agnosticGrowthFactor_le_of_left_ge {d : ℕ} (S : SpectrumSetup d) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    (∏ j ∈ Finset.Ico b c, agnosticGrowthFactor S j) ≤
      ∏ j ∈ Finset.Ico a c, agnosticGrowthFactor S j := by
  rw [← Finset.prod_Ico_consecutive _ hab hbc]
  exact le_mul_of_one_le_left (prod_agnosticGrowthFactor_pos S b c).le
    (one_le_prod_agnosticGrowthFactor S a b)

/-- One-step Frobenius error recurrence with the exact amplification factor
`agnosticGrowthFactor S k = 3 + 2 λ_k* / 𝒯_k` when `‖Σ_k - Σ_k*‖_F ≤ (1 / 4) 𝒯_k` and
`‖δ_k‖₂ ≤ 3 / 20`:
`‖Σ_{k+1} - Σ_{k+1}*‖_F ≤ (3 + 2 λ_k* / 𝒯_k) ‖Σ_k - Σ_k*‖_F + 5 λ_k* ‖δ_k‖₂`. -/
theorem frobNorm_empiricalDeflation_sub_idealDeflation_succ_le_growthFactor {d : ℕ}
    (S : SpectrumSetup d) (v : ℕ → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k < d)
    (hΔ : frobNorm (empiricalDeflation S.sigma v k - idealDeflation S k) ≤
      (1 / 4 : ℝ) * S.eigengap ⟨k, hk⟩)
    (hδ : ‖empiricalPcaError S v k‖ ≤ (3 / 20 : ℝ)) :
    frobNorm (empiricalDeflation S.sigma v (k + 1) - idealDeflation S (k + 1)) ≤
      agnosticGrowthFactor S k *
        frobNorm (empiricalDeflation S.sigma v k - idealDeflation S k) +
      5 * S.lamStar ⟨k, hk⟩ * ‖empiricalPcaError S v k‖ := by
  have hu : ‖empiricalTopEigenvector S v k‖ = 1 := norm_empiricalTopEigenvector S v hk
  have huStar : ‖S.uStar ⟨k, hk⟩‖ = 1 := S.uStar.orthonormal.1 ⟨k, hk⟩
  have hraw := frobNorm_deflate_sub_ideal_succ_le_raw S v hk
    (toEuclideanLin_empiricalTopEigenvector S v hk) hu
  dsimp only at hraw
  rw [← empiricalPcaError_def S v k,
    frobNorm_rankOne_self_sub_eq_sqrt_two_mul_sinTheta hu huStar] at hraw
  set Δ := frobNorm (empiricalDeflation S.sigma v k - idealDeflation S k)
  set δ := ‖empiricalPcaError S v k‖
  have hΔ0 : 0 ≤ Δ := frobNorm_nonneg _; have hδ0 : 0 ≤ δ := norm_nonneg _
  have hlam : 0 ≤ S.lamStar ⟨k, hk⟩ := S.lamStar_nonneg ⟨k, hk⟩
  have hsin := sinTheta_empiricalTopEigenvector_uStar_le S v hk hΔ
  have hrank : S.lamStar ⟨k, hk⟩ *
      (Real.sqrt 2 * Real.sqrt (1 - ⟪S.uStar ⟨k, hk⟩, empiricalTopEigenvector S v k⟫ ^ 2)) ≤
        (2 * S.lamStar ⟨k, hk⟩ / S.eigengap ⟨k, hk⟩) * Δ := by
    have hsqrt2 : Real.sqrt 2 ≤ (3 / 2 : ℝ) := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
    have h1 := mul_le_mul hsqrt2 hsin (Real.sqrt_nonneg _) (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left h1 hlam
    have heq : S.lamStar ⟨k, hk⟩ * ((3 / 2 : ℝ) * ((4 / (3 * S.eigengap ⟨k, hk⟩)) * Δ)) =
        (2 * S.lamStar ⟨k, hk⟩ / S.eigengap ⟨k, hk⟩) * Δ := by ring
    linarith
  have hvk_sq : ‖v k‖ ^ 2 ≤ (23 / 20 : ℝ) ^ 2 := by
    have h1 : ‖v k‖ ≤ 1 + δ := by
      rw [← empiricalTopEigenvector_add_empiricalPcaError S v k]
      simpa [hu] using norm_add_le (empiricalTopEigenvector S v k) (empiricalPcaError S v k)
    exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
  have hfac : (2 + δ) * (1 + ‖v k‖ ^ 2) ≤ 5 := by
    calc (2 + δ) * (1 + ‖v k‖ ^ 2)
        ≤ (2 + (3 / 20 : ℝ)) * (1 + (23 / 20 : ℝ) ^ 2) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
      _ ≤ 5 := by norm_num
  have h1 : 0 ≤ (S.lamStar ⟨k, hk⟩ + Δ) * δ := mul_nonneg (by linarith) hδ0
  have hpert : (S.lamStar ⟨k, hk⟩ + Δ) * δ * (2 + δ) * (1 + ‖v k‖ ^ 2) ≤
      5 * (S.lamStar ⟨k, hk⟩ + Δ) * δ := by
    calc (S.lamStar ⟨k, hk⟩ + Δ) * δ * (2 + δ) * (1 + ‖v k‖ ^ 2)
        = ((S.lamStar ⟨k, hk⟩ + Δ) * δ) * ((2 + δ) * (1 + ‖v k‖ ^ 2)) := by ring
      _ ≤ ((S.lamStar ⟨k, hk⟩ + Δ) * δ) * 5 := mul_le_mul_of_nonneg_left hfac h1
      _ = 5 * (S.lamStar ⟨k, hk⟩ + Δ) * δ := by ring
  rw [agnosticGrowthFactor_of_lt S hk]
  have hgrow : 3 * Δ + (2 * S.lamStar ⟨k, hk⟩ / S.eigengap ⟨k, hk⟩) * Δ =
      (3 + 2 * S.lamStar ⟨k, hk⟩ / S.eigengap ⟨k, hk⟩) * Δ := by ring
  linarith [mul_le_mul_of_nonneg_left hδ hΔ0]

/-- Under the cumulative small-error requirement across the first `K ≤ d` components, each
sub-routine error `‖δ_{k'}‖` with `k' + 1 < K` is at most `1 / 20`. -/
theorem norm_empiricalPcaError_le_one_twentieth_of_requirement {d K : ℕ} (S : SpectrumSetup d)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) (hK : K ≤ d)
    (hreq : ∀ k < K,
      ∑ k' ∈ Finset.range k,
        (if hk' : k' < d then S.lamStar ⟨k', hk'⟩ else 0) * ‖empiricalPcaError S v k'‖ *
          (∏ j ∈ Finset.Ico (k' + 1) k, agnosticGrowthFactor S j) ≤
        (1 / 20 : ℝ) * S.minEigengap K)
    {k' : ℕ} (hk'K : k' + 1 < K) :
    ‖empiricalPcaError S v k'‖ ≤ (1 / 20 : ℝ) := by
  have hk'lt : k' < K := Nat.lt_of_succ_lt hk'K
  have hk'd : k' < d := lt_of_lt_of_le hk'lt hK
  have hstep := hreq (k' + 1) hk'K
  have hsingle : (if h : k' < d then S.lamStar ⟨k', h⟩ else 0) * ‖empiricalPcaError S v k'‖ *
      (∏ j ∈ Finset.Ico (k' + 1) (k' + 1), agnosticGrowthFactor S j) ≤
        ∑ i ∈ Finset.range (k' + 1),
          (if hi : i < d then S.lamStar ⟨i, hi⟩ else 0) * ‖empiricalPcaError S v i‖ *
            (∏ j ∈ Finset.Ico (i + 1) (k' + 1), agnosticGrowthFactor S j) := by
    refine Finset.single_le_sum
      (f := fun i ↦ (if hi : i < d then S.lamStar ⟨i, hi⟩ else 0) * ‖empiricalPcaError S v i‖ *
        (∏ j ∈ Finset.Ico (i + 1) (k' + 1), agnosticGrowthFactor S j))
      (fun i _ ↦ mul_nonneg (mul_nonneg ?_ (norm_nonneg _))
        (prod_agnosticGrowthFactor_pos S (i + 1) (k' + 1)).le)
      (Finset.mem_range.mpr (Nat.lt_succ_self k'))
    split_ifs with hi; exacts [S.lamStar_nonneg ⟨i, hi⟩, le_rfl]
  simp only [hk'd, dite_true, Finset.Ico_self, Finset.prod_empty, mul_one] at hsingle
  have hmin := S.minEigengap_le_lamStar (j := ⟨k', hk'd⟩) hk'lt
  have hle : S.lamStar ⟨k', hk'd⟩ * ‖empiricalPcaError S v k'‖ ≤
      (1 / 20 : ℝ) * S.lamStar ⟨k', hk'd⟩ := by linarith [hsingle.trans hstep]
  exact le_of_mul_le_mul_left (hle.trans_eq (mul_comm _ _)) (S.lamStar_pos ⟨k', hk'd⟩)

/-- Matrix Frobenius error propagation bound across the first `K ≤ d` deflation matrices under the
cumulative small-error condition: for all `k < K`,
`‖Σ_k - Σ_k*‖_F ≤ 5 ∑_{k' < k} λ_{k'}* ‖δ_{k'}‖ ∏_{j = k'+1}^{k-1} (3 + 2 λ_j* / 𝒯_j)`
and `‖Σ_k - Σ_k*‖_F ≤ (1 / 4) 𝒯_{K,min}`. -/
theorem agnostic_deflation_matrix_error_bound {d K : ℕ} (S : SpectrumSetup d)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) (hK : K ≤ d)
    (hreq : ∀ k < K,
      ∑ k' ∈ Finset.range k,
        (if hk' : k' < d then S.lamStar ⟨k', hk'⟩ else 0) * ‖empiricalPcaError S v k'‖ *
          (∏ j ∈ Finset.Ico (k' + 1) k, agnosticGrowthFactor S j) ≤
        (1 / 20 : ℝ) * S.minEigengap K) :
    ∀ k < K,
      frobNorm (empiricalDeflation S.sigma v k - idealDeflation S k) ≤
        5 * ∑ k' ∈ Finset.range k,
          (if hk' : k' < d then S.lamStar ⟨k', hk'⟩ else 0) * ‖empiricalPcaError S v k'‖ *
            (∏ j ∈ Finset.Ico (k' + 1) k, agnosticGrowthFactor S j) ∧
      frobNorm (empiricalDeflation S.sigma v k - idealDeflation S k) ≤
        (1 / 4 : ℝ) * S.minEigengap K := by
  intro k; induction k with
  | zero =>
    intro _
    simp only [empiricalDeflation_zero, idealDeflation_zero, sub_self, frobNorm_zero,
      Finset.range_zero, Finset.sum_empty, mul_zero, le_refl, true_and]
    exact mul_nonneg (by norm_num) (S.minEigengap_nonneg K)
  | succ k ih =>
    intro hk1
    have hkK : k < K := Nat.lt_of_succ_lt hk1
    have hkd : k < d := lt_of_lt_of_le hkK hK
    obtain ⟨hsum_k, hquarter_k⟩ := ih hkK
    have hgap_k : frobNorm (empiricalDeflation S.sigma v k - idealDeflation S k) ≤
        (1 / 4 : ℝ) * S.eigengap ⟨k, hkd⟩ :=
      hquarter_k.trans
        (mul_le_mul_of_nonneg_left (S.minEigengap_le_eigengap (j := ⟨k, hkd⟩) hkK) (by norm_num))
    have hδ_k : ‖empiricalPcaError S v k‖ ≤ (3 / 20 : ℝ) :=
      (norm_empiricalPcaError_le_one_twentieth_of_requirement S v hK hreq hk1).trans (by norm_num)
    have hstep1 :=
      frobNorm_empiricalDeflation_sub_idealDeflation_succ_le_growthFactor S v hkd hgap_k hδ_k
    have hstep2 : frobNorm (empiricalDeflation S.sigma v (k + 1) - idealDeflation S (k + 1)) ≤
        5 * ∑ k' ∈ Finset.range (k + 1),
          (if hk' : k' < d then S.lamStar ⟨k', hk'⟩ else 0) * ‖empiricalPcaError S v k'‖ *
            (∏ j ∈ Finset.Ico (k' + 1) (k + 1), agnosticGrowthFactor S j) := by
      have hmul_sum := mul_le_mul_of_nonneg_left hsum_k (agnosticGrowthFactor_nonneg S k)
      have hcomb : frobNorm (empiricalDeflation S.sigma v (k + 1) - idealDeflation S (k + 1)) ≤
          agnosticGrowthFactor S k *
            (5 * ∑ k' ∈ Finset.range k,
              (if hk' : k' < d then S.lamStar ⟨k', hk'⟩ else 0) * ‖empiricalPcaError S v k'‖ *
                (∏ j ∈ Finset.Ico (k' + 1) k, agnosticGrowthFactor S j)) +
          5 * (if hk' : k < d then S.lamStar ⟨k, hk'⟩ else 0) * ‖empiricalPcaError S v k‖ := by
        simp only [hkd, dite_true]; linarith
      refine hcomb.trans_eq ?_
      rw [Finset.sum_range_succ, mul_add]
      congr 1
      · rw [← mul_assoc, mul_comm (agnosticGrowthFactor S k) 5, mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k' hk' ↦ ?_
        rw [Finset.prod_Ico_succ_top (Nat.succ_le_of_lt (Finset.mem_range.mp hk'))]; ring
      · simp only [Finset.Ico_self, Finset.prod_empty, mul_one]; ring
    exact ⟨hstep2, by linarith [hreq (k + 1) hk1]⟩

/-- **Sub-routine Agnostic Error Propagation for Hotelling's Deflation**: under the standing
spectral setup `S : SpectrumSetup d` with `K ≤ d`, if the cumulative sub-routine errors satisfy
`∑_{k' < k} λ_{k'}* ‖δ_{k'}‖ ∏_{j = k'+1}^{k-1} (3 + 2 λ_j* / 𝒯_j) ≤ (1 / 20) 𝒯_{K,min}` for all
`k < K`, then for every component `k < K` (`hk : k < d`),
`‖v_k - u_k*‖₂ ≤ ‖u_k - u_k*‖₂ + ‖δ_k‖₂`
`≤ 5 ∑_{k' ≤ k} (λ_{k'}* / λ_k*) ‖δ_{k'}‖₂ ∏_{j = k'+1}^k (3 + 2 λ_j* / 𝒯_j)`. -/
theorem agnostic_deflation_error_bound {d K : ℕ} (S : SpectrumSetup d)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) (hK : K ≤ d)
    (hreq : ∀ k < K,
      ∑ k' ∈ Finset.range k,
        (if hk' : k' < d then S.lamStar ⟨k', hk'⟩ else 0) * ‖empiricalPcaError S v k'‖ *
          (∏ j ∈ Finset.Ico (k' + 1) k, agnosticGrowthFactor S j) ≤
        (1 / 20 : ℝ) * S.minEigengap K)
    {k : ℕ} (hkK : k < K) :
    let hk : k < d := lt_of_lt_of_le hkK hK
    ‖v k - S.uStar ⟨k, hk⟩‖ ≤
        ‖empiricalTopEigenvector S v k - S.uStar ⟨k, hk⟩‖ + ‖empiricalPcaError S v k‖ ∧
      ‖empiricalTopEigenvector S v k - S.uStar ⟨k, hk⟩‖ + ‖empiricalPcaError S v k‖ ≤
        5 * ∑ k' ∈ Finset.range (k + 1),
          ((if hk' : k' < d then S.lamStar ⟨k', hk'⟩ else 0) / S.lamStar ⟨k, hk⟩) *
            ‖empiricalPcaError S v k'‖ *
            (∏ j ∈ Finset.Ico (k' + 1) (k + 1), agnosticGrowthFactor S j) := by
  intro hk
  refine ⟨norm_sub_uStar_le_add_norm_empiricalPcaError S v hk, ?_⟩
  obtain ⟨hmat_sum, hmat_quarter⟩ := agnostic_deflation_matrix_error_bound S v hK hreq k hkK
  have hgap_k : frobNorm (empiricalDeflation S.sigma v k - idealDeflation S k) ≤
      (1 / 4 : ℝ) * S.eigengap ⟨k, hk⟩ :=
    hmat_quarter.trans
      (mul_le_mul_of_nonneg_left (S.minEigengap_le_eigengap (j := ⟨k, hk⟩) hkK) (by norm_num))
  have hu_diff := norm_empiricalTopEigenvector_sub_uStar_le S v hk hgap_k
  have hgap_pos : 0 < S.eigengap ⟨k, hk⟩ := S.eigengap_pos ⟨k, hk⟩
  have hlam_pos : 0 < S.lamStar ⟨k, hk⟩ := S.lamStar_pos ⟨k, hk⟩
  have hcoef : 2 / S.eigengap ⟨k, hk⟩ ≤ agnosticGrowthFactor S k / S.lamStar ⟨k, hk⟩ := by
    have heq : agnosticGrowthFactor S k / S.lamStar ⟨k, hk⟩ =
        3 / S.lamStar ⟨k, hk⟩ + 2 / S.eigengap ⟨k, hk⟩ := by
      rw [agnosticGrowthFactor_of_lt S hk]; field_simp [hlam_pos.ne', hgap_pos.ne']
    linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 3) hlam_pos.le]
  have h1 : ‖empiricalTopEigenvector S v k - S.uStar ⟨k, hk⟩‖ ≤
      (agnosticGrowthFactor S k / S.lamStar ⟨k, hk⟩) *
        (5 * ∑ k' ∈ Finset.range k,
          (if hk' : k' < d then S.lamStar ⟨k', hk'⟩ else 0) * ‖empiricalPcaError S v k'‖ *
            (∏ j ∈ Finset.Ico (k' + 1) k, agnosticGrowthFactor S j)) :=
    hu_diff.trans (mul_le_mul hcoef hmat_sum (frobNorm_nonneg _)
      (div_nonneg (agnosticGrowthFactor_nonneg S k) hlam_pos.le))
  have h1_eq : (agnosticGrowthFactor S k / S.lamStar ⟨k, hk⟩) *
      (5 * ∑ k' ∈ Finset.range k,
        (if hk' : k' < d then S.lamStar ⟨k', hk'⟩ else 0) * ‖empiricalPcaError S v k'‖ *
          (∏ j ∈ Finset.Ico (k' + 1) k, agnosticGrowthFactor S j)) =
      5 * ∑ k' ∈ Finset.range k,
        ((if hk' : k' < d then S.lamStar ⟨k', hk'⟩ else 0) / S.lamStar ⟨k, hk⟩) *
          ‖empiricalPcaError S v k'‖ *
          (∏ j ∈ Finset.Ico (k' + 1) (k + 1), agnosticGrowthFactor S j) := by
    rw [← mul_assoc, mul_comm (agnosticGrowthFactor S k / S.lamStar ⟨k, hk⟩) 5,
      mul_assoc, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun k' hk' ↦ ?_
    rw [Finset.prod_Ico_succ_top (Nat.succ_le_of_lt (Finset.mem_range.mp hk'))]; ring
  have h2 : ‖empiricalPcaError S v k‖ ≤
      5 * (((if hk' : k < d then S.lamStar ⟨k, hk'⟩ else 0) / S.lamStar ⟨k, hk⟩) *
        ‖empiricalPcaError S v k‖ *
        (∏ j ∈ Finset.Ico (k + 1) (k + 1), agnosticGrowthFactor S j)) := by
    simp only [hk, dite_true, div_self hlam_pos.ne', one_mul, Finset.Ico_self,
      Finset.prod_empty, mul_one]
    linarith [norm_nonneg (empiricalPcaError S v k)]
  rw [Finset.sum_range_succ, mul_add]
  linarith [h1, h1_eq, h2]

/-- Pointwise sufficient condition for the cumulative small-error hypothesis of
`agnostic_deflation_error_bound`: if `0 < K`, `K ≤ d`, and for all `k' < K`,
`‖δ_{k'}‖ ≤ (𝒯_{K,min} / (20 K)) * (∏_{j = k'+1}^{K-2} (3 + 2 λ_j* / 𝒯_j))⁻¹`,
then the cumulative requirement holds for all `k < K`. -/
theorem agnostic_requirement_of_pointwise_bound {d K : ℕ} (S : SpectrumSetup d)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) (hKpos : 0 < K) (hK : K ≤ d)
    (hpt : ∀ k' < K,
      ‖empiricalPcaError S v k'‖ ≤
        (S.minEigengap K / (20 * (K : ℝ))) *
          (∏ j ∈ Finset.Ico (k' + 1) (K - 1), agnosticGrowthFactor S j)⁻¹) :
    ∀ k < K,
      ∑ k' ∈ Finset.range k,
        (if hk' : k' < d then S.lamStar ⟨k', hk'⟩ else 0) *
          ‖empiricalPcaError S v k'‖ *
          (∏ j ∈ Finset.Ico (k' + 1) k, agnosticGrowthFactor S j) ≤
        (1 / 20 : ℝ) * S.minEigengap K := by
  intro k hkK
  have hk_le : k ≤ K - 1 := Nat.le_sub_one_of_lt hkK
  have hterm_le : ∀ k' ∈ Finset.range k,
      (if hk' : k' < d then S.lamStar ⟨k', hk'⟩ else 0) *
          ‖empiricalPcaError S v k'‖ *
          (∏ j ∈ Finset.Ico (k' + 1) k, agnosticGrowthFactor S j) ≤
        S.minEigengap K / (20 * (K : ℝ)) := by
    intro k' hk'
    have hk'k : k' < k := Finset.mem_range.mp hk'
    have hk'K : k' < K := lt_trans hk'k hkK
    have hk'd : k' < d := lt_of_lt_of_le hk'K hK
    have hlam_le : (if h : k' < d then S.lamStar ⟨k', h⟩ else 0) ≤ 1 := by
      simp only [hk'd, dite_true]
      exact S.lamStar_le_one ⟨k', hk'd⟩
    have hprod_le :
        (∏ j ∈ Finset.Ico (k' + 1) k, agnosticGrowthFactor S j) ≤
          ∏ j ∈ Finset.Ico (k' + 1) (K - 1), agnosticGrowthFactor S j :=
      prod_agnosticGrowthFactor_le_of_le S (Nat.succ_le_of_lt hk'k) hk_le
    have hprod_pos : 0 < ∏ j ∈ Finset.Ico (k' + 1) (K - 1), agnosticGrowthFactor S j :=
      prod_agnosticGrowthFactor_pos S (k' + 1) (K - 1)
    calc (if hk' : k' < d then S.lamStar ⟨k', hk'⟩ else 0) *
            ‖empiricalPcaError S v k'‖ *
            (∏ j ∈ Finset.Ico (k' + 1) k, agnosticGrowthFactor S j)
        ≤ 1 * ((S.minEigengap K / (20 * (K : ℝ))) *
            (∏ j ∈ Finset.Ico (k' + 1) (K - 1), agnosticGrowthFactor S j)⁻¹) *
            (∏ j ∈ Finset.Ico (k' + 1) (K - 1), agnosticGrowthFactor S j) := by
          refine mul_le_mul (mul_le_mul hlam_le (hpt k' hk'K) (norm_nonneg _) zero_le_one)
            hprod_le (prod_agnosticGrowthFactor_pos S (k' + 1) k).le ?_
          exact mul_nonneg zero_le_one (mul_nonneg
            (div_nonneg (S.minEigengap_nonneg K) (by positivity))
            (inv_nonneg.mpr hprod_pos.le))
      _ = S.minEigengap K / (20 * (K : ℝ)) := by
          rw [one_mul, mul_assoc, inv_mul_cancel₀ hprod_pos.ne', mul_one]
  calc ∑ k' ∈ Finset.range k,
        (if hk' : k' < d then S.lamStar ⟨k', hk'⟩ else 0) *
          ‖empiricalPcaError S v k'‖ *
          (∏ j ∈ Finset.Ico (k' + 1) k, agnosticGrowthFactor S j)
      ≤ ∑ _k' ∈ Finset.range k, (S.minEigengap K / (20 * (K : ℝ))) :=
        Finset.sum_le_sum hterm_le
    _ = (k : ℝ) * (S.minEigengap K / (20 * (K : ℝ))) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (K : ℝ) * (S.minEigengap K / (20 * (K : ℝ))) := by
        refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkK.le) ?_
        exact div_nonneg (S.minEigengap_nonneg K) (by positivity)
    _ = (1 / 20 : ℝ) * S.minEigengap K := by
        have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hKpos.ne'
        field_simp [hK_ne]

/-- Power-law spectrum specialization of the growth factor: for 1-based index `J ≥ 1` with
eigenvalue `λ_J = 1 / J` and eigengap `𝒯_J = 1 / J - 1 / (J + 1) = 1 / (J (J + 1))`, the
amplification factor `3 + 2 λ_J / 𝒯_J` simplifies to `3 + 2 (J + 1)`. -/
theorem powerLaw_agnosticGrowthFactor (J : ℕ) (hJ : 1 ≤ J) :
    let lam := (1 : ℝ) / (J : ℝ)
    let gap := (1 : ℝ) / ((J : ℝ) * ((J : ℝ) + 1))
    gap = (1 : ℝ) / (J : ℝ) - (1 : ℝ) / ((J : ℝ) + 1) ∧
      3 + 2 * lam / gap = 3 + 2 * ((J : ℝ) + 1) := by
  intro lam gap
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  have hJ1_pos : (0 : ℝ) < (J : ℝ) + 1 := by linarith
  dsimp [lam, gap]
  constructor
  · field_simp [hJ_pos.ne', hJ1_pos.ne']; ring
  · field_simp [hJ_pos.ne', hJ1_pos.ne']

/-- Per-summand accuracy characterization for the upper bound of `agnostic_deflation_error_bound`:
for `k' ≤ k` with `k < d`, a single summand
`5 (λ_{k'}* / λ_k*) ‖δ_{k'}‖ ∏_{j = k'+1}^k (3 + 2 λ_j* / 𝒯_j)` is at most `ε` if and only if
`‖δ_{k'}‖ ≤ (ε λ_k* / (5 λ_{k'}*)) * (∏_{j = k'+1}^k (3 + 2 λ_j* / 𝒯_j))⁻¹`. -/
theorem agnostic_summand_le_eps_iff {d : ℕ} (S : SpectrumSetup d)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) {k' k : ℕ} (hk'k : k' ≤ k) (hk : k < d) (ε : ℝ) :
    let hk' : k' < d := lt_of_le_of_lt hk'k hk
    5 * (S.lamStar ⟨k', hk'⟩ / S.lamStar ⟨k, hk⟩) * ‖empiricalPcaError S v k'‖ *
        (∏ j ∈ Finset.Ico (k' + 1) (k + 1), agnosticGrowthFactor S j) ≤ ε ↔
      ‖empiricalPcaError S v k'‖ ≤
        (ε * S.lamStar ⟨k, hk⟩ / (5 * S.lamStar ⟨k', hk'⟩)) *
          (∏ j ∈ Finset.Ico (k' + 1) (k + 1), agnosticGrowthFactor S j)⁻¹ := by
  intro hk'
  set P := ∏ j ∈ Finset.Ico (k' + 1) (k + 1), agnosticGrowthFactor S j
  have hP_pos : 0 < P := prod_agnosticGrowthFactor_pos S (k' + 1) (k + 1)
  have hlamk_pos : 0 < S.lamStar ⟨k, hk⟩ := S.lamStar_pos ⟨k, hk⟩
  have hlamk'_pos : 0 < S.lamStar ⟨k', hk'⟩ := S.lamStar_pos ⟨k', hk'⟩
  have hC_pos : 0 < 5 * (S.lamStar ⟨k', hk'⟩ / S.lamStar ⟨k, hk⟩) * P := by positivity
  have hlhs :
      5 * (S.lamStar ⟨k', hk'⟩ / S.lamStar ⟨k, hk⟩) * ‖empiricalPcaError S v k'‖ * P =
        ‖empiricalPcaError S v k'‖ *
          (5 * (S.lamStar ⟨k', hk'⟩ / S.lamStar ⟨k, hk⟩) * P) := by ring
  have hrhs :
      ε / (5 * (S.lamStar ⟨k', hk'⟩ / S.lamStar ⟨k, hk⟩) * P) =
        (ε * S.lamStar ⟨k, hk⟩ / (5 * S.lamStar ⟨k', hk'⟩)) * P⁻¹ := by
    field_simp [hlamk_pos.ne', hlamk'_pos.ne', hP_pos.ne']
  rw [hlhs, ← le_div_iff₀ hC_pos, hrhs]

/-- **Sufficient Sub-routine Accuracy Corollary**: if `0 < K`, `K ≤ d`, `0 < ε`, and for every step
`k' < K`,
`‖δ_{k'}‖₂ ≤ (min (ε λ_K*) 𝒯_{K,min} / (20 K)) * (∏_{j = k'+1}^{K-1} (3 + 2 λ_j* / 𝒯_j))⁻¹`,
then `‖v_k - u_k*‖₂ ≤ ε` for all `k < K`. -/
theorem agnostic_deflation_eps_accuracy_of_delta_bound {d K : ℕ} (S : SpectrumSetup d)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) (hKpos : 0 < K) (hK : K ≤ d) {ε : ℝ} (hε : 0 < ε)
    (hδ : ∀ k' < K,
      ‖empiricalPcaError S v k'‖ ≤
        (min (ε * S.lamStar ⟨K - 1, by omega⟩) (S.minEigengap K) / (20 * (K : ℝ))) *
          (∏ j ∈ Finset.Ico (k' + 1) K, agnosticGrowthFactor S j)⁻¹) :
    ∀ k (hkK : k < K), ‖v k - S.uStar ⟨k, lt_of_lt_of_le hkK hK⟩‖ ≤ ε := by
  have hpt : ∀ k' < K,
      ‖empiricalPcaError S v k'‖ ≤
        (S.minEigengap K / (20 * (K : ℝ))) *
          (∏ j ∈ Finset.Ico (k' + 1) (K - 1), agnosticGrowthFactor S j)⁻¹ := by
    intro k' hk'K
    refine (hδ k' hk'K).trans ?_
    have hinv :
        (∏ j ∈ Finset.Ico (k' + 1) K, agnosticGrowthFactor S j)⁻¹ ≤
          (∏ j ∈ Finset.Ico (k' + 1) (K - 1), agnosticGrowthFactor S j)⁻¹ :=
      (inv_le_inv₀ (prod_agnosticGrowthFactor_pos S (k' + 1) K)
        (prod_agnosticGrowthFactor_pos S (k' + 1) (K - 1))).mpr
        (prod_agnosticGrowthFactor_le_of_right_le S (k' + 1) (Nat.sub_le K 1))
    exact mul_le_mul (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)) hinv
      (inv_nonneg.mpr (prod_agnosticGrowthFactor_pos S (k' + 1) K).le)
      (div_nonneg (S.minEigengap_nonneg K) (by positivity))
  have hreq := agnostic_requirement_of_pointwise_bound S v hKpos hK hpt
  intro k hkK
  have hk : k < d := lt_of_lt_of_le hkK hK
  obtain ⟨h1, h2⟩ := agnostic_deflation_error_bound S v hK hreq hkK
  refine (h1.trans h2).trans ?_
  have hlamK_le_lamk : S.lamStar ⟨K - 1, by omega⟩ ≤ S.lamStar ⟨k, hk⟩ :=
    S.antitone_lamStar (Fin.mk_le_mk.mpr (by omega))
  have hlamk_pos : 0 < S.lamStar ⟨k, hk⟩ := S.lamStar_pos ⟨k, hk⟩
  have hmin_le :
      min (ε * S.lamStar ⟨K - 1, by omega⟩) (S.minEigengap K) ≤ ε * S.lamStar ⟨k, hk⟩ :=
    (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hlamK_le_lamk hε.le)
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hKpos.ne'
  have hterm_le : ∀ k' ∈ Finset.range (k + 1),
      ((if hk' : k' < d then S.lamStar ⟨k', hk'⟩ else 0) / S.lamStar ⟨k, hk⟩) *
          ‖empiricalPcaError S v k'‖ *
          (∏ j ∈ Finset.Ico (k' + 1) (k + 1), agnosticGrowthFactor S j) ≤
        ε / (20 * (K : ℝ)) := by
    intro k' hk'
    have hk'k1 : k' < k + 1 := Finset.mem_range.mp hk'
    have hk'K : k' < K := lt_of_lt_of_le hk'k1 hkK
    have hk'd : k' < d := lt_of_lt_of_le hk'K hK
    have hratio_le :
        (if h : k' < d then S.lamStar ⟨k', h⟩ else 0) / S.lamStar ⟨k, hk⟩ ≤
          1 / S.lamStar ⟨k, hk⟩ := by
      simp only [hk'd, dite_true]
      exact div_le_div_of_nonneg_right (S.lamStar_le_one ⟨k', hk'd⟩) hlamk_pos.le
    have hprod_le :
        (∏ j ∈ Finset.Ico (k' + 1) (k + 1), agnosticGrowthFactor S j) ≤
          ∏ j ∈ Finset.Ico (k' + 1) K, agnosticGrowthFactor S j :=
      prod_agnosticGrowthFactor_le_of_le S (Nat.succ_le_of_lt hk'k1) (Nat.succ_le_of_lt hkK)
    have hprod_pos : 0 < ∏ j ∈ Finset.Ico (k' + 1) K, agnosticGrowthFactor S j :=
      prod_agnosticGrowthFactor_pos S (k' + 1) K
    have hδ_k' : ‖empiricalPcaError S v k'‖ ≤
        (ε * S.lamStar ⟨k, hk⟩ / (20 * (K : ℝ))) *
          (∏ j ∈ Finset.Ico (k' + 1) K, agnosticGrowthFactor S j)⁻¹ := by
      refine (hδ k' hk'K).trans ?_
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hmin_le (by positivity))
        (inv_nonneg.mpr hprod_pos.le)
    calc ((if hk' : k' < d then S.lamStar ⟨k', hk'⟩ else 0) / S.lamStar ⟨k, hk⟩) *
            ‖empiricalPcaError S v k'‖ *
            (∏ j ∈ Finset.Ico (k' + 1) (k + 1), agnosticGrowthFactor S j)
        ≤ (1 / S.lamStar ⟨k, hk⟩) *
            ((ε * S.lamStar ⟨k, hk⟩ / (20 * (K : ℝ))) *
              (∏ j ∈ Finset.Ico (k' + 1) K, agnosticGrowthFactor S j)⁻¹) *
            (∏ j ∈ Finset.Ico (k' + 1) K, agnosticGrowthFactor S j) := by
          refine mul_le_mul
            (mul_le_mul hratio_le hδ_k' (norm_nonneg _) (div_nonneg zero_le_one hlamk_pos.le))
            hprod_le (prod_agnosticGrowthFactor_pos S (k' + 1) (k + 1)).le ?_
          exact mul_nonneg (div_nonneg zero_le_one hlamk_pos.le)
            (mul_nonneg (div_nonneg (mul_nonneg hε.le hlamk_pos.le) (by positivity))
              (inv_nonneg.mpr hprod_pos.le))
      _ = ε / (20 * (K : ℝ)) := by
          have hprod_ne : (∏ j ∈ Finset.Ico (k' + 1) K, agnosticGrowthFactor S j) ≠ 0 :=
            hprod_pos.ne'
          have hlamk_ne : S.lamStar ⟨k, hk⟩ ≠ 0 := hlamk_pos.ne'
          field_simp [hprod_ne, hlamk_ne, hK_ne]
  have hsum_le :
      ∑ k' ∈ Finset.range (k + 1),
        ((if hk' : k' < d then S.lamStar ⟨k', hk'⟩ else 0) / S.lamStar ⟨k, hk⟩) *
          ‖empiricalPcaError S v k'‖ *
          (∏ j ∈ Finset.Ico (k' + 1) (k + 1), agnosticGrowthFactor S j) ≤
      (K : ℝ) * (ε / (20 * (K : ℝ))) := by
    calc ∑ k' ∈ Finset.range (k + 1),
          ((if hk' : k' < d then S.lamStar ⟨k', hk'⟩ else 0) / S.lamStar ⟨k, hk⟩) *
            ‖empiricalPcaError S v k'‖ *
            (∏ j ∈ Finset.Ico (k' + 1) (k + 1), agnosticGrowthFactor S j)
        ≤ ∑ _k' ∈ Finset.range (k + 1), (ε / (20 * (K : ℝ))) :=
          Finset.sum_le_sum hterm_le
      _ = ((k + 1 : ℕ) : ℝ) * (ε / (20 * (K : ℝ))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K : ℝ) * (ε / (20 * (K : ℝ))) := by
          refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hkK)) ?_
          exact div_nonneg hε.le (by positivity)
  have hquarter : 5 * ((K : ℝ) * (ε / (20 * (K : ℝ)))) = ε / 4 := by
    field_simp [hK_ne]; ring
  linarith

private theorem log_agnosticGrowthFactor_le {d : ℕ} (S : SpectrumSetup d) (j : ℕ) :
    Real.log (agnosticGrowthFactor S j) ≤
      Real.log 3 +
        Real.log ((if hj : j < d then S.lamStar ⟨j, hj⟩ / S.eigengap ⟨j, hj⟩ else 0) + 1) := by
  have h1_pos : 0 < (if hj : j < d then S.lamStar ⟨j, hj⟩ / S.eigengap ⟨j, hj⟩ else 0) + 1 := by
    split_ifs with hj
    · linarith [div_pos (S.lamStar_pos ⟨j, hj⟩) (S.eigengap_pos ⟨j, hj⟩)]
    · norm_num
  rw [← Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) h1_pos.ne']
  refine Real.log_le_log (agnosticGrowthFactor_pos S j) ?_
  unfold agnosticGrowthFactor; split_ifs with hj
  · rw [mul_div_assoc]; linarith [div_pos (S.lamStar_pos ⟨j, hj⟩) (S.eigengap_pos ⟨j, hj⟩)]
  · norm_num

/-- **Iteration Complexity Lower Bound Corollary for Linearly Converging Sub-routines**: if the PCA
sub-routine achieves linear convergence `‖δ_{k'}‖₂ ≤ c₀ * (α k') ^ t` with `c₀ > 0` and
`0 < α k' < 1`, and the iteration count `t` satisfies the logarithmic lower bound for all `k' < K`,
then `‖v_k - u_k*‖₂ ≤ ε` for all `k < K`. -/
theorem agnostic_deflation_eps_accuracy_of_iteration_lower_bound {d K : ℕ} (S : SpectrumSetup d)
    (v : ℕ → EuclideanSpace ℝ (Fin d)) (hKpos : 0 < K) (hK : K ≤ d)
    {ε c₀ : ℝ} (hε : 0 < ε) (hc₀ : 0 < c₀) (α : ℕ → ℝ) (t : ℕ)
    (hα_pos : ∀ k' < K, 0 < α k') (hα_lt : ∀ k' < K, α k' < 1)
    (hconv : ∀ k' < K, ‖empiricalPcaError S v k'‖ ≤ c₀ * (α k') ^ t)
    (ht : ∀ k' < K,
      (Real.log (20 * c₀ * (K : ℝ) /
          min (ε * S.lamStar ⟨K - 1, by omega⟩) (S.minEigengap K)) +
        ∑ j ∈ Finset.Ico (k' + 1) K,
          (Real.log 3 +
            Real.log ((if hj : j < d then S.lamStar ⟨j, hj⟩ / S.eigengap ⟨j, hj⟩ else 0) + 1))) /
        Real.log ((α k')⁻¹) ≤ (t : ℝ)) :
    ∀ k (hkK : k < K), ‖v k - S.uStar ⟨k, lt_of_lt_of_le hkK hK⟩‖ ≤ ε := by
  refine agnostic_deflation_eps_accuracy_of_delta_bound S v hKpos hK hε fun k' hk'K ↦ ?_
  have hd : 0 < d := lt_of_lt_of_le hKpos hK
  set Mmin := min (ε * S.lamStar ⟨K - 1, by omega⟩) (S.minEigengap K)
  set P := ∏ j ∈ Finset.Ico (k' + 1) K, agnosticGrowthFactor S j
  have hMmin_pos : 0 < Mmin := lt_min (mul_pos hε (S.lamStar_pos _)) (S.minEigengap_pos hKpos hd)
  have hP_pos : 0 < P := prod_agnosticGrowthFactor_pos S (k' + 1) K
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr hKpos
  have hαk_pos : 0 < α k' := hα_pos k' hk'K
  have hlog_αinv_pos : 0 < Real.log ((α k')⁻¹) :=
    Real.log_pos (one_lt_inv₀ hαk_pos |>.mpr (hα_lt k' hk'K))
  have hlogP : Real.log P ≤
      ∑ j ∈ Finset.Ico (k' + 1) K,
        (Real.log 3 +
          Real.log ((if hj : j < d then S.lamStar ⟨j, hj⟩ / S.eigengap ⟨j, hj⟩ else 0) + 1)) := by
    dsimp [P]; rw [Real.log_prod fun j _ ↦ (agnosticGrowthFactor_pos S j).ne']
    exact Finset.sum_le_sum fun j _ ↦ log_agnosticGrowthFactor_le S j
  have h20_pos : 0 < 20 * c₀ * (K : ℝ) / Mmin := by positivity
  have hlog_lhs : Real.log ((20 * c₀ * (K : ℝ) / Mmin) * P) ≤ Real.log (((α k') ^ t)⁻¹) := by
    rw [Real.log_mul h20_pos.ne' hP_pos.ne', ← inv_pow, Real.log_pow]
    linarith [(div_le_iff₀ hlog_αinv_pos).mp (ht k' hk'K)]
  have hpow_pos : 0 < (α k') ^ t := pow_pos hαk_pos t
  have hexp_le : (20 * c₀ * (K : ℝ) / Mmin) * P ≤ ((α k') ^ t)⁻¹ :=
    (Real.log_le_log_iff (mul_pos h20_pos hP_pos) (inv_pos.mpr hpow_pos)).mp hlog_lhs
  have hpow_le : c₀ * (α k') ^ t ≤ (Mmin / (20 * (K : ℝ))) * P⁻¹ := by
    have h1 : (20 * c₀ * (K : ℝ) / Mmin) * P * (α k') ^ t ≤ 1 :=
      (mul_le_mul_of_nonneg_right hexp_le hpow_pos.le).trans_eq (inv_mul_cancel₀ hpow_pos.ne')
    have hmul := mul_le_mul_of_nonneg_right h1 hMmin_pos.le
    have heq : (20 * c₀ * (K : ℝ) / Mmin) * P * (α k') ^ t * Mmin =
        c₀ * (α k') ^ t * (20 * (K : ℝ) * P) := by field_simp [hMmin_pos.ne']
    have h2 : c₀ * (α k') ^ t * (20 * (K : ℝ) * P) ≤ Mmin := by linarith
    calc c₀ * (α k') ^ t
        ≤ Mmin / (20 * (K : ℝ) * P) := (le_div_iff₀ (by positivity)).mpr h2
      _ = (Mmin / (20 * (K : ℝ))) * P⁻¹ := by field_simp [hK_pos.ne', hP_pos.ne']
  exact (hconv k' hk'K).trans hpow_le

/-- **Pointwise Iteration Complexity Lower Bound for Linearly Converging Sub-routines**: if the
PCA sub-routine achieves linear convergence `‖δ_{k'}‖₂ ≤ c₀ * (α k') ^ t` with `c₀ > 0` and
`0 < α k' < 1`, and at each step `k' < K` the iteration count `t` satisfies the logarithmic lower
bound in terms of `min (ε * λ_{k'}*) 𝒯_{K,min}`, then `‖v_k - u_k*‖₂ ≤ ε` for all `k < K`. -/
theorem agnostic_deflation_eps_accuracy_of_iteration_lower_bound_pointwise {d K : ℕ}
    (S : SpectrumSetup d) (v : ℕ → EuclideanSpace ℝ (Fin d)) (hKpos : 0 < K) (hK : K ≤ d)
    {ε c₀ : ℝ} (hε : 0 < ε) (hc₀ : 0 < c₀) (α : ℕ → ℝ) (t : ℕ)
    (hα_pos : ∀ k' < K, 0 < α k') (hα_lt : ∀ k' < K, α k' < 1)
    (hconv : ∀ k' < K, ‖empiricalPcaError S v k'‖ ≤ c₀ * (α k') ^ t)
    (ht : ∀ k' (hk'K : k' < K),
      (2 * Real.log (max (20 * c₀) 1 * (K : ℝ) /
          min (ε * S.lamStar ⟨k', lt_of_lt_of_le hk'K hK⟩) (S.minEigengap K)) +
        ∑ j ∈ Finset.Ico (k' + 1) K,
          (Real.log 3 +
            Real.log ((if hj : j < d then S.lamStar ⟨j, hj⟩ / S.eigengap ⟨j, hj⟩ else 0) + 1))) /
        Real.log ((α k')⁻¹) ≤ (t : ℝ)) :
    ∀ k (hkK : k < K), ‖v k - S.uStar ⟨k, lt_of_lt_of_le hkK hK⟩‖ ≤ ε := by
  refine agnostic_deflation_eps_accuracy_of_iteration_lower_bound
    S v hKpos hK hε hc₀ α t hα_pos hα_lt hconv fun k' hk'K ↦ ?_
  have hd : 0 < d := lt_of_lt_of_le hKpos hK
  set m := min (ε * S.lamStar ⟨k', lt_of_lt_of_le hk'K hK⟩) (S.minEigengap K)
  set Mmin := min (ε * S.lamStar ⟨K - 1, by omega⟩) (S.minEigengap K)
  have hm_pos : 0 < m := lt_min (mul_pos hε (S.lamStar_pos _)) (S.minEigengap_pos hKpos hd)
  have hm_le_eps : m ≤ ε :=
    (min_le_left _ _).trans
      ((mul_le_mul_of_nonneg_left (S.lamStar_le_one _) hε.le).trans_eq (mul_one ε))
  have hm_le_lamK : m ≤ S.lamStar ⟨K - 1, by omega⟩ :=
    (min_le_right _ _).trans
      (S.minEigengap_le_lamStar (j := ⟨K - 1, by omega⟩) (Nat.sub_lt hKpos zero_lt_one))
  have hm_le_gap : m ≤ S.minEigengap K := min_le_right _ _
  have hm_le_one : m ≤ 1 := hm_le_gap.trans (S.minEigengap_le_one hKpos hd)
  have hm_sq_le_Mmin : m ^ 2 ≤ Mmin := by
    rw [sq]
    exact le_min (mul_le_mul hm_le_eps hm_le_lamK hm_pos.le hε.le)
      ((mul_le_mul hm_le_one hm_le_gap hm_pos.le zero_le_one).trans_eq (one_mul _))
  have h1_le : (1 : ℝ) ≤ max (20 * c₀) 1 * (K : ℝ) :=
    one_le_mul_of_one_le_of_one_le (le_max_right _ _) (by exact_mod_cast Nat.succ_le_of_lt hKpos)
  have hnum_le : 20 * c₀ * (K : ℝ) ≤ (max (20 * c₀) 1 * (K : ℝ)) ^ 2 := by
    rw [sq]; exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg K)).trans
      (le_mul_of_one_le_right (zero_le_one.trans h1_le) h1_le)
  have hquot_le : 20 * c₀ * (K : ℝ) / Mmin ≤ (max (20 * c₀) 1 * (K : ℝ) / m) ^ 2 := by
    rw [div_pow]
    exact (div_le_div_of_nonneg_left (by positivity) (pow_pos hm_pos 2) hm_sq_le_Mmin).trans
      (div_le_div_of_nonneg_right hnum_le (sq_nonneg m))
  have hMmin_pos : 0 < Mmin := lt_min (mul_pos hε (S.lamStar_pos _)) (S.minEigengap_pos hKpos hd)
  have hlog_le : Real.log (20 * c₀ * (K : ℝ) / Mmin) ≤
      2 * Real.log (max (20 * c₀) 1 * (K : ℝ) / m) := by
    refine (Real.log_le_log (by positivity) hquot_le).trans_eq ?_; simp [Real.log_pow]
  have hlog_αinv_nonneg : 0 ≤ Real.log ((α k')⁻¹) :=
    (Real.log_pos (one_lt_inv₀ (hα_pos k' hk'K) |>.mpr (hα_lt k' hk'K))).le
  exact (div_le_div_of_nonneg_right (by linarith) hlog_αinv_nonneg).trans (ht k' hk'K)

/-! ### Explicit Realization of Prescribed Error Sequences and Concrete 3D Non-Vacuity Witness -/

private noncomputable def empiricalStateWithError {d : ℕ} (S : SpectrumSetup d)
    (err : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → { M : Matrix (Fin d) (Fin d) ℝ // M.IsHermitian }
  | 0 => ⟨S.sigma, S.isHermitian_sigma⟩
  | k + 1 =>
      let prev := empiricalStateWithError S err k
      let u := if hk : k < d then
        alignedUnitVec (sortedEigenvectorBasis prev.2 ⟨0, Nat.zero_lt_of_lt hk⟩) (S.uStar ⟨k, hk⟩)
      else 0
      ⟨deflateStep prev.1 (u + err k), isHermitian_deflateStep prev.2 (u + err k)⟩

/-- An explicit sequence of approximate eigenvectors `v : ℕ → EuclideanSpace ℝ (Fin d)` realizing
any prescribed sequence of numerical PCA sub-routine error vectors
`empiricalPcaError S v k = err k`. -/
@[nolint defsWithUnderscore]
noncomputable def seqWithPcaError {d : ℕ} (S : SpectrumSetup d)
    (err : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  let prev := empiricalStateWithError S err k
  (if hk : k < d then
    alignedUnitVec (sortedEigenvectorBasis prev.2 ⟨0, Nat.zero_lt_of_lt hk⟩) (S.uStar ⟨k, hk⟩)
  else 0) + err k

private theorem empiricalDeflation_seqWithPcaError {d : ℕ} (S : SpectrumSetup d)
    (err : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    empiricalDeflation S.sigma (seqWithPcaError S err) k = (empiricalStateWithError S err k).1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [empiricalDeflation_succ, empiricalStateWithError]; dsimp only [seqWithPcaError]; rw [ih]

/-- For every step `k : ℕ` and any prescribed error vector sequence `err`, the numerical PCA
sub-routine error of `seqWithPcaError S err` at step `k` equals `err k`. -/
@[simp]
theorem empiricalPcaError_seqWithPcaError {d : ℕ} (S : SpectrumSetup d)
    (err : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    empiricalPcaError S (seqWithPcaError S err) k = err k := by
  have hbasis : ∀ {M₁ M₂ : Matrix (Fin d) (Fin d) ℝ} (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian),
      M₁ = M₂ → ∀ j, sortedEigenvectorBasis h₁ j = sortedEigenvectorBasis h₂ j := by
    rintro M _ h₁ h₂ rfl j; rfl
  rw [empiricalPcaError_def, seqWithPcaError, empiricalTopEigenvector]
  split_ifs with hk
  · rw [hbasis _ _ (empiricalDeflation_seqWithPcaError S err k).symm]
    exact add_sub_cancel_left _ (err k)
  · exact add_sub_cancel_left _ (err k)

private theorem exampleLamStarFinThree_zero : exampleLamStarFinThree 0 = 1 := rfl
private theorem exampleLamStarFinThree_one : exampleLamStarFinThree 1 = (1 / 2 : ℝ) := rfl
private theorem exampleLamStarFinThree_two : exampleLamStarFinThree 2 = (1 / 4 : ℝ) := rfl

/-- Evaluation of the eigengaps and minimum eigengap of `exampleSpectrumSetupFinThree`:
`𝒯_0 = 1 / 2`, `𝒯_1 = 1 / 4`, `𝒯_2 = 1 / 4`, and `𝒯_{2,min} = 1 / 4`. -/
theorem exampleSpectrumSetupFinThree_eigengap_values :
    exampleSpectrumSetupFinThree.eigengap 0 = (1 / 2 : ℝ) ∧
      exampleSpectrumSetupFinThree.eigengap 1 = (1 / 4 : ℝ) ∧
      exampleSpectrumSetupFinThree.eigengap 2 = (1 / 4 : ℝ) ∧
      exampleSpectrumSetupFinThree.minEigengap 2 = (1 / 4 : ℝ) := by
  have h0 : exampleSpectrumSetupFinThree.eigengap 0 = (1 / 2 : ℝ) := by
    rw [SpectrumSetup.eigengap_eq_sub_lamStarExt]
    change exampleSpectrumSetupFinThree.lamStar 0 -
      exampleSpectrumSetupFinThree.lamStarExt (1 : Fin 3).1 = (1 / 2 : ℝ)
    rw [exampleSpectrumSetupFinThree.lamStarExt_coe 1, exampleSpectrumSetupFinThree_lamStar,
      exampleLamStarFinThree_zero, exampleLamStarFinThree_one]; norm_num
  have h1 : exampleSpectrumSetupFinThree.eigengap 1 = (1 / 4 : ℝ) := by
    rw [SpectrumSetup.eigengap_eq_sub_lamStarExt]
    change exampleSpectrumSetupFinThree.lamStar 1 -
      exampleSpectrumSetupFinThree.lamStarExt (2 : Fin 3).1 = (1 / 4 : ℝ)
    rw [exampleSpectrumSetupFinThree.lamStarExt_coe 2, exampleSpectrumSetupFinThree_lamStar,
      exampleLamStarFinThree_one, exampleLamStarFinThree_two]; norm_num
  have h2 : exampleSpectrumSetupFinThree.eigengap 2 = (1 / 4 : ℝ) := by
    rw [SpectrumSetup.eigengap_eq_sub_lamStarExt,
      exampleSpectrumSetupFinThree.lamStarExt_of_le (by decide),
      exampleSpectrumSetupFinThree_lamStar, exampleLamStarFinThree_two]; norm_num
  refine ⟨h0, h1, h2, le_antisymm ?_ ?_⟩
  · exact exampleSpectrumSetupFinThree.minEigengap_le_eigengap (j := 1) (by decide) |>.trans_eq h1
  · have hdef : exampleSpectrumSetupFinThree.minEigengap 2 =
        if h : ∃ j : Fin 3, j.1 < 2 then
          (Finset.univ.filter (fun j : Fin 3 ↦ j.1 < 2)).inf'
            (let ⟨j, hj⟩ := h; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
            exampleSpectrumSetupFinThree.eigengap
        else 0 := rfl
    rw [hdef]; split_ifs with hex
    · rw [Finset.le_inf'_iff]; intro j hj; fin_cases j
      · change (1 / 4 : ℝ) ≤ exampleSpectrumSetupFinThree.eigengap 0; linarith
      · change (1 / 4 : ℝ) ≤ exampleSpectrumSetupFinThree.eigengap 1; linarith
      · rw [Finset.mem_filter] at hj; exact absurd hj.2 (by decide)
    · exact absurd ⟨0, by decide⟩ hex

/-- Joint intended-domain non-vacuity witness on `exampleSpectrumSetupFinThree` (`d = 3`, `K = 2`,
`ε = 1 / 10`): there exists an approximate eigenvector sequence `v` with strictly positive
numerical sub-routine errors `0 < ‖empiricalPcaError exampleSpectrumSetupFinThree v k‖` at every
step that jointly satisfies the cumulative hypothesis of `agnostic_deflation_error_bound` and the
pointwise hypothesis of `agnostic_deflation_eps_accuracy_of_delta_bound`, yielding
`‖v k - exampleSpectrumSetupFinThree.uStar ⟨k, _⟩‖ ≤ 1 / 10` for all `k < 2`. -/
theorem exampleSpectrumSetupFinThree_agnostic_witness :
    ∃ v : ℕ → EuclideanSpace ℝ (Fin 3),
      (∀ k < 2, 0 < ‖empiricalPcaError exampleSpectrumSetupFinThree v k‖) ∧
      (∀ k < 2,
        ∑ k' ∈ Finset.range k,
          (if hk' : k' < 3 then exampleSpectrumSetupFinThree.lamStar ⟨k', hk'⟩ else 0) *
            ‖empiricalPcaError exampleSpectrumSetupFinThree v k'‖ *
            (∏ j ∈ Finset.Ico (k' + 1) k,
              agnosticGrowthFactor exampleSpectrumSetupFinThree j) ≤
          (1 / 20 : ℝ) * exampleSpectrumSetupFinThree.minEigengap 2) ∧
      (∀ k' < 2,
        ‖empiricalPcaError exampleSpectrumSetupFinThree v k'‖ ≤
          (min ((1 / 10 : ℝ) * exampleSpectrumSetupFinThree.lamStar ⟨2 - 1, by omega⟩)
              (exampleSpectrumSetupFinThree.minEigengap 2) / (20 * (2 : ℝ))) *
            (∏ j ∈ Finset.Ico (k' + 1) 2,
              agnosticGrowthFactor exampleSpectrumSetupFinThree j)⁻¹) ∧
      (∀ k (hk : k < 2),
        ‖v k - exampleSpectrumSetupFinThree.uStar ⟨k, by omega⟩‖ ≤ (1 / 10 : ℝ)) := by
  let S := exampleSpectrumSetupFinThree
  let c : ℝ :=
    (min ((1 / 10 : ℝ) * S.lamStar ⟨1, by omega⟩) (S.minEigengap 2) / (20 * (2 : ℝ))) *
      (∏ j ∈ Finset.Ico 0 2, agnosticGrowthFactor S j)⁻¹
  let err : ℕ → EuclideanSpace ℝ (Fin 3) := fun _ ↦ c • S.uStar 0
  have hc_pos : 0 < c := mul_pos (div_pos (lt_min (mul_pos (by norm_num) (S.lamStar_pos 1))
    (S.minEigengap_pos (by omega) (by omega))) (by norm_num))
    (inv_pos.mpr (prod_agnosticGrowthFactor_pos S 0 2))
  have hδ_witness : ∀ k' < 2,
      ‖empiricalPcaError S (seqWithPcaError S err) k'‖ ≤
        (min ((1 / 10 : ℝ) * S.lamStar ⟨2 - 1, by omega⟩) (S.minEigengap 2) / (20 * (2 : ℝ))) *
          (∏ j ∈ Finset.Ico (k' + 1) 2, agnosticGrowthFactor S j)⁻¹ := by
    intro k' hk'; rw [empiricalPcaError_seqWithPcaError]; dsimp [err]
    rw [norm_smul, Real.norm_eq_abs, S.uStar.orthonormal.1 0, mul_one, abs_of_pos hc_pos]; dsimp [c]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (le_min (mul_nonneg (by norm_num)
      (S.lamStar_nonneg 1)) (S.minEigengap_nonneg 2)) (by norm_num))
    rw [inv_le_inv₀ (prod_agnosticGrowthFactor_pos S 0 2)
      (prod_agnosticGrowthFactor_pos S (k' + 1) 2)]
    exact prod_agnosticGrowthFactor_le_of_left_ge S (Nat.zero_le (k' + 1)) (Nat.succ_le_of_lt hk')
  have hpt_req : ∀ k' < 2, ‖empiricalPcaError S (seqWithPcaError S err) k'‖ ≤
      (S.minEigengap 2 / (20 * (2 : ℝ))) *
        (∏ j ∈ Finset.Ico (k' + 1) (2 - 1), agnosticGrowthFactor S j)⁻¹ := fun k' hk' ↦
    (hδ_witness k' hk').trans (mul_le_mul
      (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
      ((inv_le_inv₀ (prod_agnosticGrowthFactor_pos S (k' + 1) 2)
        (prod_agnosticGrowthFactor_pos S (k' + 1) 1)).mpr
        (prod_agnosticGrowthFactor_le_of_right_le S (k' + 1) (by omega)))
      (inv_nonneg.mpr (prod_agnosticGrowthFactor_pos S (k' + 1) 2).le)
      (div_nonneg (S.minEigengap_nonneg 2) (by norm_num)))
  refine ⟨seqWithPcaError S err, fun k _ ↦ ?_,
    agnostic_requirement_of_pointwise_bound S (seqWithPcaError S err) (by omega) (by omega) hpt_req,
    hδ_witness, fun k hk ↦ agnostic_deflation_eps_accuracy_of_delta_bound S (seqWithPcaError S err)
      (by omega) (by omega) (by norm_num : (0 : ℝ) < 1 / 10) hδ_witness k hk⟩
  rw [empiricalPcaError_seqWithPcaError]; dsimp [err]
  rw [norm_smul, Real.norm_eq_abs, S.uStar.orthonormal.1 0, mul_one]; exact abs_pos.mpr hc_pos.ne'

end Papers.arxiv_2310_04283
