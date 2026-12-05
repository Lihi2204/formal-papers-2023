module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicole Aretz, Peng Chen, Denise Degen,
   Karen Veroy, "A Greedy Sensor Selection Algorithm for Hyperparameterized Linear Bayesian
   Inverse Problems", arXiv:2301.12019, https://arxiv.org/abs/2301.12019. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12019.CholeskyGain

import Mathlib.Algebra.Order.Star.Real

/-!
# Generalized Eigenvalue Computation of Observability Coefficients

This module formalizes Section 4.2 of
*A Greedy Sensor Selection Algorithm for Hyperparameterized Linear Bayesian Inverse Problems*
(`arXiv:2301.12019`):

1. **Prior covariance eigendecomposition**: eigenvalues `priorEigenvalue` ordered decreasingly
   (`λ_pr^0 ≥ ... ≥ λ_pr^{M-1} > 0`), orthonormal eigenvectors `priorEigenvector` (`φ_j`),
   orthogonal eigenvector matrix `priorBasisMatrix` (`Uᵀ U = U Uᵀ = I`), diagonal eigenvalue
   matrix `priorDiagMatrix` (`D_pr`), spectral factorization `U D_pr Uᵀ = Σ_pr`, and prior norm
   identity `‖U c‖_{Σ_pr⁻¹}² = cᵀ D_pr⁻¹ c`.
2. **Symmetric generalized eigenvalue solver (`genMinEigenvalue`, `genMinEigenvector`)**: reduces
   `A c = λ R c` (with `A` symmetric positive semidefinite and `R` symmetric positive definite)
   to the symmetric congruence problem `(R⁻¹/² A R⁻¹/²) y = λ y`, establishing nonnegativity,
   generalized eigenvector attainment, and `sInf_{c ≠ 0} √((cᵀ A c) / (cᵀ R c)) = √λ_min`.
3. **Full-order observability generalized eigenvalue computation
   (`\eqref{eq:Bayes:Mallobservations}`, `\eqref{eq:Bayes:obscoef:comp}`, and Remark 4)**:
   constructs `obsEigenMatrix` (`M(θ)`) and proves `β_G(θ) = √λ_min` for
   `M(θ)ᵀ Σ_L⁻¹ M(θ) c_min = λ_min D_pr⁻¹ c_min`, as well as `β_{L|W}(θ) = √λ_min` when
   `D_pr⁻¹` is replaced by `stateGramMatrix` (`S(θ)`).
4. **Restricted surrogate observability (`Algorithm 3: SurrogateObservability`)**: restricts the
   parameter space to the first `N = min M K` prior eigenvectors `restrictedPriorSubspace` and
   computes `surrogateParamObsVal` (`β̃_{G, N}(θ)`) and `surrogateParamObsDir` (`u_min(θ)`),
   proving exact agreement with `paramObsCoefOnSubspace` and full `surrogateParamObsCoef` when
   `M ≤ K`.

## Main declarations

* `Papers.arxiv_2301_12019.priorEigenvalue`, `Papers.arxiv_2301_12019.priorEigenvector`,
  `Papers.arxiv_2301_12019.priorBasisMatrix`, `Papers.arxiv_2301_12019.priorDiagMatrix`,
  `Papers.arxiv_2301_12019.priorSpectral_eq`
* `Papers.arxiv_2301_12019.genMinEigenvalue`, `Papers.arxiv_2301_12019.genMinEigenvector`,
  `Papers.arxiv_2301_12019.genMinEigenvector_spec`,
  `Papers.arxiv_2301_12019.sInf_sqrt_rayleigh_eq`
* `Papers.arxiv_2301_12019.obsEigenMatrix`, `Papers.arxiv_2301_12019.obsEigenGram`,
  `Papers.arxiv_2301_12019.paramObsCoef_eq_sqrt_genMinEigenvalue`,
  `Papers.arxiv_2301_12019.exists_paramObsMinimizer_eigen`
* `Papers.arxiv_2301_12019.stateGramMatrix`,
  `Papers.arxiv_2301_12019.stateObsCoef_eq_sqrt_genMinEigenvalue`
* `Papers.arxiv_2301_12019.restrictedPriorSubspace`,
  `Papers.arxiv_2301_12019.surrogateParamObsVal`,
  `Papers.arxiv_2301_12019.surrogateParamObsDir`,
  `Papers.arxiv_2301_12019.surrogateParamObsChol`,
  `Papers.arxiv_2301_12019.surrogateParamObsDirChol`,
  `Papers.arxiv_2301_12019.surrogateParamObsVal_eq_full`,
  `Papers.arxiv_2301_12019.surrogateStateObsVal`,
  `Papers.arxiv_2301_12019.surrogateStateObsVal_eq_full`

## Source correspondence

* Section 4.2, equations `\eqref{eq:Bayes:Mallobservations}` and
  `\eqref{eq:Bayes:obscoef:comp}`, Remark 4, and Algorithm 3.

## Formalization Notes

* In `632_obsComp.tex` (Algorithm 3 `SurrogateObservability`, lines 46–52), the right-hand side
  matrix is written as the full-order state Gram matrix `S_{i,j} = ⟨x_θ(φ_i), x_θ(φ_j)⟩_X`
  rather than `D_pr⁻¹` (as required for `β̃_G(θ)` in Algorithm 4 line 40) or the reduced-order
  state Gram matrix `S̃_{i,j} = ⟨x̃_θ(φ_i), x̃_θ(φ_j)⟩_X` (for `β̃_{L|W}(θ)`). Both repaired
  restricted routines `surrogateParamObsVal` and `surrogateStateObsVal` are provided here.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2301_12019

/-! ### 1. Spectral Decomposition of Symmetric and Prior Covariance Matrices -/

section PriorSpectral

private noncomputable def eigPerm (M : ℕ) : Fin M ≃ Fin M :=
  (finCongr (Fintype.card_fin M)).symm.trans (Fintype.equivOfCardEq
    (by simp : Fintype.card (Fin (Fintype.card (Fin M))) = Fintype.card (Fin M)))

private lemma dotProduct_transpose_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin m → ℝ) (y : Fin n → ℝ) :
    (Aᵀ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (A *ᵥ y) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma dotProduct_quadratic_form {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) (c : Fin n → ℝ) :
    c ⬝ᵥ ((Mᵀ * A * M) *ᵥ c) = (M *ᵥ c) ⬝ᵥ (A *ᵥ (M *ᵥ c)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_comm c,
    dotProduct_transpose_mulVec, dotProduct_comm]

private lemma posSemidef_of_dotProduct_mulVec_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hherm : M.IsHermitian) (hnonneg : ∀ x : Fin n → ℝ, 0 ≤ x ⬝ᵥ (M *ᵥ x)) :
    M.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ ?_
  simpa using hnonneg x

private lemma posDef_of_dotProduct_mulVec_pos {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hherm : M.IsHermitian) (hpos : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (M *ᵥ x)) :
    M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun x hx ↦ ?_
  simpa using hpos x hx

private lemma isHermitian_transpose_mul_mul {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) :
    (Mᵀ * A * M).IsHermitian := by
  have hAsym : Aᵀ = A := by simpa using hA.eq
  rw [Matrix.IsHermitian]
  simp [Matrix.transpose_mul, Matrix.mul_assoc, hAsym]

private lemma sqrt_sq_div_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a ^ 2 / b ^ 2) = a / b := by
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq ha, Real.sqrt_sq hb]

variable {M : ℕ}

/-- Eigenvalues `λ^0 ≥ λ^1 ≥ ... ≥ λ^{M-1}` of a real symmetric matrix `S ∈ ℝ^{M × M}`. -/
noncomputable def hermEigenvalue {S : Matrix (Fin M) (Fin M) ℝ} (hS : S.IsHermitian)
    (j : Fin M) : ℝ :=
  hS.eigenvalues₀ ((finCongr (Fintype.card_fin M)).symm j)

theorem hermEigenvalue_def {S : Matrix (Fin M) (Fin M) ℝ} (hS : S.IsHermitian)
    (j : Fin M) :
    hermEigenvalue hS j = hS.eigenvalues₀ ((finCongr (Fintype.card_fin M)).symm j) := rfl

theorem hermEigenvalue_antitone {S : Matrix (Fin M) (Fin M) ℝ} (hS : S.IsHermitian) :
    Antitone (hermEigenvalue hS) := fun _ _ hij ↦ hS.eigenvalues₀_antitone hij

private lemma hermEigenvalue_eq_eigenvalues {S : Matrix (Fin M) (Fin M) ℝ} (hS : S.IsHermitian)
    (j : Fin M) :
    hermEigenvalue hS j = hS.eigenvalues (eigPerm M j) := by
  simp only [hermEigenvalue_def, Matrix.IsHermitian.eigenvalues, eigPerm,
    Equiv.trans_apply, Equiv.symm_apply_apply]

/-- Orthonormal eigenvectors `φ_0, ..., φ_{M-1} ∈ ℝ^M` of a real symmetric matrix `S`,
ordered so `S φ_j = (hermEigenvalue hS j) φ_j` with `hermEigenvalue hS` antitone. -/
noncomputable def hermEigenvector {S : Matrix (Fin M) (Fin M) ℝ} (hS : S.IsHermitian)
    (j : Fin M) : Fin M → ℝ :=
  ⇑(hS.eigenvectorBasis ((finCongr (Fintype.card_fin M)).symm.trans (Fintype.equivOfCardEq
    (by simp : Fintype.card (Fin (Fintype.card (Fin M))) = Fintype.card (Fin M))) j))

@[simp]
theorem hermEigenvector_dotProduct {S : Matrix (Fin M) (Fin M) ℝ} (hS : S.IsHermitian)
    (i j : Fin M) :
    hermEigenvector hS i ⬝ᵥ hermEigenvector hS j = if i = j then 1 else 0 := by
  have hortho := (orthonormal_iff_ite.mp hS.eigenvectorBasis.orthonormal)
    (eigPerm M j) (eigPerm M i)
  have hinner : ⟪hS.eigenvectorBasis (eigPerm M j), hS.eigenvectorBasis (eigPerm M i)⟫_ℝ =
      hermEigenvector hS i ⬝ᵥ hermEigenvector hS j := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, hermEigenvector]
    rfl
  rw [← hinner, hortho]
  simp only [(eigPerm M).apply_eq_iff_eq, eq_comm]

theorem hermEigenvector_ne_zero {S : Matrix (Fin M) (Fin M) ℝ} (hS : S.IsHermitian)
    (j : Fin M) :
    hermEigenvector hS j ≠ 0 := by
  intro h0
  have hdot := hermEigenvector_dotProduct hS j j
  simp [h0] at hdot

theorem mulVec_hermEigenvector {S : Matrix (Fin M) (Fin M) ℝ} (hS : S.IsHermitian)
    (j : Fin M) :
    S *ᵥ hermEigenvector hS j = hermEigenvalue hS j • hermEigenvector hS j := by
  rw [hermEigenvalue_eq_eigenvalues, hermEigenvector]
  exact hS.mulVec_eigenvectorBasis (eigPerm M j)

/-- Eigenvalues `λ_pr^0 ≥ λ_pr^1 ≥ ... ≥ λ_pr^{M-1} > 0` of a symmetric positive-definite prior
covariance matrix `Σ_pr ∈ ℝ^{M × M}`. -/
noncomputable def priorEigenvalue {SigmaPr : Matrix (Fin M) (Fin M) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (j : Fin M) : ℝ :=
  hermEigenvalue hSigmaPr.1 j

theorem priorEigenvalue_def {SigmaPr : Matrix (Fin M) (Fin M) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (j : Fin M) : priorEigenvalue hSigmaPr j =
      hSigmaPr.1.eigenvalues₀ ((finCongr (Fintype.card_fin M)).symm j) := rfl

theorem priorEigenvalue_pos {SigmaPr : Matrix (Fin M) (Fin M) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (j : Fin M) : 0 < priorEigenvalue hSigmaPr j :=
  eigenvalues₀_pos_of_posDef hSigmaPr ((finCongr (Fintype.card_fin M)).symm j)

theorem priorEigenvalue_antitone {SigmaPr : Matrix (Fin M) (Fin M) ℝ} (hSigmaPr : SigmaPr.PosDef) :
    Antitone (priorEigenvalue hSigmaPr) :=
  hermEigenvalue_antitone hSigmaPr.1

/-- Orthonormal eigenvectors `φ_0, ..., φ_{M-1} ∈ ℝ^M` of a symmetric positive-definite prior
covariance matrix `Σ_pr`. -/
noncomputable def priorEigenvector {SigmaPr : Matrix (Fin M) (Fin M) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (j : Fin M) : Fin M → ℝ :=
  hermEigenvector hSigmaPr.1 j

theorem priorEigenvector_def {SigmaPr : Matrix (Fin M) (Fin M) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (j : Fin M) : priorEigenvector hSigmaPr j = hermEigenvector hSigmaPr.1 j := rfl

@[simp]
theorem priorEigenvector_dotProduct {SigmaPr : Matrix (Fin M) (Fin M) ℝ}
    (hSigmaPr : SigmaPr.PosDef) (i j : Fin M) :
    priorEigenvector hSigmaPr i ⬝ᵥ priorEigenvector hSigmaPr j = if i = j then 1 else 0 :=
  hermEigenvector_dotProduct hSigmaPr.1 i j

theorem priorEigenvector_ne_zero {SigmaPr : Matrix (Fin M) (Fin M) ℝ}
    (hSigmaPr : SigmaPr.PosDef) (j : Fin M) :
    priorEigenvector hSigmaPr j ≠ 0 :=
  hermEigenvector_ne_zero hSigmaPr.1 j

theorem mulVec_priorEigenvector {SigmaPr : Matrix (Fin M) (Fin M) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (j : Fin M) :
    SigmaPr *ᵥ priorEigenvector hSigmaPr j =
      priorEigenvalue hSigmaPr j • priorEigenvector hSigmaPr j :=
  mulVec_hermEigenvector hSigmaPr.1 j

theorem inv_mulVec_priorEigenvector {SigmaPr : Matrix (Fin M) (Fin M) ℝ}
    (hSigmaPr : SigmaPr.PosDef) (j : Fin M) :
    SigmaPr⁻¹ *ᵥ priorEigenvector hSigmaPr j =
      (priorEigenvalue hSigmaPr j)⁻¹ • priorEigenvector hSigmaPr j := by
  have hmul : SigmaPr⁻¹ *ᵥ (SigmaPr *ᵥ priorEigenvector hSigmaPr j) =
      priorEigenvalue hSigmaPr j • (SigmaPr⁻¹ *ᵥ priorEigenvector hSigmaPr j) := by
    rw [mulVec_priorEigenvector hSigmaPr j, Matrix.mulVec_smul]
  have hinv : SigmaPr⁻¹ * SigmaPr = 1 :=
    Matrix.nonsing_inv_mul SigmaPr (Ne.isUnit hSigmaPr.det_pos.ne')
  rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] at hmul
  have hpos : priorEigenvalue hSigmaPr j ≠ 0 := (priorEigenvalue_pos hSigmaPr j).ne'
  calc SigmaPr⁻¹ *ᵥ priorEigenvector hSigmaPr j
      = (priorEigenvalue hSigmaPr j)⁻¹ •
          (priorEigenvalue hSigmaPr j • (SigmaPr⁻¹ *ᵥ priorEigenvector hSigmaPr j)) := by
          rw [smul_smul, inv_mul_cancel₀ hpos, one_smul]
    _ = (priorEigenvalue hSigmaPr j)⁻¹ • priorEigenvector hSigmaPr j := by rw [← hmul]

/-- Orthogonal eigenvector matrix `U = [φ_0, ..., φ_{M-1}] ∈ ℝ^{M × M}` of `Σ_pr`. -/
noncomputable def priorBasisMatrix {SigmaPr : Matrix (Fin M) (Fin M) ℝ}
    (hSigmaPr : SigmaPr.PosDef) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦ priorEigenvector hSigmaPr j i

theorem priorBasisMatrix_def {SigmaPr : Matrix (Fin M) (Fin M) ℝ}
    (hSigmaPr : SigmaPr.PosDef) :
    priorBasisMatrix hSigmaPr = Matrix.of fun i j ↦ priorEigenvector hSigmaPr j i := rfl

@[simp, grind =]
theorem priorBasisMatrix_apply {SigmaPr : Matrix (Fin M) (Fin M) ℝ}
    (hSigmaPr : SigmaPr.PosDef) (i j : Fin M) :
    priorBasisMatrix hSigmaPr i j = priorEigenvector hSigmaPr j i := rfl

theorem priorBasisMatrix_transpose_mul_self {SigmaPr : Matrix (Fin M) (Fin M) ℝ}
    (hSigmaPr : SigmaPr.PosDef) :
    (priorBasisMatrix hSigmaPr)ᵀ * priorBasisMatrix hSigmaPr = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, ← priorEigenvector_dotProduct hSigmaPr i j, dotProduct]
  simp

theorem priorBasisMatrix_mul_transpose {SigmaPr : Matrix (Fin M) (Fin M) ℝ}
    (hSigmaPr : SigmaPr.PosDef) :
    priorBasisMatrix hSigmaPr * (priorBasisMatrix hSigmaPr)ᵀ = 1 := by
  let _ := invertibleOfLeftInverse (priorBasisMatrix hSigmaPr) (priorBasisMatrix hSigmaPr)ᵀ
    (priorBasisMatrix_transpose_mul_self hSigmaPr)
  exact mul_invOf_self (priorBasisMatrix hSigmaPr)

theorem priorBasisMatrix_isUnit {SigmaPr : Matrix (Fin M) (Fin M) ℝ}
    (hSigmaPr : SigmaPr.PosDef) :
    IsUnit (priorBasisMatrix hSigmaPr) :=
  ⟨⟨priorBasisMatrix hSigmaPr, (priorBasisMatrix hSigmaPr)ᵀ,
    priorBasisMatrix_mul_transpose hSigmaPr, priorBasisMatrix_transpose_mul_self hSigmaPr⟩, rfl⟩

/-- Diagonal eigenvalue matrix `D_pr = diag(λ_pr^0, ..., λ_pr^{M-1})`. -/
noncomputable def priorDiagMatrix {SigmaPr : Matrix (Fin M) (Fin M) ℝ}
    (hSigmaPr : SigmaPr.PosDef) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal (priorEigenvalue hSigmaPr)

theorem priorDiagMatrix_def {SigmaPr : Matrix (Fin M) (Fin M) ℝ} (hSigmaPr : SigmaPr.PosDef) :
    priorDiagMatrix hSigmaPr = Matrix.diagonal (priorEigenvalue hSigmaPr) := rfl

theorem priorDiagMatrix_posDef {SigmaPr : Matrix (Fin M) (Fin M) ℝ}
    (hSigmaPr : SigmaPr.PosDef) :
    (priorDiagMatrix hSigmaPr).PosDef := by
  rw [priorDiagMatrix_def]
  exact Matrix.PosDef.diagonal (priorEigenvalue_pos hSigmaPr)

private lemma diagonal_inv_eq {n : ℕ} {d : Fin n → ℝ} (hd : ∀ j, d j ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun j ↦ (d j)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext j
  exact mul_inv_cancel₀ (hd j)

/-- Spectral factorization `U D_pr Uᵀ = Σ_pr` of the prior covariance matrix. -/
theorem priorSpectral_eq {SigmaPr : Matrix (Fin M) (Fin M) ℝ} (hSigmaPr : SigmaPr.PosDef) :
    priorBasisMatrix hSigmaPr * priorDiagMatrix hSigmaPr * (priorBasisMatrix hSigmaPr)ᵀ =
      SigmaPr := by
  have hmul : SigmaPr * priorBasisMatrix hSigmaPr =
      priorBasisMatrix hSigmaPr * priorDiagMatrix hSigmaPr := by
    ext i j
    have hv := congrFun (mulVec_priorEigenvector hSigmaPr j) i
    simp only [Matrix.mul_apply, priorBasisMatrix_apply, priorDiagMatrix_def,
      Matrix.diagonal_apply, mul_ite, mul_zero]
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hv
    simp [hv, mul_comm]
  calc priorBasisMatrix hSigmaPr * priorDiagMatrix hSigmaPr * (priorBasisMatrix hSigmaPr)ᵀ
      = (SigmaPr * priorBasisMatrix hSigmaPr) * (priorBasisMatrix hSigmaPr)ᵀ := by rw [hmul]
    _ = SigmaPr * (priorBasisMatrix hSigmaPr * (priorBasisMatrix hSigmaPr)ᵀ) := by
          rw [Matrix.mul_assoc]
    _ = SigmaPr * 1 := by rw [priorBasisMatrix_mul_transpose hSigmaPr]
    _ = SigmaPr := Matrix.mul_one SigmaPr

theorem priorBasisMatrix_mulVec {SigmaPr : Matrix (Fin M) (Fin M) ℝ}
    (hSigmaPr : SigmaPr.PosDef) (c : Fin M → ℝ) :
    priorBasisMatrix hSigmaPr *ᵥ c = ∑ j : Fin M, c j • priorEigenvector hSigmaPr j := by
  ext i
  simp only [Matrix.mulVec, dotProduct, priorBasisMatrix_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem priorBasisMatrix_mulVec_ne_zero_iff {SigmaPr : Matrix (Fin M) (Fin M) ℝ}
    (hSigmaPr : SigmaPr.PosDef) (c : Fin M → ℝ) :
    priorBasisMatrix hSigmaPr *ᵥ c ≠ 0 ↔ c ≠ 0 := by
  refine ⟨fun h hc ↦ h (by simp [hc]), fun hc h0 ↦ hc ?_⟩
  have h1 : (priorBasisMatrix hSigmaPr)ᵀ *ᵥ (priorBasisMatrix hSigmaPr *ᵥ c) = 0 := by
    rw [h0, Matrix.mulVec_zero]
  rw [Matrix.mulVec_mulVec, priorBasisMatrix_transpose_mul_self hSigmaPr, Matrix.one_mulVec] at h1
  exact h1

/-- Prior inner product in eigenvector coordinates:
`<U c₁, U c₂>_{Σ_pr⁻¹} = c₁ᵀ D_pr⁻¹ c₂`. -/
theorem priorInner_priorBasisMatrix_mulVec {SigmaPr : Matrix (Fin M) (Fin M) ℝ}
    (hSigmaPr : SigmaPr.PosDef) (c₁ c₂ : Fin M → ℝ) :
    priorInner SigmaPr (priorBasisMatrix hSigmaPr *ᵥ c₁) (priorBasisMatrix hSigmaPr *ᵥ c₂) =
      c₁ ⬝ᵥ ((priorDiagMatrix hSigmaPr)⁻¹ *ᵥ c₂) := by
  rw [priorInner_apply, priorBasisMatrix_mulVec, priorBasisMatrix_mulVec,
    Matrix.mulVec_sum, sum_dotProduct]
  rw [priorDiagMatrix_def, diagonal_inv_eq (fun j ↦ (priorEigenvalue_pos hSigmaPr j).ne')]
  have hterm : ∀ j : Fin M,
      (c₁ j • priorEigenvector hSigmaPr j) ⬝ᵥ
        ∑ i : Fin M, SigmaPr⁻¹ *ᵥ (c₂ i • priorEigenvector hSigmaPr i) =
      c₁ j * ((priorEigenvalue hSigmaPr j)⁻¹ * c₂ j) := by
    intro j
    rw [smul_dotProduct, dotProduct_sum]
    have hinner : ∑ i : Fin M,
        priorEigenvector hSigmaPr j ⬝ᵥ (SigmaPr⁻¹ *ᵥ (c₂ i • priorEigenvector hSigmaPr i)) =
        (priorEigenvalue hSigmaPr j)⁻¹ * c₂ j := by
      simp only [Matrix.mulVec_smul, inv_mulVec_priorEigenvector hSigmaPr, dotProduct_smul,
        smul_eq_mul, priorEigenvector_dotProduct hSigmaPr]
      simp [mul_comm]
    rw [hinner, smul_eq_mul]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
  simp [dotProduct, Matrix.mulVec_diagonal]

theorem sq_priorNorm_priorBasisMatrix_mulVec {SigmaPr : Matrix (Fin M) (Fin M) ℝ}
    (hSigmaPr : SigmaPr.PosDef) (c : Fin M → ℝ) :
    priorNorm SigmaPr (priorBasisMatrix hSigmaPr *ᵥ c) ^ 2 =
      c ⬝ᵥ ((priorDiagMatrix hSigmaPr)⁻¹ *ᵥ c) := by
  rw [sq_priorNorm hSigmaPr, priorInner_priorBasisMatrix_mulVec hSigmaPr c c]

end PriorSpectral

/-! ### 2. General Symmetric Generalized Eigenvalue Solver -/

section GeneralizedEigen

variable {m : ℕ}

/-- Symmetric positive-definite square root `R¹/²` of `R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ`.
-/
noncomputable def posDefSqrt {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hR : R.PosDef) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  priorBasisMatrix hR * Matrix.diagonal (fun j ↦ Real.sqrt (priorEigenvalue hR j)) *
    (priorBasisMatrix hR)ᵀ

/-- Symmetric positive-definite inverse square root `R⁻¹/²` of
`R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ`. -/
noncomputable def posDefInvSqrt {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hR : R.PosDef) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  priorBasisMatrix hR * Matrix.diagonal (fun j ↦ (Real.sqrt (priorEigenvalue hR j))⁻¹) *
    (priorBasisMatrix hR)ᵀ

theorem posDefSqrt_transpose {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hR : R.PosDef) : (posDefSqrt hR)ᵀ = posDefSqrt hR := by
  simp [posDefSqrt, Matrix.transpose_mul, Matrix.mul_assoc]

theorem posDefInvSqrt_transpose {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hR : R.PosDef) : (posDefInvSqrt hR)ᵀ = posDefInvSqrt hR := by
  simp [posDefInvSqrt, Matrix.transpose_mul, Matrix.mul_assoc]

theorem posDefSqrt_mul_self {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hR : R.PosDef) : posDefSqrt hR * posDefSqrt hR = R := by
  set U := priorBasisMatrix hR
  set S := Matrix.diagonal (fun j ↦ Real.sqrt (priorEigenvalue hR j))
  have hUTU : Uᵀ * U = 1 := priorBasisMatrix_transpose_mul_self hR
  have hSS : S * S = priorDiagMatrix hR := by
    rw [Matrix.diagonal_mul_diagonal, priorDiagMatrix_def]
    congr 1
    ext j
    exact Real.mul_self_sqrt (priorEigenvalue_pos hR j).le
  calc (U * S * Uᵀ) * (U * S * Uᵀ)
      = U * S * (Uᵀ * U) * S * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * (S * S) * Uᵀ := by rw [hUTU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * priorDiagMatrix hR * Uᵀ := by rw [hSS]
    _ = R := priorSpectral_eq hR

theorem posDefSqrt_mul_invSqrt {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hR : R.PosDef) : posDefSqrt hR * posDefInvSqrt hR = 1 := by
  set U := priorBasisMatrix hR
  set S := Matrix.diagonal (fun j ↦ Real.sqrt (priorEigenvalue hR j))
  set SInv := Matrix.diagonal (fun j ↦ (Real.sqrt (priorEigenvalue hR j))⁻¹)
  have hUTU : Uᵀ * U = 1 := priorBasisMatrix_transpose_mul_self hR
  have hSS : S * SInv = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext j
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (priorEigenvalue_pos hR j)).ne'
  calc (U * S * Uᵀ) * (U * SInv * Uᵀ)
      = U * S * (Uᵀ * U) * SInv * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * (S * SInv) * Uᵀ := by rw [hUTU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * Uᵀ := by rw [hSS, Matrix.mul_one]
    _ = 1 := priorBasisMatrix_mul_transpose hR

theorem posDefInvSqrt_mul_sqrt {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hR : R.PosDef) : posDefInvSqrt hR * posDefSqrt hR = 1 := by
  let _ := invertibleOfLeftInverse (posDefInvSqrt hR) (posDefSqrt hR)
    (posDefSqrt_mul_invSqrt hR)
  exact mul_invOf_self (posDefInvSqrt hR)

/-- Symmetric congruence matrix `R⁻¹/² A R⁻¹/²` reducing `A c = λ R c` to a standard
symmetric eigenvalue problem. -/
noncomputable def congruenceMatrix {A R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (_hA : A.PosSemidef) (hR : R.PosDef) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  posDefInvSqrt hR * A * posDefInvSqrt hR

private lemma dotProduct_symm_mul_mulVec {n : ℕ} (Q A : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Qᵀ = Q) (x : Fin n → ℝ) :
    x ⬝ᵥ ((Q * A * Q) *ᵥ x) = (Q *ᵥ x) ⬝ᵥ (A *ᵥ (Q *ᵥ x)) := by
  have h := dotProduct_quadratic_form Q A x
  rwa [hQ] at h

theorem congruenceMatrix_posSemidef {A R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA : A.PosSemidef) (hR : R.PosDef) :
    (congruenceMatrix hA hR).PosSemidef := by
  have hherm : (congruenceMatrix hA hR).IsHermitian := by
    have h1 : congruenceMatrix hA hR = (posDefInvSqrt hR)ᵀ * A * posDefInvSqrt hR := by
      rw [congruenceMatrix, posDefInvSqrt_transpose hR]
    rw [h1]
    exact isHermitian_transpose_mul_mul (posDefInvSqrt hR) hA.1
  refine posSemidef_of_dotProduct_mulVec_nonneg hherm fun y ↦ ?_
  rw [congruenceMatrix,
    dotProduct_symm_mul_mulVec (posDefInvSqrt hR) A (posDefInvSqrt_transpose hR) y]
  simpa using hA.re_dotProduct_nonneg (posDefInvSqrt hR *ᵥ y)

/-- Minimum generalized eigenvalue `λ_min` of `A c = λ R c` for `A` positive semidefinite and
`R` positive definite on `Fin (m + 1)`. -/
noncomputable def genMinEigenvalue {A R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA : A.PosSemidef) (hR : R.PosDef) : ℝ :=
  hermEigenvalue (congruenceMatrix_posSemidef hA hR).1 ⟨m, Nat.lt_succ_self m⟩

theorem genMinEigenvalue_def {A R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA : A.PosSemidef) (hR : R.PosDef) :
    genMinEigenvalue hA hR =
      hermEigenvalue (congruenceMatrix_posSemidef hA hR).1 ⟨m, Nat.lt_succ_self m⟩ := rfl

/-- Generalized eigenvector `c_min ∈ ℝ^{m+1}` corresponding to `genMinEigenvalue hA hR`. -/
noncomputable def genMinEigenvector {A R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA : A.PosSemidef) (hR : R.PosDef) : Fin (m + 1) → ℝ :=
  posDefInvSqrt hR *ᵥ
    hermEigenvector (congruenceMatrix_posSemidef hA hR).1 ⟨m, Nat.lt_succ_self m⟩

theorem genMinEigenvector_def {A R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA : A.PosSemidef) (hR : R.PosDef) :
    genMinEigenvector hA hR =
      posDefInvSqrt hR *ᵥ
        hermEigenvector (congruenceMatrix_posSemidef hA hR).1 ⟨m, Nat.lt_succ_self m⟩ := rfl

theorem genMinEigenvector_ne_zero {A R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA : A.PosSemidef) (hR : R.PosDef) :
    genMinEigenvector hA hR ≠ 0 := by
  set hS := (congruenceMatrix_posSemidef hA hR).1
  set y := hermEigenvector hS ⟨m, Nat.lt_succ_self m⟩
  have hy_ne : y ≠ 0 := hermEigenvector_ne_zero hS ⟨m, Nat.lt_succ_self m⟩
  intro h0
  have hmul : posDefSqrt hR *ᵥ genMinEigenvector hA hR = 0 := by rw [h0, Matrix.mulVec_zero]
  rw [genMinEigenvector_def, Matrix.mulVec_mulVec, posDefSqrt_mul_invSqrt hR,
    Matrix.one_mulVec] at hmul
  exact hy_ne hmul

/-- Generalized eigenvector equation `A c_min = λ_min R c_min`. -/
theorem genMinEigenvector_spec {A R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA : A.PosSemidef) (hR : R.PosDef) :
    A *ᵥ genMinEigenvector hA hR = genMinEigenvalue hA hR • (R *ᵥ genMinEigenvector hA hR) := by
  set S := congruenceMatrix hA hR
  set hS := (congruenceMatrix_posSemidef hA hR).1
  set y := hermEigenvector hS ⟨m, Nat.lt_succ_self m⟩
  have hSy : S *ᵥ y = genMinEigenvalue hA hR • y :=
    mulVec_hermEigenvector hS ⟨m, Nat.lt_succ_self m⟩
  have hA_eq : posDefSqrt hR * S * posDefSqrt hR = A := by
    calc posDefSqrt hR * S * posDefSqrt hR
        = (posDefSqrt hR * posDefInvSqrt hR) * A * (posDefInvSqrt hR * posDefSqrt hR) := by
            simp only [S, congruenceMatrix, Matrix.mul_assoc]
      _ = 1 * A * 1 := by rw [posDefSqrt_mul_invSqrt hR, posDefInvSqrt_mul_sqrt hR]
      _ = A := by rw [Matrix.one_mul, Matrix.mul_one]
  have hQy : posDefSqrt hR *ᵥ genMinEigenvector hA hR = y := by
    rw [genMinEigenvector_def, Matrix.mulVec_mulVec, posDefSqrt_mul_invSqrt hR, Matrix.one_mulVec]
  calc A *ᵥ genMinEigenvector hA hR
      = (posDefSqrt hR * S * posDefSqrt hR) *ᵥ genMinEigenvector hA hR := by rw [hA_eq]
    _ = posDefSqrt hR *ᵥ (S *ᵥ (posDefSqrt hR *ᵥ genMinEigenvector hA hR)) := by
          rw [← Matrix.mulVec_mulVec _ (posDefSqrt hR * S) (posDefSqrt hR),
            ← Matrix.mulVec_mulVec _ (posDefSqrt hR) S]
    _ = posDefSqrt hR *ᵥ (S *ᵥ y) := by rw [hQy]
    _ = posDefSqrt hR *ᵥ (genMinEigenvalue hA hR • y) := by rw [hSy]
    _ = genMinEigenvalue hA hR • (posDefSqrt hR *ᵥ y) := Matrix.mulVec_smul _ _ _
    _ = genMinEigenvalue hA hR • (posDefSqrt hR *ᵥ (posDefSqrt hR *ᵥ genMinEigenvector hA hR)) := by
          rw [hQy]
    _ = genMinEigenvalue hA hR • (R *ᵥ genMinEigenvector hA hR) := by
          rw [Matrix.mulVec_mulVec, posDefSqrt_mul_self hR]

theorem genMinEigenvalue_nonneg {A R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA : A.PosSemidef) (hR : R.PosDef) :
    0 ≤ genMinEigenvalue hA hR := by
  set c := genMinEigenvector hA hR
  have hc_ne : c ≠ 0 := genMinEigenvector_ne_zero hA hR
  have hcAc : 0 ≤ c ⬝ᵥ (A *ᵥ c) := by simpa using hA.re_dotProduct_nonneg c
  have hcRc : 0 < c ⬝ᵥ (R *ᵥ c) := hR.dotProduct_mulVec_pos hc_ne
  have heq : c ⬝ᵥ (A *ᵥ c) = genMinEigenvalue hA hR * (c ⬝ᵥ (R *ᵥ c)) := by
    rw [genMinEigenvector_spec hA hR, dotProduct_smul, smul_eq_mul]
  rw [heq] at hcAc
  exact nonneg_of_mul_nonneg_left hcAc hcRc

private lemma posSemidef_minEigenvalue_mul_dotProduct_le
    {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hS : S.PosSemidef) (y : Fin (m + 1) → ℝ) :
    hermEigenvalue hS.1 ⟨m, Nat.lt_succ_self m⟩ * (y ⬝ᵥ y) ≤ y ⬝ᵥ (S *ᵥ y) := by
  let w := hS.1.eigenvectorBasis
  let x : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 y
  have hxnorm : ‖x‖ ^ 2 = y ⬝ᵥ y := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [x, dotProduct, sq]
  let T : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    Matrix.toEuclideanLin S
  have hTeig : ∀ i : Fin (m + 1), T (w i) = hS.1.eigenvalues i • w i := by
    intro i
    apply WithLp.ofLp_injective 2
    simpa [T, Matrix.toLpLin_apply] using hS.1.mulVec_eigenvectorBasis i
  have hdiag : ⟪T x, x⟫_ℝ = ∑ i : Fin (m + 1), hS.1.eigenvalues i * ‖w.repr x i‖ ^ 2 := by
    rw [← w.repr.inner_map_map (T x) x, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmap : T x = ∑ j : Fin (m + 1), w.repr x j • T (w j) := by
      conv_lhs => rw [← w.sum_repr x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [map_smul]
    have hcoord : w.repr (T x) i = hS.1.eigenvalues i * w.repr x i := by
      rw [hmap, map_sum]
      simp [hTeig, Pi.single_apply, mul_comm]
    rw [hcoord, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    ring
  have hinner_eq : y ⬝ᵥ (S *ᵥ y) = ⟪T x, x⟫_ℝ := by
    simp [T, Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct, x]
  have hbound : ∑ i : Fin (m + 1),
        hermEigenvalue hS.1 ⟨m, Nat.lt_succ_self m⟩ * ‖w.repr x i‖ ^ 2 ≤
      ∑ i : Fin (m + 1), hS.1.eigenvalues i * ‖w.repr x i‖ ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    let k : Fin (m + 1) := (eigPerm (m + 1)).symm i
    have hle : k ≤ (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) :=
      Nat.lt_succ_iff.mp k.isLt
    have hant := hermEigenvalue_antitone hS.1 hle
    have hev : hS.1.eigenvalues i = hermEigenvalue hS.1 k := by
      rw [hermEigenvalue_eq_eigenvalues, Equiv.apply_symm_apply]
    rwa [hev]
  have hparseval : ∑ i : Fin (m + 1), ‖w.repr x i‖ ^ 2 = ‖x‖ ^ 2 := by
    simpa [w.repr_apply_apply] using w.sum_sq_norm_inner_right x
  rw [hinner_eq, hdiag, ← hxnorm, ← hparseval, Finset.mul_sum]
  exact hbound

/-- Generalized Rayleigh lower bound: for every nonzero `c ∈ ℝ^{m+1}`,
`λ_min ≤ (cᵀ A c) / (cᵀ R c)`. -/
theorem genMinEigenvalue_le_rayleigh {A R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA : A.PosSemidef) (hR : R.PosDef) {c : Fin (m + 1) → ℝ} (hc : c ≠ 0) :
    genMinEigenvalue hA hR ≤ (c ⬝ᵥ (A *ᵥ c)) / (c ⬝ᵥ (R *ᵥ c)) := by
  have hcRc : 0 < c ⬝ᵥ (R *ᵥ c) := hR.dotProduct_mulVec_pos hc
  rw [le_div_iff₀ hcRc]
  set y : Fin (m + 1) → ℝ := posDefSqrt hR *ᵥ c
  have hc_eq : c = posDefInvSqrt hR *ᵥ y := by
    dsimp [y]
    rw [Matrix.mulVec_mulVec, posDefInvSqrt_mul_sqrt hR, Matrix.one_mulVec]
  have hcAc : c ⬝ᵥ (A *ᵥ c) = y ⬝ᵥ (congruenceMatrix hA hR *ᵥ y) := by
    conv_lhs => rw [hc_eq]
    rw [congruenceMatrix,
      dotProduct_symm_mul_mulVec (posDefInvSqrt hR) A (posDefInvSqrt_transpose hR) y]
  have hyy : c ⬝ᵥ (R *ᵥ c) = y ⬝ᵥ y := by
    dsimp [y]
    calc c ⬝ᵥ (R *ᵥ c)
        = c ⬝ᵥ ((posDefSqrt hR * 1 * posDefSqrt hR) *ᵥ c) := by
            rw [Matrix.mul_one, posDefSqrt_mul_self hR]
      _ = (posDefSqrt hR *ᵥ c) ⬝ᵥ (1 *ᵥ (posDefSqrt hR *ᵥ c)) :=
            dotProduct_symm_mul_mulVec (posDefSqrt hR) 1 (posDefSqrt_transpose hR) c
      _ = (posDefSqrt hR *ᵥ c) ⬝ᵥ (posDefSqrt hR *ᵥ c) := by rw [Matrix.one_mulVec]
  rw [hcAc, hyy]
  exact posSemidef_minEigenvalue_mul_dotProduct_le (congruenceMatrix_posSemidef hA hR) y

theorem genMinEigenvalue_eq_rayleigh_min {A R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA : A.PosSemidef) (hR : R.PosDef) :
    let c := genMinEigenvector hA hR
    (c ⬝ᵥ (A *ᵥ c)) / (c ⬝ᵥ (R *ᵥ c)) = genMinEigenvalue hA hR := by
  intro c
  have hcRc : 0 < c ⬝ᵥ (R *ᵥ c) := hR.dotProduct_mulVec_pos (genMinEigenvector_ne_zero hA hR)
  rw [genMinEigenvector_spec hA hR, dotProduct_smul, smul_eq_mul,
    mul_div_cancel_right₀ _ hcRc.ne']

/-- Variational characterization of the generalized minimum eigenvalue:
`inf_{c ≠ 0} √((cᵀ A c) / (cᵀ R c)) = √λ_min`. -/
theorem sInf_sqrt_rayleigh_eq {A R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA : A.PosSemidef) (hR : R.PosDef) :
    sInf {r : ℝ | ∃ c : Fin (m + 1) → ℝ,
      c ≠ 0 ∧ r = Real.sqrt ((c ⬝ᵥ (A *ᵥ c)) / (c ⬝ᵥ (R *ᵥ c)))} =
      Real.sqrt (genMinEigenvalue hA hR) := by
  set cMin := genMinEigenvector hA hR
  have hcMin_ne : cMin ≠ 0 := genMinEigenvector_ne_zero hA hR
  have hmem : Real.sqrt (genMinEigenvalue hA hR) ∈
      {r : ℝ | ∃ c : Fin (m + 1) → ℝ,
        c ≠ 0 ∧ r = Real.sqrt ((c ⬝ᵥ (A *ᵥ c)) / (c ⬝ᵥ (R *ᵥ c)))} :=
    ⟨cMin, hcMin_ne, (congrArg Real.sqrt (genMinEigenvalue_eq_rayleigh_min hA hR)).symm⟩
  apply le_antisymm
  · refine csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ Real.sqrt_nonneg _⟩ hmem
  · refine le_csInf ⟨Real.sqrt (genMinEigenvalue hA hR), hmem⟩ ?_
    rintro r ⟨c, hc, rfl⟩
    exact Real.sqrt_le_sqrt (genMinEigenvalue_le_rayleigh hA hR hc)

end GeneralizedEigen

/-! ### 3. Full-Order and Restricted Generalized Eigenvalue Computation -/

section ObsEigenComputation

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable {K M p : ℕ}

/-- Observation matrix `M(θ) = [L x_θ(φ_0), ..., L x_θ(φ_{M-1})] ∈ ℝ^{K × M}` in the prior
eigenvector basis (`\eqref{eq:Bayes:Mallobservations}`). -/
noncomputable def obsEigenMatrix {SigmaPr : Matrix (Fin M) (Fin M) ℝ}
    (hSigmaPr : SigmaPr.PosDef) (obs : X →L[ℝ] (Fin K → ℝ))
    (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) :
    Matrix (Fin K) (Fin M) ℝ :=
  Matrix.of fun i j ↦ obs (stateMap θ (priorEigenvector hSigmaPr j)) i

theorem obsEigenMatrix_def {SigmaPr : Matrix (Fin M) (Fin M) ℝ}
    (hSigmaPr : SigmaPr.PosDef) (obs : X →L[ℝ] (Fin K → ℝ))
    (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) :
    obsEigenMatrix hSigmaPr obs stateMap θ =
      Matrix.of fun i j ↦ obs (stateMap θ (priorEigenvector hSigmaPr j)) i := rfl

@[simp, grind =]
theorem obsEigenMatrix_apply {SigmaPr : Matrix (Fin M) (Fin M) ℝ}
    (hSigmaPr : SigmaPr.PosDef) (obs : X →L[ℝ] (Fin K → ℝ))
    (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X) (θ : Fin p → ℝ)
    (i : Fin K) (j : Fin M) :
    obsEigenMatrix hSigmaPr obs stateMap θ i j =
      obs (stateMap θ (priorEigenvector hSigmaPr j)) i := rfl

theorem obsEigenMatrix_mulVec {SigmaPr : Matrix (Fin M) (Fin M) ℝ}
    (hSigmaPr : SigmaPr.PosDef) (obs : X →L[ℝ] (Fin K → ℝ))
    (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) (c : Fin M → ℝ) :
    obsEigenMatrix hSigmaPr obs stateMap θ *ᵥ c =
      obs (stateMap θ (priorBasisMatrix hSigmaPr *ᵥ c)) := by
  ext i
  rw [priorBasisMatrix_mulVec, map_sum, map_sum]
  simp only [Matrix.mulVec, dotProduct, obsEigenMatrix_apply, Finset.sum_apply, Pi.smul_apply,
    map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Left-hand side matrix `A(θ) = M(θ)ᵀ Σ_L⁻¹ M(θ) ∈ ℝ^{M × M}` of the generalized eigenvalue
problem `\eqref{eq:Bayes:obscoef:comp}`. -/
noncomputable def obsEigenGram (SigmaL : Matrix (Fin K) (Fin K) ℝ)
    {SigmaPr : Matrix (Fin M) (Fin M) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (obs : X →L[ℝ] (Fin K → ℝ)) (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X)
    (θ : Fin p → ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  (obsEigenMatrix hSigmaPr obs stateMap θ)ᵀ * SigmaL⁻¹ * obsEigenMatrix hSigmaPr obs stateMap θ

theorem obsEigenGram_def (SigmaL : Matrix (Fin K) (Fin K) ℝ)
    {SigmaPr : Matrix (Fin M) (Fin M) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (obs : X →L[ℝ] (Fin K → ℝ)) (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X)
    (θ : Fin p → ℝ) : obsEigenGram SigmaL hSigmaPr obs stateMap θ =
      (obsEigenMatrix hSigmaPr obs stateMap θ)ᵀ * SigmaL⁻¹ *
        obsEigenMatrix hSigmaPr obs stateMap θ := rfl

/-- Cholesky-factored form `(C⁻¹ M(θ))ᵀ (C⁻¹ M(θ)) = M(θ)ᵀ Σ_L⁻¹ M(θ)` when `C Cᵀ = Σ_L`. -/
theorem obsEigenGram_eq_cholesky {C SigmaL : Matrix (Fin K) (Fin K) ℝ}
    (hC : C * Cᵀ = SigmaL) {SigmaPr : Matrix (Fin M) (Fin M) ℝ}
    (hSigmaPr : SigmaPr.PosDef) (obs : X →L[ℝ] (Fin K → ℝ))
    (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) :
    let Mmat := obsEigenMatrix hSigmaPr obs stateMap θ
    (C⁻¹ * Mmat)ᵀ * (C⁻¹ * Mmat) = obsEigenGram SigmaL hSigmaPr obs stateMap θ := by
  intro Mmat
  have hSinv : SigmaL⁻¹ = (C⁻¹)ᵀ * C⁻¹ := by
    rw [← hC, Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv]
  dsimp [Mmat]
  rw [obsEigenGram_def, hSinv, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

theorem obsEigenGram_posSemidef {SigmaL : Matrix (Fin K) (Fin K) ℝ} (hSigmaL : SigmaL.PosDef)
    {SigmaPr : Matrix (Fin M) (Fin M) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (obs : X →L[ℝ] (Fin K → ℝ)) (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X)
    (θ : Fin p → ℝ) :
    (obsEigenGram SigmaL hSigmaPr obs stateMap θ).PosSemidef := by
  set Mmat := obsEigenMatrix hSigmaPr obs stateMap θ
  have hSinv : SigmaL⁻¹.PosDef := hSigmaL.inv
  refine posSemidef_of_dotProduct_mulVec_nonneg
    (isHermitian_transpose_mul_mul Mmat hSinv.1) fun c ↦ ?_
  rw [obsEigenGram_def, dotProduct_quadratic_form]
  exact hSinv.posSemidef.re_dotProduct_nonneg (Mmat *ᵥ c)

private lemma sq_dataNorm_obsEigenMatrix_mulVec {SigmaL : Matrix (Fin K) (Fin K) ℝ}
    (hSigmaL : SigmaL.PosDef) {SigmaPr : Matrix (Fin M) (Fin M) ℝ}
    (hSigmaPr : SigmaPr.PosDef) (obs : X →L[ℝ] (Fin K → ℝ))
    (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) (c : Fin M → ℝ) :
    dataNorm SigmaL (obs (stateMap θ (priorBasisMatrix hSigmaPr *ᵥ c))) ^ 2 =
      c ⬝ᵥ (obsEigenGram SigmaL hSigmaPr obs stateMap θ *ᵥ c) := by
  rw [sq_dataNorm hSigmaL, dataInner_apply, ← obsEigenMatrix_mulVec,
    obsEigenGram_def, dotProduct_quadratic_form]

/-- **Theorem (`\eqref{eq:Bayes:obscoef:comp}`)**: for `M = m + 1 ≥ 1`, the parameter-to-observable
observability coefficient `β_G(θ)` equals `√λ_min`, where `λ_min` is the minimum generalized
eigenvalue of `M(θ)ᵀ Σ_L⁻¹ M(θ) c_min = λ_min D_pr⁻¹ c_min`. -/
theorem paramObsCoef_eq_sqrt_genMinEigenvalue {m : ℕ}
    {SigmaL : Matrix (Fin K) (Fin K) ℝ} (hSigmaL : SigmaL.PosDef)
    {SigmaPr : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (obs : X →L[ℝ] (Fin K → ℝ))
    (stateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) :
    let hA := obsEigenGram_posSemidef hSigmaL hSigmaPr obs stateMap θ
    let hR := (priorDiagMatrix_posDef hSigmaPr).inv
    paramObsCoef SigmaL SigmaPr (paramToObsMap obs stateMap θ) =
      Real.sqrt (genMinEigenvalue hA hR) := by
  intro hA hR
  rw [← sInf_sqrt_rayleigh_eq hA hR, paramObsCoef_def]
  congr 1
  ext r
  constructor
  · rintro ⟨u, hu, rfl⟩
    let c : Fin (m + 1) → ℝ := (priorBasisMatrix hSigmaPr)ᵀ *ᵥ u
    have hc : c ≠ 0 := by
      intro h0
      have h1 : priorBasisMatrix hSigmaPr *ᵥ c = 0 := by rw [h0, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec, priorBasisMatrix_mul_transpose hSigmaPr, Matrix.one_mulVec] at h1
      exact hu h1
    have hu_eq : priorBasisMatrix hSigmaPr *ᵥ c = u := by
      dsimp [c]
      rw [Matrix.mulVec_mulVec, priorBasisMatrix_mul_transpose hSigmaPr, Matrix.one_mulVec]
    have hnum : dataNorm SigmaL (paramToObsMap obs stateMap θ u) ^ 2 =
        c ⬝ᵥ (obsEigenGram SigmaL hSigmaPr obs stateMap θ *ᵥ c) := by
      rw [paramToObsMap_apply, ← hu_eq]
      exact sq_dataNorm_obsEigenMatrix_mulVec hSigmaL hSigmaPr obs stateMap θ c
    have hden : priorNorm SigmaPr u ^ 2 = c ⬝ᵥ ((priorDiagMatrix hSigmaPr)⁻¹ *ᵥ c) := by
      rw [← hu_eq]
      exact sq_priorNorm_priorBasisMatrix_mulVec hSigmaPr c
    refine ⟨c, hc, ?_⟩
    rw [← hnum, ← hden, sqrt_sq_div_sq (dataNorm_nonneg _ _) (priorNorm_nonneg _ _)]
  · rintro ⟨c, hc, rfl⟩
    let u : Fin (m + 1) → ℝ := priorBasisMatrix hSigmaPr *ᵥ c
    have hu : u ≠ 0 := (priorBasisMatrix_mulVec_ne_zero_iff hSigmaPr c).mpr hc
    have hnum : dataNorm SigmaL (paramToObsMap obs stateMap θ u) ^ 2 =
        c ⬝ᵥ (obsEigenGram SigmaL hSigmaPr obs stateMap θ *ᵥ c) := by
      rw [paramToObsMap_apply]
      exact sq_dataNorm_obsEigenMatrix_mulVec hSigmaL hSigmaPr obs stateMap θ c
    have hden : priorNorm SigmaPr u ^ 2 = c ⬝ᵥ ((priorDiagMatrix hSigmaPr)⁻¹ *ᵥ c) :=
      sq_priorNorm_priorBasisMatrix_mulVec hSigmaPr c
    refine ⟨u, hu, ?_⟩
    rw [← hnum, ← hden, sqrt_sq_div_sq (dataNorm_nonneg _ _) (priorNorm_nonneg _ _)]

/-- Existence of a generalized eigenvector `c_min` and worst-case parameter
`u_min = U c_min ≠ 0` attaining `β_G(θ)` (`\eqref{eq:Bayes:obscoef:comp}`). -/
theorem exists_paramObsMinimizer_eigen {m : ℕ}
    {SigmaL : Matrix (Fin K) (Fin K) ℝ} (hSigmaL : SigmaL.PosDef)
    {SigmaPr : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (obs : X →L[ℝ] (Fin K → ℝ))
    (stateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) :
    ∃ (cMin : Fin (m + 1) → ℝ) (lamMin : ℝ),
      cMin ≠ 0 ∧ 0 ≤ lamMin ∧
      obsEigenGram SigmaL hSigmaPr obs stateMap θ *ᵥ cMin =
        lamMin • ((priorDiagMatrix hSigmaPr)⁻¹ *ᵥ cMin) ∧
      let uMin := priorBasisMatrix hSigmaPr *ᵥ cMin
      uMin ≠ 0 ∧
      dataNorm SigmaL (paramToObsMap obs stateMap θ uMin) / priorNorm SigmaPr uMin =
        paramObsCoef SigmaL SigmaPr (paramToObsMap obs stateMap θ) ∧
      Real.sqrt lamMin = paramObsCoef SigmaL SigmaPr (paramToObsMap obs stateMap θ) := by
  have hA := obsEigenGram_posSemidef hSigmaL hSigmaPr obs stateMap θ
  have hR := (priorDiagMatrix_posDef hSigmaPr).inv
  refine ⟨genMinEigenvector hA hR, genMinEigenvalue hA hR,
    genMinEigenvector_ne_zero hA hR, genMinEigenvalue_nonneg hA hR,
    genMinEigenvector_spec hA hR, ?_⟩
  intro uMin
  have huMin : uMin ≠ 0 :=
    (priorBasisMatrix_mulVec_ne_zero_iff hSigmaPr _).mpr (genMinEigenvector_ne_zero hA hR)
  have hsqrt : Real.sqrt (genMinEigenvalue hA hR) =
      paramObsCoef SigmaL SigmaPr (paramToObsMap obs stateMap θ) :=
    (paramObsCoef_eq_sqrt_genMinEigenvalue hSigmaL hSigmaPr obs stateMap θ).symm
  refine ⟨huMin, ?_, hsqrt⟩
  have hnum : dataNorm SigmaL (paramToObsMap obs stateMap θ uMin) ^ 2 =
      genMinEigenvector hA hR ⬝ᵥ
        (obsEigenGram SigmaL hSigmaPr obs stateMap θ *ᵥ genMinEigenvector hA hR) := by
    rw [paramToObsMap_apply]
    exact sq_dataNorm_obsEigenMatrix_mulVec hSigmaL hSigmaPr obs stateMap θ
      (genMinEigenvector hA hR)
  have hden : priorNorm SigmaPr uMin ^ 2 =
      genMinEigenvector hA hR ⬝ᵥ ((priorDiagMatrix hSigmaPr)⁻¹ *ᵥ genMinEigenvector hA hR) :=
    sq_priorNorm_priorBasisMatrix_mulVec hSigmaPr (genMinEigenvector hA hR)
  have hray := genMinEigenvalue_eq_rayleigh_min hA hR
  calc dataNorm SigmaL (paramToObsMap obs stateMap θ uMin) / priorNorm SigmaPr uMin
      = Real.sqrt (dataNorm SigmaL (paramToObsMap obs stateMap θ uMin) ^ 2 /
          priorNorm SigmaPr uMin ^ 2) :=
          (sqrt_sq_div_sq (dataNorm_nonneg _ _) (priorNorm_nonneg _ _)).symm
    _ = Real.sqrt (genMinEigenvalue hA hR) := by rw [hnum, hden, hray]
    _ = paramObsCoef SigmaL SigmaPr (paramToObsMap obs stateMap θ) := hsqrt

/-- State-space `X`-inner-product Gram matrix `S(θ)_{i,j} = ⟨x_θ(φ_i), x_θ(φ_j)⟩_X`
(`Remark 4` in `632_obsComp.tex`). -/
noncomputable def stateGramMatrix {SigmaPr : Matrix (Fin M) (Fin M) ℝ}
    (hSigmaPr : SigmaPr.PosDef) (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X)
    (θ : Fin p → ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦
    ⟪stateMap θ (priorEigenvector hSigmaPr i), stateMap θ (priorEigenvector hSigmaPr j)⟫_ℝ

theorem stateGramMatrix_def {SigmaPr : Matrix (Fin M) (Fin M) ℝ}
    (hSigmaPr : SigmaPr.PosDef) (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X)
    (θ : Fin p → ℝ) : stateGramMatrix hSigmaPr stateMap θ = Matrix.of fun i j ↦
      ⟪stateMap θ (priorEigenvector hSigmaPr i), stateMap θ (priorEigenvector hSigmaPr j)⟫_ℝ := rfl

@[simp, grind =]
theorem stateGramMatrix_apply {SigmaPr : Matrix (Fin M) (Fin M) ℝ}
    (hSigmaPr : SigmaPr.PosDef) (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X)
    (θ : Fin p → ℝ) (i j : Fin M) :
    stateGramMatrix hSigmaPr stateMap θ i j =
      ⟪stateMap θ (priorEigenvector hSigmaPr i), stateMap θ (priorEigenvector hSigmaPr j)⟫_ℝ :=
  rfl

private lemma sq_norm_sum_smul {ι : Type*} [Fintype ι] (f : ι → X) (c : ι → ℝ) :
    ‖∑ i : ι, c i • f i‖ ^ 2 =
      c ⬝ᵥ ((Matrix.of fun i j : ι ↦ ⟪f i, f j⟫_ℝ) *ᵥ c) := by
  have hsq : ‖∑ i : ι, c i • f i‖ ^ 2 = ⟪∑ i : ι, c i • f i, ∑ i : ι, c i • f i⟫_ℝ := by simp
  rw [hsq]
  simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right, conj_trivial,
    dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm]
  ring

theorem sq_norm_stateMap_priorBasisMatrix_mulVec {SigmaPr : Matrix (Fin M) (Fin M) ℝ}
    (hSigmaPr : SigmaPr.PosDef) (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X)
    (θ : Fin p → ℝ) (c : Fin M → ℝ) :
    ‖stateMap θ (priorBasisMatrix hSigmaPr *ᵥ c)‖ ^ 2 =
      c ⬝ᵥ (stateGramMatrix hSigmaPr stateMap θ *ᵥ c) := by
  rw [priorBasisMatrix_mulVec, map_sum]
  simp_rw [map_smul]
  exact sq_norm_sum_smul (fun j ↦ stateMap θ (priorEigenvector hSigmaPr j)) c

theorem stateGramMatrix_posDef {SigmaPr : Matrix (Fin M) (Fin M) ℝ}
    (hSigmaPr : SigmaPr.PosDef) (stateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X)
    (θ : Fin p → ℝ) (hη : 0 < stateSensitivityMin SigmaPr stateMap θ) :
    (stateGramMatrix hSigmaPr stateMap θ).PosDef := by
  have hherm : (stateGramMatrix hSigmaPr stateMap θ).IsHermitian := by
    rw [Matrix.IsHermitian]
    ext i j
    simp [real_inner_comm]
  refine posDef_of_dotProduct_mulVec_pos hherm fun c hc ↦ ?_
  rw [← sq_norm_stateMap_priorBasisMatrix_mulVec hSigmaPr stateMap θ c]
  set u := priorBasisMatrix hSigmaPr *ᵥ c
  have hu : u ≠ 0 := (priorBasisMatrix_mulVec_ne_zero_iff hSigmaPr c).mpr hc
  have hpos : 0 < ‖stateMap θ u‖ :=
    lt_of_lt_of_le (mul_pos hη (priorNorm_pos hSigmaPr hu))
      (stateSensitivityMin_mul_priorNorm_le hSigmaPr stateMap θ u)
  exact sq_pos_of_pos hpos

/-- **Remark 4 (`632_obsComp.tex`)**: for `M = m + 1 ≥ 1` and `0 < η̲(θ)`, the state-space
observability coefficient `β_{L|W}(θ)` equals `√λ_min` where `λ_min` solves the generalized
eigenvalue problem `M(θ)ᵀ Σ_L⁻¹ M(θ) c_min = λ_min S(θ) c_min`. -/
theorem stateObsCoef_eq_sqrt_genMinEigenvalue {m : ℕ}
    {SigmaL : Matrix (Fin K) (Fin K) ℝ} (hSigmaL : SigmaL.PosDef)
    {SigmaPr : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (obs : X →L[ℝ] (Fin K → ℝ))
    (stateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X) (θ : Fin p → ℝ)
    (hη : 0 < stateSensitivityMin SigmaPr stateMap θ) :
    let hA := obsEigenGram_posSemidef hSigmaL hSigmaPr obs stateMap θ
    let hS := stateGramMatrix_posDef hSigmaPr stateMap θ hη
    stateObsCoef SigmaL obs (stateSubspace stateMap θ) = Real.sqrt (genMinEigenvalue hA hS) := by
  intro hA hS
  rw [← sInf_sqrt_rayleigh_eq hA hS, stateObsCoef_def]
  congr 1
  ext r
  constructor
  · rintro ⟨x, hxW, hxne, rfl⟩
    obtain ⟨u, rfl⟩ := (mem_stateSubspace_iff stateMap θ x).mp hxW
    let c : Fin (m + 1) → ℝ := (priorBasisMatrix hSigmaPr)ᵀ *ᵥ u
    have hu_eq : priorBasisMatrix hSigmaPr *ᵥ c = u := by
      dsimp [c]
      rw [Matrix.mulVec_mulVec, priorBasisMatrix_mul_transpose hSigmaPr, Matrix.one_mulVec]
    have hc : c ≠ 0 := by
      intro h0
      have h1 : priorBasisMatrix hSigmaPr *ᵥ c = 0 := by rw [h0, Matrix.mulVec_zero]
      rw [hu_eq] at h1
      exact hxne (by simp [h1])
    have hnum : dataNorm SigmaL (obs (stateMap θ u)) ^ 2 =
        c ⬝ᵥ (obsEigenGram SigmaL hSigmaPr obs stateMap θ *ᵥ c) := by
      rw [← hu_eq]
      exact sq_dataNorm_obsEigenMatrix_mulVec hSigmaL hSigmaPr obs stateMap θ c
    have hden : ‖stateMap θ u‖ ^ 2 = c ⬝ᵥ (stateGramMatrix hSigmaPr stateMap θ *ᵥ c) := by
      rw [← hu_eq]
      exact sq_norm_stateMap_priorBasisMatrix_mulVec hSigmaPr stateMap θ c
    refine ⟨c, hc, ?_⟩
    rw [← hnum, ← hden, sqrt_sq_div_sq (dataNorm_nonneg _ _) (norm_nonneg _)]
  · rintro ⟨c, hc, rfl⟩
    let u : Fin (m + 1) → ℝ := priorBasisMatrix hSigmaPr *ᵥ c
    have hu : u ≠ 0 := (priorBasisMatrix_mulVec_ne_zero_iff hSigmaPr c).mpr hc
    have hx_pos : 0 < ‖stateMap θ u‖ :=
      lt_of_lt_of_le (mul_pos hη (priorNorm_pos hSigmaPr hu))
        (stateSensitivityMin_mul_priorNorm_le hSigmaPr stateMap θ u)
    have hnum : dataNorm SigmaL (obs (stateMap θ u)) ^ 2 =
        c ⬝ᵥ (obsEigenGram SigmaL hSigmaPr obs stateMap θ *ᵥ c) :=
      sq_dataNorm_obsEigenMatrix_mulVec hSigmaL hSigmaPr obs stateMap θ c
    have hden : ‖stateMap θ u‖ ^ 2 = c ⬝ᵥ (stateGramMatrix hSigmaPr stateMap θ *ᵥ c) :=
      sq_norm_stateMap_priorBasisMatrix_mulVec hSigmaPr stateMap θ c
    refine ⟨stateMap θ u, (mem_stateSubspace_iff stateMap θ _).mpr ⟨u, rfl⟩,
      norm_pos_iff.mp hx_pos, ?_⟩
    rw [← hnum, ← hden, sqrt_sq_div_sq (dataNorm_nonneg _ _) (norm_nonneg _)]

/-! ### 4. Restricted Surrogate Observability (`Algorithm 3`) -/

/-- Restricted parameter subspace `U_N = span{φ_0, ..., φ_{N-1}} ≤ ℝ^M` spanned by the first
`N ≤ M` eigenvectors of `Σ_pr`. -/
noncomputable def restrictedPriorSubspace {SigmaPr : Matrix (Fin M) (Fin M) ℝ}
    (hSigmaPr : SigmaPr.PosDef) (N : ℕ) (hNM : N ≤ M) : Submodule ℝ (Fin M → ℝ) :=
  Submodule.span ℝ (Set.range fun j : Fin N ↦ priorEigenvector hSigmaPr (Fin.castLE hNM j))

theorem restrictedPriorSubspace_def {SigmaPr : Matrix (Fin M) (Fin M) ℝ}
    (hSigmaPr : SigmaPr.PosDef) (N : ℕ) (hNM : N ≤ M) : restrictedPriorSubspace hSigmaPr N hNM =
      Submodule.span ℝ (Set.range fun j : Fin N ↦ priorEigenvector hSigmaPr (Fin.castLE hNM j)) :=
  rfl

theorem restrictedPriorSubspace_mono {SigmaPr : Matrix (Fin M) (Fin M) ℝ}
    (hSigmaPr : SigmaPr.PosDef) {N₁ N₂ : ℕ} (h12 : N₁ ≤ N₂) (h2M : N₂ ≤ M) :
    restrictedPriorSubspace hSigmaPr N₁ (h12.trans h2M) ≤
      restrictedPriorSubspace hSigmaPr N₂ h2M := by
  rw [restrictedPriorSubspace_def, restrictedPriorSubspace_def]
  refine Submodule.span_mono ?_
  rintro u ⟨j, rfl⟩
  exact ⟨Fin.castLE h12 j, rfl⟩

theorem mem_restrictedPriorSubspace_iff_exists_sum {SigmaPr : Matrix (Fin M) (Fin M) ℝ}
    (hSigmaPr : SigmaPr.PosDef) (N : ℕ) (hNM : N ≤ M) (u : Fin M → ℝ) :
    u ∈ restrictedPriorSubspace hSigmaPr N hNM ↔
      ∃ c : Fin N → ℝ, u = ∑ j : Fin N, c j • priorEigenvector hSigmaPr (Fin.castLE hNM j) := by
  rw [restrictedPriorSubspace_def, Submodule.mem_span_range_iff_exists_fun]
  simp only [eq_comm]

theorem restrictedPriorSubspace_eq_top {SigmaPr : Matrix (Fin M) (Fin M) ℝ}
    (hSigmaPr : SigmaPr.PosDef) (N : ℕ) (hNM : N ≤ M) (hMN : M ≤ N) :
    restrictedPriorSubspace hSigmaPr N hNM = ⊤ := by
  obtain rfl : N = M := Nat.le_antisymm hNM hMN
  rw [eq_top_iff]
  intro u _
  rw [mem_restrictedPriorSubspace_iff_exists_sum]
  refine ⟨(priorBasisMatrix hSigmaPr)ᵀ *ᵥ u, ?_⟩
  have h1 : priorBasisMatrix hSigmaPr *ᵥ ((priorBasisMatrix hSigmaPr)ᵀ *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec, priorBasisMatrix_mul_transpose hSigmaPr, Matrix.one_mulVec]
  rw [priorBasisMatrix_mulVec] at h1
  exact h1.symm

/-- Restricted observation matrix `M_N(θ) ∈ ℝ^{K × N}` on the first `N ≤ M` prior eigenvectors
(`Algorithm 3`, line 46). -/
noncomputable def restrictedObsMatrix {SigmaPr : Matrix (Fin M) (Fin M) ℝ}
    (hSigmaPr : SigmaPr.PosDef) (N : ℕ) (hNM : N ≤ M) (obs : X →L[ℝ] (Fin K → ℝ))
    (surrogateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) :
    Matrix (Fin K) (Fin N) ℝ :=
  Matrix.of fun i j ↦ obs (surrogateMap θ (priorEigenvector hSigmaPr (Fin.castLE hNM j))) i

theorem restrictedObsMatrix_def {SigmaPr : Matrix (Fin M) (Fin M) ℝ}
    (hSigmaPr : SigmaPr.PosDef) (N : ℕ) (hNM : N ≤ M) (obs : X →L[ℝ] (Fin K → ℝ))
    (surrogateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) :
    restrictedObsMatrix hSigmaPr N hNM obs surrogateMap θ = Matrix.of fun i j ↦
      obs (surrogateMap θ (priorEigenvector hSigmaPr (Fin.castLE hNM j))) i := rfl

@[simp, grind =]
theorem restrictedObsMatrix_apply {SigmaPr : Matrix (Fin M) (Fin M) ℝ}
    (hSigmaPr : SigmaPr.PosDef) (N : ℕ) (hNM : N ≤ M) (obs : X →L[ℝ] (Fin K → ℝ))
    (surrogateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X) (θ : Fin p → ℝ)
    (i : Fin K) (j : Fin N) :
    restrictedObsMatrix hSigmaPr N hNM obs surrogateMap θ i j =
      obs (surrogateMap θ (priorEigenvector hSigmaPr (Fin.castLE hNM j))) i := rfl

theorem restrictedObsMatrix_mulVec {SigmaPr : Matrix (Fin M) (Fin M) ℝ}
    (hSigmaPr : SigmaPr.PosDef) (N : ℕ) (hNM : N ≤ M) (obs : X →L[ℝ] (Fin K → ℝ))
    (surrogateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) (c : Fin N → ℝ) :
    restrictedObsMatrix hSigmaPr N hNM obs surrogateMap θ *ᵥ c =
      obs (surrogateMap θ (∑ j : Fin N, c j • priorEigenvector hSigmaPr (Fin.castLE hNM j))) := by
  ext i
  rw [map_sum, map_sum]
  simp only [Matrix.mulVec, dotProduct, restrictedObsMatrix_apply, Finset.sum_apply, Pi.smul_apply,
    map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma sq_dataNorm_restrictedObsMatrix_mulVec {SigmaL : Matrix (Fin K) (Fin K) ℝ}
    (hSigmaL : SigmaL.PosDef) {SigmaPr : Matrix (Fin M) (Fin M) ℝ}
    (hSigmaPr : SigmaPr.PosDef) (N : ℕ) (hNM : N ≤ M) (obs : X →L[ℝ] (Fin K → ℝ))
    (surrogateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) (c : Fin N → ℝ) :
    let Mres := restrictedObsMatrix hSigmaPr N hNM obs surrogateMap θ
    dataNorm SigmaL
        (obs (surrogateMap θ
          (∑ j : Fin N, c j • priorEigenvector hSigmaPr (Fin.castLE hNM j)))) ^ 2 =
      c ⬝ᵥ ((Mresᵀ * SigmaL⁻¹ * Mres) *ᵥ c) := by
  intro Mres
  rw [sq_dataNorm hSigmaL, dataInner_apply, ← restrictedObsMatrix_mulVec,
    dotProduct_quadratic_form]

private lemma restricted_sum_eq_zero {SigmaPr : Matrix (Fin M) (Fin M) ℝ}
    (hSigmaPr : SigmaPr.PosDef) (N : ℕ) (hNM : N ≤ M) {c : Fin N → ℝ}
    (hsum : ∑ j : Fin N, c j • priorEigenvector hSigmaPr (Fin.castLE hNM j) = 0) :
    c = 0 := by
  ext i
  have hdot : priorEigenvector hSigmaPr (Fin.castLE hNM i) ⬝ᵥ
      (∑ j : Fin N, c j • priorEigenvector hSigmaPr (Fin.castLE hNM j)) = 0 := by
    rw [hsum, dotProduct_zero]
  rw [dotProduct_sum] at hdot
  simp only [dotProduct_smul, smul_eq_mul, priorEigenvector_dotProduct hSigmaPr,
    (Fin.castLE_injective hNM).eq_iff] at hdot
  simpa using hdot

private lemma sq_priorNorm_restricted_sum {SigmaPr : Matrix (Fin M) (Fin M) ℝ}
    (hSigmaPr : SigmaPr.PosDef) (N : ℕ) (hNM : N ≤ M) (c : Fin N → ℝ) :
    priorNorm SigmaPr (∑ j : Fin N, c j • priorEigenvector hSigmaPr (Fin.castLE hNM j)) ^ 2 =
      c ⬝ᵥ (Matrix.diagonal (fun j : Fin N ↦ (priorEigenvalue hSigmaPr (Fin.castLE hNM j))⁻¹) *ᵥ
        c) := by
  rw [sq_priorNorm hSigmaPr, priorInner_apply, Matrix.mulVec_sum, sum_dotProduct]
  have hterm : ∀ j : Fin N,
      (c j • priorEigenvector hSigmaPr (Fin.castLE hNM j)) ⬝ᵥ
        ∑ i : Fin N, SigmaPr⁻¹ *ᵥ (c i • priorEigenvector hSigmaPr (Fin.castLE hNM i)) =
      c j * ((priorEigenvalue hSigmaPr (Fin.castLE hNM j))⁻¹ * c j) := by
    intro j
    rw [smul_dotProduct, dotProduct_sum]
    have hinj : Function.Injective (Fin.castLE hNM) := Fin.castLE_injective hNM
    have hinner : ∑ i : Fin N,
        priorEigenvector hSigmaPr (Fin.castLE hNM j) ⬝ᵥ
          (SigmaPr⁻¹ *ᵥ (c i • priorEigenvector hSigmaPr (Fin.castLE hNM i))) =
        (priorEigenvalue hSigmaPr (Fin.castLE hNM j))⁻¹ * c j := by
      simp only [Matrix.mulVec_smul, inv_mulVec_priorEigenvector hSigmaPr, dotProduct_smul,
        smul_eq_mul, priorEigenvector_dotProduct hSigmaPr, hinj.eq_iff]
      simp [mul_comm]
    rw [hinner, smul_eq_mul]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
  simp [dotProduct, Matrix.mulVec_diagonal]

lemma restrictedObsGram_posSemidef {SigmaL : Matrix (Fin K) (Fin K) ℝ}
    (hSigmaL : SigmaL.PosDef) {SigmaPr : Matrix (Fin M) (Fin M) ℝ}
    (hSigmaPr : SigmaPr.PosDef) (N : ℕ) (hNM : N ≤ M) (obs : X →L[ℝ] (Fin K → ℝ))
    (surrogateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) :
    let Mres := restrictedObsMatrix hSigmaPr N hNM obs surrogateMap θ
    (Mresᵀ * SigmaL⁻¹ * Mres).PosSemidef := by
  intro Mres
  have hSinv := hSigmaL.inv
  refine posSemidef_of_dotProduct_mulVec_nonneg
    (isHermitian_transpose_mul_mul Mres hSinv.1) fun c ↦ ?_
  rw [dotProduct_quadratic_form]
  exact hSinv.posSemidef.re_dotProduct_nonneg (Mres *ᵥ c)

lemma choleskyGram_posSemidef {N : ℕ} (C : Matrix (Fin K) (Fin K) ℝ)
    (Mmat : Matrix (Fin K) (Fin N) ℝ) :
    ((C⁻¹ * Mmat)ᵀ * (C⁻¹ * Mmat)).PosSemidef := by
  set B := C⁻¹ * Mmat
  have hherm : (Bᵀ * B).IsHermitian := by
    rw [Matrix.IsHermitian]
    simp
  refine posSemidef_of_dotProduct_mulVec_nonneg hherm fun c ↦ ?_
  have hquad : c ⬝ᵥ ((Bᵀ * B) *ᵥ c) = (B *ᵥ c) ⬝ᵥ (B *ᵥ c) := by
    simpa using dotProduct_quadratic_form B 1 c
  rw [hquad]
  simp only [dotProduct]
  exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

lemma restrictedDiagInv_posDef {SigmaPr : Matrix (Fin M) (Fin M) ℝ}
    (hSigmaPr : SigmaPr.PosDef) (N : ℕ) (hNM : N ≤ M) :
    (Matrix.diagonal (fun j : Fin N ↦ (priorEigenvalue hSigmaPr (Fin.castLE hNM j))⁻¹)).PosDef :=
  Matrix.PosDef.diagonal fun j ↦ inv_pos.mpr (priorEigenvalue_pos hSigmaPr (Fin.castLE hNM j))

/-- Restricted dimension `min m k + 1 ≤ m + 1` in `Algorithm 3`. -/
def restrictedDim (m k : ℕ) : ℕ := min m k + 1

theorem restrictedDim_def (m k : ℕ) : restrictedDim m k = min m k + 1 := rfl

theorem restrictedDim_le_left (m k : ℕ) : restrictedDim m k ≤ m + 1 :=
  Nat.succ_le_succ (min_le_left m k)

theorem restrictedDim_eq_left {m k : ℕ} (hmk : m ≤ k) : restrictedDim m k = m + 1 := by
  simp [restrictedDim, min_eq_left hmk]

/-- Auxiliary generalized eigenvalue pair `(β̃_{G, N}(θ), u_min(θ))` for `Algorithm 3`. -/
noncomputable def surrogateParamObsAux {SigmaL : Matrix (Fin K) (Fin K) ℝ}
    (hSigmaL : SigmaL.PosDef) {SigmaPr : Matrix (Fin M) (Fin M) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (obs : X →L[ℝ] (Fin K → ℝ)) (surrogateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X)
    (θ : Fin p → ℝ) (n : ℕ) (hnM : n + 1 ≤ M) : ℝ × (Fin M → ℝ) :=
  let hA := restrictedObsGram_posSemidef hSigmaL hSigmaPr (n + 1) hnM obs surrogateMap θ
  let hR := restrictedDiagInv_posDef hSigmaPr (n + 1) hnM
  let cMin := genMinEigenvector hA hR
  let uMin := ∑ j : Fin (n + 1), cMin j • priorEigenvector hSigmaPr (Fin.castLE hnM j)
  (Real.sqrt (genMinEigenvalue hA hR), uMin)

/-- Auxiliary Cholesky-factorized generalized eigenvalue pair `(β̃_{G, N}(θ), u_min(θ))`. -/
noncomputable def surrogateParamObsCholAux (C : Matrix (Fin K) (Fin K) ℝ)
    {SigmaPr : Matrix (Fin M) (Fin M) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (obs : X →L[ℝ] (Fin K → ℝ)) (surrogateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X)
    (θ : Fin p → ℝ) (n : ℕ) (hnM : n + 1 ≤ M) : ℝ × (Fin M → ℝ) :=
  let Mres := restrictedObsMatrix hSigmaPr (n + 1) hnM obs surrogateMap θ
  let hA := choleskyGram_posSemidef C Mres
  let hR := restrictedDiagInv_posDef hSigmaPr (n + 1) hnM
  let cMin := genMinEigenvector hA hR
  let uMin := ∑ j : Fin (n + 1), cMin j • priorEigenvector hSigmaPr (Fin.castLE hnM j)
  (Real.sqrt (genMinEigenvalue hA hR), uMin)

private lemma surrogateParamObsAux_eq_cholAux {C SigmaL : Matrix (Fin K) (Fin K) ℝ}
    (hC : C * Cᵀ = SigmaL) (hSigmaL : SigmaL.PosDef)
    {SigmaPr : Matrix (Fin M) (Fin M) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (obs : X →L[ℝ] (Fin K → ℝ)) (surrogateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X)
    (θ : Fin p → ℝ) (n : ℕ) (hnM : n + 1 ≤ M) :
    surrogateParamObsCholAux C hSigmaPr obs surrogateMap θ n hnM =
      surrogateParamObsAux hSigmaL hSigmaPr obs surrogateMap θ n hnM := by
  have hSinv : SigmaL⁻¹ = (C⁻¹)ᵀ * C⁻¹ := by
    rw [← hC, Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv]
  have hAeq : ∀ Mres : Matrix (Fin K) (Fin (n + 1)) ℝ,
      (C⁻¹ * Mres)ᵀ * (C⁻¹ * Mres) = Mresᵀ * SigmaL⁻¹ * Mres := fun Mres ↦ by
    rw [hSinv, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  simp only [surrogateParamObsCholAux, surrogateParamObsAux, hAeq]

/-- Restricted surrogate parameter observability coefficient (`Algorithm 3`, repaired with `D_N⁻¹`)
over the first `N = restrictedDim m k = min m k + 1` prior eigenvectors. -/
noncomputable def surrogateParamObsVal {k m : ℕ}
    {SigmaL : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hSigmaL : SigmaL.PosDef)
    {SigmaPr : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (obs : X →L[ℝ] (Fin (k + 1) → ℝ))
    (surrogateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) : ℝ :=
  (surrogateParamObsAux hSigmaL hSigmaPr obs surrogateMap θ (min m k)
    (restrictedDim_le_left m k)).1

/-- Restricted surrogate worst-case parameter vector `u_min(θ) = ∑_{j < N} c_min j • φ_j`
returned by `Algorithm 3` (`632_obsComp.tex` & `633_algorithm.tex` line 44). -/
noncomputable def surrogateParamObsDir {k m : ℕ}
    {SigmaL : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hSigmaL : SigmaL.PosDef)
    {SigmaPr : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (obs : X →L[ℝ] (Fin (k + 1) → ℝ))
    (surrogateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) :
    Fin (m + 1) → ℝ :=
  (surrogateParamObsAux hSigmaL hSigmaPr obs surrogateMap θ (min m k)
    (restrictedDim_le_left m k)).2

/-- Cholesky-factorized `Algorithm 3` surrogate parameter observability coefficient using `C_L⁻¹`
directly (with no matrix inversion or positive-definiteness proof obligation on `Σ_L`). -/
noncomputable def surrogateParamObsChol {k m : ℕ} (C : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    {SigmaPr : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (obs : X →L[ℝ] (Fin (k + 1) → ℝ))
    (surrogateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) : ℝ :=
  (surrogateParamObsCholAux C hSigmaPr obs surrogateMap θ (min m k)
    (restrictedDim_le_left m k)).1

/-- Cholesky-factorized `Algorithm 3` worst-case parameter vector `u_min(θ)` using `C_L⁻¹`. -/
noncomputable def surrogateParamObsDirChol {k m : ℕ} (C : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    {SigmaPr : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (obs : X →L[ℝ] (Fin (k + 1) → ℝ))
    (surrogateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) :
    Fin (m + 1) → ℝ :=
  (surrogateParamObsCholAux C hSigmaPr obs surrogateMap θ (min m k)
    (restrictedDim_le_left m k)).2

theorem surrogateParamObsChol_eq {k m : ℕ}
    {C SigmaL : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hC : C * Cᵀ = SigmaL) (hSigmaL : SigmaL.PosDef)
    {SigmaPr : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (obs : X →L[ℝ] (Fin (k + 1) → ℝ))
    (surrogateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) :
    surrogateParamObsChol C hSigmaPr obs surrogateMap θ =
      surrogateParamObsVal hSigmaL hSigmaPr obs surrogateMap θ :=
  congrArg Prod.fst
    (surrogateParamObsAux_eq_cholAux hC hSigmaL hSigmaPr obs surrogateMap θ
      (min m k) (restrictedDim_le_left m k))

theorem surrogateParamObsDirChol_eq {k m : ℕ}
    {C SigmaL : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hC : C * Cᵀ = SigmaL) (hSigmaL : SigmaL.PosDef)
    {SigmaPr : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (obs : X →L[ℝ] (Fin (k + 1) → ℝ))
    (surrogateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) :
    surrogateParamObsDirChol C hSigmaPr obs surrogateMap θ =
      surrogateParamObsDir hSigmaL hSigmaPr obs surrogateMap θ :=
  congrArg Prod.snd
    (surrogateParamObsAux_eq_cholAux hC hSigmaL hSigmaPr obs surrogateMap θ
      (min m k) (restrictedDim_le_left m k))

theorem surrogateParamObsDir_mem_subspace {k m : ℕ}
    {SigmaL : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hSigmaL : SigmaL.PosDef)
    {SigmaPr : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (obs : X →L[ℝ] (Fin (k + 1) → ℝ))
    (surrogateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) :
    surrogateParamObsDir hSigmaL hSigmaPr obs surrogateMap θ ∈
      restrictedPriorSubspace hSigmaPr (restrictedDim m k) (restrictedDim_le_left m k) := by
  rw [mem_restrictedPriorSubspace_iff_exists_sum]
  exact ⟨_, rfl⟩

theorem surrogateParamObsDir_ne_zero {k m : ℕ}
    {SigmaL : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hSigmaL : SigmaL.PosDef)
    {SigmaPr : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (obs : X →L[ℝ] (Fin (k + 1) → ℝ))
    (surrogateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) :
    surrogateParamObsDir hSigmaL hSigmaPr obs surrogateMap θ ≠ 0 := by
  dsimp only [surrogateParamObsDir, surrogateParamObsAux]
  set n := min m k
  have hnM : n + 1 ≤ m + 1 := restrictedDim_le_left m k
  set hA := restrictedObsGram_posSemidef hSigmaL hSigmaPr (n + 1) hnM obs surrogateMap θ
  set hR := restrictedDiagInv_posDef hSigmaPr (n + 1) hnM
  exact fun hsum ↦ genMinEigenvector_ne_zero hA hR
    (restricted_sum_eq_zero hSigmaPr (n + 1) hnM hsum)

private lemma surrogateParamObsAux_val_eq {SigmaL : Matrix (Fin K) (Fin K) ℝ}
    (hSigmaL : SigmaL.PosDef) {SigmaPr : Matrix (Fin M) (Fin M) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (obs : X →L[ℝ] (Fin K → ℝ)) (surrogateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X)
    (θ : Fin p → ℝ) (n : ℕ) (hnM : n + 1 ≤ M) :
    (surrogateParamObsAux hSigmaL hSigmaPr obs surrogateMap θ n hnM).1 =
      paramObsCoefOnSubspace SigmaL SigmaPr
        (paramToObsMap obs surrogateMap θ)
        (restrictedPriorSubspace hSigmaPr (n + 1) hnM) := by
  dsimp only [surrogateParamObsAux]
  set Mres := restrictedObsMatrix hSigmaPr (n + 1) hnM obs surrogateMap θ
  set Dinv := Matrix.diagonal
    (fun j : Fin (n + 1) ↦ (priorEigenvalue hSigmaPr (Fin.castLE hnM j))⁻¹)
  set hA := restrictedObsGram_posSemidef hSigmaL hSigmaPr (n + 1) hnM obs surrogateMap θ
  set hR := restrictedDiagInv_posDef hSigmaPr (n + 1) hnM
  rw [← sInf_sqrt_rayleigh_eq hA hR, paramObsCoefOnSubspace_def]
  congr 1
  ext r
  constructor
  · rintro ⟨c, hc, rfl⟩
    let u : Fin M → ℝ :=
      ∑ j : Fin (n + 1), c j • priorEigenvector hSigmaPr (Fin.castLE hnM j)
    have huU : u ∈ restrictedPriorSubspace hSigmaPr (n + 1) hnM :=
      (mem_restrictedPriorSubspace_iff_exists_sum hSigmaPr (n + 1) hnM u).mpr ⟨c, rfl⟩
    have hu : u ≠ 0 := fun h0 ↦ hc (restricted_sum_eq_zero hSigmaPr (n + 1) hnM h0)
    have hnum : dataNorm SigmaL (paramToObsMap obs surrogateMap θ u) ^ 2 =
        c ⬝ᵥ ((Mresᵀ * SigmaL⁻¹ * Mres) *ᵥ c) := by
      rw [paramToObsMap_apply]
      exact sq_dataNorm_restrictedObsMatrix_mulVec hSigmaL hSigmaPr (n + 1) hnM
        obs surrogateMap θ c
    have hden : priorNorm SigmaPr u ^ 2 = c ⬝ᵥ (Dinv *ᵥ c) :=
      sq_priorNorm_restricted_sum hSigmaPr (n + 1) hnM c
    refine ⟨u, huU, hu, ?_⟩
    rw [← hnum, ← hden, sqrt_sq_div_sq (dataNorm_nonneg _ _) (priorNorm_nonneg _ _)]
  · rintro ⟨u, huU, hu, rfl⟩
    obtain ⟨c, rfl⟩ :=
      (mem_restrictedPriorSubspace_iff_exists_sum hSigmaPr (n + 1) hnM u).mp huU
    have hc : c ≠ 0 := fun h0 ↦ hu (by simp [h0])
    have hnum : dataNorm SigmaL
          (paramToObsMap obs surrogateMap θ
            (∑ j : Fin (n + 1), c j • priorEigenvector hSigmaPr (Fin.castLE hnM j))) ^ 2 =
        c ⬝ᵥ ((Mresᵀ * SigmaL⁻¹ * Mres) *ᵥ c) := by
      rw [paramToObsMap_apply]
      exact sq_dataNorm_restrictedObsMatrix_mulVec hSigmaL hSigmaPr (n + 1) hnM
        obs surrogateMap θ c
    have hden : priorNorm SigmaPr
          (∑ j : Fin (n + 1), c j • priorEigenvector hSigmaPr (Fin.castLE hnM j)) ^ 2 =
        c ⬝ᵥ (Dinv *ᵥ c) :=
      sq_priorNorm_restricted_sum hSigmaPr (n + 1) hnM c
    refine ⟨c, hc, ?_⟩
    rw [← hnum, ← hden, sqrt_sq_div_sq (dataNorm_nonneg _ _) (priorNorm_nonneg _ _)]

theorem surrogateParamObsVal_eq_subspace {k m : ℕ}
    {SigmaL : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hSigmaL : SigmaL.PosDef)
    {SigmaPr : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (obs : X →L[ℝ] (Fin (k + 1) → ℝ))
    (surrogateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) :
    surrogateParamObsVal hSigmaL hSigmaPr obs surrogateMap θ =
      paramObsCoefOnSubspace SigmaL SigmaPr
        (paramToObsMap obs surrogateMap θ)
        (restrictedPriorSubspace hSigmaPr (restrictedDim m k) (restrictedDim_le_left m k)) :=
  surrogateParamObsAux_val_eq hSigmaL hSigmaPr obs surrogateMap θ
    (min m k) (restrictedDim_le_left m k)

theorem surrogateParamObsVal_eq_full {k m : ℕ} (hmk : m ≤ k)
    {SigmaL : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hSigmaL : SigmaL.PosDef)
    {SigmaPr : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (obs : X →L[ℝ] (Fin (k + 1) → ℝ))
    (surrogateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) :
    surrogateParamObsVal hSigmaL hSigmaPr obs surrogateMap θ =
      surrogateParamObsCoef SigmaL SigmaPr obs (fun t u ↦ surrogateMap t u) θ := by
  rw [surrogateParamObsVal_eq_subspace]
  have htop : restrictedPriorSubspace hSigmaPr (restrictedDim m k) (restrictedDim_le_left m k) =
      ⊤ :=
    restrictedPriorSubspace_eq_top hSigmaPr _ _ (by rw [restrictedDim_eq_left hmk])
  rw [htop, paramObsCoefOnSubspace_def, surrogateParamObsCoef_def]
  simp only [Submodule.mem_top, true_and, paramToObsMap_apply]

theorem surrogateParamObsDir_attains {k m : ℕ}
    {SigmaL : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hSigmaL : SigmaL.PosDef)
    {SigmaPr : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (obs : X →L[ℝ] (Fin (k + 1) → ℝ))
    (surrogateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) :
    let uMin := surrogateParamObsDir hSigmaL hSigmaPr obs surrogateMap θ
    dataNorm SigmaL (obs (surrogateMap θ uMin)) / priorNorm SigmaPr uMin =
      surrogateParamObsVal hSigmaL hSigmaPr obs surrogateMap θ := by
  dsimp only [surrogateParamObsDir, surrogateParamObsVal, surrogateParamObsAux]
  set n := min m k
  have hnM : n + 1 ≤ m + 1 := restrictedDim_le_left m k
  set Mres := restrictedObsMatrix hSigmaPr (n + 1) hnM obs surrogateMap θ
  set Dinv := Matrix.diagonal
    (fun j : Fin (n + 1) ↦ (priorEigenvalue hSigmaPr (Fin.castLE hnM j))⁻¹)
  set hA := restrictedObsGram_posSemidef hSigmaL hSigmaPr (n + 1) hnM obs surrogateMap θ
  set hR := restrictedDiagInv_posDef hSigmaPr (n + 1) hnM
  set cMin := genMinEigenvector hA hR
  set uMin := ∑ j : Fin (n + 1), cMin j • priorEigenvector hSigmaPr (Fin.castLE hnM j)
  have hnum : dataNorm SigmaL (obs (surrogateMap θ uMin)) ^ 2 =
      cMin ⬝ᵥ ((Mresᵀ * SigmaL⁻¹ * Mres) *ᵥ cMin) :=
    sq_dataNorm_restrictedObsMatrix_mulVec hSigmaL hSigmaPr (n + 1) hnM
      obs surrogateMap θ cMin
  have hden : priorNorm SigmaPr uMin ^ 2 = cMin ⬝ᵥ (Dinv *ᵥ cMin) :=
    sq_priorNorm_restricted_sum hSigmaPr (n + 1) hnM cMin
  have hray := genMinEigenvalue_eq_rayleigh_min hA hR
  calc dataNorm SigmaL (obs (surrogateMap θ uMin)) / priorNorm SigmaPr uMin
      = Real.sqrt (dataNorm SigmaL (obs (surrogateMap θ uMin)) ^ 2 /
          priorNorm SigmaPr uMin ^ 2) :=
          (sqrt_sq_div_sq (dataNorm_nonneg _ _) (priorNorm_nonneg _ _)).symm
    _ = Real.sqrt (genMinEigenvalue hA hR) := by rw [hnum, hden, hray]

theorem surrogateParamObsVal_le_full {k m : ℕ}
    {SigmaL : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hSigmaL : SigmaL.PosDef)
    {SigmaPr : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (obs : X →L[ℝ] (Fin (k + 1) → ℝ))
    (surrogateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X) (θ : Fin p → ℝ) :
    surrogateParamObsCoef SigmaL SigmaPr obs (fun t u ↦ surrogateMap t u) θ ≤
      surrogateParamObsVal hSigmaL hSigmaPr obs surrogateMap θ := by
  rw [surrogateParamObsVal_eq_subspace]
  set n := min m k
  have hnM : n + 1 ≤ m + 1 := restrictedDim_le_left m k
  let j₀ : Fin (n + 1) := ⟨0, Nat.succ_pos _⟩
  have hnontriv : Nontrivial (restrictedPriorSubspace hSigmaPr (n + 1) hnM) := by
    refine ⟨⟨⟨priorEigenvector hSigmaPr (Fin.castLE hnM j₀),
      Submodule.subset_span ⟨j₀, rfl⟩⟩, 0, fun h ↦ ?_⟩⟩
    exact priorEigenvector_ne_zero hSigmaPr (Fin.castLE hnM j₀) (Subtype.ext_iff.mp h)
  have hle := paramObsCoef_le_paramObsCoefOnSubspace SigmaL SigmaPr
    (paramToObsMap obs surrogateMap θ) hnontriv
  simpa [paramObsCoef_def, surrogateParamObsCoef_def, paramToObsMap_apply, restrictedDim] using hle

/-- Auxiliary generalized eigenvalue helper for `surrogateStateObsVal`. -/
noncomputable def surrogateStateObsAux {SigmaL : Matrix (Fin K) (Fin K) ℝ}
    (hSigmaL : SigmaL.PosDef) {SigmaPr : Matrix (Fin M) (Fin M) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (obs : X →L[ℝ] (Fin K → ℝ)) (surrogateMap : (Fin p → ℝ) → (Fin M → ℝ) →L[ℝ] X)
    (θ : Fin p → ℝ) (hinj : Function.Injective (surrogateMap θ))
    (n : ℕ) (hnM : n + 1 ≤ M) : ℝ :=
  let Sres : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun i j : Fin (n + 1) ↦
      ⟪surrogateMap θ (priorEigenvector hSigmaPr (Fin.castLE hnM i)),
       surrogateMap θ (priorEigenvector hSigmaPr (Fin.castLE hnM j))⟫_ℝ
  let hA := restrictedObsGram_posSemidef hSigmaL hSigmaPr (n + 1) hnM obs surrogateMap θ
  have hS : Sres.PosDef := by
    have hherm : Sres.IsHermitian := by
      rw [Matrix.IsHermitian]; ext i j; simp [Sres, real_inner_comm]
    refine posDef_of_dotProduct_mulVec_pos hherm fun c hc ↦ ?_
    set u := ∑ j : Fin (n + 1), c j • priorEigenvector hSigmaPr (Fin.castLE hnM j)
    have hu : u ≠ 0 := fun h0 ↦ hc (restricted_sum_eq_zero hSigmaPr (n + 1) hnM h0)
    have hxu : surrogateMap θ u ≠ 0 := fun h0 ↦ hu (hinj (by simpa using h0))
    have hquad : c ⬝ᵥ (Sres *ᵥ c) = ‖surrogateMap θ u‖ ^ 2 := by
      dsimp [u, Sres]
      rw [map_sum]
      simp_rw [map_smul]
      exact (sq_norm_sum_smul
        (fun j ↦ surrogateMap θ (priorEigenvector hSigmaPr (Fin.castLE hnM j))) c).symm
    rw [hquad]
    exact sq_pos_of_pos (norm_pos_iff.mpr hxu)
  Real.sqrt (genMinEigenvalue hA hS)

/-- Restricted surrogate state-space observability coefficient (`Algorithm 3` with reduced-order
state Gram matrix `S̃_{i,j} = ⟨x̃_θ(φ_i), x̃_θ(φ_j)⟩_X`). -/
noncomputable def surrogateStateObsVal {k m : ℕ}
    {SigmaL : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hSigmaL : SigmaL.PosDef)
    {SigmaPr : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (obs : X →L[ℝ] (Fin (k + 1) → ℝ))
    (surrogateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X) (θ : Fin p → ℝ)
    (hinj : Function.Injective (surrogateMap θ)) : ℝ :=
  surrogateStateObsAux hSigmaL hSigmaPr obs surrogateMap θ hinj (min m k)
    (restrictedDim_le_left m k)

private lemma genMinEigenvalue_congr {m : ℕ} {A₁ A₂ R₁ R₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA : A₁ = A₂) (hR : R₁ = R₂)
    (hA₁ : A₁.PosSemidef) (hR₁ : R₁.PosDef)
    (hA₂ : A₂.PosSemidef) (hR₂ : R₂.PosDef) :
    genMinEigenvalue hA₁ hR₁ = genMinEigenvalue hA₂ hR₂ := by
  subst hA hR; rfl

private lemma continuous_weightedNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (weightedNorm M) := by
  have hrow : ∀ i : Fin n, Continuous (fun u : Fin n → ℝ ↦ ∑ j : Fin n, M i j * u j) := by
    intro i
    have hsub : ∀ s : Finset (Fin n),
        Continuous (fun u : Fin n → ℝ ↦ ∑ j ∈ s, M i j * u j) := fun s ↦
      Finset.induction_on s continuous_const fun a s ha hs ↦ by
        simp_rw [Finset.sum_insert ha]
        exact Continuous.add (Continuous.mul continuous_const (continuous_apply a)) hs
    exact hsub Finset.univ
  have hquad : Continuous (fun u : Fin n → ℝ ↦ weightedInner M u u) := by
    have hsub : ∀ s : Finset (Fin n),
        Continuous (fun u : Fin n → ℝ ↦ ∑ i ∈ s, u i * ∑ j : Fin n, M i j * u j) := fun s ↦
      Finset.induction_on s continuous_const fun a s ha hs ↦ by
        simp_rw [Finset.sum_insert ha]
        exact Continuous.add (Continuous.mul (continuous_apply a) (hrow a)) hs
    simpa [weightedInner_apply, dotProduct, Matrix.mulVec] using hsub Finset.univ
  exact hquad.sqrt

theorem surrogateStateObsVal_eq_full {k m : ℕ} (hmk : m ≤ k)
    {SigmaL : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hSigmaL : SigmaL.PosDef)
    {SigmaPr : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hSigmaPr : SigmaPr.PosDef)
    (obs : X →L[ℝ] (Fin (k + 1) → ℝ))
    (surrogateMap : (Fin p → ℝ) → (Fin (m + 1) → ℝ) →L[ℝ] X) (θ : Fin p → ℝ)
    (hinj : Function.Injective (surrogateMap θ)) :
    surrogateStateObsVal hSigmaL hSigmaPr obs surrogateMap θ hinj =
      surrogateStateObsCoef SigmaL obs (fun t u ↦ surrogateMap t u) θ := by
  have hη : 0 < stateSensitivityMin SigmaPr surrogateMap θ := by
    let S : Set (Fin (m + 1) → ℝ) := Metric.sphere 0 1
    let u₀ : Fin (m + 1) → ℝ := Pi.single 0 1
    have hu₀_mem : u₀ ∈ S := by
      dsimp [S]
      rw [Metric.mem_sphere, dist_zero_right]
      simp only [u₀]
      rw [Pi.norm_single, norm_one]
    let f : (Fin (m + 1) → ℝ) → ℝ := fun u ↦ ‖surrogateMap θ u‖ / priorNorm SigmaPr u
    have hf_cont : ContinuousOn f S :=
      (continuous_norm.comp (surrogateMap θ).continuous).continuousOn.div
        (continuous_weightedNorm SigmaPr⁻¹).continuousOn
        fun u hu ↦ (priorNorm_pos hSigmaPr (ne_zero_of_mem_sphere one_ne_zero ⟨u, hu⟩)).ne'
    obtain ⟨v, hv_mem, hv_min⟩ := (isCompact_sphere (0 : Fin (m + 1) → ℝ) 1).exists_isMinOn
      ⟨u₀, hu₀_mem⟩ hf_cont
    have hv_ne : v ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨v, hv_mem⟩
    have hfv_pos : 0 < f v := div_pos
      (norm_pos_iff.mpr fun h0 ↦ hv_ne (hinj (by simpa using h0))) (priorNorm_pos hSigmaPr hv_ne)
    rw [stateSensitivityMin_def]
    refine lt_of_lt_of_le hfv_pos (le_csInf ⟨f v, v, hv_ne, rfl⟩ ?_)
    rintro r ⟨u, hu, rfl⟩
    have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
    set w : Fin (m + 1) → ℝ := ‖u‖⁻¹ • u
    have hw_mem : w ∈ S := by
      dsimp [S]
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hunorm), inv_mul_cancel₀ hunorm.ne']
    have hfw : f w = f u := by
      have hnum : ‖surrogateMap θ w‖ = ‖u‖⁻¹ * ‖surrogateMap θ u‖ := by
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hunorm)]
      have hden : priorNorm SigmaPr w = ‖u‖⁻¹ * priorNorm SigmaPr u := by
        rw [priorNorm_smul SigmaPr, abs_of_pos (inv_pos.mpr hunorm)]
      simp only [f, hnum, hden, mul_div_mul_left _ _ (inv_ne_zero hunorm.ne')]
    change f v ≤ f u
    rw [← hfw]
    exact hv_min hw_mem
  have hobs_eq := stateObsCoef_eq_sqrt_genMinEigenvalue hSigmaL hSigmaPr obs surrogateMap θ hη
  have hstate_eq : stateObsCoef SigmaL obs (stateSubspace surrogateMap θ) =
      surrogateStateObsCoef SigmaL obs (fun t u ↦ surrogateMap t u) θ := by
    rw [stateObsCoef_def, surrogateStateObsCoef_def]
    congr 1
    ext r
    constructor
    · rintro ⟨x, hxW, hxne, rfl⟩
      obtain ⟨u, rfl⟩ := (mem_stateSubspace_iff surrogateMap θ x).mp hxW
      exact ⟨u, fun h0 ↦ hxne (by simp [h0]), rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨surrogateMap θ u, (mem_stateSubspace_iff surrogateMap θ _).mpr ⟨u, rfl⟩,
        fun h0 ↦ hu (hinj (by simpa using h0)), rfl⟩
  rw [← hstate_eq, hobs_eq]
  have hAux_min : ∀ (n : ℕ) (hnM : n + 1 ≤ m + 1), n = m →
      surrogateStateObsAux hSigmaL hSigmaPr obs surrogateMap θ hinj n hnM =
        surrogateStateObsAux hSigmaL hSigmaPr obs surrogateMap θ hinj m (le_refl _) := by
    rintro n hnM rfl; rfl
  rw [surrogateStateObsVal, hAux_min (min m k) (restrictedDim_le_left m k) (min_eq_left hmk)]
  exact congrArg Real.sqrt (genMinEigenvalue_congr (by simp [obsEigenGram_def]; rfl) rfl _ _ _ _)

end ObsEigenComputation

end Papers.arxiv_2301_12019
