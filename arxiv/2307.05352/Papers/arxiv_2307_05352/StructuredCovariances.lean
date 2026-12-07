module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Baur, Benedikt Fesl, Wolfgang
   Utschick, "Leveraging Variational Autoencoders for Parameterized MMSE Estimation",
   arXiv:2307.05352 (v3), https://arxiv.org/abs/2307.05352, DOI:
   https://doi.org/10.1109/TSP.2024.3439097. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05352.VaePreliminaries
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Structured DFT Covariances, MIMO Vectorization, and VAE Training Objectives

Formalizes the circulant and block-circulant Kronecker-DFT covariance parameterizations from
Sections III-B, IV, and IV-A of `arXiv:2307.05352v3`.

## Main declarations

- `Papers.arxiv_2307_05352.kroneckerDftMatrix_mem_unitaryGroup`,
  `Papers.arxiv_2307_05352.vec_mimoObservation_eq`,
  `Papers.arxiv_2307_05352.kronecker_transpose_mul_one_mem_unitaryGroup`,
  `Papers.arxiv_2307_05352.blockCirculantDftCov_one_left_eq_circulantDftCov`: Kronecker DFT
  unitarity, MIMO pilot observation vectorization (`eq:system-mimo`), and the SIMO (`N_tx = 1`)
  specialization relating `eq:block-circ-vae` and `eq:circulant`.
- `Papers.arxiv_2307_05352.isHermitian_spectralCov`,
  `Papers.arxiv_2307_05352.posSemidef_spectralCov`,
  `Papers.arxiv_2307_05352.posDef_spectralCov`,
  `Papers.arxiv_2307_05352.spectralCov_mul`,
  `Papers.arxiv_2307_05352.spectralCov_inv`,
  `Papers.arxiv_2307_05352.det_smul_spectralCov`: Hermitian symmetry, positivity, spectral
  calculus, exact inversion, and determinant formulas for `spectralCov`, `circulantDftCov`, and
  `blockCirculantDftCov` (`eq:circulant`, `eq:block-circ-vae`).
- `Papers.arxiv_2307_05352.negDecoderLogLikelihood_spectralCov`,
  `Papers.arxiv_2307_05352.neg_vaeElbo_vaeNoisyBatchLoss_eq`,
  `Papers.arxiv_2307_05352.neg_vaeElbo_vaeGenieBatchLoss_eq`,
  `Papers.arxiv_2307_05352.neg_vaeElbo_vaeRealBatchLoss_eq`: diagonalized negative decoder
  log-likelihood (`eq:dec-like-diag`) and negative-ELBO training loss reductions for `VAE-noisy`,
  `VAE-genie`, and `VAE-real` (`eq:loss_training`, Table I).

## Source correspondence

- `content/model.tex`: circulant covariance
  parameterization.
- `content/practical.tex` (`\label{eq:system-mimo}`–`\label{eq:loss_training}`, Table I): MIMO
  vectorization, unitary Kronecker-DFT covariance, SIMO reduction, diagonal log-likelihood, and
  training losses.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_05352

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder InnerProductSpace Matrix Kronecker

/-! ### 1. Unitary Kronecker DFT, MIMO Vectorization & SIMO Specialization -/

section KroneckerDftAndMimo

/-- The normalized 2D DFT matrix `Q = F_{N_tx} ⊗ F_{N_rx}` is unitary whenever `N_tx ≠ 0` and
`N_rx ≠ 0` (`content/practical.tex:37`). -/
theorem kroneckerDftMatrix_mem_unitaryGroup (Ntx Nrx : ℕ) [NeZero Ntx] [NeZero Nrx] :
    kroneckerDftMatrix Ntx Nrx ∈ Matrix.unitaryGroup (Fin Ntx × Fin Nrx) ℂ := by
  rw [kroneckerDftMatrix_def]
  exact Matrix.kronecker_mem_unitary (Matrix.dftMatrix_mem_unitaryGroup Ntx)
    (Matrix.dftMatrix_mem_unitaryGroup Nrx)

/-- Left-multiplication of `Q = F_{N_tx} ⊗ F_{N_rx}` by its conjugate transpose equals `1`. -/
theorem kroneckerDftMatrix_conjTranspose_mul_self (Ntx Nrx : ℕ) [NeZero Ntx] [NeZero Nrx] :
    (kroneckerDftMatrix Ntx Nrx)ᴴ * kroneckerDftMatrix Ntx Nrx = 1 :=
  (Matrix.mem_unitaryGroup_iff').mp (kroneckerDftMatrix_mem_unitaryGroup Ntx Nrx)

/-- Right-multiplication of `Q = F_{N_tx} ⊗ F_{N_rx}` by its conjugate transpose equals `1`. -/
theorem kroneckerDftMatrix_mul_conjTranspose (Ntx Nrx : ℕ) [NeZero Ntx] [NeZero Nrx] :
    kroneckerDftMatrix Ntx Nrx * (kroneckerDftMatrix Ntx Nrx)ᴴ = 1 :=
  (Matrix.mem_unitaryGroup_iff).mp (kroneckerDftMatrix_mem_unitaryGroup Ntx Nrx)

/-- Vectorization of the MIMO observation `Y = H X + N` (`eq:system-mimo`,
`content/practical.tex:8-15`): `vec(H X + N) = (Xᵀ ⊗ I) vec(H) + vec(N)`. -/
theorem vec_mimoObservation_eq {Nrx Ntx Np : ℕ}
    (H : Matrix (Fin Nrx) (Fin Ntx) ℂ) (X : Matrix (Fin Ntx) (Fin Np) ℂ)
    (N : Matrix (Fin Nrx) (Fin Np) ℂ) :
    (H * X + N).vec =
      (Xᵀ ⊗ₖ (1 : Matrix (Fin Nrx) (Fin Nrx) ℂ)) *ᵥ H.vec + N.vec := by
  rw [Matrix.vec_add, Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose, Matrix.one_mul]

/-- When the square pilot matrix `X ∈ ℂ^{N_tx × N_tx}` is unitary, the vectorized observation
operator `A = Xᵀ ⊗ I_{N_rx}` is unitary (`content/practical.tex:22-23`). -/
theorem kronecker_transpose_mul_one_mem_unitaryGroup (Ntx Nrx : ℕ)
    {X : Matrix (Fin Ntx) (Fin Ntx) ℂ} (hX : X ∈ Matrix.unitaryGroup (Fin Ntx) ℂ) :
    (Xᵀ ⊗ₖ (1 : Matrix (Fin Nrx) (Fin Nrx) ℂ)) ∈
      Matrix.unitaryGroup (Fin Ntx × Fin Nrx) ℂ := by
  refine Matrix.kronecker_mem_unitary (Matrix.transpose_mem_unitaryGroup_iff.mpr hX) ?_
  rw [Matrix.mem_unitaryGroup_iff]
  simp

/-- The 1-point DFT matrix `dftMatrix 1` equals `1 : Matrix (Fin 1) (Fin 1) ℂ`. -/
theorem dftMatrix_one : Matrix.dftMatrix 1 = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.dftMatrix_apply]

/-- SIMO (`N_tx = 1`) equivalence between `blockCirculantDftCov` (`eq:block-circ-vae`) and
`circulantDftCov` (`eq:circulant`) along the canonical index equivalence
`Fin 1 × Fin N_rx ≃ Fin N_rx` (`content/practical.tex:39`). -/
theorem blockCirculantDftCov_one_left_eq_circulantDftCov (Nrx : ℕ)
    (c : Fin 1 × Fin Nrx → ℝ) :
    (blockCirculantDftCov c).submatrix (Equiv.uniqueProd (Fin Nrx) (Fin 1)).symm
        (Equiv.uniqueProd (Fin Nrx) (Fin 1)).symm =
      circulantDftCov (fun i ↦ c (0, i)) := by
  let e : Fin 1 × Fin Nrx ≃ Fin Nrx := Equiv.uniqueProd (Fin Nrx) (Fin 1)
  have hQ : ∀ p q : Fin Nrx,
      kroneckerDftMatrix 1 Nrx (e.symm p) (e.symm q) = Matrix.dftMatrix Nrx p q := by
    intro p q
    simp [kroneckerDftMatrix_def, e, dftMatrix_one]
  ext i j
  simp only [Matrix.submatrix_apply, blockCirculantDftCov_def, circulantDftCov_def,
    spectralCov_def, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  rw [Finset.sum_congr rfl fun k _ ↦ by
    rw [Fintype.sum_prod_type, Fin.sum_univ_one]]
  rw [Fintype.sum_prod_type, Fin.sum_univ_one]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hi : (e.symm i) = (0, i) := rfl
    have hq : kroneckerDftMatrix 1 Nrx (0, r) (0, i) = Matrix.dftMatrix Nrx r i := by
      simpa [e] using hQ r i
    have hk' :
        star (kroneckerDftMatrix 1 Nrx (0, r)
          ((Equiv.uniqueProd (Fin Nrx) (Fin 1)).symm i)) =
        (Matrix.dftMatrix Nrx)ᴴ i r := by
      have hq' :
          kroneckerDftMatrix 1 Nrx (0, r) ((Equiv.uniqueProd (Fin Nrx) (Fin 1)).symm i) =
            Matrix.dftMatrix Nrx r i := hQ r i
      rw [hq']
      rfl
    rw [hk']
    by_cases hkr : r = k <;> simp [hkr]
  · exact hQ k j

end KroneckerDftAndMimo

/-! ### 2. Spectral Covariance Calculus: Positivity, Inversion & Determinant -/

section SpectralCovCalculus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Any spectral parameterization `Qᴴ diag(c) Q` with real entries `c : ι → ℝ` is Hermitian. -/
theorem isHermitian_spectralCov (Q : Matrix ι ι ℂ) (c : ι → ℝ) :
    (spectralCov Q c).IsHermitian := by
  have hdiag : (Matrix.diagonal fun i : ι ↦ (c i : ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [spectralCov_def, Matrix.IsHermitian, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hdiag.eq, Matrix.mul_assoc]

/-- `Qᴴ diag(c) Q` is positive semidefinite whenever `0 ≤ c i` for all `i`. -/
theorem posSemidef_spectralCov (Q : Matrix ι ι ℂ) {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) :
    (spectralCov Q c).PosSemidef := by
  have hdiag : (Matrix.diagonal fun i : ι ↦ (c i : ℂ)).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact_mod_cast hc i
  rw [spectralCov_def]
  exact hdiag.conjTranspose_mul_mul_same Q

/-- `Qᴴ diag(c) Q` is positive definite whenever `Q ∈ Matrix.unitaryGroup ι ℂ` and `0 < c i`
for all `i`. -/
theorem posDef_spectralCov {Q : Matrix ι ι ℂ} (hQ : Q ∈ Matrix.unitaryGroup ι ℂ)
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    (spectralCov Q c).PosDef := by
  have hdiag : (Matrix.diagonal fun i : ι ↦ (c i : ℂ)).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    exact_mod_cast hc i
  have hQQH : Q * Qᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp hQ
  have hQHQ : Qᴴ * Q = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hQ
  have hQunit : IsUnit Q := ⟨⟨Q, Qᴴ, hQQH, hQHQ⟩, rfl⟩
  simpa [spectralCov_def, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using
    (Matrix.IsUnit.posDef_star_left_conjugate_iff hQunit).mpr hdiag

/-- Multiplication of spectral covariances with the same unitary `Q` multiplies their eigenvalues:
`(Qᴴ diag(c₁) Q) * (Qᴴ diag(c₂) Q) = Qᴴ diag(c₁ ⊙ c₂) Q`. -/
theorem spectralCov_mul {Q : Matrix ι ι ℂ} (hQ : Q ∈ Matrix.unitaryGroup ι ℂ)
    (c₁ c₂ : ι → ℝ) :
    spectralCov Q c₁ * spectralCov Q c₂ = spectralCov Q (fun i ↦ c₁ i * c₂ i) := by
  have hQQH : Q * Qᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp hQ
  calc
    spectralCov Q c₁ * spectralCov Q c₂
        = Qᴴ * Matrix.diagonal (fun i ↦ (c₁ i : ℂ)) * (Q * Qᴴ) *
            Matrix.diagonal (fun i ↦ (c₂ i : ℂ)) * Q := by
          simp only [spectralCov_def, Matrix.mul_assoc]
    _ = Qᴴ * (Matrix.diagonal (fun i ↦ (c₁ i : ℂ)) * Matrix.diagonal (fun i ↦ (c₂ i : ℂ))) * Q := by
          rw [hQQH, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = spectralCov Q (fun i ↦ c₁ i * c₂ i) := by
          rw [Matrix.diagonal_mul_diagonal, spectralCov_def]
          congr 2
          ext i j
          by_cases hij : i = j <;> simp [hij]

/-- Exact inversion of unitary spectral covariances (`content/model.tex:101`):
`(Qᴴ diag(c) Q)⁻¹ = Qᴴ diag(c⁻¹) Q` when `Q ∈ Matrix.unitaryGroup ι ℂ` and `∀ i, c i ≠ 0`. -/
theorem spectralCov_inv {Q : Matrix ι ι ℂ} (hQ : Q ∈ Matrix.unitaryGroup ι ℂ)
    {c : ι → ℝ} (hc : ∀ i, c i ≠ 0) :
    (spectralCov Q c)⁻¹ = spectralCov Q (fun i ↦ (c i)⁻¹) := by
  refine Matrix.inv_eq_left_inv ?_
  rw [spectralCov_mul hQ]
  have hdiag1 : Matrix.diagonal (fun i : ι ↦ (((c i)⁻¹ * c i : ℝ) : ℂ)) = 1 := by
    rw [← Matrix.diagonal_one]
    congr 1
    ext i
    simp [inv_mul_cancel₀ (hc i)]
  have hQHQ : Qᴴ * Q = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hQ
  rw [spectralCov_def, hdiag1, Matrix.mul_one, hQHQ]

/-- Positive-semidefinite specialization of `circulantDftCov` (`eq:circulant`). -/
theorem posSemidef_circulantDftCov (N : ℕ) {c : Fin N → ℝ} (hc : ∀ i, 0 ≤ c i) :
    (circulantDftCov c).PosSemidef := by
  simpa only [circulantDftCov_def, spectralCov_def] using
    posSemidef_spectralCov (Matrix.dftMatrix N) hc

/-- Positive-definite specialization of `circulantDftCov` (`eq:circulant`) for `N ≠ 0`. -/
theorem posDef_circulantDftCov (N : ℕ) [NeZero N] {c : Fin N → ℝ} (hc : ∀ i, 0 < c i) :
    (circulantDftCov c).PosDef := by
  simpa only [circulantDftCov_def, spectralCov_def] using
    posDef_spectralCov (Matrix.dftMatrix_mem_unitaryGroup N) hc

/-- Exact inverse of `circulantDftCov c` (`eq:circulant`, `content/model.tex:101`). -/
theorem circulantDftCov_inv (N : ℕ) [NeZero N] {c : Fin N → ℝ} (hc : ∀ i, c i ≠ 0) :
    (circulantDftCov c)⁻¹ = circulantDftCov (fun i ↦ (c i)⁻¹) := by
  have h := spectralCov_inv (Matrix.dftMatrix_mem_unitaryGroup N) hc
  simpa only [circulantDftCov_def, spectralCov_def] using h

/-- Positive-semidefinite specialization of `blockCirculantDftCov` (`eq:block-circ-vae`). -/
theorem posSemidef_blockCirculantDftCov (Ntx Nrx : ℕ) {c : Fin Ntx × Fin Nrx → ℝ}
    (hc : ∀ i, 0 ≤ c i) :
    (blockCirculantDftCov c).PosSemidef := by
  rw [blockCirculantDftCov_def]
  exact posSemidef_spectralCov (kroneckerDftMatrix Ntx Nrx) hc

/-- Positive-definite specialization of `blockCirculantDftCov` (`eq:block-circ-vae`). -/
theorem posDef_blockCirculantDftCov (Ntx Nrx : ℕ) [NeZero Ntx] [NeZero Nrx]
    {c : Fin Ntx × Fin Nrx → ℝ} (hc : ∀ i, 0 < c i) :
    (blockCirculantDftCov c).PosDef := by
  rw [blockCirculantDftCov_def]
  exact posDef_spectralCov (kroneckerDftMatrix_mem_unitaryGroup Ntx Nrx) hc

/-- Exact inverse of `blockCirculantDftCov c` (`eq:block-circ-vae`). -/
theorem blockCirculantDftCov_inv (Ntx Nrx : ℕ) [NeZero Ntx] [NeZero Nrx]
    {c : Fin Ntx × Fin Nrx → ℝ} (hc : ∀ i, c i ≠ 0) :
    (blockCirculantDftCov c)⁻¹ = blockCirculantDftCov (fun i ↦ (c i)⁻¹) := by
  rw [blockCirculantDftCov_def, blockCirculantDftCov_def]
  exact spectralCov_inv (kroneckerDftMatrix_mem_unitaryGroup Ntx Nrx) hc

/-- Determinant of a scalar multiple `(α : ℂ) • spectralCov Q c` for unitary `Q`:
`det (α Qᴴ diag(c) Q) = ∏ i, α * c_i`. -/
theorem det_smul_spectralCov {Q : Matrix ι ι ℂ} (hQ : Q ∈ Matrix.unitaryGroup ι ℂ)
    (α : ℂ) (c : ι → ℝ) :
    (α • spectralCov Q c).det = ∏ i : ι, α * (c i : ℂ) := by
  have hQHQ : Qᴴ * Q = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hQ
  have hsmul : α • spectralCov Q c =
      Qᴴ * Matrix.diagonal (fun i : ι ↦ α * (c i : ℂ)) * Q := by
    have hdiag : α • Matrix.diagonal (fun i : ι ↦ (c i : ℂ)) =
        Matrix.diagonal (fun i : ι ↦ α * (c i : ℂ)) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [spectralCov_def, ← smul_mul_assoc, ← mul_smul_comm, hdiag]
  rw [hsmul, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_right_comm]
  have hconj : Qᴴ.det * Q.det = 1 := by
    rw [← Matrix.det_mul, hQHQ, Matrix.det_one]
  rw [hconj, one_mul]

/-- Real part of `det ((π : ℂ) • spectralCov Q c)` for unitary `Q`. -/
theorem re_det_pi_smul_spectralCov {Q : Matrix ι ι ℂ} (hQ : Q ∈ Matrix.unitaryGroup ι ℂ)
    (c : ι → ℝ) :
    (((Real.pi : ℂ) • spectralCov Q c).det).re = ∏ i : ι, Real.pi * c i := by
  rw [det_smul_spectralCov hQ]
  have hcast : (∏ i : ι, (Real.pi : ℂ) * (c i : ℂ)) = ((∏ i : ι, Real.pi * c i : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.ofReal_re]

end SpectralCovCalculus

/-! ### 3. Diagonalized Log-Likelihood (`eq:dec-like-diag`) & Table I Training Losses -/

section TrainingLosses

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

private theorem mulVec_conj_eq_star_vecMul {m n : Type*} [Fintype n]
    (M : Matrix m n ℂ) (v : n → ℂ) :
    star v ᵥ* Mᴴ = star (M *ᵥ v) := by
  ext j
  simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]

/-- Quadratic-form diagonalization: `star (h - μ) ⬝ᵥ (spectralCov Q c)⁻¹ *ᵥ (h - μ)` equals
`∑ i, (c i)⁻¹ * ‖(Q *ᵥ h) i - (Q *ᵥ μ) i‖ ^ 2` when `Q ∈ Matrix.unitaryGroup ι ℂ` and `c i ≠ 0`. -/
theorem quadForm_spectralCov_inv_re {Q : Matrix ι ι ℂ} (hQ : Q ∈ Matrix.unitaryGroup ι ℂ)
    {c : ι → ℝ} (hc : ∀ i, c i ≠ 0) (μ h : ι → ℂ) :
    (star (h - μ) ⬝ᵥ (spectralCov Q c)⁻¹ *ᵥ (h - μ)).re =
      ∑ i : ι, (c i)⁻¹ * ‖(Q *ᵥ h) i - (Q *ᵥ μ) i‖ ^ 2 := by
  rw [spectralCov_inv hQ hc, spectralCov_def]
  set v : ι → ℂ := Q *ᵥ (h - μ)
  have hv_eq : ∀ i : ι, v i = (Q *ᵥ h) i - (Q *ᵥ μ) i := fun i ↦ by
    simp [v, Matrix.mulVec_sub]
  have hstar_mul : star (h - μ) ᵥ* Qᴴ = star v := mulVec_conj_eq_star_vecMul Q (h - μ)
  have hquad :
      star (h - μ) ⬝ᵥ ((Qᴴ * Matrix.diagonal fun i ↦ (((c i)⁻¹ : ℝ) : ℂ)) * Q) *ᵥ (h - μ) =
        star v ⬝ᵥ (Matrix.diagonal fun i ↦ (((c i)⁻¹ : ℝ) : ℂ)) *ᵥ v := by
    rw [Matrix.mul_assoc Qᴴ (Matrix.diagonal fun i ↦ (((c i)⁻¹ : ℝ) : ℂ)) Q, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hstar_mul]
  have hquad' :
      star (h - μ) ⬝ᵥ ((Qᴴ * Matrix.diagonal fun i ↦ (((c i)⁻¹ : ℝ) : ℂ)) * Q) *ᵥ (h - μ) =
        ∑ i : ι, star (v i) * (((c i)⁻¹ : ℝ) : ℂ) * v i := by
    rw [hquad, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec_diagonal, mul_assoc]
    rfl
  rw [hquad', Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hnorm : (star (v i) * (((c i)⁻¹ : ℝ) : ℂ) * v i).re = (c i)⁻¹ * ‖v i‖ ^ 2 := by
    rw [mul_right_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
  rw [hnorm, hv_eq i]

/-- Diagonalized negative decoder log-likelihood identity (`eq:dec-like-diag`,
`content/practical.tex:59-62`): when `C = Qᴴ diag(c) Q` with unitary `Q` and `∀ i, 0 < c i`,
`negDecoderLogLikelihood μ C h = diagNegDecoderLogLikelihood Q μ (fun i ↦ (c i)⁻¹) h`. -/
theorem negDecoderLogLikelihood_spectralCov {Q : Matrix ι ι ℂ} (hQ : Q ∈ Matrix.unitaryGroup ι ℂ)
    (μ : ι → ℂ) {c : ι → ℝ} (hc : ∀ i, 0 < c i) (h : ι → ℂ) :
    negDecoderLogLikelihood μ (spectralCov Q c) h =
      diagNegDecoderLogLikelihood Q μ (fun i ↦ (c i)⁻¹) h := by
  have hpos_prod : ∀ i ∈ (Finset.univ : Finset ι), Real.pi * c i ≠ 0 :=
    fun i _ ↦ (mul_pos Real.pi_pos (hc i)).ne'
  have hlog_det : Real.log (((Real.pi : ℂ) • spectralCov Q c).det).re =
      (Fintype.card ι : ℝ) * Real.log Real.pi + ∑ i : ι, (-Real.log (c i)⁻¹) := by
    rw [re_det_pi_smul_spectralCov hQ c, Real.log_prod hpos_prod]
    simp_rw [Real.log_mul Real.pi_pos.ne' (hc _).ne', Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, Real.log_inv, neg_neg]
  rw [negDecoderLogLikelihood_def, diagNegDecoderLogLikelihood_def, hlog_det,
    quadForm_spectralCov_inv_re hQ (fun i ↦ (hc i).ne') μ h]
  simp_rw [sub_eq_add_neg, Finset.sum_add_distrib]
  ring

private theorem mul_conjTranspose_mem_unitaryGroup {Q A : Matrix ι ι ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup ι ℂ) (hA : A ∈ Matrix.unitaryGroup ι ℂ) :
    Q * Aᴴ ∈ Matrix.unitaryGroup ι ℂ := by
  have hAH : Aᴴ ∈ Matrix.unitaryGroup ι ℂ :=
    (Matrix.mem_unitaryGroup_iff).mpr (by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hA)
  exact Submonoid.mul_mem (Matrix.unitaryGroup ι ℂ) hQ hAH

/-- `VAE-noisy` Table I / `eq:loss_training` negative-ELBO identity
(`content/practical.tex:71-76`): for `C_θ(z) = Qᴴ diag(c_θ(z)) Q` with unitary `Q`, `0 < c_θ z i`,
`0 < σ_φ j`, and `q_φ(· | y)`-integrable decoder log-likelihood, `-vaeElbo` equals
`(N log π - N_L / 2) + E_q[vaeNoisyBatchLoss ...]`. -/
theorem neg_vaeElbo_vaeNoisyBatchLoss_eq {Q : Matrix ι ι ℂ} (hQ : Q ∈ Matrix.unitaryGroup ι ℂ)
    (μ_φ : EuclideanSpace ℝ κ) {σ_φ : κ → ℝ} (hσ : ∀ j, 0 < σ_φ j)
    {μ_θ : EuclideanSpace ℝ κ → ι → ℂ} {c_θ : EuclideanSpace ℝ κ → ι → ℝ}
    (hc : ∀ z i, 0 < c_θ z i) (h : ι → ℂ)
    (hInt : Integrable (fun z ↦ negDecoderLogLikelihood (μ_θ z) (spectralCov Q (c_θ z)) h)
      (variationalEncoderMeasure μ_φ σ_φ)) :
    -vaeElbo (variationalEncoderMeasure μ_φ σ_φ) (latentPriorMeasure κ)
        μ_θ (fun z ↦ spectralCov Q (c_θ z)) h =
      ((Fintype.card ι : ℝ) * Real.log Real.pi - (Fintype.card κ : ℝ) / 2) +
        ∫ z, vaeNoisyBatchLoss Q (μ_θ z) (fun i ↦ (c_θ z i)⁻¹) μ_φ σ_φ h
          ∂variationalEncoderMeasure μ_φ σ_φ := by
  have hC : ∀ z, (spectralCov Q (c_θ z)).PosDef := fun z ↦ posDef_spectralCov hQ (hc z)
  have hProb : IsProbabilityMeasure (variationalEncoderMeasure μ_φ σ_φ) := by
    rw [variationalEncoderMeasure_def]; infer_instance
  rw [neg_vaeElbo_variationalEncoder_eq μ_φ hσ hC h]
  let decFun : EuclideanSpace ℝ κ → ℝ :=
    fun z ↦ ∑ i : ι, ((c_θ z i)⁻¹ * ‖(Q *ᵥ h) i - (Q *ᵥ μ_θ z) i‖ ^ 2 -
      Real.log (c_θ z i)⁻¹)
  let klConst : ℝ := ∑ j : κ, (-Real.log (σ_φ j) + (2⁻¹ : ℝ) * (μ_φ.ofLp j ^ 2 + σ_φ j ^ 2))
  have hdec_pt : (fun z ↦ negDecoderLogLikelihood (μ_θ z) (spectralCov Q (c_θ z)) h) =
      fun z ↦ (Fintype.card ι : ℝ) * Real.log Real.pi + decFun z := by
    ext z
    rw [negDecoderLogLikelihood_spectralCov hQ (μ_θ z) (hc z) h, diagNegDecoderLogLikelihood_def]
  have hdec_int : Integrable decFun (variationalEncoderMeasure μ_φ σ_φ) := by
    rw [hdec_pt] at hInt
    refine (hInt.sub (integrable_const ((Fintype.card ι : ℝ) * Real.log Real.pi))).congr
      (Filter.Eventually.of_forall fun z ↦ ?_)
    change (Fintype.card ι : ℝ) * Real.log Real.pi + decFun z -
      (Fintype.card ι : ℝ) * Real.log Real.pi = decFun z
    ring
  have hkl_split : analyticEncoderKL μ_φ σ_φ = -((Fintype.card κ : ℝ) / 2) + klConst := by
    rw [analyticEncoderKL_def, mul_sub, Finset.mul_sum]
    have hsum : (∑ j : κ, (2⁻¹ : ℝ) * (-Real.log (σ_φ j ^ 2) + μ_φ.ofLp j ^ 2 + σ_φ j ^ 2)) =
        klConst := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hlog_sq : Real.log (σ_φ j ^ 2) = 2 * Real.log (σ_φ j) := by
        rw [Real.log_pow]; norm_num
      rw [hlog_sq]
      ring
    rw [hsum]
    ring
  have hloss_pt : (fun z ↦ vaeNoisyBatchLoss Q (μ_θ z) (fun i ↦ (c_θ z i)⁻¹) μ_φ σ_φ h) =
      fun z ↦ decFun z + klConst := by
    ext z; rw [vaeNoisyBatchLoss_def]
  rw [hdec_pt, integral_add (integrable_const _) hdec_int, integral_const, probReal_univ, one_smul,
    hkl_split, hloss_pt, integral_add hdec_int (integrable_const _), integral_const, probReal_univ,
    one_smul]
  ring

/-- `VAE-genie` Table I (`content/practical.tex:77-78` and Table I row 1) negative-ELBO identity
with ground-truth encoder parameters `(μ_φ(h), σ_φ(h))`. -/
theorem neg_vaeElbo_vaeGenieBatchLoss_eq {Q : Matrix ι ι ℂ} (hQ : Q ∈ Matrix.unitaryGroup ι ℂ)
    (μ_φ_h : EuclideanSpace ℝ κ) {σ_φ_h : κ → ℝ} (hσ : ∀ j, 0 < σ_φ_h j)
    {μ_θ : EuclideanSpace ℝ κ → ι → ℂ} {c_θ : EuclideanSpace ℝ κ → ι → ℝ}
    (hc : ∀ z i, 0 < c_θ z i) (h : ι → ℂ)
    (hInt : Integrable (fun z ↦ negDecoderLogLikelihood (μ_θ z) (spectralCov Q (c_θ z)) h)
      (variationalEncoderMeasure μ_φ_h σ_φ_h)) :
    -vaeElbo (variationalEncoderMeasure μ_φ_h σ_φ_h) (latentPriorMeasure κ)
        μ_θ (fun z ↦ spectralCov Q (c_θ z)) h =
      ((Fintype.card ι : ℝ) * Real.log Real.pi - (Fintype.card κ : ℝ) / 2) +
        ∫ z, vaeGenieBatchLoss Q (μ_θ z) (fun i ↦ (c_θ z i)⁻¹) μ_φ_h σ_φ_h h
          ∂variationalEncoderMeasure μ_φ_h σ_φ_h := by
  simpa only [vaeGenieBatchLoss_def] using
    neg_vaeElbo_vaeNoisyBatchLoss_eq hQ μ_φ_h hσ hc h hInt

/-- Unitary pilot transformation preserves `spectralCov`: for `A, Q ∈ unitaryGroup ι ℂ`,
`A * spectralCov Q c * Aᴴ + ς² 1 = spectralCov (Q * Aᴴ) (fun i ↦ c i + ς²)`. -/
theorem vaeRealObsCov_spectralCov {Q A : Matrix ι ι ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup ι ℂ) (hA : A ∈ Matrix.unitaryGroup ι ℂ)
    (c : ι → ℝ) (ς : ℝ) :
    vaeRealObsCov A (fun _ : Unit ↦ spectralCov Q c) ((ς ^ 2 : ℂ) • 1) () =
      spectralCov (Q * Aᴴ) (fun i ↦ c i + ς ^ 2) := by
  have hQAH : (Q * Aᴴ)ᴴ = A * Qᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hQQ' : A * Qᴴ * (Q * Aᴴ) = 1 := by
    have hQHQ : Qᴴ * Q = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hQ
    have hAAH : A * Aᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp hA
    calc
      A * Qᴴ * (Q * Aᴴ) = A * ((Qᴴ * Q) * Aᴴ) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hQHQ, Matrix.one_mul, hAAH]
  have hdiag : Matrix.diagonal (fun i : ι ↦ ((c i + ς ^ 2 : ℝ) : ℂ)) =
      Matrix.diagonal (fun i : ι ↦ (c i : ℂ)) + (ς ^ 2 : ℂ) • (1 : Matrix ι ι ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  calc
    vaeRealObsCov A (fun _ : Unit ↦ spectralCov Q c) ((ς ^ 2 : ℂ) • 1) ()
        = A * (Qᴴ * Matrix.diagonal (fun i ↦ (c i : ℂ)) * Q) * Aᴴ + (ς ^ 2 : ℂ) • 1 := by
          rw [vaeRealObsCov_def, spectralCov_def]
    _ = A * Qᴴ * Matrix.diagonal (fun i ↦ (c i : ℂ)) * (Q * Aᴴ) +
          (ς ^ 2 : ℂ) • (A * Qᴴ * 1 * (Q * Aᴴ)) := by
          rw [Matrix.mul_one, hQQ']
          simp only [Matrix.mul_assoc]
    _ = (Q * Aᴴ)ᴴ * (Matrix.diagonal (fun i ↦ (c i : ℂ)) + (ς ^ 2 : ℂ) • 1) * (Q * Aᴴ) := by
          rw [hQAH, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = spectralCov (Q * Aᴴ) (fun i ↦ c i + ς ^ 2) := by
          rw [spectralCov_def, hdiag]

/-- Diagonalized negative decoder log-likelihood for `VAE-real` under unitary `Q` and `A`
(`content/practical.tex:79` and Table I row 3). -/
theorem negDecoderLogLikelihood_vaeRealObsCov_spectralCov {Q A : Matrix ι ι ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup ι ℂ) (hA : A ∈ Matrix.unitaryGroup ι ℂ)
    (μ : ι → ℂ) {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) {ς : ℝ} (hς : 0 < ς) (y : ι → ℂ) :
    negDecoderLogLikelihood (A *ᵥ μ)
        (vaeRealObsCov A (fun _ : Unit ↦ spectralCov Q c) ((ς ^ 2 : ℂ) • 1) ()) y =
      (Fintype.card ι : ℝ) * Real.log Real.pi +
        ∑ i : ι, ((c i + ς ^ 2)⁻¹ * ‖(Q *ᵥ (Aᴴ *ᵥ y)) i - (Q *ᵥ μ) i‖ ^ 2 +
          Real.log (c i + ς ^ 2)) := by
  have hQA_unit := mul_conjTranspose_mem_unitaryGroup hQ hA
  have hc_pos : ∀ i, 0 < c i + ς ^ 2 := fun i ↦ add_pos_of_nonneg_of_pos (hc i) (sq_pos_of_pos hς)
  rw [vaeRealObsCov_spectralCov hQ hA c ς,
    negDecoderLogLikelihood_spectralCov hQA_unit (A *ᵥ μ) hc_pos y,
    diagNegDecoderLogLikelihood_def]
  have hQy : (Q * Aᴴ) *ᵥ y = Q *ᵥ (Aᴴ *ᵥ y) := by rw [Matrix.mulVec_mulVec]
  have hAHA : Aᴴ * A = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hA
  have hQμ : (Q * Aᴴ) *ᵥ (A *ᵥ μ) = Q *ᵥ μ := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hAHA, Matrix.mul_one]
  rw [hQy, hQμ]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.log_inv, sub_neg_eq_add]

/-- `VAE-real` Table I (`content/practical.tex:79` and Table I row 3) negative-ELBO identity
under unitary `Q` and `A` and positive observation noise standard deviation `0 < ς`. -/
theorem neg_vaeElbo_vaeRealBatchLoss_eq {Q A : Matrix ι ι ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup ι ℂ) (hA : A ∈ Matrix.unitaryGroup ι ℂ)
    (μ_φ : EuclideanSpace ℝ κ) {σ_φ : κ → ℝ} (hσ : ∀ j, 0 < σ_φ j)
    {μ_θ : EuclideanSpace ℝ κ → ι → ℂ} {c_θ : EuclideanSpace ℝ κ → ι → ℝ}
    (hc : ∀ z i, 0 ≤ c_θ z i) {ς : ℝ} (hς : 0 < ς) (y : ι → ℂ)
    (hInt : Integrable (fun z ↦ negDecoderLogLikelihood (A *ᵥ μ_θ z)
        (vaeRealObsCov A (fun z' ↦ spectralCov Q (c_θ z')) ((ς ^ 2 : ℂ) • 1) z) y)
      (variationalEncoderMeasure μ_φ σ_φ)) :
    -vaeElbo (variationalEncoderMeasure μ_φ σ_φ) (latentPriorMeasure κ)
        (fun z ↦ A *ᵥ μ_θ z)
        (fun z ↦ vaeRealObsCov A (fun z' ↦ spectralCov Q (c_θ z')) ((ς ^ 2 : ℂ) • 1) z) y =
      ((Fintype.card ι : ℝ) * Real.log Real.pi - (Fintype.card κ : ℝ) / 2) +
        ∫ z, vaeRealBatchLoss Q A (μ_θ z) (c_θ z) ς μ_φ σ_φ y
          ∂variationalEncoderMeasure μ_φ σ_φ := by
  have hQA_unit := mul_conjTranspose_mem_unitaryGroup hQ hA
  have hProb : IsProbabilityMeasure (variationalEncoderMeasure μ_φ σ_φ) := by
    rw [variationalEncoderMeasure_def]; infer_instance
  have hc_pos : ∀ z i, 0 < c_θ z i + ς ^ 2 :=
    fun z i ↦ add_pos_of_nonneg_of_pos (hc z i) (sq_pos_of_pos hς)
  have hC : ∀ z, (vaeRealObsCov A (fun z' ↦ spectralCov Q (c_θ z')) ((ς ^ 2 : ℂ) • 1) z).PosDef :=
    fun z ↦ by
      have hcov : vaeRealObsCov A (fun z' ↦ spectralCov Q (c_θ z')) ((ς ^ 2 : ℂ) • 1) z =
          spectralCov (Q * Aᴴ) (fun i ↦ c_θ z i + ς ^ 2) := by
        simpa only [vaeRealObsCov_def] using vaeRealObsCov_spectralCov hQ hA (c_θ z) ς
      rw [hcov]
      exact posDef_spectralCov hQA_unit (hc_pos z)
  rw [neg_vaeElbo_variationalEncoder_eq μ_φ hσ hC y]
  let decFun : EuclideanSpace ℝ κ → ℝ :=
    fun z ↦ ∑ i : ι, ((c_θ z i + ς ^ 2)⁻¹ * ‖(Q *ᵥ (Aᴴ *ᵥ y)) i - (Q *ᵥ μ_θ z) i‖ ^ 2 +
      Real.log (c_θ z i + ς ^ 2))
  let klConst : ℝ := ∑ j : κ, (-Real.log (σ_φ j) + (2⁻¹ : ℝ) * (μ_φ.ofLp j ^ 2 + σ_φ j ^ 2))
  have hdec_pt : (fun z ↦ negDecoderLogLikelihood (A *ᵥ μ_θ z)
        (vaeRealObsCov A (fun z' ↦ spectralCov Q (c_θ z')) ((ς ^ 2 : ℂ) • 1) z) y) =
      fun z ↦ (Fintype.card ι : ℝ) * Real.log Real.pi + decFun z := by
    ext z
    have hcov_z :
        vaeRealObsCov A (fun z' ↦ spectralCov Q (c_θ z')) ((ς ^ 2 : ℂ) • 1) z =
          vaeRealObsCov A (fun _ : Unit ↦ spectralCov Q (c_θ z)) ((ς ^ 2 : ℂ) • 1) () := by
      simp only [vaeRealObsCov_def]
    rw [hcov_z, negDecoderLogLikelihood_vaeRealObsCov_spectralCov hQ hA (μ_θ z) (hc z) hς y]
  have hdec_int : Integrable decFun (variationalEncoderMeasure μ_φ σ_φ) := by
    rw [hdec_pt] at hInt
    refine (hInt.sub (integrable_const ((Fintype.card ι : ℝ) * Real.log Real.pi))).congr
      (Filter.Eventually.of_forall fun z ↦ ?_)
    change (Fintype.card ι : ℝ) * Real.log Real.pi + decFun z -
      (Fintype.card ι : ℝ) * Real.log Real.pi = decFun z
    ring
  have hkl_split : analyticEncoderKL μ_φ σ_φ = -((Fintype.card κ : ℝ) / 2) + klConst := by
    rw [analyticEncoderKL_def, mul_sub, Finset.mul_sum]
    have hsum : (∑ j : κ, (2⁻¹ : ℝ) * (-Real.log (σ_φ j ^ 2) + μ_φ.ofLp j ^ 2 + σ_φ j ^ 2)) =
        klConst := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hlog_sq : Real.log (σ_φ j ^ 2) = 2 * Real.log (σ_φ j) := by
        rw [Real.log_pow]; norm_num
      rw [hlog_sq]
      ring
    rw [hsum]
    ring
  have hloss_pt : (fun z ↦ vaeRealBatchLoss Q A (μ_θ z) (c_θ z) ς μ_φ σ_φ y) =
      fun z ↦ decFun z + klConst := by
    ext z; rw [vaeRealBatchLoss_def]
  rw [hdec_pt, integral_add (integrable_const _) hdec_int, integral_const, probReal_univ, one_smul,
    hkl_split, hloss_pt, integral_add hdec_int (integrable_const _), integral_const, probReal_univ,
    one_smul]
  ring

end TrainingLosses

end Papers.arxiv_2307_05352
