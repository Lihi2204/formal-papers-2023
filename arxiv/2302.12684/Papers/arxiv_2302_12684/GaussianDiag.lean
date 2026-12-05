module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marat V. Burnashev, "On Stein's lemma in
   hypotheses testing in general non-asymptotic case", arXiv:2302.12684 (v1),
   https://arxiv.org/abs/2302.12684v1, DOI: https://doi.org/10.1007/s11203-022-09278-4. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12684.MainBounds
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import TauCeti.Probability.Distributions.Gaussian.Affine
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Example 2 Diagonalization: Multivariate Gaussian Vectors and Spectral Reduction

Core Gaussian vector laws (`N(0, Iₙ)` vs `N(0, Mₙ)`), singular zero-error detection when
`det Mₙ = 0`, and orthogonal spectral reduction `Mₙ = Tₙ Λₙ Tₙ'` for Section 3, Example 2 of
Burnashev (2022), supporting `Papers.arxiv_2302_12684.GaussianExample`.

## Main declarations

* `Papers.arxiv_2302_12684.stdGaussianVec`: Standard multivariate normal law `N(0, Iₙ)`.
* `Papers.arxiv_2302_12684.covGaussianVec`: Centered multivariate normal law `N(0, Mₙ)`.
* `Papers.arxiv_2302_12684.diagGaussianVec`: Centered diagonal Gaussian law `N(0, diag(λ))`.
* `Papers.arxiv_2302_12684.mutuallySingular_stdGaussianVec_covGaussianVec_of_not_posDef` and
  `Papers.arxiv_2302_12684.minTypeIIError_zero_of_det_eq_zero`: Orthogonal singularity and
  `α = β = 0` error-free testing when `det Mₙ = 0`.
* `Papers.arxiv_2302_12684.eigenRotationEquiv`: Orthogonal linear isometry equivalence
  diagonalizing a positive-definite covariance matrix `Mₙ`.
* `Papers.arxiv_2302_12684.minTypeIIError_covGaussianVec_eq_diagGaussianVec`: Invariance of
  `β(α)` under orthogonal diagonalization.
* `Papers.arxiv_2302_12684.klDivergence_covGaussianVec_eq_diagGaussianVec` and
  `Papers.arxiv_2302_12684.llrStdDev_covGaussianVec_eq_diagGaussianVec`: Invariance of `D` and
  `r₁` under orthogonal diagonalization.

## Source correspondence

* Section 3, Example 2 (–, `arXiv:2302.12684v1`): Gaussian models,
  singularity for `det Mₙ = 0`, spectral diagonalization `Mₙ = Tₙ Λₙ Tₙ'`, and reduction to
  independent coordinates `ηᵢ = λᵢ^(1/2) ξᵢ`.

## Formalization Notes

None in this module.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2302_12684

section GaussianModels

/-- Standard multivariate Gaussian law `Pₙ = N(0, Iₙ)` on `EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def stdGaussianVec (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Unfolding lemma for `stdGaussianVec`. -/
theorem stdGaussianVec_def (n : ℕ) :
    stdGaussianVec n = multivariateGaussian 0 (1 : Matrix (Fin n) (Fin n) ℝ) := rfl

instance instIsProbabilityMeasureStdGaussianVec (n : ℕ) :
    IsProbabilityMeasure (stdGaussianVec n) := by
  rw [stdGaussianVec_def]
  infer_instance

/-- Centered multivariate Gaussian law `Qₙ = N(0, M)` on `EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def covGaussianVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  multivariateGaussian 0 M

/-- Unfolding lemma for `covGaussianVec`. -/
theorem covGaussianVec_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    covGaussianVec M = multivariateGaussian 0 M := rfl

instance instIsProbabilityMeasureCovGaussianVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    IsProbabilityMeasure (covGaussianVec M) := by
  rw [covGaussianVec_def]
  infer_instance

/-- Centered diagonal multivariate Gaussian law `N(0, diag(λ))` on `EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def diagGaussianVec {n : ℕ} (lam : Fin n → ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  multivariateGaussian 0 (Matrix.diagonal lam)

/-- Unfolding lemma for `diagGaussianVec`. -/
theorem diagGaussianVec_def {n : ℕ} (lam : Fin n → ℝ) :
    diagGaussianVec lam = multivariateGaussian 0 (Matrix.diagonal lam) := rfl

instance instIsProbabilityMeasureDiagGaussianVec {n : ℕ} (lam : Fin n → ℝ) :
    IsProbabilityMeasure (diagGaussianVec lam) := by
  rw [diagGaussianVec_def]
  infer_instance

/-- A matrix with `det M = 0` is not positive definite. -/
theorem not_posDef_of_det_eq_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hdet : M.det = 0) :
    ¬ M.PosDef :=
  fun hM ↦ ne_of_gt hM.det_pos hdet

/-- When the covariance matrix `M` is not positive definite (e.g. `det M = 0`), the null law
`stdGaussianVec n` and alternative law `covGaussianVec M` are mutually singular. -/
theorem mutuallySingular_stdGaussianVec_covGaussianVec_of_not_posDef {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : ¬ M.PosDef) :
    stdGaussianVec n ⟂ₘ covGaussianVec M := by
  have hsing : covGaussianVec M ⟂ₘ (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    TauCeti.Probability.mutuallySingular_multivariateGaussian_volume hM 0
  have hac : stdGaussianVec n ≪ (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    InformationTheory.multivariateGaussian_absolutelyContinuous_volume 0 Matrix.PosDef.one
  exact (hsing.mono_ac Measure.AbsolutelyContinuous.rfl hac).symm

/-- When `M` is not positive definite (in particular when `det M = 0`), there is a measurable
acceptance region `D` achieving `α(D) = 0` and `β(D) = 0`. -/
theorem exists_zero_error_test_of_not_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ¬ M.PosDef) :
    ∃ D : Set (EuclideanSpace ℝ (Fin n)),
      MeasurableSet D ∧ typeIError (stdGaussianVec n) D = 0 ∧
        typeIIError (covGaussianVec M) D = 0 := by
  obtain ⟨s, hs, hPs, hQsc⟩ := mutuallySingular_stdGaussianVec_covGaussianVec_of_not_posDef hM
  refine ⟨sᶜ, hs.compl, ?_, ?_⟩
  · rw [typeIError_def, compl_compl, measureReal_def, hPs, ENNReal.toReal_zero]
  · rw [typeIIError_def, measureReal_def, hQsc, ENNReal.toReal_zero]

/-- When `det M = 0`, the minimal type-II error probability at level `α = 0` vanishes. -/
theorem minTypeIIError_zero_of_det_eq_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hdet : M.det = 0) :
    minTypeIIError (stdGaussianVec n) (covGaussianVec M) 0 = 0 := by
  obtain ⟨D, hD, hα, hβ⟩ := exists_zero_error_test_of_not_posDef (not_posDef_of_det_eq_zero hdet)
  have hle : minTypeIIError (stdGaussianVec n) (covGaussianVec M) 0 ≤ 0 :=
    (minTypeIIError_le_of_measurableSet (stdGaussianVec n) (covGaussianVec M) hD
      (le_of_eq hα)).trans_eq hβ
  exact le_antisymm hle (minTypeIIError_nonneg _ _ _)

/-- Scaling the standard Gaussian vector `ξ` by `diag(√λ)` yields `diagGaussianVec lam`. -/
theorem map_diagonal_sqrt_stdGaussianVec {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    (stdGaussianVec n).map (Matrix.diagonal (fun i ↦ Real.sqrt (lam i))).toEuclideanLin =
      diagGaussianVec lam := by
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i ↦ Real.sqrt (lam i))
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin n)) Matrix.PosSemidef.one D 0
  have hcov : D * 1 * Dᵀ = Matrix.diagonal lam := by
    rw [mul_one, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    exact Real.mul_self_sqrt (hlam i)
  have hmap' : (stdGaussianVec n).map D.toEuclideanLin =
      multivariateGaussian 0 (D * 1 * Dᵀ) := by
    simpa [stdGaussianVec_def] using hmap
  rw [hmap', hcov, diagGaussianVec_def]

/-- The diagonal Gaussian law `diagGaussianVec lam` is the pushforward of the product of
independent one-dimensional centered Gaussian laws `N(0, λᵢ)` under `WithLp.toLp 2`. -/
theorem diagGaussianVec_eq_map_pi {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    diagGaussianVec lam =
      (Measure.pi fun i : Fin n ↦ gaussianReal 0 ⟨lam i, hlam i⟩).map (WithLp.toLp 2) := by
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i ↦ Real.sqrt (lam i))
  have hD_meas : Measurable D.toEuclideanLin :=
    D.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hcomp :
      (D.toEuclideanLin ∘ WithLp.toLp 2) =
        WithLp.toLp 2 ∘ fun x : Fin n → ℝ ↦ fun i ↦ Real.sqrt (lam i) * x i := by
    ext x i
    simp [D, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
  have hpi :
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map
          (fun x : Fin n → ℝ ↦ fun i ↦ Real.sqrt (lam i) * x i) =
        Measure.pi fun i : Fin n ↦ gaussianReal 0 ⟨lam i, hlam i⟩ := by
    rw [Measure.pi_map_pi (fun _ ↦ by fun_prop)]
    congr 1
    funext i
    have h1d := TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 1 0 (Real.sqrt (lam i))
    have hv : NNReal.mk ((Real.sqrt (lam i)) ^ 2) (sq_nonneg _) * 1 =
        NNReal.mk (lam i) (hlam i) := by
      ext
      simp [Real.sq_sqrt (hlam i)]
    have hmap_fn :
        (HMul.hMul (Real.sqrt (lam i)) : ℝ → ℝ) = fun x : ℝ ↦ 0 + Real.sqrt (lam i) * x := by
      ext x
      simp
    have hmean_zero : (0 : ℝ) + Real.sqrt (lam i) * 0 = 0 := by simp
    rw [hmap_fn, h1d, hmean_zero, hv]
    congr 1
  rw [← map_diagonal_sqrt_stdGaussianVec hlam, stdGaussianVec_def,
    TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0,
    Measure.map_map hD_meas (by fun_prop), hcomp,
    ← Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [PiLp.zero_apply]
  rw [hpi]

end GaussianModels

section OrthogonalDiagonalization

/-- Evaluation of `(1 : Matrix _ _ ℝ).toEuclideanLin` on `EuclideanSpace ℝ (Fin n)`. -/
theorem toEuclideanLin_one_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x = x := by
  ext i
  simp

private lemma toEuclideanLin_mul_apply {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    A.toEuclideanLin (B.toEuclideanLin x) = (A * B).toEuclideanLin x := by
  ext i
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum]

private lemma inner_toEuclideanLin_self_of_transpose_mul {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ * A = 1)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪A.toEuclideanLin x, A.toEuclideanLin y⟫_ℝ = ⟪x, y⟫_ℝ := by
  have hentry : ∀ j k : Fin n, ∑ i : Fin n, A i j * A i k = if j = k then 1 else 0 := by
    intro j k
    have hjk := congr_fun (congr_fun hA j) k
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hjk
  have hcoord : ∀ (z : EuclideanSpace ℝ (Fin n)) (i : Fin n),
      (A.toEuclideanLin z).ofLp i = ∑ j : Fin n, A i j * z.ofLp j := by
    intro z i
    simp [Matrix.mulVec, dotProduct]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hcoord,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  have hinner :
      (∑ k : Fin n, ∑ i : Fin n, A i k * y.ofLp k * (A i j * x.ofLp j)) =
        ∑ k : Fin n, (∑ i : Fin n, A i j * A i k) * (y.ofLp k * x.ofLp j) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hinner]
  simp [hentry]

/-- Orthogonal invariance of the standard Gaussian vector: if `T * Tᵀ = 1`, then `T ξ` has the
same law `stdGaussianVec n` as `ξ`. -/
theorem map_orthogonal_stdGaussianVec {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} (hT : T * Tᵀ = 1) :
    (stdGaussianVec n).map T.toEuclideanLin = stdGaussianVec n := by
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin n)) Matrix.PosSemidef.one T 0
  simpa [stdGaussianVec_def, hT] using hmap

/-- Orthogonal transformation of `covGaussianVec M`: if `Tᵀ * M * T = diag(λ)`, then `Tᵀ η` has
law `diagGaussianVec lam`. -/
theorem map_orthogonal_covGaussianVec {n : ℕ} {M T : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hM : M.PosSemidef) (hT : Tᵀ * M * T = Matrix.diagonal lam) :
    (covGaussianVec M).map Tᵀ.toEuclideanLin = diagGaussianVec lam := by
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin n)) hM Tᵀ 0
  simpa [covGaussianVec_def, diagGaussianVec_def, hT] using hmap

/-- Orthogonal eigenvector matrix `Tₙ` for a positive-definite covariance matrix `M`. -/
noncomputable def eigenBasisMatrix {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    Matrix (Fin n) (Fin n) ℝ :=
  (hM.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)

/-- Eigenvalues `λ₁, …, λₙ` of a positive-definite covariance matrix `M`. -/
noncomputable def eigenCovValues {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    Fin n → ℝ :=
  hM.isHermitian.eigenvalues

/-- Every eigenvalue of a positive-definite covariance matrix `M` is strictly positive. -/
theorem eigenCovValues_pos {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) (i : Fin n) :
    0 < eigenCovValues hM i :=
  hM.eigenvalues_pos i

/-- The eigenvector matrix `Tₙ` satisfies `Tₙ * Tₙᵀ = 1`. -/
theorem eigenBasisMatrix_mul_transpose {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    eigenBasisMatrix hM * (eigenBasisMatrix hM)ᵀ = 1 := by
  have hU : eigenBasisMatrix hM * star (eigenBasisMatrix hM) = 1 :=
    Unitary.coe_mul_star_self hM.isHermitian.eigenvectorUnitary
  simpa [Matrix.star_eq_conjTranspose] using hU

/-- The eigenvector matrix `Tₙ` satisfies `Tₙᵀ * Tₙ = 1`. -/
theorem transpose_eigenBasisMatrix_mul {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    (eigenBasisMatrix hM)ᵀ * eigenBasisMatrix hM = 1 := by
  have hU : star (eigenBasisMatrix hM) * eigenBasisMatrix hM = 1 :=
    Unitary.coe_star_mul_self hM.isHermitian.eigenvectorUnitary
  simpa [Matrix.star_eq_conjTranspose] using hU

/-- Spectral decomposition `M = Tₙ * diag(λ) * Tₙᵀ` for positive-definite `M`. -/
theorem covMatrix_spectral_decomp {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    M = eigenBasisMatrix hM * Matrix.diagonal (eigenCovValues hM) * (eigenBasisMatrix hM)ᵀ := by
  have hspec := hM.isHermitian.spectral_theorem
  simpa [eigenBasisMatrix, eigenCovValues, Unitary.conjStarAlgAut_apply,
    Matrix.star_eq_conjTranspose] using hspec

/-- Diagonalization identity `Tₙᵀ * M * Tₙ = diag(λ)` for positive-definite `M`. -/
theorem transpose_mul_covMatrix_mul_eigenBasisMatrix {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) :
    (eigenBasisMatrix hM)ᵀ * M * eigenBasisMatrix hM = Matrix.diagonal (eigenCovValues hM) := by
  have hspec := hM.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  simpa [eigenBasisMatrix, eigenCovValues, Unitary.conjStarAlgAut_apply,
    Matrix.star_eq_conjTranspose] using hspec

/-- Orthogonal linear isometry equivalence
`U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)`
induced by `Tₙᵀ` for a positive-definite covariance matrix `M`. -/
noncomputable def eigenRotationEquiv {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  let T := eigenBasisMatrix hM
  let eLin : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := Tᵀ.toEuclideanLin
      invFun := T.toEuclideanLin
      left_inv := fun x ↦ by
        rw [toEuclideanLin_mul_apply, eigenBasisMatrix_mul_transpose hM,
          toEuclideanLin_one_apply]
      right_inv := fun x ↦ by
        rw [toEuclideanLin_mul_apply, transpose_eigenBasisMatrix_mul hM,
          toEuclideanLin_one_apply]
      map_add' := Tᵀ.toEuclideanLin.map_add
      map_smul' := Tᵀ.toEuclideanLin.map_smul }
  eLin.isometryOfInner (inner_toEuclideanLin_self_of_transpose_mul (by
    rw [Matrix.transpose_transpose]
    exact eigenBasisMatrix_mul_transpose hM))

/-- Application formula for `eigenRotationEquiv`. -/
theorem eigenRotationEquiv_apply {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (x : EuclideanSpace ℝ (Fin n)) :
    eigenRotationEquiv hM x = (eigenBasisMatrix hM)ᵀ.toEuclideanLin x := by
  dsimp [eigenRotationEquiv]

/-- The orthogonal rotation `eigenRotationEquiv hM` preserves `stdGaussianVec n`. -/
theorem map_eigenRotationEquiv_stdGaussianVec {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) :
    (stdGaussianVec n).map (eigenRotationEquiv hM) = stdGaussianVec n := by
  have hcoe :
      (⇑(eigenRotationEquiv hM) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
        (eigenBasisMatrix hM)ᵀ.toEuclideanLin :=
    funext (eigenRotationEquiv_apply hM)
  rw [hcoe]
  exact map_orthogonal_stdGaussianVec (by
    simpa [Matrix.transpose_transpose] using transpose_eigenBasisMatrix_mul hM)

/-- The orthogonal rotation `eigenRotationEquiv hM` sends `covGaussianVec M` to
`diagGaussianVec (eigenCovValues hM)`. -/
theorem map_eigenRotationEquiv_covGaussianVec {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) :
    (covGaussianVec M).map (eigenRotationEquiv hM) = diagGaussianVec (eigenCovValues hM) := by
  have hcoe :
      (⇑(eigenRotationEquiv hM) : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
        (eigenBasisMatrix hM)ᵀ.toEuclideanLin :=
    funext (eigenRotationEquiv_apply hM)
  rw [hcoe]
  exact map_orthogonal_covGaussianVec hM.posSemidef
    (transpose_mul_covMatrix_mul_eigenBasisMatrix hM)

section MeasureEquivInvariance

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

private lemma minTypeIIError_map_measurableEquiv (P Q : Measure X) (e : X ≃ᵐ Y) (α : ℝ) :
    minTypeIIError (P.map e) (Q.map e) α = minTypeIIError P Q α := by
  rw [minTypeIIError_def, minTypeIIError_def]
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨D, hD, hα, rfl⟩
    refine ⟨e ⁻¹' D, e.measurable hD, ?_, ?_⟩
    · simp only [typeIError_def, measureReal_def, Measure.map_apply e.measurable hD.compl,
        Set.preimage_compl] at hα ⊢
      exact hα
    · simp only [typeIIError_def, measureReal_def, Measure.map_apply e.measurable hD]
  · rintro ⟨D₀, hD₀, hα, rfl⟩
    have hpre : e ⁻¹' (e.symm ⁻¹' D₀) = D₀ := by
      ext x
      simp
    refine ⟨e.symm ⁻¹' D₀, e.symm.measurable hD₀, ?_, ?_⟩
    · simp only [typeIError_def, measureReal_def,
        Measure.map_apply e.measurable (e.symm.measurable hD₀).compl, Set.preimage_compl, hpre]
      exact hα
    · simp only [typeIIError_def, measureReal_def,
        Measure.map_apply e.measurable (e.symm.measurable hD₀), hpre]

private lemma llr_map_measurableEquiv_ae (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (e : X ≃ᵐ Y) :
    (fun x ↦ llr (P.map e) (Q.map e) (e x)) =ᵐ[P] llr P Q := by
  have hrn := hPQ.ae_le (e.measurableEmbedding.rnDeriv_map P Q)
  filter_upwards [hrn] with x hx
  simp [llr, hx]

private lemma klDivergence_map_measurableEquiv (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (e : X ≃ᵐ Y) :
    klDivergence (P.map e) (Q.map e) = klDivergence P Q := by
  have hmap_ac : P.map e ≪ Q.map e := hPQ.map e.measurable
  rw [klDivergence_eq_integral_llr (P.map e) (Q.map e) hmap_ac,
    klDivergence_eq_integral_llr P Q hPQ,
    integral_map e.measurable.aemeasurable
      (measurable_llr (P.map e) (Q.map e)).aestronglyMeasurable]
  exact integral_congr_ae (llr_map_measurableEquiv_ae P Q hPQ e)

private lemma llrStdDev_map_measurableEquiv (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (e : X ≃ᵐ Y) :
    llrStdDev (P.map e) (Q.map e) = llrStdDev P Q := by
  rw [llrStdDev_def, llrStdDev_def, klDivergence_map_measurableEquiv P Q hPQ e]
  congr 1
  have hmeas : Measurable (fun y ↦ (llr (P.map e) (Q.map e) y) ^ 2) :=
    (measurable_llr (P.map e) (Q.map e)).pow_const 2
  rw [integral_map e.measurable.aemeasurable hmeas.aestronglyMeasurable]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [llr_map_measurableEquiv_ae P Q hPQ e] with x hx
  simp [hx]

end MeasureEquivInvariance

private noncomputable def eigenRotationMeasurableEquiv {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) : EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
  (eigenRotationEquiv hM).toHomeomorph.toMeasurableEquiv

private lemma stdGaussianVec_ac_covGaussianVec {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) :
    stdGaussianVec n ≪ covGaussianVec M :=
  InformationTheory.multivariateGaussian_absolutelyContinuous_multivariateGaussian
    0 0 Matrix.PosDef.one hM

/-- Measurability of the orthogonal rotation `eigenRotationEquiv hM`. -/
theorem measurable_eigenRotationEquiv {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    Measurable (eigenRotationEquiv hM) :=
  (eigenRotationMeasurableEquiv hM).measurable

/-- Pulling back the diagonalized log-likelihood ratio along `eigenRotationEquiv hM` recovers
the log-likelihood ratio for `(stdGaussianVec n, covGaussianVec M)` almost everywhere. -/
theorem llr_diagGaussianVec_comp_eigenRotationEquiv_ae {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) :
    (fun x ↦ llr (stdGaussianVec n) (diagGaussianVec (eigenCovValues hM))
        (eigenRotationEquiv hM x)) =ᵐ[stdGaussianVec n]
      llr (stdGaussianVec n) (covGaussianVec M) := by
  have hae := llr_map_measurableEquiv_ae (stdGaussianVec n) (covGaussianVec M)
    (stdGaussianVec_ac_covGaussianVec hM) (eigenRotationMeasurableEquiv hM)
  have he1 : (stdGaussianVec n).map (eigenRotationMeasurableEquiv hM) = stdGaussianVec n :=
    map_eigenRotationEquiv_stdGaussianVec hM
  have he2 : (covGaussianVec M).map (eigenRotationMeasurableEquiv hM) =
      diagGaussianVec (eigenCovValues hM) :=
    map_eigenRotationEquiv_covGaussianVec hM
  rw [he1, he2] at hae
  exact hae

/-- Minimal type-II error probability `β(α)` for covariance `M` equals that for the diagonal
eigenvalue covariance `diag(λ)`. -/
theorem minTypeIIError_covGaussianVec_eq_diagGaussianVec {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (α : ℝ) :
    minTypeIIError (stdGaussianVec n) (covGaussianVec M) α =
      minTypeIIError (stdGaussianVec n) (diagGaussianVec (eigenCovValues hM)) α := by
  rw [← minTypeIIError_map_measurableEquiv (stdGaussianVec n) (covGaussianVec M)
    (eigenRotationMeasurableEquiv hM) α]
  change minTypeIIError ((stdGaussianVec n).map (eigenRotationEquiv hM))
      ((covGaussianVec M).map (eigenRotationEquiv hM)) α = _
  rw [map_eigenRotationEquiv_stdGaussianVec hM, map_eigenRotationEquiv_covGaussianVec hM]

/-- Kullback--Leibler divergence `D(Pₙ ‖ Qₙ)` for covariance `M` equals that for the diagonal
eigenvalue covariance `diag(λ)`. -/
theorem klDivergence_covGaussianVec_eq_diagGaussianVec {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) :
    klDivergence (stdGaussianVec n) (covGaussianVec M) =
      klDivergence (stdGaussianVec n) (diagGaussianVec (eigenCovValues hM)) := by
  rw [← klDivergence_map_measurableEquiv (stdGaussianVec n) (covGaussianVec M)
    (stdGaussianVec_ac_covGaussianVec hM) (eigenRotationMeasurableEquiv hM)]
  change klDivergence ((stdGaussianVec n).map (eigenRotationEquiv hM))
      ((covGaussianVec M).map (eigenRotationEquiv hM)) = _
  rw [map_eigenRotationEquiv_stdGaussianVec hM, map_eigenRotationEquiv_covGaussianVec hM]

/-- Log-likelihood ratio standard deviation `r₁(Pₙ, Qₙ)` for covariance `M` equals that for the
diagonal eigenvalue covariance `diag(λ)`. -/
theorem llrStdDev_covGaussianVec_eq_diagGaussianVec {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) :
    llrStdDev (stdGaussianVec n) (covGaussianVec M) =
      llrStdDev (stdGaussianVec n) (diagGaussianVec (eigenCovValues hM)) := by
  rw [← llrStdDev_map_measurableEquiv (stdGaussianVec n) (covGaussianVec M)
    (stdGaussianVec_ac_covGaussianVec hM) (eigenRotationMeasurableEquiv hM)]
  change llrStdDev ((stdGaussianVec n).map (eigenRotationEquiv hM))
      ((covGaussianVec M).map (eigenRotationEquiv hM)) = _
  rw [map_eigenRotationEquiv_stdGaussianVec hM, map_eigenRotationEquiv_covGaussianVec hM]

end OrthogonalDiagonalization

end Papers.arxiv_2302_12684
