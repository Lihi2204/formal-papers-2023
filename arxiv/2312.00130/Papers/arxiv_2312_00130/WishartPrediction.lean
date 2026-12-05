module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Parzer, Peter Filzmoser, Laura
   Vana-Gür, "Sparse Data-Driven Random Projection in Regression for High-Dimensional Data",
   arXiv:2312.00130 (v1), https://arxiv.org/abs/2312.00130, DOI:
   https://doi.org/10.52933/jdssv.v5i5.138. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2312_00130.Defs
public import TauCeti.Probability.Distributions.Wishart.Agreement
public import TauCeti.Probability.Distributions.Wishart.Inverse.Moments

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Wishart Prediction Risk, Schur Decomposition, and MSPE Bounds (`arXiv:2312.00130v1`)

Wishart and Inverse-Wishart trace expectations, Gaussian orthogonal Schur decomposition,
unconditional MSPE decomposition, exact zero-bias for row-space projections, Rayleigh lower bound,
and spectral-norm upper bound for projected OLS in *Sparse Data-Driven Random Projection in
Regression for High-Dimensional Data* (Parzer, Filzmoser, Vana-Gür, `arXiv:2312.00130v1`).

## Main declarations

- `Papers.arxiv_2312_00130.gaussianSampleMeasure`, `noiseSampleMeasure`, `designMatrixOfRows`,
  `projectedHatMatrix`, `gramMatrix_designMatrixOfRows_mul_transpose`,
  `posDef_mul_covMat_mul_transpose`: sample laws and projected OLS hat matrix bridge.
- `Papers.arxiv_2312_00130.hasLaw_wishartGram_projected`, `ae_posDef_gramMatrix_projected`,
  `hasLaw_symmetricInv_wishartGram_projected`, `integrable_inv_gramMatrix_projected`,
  `integral_trace_inv_gramMatrix_projected`: Wishart law of `Zᵀ Z` and Inverse-Wishart expectation.
- `Papers.arxiv_2312_00130.integral_test_sq_eq`, `integral_noise_quadratic_eq`,
  `trace_projectedHatNoise_mul_covMat`: test/noise quadratic expectations and cyclic trace.
- `Papers.arxiv_2312_00130.predSqError`, `jointDataMeasure`, `indepFun_wishart_schurResidual`,
  `integrable_projectedHatMatrix_bias`, `integrable_predSqError`, `integral_predSqError_eq`,
  `integral_predSqError_of_mem_rowSpace`, `le_integral_predSqError`,
  `projectedHatMatrix_bias_le_largestEigenvalue`, `integral_projectedHatMatrix_bias_le`:
  Schur-based integrability, MSPE formula, zero-bias, and eigenvalue bounds.

## Source correspondence

From `ArxivParzerSPAR.tex` (`arXiv:2312.00130v1`), Appendix A
(`Proof of Theorem 1`) and Remark 2 item 1.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2312_00130

/-! ### Canonical Sample Measures and Design Matrix Bridge -/

section SampleMeasuresAndDesign

/-- Canonical i.i.d. Gaussian sample measure on `n` rows in `EuclideanSpace ℝ (Fin p)`. -/
def gaussianSampleMeasure {p : ℕ} (n : ℕ) (covMat : Matrix (Fin p) (Fin p) ℝ) :
    Measure (Fin n → EuclideanSpace ℝ (Fin p)) :=
  Measure.pi fun _ ↦ multivariateGaussian 0 covMat

lemma gaussianSampleMeasure_def {p : ℕ} (n : ℕ) (covMat : Matrix (Fin p) (Fin p) ℝ) :
    gaussianSampleMeasure n covMat = Measure.pi fun _ ↦ multivariateGaussian 0 covMat := by rfl

instance instIsProbabilityMeasure_gaussianSampleMeasure {p : ℕ} (n : ℕ)
    (covMat : Matrix (Fin p) (Fin p) ℝ) :
    IsProbabilityMeasure (gaussianSampleMeasure n covMat) := by
  rw [gaussianSampleMeasure_def]; infer_instance

/-- Canonical i.i.d. noise sample measure on `Fin n → ℝ`. -/
def noiseSampleMeasure (n : ℕ) (noiseLaw : Measure ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ ↦ noiseLaw

lemma noiseSampleMeasure_def (n : ℕ) (noiseLaw : Measure ℝ) :
    noiseSampleMeasure n noiseLaw = Measure.pi fun _ ↦ noiseLaw := by rfl

instance instIsProbabilityMeasure_noiseSampleMeasure (n : ℕ) (noiseLaw : Measure ℝ)
    [IsProbabilityMeasure noiseLaw] : IsProbabilityMeasure (noiseSampleMeasure n noiseLaw) := by
  rw [noiseSampleMeasure_def]; infer_instance

/-- Design matrix `X ∈ ℝ^{n × p}` assembled from row vectors `X r : EuclideanSpace ℝ (Fin p)`. -/
def designMatrixOfRows {n p : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun i j ↦ X i j

lemma designMatrixOfRows_def {n p : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p)) :
    designMatrixOfRows X = Matrix.of fun i j ↦ X i j := by rfl

@[simp]
lemma designMatrixOfRows_apply {n p : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin p))
    (i : Fin n) (j : Fin p) : designMatrixOfRows X i j = X i j := by rfl

@[fun_prop]
lemma measurable_designMatrixOfRows {n p : ℕ} :
    Measurable (designMatrixOfRows (n := n) (p := p)) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    (PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) j).measurable.comp (measurable_pi_apply i)

/-- Projected OLS coefficient hat matrix `P_X = Φᵀ (Φ Xᵀ X Φᵀ)⁻¹ Φ Xᵀ X ∈ ℝ^{p × p}`. -/
def projectedHatMatrix {m n p : ℕ} (Φ : Matrix (Fin m) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Φᵀ * (gramMatrix (X * Φᵀ))⁻¹ * Φ * (Xᵀ * X)

lemma projectedHatMatrix_def {m n p : ℕ} (Φ : Matrix (Fin m) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    projectedHatMatrix Φ X = Φᵀ * (gramMatrix (X * Φᵀ))⁻¹ * Φ * (Xᵀ * X) := by rfl

@[simp]
lemma projectedHatMatrix_apply {m n p : ℕ} (Φ : Matrix (Fin m) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (i j : Fin p) :
    projectedHatMatrix Φ X i j = (Φᵀ * (gramMatrix (X * Φᵀ))⁻¹ * Φ * (Xᵀ * X)) i j := by rfl

private lemma designMatrixOfRows_mul_transpose_eq {m n p : ℕ}
    (Φ : Matrix (Fin m) (Fin p) ℝ) (X : Fin n → EuclideanSpace ℝ (Fin p)) :
    designMatrixOfRows X * Φᵀ = designMatrixOfRows fun r ↦ Φ.toEuclideanLin (X r) := by
  ext r k
  simp only [Matrix.mul_apply, designMatrixOfRows_apply, Matrix.transpose_apply,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

/-- Entrywise bridge between `gramMatrix (designMatrixOfRows X * Φᵀ)` and
`TauCeti.Probability.wishartGram fun r ↦ Φ.toEuclideanLin (X r)`. -/
theorem gramMatrix_designMatrixOfRows_mul_transpose {m n p : ℕ}
    (Φ : Matrix (Fin m) (Fin p) ℝ) (X : Fin n → EuclideanSpace ℝ (Fin p)) :
    gramMatrix (designMatrixOfRows X * Φᵀ) =
      (TauCeti.Probability.wishartGram fun r ↦ Φ.toEuclideanLin (X r) :
        Matrix (Fin m) (Fin m) ℝ) := by
  rw [designMatrixOfRows_mul_transpose_eq]
  ext i j
  rw [gramMatrix_apply, TauCeti.Probability.coe_wishartGram, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [designMatrixOfRows_apply, designMatrixOfRows_apply, Matrix.vecMulVec_apply]

/-- Positive definiteness of `Φ * covMat * Φᵀ` when `covMat` and `Φ * Φᵀ` are positive
definite. -/
theorem posDef_mul_covMat_mul_transpose {m p : ℕ} {covMat : Matrix (Fin p) (Fin p) ℝ}
    {Φ : Matrix (Fin m) (Fin p) ℝ} (hCov : covMat.PosDef) (hΦ : (Φ * Φᵀ).PosDef) :
    (Φ * covMat * Φᵀ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun u hu ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose,
      ← Matrix.conjTranspose_eq_transpose_of_trivial covMat, hCov.1.eq, Matrix.mul_assoc]
  · have hΦu : Φᵀ *ᵥ u ≠ 0 := fun h0 ↦ (hΦ.dotProduct_mulVec_pos hu).ne' <| by
      rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero, dotProduct_zero]
    have hquad : star u ⬝ᵥ ((Φ * covMat * Φᵀ) *ᵥ u) =
        star (Φᵀ *ᵥ u) ⬝ᵥ (covMat *ᵥ (Φᵀ *ᵥ u)) := by
      simp only [star_trivial]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [hquad]; exact hCov.dotProduct_mulVec_pos hΦu

end SampleMeasuresAndDesign

/-! ### Wishart Law and Inverse-Wishart Expectation -/

section WishartExpectation

private lemma hasLaw_eval_gaussianSampleMeasure {n p : ℕ} (covMat : Matrix (Fin p) (Fin p) ℝ)
    (r : Fin n) :
    HasLaw (fun X : Fin n → EuclideanSpace ℝ (Fin p) ↦ X r)
      (multivariateGaussian 0 covMat) (gaussianSampleMeasure n covMat) := by
  rw [gaussianSampleMeasure_def]
  exact (measurePreserving_eval (fun _ : Fin n ↦ multivariateGaussian 0 covMat) r).hasLaw

/-- The projected Gram matrix `Zᵀ Z` has the nonsingular Wishart law `W_m(n, Φ Σ Φᵀ)`. -/
theorem hasLaw_wishartGram_projected {m n p : ℕ} {covMat : Matrix (Fin p) (Fin p) ℝ}
    {Φ : Matrix (Fin m) (Fin p) ℝ} (hCov : covMat.PosSemidef)
    (hSΦ : (Φ * covMat * Φᵀ).PosDef) (hm_le : m ≤ n) :
    HasLaw (fun X ↦ TauCeti.Probability.wishartGram fun r ↦ Φ.toEuclideanLin (X r))
      (TauCeti.Probability.nonsingularWishartMeasure n (Φ * covMat * Φᵀ))
      (gaussianSampleMeasure n covMat) := by
  have hind_coord : iIndepFun (fun (r : Fin n) (X : Fin n → EuclideanSpace ℝ (Fin p)) ↦ X r)
      (gaussianSampleMeasure n covMat) := by
    rw [gaussianSampleMeasure_def]; exact ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id
  have hind : iIndepFun (fun (r : Fin n) (X : Fin n → EuclideanSpace ℝ (Fin p)) ↦
      Φ.toEuclideanLin (X r)) (gaussianSampleMeasure n covMat) :=
    hind_coord.comp (fun _ ↦ (Φ.toEuclideanLin : _ → EuclideanSpace ℝ (Fin m)))
      fun _ ↦ Φ.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hrow : ∀ r : Fin n,
      HasLaw (fun X : Fin n → EuclideanSpace ℝ (Fin p) ↦ Φ.toEuclideanLin (X r))
        (multivariateGaussian 0 (Φ * covMat * Φᵀ)) (gaussianSampleMeasure n covMat) := fun r ↦ by
    have hmap : HasLaw (⇑Φ.toEuclideanLin)
        (multivariateGaussian 0 (Φ * covMat * Φᵀ)) (multivariateGaussian 0 covMat) := by
      refine ⟨Φ.toEuclideanLin.continuous_of_finiteDimensional.measurable.aemeasurable, ?_⟩
      simpa using TauCeti.Probability.map_affine_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin p)) hCov Φ 0
    exact hmap.comp (hasLaw_eval_gaussianSampleMeasure covMat r)
  exact TauCeti.Probability.hasLaw_wishartGram_gaussian_nonsingularWishartMeasure
    hSΦ hm_le hrow hind

/-- Almost surely under `gaussianSampleMeasure n covMat`, `gramMatrix (X * Φᵀ)` is positive
definite. -/
theorem ae_posDef_gramMatrix_projected {m n p : ℕ} {covMat : Matrix (Fin p) (Fin p) ℝ}
    {Φ : Matrix (Fin m) (Fin p) ℝ} (hCov : covMat.PosSemidef)
    (hSΦ : (Φ * covMat * Φᵀ).PosDef) (hm_le : m ≤ n) :
    ∀ᵐ X ∂gaussianSampleMeasure n covMat, (gramMatrix (designMatrixOfRows X * Φᵀ)).PosDef := by
  have hlaw := hasLaw_wishartGram_projected hCov hSΦ hm_le
  have hae := TauCeti.Probability.ae_posDef_nonsingularWishartMeasure (n : ℝ) (Φ * covMat * Φᵀ)
  have hpred : Measurable fun A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦
      (A : Matrix (Fin m) (Fin m) ℝ).PosDef :=
    measurableSet_setOfPred.mp (TauCeti.measurableSet_posDefMatrix m)
  filter_upwards [(hlaw.ae_iff hpred).mpr hae] with X hX
  rwa [gramMatrix_designMatrixOfRows_mul_transpose]

/-- `(Zᵀ Z)⁻¹` has the Inverse-Wishart law `IW_m(n, (Φ Σ Φᵀ)⁻¹)`. -/
theorem hasLaw_symmetricInv_wishartGram_projected {m n p : ℕ} {covMat : Matrix (Fin p) (Fin p) ℝ}
    {Φ : Matrix (Fin m) (Fin p) ℝ} (hCov : covMat.PosSemidef)
    (hSΦ : (Φ * covMat * Φᵀ).PosDef) (hm_le : m ≤ n) :
    HasLaw
      (fun X ↦ TauCeti.symmetricInv
        (TauCeti.Probability.wishartGram fun r ↦ Φ.toEuclideanLin (X r)))
      (TauCeti.Probability.inverseWishartMeasure n (Φ * covMat * Φᵀ)⁻¹)
      (gaussianSampleMeasure n covMat) := by
  have hinv_law : HasLaw (TauCeti.symmetricInv (p := m))
      (TauCeti.Probability.inverseWishartMeasure n (Φ * covMat * Φᵀ)⁻¹)
      (TauCeti.Probability.nonsingularWishartMeasure n (Φ * covMat * Φᵀ)) := by
    refine ⟨TauCeti.measurable_symmetricInv.aemeasurable, ?_⟩
    rw [TauCeti.Probability.inverseWishartMeasure_def,
      Matrix.nonsing_inv_nonsing_inv _ hSΦ.det_pos.ne'.isUnit]
  exact hinv_law.comp (hasLaw_wishartGram_projected hCov hSΦ hm_le)

private def traceMulCLM {m : ℕ} (S : Matrix (Fin m) (Fin m) ℝ) :
    selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) →L[ℝ] ℝ :=
  ({ toFun := fun B ↦ Matrix.trace ((B : Matrix (Fin m) (Fin m) ℝ) * S)
     map_add' := fun A B ↦ by simp [Submodule.coe_add, Matrix.add_mul, Matrix.trace_add]
     map_smul' := fun c A ↦ by simp } :
    selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap

/-- `trace ((Zᵀ Z)⁻¹ (Φ Σ Φᵀ))` is integrable against `gaussianSampleMeasure n covMat`
whenever `m + 1 < n`. -/
theorem integrable_inv_gramMatrix_projected {m n p : ℕ} {covMat : Matrix (Fin p) (Fin p) ℝ}
    {Φ : Matrix (Fin m) (Fin p) ℝ} (hCov : covMat.PosSemidef)
    (hSΦ : (Φ * covMat * Φᵀ).PosDef) (hm_lt : (m : ℝ) + 1 < (n : ℝ)) :
    Integrable
      (fun X ↦ Matrix.trace ((gramMatrix (designMatrixOfRows X * Φᵀ))⁻¹ * (Φ * covMat * Φᵀ)))
      (gaussianSampleMeasure n covMat) := by
  have hm_le : m ≤ n := by exact_mod_cast (by linarith : (m : ℝ) ≤ n)
  have hlaw := hasLaw_symmetricInv_wishartGram_projected hCov hSΦ hm_le
  have hint := TauCeti.Probability.integrable_id_inverseWishartMeasure (n := n) hSΦ.inv hm_lt
  refine (hlaw.integrable_comp ((traceMulCLM (Φ * covMat * Φᵀ)).integrable_comp hint)).congr
    (Filter.Eventually.of_forall fun X ↦ ?_)
  simp [traceMulCLM, TauCeti.coe_symmetricInv, gramMatrix_designMatrixOfRows_mul_transpose]

/-- Exact Inverse-Wishart trace expectation:
`E[trace((Zᵀ Z)⁻¹ (Φ Σ Φᵀ))] = m / (n - m - 1)`. -/
theorem integral_trace_inv_gramMatrix_projected {m n p : ℕ} {covMat : Matrix (Fin p) (Fin p) ℝ}
    {Φ : Matrix (Fin m) (Fin p) ℝ} (hCov : covMat.PosSemidef)
    (hSΦ : (Φ * covMat * Φᵀ).PosDef) (hm_lt : (m : ℝ) + 1 < (n : ℝ)) :
    ∫ X, Matrix.trace ((gramMatrix (designMatrixOfRows X * Φᵀ))⁻¹ * (Φ * covMat * Φᵀ))
        ∂gaussianSampleMeasure n covMat = (m : ℝ) / ((n : ℝ) - m - 1) := by
  have hm_le : m ≤ n := by exact_mod_cast (by linarith : (m : ℝ) ≤ n)
  have hlaw := hasLaw_symmetricInv_wishartGram_projected hCov hSΦ hm_le
  let Lc := traceMulCLM (Φ * covMat * Φᵀ)
  have hfun : (fun X : Fin n → EuclideanSpace ℝ (Fin p) ↦
      Matrix.trace ((gramMatrix (designMatrixOfRows X * Φᵀ))⁻¹ * (Φ * covMat * Φᵀ))) = Lc ∘
        (fun X ↦ TauCeti.symmetricInv
          (TauCeti.Probability.wishartGram fun r ↦ Φ.toEuclideanLin (X r))) := by
    funext X; simp [Lc, traceMulCLM, TauCeti.coe_symmetricInv,
      gramMatrix_designMatrixOfRows_mul_transpose]
  rw [hfun, hlaw.integral_comp Lc.continuous.aestronglyMeasurable,
    Lc.integral_comp_comm (TauCeti.Probability.integrable_id_inverseWishartMeasure hSΦ.inv hm_lt),
    TauCeti.Probability.integral_id_inverseWishartMeasure hSΦ.inv hm_lt]
  simp only [Lc, traceMulCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, Submodule.coe_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [Matrix.nonsing_inv_mul _ hSΦ.det_pos.ne'.isUnit, Matrix.trace_one, Fintype.card_fin]
  ring

end WishartExpectation

/-! ### Noise and Test-Sample Quadratic Expectations -/

section NoiseAndTestExpectations

private lemma hasLaw_eval_noiseSampleMeasure (n : ℕ) (noiseLaw : Measure ℝ)
    [IsProbabilityMeasure noiseLaw] (i : Fin n) :
    HasLaw (fun ε : Fin n → ℝ ↦ ε i) noiseLaw (noiseSampleMeasure n noiseLaw) := by
  rw [noiseSampleMeasure_def]
  exact (measurePreserving_eval (fun _ : Fin n ↦ noiseLaw) i).hasLaw

private lemma inner_toLp_eq_dotProduct {p : ℕ} (v : Fin p → ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    ⟪WithLp.toLp 2 v, x⟫ = x.ofLp ⬝ᵥ v := by
  rw [PiLp.inner_apply, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

/-- Integrability of `(xTilde ⬝ᵥ v + εTilde)^2` under `(multivariateGaussian 0 covMat).prod
noiseLaw`. -/
theorem integrable_test_sq {p : ℕ} {covMat : Matrix (Fin p) (Fin p) ℝ}
    {noiseLaw : Measure ℝ} [IsProbabilityMeasure noiseLaw]
    (hnoise_mem : MemLp id 2 noiseLaw) (v : Fin p → ℝ) :
    Integrable (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ (q.1.ofLp ⬝ᵥ v + q.2) ^ 2)
      ((multivariateGaussian 0 covMat).prod noiseLaw) := by
  let μX := multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) covMat
  let u : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 v
  have hx : MemLp (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ ⟪u, q.1⟫) 2 (μX.prod noiseLaw) :=
    ((innerSL ℝ u).comp_memLp' IsGaussian.memLp_two_id).comp_measurePreserving measurePreserving_fst
  have he : MemLp (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ q.2) 2 (μX.prod noiseLaw) :=
    hnoise_mem.comp_measurePreserving measurePreserving_snd
  refine ((hx.add he).integrable_mul (hx.add he)).congr (Filter.Eventually.of_forall fun q ↦ ?_)
  dsimp only [Pi.mul_apply, Pi.add_apply]; rw [inner_toLp_eq_dotProduct, sq]

/-- Expectation of `(xTilde ⬝ᵥ v + εTilde)^2` under `(multivariateGaussian 0 covMat).prod noiseLaw`
equals `vᵀ covMat v + σ^2`. -/
theorem integral_test_sq_eq {p : ℕ} {covMat : Matrix (Fin p) (Fin p) ℝ}
    (hCov : covMat.PosSemidef) {noiseLaw : Measure ℝ} [IsProbabilityMeasure noiseLaw]
    (hnoise_mem : MemLp id 2 noiseLaw) (hnoise_mean : ∫ e, e ∂noiseLaw = 0)
    {σSq : ℝ} (hnoise_var : ∫ e, e ^ 2 ∂noiseLaw = σSq) (v : Fin p → ℝ) :
    ∫ q : EuclideanSpace ℝ (Fin p) × ℝ, (q.1.ofLp ⬝ᵥ v + q.2) ^ 2
        ∂((multivariateGaussian 0 covMat).prod noiseLaw) = v ⬝ᵥ (covMat *ᵥ v) + σSq := by
  set μX := multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) covMat
  let u : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 v
  have hx_mem : MemLp (fun x : EuclideanSpace ℝ (Fin p) ↦ ⟪u, x⟫) 2 μX :=
    (innerSL ℝ u).comp_memLp' IsGaussian.memLp_two_id
  have hx_mean : ∫ x, ⟪u, x⟫ ∂μX = 0 := by
    have h0 : ∫ x, x ∂μX = 0 := integral_id_multivariateGaussian
    simpa [h0] using (innerSL ℝ u).integral_comp_comm (IsGaussian.integrable_id (μ := μX))
  have hx_var : ∫ x, ⟪u, x⟫ ^ 2 ∂μX = v ⬝ᵥ (covMat *ᵥ v) := by
    have hcov := TauCeti.Probability.covariance_inner_matrix_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin p)) hCov (1 : Matrix (Fin p) (Fin p) ℝ) 1 u u
    have h1 : ∀ z : EuclideanSpace ℝ (Fin p),
        (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin z = z := fun z ↦ by ext i; simp
    simp only [h1, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at hcov
    rw [← show cov[fun x ↦ ⟪u, x⟫, fun x ↦ ⟪u, x⟫; μX] = v ⬝ᵥ (covMat *ᵥ v) by
      simpa [u] using hcov, covariance_eq_sub hx_mem hx_mem]
    simp only [Pi.mul_apply, hx_mean, mul_zero, sub_zero, sq]
  have hx_p := hx_mem.comp_measurePreserving (measurePreserving_fst (μ := μX) (ν := noiseLaw))
  have he_p := hnoise_mem.comp_measurePreserving (measurePreserving_snd (μ := μX) (ν := noiseLaw))
  have hint_xx : Integrable (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ ⟪u, q.1⟫ ^ 2)
      (μX.prod noiseLaw) :=
    (hx_p.integrable_mul hx_p).congr (Filter.Eventually.of_forall fun q ↦ (sq _).symm)
  have hint_ee : Integrable (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ q.2 ^ 2) (μX.prod noiseLaw) :=
    (he_p.integrable_mul he_p).congr (Filter.Eventually.of_forall fun q ↦ (sq _).symm)
  have hint_xe : Integrable (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ 2 * (⟪u, q.1⟫ * q.2))
      (μX.prod noiseLaw) := (hx_p.integrable_mul he_p).const_mul 2
  have hint_xxe : Integrable (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦
      ⟪u, q.1⟫ ^ 2 + 2 * (⟪u, q.1⟫ * q.2)) (μX.prod noiseLaw) :=
    hint_xx.add hint_xe
  have h1 : (∫ q : EuclideanSpace ℝ (Fin p) × ℝ, (q.1.ofLp ⬝ᵥ v + q.2) ^ 2
        ∂(μX.prod noiseLaw)) =
      ∫ q : EuclideanSpace ℝ (Fin p) × ℝ, (⟪u, q.1⟫ ^ 2 + 2 * (⟪u, q.1⟫ * q.2)) + q.2 ^ 2
        ∂(μX.prod noiseLaw) :=
    integral_congr_ae (Filter.Eventually.of_forall fun q ↦ by
      dsimp only; rw [← inner_toLp_eq_dotProduct v q.1]; ring)
  have h2 : (∫ q : EuclideanSpace ℝ (Fin p) × ℝ,
        (⟪u, q.1⟫ ^ 2 + 2 * (⟪u, q.1⟫ * q.2)) + q.2 ^ 2 ∂(μX.prod noiseLaw)) =
      (∫ q : EuclideanSpace ℝ (Fin p) × ℝ, ⟪u, q.1⟫ ^ 2 + 2 * (⟪u, q.1⟫ * q.2)
        ∂(μX.prod noiseLaw)) +
        ∫ q : EuclideanSpace ℝ (Fin p) × ℝ, q.2 ^ 2 ∂(μX.prod noiseLaw) :=
    integral_add hint_xxe hint_ee
  have h3 : (∫ q : EuclideanSpace ℝ (Fin p) × ℝ, ⟪u, q.1⟫ ^ 2 + 2 * (⟪u, q.1⟫ * q.2)
        ∂(μX.prod noiseLaw)) =
      (∫ q : EuclideanSpace ℝ (Fin p) × ℝ, ⟪u, q.1⟫ ^ 2 ∂(μX.prod noiseLaw)) +
        ∫ q : EuclideanSpace ℝ (Fin p) × ℝ, 2 * (⟪u, q.1⟫ * q.2) ∂(μX.prod noiseLaw) :=
    integral_add hint_xx hint_xe
  have h4 : (∫ q : EuclideanSpace ℝ (Fin p) × ℝ, ⟪u, q.1⟫ ^ 2 ∂(μX.prod noiseLaw)) =
      ∫ x, ⟪u, x⟫ ^ 2 ∂μX :=
    (measurePreserving_fst (μ := μX) (ν := noiseLaw)).hasLaw.integral_comp
      (f := fun x ↦ ⟪u, x⟫ ^ 2) ((innerSL ℝ u).continuous.pow 2).measurable.aestronglyMeasurable
  have h5 : (∫ q : EuclideanSpace ℝ (Fin p) × ℝ, q.2 ^ 2 ∂(μX.prod noiseLaw)) =
      ∫ e, e ^ 2 ∂noiseLaw :=
    (measurePreserving_snd (μ := μX) (ν := noiseLaw)).hasLaw.integral_comp
      (f := fun e : ℝ ↦ e ^ 2) (continuous_id.pow 2).measurable.aestronglyMeasurable
  have h6 : (∫ q : EuclideanSpace ℝ (Fin p) × ℝ, 2 * (⟪u, q.1⟫ * q.2) ∂(μX.prod noiseLaw)) = 0 := by
    rw [integral_const_mul, integral_prod_mul (fun x ↦ ⟪u, x⟫) (fun e : ℝ ↦ e),
      hx_mean, hnoise_mean, mul_zero, mul_zero]
  rw [h1, h2, h3, h4, h5, h6, hx_var, hnoise_var, add_zero]

/-- Integrability of `w ⬝ᵥ ε` under `noiseSampleMeasure n noiseLaw`. -/
theorem integrable_noise_dotProduct {n : ℕ} {noiseLaw : Measure ℝ}
    [IsProbabilityMeasure noiseLaw] (hnoise_mem : MemLp id 2 noiseLaw) (w : Fin n → ℝ) :
    Integrable (fun ε ↦ w ⬝ᵥ ε) (noiseSampleMeasure n noiseLaw) := by
  simp_rw [dotProduct]
  exact integrable_finsetSum _ fun i _ ↦
    (((hasLaw_eval_noiseSampleMeasure n noiseLaw i).memLp hnoise_mem).integrable
      one_le_two).const_mul (w i)

/-- Linear expectation `E[w ⬝ᵥ ε] = 0` under centered i.i.d. noise. -/
theorem integral_noise_dotProduct_eq_zero {n : ℕ} {noiseLaw : Measure ℝ}
    [IsProbabilityMeasure noiseLaw] (hnoise_mem : MemLp id 2 noiseLaw)
    (hnoise_mean : ∫ e, e ∂noiseLaw = 0) (w : Fin n → ℝ) :
    ∫ ε, w ⬝ᵥ ε ∂noiseSampleMeasure n noiseLaw = 0 := by
  have heval := hasLaw_eval_noiseSampleMeasure n noiseLaw
  simp_rw [dotProduct]
  rw [integral_finsetSum _ fun i _ ↦
    (((heval i).memLp hnoise_mem).integrable one_le_two).const_mul (w i)]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [integral_const_mul, (heval i).integral_eq, hnoise_mean, mul_zero]

private lemma noise_quadratic_sum {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (ε : Fin n → ℝ) :
    ε ⬝ᵥ (B *ᵥ ε) = ∑ i : Fin n, ∑ j : Fin n, B i j * (ε i * ε j) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Integrability of `ε ⬝ᵥ (B *ᵥ ε)` under `noiseSampleMeasure n noiseLaw`. -/
theorem integrable_noise_quadratic {n : ℕ} {noiseLaw : Measure ℝ}
    [IsProbabilityMeasure noiseLaw] (hnoise_mem : MemLp id 2 noiseLaw)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    Integrable (fun ε ↦ ε ⬝ᵥ (B *ᵥ ε)) (noiseSampleMeasure n noiseLaw) := by
  have hmem : ∀ i : Fin n, MemLp (fun ε : Fin n → ℝ ↦ ε i) 2 (noiseSampleMeasure n noiseLaw) :=
    fun i ↦ (hasLaw_eval_noiseSampleMeasure n noiseLaw i).memLp hnoise_mem
  simp_rw [noise_quadratic_sum]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    ((hmem i).integrable_mul (hmem j)).const_mul (B i j)

/-- Quadratic expectation `E[εᵀ B ε] = σ^2 · tr(B)` under centered i.i.d. noise with finite
second moment `σ^2`. -/
theorem integral_noise_quadratic_eq {n : ℕ} {noiseLaw : Measure ℝ}
    [IsProbabilityMeasure noiseLaw] (hnoise_mem : MemLp id 2 noiseLaw)
    (hnoise_mean : ∫ e, e ∂noiseLaw = 0) {σSq : ℝ}
    (hnoise_var : ∫ e, e ^ 2 ∂noiseLaw = σSq) (B : Matrix (Fin n) (Fin n) ℝ) :
    ∫ ε, ε ⬝ᵥ (B *ᵥ ε) ∂noiseSampleMeasure n noiseLaw = σSq * Matrix.trace B := by
  have heval := hasLaw_eval_noiseSampleMeasure n noiseLaw
  have hmem : ∀ i : Fin n, MemLp (fun ε : Fin n → ℝ ↦ ε i) 2 (noiseSampleMeasure n noiseLaw) :=
    fun i ↦ (heval i).memLp hnoise_mem
  have hind : iIndepFun (fun (i : Fin n) (ε : Fin n → ℝ) ↦ ε i)
      (noiseSampleMeasure n noiseLaw) := by
    rw [noiseSampleMeasure_def]; exact iIndepFun_pi fun _ ↦ aemeasurable_id
  have hint : ∀ i j : Fin n, Integrable (fun ε : Fin n → ℝ ↦ B i j * (ε i * ε j))
      (noiseSampleMeasure n noiseLaw) := fun i j ↦
    ((hmem i).integrable_mul (hmem j)).const_mul (B i j)
  simp_rw [noise_quadratic_sum]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  have hterm : ∀ i j : Fin n,
      ∫ ε : Fin n → ℝ, B i j * (ε i * ε j) ∂noiseSampleMeasure n noiseLaw =
        if i = j then σSq * B i i else 0 := fun i j ↦ by
    rw [integral_const_mul]
    rcases eq_or_ne i j with rfl | hij
    · have hsq : ∫ ε : Fin n → ℝ, ε i * ε i ∂noiseSampleMeasure n noiseLaw =
          ∫ e : ℝ, e ^ 2 ∂noiseLaw := by
        simp_rw [← sq]; exact (heval i).integral_comp (f := fun e : ℝ ↦ e ^ 2) (by fun_prop)
      simp only [↓reduceIte]; rw [hsq, hnoise_var, mul_comm]
    · simp only [hij, ↓reduceIte]
      rw [(hind.indepFun hij).integral_fun_mul_eq_mul_integral
        (hmem i).aestronglyMeasurable (hmem j).aestronglyMeasurable,
        (heval i).integral_eq, (heval j).integral_eq, hnoise_mean, mul_zero, mul_zero]
  have hsum : ∀ i : Fin n,
      (∫ ε : Fin n → ℝ, ∑ j : Fin n, B i j * (ε i * ε j) ∂noiseSampleMeasure n noiseLaw) =
        σSq * B i i := fun i ↦ by
    rw [integral_finsetSum _ fun j _ ↦ hint i j]; simp [hterm]
  simp_rw [hsum, Matrix.trace, Matrix.diag_apply, Finset.mul_sum]

private lemma trace_gramInv_sandwich {m n : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ)
    (S : Matrix (Fin m) (Fin m) ℝ) (hZ : IsUnit (gramMatrix Z)) :
    Matrix.trace (Z * (gramMatrix Z)⁻¹ * S * (gramMatrix Z)⁻¹ * Zᵀ) =
      Matrix.trace ((gramMatrix Z)⁻¹ * S) := by
  have hZdet : IsUnit (gramMatrix Z).det := (Matrix.isUnit_iff_isUnit_det _).mp hZ
  calc
    Matrix.trace (Z * (gramMatrix Z)⁻¹ * S * (gramMatrix Z)⁻¹ * Zᵀ)
        = Matrix.trace (Z * ((gramMatrix Z)⁻¹ * S * (gramMatrix Z)⁻¹ * Zᵀ)) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.trace (((gramMatrix Z)⁻¹ * S * (gramMatrix Z)⁻¹ * Zᵀ) * Z) :=
          Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((gramMatrix Z)⁻¹ * S * ((gramMatrix Z)⁻¹ * gramMatrix Z)) := by
          simp only [gramMatrix_def, Matrix.mul_assoc]
    _ = Matrix.trace ((gramMatrix Z)⁻¹ * S) := by
          rw [Matrix.nonsing_inv_mul _ hZdet, Matrix.mul_one]

/-- Cyclic trace identity: for `A = Φᵀ (Zᵀ Z)⁻¹ Zᵀ` with `Z = X Φᵀ`, when
`IsUnit (gramMatrix (X * Φᵀ))`, `trace(Aᵀ Σ A) = trace((Zᵀ Z)⁻¹ (Φ Σ Φᵀ))`. -/
theorem trace_projectedHatNoise_mul_covMat {m n p : ℕ} (Φ : Matrix (Fin m) (Fin p) ℝ)
    (covMat : Matrix (Fin p) (Fin p) ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (hZ : IsUnit (gramMatrix (X * Φᵀ))) :
    let A : Matrix (Fin p) (Fin n) ℝ := Φᵀ * (gramMatrix (X * Φᵀ))⁻¹ * (X * Φᵀ)ᵀ
    Matrix.trace (Aᵀ * covMat * A) =
      Matrix.trace ((gramMatrix (X * Φᵀ))⁻¹ * (Φ * covMat * Φᵀ)) := by
  intro A
  have hsymm : ((gramMatrix (X * Φᵀ))⁻¹)ᵀ = (gramMatrix (X * Φᵀ))⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, gramMatrix_transpose]
  rw [show Aᵀ * covMat * A = (X * Φᵀ) * (gramMatrix (X * Φᵀ))⁻¹ * (Φ * covMat * Φᵀ) *
      (gramMatrix (X * Φᵀ))⁻¹ * (X * Φᵀ)ᵀ by
    dsimp only [A]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hsymm,
      Matrix.mul_assoc]]
  exact trace_gramInv_sandwich (X * Φᵀ) (Φ * covMat * Φᵀ) hZ

end NoiseAndTestExpectations

/-! ### Schur Decomposition, Full-Space Integrability, MSPE Formula, and Bounds -/

section SchurAndMSPE

/-- Out-of-sample squared prediction error `(x̃ᵀ β + ε̃ - ŷ(X, X β + ε, x̃))²`. -/
def predSqError {m n p : ℕ} (Φ : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (ε : Fin n → ℝ)
    (xTilde : EuclideanSpace ℝ (Fin p)) (εTilde : ℝ) : ℝ :=
  ((xTilde.ofLp ⬝ᵥ β + εTilde) -
    projectedOlsPred Φ (designMatrixOfRows X) (designMatrixOfRows X *ᵥ β + ε)
      xTilde.ofLp) ^ 2

lemma predSqError_def {m n p : ℕ} (Φ : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (ε : Fin n → ℝ)
    (xTilde : EuclideanSpace ℝ (Fin p)) (εTilde : ℝ) :
    predSqError Φ β X ε xTilde εTilde =
      ((xTilde.ofLp ⬝ᵥ β + εTilde) -
        projectedOlsPred Φ (designMatrixOfRows X) (designMatrixOfRows X *ᵥ β + ε)
          xTilde.ofLp) ^ 2 := by rfl

lemma predSqError_nonneg {m n p : ℕ} (Φ : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (ε : Fin n → ℝ)
    (xTilde : EuclideanSpace ℝ (Fin p)) (εTilde : ℝ) :
    0 ≤ predSqError Φ β X ε xTilde εTilde := sq_nonneg _

@[fun_prop]
lemma measurable_projectedHatMatrix_design {m n p : ℕ} (Φ : Matrix (Fin m) (Fin p) ℝ) :
    Measurable fun X : Fin n → EuclideanSpace ℝ (Fin p) ↦
      projectedHatMatrix Φ (designMatrixOfRows X) := by
  simp_rw [projectedHatMatrix_def, gramMatrix_def]
  fun_prop

@[fun_prop]
lemma measurable_predSqError {m n p : ℕ} (Φ : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ) :
    Measurable fun ω : (Fin n → EuclideanSpace ℝ (Fin p)) × (Fin n → ℝ) ×
        EuclideanSpace ℝ (Fin p) × ℝ ↦
      predSqError Φ β ω.1 ω.2.1 ω.2.2.1 ω.2.2.2 := by
  simp_rw [predSqError_def, projectedOlsPred_def, multipleOlsEstimate_def, gramMatrix_def]
  fun_prop

/-- Joint training-and-test probability measure on `(X, ε, x̃, ε̃)`. -/
def jointDataMeasure {p : ℕ} (covMat : Matrix (Fin p) (Fin p) ℝ) (noiseLaw : Measure ℝ)
    (n : ℕ) :
    Measure ((Fin n → EuclideanSpace ℝ (Fin p)) × (Fin n → ℝ) ×
      EuclideanSpace ℝ (Fin p) × ℝ) :=
  (gaussianSampleMeasure n covMat).prod
    ((noiseSampleMeasure n noiseLaw).prod ((multivariateGaussian 0 covMat).prod noiseLaw))

lemma jointDataMeasure_def {p : ℕ} (covMat : Matrix (Fin p) (Fin p) ℝ) (noiseLaw : Measure ℝ)
    (n : ℕ) :
    jointDataMeasure covMat noiseLaw n =
      (gaussianSampleMeasure n covMat).prod
        ((noiseSampleMeasure n noiseLaw).prod ((multivariateGaussian 0 covMat).prod noiseLaw)) := by
  rfl

instance instIsProbabilityMeasure_jointDataMeasure {p : ℕ}
    (covMat : Matrix (Fin p) (Fin p) ℝ) (noiseLaw : Measure ℝ) [IsProbabilityMeasure noiseLaw]
    (n : ℕ) :
    IsProbabilityMeasure (jointDataMeasure covMat noiseLaw n) := by
  rw [jointDataMeasure_def]
  infer_instance

private lemma symm_of_posSemidef {p : ℕ} {covMat : Matrix (Fin p) (Fin p) ℝ}
    (hCov : covMat.PosSemidef) : covMatᵀ = covMat := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hCov.isHermitian.eq

/-- Gaussian Schur independence: the projected rows `r ↦ Φ X_r` and Schur residuals
`r ↦ (I - Σ Φᵀ (Φ Σ Φᵀ)⁻¹ Φ) X_r` are independent under `gaussianSampleMeasure n covMat`. -/
theorem indepFun_wishart_schurResidual {m n p : ℕ} {covMat : Matrix (Fin p) (Fin p) ℝ}
    {Φ : Matrix (Fin m) (Fin p) ℝ} (hCov : covMat.PosSemidef)
    (hSΦ : (Φ * covMat * Φᵀ).PosDef) :
    let K : Matrix (Fin p) (Fin m) ℝ := covMat * Φᵀ * (Φ * covMat * Φᵀ)⁻¹
    IndepFun (fun X r ↦ Φ.toEuclideanLin (X r))
      (fun X r ↦ (1 - K * Φ).toEuclideanLin (X r))
      (gaussianSampleMeasure n covMat) := by
  intro K
  let B : Matrix (Fin p) (Fin p) ℝ := 1 - K * Φ
  let μ := gaussianSampleMeasure n covMat
  have heval : ∀ r : Fin n, HasLaw (fun X ↦ X r) (multivariateGaussian 0 covMat) μ :=
    hasLaw_eval_gaussianSampleMeasure covMat
  have hGauss_row : ∀ r : Fin n, HasGaussianLaw (fun X ↦ X r) μ := fun r ↦
    (heval r).hasGaussianLaw
  have hind_coord : iIndepFun (fun (r : Fin n) (X : Fin n → EuclideanSpace ℝ (Fin p)) ↦ X r) μ := by
    rw [show μ = Measure.pi fun _ ↦ multivariateGaussian 0 covMat from rfl]
    exact iIndepFun_pi fun _ ↦ aemeasurable_id
  have hGauss_all : HasGaussianLaw (fun X : Fin n → EuclideanSpace ℝ (Fin p) ↦ X) μ :=
    hind_coord.hasGaussianLaw hGauss_row
  let L : (Fin n → EuclideanSpace ℝ (Fin p)) →ₗ[ℝ]
      ((Fin n × Fin m → ℝ) × (Fin n × Fin p → ℝ)) :=
    { toFun := fun X ↦ (fun rk ↦ (Φ.toEuclideanLin (X rk.1)) rk.2,
        fun rj ↦ (B.toEuclideanLin (X rj.1)) rj.2)
      map_add' := fun X Y ↦ by ext <;> simp
      map_smul' := fun c X ↦ by ext <;> simp }
  have hGauss_L : HasGaussianLaw (fun X ↦ L X) μ :=
    hGauss_all.map_fun L.toContinuousLinearMap
  have hcross : Φ * covMat * Bᵀ = 0 := by
    have hcovT : covMatᵀ = covMat := symm_of_posSemidef hCov
    have hSinvT : ((Φ * covMat * Φᵀ)⁻¹)ᵀ = (Φ * covMat * Φᵀ)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, ← Matrix.conjTranspose_eq_transpose_of_trivial, hSΦ.1.eq]
    have hKT : Kᵀ = (Φ * covMat * Φᵀ)⁻¹ * Φ * covMat := by
      dsimp only [K]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hcovT, hSinvT,
        ← Matrix.mul_assoc _ Φ covMat]
    calc
      Φ * covMat * Bᵀ = Φ * covMat * (1 - Φᵀ * Kᵀ) := by
            simp only [B, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul]
      _ = Φ * covMat - ((Φ * covMat * Φᵀ) * (Φ * covMat * Φᵀ)⁻¹) * (Φ * covMat) := by
            rw [Matrix.mul_sub, Matrix.mul_one, hKT]; simp only [Matrix.mul_assoc]
      _ = 0 := by
            rw [Matrix.mul_nonsing_inv _ hSΦ.det_pos.ne'.isUnit, Matrix.one_mul, sub_self]
  have hcov0 : ∀ rk : Fin n × Fin m, ∀ rj : Fin n × Fin p,
      cov[fun X ↦ (Φ.toEuclideanLin (X rk.1)) rk.2,
          fun X ↦ (B.toEuclideanLin (X rj.1)) rj.2; μ] = 0 := by
    rintro ⟨r₁, k⟩ ⟨r₂, j⟩
    rcases eq_or_ne r₁ r₂ with rfl | hr
    · let e₁ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single k 1
      let e₂ : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single j 1
      have hcov := TauCeti.Probability.covariance_inner_matrix_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin p)) hCov Φ B e₁ e₂
      have h1 : (fun X : Fin n → EuclideanSpace ℝ (Fin p) ↦ (Φ.toEuclideanLin (X r₁)) k) =
          (fun x : EuclideanSpace ℝ (Fin p) ↦ ⟪e₁, Φ.toEuclideanLin x⟫) ∘ (fun X ↦ X r₁) := by
        funext X; simp [e₁, EuclideanSpace.inner_single_left]
      have h2 : (fun X : Fin n → EuclideanSpace ℝ (Fin p) ↦ (B.toEuclideanLin (X r₁)) j) =
          (fun x : EuclideanSpace ℝ (Fin p) ↦ ⟪e₂, B.toEuclideanLin x⟫) ∘ (fun X ↦ X r₁) := by
        funext X; simp [e₂, EuclideanSpace.inner_single_left]
      rw [h1, h2, ← covariance_map (by fun_prop) (by fun_prop) (heval r₁).aemeasurable,
        (heval r₁).map_eq, hcov, hcross, Matrix.zero_mulVec, dotProduct_zero]
    · have h1 : IndepFun (fun X ↦ (Φ.toEuclideanLin (X r₁)) k)
          (fun X ↦ (B.toEuclideanLin (X r₂)) j) μ :=
        (hind_coord.indepFun hr).comp
          (φ := fun x : EuclideanSpace ℝ (Fin p) ↦ (Φ.toEuclideanLin x) k)
          (ψ := fun x : EuclideanSpace ℝ (Fin p) ↦ (B.toEuclideanLin x) j)
          (by fun_prop) (by fun_prop)
      have hm₁ := ((hGauss_row r₁).map_fun
        ((EuclideanSpace.proj k).comp Φ.toEuclideanLin.toContinuousLinearMap)).memLp_two
      have hm₂ := ((hGauss_row r₂).map_fun
        ((EuclideanSpace.proj j).comp B.toEuclideanLin.toContinuousLinearMap)).memLp_two
      exact h1.covariance_eq_zero hm₁ hm₂
  have hind_eval := HasGaussianLaw.indepFun_of_covariance_eval hGauss_L hcov0
  refine hind_eval.comp
    (φ := fun (f : Fin n × Fin m → ℝ) r ↦ WithLp.toLp 2 fun k ↦ f (r, k))
    (ψ := fun (g : Fin n × Fin p → ℝ) r ↦ WithLp.toLp 2 fun j ↦ g (r, j)) ?_ ?_
  · refine measurable_pi_iff.mpr fun r ↦ (WithLp.measurable_toLp 2 _).comp ?_
    exact measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (r, k)
  · refine measurable_pi_iff.mpr fun r ↦ (WithLp.measurable_toLp 2 _).comp ?_
    exact measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (r, j)

private lemma mulVec_dotProduct_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin n → ℝ) (w : Fin m → ℝ) :
    (A *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (Aᵀ *ᵥ w) := by
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]

private lemma schur_bias_quad_eq {m n p : ℕ} {covMat : Matrix (Fin p) (Fin p) ℝ}
    {Φ : Matrix (Fin m) (Fin p) ℝ} (hCov : covMat.PosSemidef)
    (hSΦ : (Φ * covMat * Φᵀ).PosDef) (Xmat : Matrix (Fin n) (Fin p) ℝ)
    (hZ : IsUnit (gramMatrix (Xmat * Φᵀ))) (β : Fin p → ℝ) :
    let K : Matrix (Fin p) (Fin m) ℝ := covMat * Φᵀ * (Φ * covMat * Φᵀ)⁻¹
    let u₀ : Fin p → ℝ := (1 - (K * Φ)ᵀ) *ᵥ β
    let Z : Matrix (Fin n) (Fin m) ℝ := Xmat * Φᵀ
    let w : Fin n → ℝ := (Xmat * (1 - K * Φ)ᵀ) *ᵥ β
    let M : Matrix (Fin n) (Fin n) ℝ :=
      Z * (gramMatrix Z)⁻¹ * (Φ * covMat * Φᵀ) * (gramMatrix Z)⁻¹ * Zᵀ
    (β - projectedHatMatrix Φ Xmat *ᵥ β) ⬝ᵥ (covMat *ᵥ (β - projectedHatMatrix Φ Xmat *ᵥ β)) =
      u₀ ⬝ᵥ (covMat *ᵥ u₀) + w ⬝ᵥ (M *ᵥ w) := by
  intro K u₀ Z w M
  have hZdet : IsUnit (gramMatrix Z).det := (Matrix.isUnit_iff_isUnit_det _).mp hZ
  have hcovT : covMatᵀ = covMat := symm_of_posSemidef hCov
  have hXeq : Xmat = Z * Kᵀ + Xmat * (1 - K * Φ)ᵀ := by
    calc
      Xmat = Xmat * ((K * Φ) + (1 - K * Φ))ᵀ := by simp
      _ = Xmat * (K * Φ)ᵀ + Xmat * (1 - K * Φ)ᵀ := by rw [Matrix.transpose_add, Matrix.mul_add]
      _ = Z * Kᵀ + Xmat * (1 - K * Φ)ᵀ := by simp only [Z, Matrix.transpose_mul, Matrix.mul_assoc]
  have hZX : Zᵀ *ᵥ (Xmat *ᵥ β) = gramMatrix Z *ᵥ (Kᵀ *ᵥ β) + Zᵀ *ᵥ w := by
    rw [Matrix.mulVec_mulVec]
    conv_lhs =>
      rw [hXeq, Matrix.mul_add, Matrix.add_mulVec, ← Matrix.mul_assoc Zᵀ, ← gramMatrix_def]
    simp only [← Matrix.mulVec_mulVec, w]
  let g : Fin m → ℝ := (gramMatrix Z)⁻¹ *ᵥ (Zᵀ *ᵥ w)
  have hPβ : projectedHatMatrix Φ Xmat *ᵥ β = Φᵀ *ᵥ (Kᵀ *ᵥ β) + Φᵀ *ᵥ g := by
    have hP_eq : projectedHatMatrix Φ Xmat *ᵥ β =
        Φᵀ *ᵥ ((gramMatrix Z)⁻¹ *ᵥ (Zᵀ *ᵥ (Xmat *ᵥ β))) := by
      rw [projectedHatMatrix_def]
      simp only [Z, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
        Matrix.mulVec_mulVec]
    rw [hP_eq, hZX, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hZdet,
      Matrix.one_mulVec, Matrix.mulVec_add]
  have hdiff : β - projectedHatMatrix Φ Xmat *ᵥ β = u₀ - Φᵀ *ᵥ g := by
    have hu₀ : u₀ = β - Φᵀ *ᵥ (Kᵀ *ᵥ β) := by
      simp only [u₀, Matrix.transpose_mul, Matrix.sub_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_mulVec]
    rw [hPβ, hu₀]; abel
  have hΦcov_u₀ : Φ *ᵥ (covMat *ᵥ u₀) = 0 := by
    have hSinvT : ((Φ * covMat * Φᵀ)⁻¹)ᵀ = (Φ * covMat * Φᵀ)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, ← Matrix.conjTranspose_eq_transpose_of_trivial, hSΦ.1.eq]
    have hmat : Φ * covMat * (1 - (K * Φ)ᵀ) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one]
      simp only [K, Matrix.transpose_mul, Matrix.transpose_transpose, hSinvT, hcovT]
      rw [← Matrix.mul_assoc (Φ * covMat) Φᵀ, ← Matrix.mul_assoc (Φ * covMat * Φᵀ),
        Matrix.mul_nonsing_inv _ hSΦ.det_pos.ne'.isUnit, Matrix.one_mul, sub_self]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmat, Matrix.zero_mulVec]
  have horth : (Φᵀ *ᵥ g) ⬝ᵥ (covMat *ᵥ u₀) = 0 := by
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hΦcov_u₀, dotProduct_zero]
  have horth2 : u₀ ⬝ᵥ (covMat *ᵥ (Φᵀ *ᵥ g)) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hcovT, dotProduct_comm, horth]
  have hgquad : (Φᵀ *ᵥ g) ⬝ᵥ (covMat *ᵥ (Φᵀ *ᵥ g)) = w ⬝ᵥ (M *ᵥ w) := by
    have hGinvT : ((gramMatrix Z)⁻¹)ᵀ = (gramMatrix Z)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, gramMatrix_transpose]
    have h1 : (Φᵀ *ᵥ g) ⬝ᵥ (covMat *ᵥ (Φᵀ *ᵥ g)) = g ⬝ᵥ ((Φ * covMat * Φᵀ) *ᵥ g) := by
      rw [mulVec_dotProduct_eq, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec]
    have h2 : g ⬝ᵥ ((Φ * covMat * Φᵀ) *ᵥ g) =
        (Zᵀ *ᵥ w) ⬝ᵥ (((gramMatrix Z)⁻¹ * (Φ * covMat * Φᵀ) * (gramMatrix Z)⁻¹) *ᵥ
          (Zᵀ *ᵥ w)) := by
      conv_lhs => arg 1; dsimp only [g]
      rw [mulVec_dotProduct_eq, hGinvT]
      conv_lhs => arg 2; dsimp only [g]; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have h3 : (Zᵀ *ᵥ w) ⬝ᵥ (((gramMatrix Z)⁻¹ * (Φ * covMat * Φᵀ) * (gramMatrix Z)⁻¹) *ᵥ
        (Zᵀ *ᵥ w)) = w ⬝ᵥ (M *ᵥ w) := by
      rw [mulVec_dotProduct_eq, Matrix.transpose_transpose]
      conv_lhs => arg 2; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      congr 2
      simp only [M, Matrix.mul_assoc]
    exact h1.trans (h2.trans h3)
  rw [hdiff, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, horth, horth2,
    hgquad]
  ring

/-- Integrability of the conditional prediction bias `(β - P_X β)ᵀ Σ (β - P_X β)` under
`gaussianSampleMeasure n covMat`. -/
theorem integrable_projectedHatMatrix_bias {m n p : ℕ} {covMat : Matrix (Fin p) (Fin p) ℝ}
    {Φ : Matrix (Fin m) (Fin p) ℝ} (hCov : covMat.PosSemidef)
    (hSΦ : (Φ * covMat * Φᵀ).PosDef) (hm_lt : (m : ℝ) + 1 < (n : ℝ)) (β : Fin p → ℝ) :
    Integrable (fun X ↦ (β - projectedHatMatrix Φ (designMatrixOfRows X) *ᵥ β) ⬝ᵥ
        (covMat *ᵥ (β - projectedHatMatrix Φ (designMatrixOfRows X) *ᵥ β)))
      (gaussianSampleMeasure n covMat) := by
  let μ := gaussianSampleMeasure n covMat
  have hm_le : m ≤ n := by exact_mod_cast (by linarith : (m : ℝ) ≤ n)
  let K : Matrix (Fin p) (Fin m) ℝ := covMat * Φᵀ * (Φ * covMat * Φᵀ)⁻¹
  let u₀ : Fin p → ℝ := (1 - (K * Φ)ᵀ) *ᵥ β
  let B : Matrix (Fin p) (Fin p) ℝ := 1 - K * Φ
  let Zproc : (Fin n → EuclideanSpace ℝ (Fin p)) → (Fin n → EuclideanSpace ℝ (Fin m)) :=
    fun X r ↦ Φ.toEuclideanLin (X r)
  let Wproc : (Fin n → EuclideanSpace ℝ (Fin p)) → (Fin n → EuclideanSpace ℝ (Fin p)) :=
    fun X r ↦ B.toEuclideanLin (X r)
  let w : (Fin n → EuclideanSpace ℝ (Fin p)) → Fin n → ℝ :=
    fun X r ↦ (Wproc X r).ofLp ⬝ᵥ β
  let Mmat : (Fin n → EuclideanSpace ℝ (Fin m)) → Matrix (Fin n) (Fin n) ℝ := fun z ↦
    let Z := designMatrixOfRows z
    Z * (gramMatrix Z)⁻¹ * (Φ * covMat * Φᵀ) * (gramMatrix Z)⁻¹ * Zᵀ
  have hw_eq : ∀ X, w X = (designMatrixOfRows X * Bᵀ) *ᵥ β := fun X ↦ by
    ext r
    have hrow : (designMatrixOfRows X * Bᵀ) r = (Wproc X r).ofLp := by
      ext j
      simp only [Matrix.mul_apply, designMatrixOfRows_apply, Matrix.transpose_apply,
        Wproc, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
    simp only [w, Matrix.mulVec, hrow]
  have hind_zw : IndepFun Zproc w μ := by
    refine (indepFun_wishart_schurResidual hCov hSΦ).comp (φ := id)
      (ψ := fun g r ↦ (g r).ofLp ⬝ᵥ β) measurable_id ?_
    refine measurable_pi_iff.mpr fun r ↦ Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    exact ((PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) j).measurable.comp
      (measurable_pi_apply r)).mul measurable_const
  let L_w : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ :=
    ({ toFun := fun x ↦ (B.toEuclideanLin x).ofLp ⬝ᵥ β
       map_add' := fun x y ↦ by simp
       map_smul' := fun c x ↦ by simp } :
      EuclideanSpace ℝ (Fin p) →ₗ[ℝ] ℝ).toContinuousLinearMap
  let uLaw : Measure ℝ := (multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) covMat).map L_w
  have huLaw_prob : IsProbabilityMeasure uLaw := by dsimp [uLaw]; infer_instance
  have huLaw_mem : MemLp id 2 uLaw := by
    rw [memLp_map_measure_iff aestronglyMeasurable_id L_w.measurable.aemeasurable]
    exact L_w.comp_memLp' IsGaussian.memLp_two_id
  have huLaw_mean : ∫ e, e ∂uLaw = 0 := by
    change ∫ e, id e ∂uLaw = 0
    rw [integral_map L_w.measurable.aemeasurable aestronglyMeasurable_id]
    have h0 : ∫ x, x ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) covMat = 0 :=
      integral_id_multivariateGaussian
    simpa [h0] using L_w.integral_comp_comm
      (IsGaussian.integrable_id (μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) covMat))
  have hw_law : HasLaw w (noiseSampleMeasure n uLaw) μ := by
    refine ⟨by fun_prop, ?_⟩
    rw [show μ = Measure.pi fun _ ↦ multivariateGaussian 0 covMat from rfl,
      noiseSampleMeasure_def]
    exact Measure.pi_map_pi (fun _ ↦ L_w.measurable.aemeasurable)
  have hZ_meas : Measurable Zproc := measurable_pi_iff.mpr fun r ↦
    Φ.toEuclideanLin.continuous_of_finiteDimensional.measurable.comp (measurable_pi_apply r)
  have hZ_law : HasLaw Zproc (μ.map Zproc) μ := ⟨hZ_meas.aemeasurable, rfl⟩
  have hpair := (indepFun_iff_hasLaw_prodMk_prod hZ_law hw_law).mp hind_zw
  have hg_meas : Measurable fun X : Fin n → EuclideanSpace ℝ (Fin p) ↦
      (β - projectedHatMatrix Φ (designMatrixOfRows X) *ᵥ β) ⬝ᵥ
        (covMat *ᵥ (β - projectedHatMatrix Φ (designMatrixOfRows X) *ᵥ β)) := by fun_prop
  refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun X ↦
    show (0 : ℝ) ≤ _ from by simpa only [star_trivial] using hCov.dotProduct_mulVec_nonneg _)]
  have hae_eq :
      (fun X ↦ ENNReal.ofReal ((β - projectedHatMatrix Φ (designMatrixOfRows X) *ᵥ β) ⬝ᵥ
        (covMat *ᵥ (β - projectedHatMatrix Φ (designMatrixOfRows X) *ᵥ β)))) =ᵐ[μ]
      (fun X ↦ ENNReal.ofReal (u₀ ⬝ᵥ (covMat *ᵥ u₀)) +
        ENNReal.ofReal (w X ⬝ᵥ (Mmat (Zproc X) *ᵥ w X))) := by
    filter_upwards [ae_posDef_gramMatrix_projected hCov hSΦ hm_le] with X hX
    have hZunit : IsUnit (gramMatrix (designMatrixOfRows X * Φᵀ)) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr hX.det_pos.ne'.isUnit
    have hsch := schur_bias_quad_eq hCov hSΦ (designMatrixOfRows X) hZunit β
    have hZeq : designMatrixOfRows X * Φᵀ = designMatrixOfRows (Zproc X) :=
      designMatrixOfRows_mul_transpose_eq Φ X
    have hMeq : Mmat (Zproc X) = (designMatrixOfRows X * Φᵀ) *
        (gramMatrix (designMatrixOfRows X * Φᵀ))⁻¹ * (Φ * covMat * Φᵀ) *
        (gramMatrix (designMatrixOfRows X * Φᵀ))⁻¹ * (designMatrixOfRows X * Φᵀ)ᵀ := by
      simp only [Mmat, hZeq]
    rw [hsch, ← hw_eq X, ← hMeq, ENNReal.ofReal_add (by
      simpa only [star_trivial] using hCov.dotProduct_mulVec_nonneg u₀)]
    have hMpsd : (Mmat (Zproc X)).PosSemidef := by
      let A := designMatrixOfRows (Zproc X) * (gramMatrix (designMatrixOfRows (Zproc X)))⁻¹
      have hAT : Aᵀ = (gramMatrix (designMatrixOfRows (Zproc X)))⁻¹ *
          (designMatrixOfRows (Zproc X))ᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, gramMatrix_transpose]
      have hMA : Mmat (Zproc X) = A * (Φ * covMat * Φᵀ) * Aᴴ := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, hAT]
        simp only [Mmat, A, Matrix.mul_assoc]
      rw [hMA]
      exact hSΦ.posSemidef.mul_mul_conjTranspose_same A
    exact hMpsd.dotProduct_mulVec_nonneg (w X)
  rw [lintegral_congr_ae hae_eq, lintegral_add_left measurable_const]
  have h1_lt :
      (∫⁻ _ : Fin n → EuclideanSpace ℝ (Fin p), ENNReal.ofReal (u₀ ⬝ᵥ (covMat *ᵥ u₀)) ∂μ) < ⊤ := by
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top
  refine ENNReal.add_lt_top.mpr ⟨h1_lt, ?_⟩
  have hM_meas : Measurable Mmat := by
    simp only [Mmat, gramMatrix_def]
    fun_prop
  have hquad_meas : Measurable fun q : (Fin n → EuclideanSpace ℝ (Fin m)) × (Fin n → ℝ) ↦
      ENNReal.ofReal (q.2 ⬝ᵥ (Mmat q.1 *ᵥ q.2)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    fun_prop
  rw [show (∫⁻ X, ENNReal.ofReal (w X ⬝ᵥ (Mmat (Zproc X) *ᵥ w X)) ∂μ) =
      ∫⁻ q : (Fin n → EuclideanSpace ℝ (Fin m)) × (Fin n → ℝ),
        ENNReal.ofReal (q.2 ⬝ᵥ (Mmat q.1 *ᵥ q.2)) ∂((μ.map Zproc).prod (noiseSampleMeasure n uLaw))
      from hpair.lintegral_comp hquad_meas.aemeasurable]
  rw [lintegral_prod _ hquad_meas.aemeasurable]
  have hinner : ∀ z : Fin n → EuclideanSpace ℝ (Fin m),
      (∫⁻ ε : Fin n → ℝ, ENNReal.ofReal (ε ⬝ᵥ (Mmat z *ᵥ ε)) ∂noiseSampleMeasure n uLaw) =
        ENNReal.ofReal ((∫ e, e ^ 2 ∂uLaw) * Matrix.trace (Mmat z)) := fun z ↦ by
    have hMpsd : (Mmat z).PosSemidef := by
      let A := designMatrixOfRows z * (gramMatrix (designMatrixOfRows z))⁻¹
      have hAT : Aᵀ = (gramMatrix (designMatrixOfRows z))⁻¹ * (designMatrixOfRows z)ᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, gramMatrix_transpose]
      have hMA : Mmat z = A * (Φ * covMat * Φᵀ) * Aᴴ := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, hAT]
        simp only [Mmat, A, Matrix.mul_assoc]
      rw [hMA]
      exact hSΦ.posSemidef.mul_mul_conjTranspose_same A
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_noise_quadratic huLaw_mem (Mmat z))
      (Filter.Eventually.of_forall fun ε ↦ hMpsd.dotProduct_mulVec_nonneg ε),
      integral_noise_quadratic_eq huLaw_mem huLaw_mean rfl (Mmat z)]
  simp_rw [hinner]
  have htr_meas : Measurable fun z : Fin n → EuclideanSpace ℝ (Fin m) ↦
      ENNReal.ofReal ((∫ e, e ^ 2 ∂uLaw) * Matrix.trace (Mmat z)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul
      (Finset.measurable_sum Finset.univ fun i _ ↦
        (measurable_pi_apply i).comp ((measurable_pi_apply i).comp hM_meas)))
  rw [← hZ_law.lintegral_comp htr_meas.aemeasurable]
  have hae_tr : (fun X ↦ ENNReal.ofReal ((∫ e, e ^ 2 ∂uLaw) * Matrix.trace (Mmat (Zproc X)))) =ᵐ[μ]
      fun X ↦ ENNReal.ofReal ((∫ e, e ^ 2 ∂uLaw) *
        Matrix.trace ((gramMatrix (designMatrixOfRows X * Φᵀ))⁻¹ * (Φ * covMat * Φᵀ))) := by
    filter_upwards [ae_posDef_gramMatrix_projected hCov hSΦ hm_le] with X hX
    have hZdet : IsUnit (gramMatrix (designMatrixOfRows X * Φᵀ)).det := hX.det_pos.ne'.isUnit
    have hZeq : designMatrixOfRows X * Φᵀ = designMatrixOfRows (Zproc X) :=
      designMatrixOfRows_mul_transpose_eq Φ X
    have htr : Matrix.trace (Mmat (Zproc X)) =
        Matrix.trace ((gramMatrix (designMatrixOfRows X * Φᵀ))⁻¹ * (Φ * covMat * Φᵀ)) := by
      dsimp only [Mmat]
      rw [← hZeq]
      calc
        Matrix.trace ((designMatrixOfRows X * Φᵀ) *
            (gramMatrix (designMatrixOfRows X * Φᵀ))⁻¹ * (Φ * covMat * Φᵀ) *
            (gramMatrix (designMatrixOfRows X * Φᵀ))⁻¹ * (designMatrixOfRows X * Φᵀ)ᵀ)
            = Matrix.trace ((designMatrixOfRows X * Φᵀ) *
                ((gramMatrix (designMatrixOfRows X * Φᵀ))⁻¹ * (Φ * covMat * Φᵀ) *
                (gramMatrix (designMatrixOfRows X * Φᵀ))⁻¹ * (designMatrixOfRows X * Φᵀ)ᵀ)) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.trace (((gramMatrix (designMatrixOfRows X * Φᵀ))⁻¹ * (Φ * covMat * Φᵀ) *
                (gramMatrix (designMatrixOfRows X * Φᵀ))⁻¹ * (designMatrixOfRows X * Φᵀ)ᵀ) *
                (designMatrixOfRows X * Φᵀ)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((gramMatrix (designMatrixOfRows X * Φᵀ))⁻¹ * (Φ * covMat * Φᵀ) *
                ((gramMatrix (designMatrixOfRows X * Φᵀ))⁻¹ *
                  gramMatrix (designMatrixOfRows X * Φᵀ))) := by
              simp only [gramMatrix_def, Matrix.mul_assoc]
        _ = Matrix.trace ((gramMatrix (designMatrixOfRows X * Φᵀ))⁻¹ * (Φ * covMat * Φᵀ)) := by
              rw [Matrix.nonsing_inv_mul _ hZdet, Matrix.mul_one]
    rw [htr]
  rw [lintegral_congr_ae hae_tr]
  have hint_full :=
    (integrable_inv_gramMatrix_projected hCov hSΦ hm_lt).const_mul (∫ e, e ^ 2 ∂uLaw)
  refine lt_of_le_of_lt (lintegral_mono fun X ↦ ?_) hint_full.hasFiniteIntegral
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

private lemma predSqError_eq_test_sq {m n p : ℕ} (Φ : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) (ε : Fin n → ℝ)
    (xTilde : EuclideanSpace ℝ (Fin p)) (εTilde : ℝ) :
    predSqError Φ β X ε xTilde εTilde =
      (xTilde.ofLp ⬝ᵥ ((β - projectedHatMatrix Φ (designMatrixOfRows X) *ᵥ β) -
        (Φᵀ * (gramMatrix (designMatrixOfRows X * Φᵀ))⁻¹ *
          (designMatrixOfRows X * Φᵀ)ᵀ) *ᵥ ε) + εTilde) ^ 2 := by
  let Xmat := designMatrixOfRows X
  let Z := Xmat * Φᵀ
  let A := Φᵀ * (gramMatrix Z)⁻¹ * Zᵀ
  rw [predSqError_def, projectedOlsPred_def, multipleOlsEstimate_def]
  have h1 : (Φ *ᵥ xTilde.ofLp) ⬝ᵥ ((gramMatrix Z)⁻¹ *ᵥ (Zᵀ *ᵥ (Xmat *ᵥ β + ε))) =
      xTilde.ofLp ⬝ᵥ (projectedHatMatrix Φ Xmat *ᵥ β) + xTilde.ofLp ⬝ᵥ (A *ᵥ ε) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_add, dotProduct_add]
    congr 1
    · rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]
      congr 1
      simp only [projectedHatMatrix_def, Z, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.mul_assoc, Matrix.mulVec_mulVec]
    · rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]
      congr 1
      simp only [A, Matrix.mul_assoc, Matrix.mulVec_mulVec]
  rw [h1, dotProduct_sub, dotProduct_sub]
  ring

private lemma quad_sub_expand {n p : ℕ} {covMat : Matrix (Fin p) (Fin p) ℝ}
    (hCov : covMat.PosSemidef) (u : Fin p → ℝ) (A : Matrix (Fin p) (Fin n) ℝ) (ε : Fin n → ℝ) :
    (u - A *ᵥ ε) ⬝ᵥ (covMat *ᵥ (u - A *ᵥ ε)) =
      u ⬝ᵥ (covMat *ᵥ u) - 2 * ((Aᵀ *ᵥ (covMat *ᵥ u)) ⬝ᵥ ε) +
        ε ⬝ᵥ ((Aᵀ * covMat * A) *ᵥ ε) := by
  have hcovT : covMatᵀ = covMat := symm_of_posSemidef hCov
  have hcross₁ : (A *ᵥ ε) ⬝ᵥ (covMat *ᵥ u) = (Aᵀ *ᵥ (covMat *ᵥ u)) ⬝ᵥ ε := by
    rw [mulVec_dotProduct_eq, dotProduct_comm]
  have hcross₂ : u ⬝ᵥ (covMat *ᵥ (A *ᵥ ε)) = (Aᵀ *ᵥ (covMat *ᵥ u)) ⬝ᵥ ε := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hcovT, dotProduct_comm, hcross₁]
  have hquad : (A *ᵥ ε) ⬝ᵥ (covMat *ᵥ (A *ᵥ ε)) = ε ⬝ᵥ ((Aᵀ * covMat * A) *ᵥ ε) := by
    rw [mulVec_dotProduct_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hcross₁, hcross₂, hquad]
  ring

private lemma predSqError_mid_int_eq_aux {n p : ℕ} {covMat : Matrix (Fin p) (Fin p) ℝ}
    (hCov : covMat.PosSemidef) {noiseLaw : Measure ℝ} [IsProbabilityMeasure noiseLaw]
    (hnoise_mem : MemLp id 2 noiseLaw) (hnoise_mean : ∫ e, e ∂noiseLaw = 0)
    (f : (Fin n → ℝ) → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (hf_meas : Measurable fun p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin p) × ℝ ↦ f p.1 p.2.1 p.2.2)
    (hf_nonneg : ∀ ε xTilde εTilde, 0 ≤ f ε xTilde εTilde)
    (A : Matrix (Fin p) (Fin n) ℝ) (u : Fin p → ℝ) (σSq : ℝ)
    (hσSq : ∫ e, e ^ 2 ∂noiseLaw = σSq)
    (hf_eq : ∀ ε xTilde εTilde, f ε xTilde εTilde = (xTilde.ofLp ⬝ᵥ (u - A *ᵥ ε) + εTilde) ^ 2) :
    Integrable (fun p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin p) × ℝ ↦ f p.1 p.2.1 p.2.2)
      ((noiseSampleMeasure n noiseLaw).prod ((multivariateGaussian 0 covMat).prod noiseLaw)) ∧
      ∫ p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin p) × ℝ, f p.1 p.2.1 p.2.2
          ∂((noiseSampleMeasure n noiseLaw).prod
            ((multivariateGaussian 0 covMat).prod noiseLaw)) =
        u ⬝ᵥ (covMat *ᵥ u) + σSq + σSq * Matrix.trace (Aᵀ * covMat * A) := by
  have hinner_int : ∀ ε : Fin n → ℝ,
      Integrable (fun q : EuclideanSpace ℝ (Fin p) × ℝ ↦ f ε q.1 q.2)
        ((multivariateGaussian 0 covMat).prod noiseLaw) := fun ε ↦ by
    simp_rw [hf_eq ε]
    exact integrable_test_sq hnoise_mem _
  have hinner_val : ∀ ε : Fin n → ℝ,
      ∫ q : EuclideanSpace ℝ (Fin p) × ℝ, f ε q.1 q.2
          ∂((multivariateGaussian 0 covMat).prod noiseLaw) =
        u ⬝ᵥ (covMat *ᵥ u) + σSq -
          2 * ((Aᵀ *ᵥ (covMat *ᵥ u)) ⬝ᵥ ε) + ε ⬝ᵥ ((Aᵀ * covMat * A) *ᵥ ε) := fun ε ↦ by
    simp_rw [hf_eq ε]
    rw [integral_test_sq_eq hCov hnoise_mem hnoise_mean hσSq (u - A *ᵥ ε),
      quad_sub_expand hCov u A ε]
    ring
  have hint1 : Integrable (fun _ : Fin n → ℝ ↦ u ⬝ᵥ (covMat *ᵥ u) + σSq)
      (noiseSampleMeasure n noiseLaw) := integrable_const _
  have hint2 : Integrable (fun ε : Fin n → ℝ ↦ 2 * ((Aᵀ *ᵥ (covMat *ᵥ u)) ⬝ᵥ ε))
      (noiseSampleMeasure n noiseLaw) := (integrable_noise_dotProduct hnoise_mem _).const_mul 2
  have hint3 : Integrable (fun ε : Fin n → ℝ ↦ ε ⬝ᵥ ((Aᵀ * covMat * A) *ᵥ ε))
      (noiseSampleMeasure n noiseLaw) := integrable_noise_quadratic hnoise_mem _
  have hint12 : Integrable (fun ε : Fin n → ℝ ↦
      u ⬝ᵥ (covMat *ᵥ u) + σSq - 2 * ((Aᵀ *ᵥ (covMat *ᵥ u)) ⬝ᵥ ε))
      (noiseSampleMeasure n noiseLaw) := hint1.sub hint2
  have hint_ε : Integrable (fun ε : Fin n → ℝ ↦
      u ⬝ᵥ (covMat *ᵥ u) + σSq -
        2 * ((Aᵀ *ᵥ (covMat *ᵥ u)) ⬝ᵥ ε) + ε ⬝ᵥ ((Aᵀ * covMat * A) *ᵥ ε))
      (noiseSampleMeasure n noiseLaw) := hint12.add hint3
  have hprod_int : Integrable (fun p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin p) × ℝ ↦
      f p.1 p.2.1 p.2.2)
      ((noiseSampleMeasure n noiseLaw).prod ((multivariateGaussian 0 covMat).prod noiseLaw)) := by
    rw [integrable_prod_iff hf_meas.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall hinner_int, ?_⟩
    refine hint_ε.congr (Filter.Eventually.of_forall fun ε ↦ ?_)
    dsimp only
    rw [← hinner_val ε]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
    exact (Real.norm_of_nonneg (hf_nonneg ε q.1 q.2)).symm
  refine ⟨hprod_int, ?_⟩
  rw [integral_prod _ hprod_int]
  have hcongr : (fun ε : Fin n → ℝ ↦
        ∫ q, f ε q.1 q.2 ∂((multivariateGaussian 0 covMat).prod noiseLaw)) =
      fun ε ↦ u ⬝ᵥ (covMat *ᵥ u) + σSq -
        2 * ((Aᵀ *ᵥ (covMat *ᵥ u)) ⬝ᵥ ε) + ε ⬝ᵥ ((Aᵀ * covMat * A) *ᵥ ε) :=
    funext hinner_val
  rw [hcongr, integral_add hint12 hint3, integral_sub hint1 hint2, integral_const,
    probReal_univ, one_smul, integral_const_mul,
    integral_noise_dotProduct_eq_zero hnoise_mem hnoise_mean, mul_zero, sub_zero,
    integral_noise_quadratic_eq hnoise_mem hnoise_mean hσSq]

private lemma predSqError_mid_int_eq {m n p : ℕ} {covMat : Matrix (Fin p) (Fin p) ℝ}
    (Φ : Matrix (Fin m) (Fin p) ℝ) (hCov : covMat.PosSemidef) {noiseLaw : Measure ℝ}
    [IsProbabilityMeasure noiseLaw] (hnoise_mem : MemLp id 2 noiseLaw)
    (hnoise_mean : ∫ e, e ∂noiseLaw = 0) (β : Fin p → ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin p)) :
    Integrable (fun p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin p) × ℝ ↦
        predSqError Φ β X p.1 p.2.1 p.2.2)
      ((noiseSampleMeasure n noiseLaw).prod
        ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) covMat).prod noiseLaw)) ∧
      ∫ p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin p) × ℝ,
          predSqError Φ β X p.1 p.2.1 p.2.2
          ∂((noiseSampleMeasure n noiseLaw).prod
            ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) covMat).prod noiseLaw)) =
        (β - projectedHatMatrix Φ (designMatrixOfRows X) *ᵥ β) ⬝ᵥ
            (covMat *ᵥ (β - projectedHatMatrix Φ (designMatrixOfRows X) *ᵥ β)) +
          (∫ e, e ^ 2 ∂noiseLaw) +
          (∫ e, e ^ 2 ∂noiseLaw) *
            Matrix.trace ((Φᵀ * (gramMatrix (designMatrixOfRows X * Φᵀ))⁻¹ *
              (designMatrixOfRows X * Φᵀ)ᵀ)ᵀ * covMat *
              (Φᵀ * (gramMatrix (designMatrixOfRows X * Φᵀ))⁻¹ *
                (designMatrixOfRows X * Φᵀ)ᵀ)) := by
  have hf_meas : Measurable fun p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin p) × ℝ ↦
      predSqError Φ β X p.1 p.2.1 p.2.2 := by
    simp_rw [predSqError_def, projectedOlsPred_def, multipleOlsEstimate_def, gramMatrix_def]
    fun_prop
  exact predSqError_mid_int_eq_aux hCov hnoise_mem hnoise_mean (predSqError Φ β X) hf_meas
    (predSqError_nonneg Φ β X)
    (Φᵀ * (gramMatrix (designMatrixOfRows X * Φᵀ))⁻¹ * (designMatrixOfRows X * Φᵀ)ᵀ)
    (β - projectedHatMatrix Φ (designMatrixOfRows X) *ᵥ β) (∫ e, e ^ 2 ∂noiseLaw) rfl
    (predSqError_eq_test_sq Φ β X)

/-- Integrability of `predSqError` on `jointDataMeasure covMat noiseLaw n`. -/
theorem integrable_predSqError {m n p : ℕ} {covMat : Matrix (Fin p) (Fin p) ℝ}
    {Φ : Matrix (Fin m) (Fin p) ℝ} {noiseLaw : Measure ℝ} [IsProbabilityMeasure noiseLaw]
    (hCov : covMat.PosSemidef) (hSΦ : (Φ * covMat * Φᵀ).PosDef)
    (hm_lt : (m : ℝ) + 1 < (n : ℝ)) (hnoise_mem : MemLp id 2 noiseLaw)
    (hnoise_mean : ∫ e, e ∂noiseLaw = 0) (β : Fin p → ℝ) :
    Integrable (fun ω ↦ predSqError Φ β ω.1 ω.2.1 ω.2.2.1 ω.2.2.2)
      (jointDataMeasure covMat noiseLaw n) := by
  let μX := gaussianSampleMeasure n covMat
  let μNoise := noiseSampleMeasure n noiseLaw
  let μTest := (multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) covMat).prod noiseLaw
  have hm_le : m ≤ n := by exact_mod_cast (by linarith : (m : ℝ) ≤ n)
  rw [jointDataMeasure_def, integrable_prod_iff (measurable_predSqError Φ β).aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun X ↦
    (predSqError_mid_int_eq Φ hCov hnoise_mem hnoise_mean β X).1, ?_⟩
  have hnorm_eq : (fun X : Fin n → EuclideanSpace ℝ (Fin p) ↦
      ∫ p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin p) × ℝ,
        ‖predSqError Φ β X p.1 p.2.1 p.2.2‖ ∂(μNoise.prod μTest)) =
      fun X ↦ ∫ p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin p) × ℝ,
        predSqError Φ β X p.1 p.2.1 p.2.2 ∂(μNoise.prod μTest) := by
    funext X
    simp_rw [Real.norm_of_nonneg (predSqError_nonneg Φ β X _ _ _)]
  rw [hnorm_eq]
  have hint_ae :
      (fun X : Fin n → EuclideanSpace ℝ (Fin p) ↦
        (β - projectedHatMatrix Φ (designMatrixOfRows X) *ᵥ β) ⬝ᵥ
            (covMat *ᵥ (β - projectedHatMatrix Φ (designMatrixOfRows X) *ᵥ β)) +
          (∫ e, e ^ 2 ∂noiseLaw) + (∫ e, e ^ 2 ∂noiseLaw) *
          Matrix.trace ((gramMatrix (designMatrixOfRows X * Φᵀ))⁻¹ * (Φ * covMat * Φᵀ))) =ᵐ[μX]
      fun X ↦ ∫ p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin p) × ℝ,
        predSqError Φ β X p.1 p.2.1 p.2.2 ∂(μNoise.prod μTest) := by
    filter_upwards [ae_posDef_gramMatrix_projected hCov hSΦ hm_le] with X hX
    have hZunit : IsUnit (gramMatrix (designMatrixOfRows X * Φᵀ)) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr hX.det_pos.ne'.isUnit
    rw [(predSqError_mid_int_eq Φ hCov hnoise_mem hnoise_mean β X).2,
      trace_projectedHatNoise_mul_covMat Φ covMat (designMatrixOfRows X) hZunit]
  exact (((integrable_projectedHatMatrix_bias hCov hSΦ hm_lt β).add
    (integrable_const (∫ e, e ^ 2 ∂noiseLaw))).add
    ((integrable_inv_gramMatrix_projected hCov hSΦ hm_lt).const_mul _)).congr hint_ae

/-- Exact unconditional MSPE decomposition (`L1004-1025`):
`E[(ỹ - ŷ)²] = E[(β - P_X β)ᵀ Σ (β - P_X β)] + σ² (1 + m / (n - m - 1))`. -/
theorem integral_predSqError_eq {m n p : ℕ} {covMat : Matrix (Fin p) (Fin p) ℝ}
    {Φ : Matrix (Fin m) (Fin p) ℝ} {noiseLaw : Measure ℝ} [IsProbabilityMeasure noiseLaw]
    (hCov : covMat.PosSemidef) (hSΦ : (Φ * covMat * Φᵀ).PosDef)
    (hm_lt : (m : ℝ) + 1 < (n : ℝ)) (hnoise_mem : MemLp id 2 noiseLaw)
    (hnoise_mean : ∫ e, e ∂noiseLaw = 0) {σSq : ℝ}
    (hnoise_var : ∫ e, e ^ 2 ∂noiseLaw = σSq) (β : Fin p → ℝ) :
    ∫ ω, predSqError Φ β ω.1 ω.2.1 ω.2.2.1 ω.2.2.2 ∂jointDataMeasure covMat noiseLaw n =
      (∫ X, (β - projectedHatMatrix Φ (designMatrixOfRows X) *ᵥ β) ⬝ᵥ
          (covMat *ᵥ (β - projectedHatMatrix Φ (designMatrixOfRows X) *ᵥ β))
          ∂gaussianSampleMeasure n covMat) +
        σSq * (1 + (m : ℝ) / ((n : ℝ) - m - 1)) := by
  subst hnoise_var
  let μX := gaussianSampleMeasure n covMat
  let μNoise := noiseSampleMeasure n noiseLaw
  let μTest := (multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) covMat).prod noiseLaw
  have hm_le : m ≤ n := by exact_mod_cast (by linarith : (m : ℝ) ≤ n)
  have hfull := integrable_predSqError hCov hSΦ hm_lt hnoise_mem hnoise_mean β
  rw [jointDataMeasure_def, integral_prod _ hfull]
  have hae : (fun X : Fin n → EuclideanSpace ℝ (Fin p) ↦
      ∫ p : (Fin n → ℝ) × EuclideanSpace ℝ (Fin p) × ℝ,
        predSqError Φ β X p.1 p.2.1 p.2.2 ∂(μNoise.prod μTest)) =ᵐ[μX]
      fun X ↦ (β - projectedHatMatrix Φ (designMatrixOfRows X) *ᵥ β) ⬝ᵥ
          (covMat *ᵥ (β - projectedHatMatrix Φ (designMatrixOfRows X) *ᵥ β)) +
        ((∫ e, e ^ 2 ∂noiseLaw) + (∫ e, e ^ 2 ∂noiseLaw) *
          Matrix.trace ((gramMatrix (designMatrixOfRows X * Φᵀ))⁻¹ * (Φ * covMat * Φᵀ))) := by
    filter_upwards [ae_posDef_gramMatrix_projected hCov hSΦ hm_le] with X hX
    have hZunit : IsUnit (gramMatrix (designMatrixOfRows X * Φᵀ)) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr hX.det_pos.ne'.isUnit
    rw [(predSqError_mid_int_eq Φ hCov hnoise_mem hnoise_mean β X).2,
      trace_projectedHatNoise_mul_covMat Φ covMat (designMatrixOfRows X) hZunit]
    ring
  have hint_bias := integrable_projectedHatMatrix_bias hCov hSΦ hm_lt β (Φ := Φ)
  have hint_tr : Integrable (fun X ↦ (∫ e, e ^ 2 ∂noiseLaw) *
      Matrix.trace ((gramMatrix (designMatrixOfRows X * Φᵀ))⁻¹ * (Φ * covMat * Φᵀ))) μX :=
    (integrable_inv_gramMatrix_projected hCov hSΦ hm_lt).const_mul _
  have hint_rhs : Integrable (fun X ↦ (∫ e, e ^ 2 ∂noiseLaw) + (∫ e, e ^ 2 ∂noiseLaw) *
      Matrix.trace ((gramMatrix (designMatrixOfRows X * Φᵀ))⁻¹ * (Φ * covMat * Φᵀ))) μX :=
    (integrable_const _).add hint_tr
  rw [integral_congr_ae hae, integral_add hint_bias hint_rhs,
    integral_add (integrable_const _) hint_tr, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_trace_inv_gramMatrix_projected hCov hSΦ hm_lt]
  ring

private lemma projectedHatMatrix_mulVec_transpose {m n p : ℕ}
    (Φ : Matrix (Fin m) (Fin p) ℝ) {X : Matrix (Fin n) (Fin p) ℝ}
    (hZ : IsUnit (gramMatrix (X * Φᵀ))) (γ : Fin m → ℝ) :
    projectedHatMatrix Φ X *ᵥ (Φᵀ *ᵥ γ) = Φᵀ *ᵥ γ := by
  have hZdet : IsUnit (gramMatrix (X * Φᵀ)).det := (Matrix.isUnit_iff_isUnit_det _).mp hZ
  rw [projectedHatMatrix_def]
  calc
    (Φᵀ * (gramMatrix (X * Φᵀ))⁻¹ * Φ * (Xᵀ * X)) *ᵥ (Φᵀ *ᵥ γ)
        = Φᵀ *ᵥ (((gramMatrix (X * Φᵀ))⁻¹ * (Φ * Xᵀ * X * Φᵀ)) *ᵥ γ) := by
          simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    _ = Φᵀ *ᵥ (((gramMatrix (X * Φᵀ))⁻¹ * gramMatrix (X * Φᵀ)) *ᵥ γ) := by
          simp only [gramMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose,
            Matrix.mul_assoc]
    _ = Φᵀ *ᵥ γ := by rw [Matrix.nonsing_inv_mul _ hZdet, Matrix.one_mulVec]

/-- Zero-bias case (`L1089-1093`): when `β` lies in the row space of `Φ` (`∃ γ, Φᵀ *ᵥ γ = β`),
the unconditional MSPE equals `σ² (1 + m / (n - m - 1))`. -/
theorem integral_predSqError_of_mem_rowSpace {m n p : ℕ} {covMat : Matrix (Fin p) (Fin p) ℝ}
    {Φ : Matrix (Fin m) (Fin p) ℝ} {noiseLaw : Measure ℝ} [IsProbabilityMeasure noiseLaw]
    (hCov : covMat.PosSemidef) (hSΦ : (Φ * covMat * Φᵀ).PosDef)
    (hm_lt : (m : ℝ) + 1 < (n : ℝ)) (hnoise_mem : MemLp id 2 noiseLaw)
    (hnoise_mean : ∫ e, e ∂noiseLaw = 0) {σSq : ℝ}
    (hnoise_var : ∫ e, e ^ 2 ∂noiseLaw = σSq) {β : Fin p → ℝ}
    (hβ : ∃ γ : Fin m → ℝ, Φᵀ *ᵥ γ = β) :
    ∫ ω, predSqError Φ β ω.1 ω.2.1 ω.2.2.1 ω.2.2.2 ∂jointDataMeasure covMat noiseLaw n =
      σSq * (1 + (m : ℝ) / ((n : ℝ) - m - 1)) := by
  rcases hβ with ⟨γ, rfl⟩
  have hm_le : m ≤ n := by exact_mod_cast (by linarith : (m : ℝ) ≤ n)
  rw [integral_predSqError_eq hCov hSΦ hm_lt hnoise_mem hnoise_mean hnoise_var]
  have hae : (fun X : Fin n → EuclideanSpace ℝ (Fin p) ↦
      (Φᵀ *ᵥ γ - projectedHatMatrix Φ (designMatrixOfRows X) *ᵥ (Φᵀ *ᵥ γ)) ⬝ᵥ
        (covMat *ᵥ (Φᵀ *ᵥ γ - projectedHatMatrix Φ (designMatrixOfRows X) *ᵥ (Φᵀ *ᵥ γ)))) =ᵐ[
      gaussianSampleMeasure n covMat] fun _ ↦ 0 := by
    filter_upwards [ae_posDef_gramMatrix_projected hCov hSΦ hm_le] with X hX
    have hZunit : IsUnit (gramMatrix (designMatrixOfRows X * Φᵀ)) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr hX.det_pos.ne'.isUnit
    rw [projectedHatMatrix_mulVec_transpose Φ hZunit γ, sub_self, Matrix.mulVec_zero,
      dotProduct_zero]
  rw [integral_congr_ae hae, integral_zero, zero_add]

/-- Orthogonality of `β - P_Φ β` and `P_Φ β - P_X β` (`L1035-1037`, `rem:ProofTh1`). -/
theorem dotProduct_sub_cwProjMatrix_projectedHatMatrix {m n p : ℕ}
    (Φ : Matrix (Fin m) (Fin p) ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (hΦ : IsUnit (Φ * Φᵀ)) (β : Fin p → ℝ) :
    (β - cwProjMatrix Φ *ᵥ β) ⬝ᵥ (cwProjMatrix Φ *ᵥ β - projectedHatMatrix Φ X *ᵥ β) = 0 := by
  have hΦdet : IsUnit (Φ * Φᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hΦ
  let c : Fin m → ℝ :=
    (Φ * Φᵀ)⁻¹ *ᵥ (Φ *ᵥ β) - (gramMatrix (X * Φᵀ))⁻¹ *ᵥ (Φ *ᵥ ((Xᵀ * X) *ᵥ β))
  have hdiff : cwProjMatrix Φ *ᵥ β - projectedHatMatrix Φ X *ᵥ β = Φᵀ *ᵥ c := by
    simp only [c, cwProjMatrix_def, projectedHatMatrix_def, Matrix.mulVec_sub,
      Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hdiff, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_sub, cwProjMatrix_def]
  have hproj : Φ *ᵥ ((Φᵀ * (Φ * Φᵀ)⁻¹ * Φ) *ᵥ β) = Φ *ᵥ β := by
    calc
      Φ *ᵥ ((Φᵀ * (Φ * Φᵀ)⁻¹ * Φ) *ᵥ β)
          = (((Φ * Φᵀ) * (Φ * Φᵀ)⁻¹) * Φ) *ᵥ β := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = Φ *ᵥ β := by rw [Matrix.mul_nonsing_inv _ hΦdet, Matrix.one_mul]
  rw [hproj, sub_self, zero_dotProduct]

private lemma dotProduct_self_eq_norm_sq_toLp {p : ℕ} (v : Fin p → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
  rw [PiLp.norm_sq_eq_of_L2, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]

private lemma optimization_smallestEigenvalue_pos {p : ℕ} [NeZero p]
    {covMat : Matrix (Fin p) (Fin p) ℝ} (hCov : covMat.PosDef) :
    0 < Optimization.smallestEigenvalue covMat hCov.1 :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hCov.eigenvalues_pos i

private lemma inner_toEuclideanLin_toLp_eq_dotProduct {p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ)
    (v : Fin p → ℝ) :
    inner ℝ (Matrix.toEuclideanLin Q (WithLp.toLp 2 v)) (WithLp.toLp 2 v) = v ⬝ᵥ (Q *ᵥ v) := by
  rw [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.toLpLin_apply]

private lemma smallestEigenvalue_mul_dotProduct_le {p : ℕ} [NeZero p]
    (Q : Matrix (Fin p) (Fin p) ℝ) (hQ : Q.IsHermitian) (v : Fin p → ℝ) :
    Optimization.smallestEigenvalue Q hQ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Q *ᵥ v) := by
  have h := Optimization.smallestEigenvalue_mul_norm_sq_le Q hQ (WithLp.toLp 2 v)
  rwa [dotProduct_self_eq_norm_sq_toLp, inner_toEuclideanLin_toLp_eq_dotProduct] at h

private lemma dotProduct_le_largestEigenvalue_mul_dotProduct {p : ℕ} [NeZero p]
    (Q : Matrix (Fin p) (Fin p) ℝ) (hQ : Q.IsHermitian) (v : Fin p → ℝ) :
    v ⬝ᵥ (Q *ᵥ v) ≤ Optimization.largestEigenvalue Q hQ * (v ⬝ᵥ v) := by
  have h := Optimization.inner_toEuclideanLin_le_largestEigenvalue Q hQ (WithLp.toLp 2 v)
  rwa [dotProduct_self_eq_norm_sq_toLp, inner_toEuclideanLin_toLp_eq_dotProduct] at h

/-- Rayleigh + Pythagorean MSPE lower bound (`L1030-1037`):
`σ² (1 + m / (n - m - 1)) + λ_p ‖β - P_Φ β‖₂² ≤ E[(ỹ - ŷ)²]`. -/
theorem le_integral_predSqError {m n p : ℕ} [NeZero p] {covMat : Matrix (Fin p) (Fin p) ℝ}
    {Φ : Matrix (Fin m) (Fin p) ℝ} {noiseLaw : Measure ℝ} [IsProbabilityMeasure noiseLaw]
    (hCov : covMat.PosDef) (hΦ : (Φ * Φᵀ).PosDef) (hm_lt : (m : ℝ) + 1 < (n : ℝ))
    (hnoise_mem : MemLp id 2 noiseLaw) (hnoise_mean : ∫ e, e ∂noiseLaw = 0) {σSq : ℝ}
    (hnoise_var : ∫ e, e ^ 2 ∂noiseLaw = σSq) (β : Fin p → ℝ) :
    σSq * (1 + (m : ℝ) / ((n : ℝ) - m - 1)) +
        Optimization.smallestEigenvalue covMat hCov.1 *
          ((β - cwProjMatrix Φ *ᵥ β) ⬝ᵥ (β - cwProjMatrix Φ *ᵥ β)) ≤
      ∫ ω, predSqError Φ β ω.1 ω.2.1 ω.2.2.1 ω.2.2.2 ∂jointDataMeasure covMat noiseLaw n := by
  have hSΦ := posDef_mul_covMat_mul_transpose hCov hΦ
  have hΦu : IsUnit (Φ * Φᵀ) := (Matrix.isUnit_iff_isUnit_det _).mpr hΦ.det_pos.ne'.isUnit
  have hpt : ∀ X : Fin n → EuclideanSpace ℝ (Fin p),
      Optimization.smallestEigenvalue covMat hCov.1 *
          ((β - cwProjMatrix Φ *ᵥ β) ⬝ᵥ (β - cwProjMatrix Φ *ᵥ β)) ≤
        (β - projectedHatMatrix Φ (designMatrixOfRows X) *ᵥ β) ⬝ᵥ
          (covMat *ᵥ (β - projectedHatMatrix Φ (designMatrixOfRows X) *ᵥ β)) := by
    intro X
    let a := β - cwProjMatrix Φ *ᵥ β
    let b := cwProjMatrix Φ *ᵥ β - projectedHatMatrix Φ (designMatrixOfRows X) *ᵥ β
    have hsum : β - projectedHatMatrix Φ (designMatrixOfRows X) *ᵥ β = a + b := by
      simp only [a, b]; abel
    have horth : a ⬝ᵥ b = 0 :=
      dotProduct_sub_cwProjMatrix_projectedHatMatrix Φ (designMatrixOfRows X) hΦu β
    have hnorm : a ⬝ᵥ a ≤ (a + b) ⬝ᵥ (a + b) := by
      rw [dotProduct_add, add_dotProduct, add_dotProduct, horth, dotProduct_comm b a, horth,
        add_zero, zero_add]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (b i))
    exact (mul_le_mul_of_nonneg_left hnorm (optimization_smallestEigenvalue_pos hCov).le).trans
      (by simpa only [← hsum] using smallestEigenvalue_mul_dotProduct_le covMat hCov.1 (a + b))
  have hint_bias := integrable_projectedHatMatrix_bias hCov.posSemidef hSΦ hm_lt β (Φ := Φ)
  have hint_c : Integrable (fun _ : Fin n → EuclideanSpace ℝ (Fin p) ↦
      Optimization.smallestEigenvalue covMat hCov.1 *
        ((β - cwProjMatrix Φ *ᵥ β) ⬝ᵥ (β - cwProjMatrix Φ *ᵥ β)))
      (gaussianSampleMeasure n covMat) := integrable_const _
  have hint_le : Optimization.smallestEigenvalue covMat hCov.1 *
      ((β - cwProjMatrix Φ *ᵥ β) ⬝ᵥ (β - cwProjMatrix Φ *ᵥ β)) ≤
      ∫ X, (β - projectedHatMatrix Φ (designMatrixOfRows X) *ᵥ β) ⬝ᵥ
        (covMat *ᵥ (β - projectedHatMatrix Φ (designMatrixOfRows X) *ᵥ β))
        ∂gaussianSampleMeasure n covMat := by
    simpa [integral_const, probReal_univ] using integral_mono hint_c hint_bias hpt
  rw [integral_predSqError_eq hCov.posSemidef hSΦ hm_lt hnoise_mem hnoise_mean hnoise_var]
  linarith

private lemma largestEigenvalue_nonneg {p : ℕ} [NeZero p] {covMat : Matrix (Fin p) (Fin p) ℝ}
    (hCov : covMat.PosSemidef) : 0 ≤ Optimization.largestEigenvalue covMat hCov.isHermitian := by
  let i₀ : Fin p := ⟨0, NeZero.pos p⟩
  let e : Fin p → ℝ := Pi.single i₀ 1
  have hee : e ⬝ᵥ e = 1 := by
    rw [dotProduct, Finset.sum_eq_single i₀]
    · simp [e]
    · intro j _ hj; simp [e, hj]
    · intro h; exact (h (Finset.mem_univ i₀)).elim
  have h1 := hCov.dotProduct_mulVec_nonneg e
  have h2 := dotProduct_le_largestEigenvalue_mul_dotProduct covMat hCov.isHermitian e
  simp only [star_trivial] at h1
  rw [hee, mul_one] at h2
  exact h1.trans h2

/-- Pointwise spectral-norm upper bound (`rem:ProofTh1`, `L1106`):
`(β - P_X β)ᵀ Σ (β - P_X β) ≤ λ_1 ‖β - P_Φ β‖₂² (1 + ‖P_X‖²)`. -/
theorem projectedHatMatrix_bias_le_largestEigenvalue {m n p : ℕ} [NeZero p]
    {covMat : Matrix (Fin p) (Fin p) ℝ} (hCov : covMat.PosSemidef)
    {Φ : Matrix (Fin m) (Fin p) ℝ} (hΦ : IsUnit (Φ * Φᵀ)) {X : Matrix (Fin n) (Fin p) ℝ}
    (hZ : IsUnit (gramMatrix (X * Φᵀ))) (β : Fin p → ℝ) :
    (β - projectedHatMatrix Φ X *ᵥ β) ⬝ᵥ (covMat *ᵥ (β - projectedHatMatrix Φ X *ᵥ β)) ≤
      Optimization.largestEigenvalue covMat hCov.isHermitian *
        ((β - cwProjMatrix Φ *ᵥ β) ⬝ᵥ (β - cwProjMatrix Φ *ᵥ β)) *
        (1 + ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ))
          (projectedHatMatrix Φ X)‖ ^ 2) := by
  let a := β - cwProjMatrix Φ *ᵥ β
  let b := cwProjMatrix Φ *ᵥ β - projectedHatMatrix Φ X *ᵥ β
  have hsum : β - projectedHatMatrix Φ X *ᵥ β = a + b := by simp only [a, b]; abel
  have horth : a ⬝ᵥ b = 0 := dotProduct_sub_cwProjMatrix_projectedHatMatrix Φ X hΦ β
  have hPb : b = -(projectedHatMatrix Φ X *ᵥ a) := by
    have hfix : projectedHatMatrix Φ X *ᵥ (cwProjMatrix Φ *ᵥ β) = cwProjMatrix Φ *ᵥ β := by
      rw [cwProjMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact projectedHatMatrix_mulVec_transpose Φ hZ ((Φ * Φᵀ)⁻¹ *ᵥ (Φ *ᵥ β))
    calc
      b = projectedHatMatrix Φ X *ᵥ (cwProjMatrix Φ *ᵥ β) - projectedHatMatrix Φ X *ᵥ β := by
            rw [hfix]
      _ = -(projectedHatMatrix Φ X *ᵥ (β - cwProjMatrix Φ *ᵥ β)) := by
            rw [Matrix.mulVec_sub]; abel
  let Pclm := (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)) (projectedHatMatrix Φ X)
  have hb_le : b ⬝ᵥ b ≤ ‖Pclm‖ ^ 2 * (a ⬝ᵥ a) := by
    have hop := Pclm.le_opNorm (WithLp.toLp 2 a)
    have hPa : WithLp.toLp 2 (projectedHatMatrix Φ X *ᵥ a) = Pclm (WithLp.toLp 2 a) :=
      (Matrix.toEuclideanCLM_toLp (projectedHatMatrix Φ X) a).symm
    have hb_norm : b ⬝ᵥ b = ‖Pclm (WithLp.toLp 2 a)‖ ^ 2 := by
      rw [hPb, dotProduct_neg, neg_dotProduct, neg_neg, ← dotProduct_self_eq_norm_sq_toLp, hPa]
    rw [hb_norm, ← dotProduct_self_eq_norm_sq_toLp, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hop 2
  have hnorm_le : (a + b) ⬝ᵥ (a + b) ≤ (a ⬝ᵥ a) * (1 + ‖Pclm‖ ^ 2) := by
    rw [dotProduct_add, add_dotProduct, add_dotProduct, horth, dotProduct_comm b a, horth,
      add_zero, zero_add]
    linarith
  have hray := dotProduct_le_largestEigenvalue_mul_dotProduct covMat hCov.isHermitian (a + b)
  rw [← hsum] at hray
  exact hray.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa only [← hsum] using hnorm_le)
      (largestEigenvalue_nonneg hCov))

private lemma opNorm_toEuclideanCLM_sq_le_sum_col_dotProduct {p : ℕ}
    (A : Matrix (Fin p) (Fin p) ℝ) :
    ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)) A‖ ^ 2 ≤
      ∑ j : Fin p, (A *ᵥ Pi.single j 1) ⬝ᵥ (A *ᵥ Pi.single j 1) := by
  let S : ℝ := ∑ i : Fin p, ∑ j : Fin p, A i j ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hop : ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)) A‖ ≤ Real.sqrt S := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg S) fun x ↦ ?_
    have hsq : ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)) A x‖ ^ 2 ≤
        (Real.sqrt S * ‖x‖) ^ 2 := by
      have hx_eq : ‖x‖ ^ 2 = ∑ j : Fin p, x.ofLp j ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
      have hy_eq : ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)) A x‖ ^ 2 =
          ∑ i : Fin p, (A *ᵥ x.ofLp) i ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hcoe : ((Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)) A x) i = (A *ᵥ x.ofLp) i :=
          congrArg (fun z : EuclideanSpace ℝ (Fin p) ↦ z i) (Matrix.toEuclideanCLM_toLp A x.ofLp)
        rw [Real.norm_eq_abs, sq_abs, hcoe]
      rw [hy_eq, mul_pow, Real.sq_sqrt hS_nn, hx_eq, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simpa [Matrix.mulVec, dotProduct] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ x.ofLp j)
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg S) (norm_nonneg x))).mp hsq
  have hle_S : ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)) A‖ ^ 2 ≤ S := by
    calc ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)) A‖ ^ 2
        ≤ Real.sqrt S ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hop 2
      _ = S := Real.sq_sqrt hS_nn
  refine hle_S.trans_eq ?_
  rw [show S = ∑ j : Fin p, ∑ i : Fin p, A i j ^ 2 from Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcol : (A *ᵥ Pi.single j 1) i = A i j := by
    rw [Matrix.mulVec, dotProduct]
    simp [Pi.single_apply]
  rw [hcol, sq]

private lemma measurable_toEuclideanCLM_norm_sq {p : ℕ} :
    Measurable fun A : Matrix (Fin p) (Fin p) ℝ ↦
      ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)) A‖ ^ 2 := by
  let L : Matrix (Fin p) (Fin p) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) :=
    { toFun := Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)
      map_add' := fun A B ↦ map_add _ A B
      map_smul' := fun c A ↦ map_smul _ c A }
  exact ((continuous_norm.pow 2).comp L.continuous_of_finiteDimensional).measurable

/-- Unconditional integrability of `‖P_X‖²` under `gaussianSampleMeasure n covMat`
whenever `covMat.PosDef`, `(Φ * Φᵀ).PosDef`, and `m + 1 < n`. -/
theorem integrable_opNorm_sq_projectedHatMatrix {m n p : ℕ} [NeZero p]
    {covMat : Matrix (Fin p) (Fin p) ℝ} {Φ : Matrix (Fin m) (Fin p) ℝ}
    (hCov : covMat.PosDef) (hΦ : (Φ * Φᵀ).PosDef) (hm_lt : (m : ℝ) + 1 < (n : ℝ)) :
    Integrable (fun X ↦ ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ))
      (projectedHatMatrix Φ (designMatrixOfRows X))‖ ^ 2) (gaussianSampleMeasure n covMat) := by
  let μ := gaussianSampleMeasure n covMat
  have hSΦ := posDef_mul_covMat_mul_transpose hCov hΦ
  let lamP := Optimization.smallestEigenvalue covMat hCov.1
  have hlamP : 0 < lamP := optimization_smallestEigenvalue_pos hCov
  let bound : (Fin n → EuclideanSpace ℝ (Fin p)) → ℝ := fun X ↦
    2 * (p : ℝ) + 2 * lamP⁻¹ * ∑ j : Fin p,
      (Pi.single j 1 - projectedHatMatrix Φ (designMatrixOfRows X) *ᵥ Pi.single j 1) ⬝ᵥ
        (covMat *ᵥ (Pi.single j 1 - projectedHatMatrix Φ (designMatrixOfRows X) *ᵥ Pi.single j 1))
  have hbound_int : Integrable bound μ :=
    (integrable_const (2 * (p : ℝ))).add
      ((integrable_finsetSum Finset.univ fun j _ ↦
        integrable_projectedHatMatrix_bias hCov.posSemidef hSΦ hm_lt (Pi.single j 1)).const_mul
        (2 * lamP⁻¹))
  have hmeas : AEStronglyMeasurable (fun X ↦ ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ))
      (projectedHatMatrix Φ (designMatrixOfRows X))‖ ^ 2) μ :=
    (measurable_toEuclideanCLM_norm_sq.comp
      (measurable_projectedHatMatrix_design Φ)).aestronglyMeasurable
  refine hbound_int.mono' hmeas (Filter.Eventually.of_forall fun X ↦ ?_)
  let P_X := projectedHatMatrix Φ (designMatrixOfRows X)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hcol_le : ∀ j : Fin p,
      (P_X *ᵥ Pi.single j 1) ⬝ᵥ (P_X *ᵥ Pi.single j 1) ≤
        2 * 1 + 2 * lamP⁻¹ *
          ((Pi.single j 1 - P_X *ᵥ Pi.single j 1) ⬝ᵥ
            (covMat *ᵥ (Pi.single j 1 - P_X *ᵥ Pi.single j 1))) := fun j ↦ by
    let e : Fin p → ℝ := Pi.single j 1
    let v : Fin p → ℝ := P_X *ᵥ e
    have hee : e ⬝ᵥ e = 1 := by
      rw [dotProduct, Finset.sum_eq_single j]
      · simp [e]
      · intro i _ hi; simp [e, hi]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    have hv_le : v ⬝ᵥ v ≤ 2 * (e ⬝ᵥ e) + 2 * ((e - v) ⬝ᵥ (e - v)) := by
      rw [dotProduct, dotProduct, dotProduct, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [Pi.sub_apply]
      nlinarith [sq_nonneg (2 * e i - v i)]
    have hray := smallestEigenvalue_mul_dotProduct_le covMat hCov.1 (e - v)
    have hdiff_le : (e - v) ⬝ᵥ (e - v) ≤ lamP⁻¹ * ((e - v) ⬝ᵥ (covMat *ᵥ (e - v))) := by
      calc (e - v) ⬝ᵥ (e - v)
          = lamP⁻¹ * (lamP * ((e - v) ⬝ᵥ (e - v))) := by field_simp [hlamP.ne']
        _ ≤ lamP⁻¹ * ((e - v) ⬝ᵥ (covMat *ᵥ (e - v))) :=
            mul_le_mul_of_nonneg_left hray (inv_nonneg.mpr hlamP.le)
    rw [hee] at hv_le
    have h2 : 2 * ((e - v) ⬝ᵥ (e - v)) ≤ 2 * (lamP⁻¹ * ((e - v) ⬝ᵥ (covMat *ᵥ (e - v)))) :=
      mul_le_mul_of_nonneg_left hdiff_le zero_le_two
    dsimp only [e, v] at hv_le h2
    linarith
  calc ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)) P_X‖ ^ 2
      ≤ ∑ j : Fin p, (P_X *ᵥ Pi.single j 1) ⬝ᵥ (P_X *ᵥ Pi.single j 1) :=
        opNorm_toEuclideanCLM_sq_le_sum_col_dotProduct P_X
    _ ≤ ∑ j : Fin p, (2 * 1 + 2 * lamP⁻¹ *
          ((Pi.single j 1 - P_X *ᵥ Pi.single j 1) ⬝ᵥ
            (covMat *ᵥ (Pi.single j 1 - P_X *ᵥ Pi.single j 1)))) :=
        Finset.sum_le_sum fun j _ ↦ hcol_le j
    _ = bound X := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]
        dsimp only [bound, P_X]
        ring

/-- Expected spectral-norm upper bound (`rem:ProofTh1`, `L1106`):
`E[(β - P_X β)ᵀ Σ (β - P_X β)] ≤ λ_1 E[‖β - P_Φ β‖₂² (1 + ‖P_X‖²)]`. -/
theorem integral_projectedHatMatrix_bias_le {m n p : ℕ} [NeZero p]
    {covMat : Matrix (Fin p) (Fin p) ℝ} {Φ : Matrix (Fin m) (Fin p) ℝ}
    (hCov : covMat.PosDef) (hΦ : (Φ * Φᵀ).PosDef) (hm_lt : (m : ℝ) + 1 < (n : ℝ))
    (β : Fin p → ℝ) :
    ∫ X, (β - projectedHatMatrix Φ (designMatrixOfRows X) *ᵥ β) ⬝ᵥ
        (covMat *ᵥ (β - projectedHatMatrix Φ (designMatrixOfRows X) *ᵥ β))
        ∂gaussianSampleMeasure n covMat ≤
      Optimization.largestEigenvalue covMat hCov.1 *
        ∫ X, ((β - cwProjMatrix Φ *ᵥ β) ⬝ᵥ (β - cwProjMatrix Φ *ᵥ β)) *
          (1 + ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ))
            (projectedHatMatrix Φ (designMatrixOfRows X))‖ ^ 2)
          ∂gaussianSampleMeasure n covMat := by
  have hm_le : m ≤ n := by exact_mod_cast (by linarith : (m : ℝ) ≤ n)
  have hSΦ := posDef_mul_covMat_mul_transpose hCov hΦ
  have hΦu : IsUnit (Φ * Φᵀ) := (Matrix.isUnit_iff_isUnit_det _).mpr hΦ.det_pos.ne'.isUnit
  have hnorm_int := integrable_opNorm_sq_projectedHatMatrix hCov hΦ hm_lt
  have hint_lhs := integrable_projectedHatMatrix_bias hCov.posSemidef hSΦ hm_lt β (Φ := Φ)
  have hint_rhs : Integrable (fun X : Fin n → EuclideanSpace ℝ (Fin p) ↦
      Optimization.largestEigenvalue covMat hCov.1 *
        ((β - cwProjMatrix Φ *ᵥ β) ⬝ᵥ (β - cwProjMatrix Φ *ᵥ β)) *
        (1 + ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ))
          (projectedHatMatrix Φ (designMatrixOfRows X))‖ ^ 2))
      (gaussianSampleMeasure n covMat) :=
    ((integrable_const 1).add hnorm_int).const_mul _
  have hae : ∀ᵐ X ∂gaussianSampleMeasure n covMat,
      (β - projectedHatMatrix Φ (designMatrixOfRows X) *ᵥ β) ⬝ᵥ
          (covMat *ᵥ (β - projectedHatMatrix Φ (designMatrixOfRows X) *ᵥ β)) ≤
        Optimization.largestEigenvalue covMat hCov.1 *
          ((β - cwProjMatrix Φ *ᵥ β) ⬝ᵥ (β - cwProjMatrix Φ *ᵥ β)) *
          (1 + ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ))
            (projectedHatMatrix Φ (designMatrixOfRows X))‖ ^ 2) := by
    filter_upwards [ae_posDef_gramMatrix_projected hCov.posSemidef hSΦ hm_le] with X hX
    have hZunit : IsUnit (gramMatrix (designMatrixOfRows X * Φᵀ)) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr hX.det_pos.ne'.isUnit
    exact projectedHatMatrix_bias_le_largestEigenvalue hCov.posSemidef hΦu hZunit β
  have hmono := integral_mono_ae hint_lhs hint_rhs hae
  simpa only [← integral_const_mul, mul_assoc] using hmono

end SchurAndMSPE

end Papers.arxiv_2312_00130
