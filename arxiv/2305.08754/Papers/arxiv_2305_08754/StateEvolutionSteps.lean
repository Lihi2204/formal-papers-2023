module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dang Qua Nguyen, Taejoon Kim, "On the Stability of Approximate Message Passing with Independent
Measurement Ensembles", arXiv:2305.08754 (v4), https://arxiv.org/abs/2305.08754. Original paper
copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2305_08754/README.md. -/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2305_08754.AMPAlgorithm
public import Papers.arxiv_2305_08754.ControlledFunctions
public import Papers.arxiv_2305_08754.EmpiricalStatistics
public import Papers.arxiv_2305_08754.GaussianControlled
public import Papers.arxiv_2305_08754.MeasurementMatrix
public import Papers.arxiv_2305_08754.SubspaceConditioning

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Topology.Instances.Matrix
import Papers.arxiv_2305_08754.BilinearForms
import Papers.arxiv_2305_08754.TriangularArraySLLN
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# State Evolution Induction Steps, Matrix Inversion, Onsager Cancellation, and Stability

This module formalizes the core analytical and linear-algebraic steps for the inductive state
evolution proof of Theorem 1 (Steps 1–4) in Dang Qua Nguyen and Taejoon Kim, *"On the Stability
of Approximate Message Passing with Independent Measurement Ensembles"* (`arXiv:2305.08754v4`),
proved under standard Lean axioms.

## Main declarations

* `extendStepMatrix`, `blockDiagOne`, `extendCovMatrix`, `posSemidef_extendCovMatrix`,
  `multivariateGaussian_fin_one_eq_map_gaussianReal`,
  `integral_tildePhi_multivariateGaussian_prod`: block covariance extension, positive
  semidefiniteness preservation, and partial-expectation recursion for multivariate Gaussians.
* `ae_tendsto_inv_mul_sum_tildeVec_sub_tildePhi_zero`,
  `ae_tendsto_inv_mul_sum_tildeVec_eq_integral`, `ae_tendsto_forall_tildeVec_eq_integral`,
  `ae_tendsto_inv_mul_sum_pair_eq_integral`, `ae_tendsto_forall_pair_eq_integral`:
  conditional-Gaussian SLLN for continuous controlled functions and countable families.
* `eventually_isUnit_det_of_tendsto`, `tendsto_matrix_inv_of_isUnit_det`,
  `tendsto_projCoeffs_of_tendsto_gramMatrix`, `colProj_mul_right_unit`,
  `tendsto_vecSecondMoment_colProj_mulVec_zero`,
  `ae_tendsto_vecSecondMoment_colProj_mulVec_zero`,
  `ae_tendsto_vecSecondMoment_colProj_transpose_mulVec_zero`: Gram matrix inversion, orthogonal
  basis alignment, and deterministic / almost sure `colProj` vanishing.
* `tendsto_onsagerB_coeff_zero`, `tendsto_onsagerH_coeff_zero`, `stein_gaussian_cov_onsager`,
  `tendsto_avg_pseudoLipschitz_two_sub_zero`, `exists_vanishing_perturbation_controlled_diverge`:
  exact Onsager cancellation limits, multivariate Gaussian Stein covariance cancellation, order-2
  pseudo-Lipschitz perturbation stability, and the controlled-function divergence counterexample.

## Source correspondence

* Section IV (`Proof2Steps.tex` lines 40–97, 111–133, 158–212) and Appendix H (`Appendix.tex`
  lines 98–130, 224–319, 331–342, 416–504) ↔ Parts A–D.
* Appendix F, Proposition 7 (`Appendix.tex` lines 62–70) ↔
  `colProj_mul_right_unit`, `tendsto_vecSecondMoment_colProj_mulVec_zero`,
  `ae_tendsto_vecSecondMoment_colProj_mulVec_zero`,
  `ae_tendsto_vecSecondMoment_colProj_transpose_mulVec_zero`.
* Section III.C, Remark 3 (`MainResult.tex` lines 248–250) ↔
  `tendsto_avg_pseudoLipschitz_two_sub_zero`, `exists_vanishing_perturbation_controlled_diverge`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2305_08754

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix NNReal Topology

/-! ### Part A: `extendCovMatrix`, `PosSemidef`, and Partial-Expectation Recursion -/

@[expose] public section

/-- Lower-triangular extension matrix mapping `Fin.snoc y z` to
`Fin.snoc y (∑ j, β j * y j + γ * z)`. -/
def extendStepMatrix {t : ℕ} (β : Fin t → ℝ) (γ : ℝ) :
    Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.lastCases (Fin.lastCases γ (fun k ↦ β k) j)
    (fun i₀ ↦ Fin.lastCases 0 (fun j₀ ↦ if i₀ = j₀ then 1 else 0) j) i

/-- Defining formula for `extendStepMatrix`. -/
theorem extendStepMatrix_def {t : ℕ} (β : Fin t → ℝ) (γ : ℝ) :
    extendStepMatrix β γ = Matrix.of fun i j ↦ Fin.lastCases (Fin.lastCases γ (fun k ↦ β k) j)
      (fun i₀ ↦ Fin.lastCases 0 (fun j₀ ↦ if i₀ = j₀ then 1 else 0) j) i := rfl

/-- Top-left block entries of `extendStepMatrix`. -/
@[simp, grind =] theorem extendStepMatrix_castSucc_castSucc {t : ℕ} (β : Fin t → ℝ) (γ : ℝ)
    (i j : Fin t) : extendStepMatrix β γ i.castSucc j.castSucc = if i = j then 1 else 0 := by
  simp [extendStepMatrix]

/-- Top-right column entries of `extendStepMatrix`. -/
@[simp, grind =] theorem extendStepMatrix_castSucc_last {t : ℕ} (β : Fin t → ℝ) (γ : ℝ)
    (i : Fin t) : extendStepMatrix β γ i.castSucc (Fin.last t) = 0 := by
  simp [extendStepMatrix]

/-- Bottom-left row entries of `extendStepMatrix`. -/
@[simp, grind =] theorem extendStepMatrix_last_castSucc {t : ℕ} (β : Fin t → ℝ) (γ : ℝ)
    (j : Fin t) : extendStepMatrix β γ (Fin.last t) j.castSucc = β j := by
  simp [extendStepMatrix]

/-- Bottom-right entry of `extendStepMatrix`. -/
@[simp, grind =] theorem extendStepMatrix_last_last {t : ℕ} (β : Fin t → ℝ) (γ : ℝ) :
    extendStepMatrix β γ (Fin.last t) (Fin.last t) = γ := by simp [extendStepMatrix]

/-- Block-diagonal covariance matrix `blockDiag(S, 1)` on `Fin (t + 1) × Fin (t + 1)`. -/
def blockDiagOne {t : ℕ} (S : Matrix (Fin t) (Fin t) ℝ) :
    Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.lastCases (Fin.lastCases (1 : ℝ) (fun _ ↦ 0) j)
    (fun i₀ ↦ Fin.lastCases 0 (fun j₀ ↦ S i₀ j₀) j) i

/-- Defining formula for `blockDiagOne`. -/
theorem blockDiagOne_def {t : ℕ} (S : Matrix (Fin t) (Fin t) ℝ) :
    blockDiagOne S = Matrix.of fun i j ↦ Fin.lastCases (Fin.lastCases (1 : ℝ) (fun _ ↦ 0) j)
      (fun i₀ ↦ Fin.lastCases 0 (fun j₀ ↦ S i₀ j₀) j) i := rfl

/-- Top-left block of `blockDiagOne S`. -/
@[simp, grind =] theorem blockDiagOne_castSucc_castSucc {t : ℕ} (S : Matrix (Fin t) (Fin t) ℝ)
    (i j : Fin t) : blockDiagOne S i.castSucc j.castSucc = S i j := by simp [blockDiagOne]

/-- Top-right column of `blockDiagOne S`. -/
@[simp, grind =] theorem blockDiagOne_castSucc_last {t : ℕ} (S : Matrix (Fin t) (Fin t) ℝ)
    (i : Fin t) : blockDiagOne S i.castSucc (Fin.last t) = 0 := by simp [blockDiagOne]

/-- Bottom-left row of `blockDiagOne S`. -/
@[simp, grind =] theorem blockDiagOne_last_castSucc {t : ℕ} (S : Matrix (Fin t) (Fin t) ℝ)
    (j : Fin t) : blockDiagOne S (Fin.last t) j.castSucc = 0 := by simp [blockDiagOne]

/-- Bottom-right entry of `blockDiagOne S`. -/
@[simp, grind =] theorem blockDiagOne_last_last {t : ℕ} (S : Matrix (Fin t) (Fin t) ℝ) :
    blockDiagOne S (Fin.last t) (Fin.last t) = 1 := by simp [blockDiagOne]

/-- Extended covariance matrix appending `∑ j, β j * y j + γ * z` to a `Fin t` Gaussian. -/
def extendCovMatrix {t : ℕ} (S : Matrix (Fin t) (Fin t) ℝ) (β : Fin t → ℝ) (γ : ℝ) :
    Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.lastCases
      (Fin.lastCases ((β ⬝ᵥ S.mulVec β) + γ ^ 2) (fun j₀ ↦ ∑ k : Fin t, β k * S k j₀) j)
      (fun i₀ ↦ Fin.lastCases (∑ k : Fin t, S i₀ k * β k) (fun j₀ ↦ S i₀ j₀) j) i

/-- Defining formula for `extendCovMatrix`. -/
theorem extendCovMatrix_def {t : ℕ} (S : Matrix (Fin t) (Fin t) ℝ) (β : Fin t → ℝ) (γ : ℝ) :
    extendCovMatrix S β γ = Matrix.of fun i j ↦
      Fin.lastCases
        (Fin.lastCases ((β ⬝ᵥ S.mulVec β) + γ ^ 2) (fun j₀ ↦ ∑ k : Fin t, β k * S k j₀) j)
        (fun i₀ ↦ Fin.lastCases (∑ k : Fin t, S i₀ k * β k) (fun j₀ ↦ S i₀ j₀) j) i := rfl

/-- Top-left block of `extendCovMatrix`. -/
@[simp, grind =] theorem extendCovMatrix_castSucc_castSucc {t : ℕ} (S : Matrix (Fin t) (Fin t) ℝ)
    (β : Fin t → ℝ) (γ : ℝ) (i j : Fin t) :
    extendCovMatrix S β γ i.castSucc j.castSucc = S i j := by simp [extendCovMatrix]

/-- Top-right column of `extendCovMatrix`. -/
@[simp, grind =] theorem extendCovMatrix_castSucc_last {t : ℕ} (S : Matrix (Fin t) (Fin t) ℝ)
    (β : Fin t → ℝ) (γ : ℝ) (i : Fin t) :
    extendCovMatrix S β γ i.castSucc (Fin.last t) = ∑ k : Fin t, S i k * β k := by
  simp [extendCovMatrix]

/-- Bottom-left row of `extendCovMatrix`. -/
@[simp, grind =] theorem extendCovMatrix_last_castSucc {t : ℕ} (S : Matrix (Fin t) (Fin t) ℝ)
    (β : Fin t → ℝ) (γ : ℝ) (j : Fin t) :
    extendCovMatrix S β γ (Fin.last t) j.castSucc = ∑ k : Fin t, β k * S k j := by
  simp [extendCovMatrix]

/-- Bottom-right entry of `extendCovMatrix`. -/
@[simp, grind =] theorem extendCovMatrix_last_last {t : ℕ} (S : Matrix (Fin t) (Fin t) ℝ)
    (β : Fin t → ℝ) (γ : ℝ) :
    extendCovMatrix S β γ (Fin.last t) (Fin.last t) = (β ⬝ᵥ S.mulVec β) + γ ^ 2 := by
  simp [extendCovMatrix]

end

public section

/-- Action of `extendStepMatrix β γ` on `Fin.snoc y z`. -/
theorem extendStepMatrix_mulVec_snoc {t : ℕ} (β : Fin t → ℝ) (γ : ℝ) (y : Fin t → ℝ) (z : ℝ) :
    (extendStepMatrix β γ).mulVec (Fin.snoc y z) =
      Fin.snoc y ((∑ j : Fin t, β j * y j) + γ * z) := by
  ext i
  induction i using Fin.lastCases <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]

/-- `blockDiagOne S` is positive semidefinite whenever `S` is positive semidefinite. -/
theorem posSemidef_blockDiagOne {t : ℕ} {S : Matrix (Fin t) (Fin t) ℝ} (hS : S.PosSemidef) :
    (blockDiagOne S).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hS.isHermitian _) _
  · let x₀ : Fin t → ℝ := fun i ↦ x i.castSucc
    have hq : star x ⬝ᵥ (blockDiagOne S).mulVec x =
        star x₀ ⬝ᵥ S.mulVec x₀ + (x (Fin.last t)) ^ 2 := by
      simp only [dotProduct, star_trivial, Matrix.mulVec, Fin.sum_univ_castSucc,
        blockDiagOne_castSucc_castSucc, blockDiagOne_castSucc_last, blockDiagOne_last_castSucc,
        blockDiagOne_last_last, add_zero, zero_mul, Finset.sum_const_zero, zero_add, one_mul,
        ← sq, x₀]
    rw [hq]; exact add_nonneg (hS.dotProduct_mulVec_nonneg x₀) (sq_nonneg _)

/-- Matrix factorization `extendCovMatrix S β γ = L * blockDiagOne S * Lᵀ` with
`L = extendStepMatrix β γ`. -/
theorem extendCovMatrix_eq_mul_blockDiag {t : ℕ} (S : Matrix (Fin t) (Fin t) ℝ)
    (β : Fin t → ℝ) (γ : ℝ) :
    extendCovMatrix S β γ =
      extendStepMatrix β γ * blockDiagOne S * (extendStepMatrix β γ)ᵀ := by
  ext i j
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [Fin.sum_univ_castSucc, Matrix.mul_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, sq]

/-- Preservation of positive semidefiniteness under `extendCovMatrix`. -/
theorem posSemidef_extendCovMatrix {t : ℕ} {S : Matrix (Fin t) (Fin t) ℝ} (hS : S.PosSemidef)
    (β : Fin t → ℝ) (γ : ℝ) : (extendCovMatrix S β γ).PosSemidef := by
  rw [extendCovMatrix_eq_mul_blockDiag]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_blockDiagOne hS).mul_mul_conjTranspose_same (extendStepMatrix β γ)

/-- Base case identification of a 1D `gaussianReal 0 v` embedded in `EuclideanSpace ℝ (Fin 1)`
with `multivariateGaussian 0`. -/
theorem multivariateGaussian_fin_one_eq_map_gaussianReal (v : ℝ≥0) :
    (gaussianReal 0 v).map (fun z : ℝ ↦ WithLp.toLp 2 (![z] : Fin 1 → ℝ)) =
      multivariateGaussian 0 (Matrix.of fun _ _ : Fin 1 ↦ (v : ℝ)) := by
  let S₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (v : ℝ)
  have hS₁ : S₁.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (by ext i j; fin_cases i; fin_cases j; simp [S₁]) fun x ↦ ?_
    rw [show star x ⬝ᵥ S₁.mulVec x = (v : ℝ) * (x 0) ^ 2 by
      simp [S₁, dotProduct, Matrix.mulVec]; ring]
    exact mul_nonneg v.2 (sq_nonneg _)
  have hf : Measurable (fun z : ℝ ↦ WithLp.toLp 2 (![z] : Fin 1 → ℝ)) :=
    (PiLp.continuous_toLp 2 _).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ by fin_cases i; exact measurable_id)
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  rw [charFun_apply, integral_map hf.aemeasurable (by fun_prop)]
  have hchar :
      (∫ z : ℝ, Complex.exp (↑(inner ℝ (WithLp.toLp 2 (![z] : Fin 1 → ℝ)) u) * Complex.I)
        ∂(gaussianReal 0 v)) = charFun (gaussianReal 0 v) (u 0) := by
    rw [charFun_apply_real]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  rw [hchar, charFun_gaussianReal, charFun_multivariateGaussian hS₁ u]
  simp [S₁, dotProduct, Matrix.mulVec]; congr 1; ring

private lemma continuous_snoc_ofLp {t : ℕ} :
    Continuous (fun q : EuclideanSpace ℝ (Fin t) × ℝ ↦
      (Fin.snoc (α := fun _ ↦ ℝ) (WithLp.ofLp q.1) q.2)) :=
  continuous_pi fun i ↦ by
    induction i using Fin.lastCases with
    | last => simpa using continuous_snd
    | cast j => simp only [Fin.snoc_castSucc]; fun_prop

/-- Product of `multivariateGaussian 0 S` with `gaussianReal 0 1` pushes forward along `Fin.snoc`
to `multivariateGaussian 0 (blockDiagOne S)`. -/
theorem map_snoc_multivariateGaussian_prod {t : ℕ} {S : Matrix (Fin t) (Fin t) ℝ}
    (hS : S.PosSemidef) :
    ((multivariateGaussian 0 S).prod (gaussianReal 0 1)).map
        (fun q : EuclideanSpace ℝ (Fin t) × ℝ ↦
          WithLp.toLp 2 (Fin.snoc (WithLp.ofLp q.1) q.2)) =
      multivariateGaussian 0 (blockDiagOne S) := by
  let f : EuclideanSpace ℝ (Fin t) × ℝ → EuclideanSpace ℝ (Fin (t + 1)) :=
    fun q ↦ WithLp.toLp 2 (Fin.snoc (WithLp.ofLp q.1) q.2)
  have hf_cont : Continuous f := (PiLp.continuous_toLp 2 _).comp continuous_snoc_ofLp
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  rw [charFun_apply, integral_map hf_cont.measurable.aemeasurable (by fun_prop)]
  let u₀ : EuclideanSpace ℝ (Fin t) := WithLp.toLp 2 (fun j : Fin t ↦ u j.castSucc)
  let u₁ : ℝ := u (Fin.last t)
  have hinner (q : EuclideanSpace ℝ (Fin t) × ℝ) :
      inner ℝ (f q) u = inner ℝ q.1 u₀ + u₁ * q.2 := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_castSucc, f, u₀, u₁, Fin.snoc_castSucc, Fin.snoc_last]
  have hsplit : (fun q : EuclideanSpace ℝ (Fin t) × ℝ ↦
        Complex.exp ((inner ℝ (f q) u : ℂ) * Complex.I)) =
      fun q ↦ Complex.exp ((inner ℝ q.1 u₀ : ℂ) * Complex.I) *
        Complex.exp ((u₁ * q.2 : ℂ) * Complex.I) := by
    ext q; simp only [hinner q, Complex.ofReal_add, Complex.ofReal_mul, add_mul, Complex.exp_add]
  have hc₁ : ∫ x, Complex.exp ((inner ℝ x u₀ : ℂ) * Complex.I) ∂multivariateGaussian 0 S =
      charFun (multivariateGaussian 0 S) u₀ := by rw [charFun_apply]
  have hc₂ : ∫ z : ℝ, Complex.exp ((u₁ * z : ℂ) * Complex.I) ∂gaussianReal 0 1 =
      charFun (gaussianReal 0 1) u₁ := by rw [charFun_apply_real]
  rw [hsplit, integral_prod_mul (fun x ↦ Complex.exp ((inner ℝ x u₀ : ℂ) * Complex.I))
      (fun z : ℝ ↦ Complex.exp ((u₁ * z : ℂ) * Complex.I)),
    hc₁, hc₂, charFun_multivariateGaussian hS u₀, charFun_gaussianReal,
    charFun_multivariateGaussian (posSemidef_blockDiagOne hS) u]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, mul_zero,
    NNReal.coe_one, ← Complex.exp_add]
  congr 1
  have hquad : u.ofLp ⬝ᵥ (blockDiagOne S).mulVec u.ofLp =
      u₀.ofLp ⬝ᵥ S.mulVec u₀.ofLp + u₁ ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_castSucc,
      blockDiagOne_castSucc_castSucc, blockDiagOne_castSucc_last, blockDiagOne_last_castSucc,
      blockDiagOne_last_last, add_zero, zero_mul, Finset.sum_const_zero, zero_add,
      one_mul, ← sq, u₀, u₁]
  rw [hquad]; push_cast; ring

/-- Affine Gaussian extension pushforward onto
`multivariateGaussian 0 (extendCovMatrix S β γ)`. -/
theorem map_snoc_affine_multivariateGaussian_prod {t : ℕ} {S : Matrix (Fin t) (Fin t) ℝ}
    (hS : S.PosSemidef) (β : Fin t → ℝ) (γ : ℝ) :
    ((multivariateGaussian 0 S).prod (gaussianReal 0 1)).map
        (fun q : EuclideanSpace ℝ (Fin t) × ℝ ↦
          WithLp.toLp 2 (Fin.snoc (WithLp.ofLp q.1) ((∑ j : Fin t, β j * q.1 j) + γ * q.2))) =
      multivariateGaussian 0 (extendCovMatrix S β γ) := by
  let f : EuclideanSpace ℝ (Fin t) × ℝ → EuclideanSpace ℝ (Fin (t + 1)) :=
    fun q ↦ WithLp.toLp 2 (Fin.snoc (WithLp.ofLp q.1) q.2)
  have hf_meas : Measurable f := ((PiLp.continuous_toLp 2 _).comp continuous_snoc_ofLp).measurable
  let L := extendStepMatrix β γ
  have hcomp :
      (fun q : EuclideanSpace ℝ (Fin t) × ℝ ↦
        WithLp.toLp 2 (Fin.snoc (WithLp.ofLp q.1) ((∑ j : Fin t, β j * q.1 j) + γ * q.2))) =
      (fun x : EuclideanSpace ℝ (Fin (t + 1)) ↦ L.toEuclideanLin x + 0) ∘ f := by
    ext q i
    simp only [Function.comp_apply, add_zero, L, Matrix.toLpLin_apply,
      extendStepMatrix_mulVec_snoc, f, WithLp.ofLp_toLp]
  rw [hcomp, ← Measure.map_map (by fun_prop) hf_meas, map_snoc_multivariateGaussian_prod hS,
    TauCeti.Probability.map_affine_multivariateGaussian 0 (posSemidef_blockDiagOne hS) L 0,
    ← extendCovMatrix_eq_mul_blockDiag]
  simp

private theorem isFiniteMeasure_of_integrable_controlled_1d {μ : Measure ℝ}
    (hμ : ∀ ψ : (Fin 1 → ℝ) → ℝ, IsControlledFunction ψ → Measurable ψ →
      Integrable (fun w : ℝ ↦ ψ ![w]) μ) : IsFiniteMeasure μ := by
  have h1 := (hμ _ (isControlledFunction_const 1) measurable_const).hasFiniteIntegral
  simp only [HasFiniteIntegral, eNorm_one, lintegral_const, one_mul] at h1
  exact ⟨h1⟩

private theorem integrable_gaussianReal_1d_of_pi {ψ : (Fin 1 → ℝ) → ℝ}
    (hψ : IsControlledFunction ψ) (hmeas : Measurable ψ) :
    Integrable (fun z : ℝ ↦ ψ ![z]) (gaussianReal 0 1) := by
  have hint := hψ.integrable_pi_gaussianReal 0 1 hmeas.aestronglyMeasurable
  simp only [Pi.zero_apply, Pi.one_apply] at hint
  have hms : Measurable (fun z : ℝ ↦ (![z] : Fin 1 → ℝ)) :=
    measurable_pi_iff.mpr fun i ↦ by fin_cases i; exact measurable_id
  have hmp : (gaussianReal 0 1).map (fun z : ℝ ↦ (![z] : Fin 1 → ℝ)) =
      Measure.pi (fun _ : Fin 1 ↦ gaussianReal 0 1) := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply hms (MeasurableSet.univ_pi hs)]
    simp [Set.preimage, Fin.forall_fin_one]
  rw [← hmp] at hint
  exact (integrable_map_measure hmeas.aestronglyMeasurable hms.aemeasurable).mp hint

private theorem integrable_tildeVec_slice_prod {t : ℕ} {S : Matrix (Fin t) (Fin t) ℝ}
    (β : Fin t → ℝ) (γ : ℝ) {φ : (Fin (t + 2) → ℝ) → ℝ} (hφ : IsControlledFunction φ)
    (hmeas : Measurable φ) (w : ℝ) :
    Integrable (fun q : EuclideanSpace ℝ (Fin t) × ℝ ↦
      φ (Fin.snoc (WithLp.ofLp (WithLp.toLp 2 (Fin.snoc (WithLp.ofLp q.1)
        ((∑ j : Fin t, β j * q.1 j) + γ * q.2)))) w))
      ((multivariateGaussian 0 S).prod (gaussianReal 0 1)) := by
  let ψ : (Fin (t + 1) → ℝ) → ℝ := fun v ↦
    φ (Fin.snoc (Fin.snoc (fun j : Fin t ↦ v j.castSucc)
      ((∑ j : Fin t, β j * v j.castSucc) + γ * v (Fin.last t))) w)
  let L : (Fin (t + 1) → ℝ) →ₗ[ℝ] (Fin (t + 2) → ℝ) :=
    { toFun := fun v ↦ Fin.snoc (Fin.snoc (fun j : Fin t ↦ v j.castSucc)
        ((∑ j : Fin t, β j * v j.castSucc) + γ * v (Fin.last t))) 0
      map_add' := fun u v ↦ by
        ext i; induction i using Fin.lastCases with
        | last => simp
        | cast k => induction k using Fin.lastCases with
          | last => simp [Finset.sum_add_distrib, mul_add]; ring
          | cast j => simp
      map_smul' := fun c u ↦ by
        ext i; induction i using Fin.lastCases with
        | last => simp
        | cast k => induction k using Fin.lastCases with
          | last =>
            simp only [Fin.snoc_castSucc, Fin.snoc_last, Pi.smul_apply, smul_eq_mul,
              RingHom.id_apply]
            rw [mul_add, Finset.mul_sum]; congr 1
            · exact Finset.sum_congr rfl fun _ _ ↦ by ring
            · ring
          | cast j => simp }
  have hLw (x : Fin (t + 1) → ℝ) :
      L x + Fin.snoc (0 : Fin (t + 1) → ℝ) w =
        Fin.snoc (Fin.snoc (fun j : Fin t ↦ x j.castSucc)
          ((∑ j : Fin t, β j * x j.castSucc) + γ * x (Fin.last t))) w := by
    ext i; induction i using Fin.lastCases with
    | last => simp [L]
    | cast k => induction k using Fin.lastCases <;> simp [L]
  have hψ_ctrl : IsControlledFunction ψ := by
    have h := hφ.comp_linearMap_add_const L (Fin.snoc 0 w)
    simp_rw [hLw] at h
    exact h
  have hψ_meas : Measurable ψ := by
    refine hmeas.comp (continuous_pi fun i ↦ ?_).measurable
    induction i using Fin.lastCases with
    | last => simpa using continuous_const
    | cast k => induction k using Fin.lastCases with
      | last => simpa using (by fun_prop : Continuous fun v : Fin (t + 1) → ℝ ↦
          (∑ j : Fin t, β j * v j.castSucc) + γ * v (Fin.last t))
      | cast j => simpa using continuous_apply j.castSucc
  refine (hψ_ctrl.integrable_multivariateGaussian_prod hψ_meas 0 S
    (fun _ hξ hξm ↦ integrable_gaussianReal_1d_of_pi hξ hξm)).congr (ae_of_all _ fun q ↦ ?_)
  dsimp [ψ]; congr 1; ext i; induction i using Fin.lastCases with
  | last => simp
  | cast k => induction k using Fin.lastCases <;> simp

/-- Partial-expectation Gaussian recursion: integrating `tildePhi β γ φ` against
`(multivariateGaussian 0 S).prod μ` equals integrating `φ` against
`(multivariateGaussian 0 (extendCovMatrix S β γ)).prod μ`. -/
theorem integral_tildePhi_multivariateGaussian_prod {t : ℕ} {S : Matrix (Fin t) (Fin t) ℝ}
    (hS : S.PosSemidef) (β : Fin t → ℝ) (γ : ℝ) {φ : (Fin (t + 2) → ℝ) → ℝ}
    (hφ : IsControlledFunction φ) (hmeas : Measurable φ) {μ : Measure ℝ}
    (hμ : ∀ ψ : (Fin 1 → ℝ) → ℝ, IsControlledFunction ψ → Measurable ψ →
      Integrable (fun w : ℝ ↦ ψ ![w]) μ) :
    ∫ p : EuclideanSpace ℝ (Fin t) × ℝ,
        tildePhi β γ φ (Fin.snoc (WithLp.ofLp p.1) p.2) ∂((multivariateGaussian 0 S).prod μ) =
      ∫ q : EuclideanSpace ℝ (Fin (t + 1)) × ℝ,
        φ (Fin.snoc (WithLp.ofLp q.1) q.2)
          ∂((multivariateGaussian 0 (extendCovMatrix S β γ)).prod μ) := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_integrable_controlled_1d hμ
  let T : EuclideanSpace ℝ (Fin t) × ℝ → EuclideanSpace ℝ (Fin (t + 1)) :=
    fun q ↦ WithLp.toLp 2 (Fin.snoc (WithLp.ofLp q.1) ((∑ j : Fin t, β j * q.1 j) + γ * q.2))
  have hT_cont : Continuous T := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    induction i using Fin.lastCases with
    | last => simpa using (by fun_prop : Continuous fun q : EuclideanSpace ℝ (Fin t) × ℝ ↦
        (∑ j : Fin t, β j * q.1 j) + γ * q.2)
    | cast j => simp only [Fin.snoc_castSucc]; fun_prop)
  have hprod_map :
      (((multivariateGaussian 0 S).prod (gaussianReal 0 1)).prod μ).map (Prod.map T id) =
        (multivariateGaussian 0 (extendCovMatrix S β γ)).prod μ := by
    rw [← Measure.map_prod_map _ _ hT_cont.measurable measurable_id,
      map_snoc_affine_multivariateGaussian_prod hS β γ, Measure.map_id]
  have hint_ext : Integrable (fun q : EuclideanSpace ℝ (Fin (t + 1)) × ℝ ↦
      φ (Fin.snoc (WithLp.ofLp q.1) q.2))
      ((multivariateGaussian 0 (extendCovMatrix S β γ)).prod μ) :=
    hφ.integrable_multivariateGaussian_prod hmeas 0 (extendCovMatrix S β γ) hμ
  have hsnoc_meas : Measurable (fun q : EuclideanSpace ℝ (Fin (t + 1)) × ℝ ↦
      φ (Fin.snoc (WithLp.ofLp q.1) q.2)) := hmeas.comp continuous_snoc_ofLp.measurable
  have hint_pre : Integrable (fun r : (EuclideanSpace ℝ (Fin t) × ℝ) × ℝ ↦
      φ (Fin.snoc (WithLp.ofLp (T r.1)) r.2))
      (((multivariateGaussian 0 S).prod (gaussianReal 0 1)).prod μ) :=
    (integrable_map_measure hsnoc_meas.aestronglyMeasurable
      (hT_cont.measurable.prodMap measurable_id).aemeasurable).mp (hprod_map ▸ hint_ext)
  have htilde_eq (x : EuclideanSpace ℝ (Fin t)) (w z : ℝ) :
      φ (tildeVec β γ (Fin.snoc (WithLp.ofLp x) w) z) =
        φ (Fin.snoc (WithLp.ofLp (T (x, z))) w) := by
    congr 1; ext i; induction i using Fin.lastCases with
    | last => simp [T]
    | cast k => induction k using Fin.lastCases <;> simp [T]
  rw [← hprod_map, integral_map (hT_cont.measurable.prodMap measurable_id).aemeasurable
      hsnoc_meas.aestronglyMeasurable]
  dsimp only [Prod.map, id_eq]
  rw [integral_prod_symm _ hint_pre]
  have hinner (w : ℝ) :
      (∫ q : EuclideanSpace ℝ (Fin t) × ℝ, φ (Fin.snoc (WithLp.ofLp (T q)) w)
        ∂((multivariateGaussian 0 S).prod (gaussianReal 0 1))) =
      ∫ x : EuclideanSpace ℝ (Fin t), tildePhi β γ φ (Fin.snoc (WithLp.ofLp x) w)
        ∂(multivariateGaussian 0 S) := by
    rw [integral_prod _ (integrable_tildeVec_slice_prod β γ hφ hmeas w)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [tildePhi_def]
    exact integral_congr_ae (ae_of_all _ fun z ↦ (htilde_eq x w z).symm)
  simp_rw [hinner]
  have hprod := integral_prod_symm
    (fun p : EuclideanSpace ℝ (Fin t) × ℝ ↦ tildePhi β γ φ (Fin.snoc (WithLp.ofLp p.1) p.2))
    ((hφ.tildePhi hmeas β γ).integrable_multivariateGaussian_prod (measurable_tildePhi β γ hmeas)
      0 S hμ)
  dsimp only at hprod
  exact hprod

/-- Identification of `(multivariateGaussian 0 (Matrix.of fun _ _ : Fin 1 ↦ σ₀ ^ 2)).prod μ`
integration with `(gaussianReal 0 1).prod μ` integration at `t = 0`. -/
theorem integral_multivariateGaussian_fin_one_prod (σ₀ : ℝ) {φ : (Fin 2 → ℝ) → ℝ}
    (hmeas : Measurable φ) {μ : Measure ℝ}
    (hμ : ∀ ψ : (Fin 1 → ℝ) → ℝ, IsControlledFunction ψ → Measurable ψ →
      Integrable (fun w : ℝ ↦ ψ ![w]) μ) :
    ∫ q : EuclideanSpace ℝ (Fin 1) × ℝ,
        φ (Fin.snoc (WithLp.ofLp q.1) q.2)
          ∂((multivariateGaussian 0 (Matrix.of fun _ _ : Fin 1 ↦ σ₀ ^ 2)).prod μ) =
      ∫ p : ℝ × ℝ, φ ![σ₀ * p.1, p.2] ∂((gaussianReal 0 1).prod μ) := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_integrable_controlled_1d hμ
  let v : ℝ≥0 := ⟨σ₀ ^ 2, sq_nonneg σ₀⟩
  have hg : (gaussianReal 0 1).map (fun z : ℝ ↦ σ₀ * z) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · ring
    · ext; simp [v]; rfl
  let f : ℝ → EuclideanSpace ℝ (Fin 1) := fun z ↦ WithLp.toLp 2 ![σ₀ * z]
  have hf_meas : Measurable f := (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.mpr fun i ↦ by fin_cases i; exact measurable_const.mul measurable_id)
  have hmap1 : (gaussianReal 0 1).map f =
      multivariateGaussian 0 (Matrix.of fun _ _ : Fin 1 ↦ σ₀ ^ 2) := by
    rw [show (Matrix.of fun _ _ : Fin 1 ↦ σ₀ ^ 2) = Matrix.of fun _ _ : Fin 1 ↦ (v : ℝ) from rfl,
      ← multivariateGaussian_fin_one_eq_map_gaussianReal v, ← hg, Measure.map_map _ (by fun_prop)]
    · rfl
    · exact (PiLp.continuous_toLp 2 _).measurable.comp
        (measurable_pi_iff.mpr fun i ↦ by fin_cases i; exact measurable_id)
  have hprod : ((gaussianReal 0 1).prod μ).map (Prod.map f id) =
      (multivariateGaussian 0 (Matrix.of fun _ _ : Fin 1 ↦ σ₀ ^ 2)).prod μ := by
    rw [← Measure.map_prod_map _ _ hf_meas measurable_id, hmap1, Measure.map_id]
  have hsnoc_meas : Measurable (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦
      φ (Fin.snoc (WithLp.ofLp q.1) q.2)) := hmeas.comp continuous_snoc_ofLp.measurable
  rw [← hprod, integral_map (hf_meas.prodMap measurable_id).aemeasurable
    hsnoc_meas.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  dsimp only; congr 1; funext i; fin_cases i <;> simp [f]

/-! ### Part B: Conditional-Gaussian Controlled SLLN Engine and Countable Family -/

/-- Conditional-Gaussian strong law of large numbers for centered `tildeVec` averages. -/
theorem ae_tendsto_inv_mul_sum_tildeVec_sub_tildePhi_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {t : ℕ} {m : ℕ → ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hm_lin : ∀ᶠ N : ℕ in atTop, c₀ * (N : ℝ) ≤ (m N : ℝ))
    (Z : (N : ℕ) → Fin (m N) → Ω → ℝ)
    (hZ_law : ∀ N i, HasLaw (Z N i) (gaussianReal 0 1) P)
    (hZ_indep : ∀ N, iIndepFun (Z N) P)
    (u : (N : ℕ) → Fin (m N) → Fin (t + 1) → ℝ) (β : Fin t → ℝ) (γ : ℝ)
    {φ : (Fin (t + 2) → ℝ) → ℝ} (hφ : IsControlledFunction φ) (hmeas : Measurable φ)
    (hu_bdd : ∀ ψ : (Fin (t + 1) → ℝ) → ℝ, Continuous ψ → IsControlledFunction ψ →
      ∃ B : ℝ, ∀ᶠ N in atTop, (m N : ℝ)⁻¹ * ∑ i : Fin (m N), ψ (u N i) ≤ B) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ (m N : ℝ)⁻¹ * ∑ i : Fin (m N),
      (φ (tildeVec β γ (u N i) (Z N i ω)) - tildePhi β γ φ (u N i))) atTop (𝓝 0) := by
  let κ : ℝ := 1 / 2
  have hκ0 : 0 < κ := by norm_num
  have hκ1 : κ < 1 := by norm_num
  rcases hφ.exists_integral_rpow_abs_tildeVec_sub_tildePhi_le hmeas β γ hκ0 with
    ⟨c₄, _, c₆, _, lam, hlam1, _, hψ_ctrl, hmom_bound⟩
  let ψ : (Fin (t + 1) → ℝ) → ℝ := fun v ↦ c₆ * Real.exp (c₄ * vecLpSum lam v)
  have hψ_cont : Continuous ψ := by
    simp only [ψ, vecLpSum_def]
    exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum _ fun i _ ↦
        (continuous_abs.comp (continuous_apply i)).rpow_const fun _ ↦ Or.inr (by linarith))))
  rcases hu_bdd ψ hψ_cont hψ_ctrl with ⟨B, hB⟩
  let X (N j : ℕ) (ω : Ω) : ℝ :=
    if h : j < m N then
      φ (tildeVec β γ (u N ⟨j, h⟩) (Z N ⟨j, h⟩ ω)) - tildePhi β γ φ (u N ⟨j, h⟩)
    else 0
  have hfm (N : ℕ) (i : Fin (m N)) : Measurable (fun z : ℝ ↦
      φ (tildeVec β γ (u N i) z) - tildePhi β γ φ (u N i)) :=
    (hmeas.comp (continuous_tildeVec β γ (u N i)).measurable).sub measurable_const
  have hindep_X (N : ℕ) : iIndepFun ((Finset.range (m N)).restrict (X N)) P := by
    let g : {j // j ∈ Finset.range (m N)} → Fin (m N) := fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩
    exact (((hZ_indep N).comp (fun i z ↦ φ (tildeVec β γ (u N i) z) - tildePhi β γ φ (u N i))
      (hfm N)).precomp (g := g) (fun _ _ h ↦ Subtype.ext (Fin.mk.inj h))).congr fun j ↦
      Eventually.of_forall fun ω ↦ by simp [X, g, Finset.mem_range.mp j.2]
  have hmeas_X (N j : ℕ) (hj : j < m N) : AEStronglyMeasurable (X N j) P := by
    simp only [X, hj, ↓reduceDIte]
    exact ((hfm N ⟨j, hj⟩).comp_aemeasurable
      (hZ_law N ⟨j, hj⟩).aemeasurable).aestronglyMeasurable
  have hmean_X (N j : ℕ) (hj : j < m N) : ∫ ω, X N j ω ∂P = 0 := by
    simp only [X, hj, ↓reduceDIte]
    rw [← integral_map (hZ_law N ⟨j, hj⟩).aemeasurable (hfm N ⟨j, hj⟩).aestronglyMeasurable,
      (hZ_law N ⟨j, hj⟩).map_eq,
      integral_sub (hφ.integrable_tildeVec_gaussianReal hmeas β γ (u N ⟨j, hj⟩))
        (integrable_const _),
      integral_const, probReal_univ, smul_eq_mul, one_mul, tildePhi_def, sub_self]
  have hint_X (N j : ℕ) (hj : j < m N) : Integrable (fun ω ↦ |X N j ω| ^ (2 + κ)) P := by
    simp only [X, hj, ↓reduceDIte]
    have hint_g := (hφ.sub (isControlledFunction_const
      (tildePhi β γ φ (u N ⟨j, hj⟩)))).integrable_rpow_abs_tildeVec_gaussianReal
      (hmeas.sub measurable_const) β γ (u N ⟨j, hj⟩) (by positivity : 0 < 2 + κ)
    exact (integrable_map_measure ((hfm N ⟨j, hj⟩).norm.pow_const (2 + κ)).aestronglyMeasurable
      (hZ_law N ⟨j, hj⟩).aemeasurable).mp ((hZ_law N ⟨j, hj⟩).map_eq.symm ▸ hint_g)
  have hmom_X : ∀ᶠ N : ℕ in atTop,
      (m N : ℝ)⁻¹ * ∑ j ∈ Finset.range (m N), ∫ ω, |X N j ω| ^ (2 + κ) ∂P ≤ B := by
    filter_upwards [hB] with N hBN
    have hsum_eq : (∑ j ∈ Finset.range (m N), ∫ ω, |X N j ω| ^ (2 + κ) ∂P) =
        ∑ i : Fin (m N),
          ∫ z : ℝ, |φ (tildeVec β γ (u N i) z) - tildePhi β γ φ (u N i)| ^ (2 + κ)
            ∂(gaussianReal 0 1) := by
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦ ∫ ω, |X N j ω| ^ (2 + κ) ∂P) (m N)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [X, i.isLt, ↓reduceDIte, Fin.eta]
      rw [← (hZ_law N i).map_eq]
      exact (integral_map (hZ_law N i).aemeasurable
        ((continuous_abs.measurable.comp (hfm N i)).pow_const (2 + κ)).aestronglyMeasurable).symm
    rw [hsum_eq]
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hmom_bound (u N i))
      (inv_nonneg.mpr (Nat.cast_nonneg _))).trans hBN
  refine (ae_tendsto_row_avg_zero_of_avg_moment_le_const hc₀ hκ0 hκ1 hm_lin hindep_X hmeas_X
    hmean_X hint_X hmom_X).mono fun ω hω ↦ hω.congr fun N ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦ X N j ω) (m N)]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [X, i.isLt]

/-- Conditional-Gaussian strong law convergence for a single continuous controlled function
`φ`. -/
theorem ae_tendsto_inv_mul_sum_tildeVec_eq_integral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {t : ℕ} {m : ℕ → ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hm_lin : ∀ᶠ N : ℕ in atTop, c₀ * (N : ℝ) ≤ (m N : ℝ))
    (Z : (N : ℕ) → Fin (m N) → Ω → ℝ)
    (hZ_law : ∀ N i, HasLaw (Z N i) (gaussianReal 0 1) P)
    (hZ_indep : ∀ N, iIndepFun (Z N) P)
    (u : (N : ℕ) → Fin (m N) → Fin (t + 1) → ℝ) (β : Fin t → ℝ) (γ : ℝ)
    {S : Matrix (Fin t) (Fin t) ℝ} (hS : S.PosSemidef)
    {μ : Measure ℝ}
    (hμ : ∀ ψ : (Fin 1 → ℝ) → ℝ, IsControlledFunction ψ → Measurable ψ →
      Integrable (fun w : ℝ ↦ ψ ![w]) μ)
    (hu_lim : ∀ ψ : (Fin (t + 1) → ℝ) → ℝ, IsControlledFunction ψ → Continuous ψ →
      Tendsto (fun N ↦ (m N : ℝ)⁻¹ * ∑ i : Fin (m N), ψ (u N i)) atTop
        (𝓝 (∫ p : EuclideanSpace ℝ (Fin t) × ℝ,
          ψ (Fin.snoc (WithLp.ofLp p.1) p.2) ∂((multivariateGaussian 0 S).prod μ))))
    {φ : (Fin (t + 2) → ℝ) → ℝ} (hφ : IsControlledFunction φ) (hcont : Continuous φ) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ (m N : ℝ)⁻¹ * ∑ i : Fin (m N),
        φ (tildeVec β γ (u N i) (Z N i ω))) atTop
      (𝓝 (∫ q : EuclideanSpace ℝ (Fin (t + 1)) × ℝ,
        φ (Fin.snoc (WithLp.ofLp q.1) q.2)
          ∂((multivariateGaussian 0 (extendCovMatrix S β γ)).prod μ))) := by
  have hu_bdd : ∀ ψ : (Fin (t + 1) → ℝ) → ℝ, Continuous ψ → IsControlledFunction ψ →
      ∃ B : ℝ, ∀ᶠ N in atTop, (m N : ℝ)⁻¹ * ∑ i : Fin (m N), ψ (u N i) ≤ B := by
    intro ψ hψc hψ
    let L := ∫ p : EuclideanSpace ℝ (Fin t) × ℝ,
      ψ (Fin.snoc (WithLp.ofLp p.1) p.2) ∂((multivariateGaussian 0 S).prod μ)
    refine ⟨L + 1, ?_⟩
    filter_upwards [(tendsto_order.mp (hu_lim ψ hψ hψc)).2 (L + 1) (by linarith)] with N hN
    exact hN.le
  have h1 := ae_tendsto_inv_mul_sum_tildeVec_sub_tildePhi_zero hc₀ hm_lin Z hZ_law hZ_indep
    u β γ hφ hcont.measurable hu_bdd
  have h2 : Tendsto (fun N ↦ (m N : ℝ)⁻¹ * ∑ i : Fin (m N), tildePhi β γ φ (u N i)) atTop
      (𝓝 (∫ q : EuclideanSpace ℝ (Fin (t + 1)) × ℝ,
        φ (Fin.snoc (WithLp.ofLp q.1) q.2)
          ∂((multivariateGaussian 0 (extendCovMatrix S β γ)).prod μ))) := by
    rw [← integral_tildePhi_multivariateGaussian_prod hS β γ hφ hcont.measurable hμ]
    exact hu_lim (tildePhi β γ φ) (hφ.tildePhi hcont.measurable β γ)
      (continuous_tildePhi β γ hφ hcont)
  refine h1.mono fun ω hω ↦ ?_
  have hsum : (fun N ↦ (m N : ℝ)⁻¹ * ∑ i : Fin (m N), φ (tildeVec β γ (u N i) (Z N i ω))) =
      fun N ↦ ((m N : ℝ)⁻¹ * ∑ i : Fin (m N),
          (φ (tildeVec β γ (u N i) (Z N i ω)) - tildePhi β γ φ (u N i))) +
        ((m N : ℝ)⁻¹ * ∑ i : Fin (m N), tildePhi β γ φ (u N i)) := by
    ext N; rw [Finset.sum_sub_distrib, mul_sub, sub_add_cancel]
  rw [hsum]; simpa using hω.add h2

/-- Countable simultaneous almost sure convergence for any sequence
`φ : ℕ → (Fin (t + 2) → ℝ) → ℝ` of continuous controlled functions. -/
theorem ae_tendsto_forall_tildeVec_eq_integral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {t : ℕ} {m : ℕ → ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hm_lin : ∀ᶠ N : ℕ in atTop, c₀ * (N : ℝ) ≤ (m N : ℝ))
    (Z : (N : ℕ) → Fin (m N) → Ω → ℝ)
    (hZ_law : ∀ N i, HasLaw (Z N i) (gaussianReal 0 1) P)
    (hZ_indep : ∀ N, iIndepFun (Z N) P)
    (u : (N : ℕ) → Fin (m N) → Fin (t + 1) → ℝ) (β : Fin t → ℝ) (γ : ℝ)
    {S : Matrix (Fin t) (Fin t) ℝ} (hS : S.PosSemidef)
    {μ : Measure ℝ}
    (hμ : ∀ ψ : (Fin 1 → ℝ) → ℝ, IsControlledFunction ψ → Measurable ψ →
      Integrable (fun w : ℝ ↦ ψ ![w]) μ)
    (hu_lim : ∀ ψ : (Fin (t + 1) → ℝ) → ℝ, IsControlledFunction ψ → Continuous ψ →
      Tendsto (fun N ↦ (m N : ℝ)⁻¹ * ∑ i : Fin (m N), ψ (u N i)) atTop
        (𝓝 (∫ p : EuclideanSpace ℝ (Fin t) × ℝ,
          ψ (Fin.snoc (WithLp.ofLp p.1) p.2) ∂((multivariateGaussian 0 S).prod μ))))
    (φ : ℕ → (Fin (t + 2) → ℝ) → ℝ)
    (hφ : ∀ k, IsControlledFunction (φ k)) (hcont : ∀ k, Continuous (φ k)) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, Tendsto (fun N ↦ (m N : ℝ)⁻¹ * ∑ i : Fin (m N),
        φ k (tildeVec β γ (u N i) (Z N i ω))) atTop
      (𝓝 (∫ q : EuclideanSpace ℝ (Fin (t + 1)) × ℝ,
        φ k (Fin.snoc (WithLp.ofLp q.1) q.2)
          ∂((multivariateGaussian 0 (extendCovMatrix S β γ)).prod μ))) :=
  ae_all_iff.mpr fun k ↦ ae_tendsto_inv_mul_sum_tildeVec_eq_integral hc₀ hm_lin Z hZ_law
    hZ_indep u β γ hS hμ hu_lim (hφ k) (hcont k)

/-- Step 1d / Step 2d (`t = 0`) specialization of
`ae_tendsto_inv_mul_sum_tildeVec_eq_integral` for pairs `(σ₀ * Z N i ω, w N i)` and a continuous
controlled function `φ`. -/
theorem ae_tendsto_inv_mul_sum_pair_eq_integral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ → ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hm_lin : ∀ᶠ N : ℕ in atTop, c₀ * (N : ℝ) ≤ (m N : ℝ))
    (Z : (N : ℕ) → Fin (m N) → Ω → ℝ)
    (hZ_law : ∀ N i, HasLaw (Z N i) (gaussianReal 0 1) P)
    (hZ_indep : ∀ N, iIndepFun (Z N) P)
    (w : (N : ℕ) → Fin (m N) → ℝ) (σ₀ : ℝ)
    {μ : Measure ℝ}
    (hμ : ∀ ψ : (Fin 1 → ℝ) → ℝ, IsControlledFunction ψ → Measurable ψ →
      Integrable (fun x : ℝ ↦ ψ ![x]) μ)
    (hw_lim : ∀ ψ : (Fin 1 → ℝ) → ℝ, IsControlledFunction ψ → Continuous ψ →
      Tendsto (fun N ↦ (m N : ℝ)⁻¹ * ∑ i : Fin (m N), ψ ![w N i]) atTop
        (𝓝 (∫ x : ℝ, ψ ![x] ∂μ)))
    {φ : (Fin 2 → ℝ) → ℝ} (hφ : IsControlledFunction φ) (hcont : Continuous φ) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ (m N : ℝ)⁻¹ * ∑ i : Fin (m N),
        φ ![σ₀ * Z N i ω, w N i]) atTop
      (𝓝 (∫ p : ℝ × ℝ, φ ![σ₀ * p.1, p.2] ∂((gaussianReal 0 1).prod μ))) := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_integrable_controlled_1d hμ
  let S₀ : Matrix (Fin 0) (Fin 0) ℝ := 0
  have hS₀ : S₀.PosSemidef := Matrix.PosSemidef.zero
  have hext : extendCovMatrix S₀ Fin.elim0 σ₀ = Matrix.of fun _ _ : Fin 1 ↦ σ₀ ^ 2 := by
    ext i j; fin_cases i; fin_cases j
    simpa using extendCovMatrix_last_last S₀ Fin.elim0 σ₀
  have hu_lim : ∀ ψ : (Fin 1 → ℝ) → ℝ, IsControlledFunction ψ → Continuous ψ →
      Tendsto (fun N ↦ (m N : ℝ)⁻¹ * ∑ i : Fin (m N), ψ ![w N i]) atTop
        (𝓝 (∫ p : EuclideanSpace ℝ (Fin 0) × ℝ,
          ψ (Fin.snoc (WithLp.ofLp p.1) p.2) ∂((multivariateGaussian 0 S₀).prod μ))) := by
    intro ψ _ hψc
    have hdir : multivariateGaussian (0 : EuclideanSpace ℝ (Fin 0)) S₀ = Measure.dirac 0 := by
      rw [show S₀ = (0 : Matrix (Fin 0) (Fin 0) ℝ) from rfl,
        TauCeti.Probability.multivariateGaussian_zero_right]
    have hsnoc_id (x : ℝ) : Fin.snoc (WithLp.ofLp (0 : EuclideanSpace ℝ (Fin 0))) x = ![x] := by
      funext i; fin_cases i; simp
    have hms : Measurable (fun p : EuclideanSpace ℝ (Fin 0) × ℝ ↦
        ψ (Fin.snoc (WithLp.ofLp p.1) p.2)) := hψc.measurable.comp continuous_snoc_ofLp.measurable
    have hint_eq : (∫ p : EuclideanSpace ℝ (Fin 0) × ℝ,
        ψ (Fin.snoc (WithLp.ofLp p.1) p.2) ∂((multivariateGaussian 0 S₀).prod μ)) =
        ∫ x : ℝ, ψ ![x] ∂μ := by
      rw [hdir, Measure.dirac_prod,
        integral_map measurable_prodMk_left.aemeasurable hms.aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [hsnoc_id x])
    rw [hint_eq]; exact hw_lim ψ ‹_› hψc
  have hmain := ae_tendsto_inv_mul_sum_tildeVec_eq_integral hc₀ hm_lin Z hZ_law hZ_indep
    (fun N i ↦ ![w N i]) Fin.elim0 σ₀ hS₀ hμ hu_lim hφ hcont
  rw [hext, integral_multivariateGaussian_fin_one_prod σ₀ hcont.measurable hμ] at hmain
  refine hmain.mono fun ω hω ↦ hω.congr fun N ↦ ?_
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1; ext j; fin_cases j
  · simpa using tildeVec_castSucc_last Fin.elim0 σ₀ ![w N i] (Z N i ω)
  · simpa using tildeVec_last Fin.elim0 σ₀ ![w N i] (Z N i ω)

/-- Countable simultaneous almost sure convergence for pairs `(σ₀ * Z N i ω, w N i)` and any
sequence of continuous controlled functions `φ`. -/
theorem ae_tendsto_forall_pair_eq_integral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ → ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hm_lin : ∀ᶠ N : ℕ in atTop, c₀ * (N : ℝ) ≤ (m N : ℝ))
    (Z : (N : ℕ) → Fin (m N) → Ω → ℝ)
    (hZ_law : ∀ N i, HasLaw (Z N i) (gaussianReal 0 1) P)
    (hZ_indep : ∀ N, iIndepFun (Z N) P)
    (w : (N : ℕ) → Fin (m N) → ℝ) (σ₀ : ℝ)
    {μ : Measure ℝ}
    (hμ : ∀ ψ : (Fin 1 → ℝ) → ℝ, IsControlledFunction ψ → Measurable ψ →
      Integrable (fun x : ℝ ↦ ψ ![x]) μ)
    (hw_lim : ∀ ψ : (Fin 1 → ℝ) → ℝ, IsControlledFunction ψ → Continuous ψ →
      Tendsto (fun N ↦ (m N : ℝ)⁻¹ * ∑ i : Fin (m N), ψ ![w N i]) atTop
        (𝓝 (∫ x : ℝ, ψ ![x] ∂μ)))
    (φ : ℕ → (Fin 2 → ℝ) → ℝ)
    (hφ : ∀ k, IsControlledFunction (φ k)) (hcont : ∀ k, Continuous (φ k)) :
    ∀ᵐ ω ∂P, ∀ k : ℕ, Tendsto (fun N ↦ (m N : ℝ)⁻¹ * ∑ i : Fin (m N),
        φ k ![σ₀ * Z N i ω, w N i]) atTop
      (𝓝 (∫ p : ℝ × ℝ, φ k ![σ₀ * p.1, p.2] ∂((gaussianReal 0 1).prod μ))) :=
  ae_all_iff.mpr fun k ↦ ae_tendsto_inv_mul_sum_pair_eq_integral hc₀ hm_lin Z hZ_law
    hZ_indep w σ₀ hμ hw_lim (hφ k) (hcont k)

/-! ### Part C: Gram Matrix Inversion and `colProj` Vanishing -/

/-- If `G N → G_lim` and `IsUnit G_lim.det`, then `IsUnit (G N).det` holds eventually. -/
theorem eventually_isUnit_det_of_tendsto {t : ℕ} {G : ℕ → Matrix (Fin t) (Fin t) ℝ}
    {G_lim : Matrix (Fin t) (Fin t) ℝ} (hG_lim : Tendsto G atTop (𝓝 G_lim))
    (hunit : IsUnit G_lim.det) : ∀ᶠ N in atTop, IsUnit (G N).det := by
  have hdet : Tendsto (fun N ↦ (G N).det) atTop (𝓝 G_lim.det) :=
    (continuous_id.matrix_det.tendsto G_lim).comp hG_lim
  filter_upwards [hdet.eventually_ne (isUnit_iff_ne_zero.mp hunit)] with N hN
  exact isUnit_iff_ne_zero.mpr hN

/-- Continuity of matrix inversion on `Matrix (Fin t) (Fin t) ℝ` at nonsingular limits. -/
theorem tendsto_matrix_inv_of_isUnit_det {t : ℕ} {G : ℕ → Matrix (Fin t) (Fin t) ℝ}
    {G_lim : Matrix (Fin t) (Fin t) ℝ} (hG_lim : Tendsto G atTop (𝓝 G_lim))
    (hunit : IsUnit G_lim.det) : Tendsto (fun N ↦ (G N)⁻¹) atTop (𝓝 G_lim⁻¹) := by
  have hdet : Tendsto (fun N ↦ (G N).det) atTop (𝓝 G_lim.det) :=
    (continuous_id.matrix_det.tendsto G_lim).comp hG_lim
  have hadj : Tendsto (fun N ↦ (G N).adjugate) atTop (𝓝 G_lim.adjugate) :=
    (continuous_id.matrix_adjugate.tendsto G_lim).comp hG_lim
  have hlim : Tendsto (fun N ↦ ((G N).det)⁻¹ • (G N).adjugate) atTop
      (𝓝 (G_lim.det⁻¹ • G_lim.adjugate)) :=
    (hdet.inv₀ (isUnit_iff_ne_zero.mp hunit)).smul hadj
  rw [Matrix.nonsing_inv_apply _ hunit, Units.val_inv_eq_inv_val]
  refine hlim.congr' ?_
  filter_upwards [eventually_isUnit_det_of_tendsto hG_lim hunit] with N hN
  rw [Matrix.nonsing_inv_apply _ hN, Units.val_inv_eq_inv_val]; rfl

/-- Convergence of `projCoeffs (H N) (u N)` to `G_lim⁻¹.mulVec c` when `gramMatrix (H N) → G_lim`
with `IsUnit G_lim.det` and column inner products converge to `c`. -/
theorem tendsto_projCoeffs_of_tendsto_gramMatrix {t : ℕ} {m : ℕ → ℕ}
    (hm : ∀ᶠ N in atTop, 0 < m N)
    {H : (N : ℕ) → Matrix (Fin (m N)) (Fin t) ℝ} {u : (N : ℕ) → Fin (m N) → ℝ}
    {G_lim : Matrix (Fin t) (Fin t) ℝ} (hG : Tendsto (fun N ↦ gramMatrix (H N)) atTop (𝓝 G_lim))
    (hunit : IsUnit G_lim.det) {c : Fin t → ℝ}
    (hu : ∀ r : Fin t, Tendsto (fun N ↦ vecInner (fun i ↦ H N i r) (u N)) atTop (𝓝 (c r))) :
    Tendsto (fun N ↦ projCoeffs (H N) (u N)) atTop (𝓝 (G_lim⁻¹.mulVec c)) := by
  have hmul : Tendsto (fun N ↦ ((gramMatrix (H N))⁻¹).mulVec
      (fun r ↦ vecInner (fun i ↦ H N i r) (u N))) atTop (𝓝 (G_lim⁻¹.mulVec c)) :=
    (Continuous.matrix_mulVec continuous_fst continuous_snd).tendsto (G_lim⁻¹, c) |>.comp
      ((tendsto_matrix_inv_of_isUnit_det hG hunit).prodMk_nhds (tendsto_pi_nhds.mpr hu))
  refine hmul.congr' ?_
  filter_upwards [hm] with N hN
  exact (projCoeffs_eq_gramMatrix_inv hN (H N) (u N)).symm

/-- Column-space projection invariance under right multiplication by an invertible `t × t`
change-of-basis matrix `R` when `Vᵀ * V = (n : ℝ) • 1`. -/
theorem colProj_mul_right_unit {n t : ℕ} (hn : 0 < n) (V : Matrix (Fin n) (Fin t) ℝ)
    (hV : Vᵀ * V = (n : ℝ) • (1 : Matrix (Fin t) (Fin t) ℝ))
    (R : Matrix (Fin t) (Fin t) ℝ) (hR : IsUnit R.det) :
    colProj (V * R) = orthBasisProj V := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hRt : IsUnit Rᵀ.det := by simpa [Matrix.det_transpose] using hR
  have hgram : (V * R)ᵀ * (V * R) = (n : ℝ) • (Rᵀ * R) := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ V R, hV,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
  have hinv : ((V * R)ᵀ * (V * R))⁻¹ = (n : ℝ)⁻¹ • (R⁻¹ * (Rᵀ)⁻¹) := by
    rw [hgram]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hn0, one_smul,
      Matrix.mul_assoc, ← Matrix.mul_assoc R R⁻¹ (Rᵀ)⁻¹, Matrix.mul_nonsing_inv _ hR,
      Matrix.one_mul, Matrix.mul_nonsing_inv _ hRt]
  rw [colProj_def, hinv, Matrix.transpose_mul, Matrix.mul_smul, Matrix.smul_mul,
    orthBasisProj_def]
  congr 1
  calc V * R * (R⁻¹ * (Rᵀ)⁻¹) * (Rᵀ * Vᵀ)
      = V * (R * R⁻¹) * ((Rᵀ)⁻¹ * Rᵀ) * Vᵀ := by simp only [Matrix.mul_assoc]
    _ = V * (1 : Matrix (Fin t) (Fin t) ℝ) * (1 : Matrix (Fin t) (Fin t) ℝ) * Vᵀ := by
        rw [Matrix.mul_nonsing_inv _ hR, Matrix.nonsing_inv_mul _ hRt]
    _ = V * Vᵀ := by simp

/-- Identification `(colProj H).mulVec a = projPar H a`. -/
theorem colProj_mulVec_eq_projPar {m t : ℕ} (H : Matrix (Fin m) (Fin t) ℝ) (a : Fin m → ℝ) :
    (colProj H).mulVec a = projPar H a := by
  rw [projPar_eq_mulVec, projCoeffs_def, colProj_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

private theorem tendsto_vecMean_zero_of_tendsto_vecSecondMoment_zero {m : ℕ → ℕ}
    {v : (N : ℕ) → Fin (m N) → ℝ}
    (hv : Tendsto (fun N ↦ vecSecondMoment (v N)) atTop (𝓝 0)) :
    Tendsto (fun N ↦ vecMean (v N)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun N ↦ (vecMean (v N)) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) (fun N ↦ sq_vecMean_le_vecSecondMoment (v N)) hv
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  simp only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] at hsqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hsqrt)

private theorem tendsto_vecVariance_zero_of_tendsto_vecSecondMoment_zero {m : ℕ → ℕ}
    {v : (N : ℕ) → Fin (m N) → ℝ}
    (hv : Tendsto (fun N ↦ vecSecondMoment (v N)) atTop (𝓝 0)) :
    Tendsto (fun N ↦ vecVariance (v N)) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ vecVariance_nonneg _) (fun N ↦ vecVariance_le_vecSecondMoment (v N)) hv

/-- Deterministic `colProj` second-moment vanishing when `gramMatrix (H N) → G_lim` (invertible)
and all column inner products with `a N` converge to `0`. -/
theorem tendsto_vecSecondMoment_colProj_mulVec_zero {t : ℕ} {m : ℕ → ℕ}
    (hm : ∀ᶠ N in atTop, 0 < m N)
    {H : (N : ℕ) → Matrix (Fin (m N)) (Fin t) ℝ} {a : (N : ℕ) → Fin (m N) → ℝ}
    {G_lim : Matrix (Fin t) (Fin t) ℝ}
    (hG : Tendsto (fun N ↦ gramMatrix (H N)) atTop (𝓝 G_lim)) (hunit : IsUnit G_lim.det)
    (ha : ∀ r : Fin t, Tendsto (fun N ↦ vecInner (fun i ↦ H N i r) (a N)) atTop (𝓝 0)) :
    Tendsto (fun N ↦ vecSecondMoment ((colProj (H N)).mulVec (a N))) atTop (𝓝 0) := by
  have hcoeff : Tendsto (fun N ↦ projCoeffs (H N) (a N)) atTop (𝓝 0) := by
    simpa only [show (fun _ : Fin t ↦ (0 : ℝ)) = 0 from rfl, Matrix.mulVec_zero] using
      tendsto_projCoeffs_of_tendsto_gramMatrix hm hG hunit ha
  have hpar : ∀ N, (colProj (H N)).mulVec (a N) =
      linCombVec (projCoeffs (H N) (a N)) (fun r i ↦ H N i r) := fun N ↦ by
    rw [colProj_mulVec_eq_projPar, projPar_def, linCombVec_def]
  simp_rw [hpar]
  refine tendsto_vecSecondMoment_linCombVec_zero (L := fun r ↦ G_lim r r)
    (fun r ↦ (continuous_apply r).tendsto 0 |>.comp hcoeff) (fun r ↦ ?_)
  have hgr : Tendsto (fun N ↦ gramMatrix (H N) r r) atTop (𝓝 (G_lim r r)) :=
    ((continuous_apply r).tendsto (G_lim r)).comp ((continuous_apply r).tendsto G_lim |>.comp hG)
  simpa [gramMatrix_apply] using hgr

/-- Deterministic `colProj` empirical-mean and empirical-variance vanishing under the same
hypotheses as `tendsto_vecSecondMoment_colProj_mulVec_zero`. -/
theorem tendsto_vecMean_and_vecVariance_colProj_mulVec_zero {t : ℕ} {m : ℕ → ℕ}
    (hm : ∀ᶠ N in atTop, 0 < m N)
    {H : (N : ℕ) → Matrix (Fin (m N)) (Fin t) ℝ} {a : (N : ℕ) → Fin (m N) → ℝ}
    {G_lim : Matrix (Fin t) (Fin t) ℝ}
    (hG : Tendsto (fun N ↦ gramMatrix (H N)) atTop (𝓝 G_lim)) (hunit : IsUnit G_lim.det)
    (ha : ∀ r : Fin t, Tendsto (fun N ↦ vecInner (fun i ↦ H N i r) (a N)) atTop (𝓝 0)) :
    Tendsto (fun N ↦ vecMean ((colProj (H N)).mulVec (a N))) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ vecVariance ((colProj (H N)).mulVec (a N))) atTop (𝓝 0) :=
  let h2 := tendsto_vecSecondMoment_colProj_mulVec_zero hm hG hunit ha
  ⟨tendsto_vecMean_zero_of_tendsto_vecSecondMoment_zero h2,
    tendsto_vecVariance_zero_of_tendsto_vecSecondMoment_zero h2⟩

private theorem eventually_pos_of_lin {n : ℕ → ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hn_lin : ∀ᶠ N : ℕ in atTop, c₀ * (N : ℝ) ≤ (n N : ℝ)) : ∀ᶠ N in atTop, 0 < n N := by
  filter_upwards [hn_lin, eventually_ge_atTop 1] with N hNn hN1
  exact_mod_cast lt_of_lt_of_le (mul_pos hc₀ (Nat.cast_pos.mpr hN1)) hNn

private theorem eventually_pos_of_ratio {n N_dim : ℕ → ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (hratio : Tendsto (fun N ↦ (n N : ℝ) / (N_dim N : ℝ)) atTop (𝓝 ρ)) :
    ∀ᶠ N in atTop, 0 < N_dim N := by
  filter_upwards [(tendsto_order.mp hratio).1 0 hρ] with N hN
  by_contra h0; simp only [not_lt, Nat.le_zero] at h0; simp [h0] at hN

private theorem eventually_vecInner_col_le_of_tendsto_gramMatrix {t : ℕ} {m : ℕ → ℕ}
    {H : (N : ℕ) → Matrix (Fin (m N)) (Fin t) ℝ} {G : Matrix (Fin t) (Fin t) ℝ}
    (hG : Tendsto (fun N ↦ gramMatrix (H N)) atTop (𝓝 G)) (r : Fin t) :
    ∀ᶠ N in atTop, vecInner (fun i ↦ H N i r) (fun i ↦ H N i r) ≤ G r r + 1 := by
  have hgr : Tendsto (fun N ↦ gramMatrix (H N) r r) atTop (𝓝 (G r r)) :=
    ((continuous_apply r).tendsto (G r)).comp ((continuous_apply r).tendsto G |>.comp hG)
  filter_upwards [(tendsto_order.mp hgr).2 (G r r + 1) (by linarith)] with N hN
  simpa [gramMatrix_apply] using hN.le

/-- Almost sure vanishing of `vecSecondMoment ((colProj (M N)).mulVec ((A_tilde N ω).mulVec
(q_perp N)))` for independent measurement matrices `A_tilde ∈ I` (`α > 1`). -/
theorem ae_tendsto_vecSecondMoment_colProj_mulVec_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {t : ℕ} {n N_dim : ℕ → ℕ} {ρ α M_bd C_q c₀ : ℝ}
    (hρ : 0 < ρ) (hα : 1 < α) (hc₀ : 0 < c₀)
    (hn_lin : ∀ᶠ N : ℕ in atTop, c₀ * (N : ℝ) ≤ (n N : ℝ))
    (hratio : Tendsto (fun N ↦ (n N : ℝ) / (N_dim N : ℝ)) atTop (𝓝 ρ))
    (A_tilde : (N : ℕ) → Ω → Matrix (Fin (n N)) (Fin (N_dim N)) ℝ)
    (hA : ∀ N, IsIndependentMeasurementMatrix P α M_bd (A_tilde N))
    (M_hist : (N : ℕ) → Matrix (Fin (n N)) (Fin t) ℝ) {G_M : Matrix (Fin t) (Fin t) ℝ}
    (hG_M : Tendsto (fun N ↦ gramMatrix (M_hist N)) atTop (𝓝 G_M))
    (hG_M_unit : IsUnit G_M.det)
    (q_perp : (N : ℕ) → Fin (N_dim N) → ℝ)
    (hq_bdd : ∀ᶠ N in atTop, vecInner (q_perp N) (q_perp N) ≤ C_q) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ vecSecondMoment
      ((colProj (M_hist N)).mulVec ((A_tilde N ω).mulVec (q_perp N)))) atTop (𝓝 0) :=
  (ae_all_iff.mpr fun r ↦ ae_tendsto_vecInner_mulVec_zero hρ hα hc₀ hn_lin hratio A_tilde hA
    (fun N i ↦ M_hist N i r) q_perp
    (eventually_vecInner_col_le_of_tendsto_gramMatrix hG_M r) hq_bdd).mono fun _ hω ↦
    tendsto_vecSecondMoment_colProj_mulVec_zero
      (eventually_pos_of_lin hc₀ hn_lin) hG_M hG_M_unit hω

/-- Almost sure vanishing of `vecMean` and `vecVariance` for
`(colProj (M_hist N)).mulVec ((A_tilde N ω).mulVec (q_perp N))`. -/
theorem ae_tendsto_vecMean_and_vecVariance_colProj_mulVec_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {t : ℕ} {n N_dim : ℕ → ℕ} {ρ α M_bd C_q c₀ : ℝ}
    (hρ : 0 < ρ) (hα : 1 < α) (hc₀ : 0 < c₀)
    (hn_lin : ∀ᶠ N : ℕ in atTop, c₀ * (N : ℝ) ≤ (n N : ℝ))
    (hratio : Tendsto (fun N ↦ (n N : ℝ) / (N_dim N : ℝ)) atTop (𝓝 ρ))
    (A_tilde : (N : ℕ) → Ω → Matrix (Fin (n N)) (Fin (N_dim N)) ℝ)
    (hA : ∀ N, IsIndependentMeasurementMatrix P α M_bd (A_tilde N))
    (M_hist : (N : ℕ) → Matrix (Fin (n N)) (Fin t) ℝ) {G_M : Matrix (Fin t) (Fin t) ℝ}
    (hG_M : Tendsto (fun N ↦ gramMatrix (M_hist N)) atTop (𝓝 G_M))
    (hG_M_unit : IsUnit G_M.det)
    (q_perp : (N : ℕ) → Fin (N_dim N) → ℝ)
    (hq_bdd : ∀ᶠ N in atTop, vecInner (q_perp N) (q_perp N) ≤ C_q) :
    ∀ᵐ ω ∂P,
      Tendsto (fun N ↦ vecMean
        ((colProj (M_hist N)).mulVec ((A_tilde N ω).mulVec (q_perp N)))) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ vecVariance
        ((colProj (M_hist N)).mulVec ((A_tilde N ω).mulVec (q_perp N)))) atTop (𝓝 0) :=
  (ae_tendsto_vecSecondMoment_colProj_mulVec_zero hρ hα hc₀ hn_lin hratio A_tilde hA M_hist
    hG_M hG_M_unit q_perp hq_bdd).mono fun _ h2 ↦
    ⟨tendsto_vecMean_zero_of_tendsto_vecSecondMoment_zero h2,
      tendsto_vecVariance_zero_of_tendsto_vecSecondMoment_zero h2⟩

/-- Almost sure vanishing of `vecSecondMoment ((colProj (Q N)).mulVec ((A_tilde N ω)ᵀ.mulVec
(m_perp N)))` for independent measurement matrices `A_tilde ∈ I` (`α > 1`). -/
theorem ae_tendsto_vecSecondMoment_colProj_transpose_mulVec_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {t : ℕ} {n N_dim : ℕ → ℕ} {ρ α M_bd C_m c₀ : ℝ}
    (hρ : 0 < ρ) (hα : 1 < α) (hc₀ : 0 < c₀)
    (hn_lin : ∀ᶠ N : ℕ in atTop, c₀ * (N : ℝ) ≤ (n N : ℝ))
    (hratio : Tendsto (fun N ↦ (n N : ℝ) / (N_dim N : ℝ)) atTop (𝓝 ρ))
    (A_tilde : (N : ℕ) → Ω → Matrix (Fin (n N)) (Fin (N_dim N)) ℝ)
    (hA : ∀ N, IsIndependentMeasurementMatrix P α M_bd (A_tilde N))
    (Q_hist : (N : ℕ) → Matrix (Fin (N_dim N)) (Fin t) ℝ) {G_Q : Matrix (Fin t) (Fin t) ℝ}
    (hG_Q : Tendsto (fun N ↦ gramMatrix (Q_hist N)) atTop (𝓝 G_Q))
    (hG_Q_unit : IsUnit G_Q.det)
    (m_perp : (N : ℕ) → Fin (n N) → ℝ)
    (hm_bdd : ∀ᶠ N in atTop, vecInner (m_perp N) (m_perp N) ≤ C_m) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ vecSecondMoment
      ((colProj (Q_hist N)).mulVec ((A_tilde N ω)ᵀ.mulVec (m_perp N)))) atTop (𝓝 0) :=
  (ae_all_iff.mpr fun r ↦ ae_tendsto_vecInner_transpose_mulVec_zero hρ hα hc₀ hn_lin hratio
    A_tilde hA m_perp (fun N i ↦ Q_hist N i r) hm_bdd
    (eventually_vecInner_col_le_of_tendsto_gramMatrix hG_Q r)).mono fun _ hω ↦
    tendsto_vecSecondMoment_colProj_mulVec_zero (eventually_pos_of_ratio hρ hratio) hG_Q
      hG_Q_unit hω

/-- Almost sure vanishing of `vecMean` and `vecVariance` for
`(colProj (Q_hist N)).mulVec ((A_tilde N ω)ᵀ.mulVec (m_perp N))`. -/
theorem ae_tendsto_vecMean_and_vecVariance_colProj_transpose_mulVec_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {t : ℕ} {n N_dim : ℕ → ℕ} {ρ α M_bd C_m c₀ : ℝ}
    (hρ : 0 < ρ) (hα : 1 < α) (hc₀ : 0 < c₀)
    (hn_lin : ∀ᶠ N : ℕ in atTop, c₀ * (N : ℝ) ≤ (n N : ℝ))
    (hratio : Tendsto (fun N ↦ (n N : ℝ) / (N_dim N : ℝ)) atTop (𝓝 ρ))
    (A_tilde : (N : ℕ) → Ω → Matrix (Fin (n N)) (Fin (N_dim N)) ℝ)
    (hA : ∀ N, IsIndependentMeasurementMatrix P α M_bd (A_tilde N))
    (Q_hist : (N : ℕ) → Matrix (Fin (N_dim N)) (Fin t) ℝ) {G_Q : Matrix (Fin t) (Fin t) ℝ}
    (hG_Q : Tendsto (fun N ↦ gramMatrix (Q_hist N)) atTop (𝓝 G_Q))
    (hG_Q_unit : IsUnit G_Q.det)
    (m_perp : (N : ℕ) → Fin (n N) → ℝ)
    (hm_bdd : ∀ᶠ N in atTop, vecInner (m_perp N) (m_perp N) ≤ C_m) :
    ∀ᵐ ω ∂P,
      Tendsto (fun N ↦ vecMean
        ((colProj (Q_hist N)).mulVec ((A_tilde N ω)ᵀ.mulVec (m_perp N)))) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ vecVariance
        ((colProj (Q_hist N)).mulVec ((A_tilde N ω)ᵀ.mulVec (m_perp N)))) atTop (𝓝 0) :=
  (ae_tendsto_vecSecondMoment_colProj_transpose_mulVec_zero hρ hα hc₀ hn_lin hratio A_tilde hA
    Q_hist hG_Q hG_Q_unit m_perp hm_bdd).mono fun _ h2 ↦
    ⟨tendsto_vecMean_zero_of_tendsto_vecSecondMoment_zero h2,
      tendsto_vecVariance_zero_of_tendsto_vecSecondMoment_zero h2⟩

/-! ### Part D: Onsager Cancellation Limits, Stein Bridge, and Stability Counterexample -/

private theorem vecInner_projPerp_eq {m t : ℕ} (v : Fin m → ℝ)
    (H : Matrix (Fin m) (Fin t) ℝ) (u : Fin m → ℝ) :
    vecInner v (projPerp H u) =
      vecInner v u - ∑ r : Fin t, projCoeffs H u r * vecInner v (fun i ↦ H i r) := by
  have hpar : projPar H u = fun i ↦ ∑ r : Fin t, (projCoeffs H u r • fun j ↦ H j r) i := by
    ext i; simp [projPar_def]
  rw [projPerp_def, vecInner_sub_right, hpar, vecInner_sum_right]
  congr 1; exact Finset.sum_congr rfl fun r _ ↦ vecInner_smul_right _ _ _

/-- Exact Onsager cancellation limit for the measurement-domain residual coefficient vector
(`Step 3a`). -/
theorem tendsto_onsagerB_coeff_zero {t : ℕ} {n N_dim : ℕ → ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (hratio : Tendsto (fun N ↦ (n N : ℝ) / (N_dim N : ℝ)) atTop (𝓝 ρ))
    {M : (N : ℕ) → Matrix (Fin (n N)) (Fin (t + 1)) ℝ}
    {G_M : Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ}
    (hG_M : Tendsto (fun N ↦ gramMatrix (M N)) atTop (𝓝 G_M)) (hG_M_unit : IsUnit G_M.det)
    (Q : (N : ℕ) → Matrix (Fin (N_dim N)) (Fin (t + 1)) ℝ)
    (q_next : (N : ℕ) → Fin (N_dim N) → ℝ)
    (h : (N : ℕ) → Fin (t + 1) → Fin (N_dim N) → ℝ)
    (lam : ℕ → ℕ → ℝ) (lam_lim : ℕ → ℝ) (β_lim : Fin (t + 1) → ℝ)
    (hβ : ∀ r : Fin (t + 1),
      Tendsto (fun N ↦ projCoeffs (Q N) (q_next N) r) atTop (𝓝 (β_lim r)))
    (hlam : ∀ r : ℕ, 1 ≤ r → r ≤ t + 1 → Tendsto (fun N ↦ lam N r) atTop (𝓝 (lam_lim r)))
    (hq0 : ∀ s : Fin (t + 1),
      Tendsto (fun N ↦ vecInner (h N s) (fun i ↦ Q N i 0)) atTop (𝓝 0))
    (hqr : ∀ s : Fin (t + 1), ∀ r : Fin t,
      Tendsto (fun N ↦ vecInner (h N s) (fun i ↦ Q N i r.succ)) atTop
        (𝓝 (ρ * lam_lim (r.val + 1) * G_M s r.castSucc)))
    (hq_next : ∀ s : Fin (t + 1),
      Tendsto (fun N ↦ vecInner (h N s) (q_next N)) atTop
        (𝓝 (ρ * lam_lim (t + 1) * G_M s (Fin.last t)))) :
    Tendsto (fun N ↦
      ((N_dim N : ℝ) / (n N : ℝ)) • ((gramMatrix (M N))⁻¹.mulVec
        (fun s ↦ vecInner (h N s) (projPerp (Q N) (q_next N)))) +
      fun s : Fin (t + 1) ↦
        if hs : s.val < t then
          projCoeffs (Q N) (q_next N) ⟨s.val + 1, Nat.succ_lt_succ hs⟩ * lam N (s.val + 1)
        else -(lam N (t + 1))) atTop (𝓝 0) := by
  let w : Fin (t + 1) → ℝ := fun j ↦ Fin.lastCases (ρ * lam_lim (t + 1))
    (fun r : Fin t ↦ -(ρ * β_lim r.succ * lam_lim (r.val + 1))) j
  have hinner_lim : Tendsto (fun N s ↦ vecInner (h N s) (projPerp (Q N) (q_next N))) atTop
      (𝓝 (G_M.mulVec w)) := by
    refine tendsto_pi_nhds.mpr fun s ↦ ?_
    simp_rw [vecInner_projPerp_eq, Fin.sum_univ_succ]
    have h0 : Tendsto (fun N ↦
        projCoeffs (Q N) (q_next N) 0 * vecInner (h N s) (fun i ↦ Q N i 0)) atTop (𝓝 0) := by
      simpa using (hβ 0).mul (hq0 s)
    have hcomb := (hq_next s).sub (h0.add
      (tendsto_finsetSum Finset.univ fun r _ ↦ (hβ r.succ).mul (hqr s r)))
    have hlim_eq : ρ * lam_lim (t + 1) * G_M s (Fin.last t) -
        (0 + ∑ r : Fin t, β_lim r.succ * (ρ * lam_lim (r.val + 1) * G_M s r.castSucc)) =
        G_M.mulVec w s := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
      simp only [w, Fin.lastCases_last, Fin.lastCases_castSucc, zero_add, sub_eq_add_neg]
      rw [add_comm]; congr 1
      · rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun r _ ↦ by ring
      · ring
    exact hlim_eq ▸ hcomb
  have hratio_inv : Tendsto (fun N ↦ (N_dim N : ℝ) / (n N : ℝ)) atTop (𝓝 ρ⁻¹) := by
    simpa only [inv_div] using hratio.inv₀ hρ.ne'
  have hleft : Tendsto (fun N ↦ ((N_dim N : ℝ) / (n N : ℝ)) •
      ((gramMatrix (M N))⁻¹.mulVec (fun s ↦ vecInner (h N s) (projPerp (Q N) (q_next N)))))
      atTop (𝓝 (ρ⁻¹ • w)) := by
    have hmul := (Continuous.matrix_mulVec continuous_fst continuous_snd).tendsto
      (G_M⁻¹, G_M.mulVec w) |>.comp
        ((tendsto_matrix_inv_of_isUnit_det hG_M hG_M_unit).prodMk_nhds hinner_lim)
    have hid : G_M⁻¹.mulVec (G_M.mulVec w) = w := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hG_M_unit, Matrix.one_mulVec]
    rw [hid] at hmul; exact hratio_inv.smul hmul
  have hcM : Tendsto (fun N (s : Fin (t + 1)) ↦
      if hs : s.val < t then
        projCoeffs (Q N) (q_next N) ⟨s.val + 1, Nat.succ_lt_succ hs⟩ * lam N (s.val + 1)
      else -(lam N (t + 1))) atTop (𝓝 (-(ρ⁻¹ • w))) := by
    refine tendsto_pi_nhds.mpr fun s ↦ ?_
    by_cases hs : s.val < t
    · simp only [hs, ↓reduceDIte, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      have hw_s : w s = -(ρ * β_lim ⟨s.val + 1, Nat.succ_lt_succ hs⟩ * lam_lim (s.val + 1)) := by
        refine (congrArg w (Fin.ext rfl : s = (⟨s.val, hs⟩ : Fin t).castSucc)).trans ?_
        simp only [w, Fin.lastCases_castSucc, Fin.succ_mk]
      have hl : -(ρ⁻¹ * -(ρ * β_lim ⟨s.val + 1, Nat.succ_lt_succ hs⟩ * lam_lim (s.val + 1))) =
          β_lim ⟨s.val + 1, Nat.succ_lt_succ hs⟩ * lam_lim (s.val + 1) := by field_simp [hρ.ne']
      rw [hw_s, hl]
      exact (hβ ⟨s.val + 1, Nat.succ_lt_succ hs⟩).mul (hlam (s.val + 1) (by omega) (by omega))
    · simp only [hs, ↓reduceDIte, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      have hw_s : w s = ρ * lam_lim (t + 1) := by
        refine (congrArg w (Fin.ext (by simp only [Fin.val_last]; have := s.isLt; omega) :
          s = Fin.last t)).trans ?_
        simp only [w, Fin.lastCases_last]
      rw [hw_s, show -(ρ⁻¹ * (ρ * lam_lim (t + 1))) = -(lam_lim (t + 1)) by field_simp [hρ.ne']]
      exact (hlam (t + 1) (by omega) le_rfl).neg
  simpa only [add_neg_cancel] using hleft.add hcM

/-- Exact Onsager cancellation limit for the signal-domain residual coefficient vector
(`Step 2a` at `t = 0` and `Step 4a` for general `t`). -/
theorem tendsto_onsagerH_coeff_zero {t : ℕ} {n N_dim : ℕ → ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (hratio : Tendsto (fun N ↦ (n N : ℝ) / (N_dim N : ℝ)) atTop (𝓝 ρ))
    (M : (N : ℕ) → Matrix (Fin (n N)) (Fin t) ℝ)
    {Q : (N : ℕ) → Matrix (Fin (N_dim N)) (Fin (t + 1)) ℝ}
    {G_Q : Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ}
    (hG_Q : Tendsto (fun N ↦ gramMatrix (Q N)) atTop (𝓝 G_Q)) (hG_Q_unit : IsUnit G_Q.det)
    (m_next : (N : ℕ) → Fin (n N) → ℝ)
    (b : (N : ℕ) → Fin (t + 1) → Fin (n N) → ℝ)
    (xi : ℕ → ℕ → ℝ) (xi_lim : ℕ → ℝ) (ζ_lim : Fin t → ℝ)
    (hζ : ∀ s : Fin t,
      Tendsto (fun N ↦ projCoeffs (M N) (m_next N) s) atTop (𝓝 (ζ_lim s)))
    (hxi : ∀ s : ℕ, s ≤ t → Tendsto (fun N ↦ xi N s) atTop (𝓝 (xi_lim s)))
    (hbs : ∀ r : Fin (t + 1), ∀ s : Fin t,
      Tendsto (fun N ↦ vecInner (b N r) (fun i ↦ M N i s)) atTop
        (𝓝 (ρ⁻¹ * xi_lim s.val * G_Q r s.castSucc)))
    (hbm_next : ∀ r : Fin (t + 1),
      Tendsto (fun N ↦ vecInner (b N r) (m_next N)) atTop
        (𝓝 (ρ⁻¹ * xi_lim t * G_Q r (Fin.last t)))) :
    Tendsto (fun N ↦
      ((n N : ℝ) / (N_dim N : ℝ)) • ((gramMatrix (Q N))⁻¹.mulVec
        (fun r ↦ vecInner (b N r) (projPerp (M N) (m_next N)))) +
      fun r : Fin (t + 1) ↦
        if hr : r.val < t then projCoeffs (M N) (m_next N) ⟨r.val, hr⟩ * xi N r.val
        else -(xi N t)) atTop (𝓝 0) := by
  let w : Fin (t + 1) → ℝ := fun k ↦ Fin.lastCases (ρ⁻¹ * xi_lim t)
    (fun s : Fin t ↦ -(ρ⁻¹ * ζ_lim s * xi_lim s.val)) k
  have hinner_lim : Tendsto (fun N r ↦ vecInner (b N r) (projPerp (M N) (m_next N))) atTop
      (𝓝 (G_Q.mulVec w)) := by
    refine tendsto_pi_nhds.mpr fun r ↦ ?_
    simp_rw [vecInner_projPerp_eq]
    have hcomb := (hbm_next r).sub
      (tendsto_finsetSum Finset.univ fun s _ ↦ (hζ s).mul (hbs r s))
    have hlim_eq : ρ⁻¹ * xi_lim t * G_Q r (Fin.last t) -
        ∑ s : Fin t, ζ_lim s * (ρ⁻¹ * xi_lim s.val * G_Q r s.castSucc) = G_Q.mulVec w r := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
      simp only [w, Fin.lastCases_last, Fin.lastCases_castSucc, sub_eq_add_neg]
      rw [add_comm]; congr 1
      · rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun s _ ↦ by ring
      · ring
    exact hlim_eq ▸ hcomb
  have hleft : Tendsto (fun N ↦ ((n N : ℝ) / (N_dim N : ℝ)) •
      ((gramMatrix (Q N))⁻¹.mulVec (fun r ↦ vecInner (b N r) (projPerp (M N) (m_next N)))))
      atTop (𝓝 (ρ • w)) := by
    have hmul := (Continuous.matrix_mulVec continuous_fst continuous_snd).tendsto
      (G_Q⁻¹, G_Q.mulVec w) |>.comp
        ((tendsto_matrix_inv_of_isUnit_det hG_Q hG_Q_unit).prodMk_nhds hinner_lim)
    have hid : G_Q⁻¹.mulVec (G_Q.mulVec w) = w := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hG_Q_unit, Matrix.one_mulVec]
    rw [hid] at hmul; exact hratio.smul hmul
  have hcQ : Tendsto (fun N (r : Fin (t + 1)) ↦
      if hr : r.val < t then projCoeffs (M N) (m_next N) ⟨r.val, hr⟩ * xi N r.val
      else -(xi N t)) atTop (𝓝 (-(ρ • w))) := by
    refine tendsto_pi_nhds.mpr fun r ↦ ?_
    by_cases hr : r.val < t
    · simp only [hr, ↓reduceDIte, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      have hw_r : w r = -(ρ⁻¹ * ζ_lim ⟨r.val, hr⟩ * xi_lim r.val) := by
        refine (congrArg w (Fin.ext rfl : r = (⟨r.val, hr⟩ : Fin t).castSucc)).trans ?_
        simp only [w, Fin.lastCases_castSucc]
      rw [hw_r, show -(ρ * -(ρ⁻¹ * ζ_lim ⟨r.val, hr⟩ * xi_lim r.val)) =
        ζ_lim ⟨r.val, hr⟩ * xi_lim r.val by field_simp [hρ.ne']]
      exact (hζ ⟨r.val, hr⟩).mul (hxi r.val hr.le)
    · simp only [hr, ↓reduceDIte, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      have hw_r : w r = ρ⁻¹ * xi_lim t := by
        refine (congrArg w (Fin.ext (by simp only [Fin.val_last]; have := r.isLt; omega) :
          r = Fin.last t)).trans ?_
        simp only [w, Fin.lastCases_last]
      rw [hw_r, show -(ρ * (ρ⁻¹ * xi_lim t)) = -(xi_lim t) by field_simp [hρ.ne']]
      exact (hxi t le_rfl).neg
  simpa only [add_neg_cancel] using hleft.add hcQ

/-- Gaussian Stein covariance-cancellation bridge for
`(x, w) ~ (multivariateGaussian 0 S).prod μ` with `S.PosSemidef`. -/
theorem stein_gaussian_cov_onsager {t : ℕ} {S : Matrix (Fin t) (Fin t) ℝ} (hS : S.PosSemidef)
    (r s : Fin t) {μ : Measure ℝ}
    (hμ : ∀ ψ : (Fin 1 → ℝ) → ℝ, IsControlledFunction ψ → Measurable ψ →
      Integrable (fun w : ℝ ↦ ψ ![w]) μ)
    {φ : ℝ → ℝ → ℝ}
    (hφ_diff : ∀ w : ℝ, Differentiable ℝ (fun z ↦ φ z w))
    (hφ_ctrl : IsControlledFunction (fun v : Fin 2 → ℝ ↦ φ (v 0) (v 1)))
    (hφ_meas : Measurable (fun v : Fin 2 → ℝ ↦ φ (v 0) (v 1)))
    (hφ'_ctrl : IsControlledFunction (fun v : Fin 2 → ℝ ↦ deriv (fun z ↦ φ z (v 1)) (v 0)))
    (hφ'_meas : Measurable (fun v : Fin 2 → ℝ ↦ deriv (fun z ↦ φ z (v 1)) (v 0))) :
    ∫ p : EuclideanSpace ℝ (Fin t) × ℝ,
        (p.1 r) * φ (p.1 s) p.2 ∂((multivariateGaussian 0 S).prod μ) =
      S r s * ∫ p : EuclideanSpace ℝ (Fin t) × ℝ,
        deriv (fun z ↦ φ z p.2) (p.1 s) ∂((multivariateGaussian 0 S).prod μ) := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_integrable_controlled_1d hμ
  let L₁ : (Fin (t + 1) → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v ↦ ![v s.castSucc, v (Fin.last t)]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp }
  let L₂ : (Fin t → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v ↦ ![v s, 0]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp }
  have hmL₁ : Measurable (fun v : Fin (t + 1) → ℝ ↦ ![v s.castSucc, v (Fin.last t)]) :=
    measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> simpa using measurable_pi_apply _
  have hint_lhs : Integrable (fun p : EuclideanSpace ℝ (Fin t) × ℝ ↦
      (p.1 r) * φ (p.1 s) p.2) ((multivariateGaussian 0 S).prod μ) := by
    have hctrl : IsControlledFunction
        (fun v : Fin (t + 1) → ℝ ↦ v r.castSucc * φ (v s.castSucc) (v (Fin.last t))) :=
      (isControlledFunction_apply r.castSucc).mul
        (by simpa [L₁, Matrix.cons_val_zero, Matrix.cons_val_one] using hφ_ctrl.comp_linearMap L₁)
    simpa [Fin.snoc_castSucc, Fin.snoc_last] using hctrl.integrable_multivariateGaussian_prod
      ((measurable_pi_apply r.castSucc).mul (hφ_meas.comp hmL₁)) 0 S hμ
  have hint_rhs : Integrable (fun p : EuclideanSpace ℝ (Fin t) × ℝ ↦
      deriv (fun z ↦ φ z p.2) (p.1 s)) ((multivariateGaussian 0 S).prod μ) := by
    have hctrl : IsControlledFunction
        (fun v : Fin (t + 1) → ℝ ↦ deriv (fun z ↦ φ z (v (Fin.last t))) (v s.castSucc)) := by
      simpa [L₁, Matrix.cons_val_zero, Matrix.cons_val_one] using hφ'_ctrl.comp_linearMap L₁
    simpa [Fin.snoc_castSucc, Fin.snoc_last] using
      hctrl.integrable_multivariateGaussian_prod (hφ'_meas.comp hmL₁) 0 S hμ
  rw [integral_prod_symm _ hint_lhs, integral_prod_symm _ hint_rhs, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  have hmL₂ : Measurable (fun v : Fin t → ℝ ↦ ![v s, w]) :=
    measurable_pi_iff.mpr fun i ↦ by
      fin_cases i
      · simpa using measurable_pi_apply s
      · exact measurable_const
  have hf_ctrl : IsControlledFunction (fun v : Fin t → ℝ ↦ φ (v s) w) := by
    simpa [L₂] using hφ_ctrl.comp_linearMap_add_const L₂ ![0, w]
  have hdf_ctrl : IsControlledFunction (fun v : Fin t → ℝ ↦ deriv (fun z ↦ φ z w) (v s)) := by
    simpa [L₂] using hφ'_ctrl.comp_linearMap_add_const L₂ ![0, w]
  exact stein_lemma_multivariateGaussian hS r s (hφ_diff w)
    (hf_ctrl.integrable_multivariateGaussian (hφ_meas.comp hmL₂) 0 S)
    (((isControlledFunction_apply r).mul hf_ctrl).integrable_multivariateGaussian
      ((measurable_pi_apply r).mul (hφ_meas.comp hmL₂)) 0 S)
    (hdf_ctrl.integrable_multivariateGaussian (hφ'_meas.comp hmL₂) 0 S)

/-- Stability of order-2 pseudo-Lipschitz empirical averages under perturbations whose coordinate
second moments vanish. -/
theorem tendsto_avg_pseudoLipschitz_two_sub_zero {d : ℕ} {m : ℕ → ℕ}
    {φ : (Fin d → ℝ) → ℝ} (hφ : IsPseudoLipschitz 2 φ)
    (u δ : (N : ℕ) → Fin (m N) → Fin d → ℝ)
    (hm : ∀ᶠ N in atTop, 0 < m N)
    (hu : ∃ C : ℝ, ∀ᶠ N in atTop, (m N : ℝ)⁻¹ * ∑ i : Fin (m N), (vecL2Norm (u N i)) ^ 2 ≤ C)
    (hδ : ∀ k : Fin d, Tendsto (fun N ↦ vecSecondMoment (fun i ↦ δ N i k)) atTop (𝓝 0)) :
    Tendsto (fun N ↦ (m N : ℝ)⁻¹ * ∑ i : Fin (m N), (φ (u N i + δ N i) - φ (u N i)))
      atTop (𝓝 0) := by
  rcases hφ with ⟨_, L, hL, hlip⟩
  rcases hu with ⟨C, hC⟩
  let C' : ℝ := max C 0
  have hC' : 0 ≤ C' := le_max_right C 0
  let D (N : ℕ) : ℝ := (m N : ℝ)⁻¹ * ∑ i : Fin (m N), (vecL2Norm (δ N i)) ^ 2
  have hD_eq (N : ℕ) : D N = ∑ k : Fin d, vecSecondMoment (fun i ↦ δ N i k) := by
    simp only [D, vecSecondMoment_def, sq_vecL2Norm, Finset.mul_sum]; rw [Finset.sum_comm]
  have hD_lim : Tendsto D atTop (𝓝 0) := by
    change Tendsto (fun N ↦ D N) atTop (𝓝 0)
    simp_rw [hD_eq]; simpa using tendsto_finsetSum Finset.univ fun k _ ↦ hδ k
  have hD_nn (N : ℕ) : 0 ≤ D N :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hbound : ∀ᶠ N in atTop,
      ‖(m N : ℝ)⁻¹ * ∑ i : Fin (m N), (φ (u N i + δ N i) - φ (u N i))‖ ≤
        L * (Real.sqrt (D N) + 2 * Real.sqrt C' * Real.sqrt (D N) + D N) := by
    filter_upwards [hm, hC] with N hmN hCu
    have hm_pos : (0 : ℝ) < m N := Nat.cast_pos.mpr hmN
    have hpt (i : Fin (m N)) : |φ (u N i + δ N i) - φ (u N i)| ≤
        L * (vecL2Norm (δ N i) + 2 * vecL2Norm (u N i) * vecL2Norm (δ N i) +
          (vecL2Norm (δ N i)) ^ 2) := by
      have h1 := hlip (u N i + δ N i) (u N i)
      simp only [show (2 : ℝ) - 1 = 1 from by norm_num, Real.rpow_one, add_sub_cancel_left] at h1
      have h2 : 1 + vecL2Norm (u N i + δ N i) + vecL2Norm (u N i) ≤
          1 + 2 * vecL2Norm (u N i) + vecL2Norm (δ N i) := by
        linarith [vecL2Norm_add_le (u N i) (δ N i)]
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h2 hL.le) (vecL2Norm_nonneg _) |>.trans_eq (by ring))
    have havg_sum : ‖(m N : ℝ)⁻¹ * ∑ i : Fin (m N), (φ (u N i + δ N i) - φ (u N i))‖ ≤
        L * ((m N : ℝ)⁻¹ * ∑ i : Fin (m N), vecL2Norm (δ N i) +
          2 * ((m N : ℝ)⁻¹ * ∑ i : Fin (m N), vecL2Norm (u N i) * vecL2Norm (δ N i)) + D N) := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr hm_pos.le)]
      refine (mul_le_mul_of_nonneg_left
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hpt i))
        (inv_nonneg.mpr hm_pos.le)).trans_eq ?_
      simp only [D, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;>
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hcs1 : (m N : ℝ)⁻¹ * ∑ i : Fin (m N), vecL2Norm (δ N i) ≤ Real.sqrt (D N) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
        (fun _ : Fin (m N) ↦ (1 : ℝ)) (fun i ↦ vecL2Norm (δ N i))
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at h
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, inv_pow]
      calc ((m N : ℝ) ^ 2)⁻¹ * (∑ i : Fin (m N), vecL2Norm (δ N i)) ^ 2
          ≤ ((m N : ℝ) ^ 2)⁻¹ * ((m N : ℝ) * ∑ i : Fin (m N), (vecL2Norm (δ N i)) ^ 2) :=
            mul_le_mul_of_nonneg_left h (by positivity)
        _ = D N := by dsimp [D]; field_simp [hm_pos.ne']
    have hcs2 : (m N : ℝ)⁻¹ * ∑ i : Fin (m N), vecL2Norm (u N i) * vecL2Norm (δ N i) ≤
        Real.sqrt C' * Real.sqrt (D N) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
        (fun i : Fin (m N) ↦ vecL2Norm (u N i)) (fun i ↦ vecL2Norm (δ N i))
      have hu' : (m N : ℝ)⁻¹ * ∑ i : Fin (m N), (vecL2Norm (u N i)) ^ 2 ≤ C' :=
        hCu.trans (le_max_left C 0)
      rw [← Real.sqrt_mul hC']; refine Real.le_sqrt_of_sq_le ?_; rw [mul_pow, inv_pow]
      calc ((m N : ℝ) ^ 2)⁻¹ * (∑ i : Fin (m N), vecL2Norm (u N i) * vecL2Norm (δ N i)) ^ 2
          ≤ ((m N : ℝ) ^ 2)⁻¹ * ((∑ i : Fin (m N), (vecL2Norm (u N i)) ^ 2) *
              ∑ i : Fin (m N), (vecL2Norm (δ N i)) ^ 2) :=
            mul_le_mul_of_nonneg_left h (by positivity)
        _ = ((m N : ℝ)⁻¹ * ∑ i : Fin (m N), (vecL2Norm (u N i)) ^ 2) * D N := by
            dsimp [D]; field_simp [hm_pos.ne']
        _ ≤ C' * D N := mul_le_mul_of_nonneg_right hu' (hD_nn N)
    refine havg_sum.trans (mul_le_mul_of_nonneg_left ?_ hL.le); linarith
  have hsqrt : Tendsto (fun N ↦ Real.sqrt (D N)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hD_lim
  have hlim : Tendsto (fun N ↦ L * (Real.sqrt (D N) + 2 * Real.sqrt C' * Real.sqrt (D N) + D N))
      atTop (𝓝 0) := by
    simpa using (((hsqrt.add (hsqrt.const_mul (2 * Real.sqrt C'))).add hD_lim).const_mul L)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hlim)

/-- Controlled-function counterexample to perturbation stability: there exist a continuous
controlled function `φ`, zero base vectors `u`, `ℓ⁵`-bounded `m` (`α = 3/2`), and scalar
vanishing factors `o N → 0` such that `δ N = o N • m N` has vanishing empirical mean and second
moment yet `(N + 1)⁻¹ ∑ φ (u N i + δ N i) → ∞`. -/
theorem exists_vanishing_perturbation_controlled_diverge :
    let φ : (Fin 1 → ℝ) → ℝ := fun x ↦ Real.exp (|x 0| ^ (3 / 2 : ℝ))
    let u : (N : ℕ) → Fin (N + 1) → Fin 1 → ℝ := fun _ _ _ ↦ 0
    let m : (N : ℕ) → Fin (N + 1) → ℝ :=
      fun N i ↦ if i = 0 then ((N : ℝ) + 1) ^ (1 / 5 : ℝ) else 0
    let o : ℕ → ℝ := fun N ↦ ((N : ℝ) + 1) ^ (-1 / 20 : ℝ)
    let δ : (N : ℕ) → Fin (N + 1) → Fin 1 → ℝ := fun N i _ ↦ o N * m N i
    Continuous φ ∧ IsControlledFunction φ ∧ Tendsto o atTop (𝓝 0) ∧
      (∀ N : ℕ, ((N : ℝ) + 1)⁻¹ * vecLpSum 5 (m N) = 1) ∧
      Tendsto (fun N ↦ vecSecondMoment (fun i ↦ δ N i 0)) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ vecMean (fun i ↦ δ N i 0)) atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹ * ∑ i : Fin (N + 1), φ (u N i + δ N i))
        atTop atTop := by
  intro φ u m o δ
  have hcont : Continuous φ := by dsimp [φ]; fun_prop
  have hctrl : IsControlledFunction φ := by
    refine ⟨1, zero_lt_one, 1, zero_lt_one, 3 / 2, by norm_num, by norm_num, fun x ↦ ?_⟩
    rw [one_mul, one_mul, abs_of_pos (Real.exp_pos _)]
    rw [show vecL2Norm x = |x 0| by
      rw [← Real.sqrt_sq (vecL2Norm_nonneg x), sq_vecL2Norm]; simp [Real.sqrt_sq_eq_abs]]
  have hnat_succ : Tendsto (fun N : ℕ ↦ (N : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have ho : Tendsto o atTop (𝓝 0) := by
    simpa only [Function.comp_def, o, neg_div] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp hnat_succ
  have hm_norm (N : ℕ) : ((N : ℝ) + 1)⁻¹ * vecLpSum 5 (m N) = 1 := by
    have hNp : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    rw [vecLpSum_def, Finset.sum_eq_single 0]
    · simp only [m, ↓reduceIte, abs_of_nonneg (Real.rpow_nonneg hNp.le _),
        ← Real.rpow_mul hNp.le, show (1 / 5 : ℝ) * 5 = 1 by norm_num, Real.rpow_one]
      exact inv_mul_cancel₀ hNp.ne'
    · intro i _ hi; simp [m, hi]
    · simp
  have hδ_val (N : ℕ) : δ N 0 0 = ((N : ℝ) + 1) ^ (3 / 20 : ℝ) := by
    have hNp : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    simp only [δ, o, m, ↓reduceIte]; rw [← Real.rpow_add hNp]; norm_num
  have hsec : Tendsto (fun N ↦ vecSecondMoment (fun i ↦ δ N i 0)) atTop (𝓝 0) := by
    have hrew (N : ℕ) : vecSecondMoment (fun i ↦ δ N i 0) = ((N : ℝ) + 1) ^ (-(7 / 10 : ℝ)) := by
      have hNp : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      rw [vecSecondMoment_def, Finset.sum_eq_single 0]
      · push_cast
        rw [hδ_val N, ← Real.rpow_two, ← Real.rpow_mul hNp.le,
          show ((N : ℝ) + 1)⁻¹ = ((N : ℝ) + 1) ^ (-1 : ℝ) from (Real.rpow_neg_one _).symm,
          ← Real.rpow_add hNp]
        norm_num
      · intro i _ hi; simp [δ, m, hi]
      · simp
    simp_rw [hrew]
    simpa only [Function.comp_def] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 10)).comp hnat_succ
  have hmean : Tendsto (fun N ↦ vecMean (fun i ↦ δ N i 0)) atTop (𝓝 0) := by
    have hrew (N : ℕ) : vecMean (fun i ↦ δ N i 0) = ((N : ℝ) + 1) ^ (-(17 / 20 : ℝ)) := by
      have hNp : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      rw [vecMean_def, Finset.sum_eq_single 0]
      · push_cast
        rw [hδ_val N,
          show ((N : ℝ) + 1)⁻¹ = ((N : ℝ) + 1) ^ (-1 : ℝ) from (Real.rpow_neg_one _).symm,
          ← Real.rpow_add hNp]
        norm_num
      · intro i _ hi; simp [δ, m, hi]
      · simp
    simp_rw [hrew]
    simpa only [Function.comp_def] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 17 / 20)).comp hnat_succ
  have hdiv : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹ * ∑ i : Fin (N + 1), φ (u N i + δ N i))
      atTop atTop := by
    have hlower (N : ℕ) : ((N : ℝ) + 1) ^ (1 / 8 : ℝ) / 120 ≤
        ((N : ℝ) + 1)⁻¹ * ∑ i : Fin (N + 1), φ (u N i + δ N i) := by
      have hNp : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      let y : ℝ := ((N : ℝ) + 1) ^ (9 / 40 : ℝ)
      have hy : 0 ≤ y := Real.rpow_nonneg hNp.le _
      have hpow5 : y ^ 5 / 120 ≤ Real.exp y := by
        simpa [Nat.factorial] using Real.pow_div_factorial_le_exp y hy 5
      have hy_pow : y ^ 5 = ((N : ℝ) + 1) * ((N : ℝ) + 1) ^ (1 / 8 : ℝ) := by
        dsimp [y]
        rw [← Real.rpow_natCast (((N : ℝ) + 1) ^ (9 / 40 : ℝ)) 5, ← Real.rpow_mul hNp.le]
        conv_rhs => lhs; rw [← Real.rpow_one ((N : ℝ) + 1)]
        rw [← Real.rpow_add hNp]; norm_num
      have hterm0 : φ (u N 0 + δ N 0) = Real.exp y := by
        simp only [φ, Pi.add_apply, u, zero_add, hδ_val N]
        rw [abs_of_nonneg (Real.rpow_nonneg hNp.le _), ← Real.rpow_mul hNp.le]
        norm_num [y]
      have hle_sum : Real.exp y ≤ ∑ i : Fin (N + 1), φ (u N i + δ N i) := by
        rw [← hterm0]
        dsimp only [φ]
        exact Finset.single_le_sum
          (f := fun i : Fin (N + 1) ↦ Real.exp (|(u N i + δ N i) 0| ^ (3 / 2 : ℝ)))
          (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ (0 : Fin (N + 1)))
      calc ((N : ℝ) + 1) ^ (1 / 8 : ℝ) / 120
          = ((N : ℝ) + 1)⁻¹ * (y ^ 5 / 120) := by rw [hy_pow]; field_simp [hNp.ne']
        _ ≤ ((N : ℝ) + 1)⁻¹ * Real.exp y :=
          mul_le_mul_of_nonneg_left hpow5 (inv_nonneg.mpr hNp.le)
        _ ≤ ((N : ℝ) + 1)⁻¹ * ∑ i : Fin (N + 1), φ (u N i + δ N i) :=
          mul_le_mul_of_nonneg_left hle_sum (inv_nonneg.mpr hNp.le)
    have hlim_low : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) ^ (1 / 8 : ℝ) / 120) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hnat_succ).atTop_div_const
        (by norm_num)
    exact tendsto_atTop_mono hlower hlim_low
  exact ⟨hcont, hctrl, ho, hm_norm, hsec, hmean, hdiv⟩

end

end Papers.arxiv_2305_08754
