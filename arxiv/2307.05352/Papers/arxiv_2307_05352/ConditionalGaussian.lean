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

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2307_05352.Defs

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Complex.Euclidean.Matrix
import TauCeti.Probability.Distributions.Gaussian.Independence
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Conditional Gaussian LMMSE Derivation, Tower Expectation, and Monte Carlo Estimators

Formalizes Section III-A, the `VAE-real` observation law in
Section III-C, and the Appendix A conditional LMMSE derivation of `arXiv:2307.05352v3`.

## Main declarations

- `Papers.arxiv_2307_05352.comap_obs_le_comap_latent_obs`,
  `Papers.arxiv_2307_05352.condExp_signal_eq_tower`: law of total expectation (`eq:total_exp`)
  relating `P[h | σ(y)]` and `P[P[h | σ(z, y)] | σ(y)]`.
- `Papers.arxiv_2307_05352.jointPrecisionBlock`, `Papers.arxiv_2307_05352.jointCovBlock`,
  `Papers.arxiv_2307_05352.jointPrecisionBlock_mul_jointCovBlock`,
  `Papers.arxiv_2307_05352.jointCovBlock_mul_jointPrecisionBlock`,
  `Papers.arxiv_2307_05352.inv_jointPrecisionBlock`,
  `Papers.arxiv_2307_05352.posDef_jointCovBlock`,
  `Papers.arxiv_2307_05352.jointPrecisionBlock_quadForm_re`,
  `Papers.arxiv_2307_05352.properComplexGaussianPDFReal_obs_mul_prior_eq_joint`,
  `Papers.arxiv_2307_05352.posDef_infoPrecision`,
  `Papers.arxiv_2307_05352.properComplexGaussianPDFReal_obs_mul_prior_eq_marginal_mul_post`,
  `Papers.arxiv_2307_05352.posDef_obsCov`,
  `Papers.arxiv_2307_05352.info_gain_eq_condLmmseGain`,
  `Papers.arxiv_2307_05352.condLmmseInfo_eq_condLmmse`: Appendix A derivation from the joint
  `(y, h)` Gaussian density to the information-form posterior mean (`eq:app-lmmse-init`) and
  Woodbury push-through equivalence (`eq:lmmse-vae`).
- `Papers.arxiv_2307_05352.indepFun_wienerResidual_obs`,
  `Papers.arxiv_2307_05352.integral_wienerResidual_eq_zero`,
  `Papers.arxiv_2307_05352.condExp_fixed_complexGaussian_eq_condLmmse`,
  `Papers.arxiv_2307_05352.condExp_signal_given_latent_obs`,
  `Papers.arxiv_2307_05352.condExp_signal_given_obs_eq_condExp_condLmmse`: conditional
  expectation `P[h | σ(z, y)] =ᵐ[P] t_θ(z, y)` and tower identity for general positive-semidefinite
  decoder covariances `C_θ(z)`.
- `Papers.arxiv_2307_05352.vaeReal_obs_condLaw`,
  `Papers.arxiv_2307_05352.reparameterizeLatent_zero`,
  `Papers.arxiv_2307_05352.mcVaeEstimator_one_zero_noise`,
  `Papers.arxiv_2307_05352.integral_mcVaeEstimator_eq`,
  `Papers.arxiv_2307_05352.integral_norm_mcVaeEstimator_sub_sq_eq`: `VAE-real` conditional
  observation law, single-sample zero-noise MAP-VAE specialization (`eq:vae-estimator-mu`), and
  unbiasedness plus `O(1/K)` mean-square convergence of `mcVaeEstimator` (`eq:vae-estimator`).

## Source correspondence

- `content/model.tex` (`\label{eq:total_exp}`, lines 140–151): tower expectation,
  conditional LMMSE, Monte Carlo and MAP-VAE estimators, and `VAE-real` observation moments.
- `content/app.tex`: joint precision
  and covariance block matrices, joint/conditional complex Gaussian densities, and Woodbury
  push-through equivalence.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_05352

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace Matrix

/-! ### 1. Law of Total Expectation (`eq:total_exp`) -/

/-- The observation pullback `σ(y)` is a sub-σ-algebra of `σ(z, y)`. -/
theorem comap_obs_le_comap_latent_obs {Ω α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (z : Ω → α) (y : Ω → β) :
    MeasurableSpace.comap y inferInstance ≤
      MeasurableSpace.comap (fun ω ↦ (z ω, y ω)) inferInstance := by
  have hy_eq : y = Prod.snd ∘ fun ω ↦ (z ω, y ω) := rfl
  rw [hy_eq, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono measurable_snd.comap_le

/-- Law of total expectation (`eq:total_exp`, `content/model.tex:20`): conditioning `h` on `σ(y)`
agrees almost everywhere with `P[P[h | σ(z, y)] | σ(y)]`. -/
theorem condExp_signal_eq_tower {Ω α β E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (P : Measure Ω) [IsFiniteMeasure P]
    {z : Ω → α} {y : Ω → β} (hz : Measurable z) (hy : Measurable y) (h : Ω → E) :
    P[h | MeasurableSpace.comap y inferInstance] =ᵐ[P]
      P[P[h | MeasurableSpace.comap (fun ω ↦ (z ω, y ω)) inferInstance] |
        MeasurableSpace.comap y inferInstance] :=
  (condExp_condExp_of_le (comap_obs_le_comap_latent_obs z y) (hz.prodMk hy).comap_le).symm

/-! ### 2. Appendix A Derivation of the Conditional LMMSE (`app:derivation-lmmse`) -/

/-- Joint precision block matrix of `(y, h)` given `z` (`content/app.tex:14-17`):
`[[S_n⁻¹, -S_n⁻¹ A], [-Aᴴ S_n⁻¹, Aᴴ S_n⁻¹ A + C⁻¹]]`. -/
def jointPrecisionBlock {ν ι : Type*} [Fintype ν] [Fintype ι] [DecidableEq ν] [DecidableEq ι]
    (A : Matrix ν ι ℂ) (C : Matrix ι ι ℂ) (S_n : Matrix ν ν ℂ) : Matrix (ν ⊕ ι) (ν ⊕ ι) ℂ :=
  Matrix.fromBlocks S_n⁻¹ (-S_n⁻¹ * A) (-Aᴴ * S_n⁻¹) (Aᴴ * S_n⁻¹ * A + C⁻¹)

theorem jointPrecisionBlock_def {ν ι : Type*} [Fintype ν] [Fintype ι] [DecidableEq ν]
    [DecidableEq ι] (A : Matrix ν ι ℂ) (C : Matrix ι ι ℂ) (S_n : Matrix ν ν ℂ) :
    jointPrecisionBlock A C S_n =
      Matrix.fromBlocks S_n⁻¹ (-S_n⁻¹ * A) (-Aᴴ * S_n⁻¹) (Aᴴ * S_n⁻¹ * A + C⁻¹) := by
  rfl

/-- Joint covariance block matrix of `(y, h)` given `z` (`content/app.tex:12-18`):
`[[A C Aᴴ + S_n, A C], [C Aᴴ, C]]`. -/
def jointCovBlock {ν ι : Type*} [Fintype ι]
    (A : Matrix ν ι ℂ) (C : Matrix ι ι ℂ) (S_n : Matrix ν ν ℂ) : Matrix (ν ⊕ ι) (ν ⊕ ι) ℂ :=
  Matrix.fromBlocks (A * C * Aᴴ + S_n) (A * C) (C * Aᴴ) C

theorem jointCovBlock_def {ν ι : Type*} [Fintype ι]
    (A : Matrix ν ι ℂ) (C : Matrix ι ι ℂ) (S_n : Matrix ν ν ℂ) :
    jointCovBlock A C S_n = Matrix.fromBlocks (A * C * Aᴴ + S_n) (A * C) (C * Aᴴ) C := by
  rfl

private theorem star_sumElim_dotProduct {ν ι : Type*} [Fintype ν] [Fintype ι]
    (u₁ u₂ : ν → ℂ) (v₁ v₂ : ι → ℂ) :
    star (Sum.elim u₁ v₁) ⬝ᵥ Sum.elim u₂ v₂ = star u₁ ⬝ᵥ u₂ + star v₁ ⬝ᵥ v₂ := by
  simp [dotProduct]

private theorem posSemidef_fromBlocks_zero {ν ι : Type*} [Finite ν] [Finite ι]
    {D₁ : Matrix ν ν ℂ} {D₂ : Matrix ι ι ℂ} (h₁ : D₁.PosSemidef) (h₂ : D₂.PosSemidef) :
    (Matrix.fromBlocks D₁ 0 0 D₂).PosSemidef := by
  let _ := Fintype.ofFinite ν; let _ := Fintype.ofFinite ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simp [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose,
      h₁.isHermitian.eq, h₂.isHermitian.eq], fun x ↦ ?_⟩
  have hx : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by ext (i | j) <;> rfl
  rw [hx]
  simp only [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add,
    Sum.elim_comp_inl, Sum.elim_comp_inr, star_sumElim_dotProduct]
  exact add_nonneg ((Matrix.posSemidef_iff_dotProduct_mulVec.mp h₁).2 (x ∘ Sum.inl))
    ((Matrix.posSemidef_iff_dotProduct_mulVec.mp h₂).2 (x ∘ Sum.inr))

private theorem posDef_fromBlocks_zero {ν ι : Type*} [Finite ν] [Finite ι]
    {D₁ : Matrix ν ν ℂ} {D₂ : Matrix ι ι ℂ} (h₁ : D₁.PosDef) (h₂ : D₂.PosDef) :
    (Matrix.fromBlocks D₁ 0 0 D₂).PosDef := by
  let _ := Fintype.ofFinite ν; let _ := Fintype.ofFinite ι
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by simp [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose,
      h₁.isHermitian.eq, h₂.isHermitian.eq], fun x hx ↦ ?_⟩
  have hxeq : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by ext (i | j) <;> rfl
  rw [hxeq]
  simp only [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add,
    Sum.elim_comp_inl, Sum.elim_comp_inr, star_sumElim_dotProduct]
  by_cases hxl : x ∘ Sum.inl = 0
  · have hxr : x ∘ Sum.inr ≠ 0 := fun h0 ↦ hx (by rw [hxeq, hxl, h0]; ext (i | j) <;> rfl)
    simpa [hxl] using h₂.dotProduct_mulVec_pos hxr
  · exact add_pos_of_pos_of_nonneg (h₁.dotProduct_mulVec_pos hxl)
      ((Matrix.posSemidef_iff_dotProduct_mulVec.mp h₂.posSemidef).2 (x ∘ Sum.inr))

private theorem jointCovBlock_eq_congruence {ν ι : Type*} [Fintype ν] [Fintype ι]
    [DecidableEq ν] [DecidableEq ι]
    (A : Matrix ν ι ℂ) (C : Matrix ι ι ℂ) (S_n : Matrix ν ν ℂ) :
    jointCovBlock A C S_n =
      Matrix.fromBlocks 1 A 0 1 * Matrix.fromBlocks S_n 0 0 C *
        (Matrix.fromBlocks (1 : Matrix ν ν ℂ) A 0 (1 : Matrix ι ι ℂ))ᴴ := by
  rw [jointCovBlock_def, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one,
    Matrix.conjTranspose_zero, Matrix.conjTranspose_one, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp [add_comm]

private theorem jointPrecisionBlock_eq_congruence {ν ι : Type*} [Fintype ν] [Fintype ι]
    [DecidableEq ν] [DecidableEq ι]
    (A : Matrix ν ι ℂ) (C : Matrix ι ι ℂ) (S_n : Matrix ν ν ℂ) :
    jointPrecisionBlock A C S_n =
      (Matrix.fromBlocks (1 : Matrix ν ν ℂ) (-A) 0 (1 : Matrix ι ι ℂ))ᴴ *
        Matrix.fromBlocks S_n⁻¹ 0 0 C⁻¹ * Matrix.fromBlocks 1 (-A) 0 1 := by
  rw [jointPrecisionBlock_def, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one,
    Matrix.conjTranspose_neg, Matrix.conjTranspose_zero, Matrix.conjTranspose_one,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [Matrix.mul_assoc]

/-- Right inverse identity `jointPrecisionBlock A C S_n * jointCovBlock A C S_n = 1` under
positive-definite `C` and `S_n`. -/
theorem jointPrecisionBlock_mul_jointCovBlock {ν ι : Type*} [Fintype ν] [Fintype ι]
    [DecidableEq ν] [DecidableEq ι] {A : Matrix ν ι ℂ} {C : Matrix ι ι ℂ} {S_n : Matrix ν ν ℂ}
    (hC : C.PosDef) (hSn : S_n.PosDef) :
    jointPrecisionBlock A C S_n * jointCovBlock A C S_n = 1 := by
  have hC_inv : C⁻¹ * C = 1 :=
    Matrix.nonsing_inv_mul C ((Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit)
  have hSn_inv : S_n⁻¹ * S_n = 1 :=
    Matrix.nonsing_inv_mul S_n ((Matrix.isUnit_iff_isUnit_det S_n).mp hSn.isUnit)
  rw [jointPrecisionBlock_def, jointCovBlock_def, Matrix.fromBlocks_multiply]
  have h11 : S_n⁻¹ * (A * C * Aᴴ + S_n) + -S_n⁻¹ * A * (C * Aᴴ) = 1 := by
    rw [Matrix.mul_add, hSn_inv]; simp only [Matrix.neg_mul, Matrix.mul_assoc]; abel
  have h12 : S_n⁻¹ * (A * C) + -S_n⁻¹ * A * C = 0 := by
    simp only [Matrix.neg_mul, Matrix.mul_assoc]; abel
  have h21 : -Aᴴ * S_n⁻¹ * (A * C * Aᴴ + S_n) + (Aᴴ * S_n⁻¹ * A + C⁻¹) * (C * Aᴴ) = 0 := by
    have hSn1 : Aᴴ * (S_n⁻¹ * S_n) = Aᴴ := by rw [hSn_inv, Matrix.mul_one]
    have hC1 : C⁻¹ * (C * Aᴴ) = Aᴴ := by rw [← Matrix.mul_assoc, hC_inv, Matrix.one_mul]
    rw [Matrix.mul_add, Matrix.add_mul, hC1]
    simp only [Matrix.neg_mul, Matrix.mul_assoc, hSn1]; abel
  have h22 : -Aᴴ * S_n⁻¹ * (A * C) + (Aᴴ * S_n⁻¹ * A + C⁻¹) * C = 1 := by
    rw [Matrix.add_mul, hC_inv]; simp only [Matrix.neg_mul, Matrix.mul_assoc]; abel
  rw [h11, h12, h21, h22, Matrix.fromBlocks_one]

/-- Left inverse identity `jointCovBlock A C S_n * jointPrecisionBlock A C S_n = 1` under
positive-definite `C` and `S_n`. -/
theorem jointCovBlock_mul_jointPrecisionBlock {ν ι : Type*} [Fintype ν] [Fintype ι]
    [DecidableEq ν] [DecidableEq ι] {A : Matrix ν ι ℂ} {C : Matrix ι ι ℂ} {S_n : Matrix ν ν ℂ}
    (hC : C.PosDef) (hSn : S_n.PosDef) :
    jointCovBlock A C S_n * jointPrecisionBlock A C S_n = 1 :=
  mul_eq_one_comm.mp (jointPrecisionBlock_mul_jointCovBlock hC hSn)

/-- The inverse of `jointPrecisionBlock A C S_n` is `jointCovBlock A C S_n` (`app.tex:12-18`). -/
theorem inv_jointPrecisionBlock {ν ι : Type*} [Fintype ν] [Fintype ι]
    [DecidableEq ν] [DecidableEq ι] {A : Matrix ν ι ℂ} {C : Matrix ι ι ℂ} {S_n : Matrix ν ν ℂ}
    (hC : C.PosDef) (hSn : S_n.PosDef) :
    (jointPrecisionBlock A C S_n)⁻¹ = jointCovBlock A C S_n :=
  Matrix.inv_eq_right_inv (jointPrecisionBlock_mul_jointCovBlock hC hSn)

/-- Joint covariance positivity: `jointCovBlock A C S_n` is Hermitian positive definite whenever
`C` and `S_n` are positive definite. -/
theorem posDef_jointCovBlock {ν ι : Type*} [Finite ν] [Fintype ι]
    {A : Matrix ν ι ℂ} {C : Matrix ι ι ℂ} {S_n : Matrix ν ν ℂ}
    (hC : C.PosDef) (hSn : S_n.PosDef) :
    (jointCovBlock A C S_n).PosDef := by
  classical
  let _ := Fintype.ofFinite ν
  let M : Matrix (ν ⊕ ι) (ν ⊕ ι) ℂ := (Matrix.fromBlocks 1 A 0 1)ᴴ
  have hM_inj : Function.Injective M.mulVec := by
    intro u v huv
    have hLinv : M * (Matrix.fromBlocks (1 : Matrix ν ν ℂ) (-A) 0 (1 : Matrix ι ι ℂ))ᴴ = 1 := by
      simp [M, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    have hleft : (Matrix.fromBlocks (1 : Matrix ν ν ℂ) (-A) 0 1)ᴴ * M = 1 :=
      mul_eq_one_comm.mp hLinv
    have hmul := congrArg (Matrix.fromBlocks (1 : Matrix ν ν ℂ) (-A) 0 1)ᴴ.mulVec huv
    simpa [Matrix.mulVec_mulVec, hleft] using hmul
  have hcong : jointCovBlock A C S_n = Mᴴ * Matrix.fromBlocks S_n 0 0 C * M := by
    simpa [M] using jointCovBlock_eq_congruence A C S_n
  rw [hcong]
  exact (posDef_fromBlocks_zero hSn hC).conjTranspose_mul_mul_same hM_inj

private theorem det_jointCovBlock {ν ι : Type*} [Fintype ν] [Fintype ι]
    [DecidableEq ν] [DecidableEq ι] (A : Matrix ν ι ℂ) (C : Matrix ι ι ℂ) (S_n : Matrix ν ν ℂ) :
    (jointCovBlock A C S_n).det = S_n.det * C.det := by
  rw [jointCovBlock_eq_congruence, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂, Matrix.det_conjTranspose]
  simp

/-- Observation+prior quadratic form identity (`content/app.tex:7-18`): the sum of the likelihood
and prior Hermitian quadratic forms equals the joint precision quadratic form on `(y, h)`. -/
theorem jointPrecisionBlock_quadForm_re {ν ι : Type*} [Fintype ν] [Fintype ι]
    [DecidableEq ν] [DecidableEq ι] (A : Matrix ν ι ℂ) (C : Matrix ι ι ℂ) (S_n : Matrix ν ν ℂ)
    (μ h : ι → ℂ) (y : ν → ℂ) :
    (star (y - A *ᵥ h) ⬝ᵥ (S_n⁻¹ *ᵥ (y - A *ᵥ h))).re +
        (star (h - μ) ⬝ᵥ (C⁻¹ *ᵥ (h - μ))).re =
      (star (Sum.elim (y - A *ᵥ μ) (h - μ)) ⬝ᵥ
        (jointPrecisionBlock A C S_n *ᵥ Sum.elim (y - A *ᵥ μ) (h - μ))).re := by
  let x : ν ⊕ ι → ℂ := Sum.elim (y - A *ᵥ μ) (h - μ)
  let M : Matrix (ν ⊕ ι) (ν ⊕ ι) ℂ := Matrix.fromBlocks 1 (-A) 0 1
  have hMx : M *ᵥ x = Sum.elim (y - A *ᵥ h) (h - μ) := by
    simp only [M, x, Matrix.fromBlocks_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec,
      Matrix.zero_mulVec, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
    congr 1; rw [Matrix.mulVec_sub]; abel
  have hquad : star x ⬝ᵥ (jointPrecisionBlock A C S_n *ᵥ x) =
      star (y - A *ᵥ h) ⬝ᵥ (S_n⁻¹ *ᵥ (y - A *ᵥ h)) + star (h - μ) ⬝ᵥ (C⁻¹ *ᵥ (h - μ)) := by
    rw [jointPrecisionBlock_eq_congruence]
    change star x ⬝ᵥ ((Mᴴ * Matrix.fromBlocks S_n⁻¹ 0 0 C⁻¹ * M) *ᵥ x) = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_conjTranspose, star_star, hMx]
    simp only [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add,
      Sum.elim_comp_inl, Sum.elim_comp_inr, star_sumElim_dotProduct]
  simpa [x, Complex.add_re] using congrArg Complex.re hquad.symm

/-- Exact joint complex Gaussian PDF product identity (`content/app.tex:7-19`):
`p(y | h) p_θ(h | z)` equals the proper complex Gaussian density on `(y, h)` with mean
`(A μ, μ)` and covariance `jointCovBlock A C S_n`. -/
theorem properComplexGaussianPDFReal_obs_mul_prior_eq_joint {ν ι : Type*} [Fintype ν] [Fintype ι]
    [DecidableEq ν] [DecidableEq ι] {A : Matrix ν ι ℂ} {C : Matrix ι ι ℂ} {S_n : Matrix ν ν ℂ}
    (hC : C.PosDef) (hSn : S_n.PosDef) (μ h : ι → ℂ) (y : ν → ℂ) :
    properComplexGaussianPDFReal (A *ᵥ h) S_n y * properComplexGaussianPDFReal μ C h =
      properComplexGaussianPDFReal (Sum.elim (A *ᵥ μ) μ) (jointCovBlock A C S_n)
        (Sum.elim y h) := by
  have hJoint : (jointCovBlock A C S_n).PosDef := posDef_jointCovBlock hC hSn
  have hInv : (jointCovBlock A C S_n)⁻¹ = jointPrecisionBlock A C S_n :=
    Matrix.inv_eq_right_inv (jointCovBlock_mul_jointPrecisionBlock hC hSn)
  have hdet_re : (jointCovBlock A C S_n).det.re = S_n.det.re * C.det.re := by
    have hSn_im : S_n.det.im = 0 := (Complex.pos_iff.mp hSn.det_pos).2.symm
    have hC_im : C.det.im = 0 := (Complex.pos_iff.mp hC.det_pos).2.symm
    rw [det_jointCovBlock, Complex.mul_re, hSn_im, hC_im, mul_zero, sub_zero]
  have hsub : Sum.elim y h - Sum.elim (A *ᵥ μ) μ = Sum.elim (y - A *ᵥ μ) (h - μ) := by
    ext (i | j) <;> rfl
  rw [properComplexGaussianPDFReal_of_posDef (A *ᵥ h) y hSn,
    properComplexGaussianPDFReal_of_posDef μ h hC,
    properComplexGaussianPDFReal_of_posDef _ _ hJoint, hInv, hsub, hdet_re,
    Fintype.card_sum, pow_add, div_mul_div_comm, ← Real.exp_add]
  congr 1
  · congr 1; linarith [jointPrecisionBlock_quadForm_re A C S_n μ h y]
  · ring

/-- Information-form posterior precision `Aᴴ S_n⁻¹ A + C⁻¹` is positive definite when `C` and
`S_n` are positive definite (`content/app.tex:26-28`). -/
theorem posDef_infoPrecision {ν ι : Type*} [Fintype ν] [Fintype ι] [DecidableEq ν] [DecidableEq ι]
    {A : Matrix ν ι ℂ} {C : Matrix ι ι ℂ} {S_n : Matrix ν ν ℂ}
    (hC : C.PosDef) (hSn : S_n.PosDef) :
    (Aᴴ * S_n⁻¹ * A + C⁻¹).PosDef := by
  rw [add_comm]
  exact hC.inv.add_conjTranspose_mul_posSemidef_mul hSn.inv.posSemidef A

/-- Observation covariance `A C Aᴴ + S_n` is positive definite for any positive-semidefinite `C`
and positive-definite noise covariance `S_n` (`eq:lmmse-vae`, `content/model.tex:32`). -/
theorem posDef_obsCov {ν ι : Type*} [Finite ν] [Fintype ι]
    {A : Matrix ν ι ℂ} {C : Matrix ι ι ℂ} {S_n : Matrix ν ν ℂ}
    (hC : C.PosSemidef) (hSn : S_n.PosDef) :
    (A * C * Aᴴ + S_n).PosDef := by
  rw [add_comm]
  exact hSn.add_mul_posSemidef_mul_conjTranspose hC A

/-- Exact conditional complex Gaussian PDF factorization (`eq:app-lmmse-init`,
`content/app.tex:24-28`): `p(y | h) p_θ(h | z)` factors as the marginal observation density
`N_ℂ(A μ, A C Aᴴ + S_n)` times the information-form posterior density
`N_ℂ(condLmmseInfo, (Aᴴ S_n⁻¹ A + C⁻¹)⁻¹)`. -/
theorem properComplexGaussianPDFReal_obs_mul_prior_eq_marginal_mul_post {ν ι : Type*}
    [Fintype ν] [Fintype ι] [DecidableEq ν] [DecidableEq ι]
    {A : Matrix ν ι ℂ} {C : Matrix ι ι ℂ} {S_n : Matrix ν ν ℂ}
    (hC : C.PosDef) (hSn : S_n.PosDef) (μ h : ι → ℂ) (y : ν → ℂ) :
    properComplexGaussianPDFReal (A *ᵥ h) S_n y * properComplexGaussianPDFReal μ C h =
      properComplexGaussianPDFReal (A *ᵥ μ) (A * C * Aᴴ + S_n) y *
        properComplexGaussianPDFReal
          ((condLmmseInfo (fun _ : Unit ↦ WithLp.toLp 2 μ) (fun _ ↦ C) A S_n ()
            (WithLp.toLp 2 y)).ofLp)
          (Aᴴ * S_n⁻¹ * A + C⁻¹)⁻¹ h := by
  let J : Matrix ι ι ℂ := Aᴴ * S_n⁻¹ * A + C⁻¹
  let Sy : Matrix ν ν ℂ := A * C * Aᴴ + S_n
  let G : Matrix ι ν ℂ := J⁻¹ * Aᴴ * S_n⁻¹
  have hJ : J.PosDef := posDef_infoPrecision hC hSn
  have hJinv : J⁻¹.PosDef := hJ.inv
  have hSy : Sy.PosDef := posDef_obsCov hC.posSemidef hSn
  have hJ_det : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det J).mp hJ.isUnit
  have hSy_det : IsUnit Sy.det := (Matrix.isUnit_iff_isUnit_det Sy).mp hSy.isUnit
  have hJ_inv_inv : (J⁻¹)⁻¹ = J := Matrix.nonsing_inv_nonsing_inv J hJ_det
  have hSy_inv : Sy⁻¹ = S_n⁻¹ - S_n⁻¹ * A * J⁻¹ * Aᴴ * S_n⁻¹ := by
    simpa only [Sy, J, add_comm] using hSn.woodbury_inv_eq_sub' hC A
  have hGH : Gᴴ = S_n⁻¹ * A * J⁻¹ := by
    simp only [G, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hSn.inv.isHermitian.eq, hJinv.isHermitian.eq, Matrix.mul_assoc]
  have hGJ : Gᴴ * J = S_n⁻¹ * A := by
    rw [hGH, Matrix.mul_assoc, Matrix.nonsing_inv_mul J hJ_det, Matrix.mul_one]
  have hJG : J * G = Aᴴ * S_n⁻¹ := by
    simp only [G, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv J hJ_det, Matrix.one_mul]
  let U : Matrix (ν ⊕ ι) (ν ⊕ ι) ℂ := Matrix.fromBlocks 1 0 (-G) 1
  have hCong : jointPrecisionBlock A C S_n = Uᴴ * Matrix.fromBlocks Sy⁻¹ 0 0 J * U := by
    rw [jointPrecisionBlock_def, Matrix.fromBlocks_conjTranspose]
    simp only [U, Matrix.conjTranspose_one, Matrix.conjTranspose_zero, Matrix.conjTranspose_neg,
      Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_one, Matrix.mul_zero]
    have h11 : Sy⁻¹ + -Gᴴ * J * -G = S_n⁻¹ := by
      rw [Matrix.neg_mul, hGJ, Matrix.mul_neg, Matrix.neg_mul, neg_neg, hSy_inv]
      simp only [G, Matrix.mul_assoc]; abel
    have h12 : -Gᴴ * J = -S_n⁻¹ * A := by rw [Matrix.neg_mul, hGJ, Matrix.neg_mul]
    have h21 : J * -G = -Aᴴ * S_n⁻¹ := by rw [Matrix.mul_neg, hJG, Matrix.neg_mul]
    rw [h11, h12, h21]
  have hdet_eq : (jointCovBlock A C S_n).det = Sy.det * J⁻¹.det := by
    have hprec_det : (jointPrecisionBlock A C S_n).det = Sy⁻¹.det * J.det := by
      rw [hCong, Matrix.det_mul, Matrix.det_mul, Matrix.fromBlocks_conjTranspose,
        Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂]
      simp
    have hprod1 : (jointCovBlock A C S_n).det * (jointPrecisionBlock A C S_n).det = 1 := by
      rw [← Matrix.det_mul, jointCovBlock_mul_jointPrecisionBlock hC hSn, Matrix.det_one]
    have hprod2 : (Sy.det * J⁻¹.det) * (jointPrecisionBlock A C S_n).det = 1 := by
      rw [hprec_det, mul_mul_mul_comm, ← Matrix.det_mul, ← Matrix.det_mul,
        Matrix.mul_nonsing_inv Sy hSy_det, Matrix.nonsing_inv_mul J hJ_det]
      simp
    have hprec_ne : (jointPrecisionBlock A C S_n).det ≠ 0 := fun h0 ↦ by simp [h0] at hprod1
    exact mul_right_cancel₀ hprec_ne (hprod1.trans hprod2.symm)
  have hdet_re : (jointCovBlock A C S_n).det.re = Sy.det.re * J⁻¹.det.re := by
    have hSy_im : Sy.det.im = 0 := (Complex.pos_iff.mp hSy.det_pos).2.symm
    have hJi_im : J⁻¹.det.im = 0 := (Complex.pos_iff.mp hJinv.det_pos).2.symm
    rw [hdet_eq, Complex.mul_re, hSy_im, hJi_im, mul_zero, sub_zero]
  let mPost : ι → ℂ :=
    (condLmmseInfo (fun _ : Unit ↦ WithLp.toLp 2 μ) (fun _ ↦ C) A S_n () (WithLp.toLp 2 y)).ofLp
  let x : ν ⊕ ι → ℂ := Sum.elim (y - A *ᵥ μ) (h - μ)
  have hUx : U *ᵥ x = Sum.elim (y - A *ᵥ μ) (h - mPost) := by
    simp only [U, x, mPost, condLmmseInfo_ofLp, Matrix.fromBlocks_mulVec, Matrix.one_mulVec,
      Matrix.zero_mulVec, Matrix.neg_mulVec, add_zero, G, Sum.elim_comp_inl, Sum.elim_comp_inr]
    congr 1; abel
  have hquad : star x ⬝ᵥ (jointPrecisionBlock A C S_n *ᵥ x) =
      star (y - A *ᵥ μ) ⬝ᵥ (Sy⁻¹ *ᵥ (y - A *ᵥ μ)) + star (h - mPost) ⬝ᵥ (J *ᵥ (h - mPost)) := by
    rw [hCong, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_conjTranspose, star_star, hUx]
    simp only [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add,
      Sum.elim_comp_inl, Sum.elim_comp_inr, star_sumElim_dotProduct]
  have hJoint : (jointCovBlock A C S_n).PosDef := posDef_jointCovBlock hC hSn
  have hInv : (jointCovBlock A C S_n)⁻¹ = jointPrecisionBlock A C S_n :=
    Matrix.inv_eq_right_inv (jointCovBlock_mul_jointPrecisionBlock hC hSn)
  have hsub : Sum.elim y h - Sum.elim (A *ᵥ μ) μ = x := by ext (i | j) <;> rfl
  rw [properComplexGaussianPDFReal_obs_mul_prior_eq_joint hC hSn μ h y,
    properComplexGaussianPDFReal_of_posDef _ _ hJoint,
    properComplexGaussianPDFReal_of_posDef (A *ᵥ μ) y hSy,
    properComplexGaussianPDFReal_of_posDef mPost h hJinv, hInv, hsub, hJ_inv_inv, hdet_re,
    Fintype.card_sum, pow_add, div_mul_div_comm, ← Real.exp_add]
  congr 1
  · congr 1
    have hq_re := congrArg Complex.re hquad
    simp only [Complex.add_re] at hq_re
    linarith
  · ring

/-- Woodbury / push-through gain identity (`content/app.tex:29`, `eq:lmmse-vae`): under
positive-definite `C` and `S_n`, the information-form gain `(Aᴴ S_n⁻¹ A + C⁻¹)⁻¹ Aᴴ S_n⁻¹` equals
`condLmmseGain C A S_n = C Aᴴ (A C Aᴴ + S_n)⁻¹`. -/
theorem info_gain_eq_condLmmseGain {ν ι : Type*} [Fintype ν] [Fintype ι]
    [DecidableEq ν] [DecidableEq ι] {A : Matrix ν ι ℂ} {C : Matrix ι ι ℂ} {S_n : Matrix ν ν ℂ}
    (hC : C.PosDef) (hSn : S_n.PosDef) :
    (Aᴴ * S_n⁻¹ * A + C⁻¹)⁻¹ * Aᴴ * S_n⁻¹ = condLmmseGain C A S_n := by
  have hpush := Matrix.mul_woodbury_inv_eq (A₁ := S_n) (A₂ := A) (A₃ := C) (A₄ := Aᴴ)
    hSn.isUnit hC.isUnit (by simpa only [add_comm] using (posDef_infoPrecision hC hSn).isUnit)
  have hCC : C * C⁻¹ = 1 :=
    Matrix.mul_nonsing_inv C ((Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit)
  rw [condLmmseGain_def, add_comm (A * C * Aᴴ) S_n, Matrix.mul_assoc C Aᴴ _, hpush]
  simp only [add_comm C⁻¹ _, ← Matrix.mul_assoc, hCC, Matrix.one_mul]

/-- Equivalence of the information-form conditional mean (`eq:app-lmmse-init`) and the covariance
push-through conditional LMMSE (`eq:lmmse-vae`) when `(C_θ z).PosDef` and `S_n.PosDef`. -/
theorem condLmmseInfo_eq_condLmmse {κ ν ι : Type*} [Fintype ν] [Fintype ι]
    [DecidableEq ν] [DecidableEq ι]
    (μ_θ : κ → EuclideanSpace ℂ ι) (C_θ : κ → Matrix ι ι ℂ)
    (A : Matrix ν ι ℂ) (S_n : Matrix ν ν ℂ) (z : κ) (y : EuclideanSpace ℂ ν)
    (hC : (C_θ z).PosDef) (hSn : S_n.PosDef) :
    condLmmseInfo μ_θ C_θ A S_n z y = condLmmse μ_θ C_θ A S_n z y := by
  rw [condLmmseInfo_def, condLmmse_def, info_gain_eq_condLmmseGain hC hSn]

/-! ### 3. General PSD Conditional Expectation Theorem (`E_θ[h | z, y] = t_θ(z, y)`) -/

private theorem hasLaw_complexGaussianEuclidean_iff_ofLp {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} {X : Ω → EuclideanSpace ℂ ι}
    {m : EuclideanSpace ℂ ι} {C : Matrix ι ι ℂ} :
    HasLaw X (complexGaussianEuclidean m C) P ↔
      HasLaw (fun ω ↦ (X ω).ofLp) (properComplexGaussianMeasure m.ofLp C) P := by
  have hm_of : Measurable (WithLp.ofLp : EuclideanSpace ℂ ι → ι → ℂ) :=
    (EuclideanSpace.equiv ι ℂ).continuous.measurable
  have hm_to : Measurable (WithLp.toLp 2 : (ι → ℂ) → EuclideanSpace ℂ ι) :=
    (EuclideanSpace.equiv ι ℂ).symm.continuous.measurable
  refine ⟨fun hX ↦ ?_, fun hX ↦
    (HasLaw.mk hm_to.aemeasurable (complexGaussianEuclidean_def m C).symm).comp hX⟩
  have hmap : (complexGaussianEuclidean m C).map WithLp.ofLp =
      properComplexGaussianMeasure m.ofLp C := by
    rw [complexGaussianEuclidean_def, Measure.map_map hm_of hm_to]; exact Measure.map_id
  exact (HasLaw.mk hm_of.aemeasurable hmap).comp hX

private theorem integrable_and_integral_of_hasLaw_complexGaussianEuclidean
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℂ ι} {m : EuclideanSpace ℂ ι} {C : Matrix ι ι ℂ}
    (hX : HasLaw X (complexGaussianEuclidean m C) P) :
    Integrable X P ∧ ∫ ω, X ω ∂P = m := by
  let e : (ι → ℂ) →L[ℝ] EuclideanSpace ℂ ι :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℂ)).symm.toContinuousLinearMap
  have he_eq : (⇑e : (ι → ℂ) → EuclideanSpace ℂ ι) = WithLp.toLp 2 := rfl
  have hid_int : Integrable (id : (ι → ℂ) → (ι → ℂ)) (properComplexGaussianMeasure m.ofLp C) :=
    integrable_pi_iff.mpr fun i ↦
      (memLp_apply_properComplexGaussianMeasure m.ofLp C i 1 ENNReal.one_ne_top).integrable le_rfl
  have hmap_int : Integrable (id : EuclideanSpace ℂ ι → EuclideanSpace ℂ ι)
      (complexGaussianEuclidean m C) := by
    rw [complexGaussianEuclidean_def, ← he_eq,
      integrable_map_measure aestronglyMeasurable_id e.continuous.measurable.aemeasurable]
    exact e.integrable_comp hid_int
  have hX_int : Integrable X P := by
    rwa [← hX.map_eq, integrable_map_measure aestronglyMeasurable_id hX.aemeasurable] at hmap_int
  refine ⟨hX_int, ?_⟩
  rw [hX.integral_eq, complexGaussianEuclidean_def, ← he_eq]
  change ∫ x, id x ∂Measure.map (⇑e) (properComplexGaussianMeasure m.ofLp C) = m
  rw [integral_map e.continuous.measurable.aemeasurable aestronglyMeasurable_id]
  change ∫ z, e (id z) ∂properComplexGaussianMeasure m.ofLp C = m
  rw [e.integral_comp_comm hid_int]
  dsimp only [id]
  rw [integral_id_properComplexGaussianMeasure]
  rfl

private theorem indepFun_mulVec_of_hasLaw_properComplexGaussianMeasure_iff
    {Ω α β γ : Type*} [MeasurableSpace Ω] [Finite α] [Finite β] [Fintype γ] [DecidableEq γ]
    {P : Measure Ω} {Z : Ω → γ → ℂ} {m : γ → ℂ} {S : Matrix γ γ ℂ}
    (hS : S.PosSemidef) (hZ : HasLaw Z (properComplexGaussianMeasure m S) P)
    (L₁ : Matrix α γ ℂ) (L₂ : Matrix β γ ℂ) :
    IndepFun (fun ω ↦ L₁ *ᵥ Z ω) (fun ω ↦ L₂ *ᵥ Z ω) P ↔ L₁ * S * L₂ᴴ = 0 := by
  let _ := Fintype.ofFinite α; let _ := Fintype.ofFinite β
  have hS_real := (posSemidef_complexGaussianRealCovariance_iff S).mpr hS
  have hZ_real := hZ.complexToRealEuclidean_properComplexGaussianMeasure
  have hind_iff : IndepFun (fun ω ↦ L₁ *ᵥ Z ω) (fun ω ↦ L₂ *ᵥ Z ω) P ↔
      IndepFun (fun ω ↦ L₁.realify.toEuclideanLin (complexToRealEuclidean γ (Z ω)))
        (fun ω ↦ L₂.realify.toEuclideanLin (complexToRealEuclidean γ (Z ω))) P := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simpa only [Function.comp_def, complexToRealEuclidean_mulVec] using
        h.comp (complexToRealEuclidean α).continuous.measurable
          (complexToRealEuclidean β).continuous.measurable
    · simpa only [Function.comp_def, ← complexToRealEuclidean_mulVec,
        ContinuousLinearEquiv.symm_apply_apply] using
        h.comp (complexToRealEuclidean α).symm.continuous.measurable
          (complexToRealEuclidean β).symm.continuous.measurable
  rw [hind_iff,
    indepFun_matrix_of_hasLaw_multivariateGaussian_iff hS_real hZ_real L₁.realify L₂.realify]
  have hcov : L₁.realify * complexGaussianRealCovariance S * (L₂.realify)ᵀ =
      (2⁻¹ : ℝ) • (L₁ * S * L₂ᴴ).realify := by
    rw [complexGaussianRealCovariance_def, ← Matrix.realify_conjTranspose,
      Matrix.mul_smul, Matrix.smul_mul, ← Matrix.realify_mul, ← Matrix.realify_mul]
  rw [hcov, smul_eq_zero_iff_right (by norm_num : (2⁻¹ : ℝ) ≠ 0),
    ← Matrix.realify_zero (m := α) (n := β) (𝕜 := ℂ), Matrix.realify_inj]

private theorem hasLaw_sumElim_of_indepFun_properComplexGaussianMeasure
    {Ω ι ν : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype ν] [DecidableEq ι] [DecidableEq ν]
    {P : Measure Ω} {H' : Ω → ι → ℂ} {N' : Ω → ν → ℂ}
    {m₁ : ι → ℂ} {m₂ : ν → ℂ} {C₁ : Matrix ι ι ℂ} {C₂ : Matrix ν ν ℂ}
    (hC₁ : C₁.PosSemidef) (hC₂ : C₂.PosSemidef)
    (hH : HasLaw H' (properComplexGaussianMeasure m₁ C₁) P)
    (hN : HasLaw N' (properComplexGaussianMeasure m₂ C₂) P) (hHN : IndepFun H' N' P) :
    HasLaw (fun ω ↦ Sum.elim (H' ω) (N' ω))
      (properComplexGaussianMeasure (Sum.elim m₁ m₂) (Matrix.fromBlocks C₁ 0 0 C₂)) P := by
  let _ : IsProbabilityMeasure P := hH.isProbabilityMeasure
  let S : Matrix (ι ⊕ ν) (ι ⊕ ν) ℂ := Matrix.fromBlocks C₁ 0 0 C₂
  have hS : S.PosSemidef := posSemidef_fromBlocks_zero hC₁ hC₂
  let M : Measure (ι ⊕ ν → ℂ) := properComplexGaussianMeasure (Sum.elim m₁ m₂) S
  have hId : HasLaw (id : (ι ⊕ ν → ℂ) → (ι ⊕ ν → ℂ)) M M :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  let L₁ : Matrix ι (ι ⊕ ν) ℂ := Matrix.fromCols 1 0
  let L₂ : Matrix ν (ι ⊕ ν) ℂ := Matrix.fromCols 0 1
  have hcross : L₁ * S * L₂ᴴ = 0 := by
    have hL₂H : L₂ᴴ = Matrix.fromRows 0 1 := by
      ext (i | j) k <;> simp [L₂, Matrix.one_apply, eq_comm]
    rw [hL₂H, Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]; simp
  have hindM : IndepFun (fun z : ι ⊕ ν → ℂ ↦ z ∘ Sum.inl) (fun z ↦ z ∘ Sum.inr) M := by
    have h := (indepFun_mulVec_of_hasLaw_properComplexGaussianMeasure_iff hS hId L₁ L₂).mpr hcross
    simpa [L₁, L₂, Matrix.fromCols_mulVec] using h
  have hM₁ : M.map (fun z ↦ z ∘ Sum.inl) = properComplexGaussianMeasure m₁ C₁ := by
    simpa [S, show Sum.elim m₁ m₂ ∘ Sum.inl = m₁ from rfl,
      show S.submatrix Sum.inl Sum.inl = C₁ by ext; rfl] using
      map_comp_properComplexGaussianMeasure (Sum.elim m₁ m₂) hS Sum.inl
  have hM₂ : M.map (fun z ↦ z ∘ Sum.inr) = properComplexGaussianMeasure m₂ C₂ := by
    simpa [S, show Sum.elim m₁ m₂ ∘ Sum.inr = m₂ from rfl,
      show S.submatrix Sum.inr Sum.inr = C₂ by ext; rfl] using
      map_comp_properComplexGaussianMeasure (Sum.elim m₁ m₂) hS Sum.inr
  have hm_inl : Measurable (fun z : ι ⊕ ν → ℂ ↦ z ∘ Sum.inl) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (Sum.inl i)
  have hm_inr : Measurable (fun z : ι ⊕ ν → ℂ ↦ z ∘ Sum.inr) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply (Sum.inr j)
  let φ : (ι → ℂ) × (ν → ℂ) → (ι ⊕ ν → ℂ) := fun p ↦ Sum.elim p.1 p.2
  have hφ_meas : Measurable φ := measurable_pi_iff.mpr fun s ↦ by
    cases s with
    | inl i => exact (measurable_pi_apply i).comp measurable_fst
    | inr j => exact (measurable_pi_apply j).comp measurable_snd
  have hφ_map : ((properComplexGaussianMeasure m₁ C₁).prod
      (properComplexGaussianMeasure m₂ C₂)).map φ = M := by
    rw [← hM₁, ← hM₂, ← (indepFun_iff_map_prod_eq_prod_map_map hm_inl.aemeasurable
      hm_inr.aemeasurable).mp hindM, Measure.map_map hφ_meas (hm_inl.prodMk hm_inr)]
    have hid : (φ ∘ fun z : ι ⊕ ν → ℂ ↦ (z ∘ Sum.inl, z ∘ Sum.inr)) = id := by
      funext z; ext (i | j) <;> rfl
    rw [hid, Measure.map_id]
  have hPair : HasLaw (fun ω ↦ (H' ω, N' ω))
      ((properComplexGaussianMeasure m₁ C₁).prod (properComplexGaussianMeasure m₂ C₂)) P :=
    ⟨hH.aemeasurable.prodMk hN.aemeasurable, by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hH.aemeasurable hN.aemeasurable).mp hHN,
        hH.map_eq, hN.map_eq]⟩
  exact (HasLaw.mk hφ_meas.aemeasurable hφ_map).comp hPair

private theorem hasLaw_wienerResidual {Ω ν ι : Type*} [MeasurableSpace Ω]
    [Fintype ν] [Fintype ι] [DecidableEq ν] [DecidableEq ι]
    {P : Measure Ω} {H : Ω → EuclideanSpace ℂ ι} {N Y : Ω → EuclideanSpace ℂ ν}
    {μ : EuclideanSpace ℂ ι} {C : Matrix ι ι ℂ} {A : Matrix ν ι ℂ} {S_n : Matrix ν ν ℂ}
    (hC : C.PosSemidef) (hSn : S_n.PosDef)
    (hH : HasLaw H (complexGaussianEuclidean μ C) P)
    (hN : HasLaw N (complexGaussianEuclidean 0 S_n) P)
    (hHN : IndepFun H N P) (hY : ∀ ω, Y ω = linearObservation A (H ω) (N ω)) :
    let W := condLmmseGain C A S_n
    let L_R : Matrix ι (ι ⊕ ν) ℂ := Matrix.fromCols (1 - W * A) (-W)
    HasLaw (fun ω ↦ H ω - condLmmse (fun _ : Unit ↦ μ) (fun _ ↦ C) A S_n () (Y ω))
      (complexGaussianEuclidean 0 (L_R * Matrix.fromBlocks C 0 0 S_n * L_Rᴴ)) P := by
  intro W L_R
  have hZ := hasLaw_sumElim_of_indepFun_properComplexGaussianMeasure hC hSn.posSemidef
    (hasLaw_complexGaussianEuclidean_iff_ofLp.mp hH)
    (hasLaw_complexGaussianEuclidean_iff_ofLp.mp hN)
    (hHN.comp (EuclideanSpace.equiv ι ℂ).continuous.measurable
      (EuclideanSpace.equiv ν ℂ).continuous.measurable)
  let cR : ι → ℂ := -((1 - W * A) *ᵥ μ.ofLp)
  have hAff := hZ.affine_properComplexGaussianMeasure
    (posSemidef_fromBlocks_zero hC hSn.posSemidef) L_R cR
  have hm0 : L_R *ᵥ Sum.elim μ.ofLp (0 : EuclideanSpace ℂ ν).ofLp + cR = 0 := by
    change Matrix.fromCols (1 - W * A) (-W) *ᵥ Sum.elim μ.ofLp 0 + cR = 0
    rw [Matrix.fromCols_mulVec_sumElim, Matrix.mulVec_zero, add_zero, add_neg_cancel]
  rw [hm0] at hAff
  refine hasLaw_complexGaussianEuclidean_iff_ofLp.mpr ?_
  have hpt : (fun ω ↦ (H ω - condLmmse (fun _ : Unit ↦ μ) (fun _ ↦ C) A S_n () (Y ω)).ofLp) =
      fun ω ↦ L_R *ᵥ Sum.elim (H ω).ofLp (N ω).ofLp + cR := by
    funext ω
    simp only [L_R, cR, W, hY ω, condLmmse_ofLp, linearObservation_ofLp, WithLp.ofLp_sub,
      Matrix.fromCols_mulVec_sumElim, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    abel
  rwa [hpt]

/-- Independence of the Wiener residual `R = H - t_θ(Y)` and the linear observation `Y = A H + N`
for ANY positive-semidefinite signal covariance `C` and positive-definite noise covariance `S_n`. -/
theorem indepFun_wienerResidual_obs {Ω ν ι : Type*} [MeasurableSpace Ω]
    [Fintype ν] [Fintype ι] [DecidableEq ν] [DecidableEq ι]
    {P : Measure Ω} {H : Ω → EuclideanSpace ℂ ι} {N Y : Ω → EuclideanSpace ℂ ν}
    {μ : EuclideanSpace ℂ ι} {C : Matrix ι ι ℂ} {A : Matrix ν ι ℂ} {S_n : Matrix ν ν ℂ}
    (hC : C.PosSemidef) (hSn : S_n.PosDef)
    (hH : HasLaw H (complexGaussianEuclidean μ C) P)
    (hN : HasLaw N (complexGaussianEuclidean 0 S_n) P)
    (hHN : IndepFun H N P) (hY : ∀ ω, Y ω = linearObservation A (H ω) (N ω)) :
    IndepFun (fun ω ↦ H ω - condLmmse (fun _ : Unit ↦ μ) (fun _ ↦ C) A S_n () (Y ω)) Y P := by
  have hZ := hasLaw_sumElim_of_indepFun_properComplexGaussianMeasure hC hSn.posSemidef
    (hasLaw_complexGaussianEuclidean_iff_ofLp.mp hH)
    (hasLaw_complexGaussianEuclidean_iff_ofLp.mp hN)
    (hHN.comp (EuclideanSpace.equiv ι ℂ).continuous.measurable
      (EuclideanSpace.equiv ν ℂ).continuous.measurable)
  let W := condLmmseGain C A S_n
  let Sy := A * C * Aᴴ + S_n
  have hSy_inv : Sy⁻¹ * Sy = 1 :=
    Matrix.nonsing_inv_mul Sy ((Matrix.isUnit_iff_isUnit_det Sy).mp (posDef_obsCov hC hSn).isUnit)
  let L_R : Matrix ι (ι ⊕ ν) ℂ := Matrix.fromCols (1 - W * A) (-W)
  let L_Y : Matrix ν (ι ⊕ ν) ℂ := Matrix.fromCols A 1
  have hcross : L_R * Matrix.fromBlocks C 0 0 S_n * L_Yᴴ = 0 := by
    have hLYH : L_Yᴴ = Matrix.fromRows Aᴴ 1 := by
      ext (i | j) k <;> simp [L_Y, Matrix.one_apply, eq_comm]
    rw [hLYH, Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
    simp only [W, condLmmseGain_def, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one,
      Matrix.sub_mul, Matrix.one_mul, Matrix.neg_mul]
    have hcancel : C * Aᴴ * Sy⁻¹ * A * C * Aᴴ + C * Aᴴ * Sy⁻¹ * S_n = C * Aᴴ := by
      calc C * Aᴴ * Sy⁻¹ * A * C * Aᴴ + C * Aᴴ * Sy⁻¹ * S_n
          = C * Aᴴ * (Sy⁻¹ * Sy) := by simp only [Sy, Matrix.mul_add, Matrix.mul_assoc]
        _ = C * Aᴴ := by rw [hSy_inv, Matrix.mul_one]
    change C * Aᴴ - C * Aᴴ * Sy⁻¹ * A * C * Aᴴ + -(C * Aᴴ * Sy⁻¹ * S_n) = 0
    rw [← sub_eq_add_neg, sub_sub, hcancel, sub_self]
  have hind_lin := (indepFun_mulVec_of_hasLaw_properComplexGaussianMeasure_iff
    (posSemidef_fromBlocks_zero hC hSn.posSemidef) hZ L_R L_Y).mpr hcross
  let cR : ι → ℂ := -((1 - W * A) *ᵥ μ.ofLp)
  have hm_R : Measurable (fun u : ι → ℂ ↦ WithLp.toLp 2 (u + cR) : (ι → ℂ) → EuclideanSpace ℂ ι) :=
    (EuclideanSpace.equiv ι ℂ).symm.continuous.measurable.comp (measurable_id.add_const cR)
  have hm_Y : Measurable (WithLp.toLp 2 : (ν → ℂ) → EuclideanSpace ℂ ν) :=
    (EuclideanSpace.equiv ν ℂ).symm.continuous.measurable
  have hind_comp := hind_lin.comp hm_R hm_Y
  have hR_eq : (fun ω ↦ WithLp.toLp 2 (L_R *ᵥ Sum.elim (H ω).ofLp (N ω).ofLp + cR)) =
      fun ω ↦ H ω - condLmmse (fun _ : Unit ↦ μ) (fun _ ↦ C) A S_n () (Y ω) := by
    funext ω; apply (EuclideanSpace.equiv ι ℂ).injective
    simp only [EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv, L_R, cR, W, hY ω,
      condLmmse_ofLp, linearObservation_ofLp, WithLp.ofLp_sub, Matrix.fromCols_mulVec_sumElim,
      Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    abel
  have hY_eq : (fun ω ↦ WithLp.toLp 2 (L_Y *ᵥ Sum.elim (H ω).ofLp (N ω).ofLp)) = Y := by
    funext ω; simp [L_Y, hY ω, linearObservation_def]
  simpa only [Function.comp_def, hR_eq, hY_eq] using hind_comp

/-- The Wiener residual `H - t_θ(Y)` has zero mean under any positive-semidefinite `C` and
positive-definite `S_n`. -/
theorem integral_wienerResidual_eq_zero {Ω ν ι : Type*} [MeasurableSpace Ω]
    [Fintype ν] [Fintype ι] [DecidableEq ν] [DecidableEq ι]
    {P : Measure Ω} {H : Ω → EuclideanSpace ℂ ι} {N Y : Ω → EuclideanSpace ℂ ν}
    {μ : EuclideanSpace ℂ ι} {C : Matrix ι ι ℂ} {A : Matrix ν ι ℂ} {S_n : Matrix ν ν ℂ}
    (hC : C.PosSemidef) (hSn : S_n.PosDef)
    (hH : HasLaw H (complexGaussianEuclidean μ C) P)
    (hN : HasLaw N (complexGaussianEuclidean 0 S_n) P)
    (hHN : IndepFun H N P) (hY : ∀ ω, Y ω = linearObservation A (H ω) (N ω)) :
    ∫ ω, (H ω - condLmmse (fun _ : Unit ↦ μ) (fun _ ↦ C) A S_n () (Y ω)) ∂P = 0 :=
  (integrable_and_integral_of_hasLaw_complexGaussianEuclidean
    (hasLaw_wienerResidual hC hSn hH hN hHN hY)).2

/-- Fixed-parameter complex Gaussian conditional expectation theorem: for ANY positive-semidefinite
covariance `C` and positive-definite noise covariance `S_n`, `P[H | σ(Y)] =ᵐ[P] t_θ(Y)`. -/
theorem condExp_fixed_complexGaussian_eq_condLmmse {Ω ν ι : Type*} [MeasurableSpace Ω]
    [Fintype ν] [Fintype ι] [DecidableEq ν] [DecidableEq ι]
    {P : Measure Ω} {H : Ω → EuclideanSpace ℂ ι} {N Y : Ω → EuclideanSpace ℂ ν}
    {μ : EuclideanSpace ℂ ι} {C : Matrix ι ι ℂ} {A : Matrix ν ι ℂ} {S_n : Matrix ν ν ℂ}
    (hC : C.PosSemidef) (hSn : S_n.PosDef)
    (hH : HasLaw H (complexGaussianEuclidean μ C) P)
    (hN : HasLaw N (complexGaussianEuclidean 0 S_n) P)
    (hHN : IndepFun H N P) (hY_meas : Measurable Y)
    (hY : ∀ ω, Y ω = linearObservation A (H ω) (N ω)) :
    P[H | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
      fun ω ↦ condLmmse (fun _ : Unit ↦ μ) (fun _ ↦ C) A S_n () (Y ω) := by
  let _ : IsProbabilityMeasure P := hH.isProbabilityMeasure
  let g : EuclideanSpace ℂ ν → EuclideanSpace ℂ ι :=
    condLmmse (fun _ : Unit ↦ μ) (fun _ ↦ C) A S_n ()
  have hg_cont : Continuous g := by
    have hg_eq : g = fun y ↦
        μ + WithLp.toLp 2 (condLmmseGain C A S_n *ᵥ (y.ofLp - A *ᵥ μ.ofLp)) :=
      funext (condLmmse_def _ _ A S_n ())
    rw [hg_eq]; fun_prop
  let T : Ω → EuclideanSpace ℂ ι := fun ω ↦ g (Y ω)
  let R : Ω → EuclideanSpace ℂ ι := fun ω ↦ H ω - T ω
  have hH_int : Integrable H P :=
    (integrable_and_integral_of_hasLaw_complexGaussianEuclidean hH).1
  have hR_int : Integrable R P :=
    (integrable_and_integral_of_hasLaw_complexGaussianEuclidean
      (hasLaw_wienerResidual hC hSn hH hN hHN hY)).1
  have hT_int : Integrable T P := by
    have hsub : T = fun ω ↦ H ω - R ω := funext fun ω ↦ (sub_sub_cancel (H ω) (T ω)).symm
    rw [hsub]; exact hH_int.sub hR_int
  have hT_sm : StronglyMeasurable[MeasurableSpace.comap Y inferInstance] T :=
    hg_cont.stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl)
  let H₀ : Ω → EuclideanSpace ℂ ι := hH.aemeasurable.mk H
  let R₀ : Ω → EuclideanSpace ℂ ι := fun ω ↦ H₀ ω - T ω
  have hR₀_meas : Measurable R₀ :=
    hH.aemeasurable.measurable_mk.sub (hg_cont.measurable.comp hY_meas)
  have hR_ae : R =ᵐ[P] R₀ := by
    filter_upwards [hH.aemeasurable.ae_eq_mk] with ω hω; simp [R, R₀, H₀, hω]
  have hind_R₀ : IndepFun R₀ Y P :=
    (indepFun_wienerResidual_obs hC hSn hH hN hHN hY).congr hR_ae Filter.EventuallyEq.rfl
  have hcond_R₀ : P[R₀ | MeasurableSpace.comap Y inferInstance] =ᵐ[P] fun _ ↦ ∫ ω, R₀ ω ∂P :=
    condExp_indep_eq hR₀_meas.comap_le hY_meas.comap_le
      (stronglyMeasurable_id.comp_measurable (Measurable.of_comap_le le_rfl)) hind_R₀
  have hint_R₀ : ∫ ω, R₀ ω ∂P = 0 := by
    rw [integral_congr_ae hR_ae.symm]
    exact integral_wienerResidual_eq_zero hC hSn hH hN hHN hY
  have hcond_R : P[R | MeasurableSpace.comap Y inferInstance] =ᵐ[P] 0 := by
    refine (condExp_congr_ae hR_ae).trans (hcond_R₀.trans ?_)
    filter_upwards with _; exact hint_R₀
  have hH_decomp : H = R + T := funext fun ω ↦ (sub_add_cancel (H ω) (T ω)).symm
  have hcond_T : P[T | MeasurableSpace.comap Y inferInstance] = T :=
    condExp_of_stronglyMeasurable hY_meas.comap_le hT_sm hT_int
  calc P[H | MeasurableSpace.comap Y inferInstance]
      = P[R + T | MeasurableSpace.comap Y inferInstance] := by rw [hH_decomp]
    _ =ᵐ[P] P[R | MeasurableSpace.comap Y inferInstance] +
        P[T | MeasurableSpace.comap Y inferInstance] :=
        condExp_add hR_int hT_int (MeasurableSpace.comap Y inferInstance)
    _ =ᵐ[P] T := by filter_upwards [hcond_R] with ω hRω; simp [hRω, hcond_T]

private theorem measurable_matrix_inv {α ν : Type*} [MeasurableSpace α] [Fintype ν] [DecidableEq ν]
    {M : α → Matrix ν ν ℂ} (hM : Measurable M) :
    Measurable fun a ↦ (M a)⁻¹ := by
  have hdet : Measurable fun a ↦ (M a).det := continuous_id.matrix_det.measurable.comp hM
  have hadj : Measurable fun a ↦ (M a).adjugate := continuous_id.matrix_adjugate.measurable.comp hM
  have hrinv : Measurable fun a ↦ Ring.inverse (M a).det := by
    rw [Ring.inverse_eq_inv']; exact hdet.inv
  have heq : (fun a ↦ (M a)⁻¹) = fun a ↦ Ring.inverse (M a).det • (M a).adjugate :=
    funext fun a ↦ Matrix.inv_def (M a)
  rw [heq]
  exact hrinv.smul hadj

private theorem measurable_uncurry_condLmmse {κ ν ι : Type*} [MeasurableSpace κ]
    [Fintype ν] [Fintype ι] [DecidableEq ν]
    {μ_θ : κ → EuclideanSpace ℂ ι} {C_θ : κ → Matrix ι ι ℂ}
    (hμ : Measurable μ_θ) (hC : Measurable C_θ) (A : Matrix ν ι ℂ) (S_n : Matrix ν ν ℂ) :
    Measurable fun p : κ × EuclideanSpace ℂ ν ↦ condLmmse μ_θ C_θ A S_n p.1 p.2 := by
  have hSy : Measurable fun z₀ : κ ↦ A * C_θ z₀ * Aᴴ + S_n := by fun_prop
  have hInv : Measurable fun z₀ : κ ↦ (A * C_θ z₀ * Aᴴ + S_n)⁻¹ := measurable_matrix_inv hSy
  simp_rw [condLmmse_def, condLmmseGain_def]
  fun_prop

/-- Conditional expectation `P[h | σ(z, y)] =ᵐ[P] t_θ(z, y)` (`eq:lmmse-vae`,
`content/model.tex:32`) in the conditionally Gaussian VAE model, valid for any measurable
positive-semidefinite covariance map `C_θ` and positive-definite noise covariance `S_n`. -/
theorem condExp_signal_given_latent_obs {Ω κ ν ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace κ] [Fintype ν] [Fintype ι] [DecidableEq ν] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {z : Ω → κ} {h : Ω → EuclideanSpace ℂ ι} {n y : Ω → EuclideanSpace ℂ ν}
    {μ_θ : κ → EuclideanSpace ℂ ι} {C_θ : κ → Matrix ι ι ℂ}
    {A : Matrix ν ι ℂ} {S_n : Matrix ν ν ℂ}
    (hz : Measurable z) (hh_lp : MemLp h 1 P) (hh_meas : Measurable h)
    (hn : HasLaw n (complexGaussianEuclidean 0 S_n) P)
    (hindep : IndepFun (fun ω ↦ (z ω, h ω)) n P)
    (hμ : Measurable μ_θ) (hC_meas : Measurable C_θ)
    (hC_psd : ∀ z₀, (C_θ z₀).PosSemidef) (hSn : S_n.PosDef)
    (h_cg : condDistrib h z P =ᵐ[P.map z] cgDecoderKernel μ_θ C_θ)
    (hy_meas : Measurable y) (hy : ∀ ω, y ω = linearObservation A (h ω) (n ω)) :
    P[h | MeasurableSpace.comap (fun ω ↦ (z ω, y ω)) inferInstance] =ᵐ[P]
      fun ω ↦ condLmmse μ_θ C_θ A S_n (z ω) (y ω) := by
  let ZY : Ω → κ × EuclideanSpace ℂ ν := fun ω ↦ (z ω, y ω)
  have hZY_meas : Measurable ZY := hz.prodMk hy_meas
  have hh_int : Integrable h P := memLp_one_iff_integrable.mp hh_lp
  let μZ : Measure κ := P.map z
  have : IsProbabilityMeasure μZ :=
    (Measure.isProbabilityMeasure_map_iff hz.aemeasurable).mpr inferInstance
  let κDec : Kernel κ (EuclideanSpace ℂ ι) := cgDecoderKernel μ_θ C_θ
  let μN : Measure (EuclideanSpace ℂ ν) := complexGaussianEuclidean 0 S_n
  have h_zh : P.map (fun ω ↦ (z ω, h ω)) = μZ ⊗ₘ κDec :=
    (condDistrib_ae_eq_iff_measure_eq_compProd hz.aemeasurable hh_meas.aemeasurable κDec).mp h_cg
  let Ξ : Ω → (κ × EuclideanSpace ℂ ι) × EuclideanSpace ℂ ν := fun ω ↦ ((z ω, h ω), n ω)
  have hΞ_aem : AEMeasurable Ξ P := (hz.prodMk hh_meas).aemeasurable.prodMk hn.aemeasurable
  have h_joint : P.map Ξ = (μZ ⊗ₘ κDec).prod μN := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hz.prodMk hh_meas).aemeasurable
      hn.aemeasurable).mp hindep, h_zh, hn.map_eq]
  let g : κ × EuclideanSpace ℂ ν → EuclideanSpace ℂ ι :=
    fun p ↦ condLmmse μ_θ C_θ A S_n p.1 p.2
  have hg_meas : Measurable g := measurable_uncurry_condLmmse hμ hC_meas A S_n
  let Yf : EuclideanSpace ℂ ι × EuclideanSpace ℂ ν → EuclideanSpace ℂ ν :=
    fun p ↦ linearObservation A p.1 p.2
  have hYf_meas : Measurable Yf := by simp only [Yf, linearObservation_def]; fun_prop
  let Qf : κ → Measure (EuclideanSpace ℂ ι × EuclideanSpace ℂ ν) :=
    fun z₀ ↦ (complexGaussianEuclidean (μ_θ z₀) (C_θ z₀)).prod μN
  have h_fiber : ∀ z₀ : κ,
      (Qf z₀)[Prod.fst | MeasurableSpace.comap Yf inferInstance] =ᵐ[Qf z₀]
        fun p ↦ g (z₀, Yf p) := by
    intro z₀
    have hH_f : HasLaw Prod.fst (complexGaussianEuclidean (μ_θ z₀) (C_θ z₀)) (Qf z₀) :=
      ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩
    have hN_f : HasLaw Prod.snd μN (Qf z₀) := ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩
    have hHN_f : IndepFun Prod.fst Prod.snd (Qf z₀) := by
      rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        measurable_snd.aemeasurable]
      simp [Qf]
    refine (condExp_fixed_complexGaussian_eq_condLmmse (hC_psd z₀) hSn hH_f hN_f hHN_f hYf_meas
      (fun _ ↦ rfl)).trans (ae_of_all _ fun p ↦ ?_)
    simp [g, condLmmse_def]
  have h_tonelli : ∀ {F : (κ × EuclideanSpace ℂ ι) × EuclideanSpace ℂ ν → ℝ≥0∞},
      Measurable F → ∫⁻ ω, F (Ξ ω) ∂P = ∫⁻ z₀, (∫⁻ p, F ((z₀, p.1), p.2) ∂Qf z₀) ∂μZ := by
    intro F hF
    rw [← lintegral_map' hF.aemeasurable hΞ_aem, h_joint, lintegral_prod F hF.aemeasurable,
      Measure.lintegral_compProd hF.lintegral_prod_right']
    refine lintegral_congr fun z₀ ↦ ?_
    dsimp only [κDec]
    rw [cgDecoderKernel_apply hμ hC_meas z₀]
    exact (lintegral_prod (fun p : EuclideanSpace ℂ ι × EuclideanSpace ℂ ν ↦ F ((z₀, p.1), p.2))
      (hF.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable).symm
  let Gest : (κ × EuclideanSpace ℂ ι) × EuclideanSpace ℂ ν → EuclideanSpace ℂ ι :=
    fun q ↦ g (q.1.1, Yf (q.1.2, q.2))
  have hGest_meas : Measurable Gest :=
    hg_meas.comp ((measurable_fst.comp measurable_fst).prodMk
      (hYf_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have h_est_eq : (fun ω ↦ g (ZY ω)) = fun ω ↦ Gest (Ξ ω) := by
    funext ω; simp [ZY, Gest, Ξ, Yf, hy ω]
  have h_est_int : Integrable (fun ω ↦ g (ZY ω)) P := by
    refine ⟨(hg_meas.comp hZY_meas).aestronglyMeasurable, ?_⟩
    change (∫⁻ ω, ‖(fun ω' ↦ g (ZY ω')) ω‖ₑ ∂P) < ⊤
    rw [h_est_eq, h_tonelli hGest_meas.eNorm]
    have hle : (∫⁻ z₀, (∫⁻ p, ‖Gest ((z₀, p.1), p.2)‖ₑ ∂Qf z₀) ∂μZ) ≤
        ∫⁻ z₀, (∫⁻ p, ‖p.1‖ₑ ∂Qf z₀) ∂μZ := by
      refine lintegral_mono fun z₀ ↦ ?_
      have : IsProbabilityMeasure (Qf z₀) := inferInstanceAs
        (IsProbabilityMeasure ((complexGaussianEuclidean (μ_θ z₀) (C_θ z₀)).prod μN))
      simp only [Gest, Prod.mk.eta]
      rw [← eLpNorm_one_eq_lintegral_eNorm (f := fun p ↦ g (z₀, Yf p))
          (hg_meas.comp (measurable_const.prodMk hYf_meas)).aestronglyMeasurable,
        ← eLpNorm_one_eq_lintegral_eNorm measurable_fst.aestronglyMeasurable,
        ← eLpNorm_congr_ae (h_fiber z₀)]
      exact eLpNorm_condExp_le_eLpNorm Prod.fst le_rfl
    have hh_ton : ∫⁻ z₀, (∫⁻ p, ‖p.1‖ₑ ∂Qf z₀) ∂μZ = ∫⁻ ω, ‖h ω‖ₑ ∂P :=
      (h_tonelli (F := fun q ↦ ‖q.1.2‖ₑ) (measurable_snd.comp measurable_fst).eNorm).symm
    exact lt_of_le_of_lt hle (hh_ton.trans_lt hh_int.hasFiniteIntegral)
  have hg_sm : StronglyMeasurable[MeasurableSpace.comap ZY inferInstance] (fun ω ↦ g (ZY ω)) :=
    hg_meas.stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hZY_meas.comap_le hh_int
    (fun _ _ _ ↦ h_est_int.integrableOn) (fun t ht _ ↦ ?_) hg_sm.aestronglyMeasurable).symm
  rcases ht with ⟨s, hs, rfl⟩
  let Φ : (κ × EuclideanSpace ℂ ι) × EuclideanSpace ℂ ν → κ × EuclideanSpace ℂ ν :=
    fun q ↦ (q.1.1, Yf (q.1.2, q.2))
  have hΦ_meas : Measurable Φ :=
    (measurable_fst.comp measurable_fst).prodMk
      (hYf_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  let Ψ₁ : (κ × EuclideanSpace ℂ ι) × EuclideanSpace ℂ ν → EuclideanSpace ℂ ι :=
    (Φ ⁻¹' s).indicator fun q ↦ q.1.2
  let Ψ₂ : (κ × EuclideanSpace ℂ ι) × EuclideanSpace ℂ ν → EuclideanSpace ℂ ι :=
    (Φ ⁻¹' s).indicator Gest
  have hΨ₁_meas : Measurable Ψ₁ :=
    (measurable_snd.comp measurable_fst).indicator (hs.preimage hΦ_meas)
  have hΨ₂_meas : Measurable Ψ₂ := hGest_meas.indicator (hs.preimage hΦ_meas)
  have hΨ₁_comp : Ψ₁ ∘ Ξ = (ZY ⁻¹' s).indicator h := by
    funext ω
    have hmem : Ξ ω ∈ Φ ⁻¹' s ↔ ω ∈ ZY ⁻¹' s := by simp [Φ, Ξ, ZY, Yf, hy ω]
    by_cases hw : ω ∈ ZY ⁻¹' s
    · dsimp only [Ψ₁, Function.comp_apply]
      rw [Set.indicator_of_mem (hmem.mpr hw), Set.indicator_of_mem hw]
    · dsimp only [Ψ₁, Function.comp_apply]
      rw [Set.indicator_of_notMem (mt hmem.mp hw), Set.indicator_of_notMem hw]
  have hΨ₂_comp : Ψ₂ ∘ Ξ = (ZY ⁻¹' s).indicator (fun ω ↦ g (ZY ω)) := by
    funext ω
    have hmem : Ξ ω ∈ Φ ⁻¹' s ↔ ω ∈ ZY ⁻¹' s := by simp [Φ, Ξ, ZY, Yf, hy ω]
    by_cases hw : ω ∈ ZY ⁻¹' s
    · dsimp only [Ψ₂, Function.comp_apply]
      rw [Set.indicator_of_mem (hmem.mpr hw), Set.indicator_of_mem hw]
      simp [Gest, Ξ, ZY, Yf, hy ω]
    · dsimp only [Ψ₂, Function.comp_apply]
      rw [Set.indicator_of_notMem (mt hmem.mp hw), Set.indicator_of_notMem hw]
  have hΨ₁_int : Integrable Ψ₁ ((μZ ⊗ₘ κDec).prod μN) := by
    rw [← h_joint, integrable_map_measure hΨ₁_meas.aestronglyMeasurable hΞ_aem, hΨ₁_comp]
    exact hh_int.indicator (hs.preimage hZY_meas)
  have hΨ₂_int : Integrable Ψ₂ ((μZ ⊗ₘ κDec).prod μN) := by
    rw [← h_joint, integrable_map_measure hΨ₂_meas.aestronglyMeasurable hΞ_aem, hΨ₂_comp]
    exact h_est_int.indicator (hs.preimage hZY_meas)
  rw [← integral_indicator (hs.preimage hZY_meas), ← integral_indicator (hs.preimage hZY_meas),
    ← hΨ₂_comp, ← hΨ₁_comp]
  change ∫ ω, Ψ₂ (Ξ ω) ∂P = ∫ ω, Ψ₁ (Ξ ω) ∂P
  rw [← integral_map hΞ_aem (h_joint ▸ hΨ₂_int.aestronglyMeasurable),
    ← integral_map hΞ_aem (h_joint ▸ hΨ₁_int.aestronglyMeasurable), h_joint,
    integral_prod Ψ₂ hΨ₂_int, integral_prod Ψ₁ hΨ₁_int,
    Measure.integral_compProd hΨ₂_int.integral_prod_left,
    Measure.integral_compProd hΨ₁_int.integral_prod_left]
  refine integral_congr_ae (ae_of_all μZ fun z₀ ↦ ?_)
  dsimp only [κDec]
  rw [cgDecoderKernel_apply hμ hC_meas z₀]
  let sz : Set (EuclideanSpace ℂ ν) := Prod.mk z₀ ⁻¹' s
  have hsz : MeasurableSet sz := hs.preimage measurable_prodMk_left
  have : IsProbabilityMeasure (Qf z₀) := inferInstanceAs
    (IsProbabilityMeasure ((complexGaussianEuclidean (μ_θ z₀) (C_θ z₀)).prod μN))
  have hHf_int : Integrable (Prod.fst : EuclideanSpace ℂ ι × EuclideanSpace ℂ ν → _) (Qf z₀) :=
    (integrable_and_integral_of_hasLaw_complexGaussianEuclidean
      ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩).1
  have hGf_int : Integrable (fun p : EuclideanSpace ℂ ι × EuclideanSpace ℂ ν ↦ g (z₀, Yf p))
      (Qf z₀) :=
    integrable_condExp.congr (h_fiber z₀)
  have hF₁_eq : (fun p : EuclideanSpace ℂ ι × EuclideanSpace ℂ ν ↦ Ψ₁ ((z₀, p.1), p.2)) =
      (Yf ⁻¹' sz).indicator Prod.fst := by
    funext p; by_cases hp : (z₀, Yf p) ∈ s <;> simp [Ψ₁, Φ, sz, hp]
  have hF₂_eq : (fun p : EuclideanSpace ℂ ι × EuclideanSpace ℂ ν ↦ Ψ₂ ((z₀, p.1), p.2)) =
      (Yf ⁻¹' sz).indicator (fun p ↦ g (z₀, Yf p)) := by
    funext p; by_cases hp : (z₀, Yf p) ∈ s <;> simp [Ψ₂, Φ, Gest, sz, hp]
  have hF₁_int : Integrable (fun p : EuclideanSpace ℂ ι × EuclideanSpace ℂ ν ↦
      Ψ₁ ((z₀, p.1), p.2)) (Qf z₀) := by
    rw [hF₁_eq]; exact hHf_int.indicator (hsz.preimage hYf_meas)
  have hF₂_int : Integrable (fun p : EuclideanSpace ℂ ι × EuclideanSpace ℂ ν ↦
      Ψ₂ ((z₀, p.1), p.2)) (Qf z₀) := by
    rw [hF₂_eq]; exact hGf_int.indicator (hsz.preimage hYf_meas)
  rw [← integral_prod _ hF₂_int, ← integral_prod _ hF₁_int, hF₂_eq, hF₁_eq,
    integral_indicator (hsz.preimage hYf_meas), integral_indicator (hsz.preimage hYf_meas)]
  have hm_sz : MeasurableSet[MeasurableSpace.comap Yf inferInstance] (Yf ⁻¹' sz) := ⟨sz, hsz, rfl⟩
  rw [← setIntegral_condExp hYf_meas.comap_le hHf_int hm_sz]
  exact setIntegral_congr_ae (hsz.preimage hYf_meas) ((h_fiber z₀).symm.mono fun _ hp _ ↦ hp)

/-- Combined tower + conditional LMMSE identity (`eq:total_exp` + `eq:lmmse-vae`,
`content/model.tex:20-34`): `P[h | σ(y)] =ᵐ[P] P[t_θ(z, y) | σ(y)]`. -/
theorem condExp_signal_given_obs_eq_condExp_condLmmse {Ω κ ν ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace κ] [Fintype ν] [Fintype ι] [DecidableEq ν] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {z : Ω → κ} {h : Ω → EuclideanSpace ℂ ι} {n y : Ω → EuclideanSpace ℂ ν}
    {μ_θ : κ → EuclideanSpace ℂ ι} {C_θ : κ → Matrix ι ι ℂ}
    {A : Matrix ν ι ℂ} {S_n : Matrix ν ν ℂ}
    (hz : Measurable z) (hh_lp : MemLp h 1 P) (hh_meas : Measurable h)
    (hn : HasLaw n (complexGaussianEuclidean 0 S_n) P)
    (hindep : IndepFun (fun ω ↦ (z ω, h ω)) n P)
    (hμ : Measurable μ_θ) (hC_meas : Measurable C_θ)
    (hC_psd : ∀ z₀, (C_θ z₀).PosSemidef) (hSn : S_n.PosDef)
    (h_cg : condDistrib h z P =ᵐ[P.map z] cgDecoderKernel μ_θ C_θ)
    (hy_meas : Measurable y) (hy : ∀ ω, y ω = linearObservation A (h ω) (n ω)) :
    P[h | MeasurableSpace.comap y inferInstance] =ᵐ[P]
      P[fun ω ↦ condLmmse μ_θ C_θ A S_n (z ω) (y ω) | MeasurableSpace.comap y inferInstance] :=
  (condExp_signal_eq_tower P hz hy_meas h).trans
    (condExp_congr_ae
      (condExp_signal_given_latent_obs hz hh_lp hh_meas hn hindep hμ hC_meas hC_psd hSn h_cg
        hy_meas hy))

/-! ### 4. `VAE-real` Observation Law & Monte Carlo Estimator Properties -/

/-- `VAE-real` conditional observation law (`content/model.tex:140-151`): when `H` has law
`N_ℂ(μ_θ(z), C_θ(z))` and independent noise `N` has law `N_ℂ(0, S_n)`, the linear observation
`A H + N` has law `N_ℂ(A μ_θ(z), A C_θ(z) Aᴴ + S_n)`. -/
theorem vaeReal_obs_condLaw {Ω κ ν ι : Type*} [MeasurableSpace Ω]
    [Fintype ν] [Fintype ι] [DecidableEq ν] [DecidableEq ι]
    {P : Measure Ω} {H : Ω → EuclideanSpace ℂ ι} {N : Ω → EuclideanSpace ℂ ν}
    (μ_θ : κ → EuclideanSpace ℂ ι) (C_θ : κ → Matrix ι ι ℂ)
    (A : Matrix ν ι ℂ) (S_n : Matrix ν ν ℂ) (z : κ)
    (hC : (C_θ z).PosSemidef) (hSn : S_n.PosSemidef)
    (hH : HasLaw H (complexGaussianEuclidean (μ_θ z) (C_θ z)) P)
    (hN : HasLaw N (complexGaussianEuclidean 0 S_n) P) (hHN : IndepFun H N P) :
    HasLaw (fun ω ↦ linearObservation A (H ω) (N ω))
      (complexGaussianEuclidean (vaeRealObsMean A μ_θ z) (vaeRealObsCov A C_θ S_n z)) P := by
  have hZ := hasLaw_sumElim_of_indepFun_properComplexGaussianMeasure hC hSn
    (hasLaw_complexGaussianEuclidean_iff_ofLp.mp hH)
    (hasLaw_complexGaussianEuclidean_iff_ofLp.mp hN)
    (hHN.comp (EuclideanSpace.equiv ι ℂ).continuous.measurable
      (EuclideanSpace.equiv ν ℂ).continuous.measurable)
  let L_Y : Matrix ν (ι ⊕ ν) ℂ := Matrix.fromCols A 1
  have hAff := hZ.affine_properComplexGaussianMeasure (posSemidef_fromBlocks_zero hC hSn) L_Y 0
  have hm_eq : L_Y *ᵥ Sum.elim (μ_θ z).ofLp (0 : EuclideanSpace ℂ ν).ofLp + 0 =
      (vaeRealObsMean A μ_θ z).ofLp := by
    rw [vaeRealObsMean_ofLp]
    change Matrix.fromCols A (1 : Matrix ν ν ℂ) *ᵥ Sum.elim (μ_θ z).ofLp 0 + 0 = A *ᵥ (μ_θ z).ofLp
    rw [Matrix.fromCols_mulVec_sumElim, Matrix.mulVec_zero, add_zero, add_zero]
  have hcov_eq : L_Y * Matrix.fromBlocks (C_θ z) 0 0 S_n * L_Yᴴ = vaeRealObsCov A C_θ S_n z := by
    have hLYH : L_Yᴴ = Matrix.fromRows Aᴴ 1 := by
      ext (i | j) k <;> simp [L_Y, Matrix.one_apply, eq_comm]
    rw [hLYH, Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows, vaeRealObsCov_def]
    simp
  rw [hm_eq, hcov_eq] at hAff
  refine hasLaw_complexGaussianEuclidean_iff_ofLp.mpr ?_
  have hpt : (fun ω ↦ (linearObservation A (H ω) (N ω)).ofLp) =
      fun ω ↦ L_Y *ᵥ Sum.elim (H ω).ofLp (N ω).ofLp + 0 := by
    funext ω; simp [L_Y]
  rwa [hpt]

/-- Evaluating `reparameterizeLatent` at zero auxiliary noise returns the encoder mean `μ_φ`. -/
@[simp]
theorem reparameterizeLatent_zero {τ : Type*} (μ_φ : EuclideanSpace ℝ τ) (σ_φ : τ → ℝ) :
    reparameterizeLatent μ_φ σ_φ 0 = μ_φ := by
  ext i; simp

/-- Single-sample zero-noise `mcVaeEstimator` equals `mapVaeEstimator` (`eq:vae-estimator-mu`,
`content/model.tex:63`). -/
theorem mcVaeEstimator_one_zero_noise {τ ν ι : Type*} [Fintype ν] [Fintype ι] [DecidableEq ν]
    (μ_θ : EuclideanSpace ℝ τ → EuclideanSpace ℂ ι)
    (C_θ : EuclideanSpace ℝ τ → Matrix ι ι ℂ)
    (μ_φ : EuclideanSpace ℂ ν → EuclideanSpace ℝ τ)
    (σ_φ : EuclideanSpace ℂ ν → τ → ℝ)
    (A : Matrix ν ι ℂ) (S_n : Matrix ν ν ℂ) (y : EuclideanSpace ℂ ν) :
    mcVaeEstimator 1 μ_θ C_θ A S_n (fun _ ↦ reparameterizeLatent (μ_φ y) (σ_φ y) 0) y =
      mapVaeEstimator μ_θ C_θ μ_φ A S_n y := by
  rw [mcVaeEstimator_def, mapVaeEstimator_def]; simp

/-- Unbiasedness of the `K`-sample Monte Carlo VAE estimator (`eq:vae-estimator`,
`content/model.tex:48-53`): for `0 < K` and latent samples `Z k` with law `q_φ y`, the expectation
of `mcVaeEstimator` equals `vaeVariationalEstimator`. -/
theorem integral_mcVaeEstimator_eq {Ω κ ν ι : Type*} [MeasurableSpace Ω] [MeasurableSpace κ]
    [Fintype ν] [Fintype ι] [DecidableEq ν] {P : Measure Ω} [IsProbabilityMeasure P]
    {K : ℕ} (hK : 0 < K) {Z : Fin K → Ω → κ} (q_φ : EuclideanSpace ℂ ν → Measure κ)
    (μ_θ : κ → EuclideanSpace ℂ ι) (C_θ : κ → Matrix ι ι ℂ)
    (A : Matrix ν ι ℂ) (S_n : Matrix ν ν ℂ) (y : EuclideanSpace ℂ ν)
    (hZ_law : ∀ k : Fin K, HasLaw (Z k) (q_φ y) P)
    (h_lp : MemLp (fun z ↦ condLmmse μ_θ C_θ A S_n z y) 2 (q_φ y)) :
    ∫ ω, mcVaeEstimator K μ_θ C_θ A S_n (fun k ↦ Z k ω) y ∂P =
      vaeVariationalEstimator q_φ μ_θ C_θ A S_n y := by
  let f : κ → EuclideanSpace ℂ ι := fun z ↦ condLmmse μ_θ C_θ A S_n z y
  have hf_int : Integrable f (q_φ y) := by
    have h0 := hZ_law ⟨0, hK⟩
    have : IsProbabilityMeasure (q_φ y) :=
      h0.map_eq ▸ (Measure.isProbabilityMeasure_map_iff h0.aemeasurable).mpr inferInstance
    exact h_lp.integrable one_le_two
  have hZk_int : ∀ k : Fin K, Integrable (fun ω ↦ f (Z k ω)) P := fun k ↦ by
    have h := hf_int
    rwa [← (hZ_law k).map_eq, integrable_map_measure
      ((hZ_law k).map_eq.symm ▸ hf_int.aestronglyMeasurable) (hZ_law k).aemeasurable] at h
  have hZk_eq : ∀ k : Fin K, ∫ ω, f (Z k ω) ∂P = vaeVariationalEstimator q_φ μ_θ C_θ A S_n y :=
    fun k ↦ by
      rw [vaeVariationalEstimator_def, ← (hZ_law k).map_eq]
      exact (integral_map (hZ_law k).aemeasurable
        ((hZ_law k).map_eq.symm ▸ hf_int.aestronglyMeasurable)).symm
  simp_rw [mcVaeEstimator_def]
  rw [integral_smul, integral_finsetSum Finset.univ (fun k _ ↦ hZk_int k),
    Finset.sum_congr rfl fun k _ ↦ hZk_eq k, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hK.ne' : (K : ℝ) ≠ 0), one_smul]

/-- Exact `O(1/K)` mean-square error identity for the `K`-sample Monte Carlo VAE estimator
(`content/model.tex:48-56`, `Loeve1977` $L^2$ law of large numbers): for `0 < K` and i.i.d. latent
samples `Z k ~ q_φ y`, the mean-square error between `mcVaeEstimator` and `vaeVariationalEstimator`
equals `K⁻¹` times the single-sample posterior variance. -/
theorem integral_norm_mcVaeEstimator_sub_sq_eq {Ω κ ν ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace κ] [Fintype ν] [Fintype ι] [DecidableEq ν]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ} (hK : 0 < K) {Z : Fin K → Ω → κ}
    (q_φ : EuclideanSpace ℂ ν → Measure κ)
    (μ_θ : κ → EuclideanSpace ℂ ι) (C_θ : κ → Matrix ι ι ℂ)
    (A : Matrix ν ι ℂ) (S_n : Matrix ν ν ℂ) (y : EuclideanSpace ℂ ν)
    (hZ_law : ∀ k : Fin K, HasLaw (Z k) (q_φ y) P)
    (hZ_indep : iIndepFun Z P)
    (h_lp : MemLp (fun z ↦ condLmmse μ_θ C_θ A S_n z y) 2 (q_φ y)) :
    ∫ ω, ‖mcVaeEstimator K μ_θ C_θ A S_n (fun k ↦ Z k ω) y -
        vaeVariationalEstimator q_φ μ_θ C_θ A S_n y‖ ^ 2 ∂P =
      (K : ℝ)⁻¹ *
        ∫ z, ‖condLmmse μ_θ C_θ A S_n z y -
          vaeVariationalEstimator q_φ μ_θ C_θ A S_n y‖ ^ 2 ∂(q_φ y) := by
  have : IsProbabilityMeasure (q_φ y) :=
    (hZ_law ⟨0, hK⟩).map_eq ▸
      (Measure.isProbabilityMeasure_map_iff (hZ_law ⟨0, hK⟩).aemeasurable).mpr inferInstance
  let m : EuclideanSpace ℂ ι := vaeVariationalEstimator q_φ μ_θ C_θ A S_n y
  let g : κ → EuclideanSpace ℂ ι := fun z ↦ condLmmse μ_θ C_θ A S_n z y - m
  have hg_lp : MemLp g 2 (q_φ y) := h_lp.sub (memLp_const m)
  have hg_aem : AEMeasurable g (q_φ y) := hg_lp.aestronglyMeasurable.aemeasurable
  let g₀ : κ → EuclideanSpace ℂ ι := hg_aem.mk g
  have hg₀_meas : Measurable g₀ := hg_aem.measurable_mk
  have hg_ae : g =ᵐ[q_φ y] g₀ := hg_aem.ae_eq_mk
  have hg₀_lp : MemLp g₀ 2 (q_φ y) := hg_lp.ae_eq hg_ae
  have hg₀_int0 : ∫ z, g₀ z ∂(q_φ y) = 0 := by
    rw [← integral_congr_ae hg_ae]
    change ∫ z, condLmmse μ_θ C_θ A S_n z y - m ∂(q_φ y) = 0
    rw [integral_sub (h_lp.integrable one_le_two) (integrable_const m),
      integral_const, probReal_univ, one_smul, ← vaeVariationalEstimator_def]
    exact sub_self m
  let X₀ : Fin K → Ω → EuclideanSpace ℂ ι := fun k ω ↦ g₀ (Z k ω)
  have hX₀_indep : iIndepFun X₀ P := hZ_indep.comp (fun _ ↦ g₀) (fun _ ↦ hg₀_meas)
  have hX_ae : ∀ k : Fin K, (fun ω ↦ g (Z k ω)) =ᵐ[P] X₀ k := fun k ↦ by
    filter_upwards [ae_eq_comp (hZ_law k).aemeasurable ((hZ_law k).map_eq.symm ▸ hg_ae)] with _ hω
    exact hω
  have hX₀_lp : ∀ k : Fin K, MemLp (X₀ k) 2 P := fun k ↦
    (memLp_map_measure_iff ((hZ_law k).map_eq.symm ▸ hg₀_lp.aestronglyMeasurable)
      (hZ_law k).aemeasurable).mp ((hZ_law k).map_eq.symm ▸ hg₀_lp)
  have hinner_int : ∀ j k : Fin K, Integrable (fun ω ↦ inner ℝ (X₀ j ω) (X₀ k ω)) P := by
    intro j k
    refine (L2.integrable_inner (𝕜 := ℝ) ((hX₀_lp j).toLp (X₀ j)) ((hX₀_lp k).toLp (X₀ k))).congr ?_
    filter_upwards [(hX₀_lp j).coeFn_toLp, (hX₀_lp k).coeFn_toLp] with ω hj hk
    rw [hj, hk]
  let μ₀ : Measure (EuclideanSpace ℂ ι) := (q_φ y).map g₀
  have hμ₀_id_int : Integrable (id : EuclideanSpace ℂ ι → EuclideanSpace ℂ ι) μ₀ :=
    (integrable_map_measure aestronglyMeasurable_id hg₀_meas.aemeasurable).mpr
      (hg₀_lp.integrable one_le_two)
  have hμ₀_mean : ∫ u, u ∂μ₀ = 0 := by
    change ∫ u, id u ∂μ₀ = 0
    rw [integral_map hg₀_meas.aemeasurable aestronglyMeasurable_id]; exact hg₀_int0
  have hinner_eq : ∀ j k : Fin K, ∫ ω, inner ℝ (X₀ j ω) (X₀ k ω) ∂P =
      if j = k then ∫ z, ‖g₀ z‖ ^ 2 ∂(q_φ y) else 0 := by
    intro j k
    split_ifs with hjk
    · subst hjk
      simp_rw [real_inner_self_eq_norm_sq]
      have hsq_meas : AEStronglyMeasurable (fun z ↦ ‖g₀ z‖ ^ 2) (q_φ y) :=
        (hg₀_meas.norm.pow_const 2).aestronglyMeasurable
      exact (integral_map (hZ_law j).aemeasurable
        ((hZ_law j).map_eq.symm ▸ hsq_meas)).symm.trans (by rw [(hZ_law j).map_eq])
    · have hpair_map : P.map (fun ω ↦ (X₀ j ω, X₀ k ω)) = μ₀.prod μ₀ := by
        have hind_jk := hX₀_indep.indepFun hjk
        have hmap_j : P.map (X₀ j) = μ₀ :=
          ((HasLaw.mk hg₀_meas.aemeasurable rfl).comp (hZ_law j)).map_eq
        have hmap_k : P.map (X₀ k) = μ₀ :=
          ((HasLaw.mk hg₀_meas.aemeasurable rfl).comp (hZ_law k)).map_eq
        rw [(indepFun_iff_map_prod_eq_prod_map_map (hX₀_lp j).aemeasurable
          (hX₀_lp k).aemeasurable).mp hind_jk, hmap_j, hmap_k]
      let φ : EuclideanSpace ℂ ι × EuclideanSpace ℂ ι → ℝ := fun p ↦ inner ℝ p.1 p.2
      have hφ_cont : Continuous φ := continuous_fst.inner continuous_snd
      have hφ_int : Integrable φ (μ₀.prod μ₀) := by
        rw [← hpair_map, integrable_map_measure hφ_cont.aestronglyMeasurable
          ((hX₀_lp j).aemeasurable.prodMk (hX₀_lp k).aemeasurable)]
        exact hinner_int j k
      change ∫ ω, φ (X₀ j ω, X₀ k ω) ∂P = 0
      rw [← integral_map ((hX₀_lp j).aemeasurable.prodMk (hX₀_lp k).aemeasurable)
        (hpair_map ▸ hφ_int.aestronglyMeasurable), hpair_map, integral_prod φ hφ_int]
      have hzero : ∀ u : EuclideanSpace ℂ ι, ∫ v, inner ℝ u v ∂μ₀ = 0 := fun u ↦ by
        change ∫ v, (innerSL ℝ u) (id v) ∂μ₀ = 0
        rw [(innerSL ℝ u).integral_comp_comm hμ₀_id_int]
        simp [hμ₀_mean]
      simp [φ, hzero]
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hdiff_ae : (fun ω ↦ ‖mcVaeEstimator K μ_θ C_θ A S_n (fun k ↦ Z k ω) y - m‖ ^ 2) =ᵐ[P]
      fun ω ↦ ((K : ℝ)⁻¹ ^ 2) * ∑ j : Fin K, ∑ k : Fin K, inner ℝ (X₀ j ω) (X₀ k ω) := by
    filter_upwards [Filter.eventually_all.mpr hX_ae] with ω hω
    have hm_sum : (K : ℝ)⁻¹ • ∑ _ : Fin K, m = m := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, inv_mul_cancel₀ hK_ne, one_smul]
    have hvec : mcVaeEstimator K μ_θ C_θ A S_n (fun k ↦ Z k ω) y - m =
        (K : ℝ)⁻¹ • ∑ k : Fin K, X₀ k ω := by
      rw [mcVaeEstimator_def, ← hm_sum, ← smul_sub, ← Finset.sum_sub_distrib]
      exact congrArg ((K : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun k _ ↦ hω k)
    rw [hvec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← real_inner_self_eq_norm_sq,
      sum_inner]
    simp_rw [inner_sum]
  have h_sum_int : ∫ ω, (∑ j : Fin K, ∑ k : Fin K, inner ℝ (X₀ j ω) (X₀ k ω)) ∂P =
      (K : ℝ) * ∫ z, ‖g₀ z‖ ^ 2 ∂(q_φ y) := by
    rw [integral_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ hinner_int j k]
    simp_rw [integral_finsetSum Finset.univ fun k _ ↦ hinner_int _ k, hinner_eq]
    simp
  have hg_norm_eq : ∫ z, ‖g₀ z‖ ^ 2 ∂(q_φ y) = ∫ z, ‖g z‖ ^ 2 ∂(q_φ y) :=
    integral_congr_ae (hg_ae.symm.mono fun _ hz ↦ by dsimp only; rw [hz])
  rw [integral_congr_ae hdiff_ae, integral_const_mul, h_sum_int, hg_norm_eq, ← mul_assoc,
    sq, mul_assoc (K : ℝ)⁻¹, inv_mul_cancel₀ hK_ne, mul_one]

end Papers.arxiv_2307_05352
