module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peijun Li, Ying Liang, Yuliang Wang, "A
   data-assisted two-stage method for the inverse random source problem", arXiv:2303.16953 (v1),
   https://arxiv.org/abs/2303.16953v1, DOI: https://doi.org/10.1137/23M1562561. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2303_16953.Kaczmarz

import PaperLib.Analysis.Matrix.Cholesky
import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.Wronskian
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Moments.Covariance

/-!
# Stochastic Measurement Perturbations, Sample-Mean CLT, and Kaczmarz Asymptotic Normality

This module formalizes the stochastic measurement perturbation model, empirical sample-mean central
limit theorem, and asymptotic Gaussian distribution of the accumulated Kaczmarz error in Section 3.2
of Peijun Li, Ying Liang, and Yuliang Wang, *A data-assisted two-stage method for the inverse
random source problem* (`arXiv:2303.16953v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_16953.noisyMeasurementCov`,
  `Papers.arxiv_2303_16953.posSemidef_noisyMeasurementCov`,
  `Papers.arxiv_2303_16953.posDef_noisyMeasurementCov`,
  `Papers.arxiv_2303_16953.hasLaw_noisyMeasurement`,
  `Papers.arxiv_2303_16953.hasLaw_noisyMeasurement_diff`: single-realization Gaussian law
  `ũ_R ~ N(A g, A H Aᵀ + δ² I)` and centered perturbation law `ũ_R - u_R ~ N(0, Θ)`.
- `Papers.arxiv_2303_16953.sampleMean`,
  `Papers.arxiv_2303_16953.tendstoInDistribution_sqrt_smul_sampleMean_sub`,
  `Papers.arxiv_2303_16953.tendstoInDistribution_noisyMeasurement_sampleMean`: empirical
  `N`-realization sample mean `𝔼_N` and multivariate central limit theorem
  `√N (p̃_N - p) →^d N(0, Θ)`.
- `Papers.arxiv_2303_16953.kaczmarzPerturbOp`,
  `Papers.arxiv_2303_16953.kaczmarzAsymptoticCov`,
  `Papers.arxiv_2303_16953.l2_opNorm_kaczmarzAsymptoticCov_le`,
  `Papers.arxiv_2303_16953.corollary_accumulated_error_distribution`,
  `Papers.arxiv_2303_16953.corollary_accumulated_error_distribution_of_surjective_mulVec`,
  `Papers.arxiv_2303_16953.corollary_accumulated_error_distribution_sampleMean`: linear `k`-step
  perturbation operator `F_{γ, k}`, asymptotic covariance `Λ_k`, spectral norm bound, and
  asymptotic Gaussianity `√N e^k →^d N(0, Λ_k)`.
- `Papers.arxiv_2303_16953.kaczmarz_helmholtz_intended_domain_witness`: concrete multi-frequency
  2D Helmholtz intended-domain non-vacuity witness on `D = closedBall 0 1 ⊂ B_2` and `Γ_2`.

## Source correspondence

- `paper.tex` (`arXiv:2303.16953v1`):
  - Section 3.2 (Stochastic perturbation analysis, lines 437–484):
    - Single-realization Gaussian measurement law `ũ_R ~ N(A g, A H A* + δ² I)` and
      `ũ_R - u_R ~ N(0, Θ)` (lines 443–466): `noisyMeasurementCov`,
      `posSemidef_noisyMeasurementCov`, `posDef_noisyMeasurementCov`,
      `hasLaw_blockGaussian_noisyMeasurement_diff`, `hasLaw_noisyMeasurement`,
      `hasLaw_noisyMeasurement_diff`.
    - Empirical sample mean `p̃ = 𝔼_N(Re ũ)` and multivariate CLT `√N (p̃ - p) →^d N(0, Θ)`
      (lines 437–438, 467–469): `sampleMean`, `tendstoInDistribution_sqrt_smul_sampleMean_sub`,
      `tendstoInDistribution_noisyMeasurement_sampleMean`.
    -  (Corollary 3.5, lines 472–482): `kaczmarzPerturbOp`,
      `kaczmarzAsymptoticCov`, `l2_opNorm_kaczmarzAsymptoticCov_le`,
      `corollary_accumulated_error_distribution`,
      `corollary_accumulated_error_distribution_of_surjective_mulVec`,
      `corollary_accumulated_error_distribution_sampleMean`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_16953

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set
open scoped ComplexOrder ENNReal Matrix Matrix.Norms.L2Operator NNReal Real
  RealInnerProductSpace Topology

/-! ### 1. Noisy Measurement Gaussian Model, Sample-Mean CLT, and Asymptotic Normality -/

section NoisyMeasurementsAndCLT

/-- Single-realization noisy measurement covariance matrix `Θ = A * diag(h_i²) * Aᵀ + δ² I`. -/
def noisyMeasurementCov {r n : Type*} [Fintype n] [DecidableEq n] [DecidableEq r]
    (A : Matrix r n ℝ) (hVals : n → ℝ) (δ : ℝ) : Matrix r r ℝ :=
  A * Matrix.diagonal (fun i ↦ hVals i ^ 2) * Aᵀ + (δ ^ 2) • 1

/-- Definitional expansion of `noisyMeasurementCov`. -/
theorem noisyMeasurementCov_def {r n : Type*} [Fintype n] [DecidableEq n] [DecidableEq r]
    (A : Matrix r n ℝ) (hVals : n → ℝ) (δ : ℝ) :
    noisyMeasurementCov A hVals δ =
      A * Matrix.diagonal (fun i ↦ hVals i ^ 2) * Aᵀ + (δ ^ 2) • 1 := by rfl

/-- Entry evaluation of `noisyMeasurementCov`. -/
@[simp, grind =]
theorem noisyMeasurementCov_apply {r n : Type*} [Fintype n] [DecidableEq n] [DecidableEq r]
    (A : Matrix r n ℝ) (hVals : n → ℝ) (δ : ℝ) (i j : r) :
    noisyMeasurementCov A hVals δ i j =
      (A * Matrix.diagonal (fun l ↦ hVals l ^ 2) * Aᵀ) i j + if i = j then δ ^ 2 else 0 := by
  simp [noisyMeasurementCov_def, Matrix.one_apply]

/-- `noisyMeasurementCov A hVals δ` is symmetric positive semidefinite. -/
theorem posSemidef_noisyMeasurementCov {r n : Type*} [Finite r] [DecidableEq r]
    [Fintype n] [DecidableEq n] (A : Matrix r n ℝ) (hVals : n → ℝ) (δ : ℝ) :
    (noisyMeasurementCov A hVals δ).PosSemidef := by
  have := Fintype.ofFinite r
  rw [noisyMeasurementCov_def]
  exact (ProbabilityTheory.posSemidef_mul_mul_transpose
    (Matrix.PosSemidef.diagonal fun i ↦ sq_nonneg (hVals i)) A).add
    (Matrix.PosSemidef.one.smul (sq_nonneg δ))

/-- When `δ ≠ 0`, `noisyMeasurementCov A hVals δ` is strictly positive definite. -/
theorem posDef_noisyMeasurementCov {r n : Type*} [Finite r] [DecidableEq r]
    [Fintype n] [DecidableEq n] (A : Matrix r n ℝ) (hVals : n → ℝ) {δ : ℝ} (hδ : δ ≠ 0) :
    (noisyMeasurementCov A hVals δ).PosDef := by
  have := Fintype.ofFinite r
  rw [noisyMeasurementCov_def, add_comm]
  exact (Matrix.PosDef.one.smul (sq_pos_of_ne_zero hδ)).add_posSemidef
    (ProbabilityTheory.posSemidef_mul_mul_transpose
      (Matrix.PosSemidef.diagonal fun i ↦ sq_nonneg (hVals i)) A)

private lemma posSemidef_fromBlocks_zero {ι κ : Type*} [Finite ι] [Finite κ]
    {S₁ : Matrix ι ι ℝ} {S₂ : Matrix κ κ ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) : (Matrix.fromBlocks S₁ 0 0 S₂).PosSemidef := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.IsHermitian.fromBlocks hS₁.isHermitian (by simp) hS₂.isHermitian, fun x ↦ ?_⟩
  have hsplit : star x ⬝ᵥ Matrix.fromBlocks S₁ 0 0 S₂ *ᵥ x =
      star (x ∘ Sum.inl) ⬝ᵥ S₁ *ᵥ (x ∘ Sum.inl) + star (x ∘ Sum.inr) ⬝ᵥ S₂ *ᵥ (x ∘ Sum.inr) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add, Function.comp_apply,
      Pi.star_apply]
  rw [hsplit]
  exact add_nonneg (hS₁.dotProduct_mulVec_nonneg _) (hS₂.dotProduct_mulVec_nonneg _)

private lemma hasLaw_sumEquivProd_symm_of_indepFun {Ω ι κ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {X : Ω → EuclideanSpace ℝ ι} {Y : Ω → EuclideanSpace ℝ κ}
    {m₁ : EuclideanSpace ℝ ι} {m₂ : EuclideanSpace ℝ κ} {S₁ : Matrix ι ι ℝ} {S₂ : Matrix κ κ ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (hX : HasLaw X (multivariateGaussian m₁ S₁) P) (hY : HasLaw Y (multivariateGaussian m₂ S₂) P)
    (hind : IndepFun X Y P) :
    HasLaw (fun ω ↦ EuclideanSpace.sumEquivProd.symm (X ω, Y ω))
      (multivariateGaussian (EuclideanSpace.sumEquivProd.symm (m₁, m₂))
        (Matrix.fromBlocks S₁ 0 0 S₂)) P := by
  let m := EuclideanSpace.sumEquivProd.symm (m₁, m₂)
  let S := Matrix.fromBlocks S₁ 0 0 S₂
  have hS : S.PosSemidef := posSemidef_fromBlocks_zero hS₁ hS₂
  let μ := multivariateGaussian m S
  have hfst : μ.map (fun z ↦ (EuclideanSpace.sumEquivProd z).1) = multivariateGaussian m₁ S₁ := by
    simpa only [show (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦ WithLp.toLp 2 fun i ↦ z (Sum.inl i)) =
        fun z ↦ (EuclideanSpace.sumEquivProd z).1 from by ext z i; rfl,
      show (WithLp.toLp 2 fun i ↦ m (Sum.inl i)) = m₁ from by ext i; rfl,
      show S.submatrix Sum.inl Sum.inl = S₁ from by ext i j; rfl] using
      TauCeti.Probability.map_comp_multivariateGaussian m hS Sum.inl
  have hsnd : μ.map (fun z ↦ (EuclideanSpace.sumEquivProd z).2) = multivariateGaussian m₂ S₂ := by
    simpa only [show (fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦ WithLp.toLp 2 fun i ↦ z (Sum.inr i)) =
        fun z ↦ (EuclideanSpace.sumEquivProd z).2 from by ext z i; rfl,
      show (WithLp.toLp 2 fun i ↦ m (Sum.inr i)) = m₂ from by ext i; rfl,
      show S.submatrix Sum.inr Sum.inr = S₂ from by ext i j; rfl] using
      TauCeti.Probability.map_comp_multivariateGaussian m hS Sum.inr
  have hind_μ : IndepFun (fun z ↦ (EuclideanSpace.sumEquivProd z).1)
      (fun z ↦ (EuclideanSpace.sumEquivProd z).2) μ :=
    (TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff m hS).mpr (by ext i j; rfl)
  have hprod : P.map (fun ω ↦ (X ω, Y ω)) =
      μ.map (fun z ↦ ((EuclideanSpace.sumEquivProd z).1, (EuclideanSpace.sumEquivProd z).2)) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hind,
      (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).mp hind_μ,
      hX.map_eq, hY.map_eq, hfst, hsnd]
  have hms : Measurable (EuclideanSpace.sumEquivProd.symm :
      EuclideanSpace ℝ ι × EuclideanSpace ℝ κ → EuclideanSpace ℝ (ι ⊕ κ)) :=
    EuclideanSpace.sumEquivProd.symm.continuous.measurable
  refine ⟨hms.comp_aemeasurable (hX.aemeasurable.prodMk hY.aemeasurable), ?_⟩
  calc P.map (fun ω ↦ EuclideanSpace.sumEquivProd.symm (X ω, Y ω))
      = (P.map (fun ω ↦ (X ω, Y ω))).map EuclideanSpace.sumEquivProd.symm :=
          (AEMeasurable.map_map_of_aemeasurable hms.aemeasurable
            (hX.aemeasurable.prodMk hY.aemeasurable)).symm
    _ = μ := by
          rw [hprod, AEMeasurable.map_map_of_aemeasurable hms.aemeasurable (by fun_prop),
            show (EuclideanSpace.sumEquivProd.symm ∘ fun z : EuclideanSpace ℝ (ι ⊕ κ) ↦
              ((EuclideanSpace.sumEquivProd z).1, (EuclideanSpace.sumEquivProd z).2)) = id from by
              ext z i; cases i <;> rfl, Measure.map_id]

section SingleTrialGaussianLaw
variable {Ω r n : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]

/-- Block-Gaussian realization of `A ξ + rVec` with law `N(0, noisyMeasurementCov A hVals δ)`. -/
theorem hasLaw_blockGaussian_noisyMeasurement_diff (A : Matrix r n ℝ) (hVals : n → ℝ) (δ : ℝ)
    {Z : Ω → EuclideanSpace ℝ (n ⊕ r)} (hZ : HasLaw Z (multivariateGaussian 0
      (Matrix.fromBlocks (Matrix.diagonal fun i ↦ hVals i ^ 2) 0 0 ((δ ^ 2) • 1))) P) :
    HasLaw (fun ω ↦ A.toEuclideanLin (EuclideanSpace.sumEquivProd (Z ω)).1 +
        (EuclideanSpace.sumEquivProd (Z ω)).2)
      (multivariateGaussian 0 (noisyMeasurementCov A hVals δ)) P := by
  let S₁ : Matrix n n ℝ := Matrix.diagonal fun i ↦ hVals i ^ 2
  let S₂ : Matrix r r ℝ := (δ ^ 2) • 1
  have hS : (Matrix.fromBlocks S₁ 0 0 S₂).PosSemidef := posSemidef_fromBlocks_zero
    (Matrix.PosSemidef.diagonal fun i ↦ sq_nonneg (hVals i))
    (Matrix.PosSemidef.one.smul (sq_nonneg δ))
  let L : Matrix r (n ⊕ r) ℝ := Matrix.fromCols A 1
  have hL_apply : ∀ z : EuclideanSpace ℝ (n ⊕ r), L.toEuclideanLin z =
      A.toEuclideanLin (EuclideanSpace.sumEquivProd z).1 + (EuclideanSpace.sumEquivProd z).2 :=
    fun z ↦ by ext i; simp [L, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.one_apply]
  have hL_cov : L * Matrix.fromBlocks S₁ 0 0 S₂ * Lᵀ = noisyMeasurementCov A hVals δ := by
    ext i j; simp only [L, S₁, S₂, noisyMeasurementCov_def, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero, zero_add]
    congr 1; simp [Matrix.one_apply, smul_eq_mul]
  have hmeas : Measurable (fun z : EuclideanSpace ℝ (n ⊕ r) ↦ L.toEuclideanLin z + 0) := by
    fun_prop
  have hfn : (fun ω ↦ A.toEuclideanLin (EuclideanSpace.sumEquivProd (Z ω)).1 +
      (EuclideanSpace.sumEquivProd (Z ω)).2) = (fun z ↦ L.toEuclideanLin z + 0) ∘ Z := by
    ext ω; simp [hL_apply]
  rw [hfn]; refine ⟨hmeas.comp_aemeasurable hZ.aemeasurable, ?_⟩
  rw [← AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hZ.aemeasurable, hZ.map_eq,
    TauCeti.Probability.map_affine_multivariateGaussian 0 hS L 0, map_zero, add_zero, hL_cov]

/-- Single-realization Gaussian law `ũ_R ~ N(A g, A H Aᵀ + δ² I)` for independent `ξ, rVec`. -/
theorem hasLaw_noisyMeasurement [IsProbabilityMeasure P] (A : Matrix r n ℝ)
    (g : EuclideanSpace ℝ n) (hVals : n → ℝ) (δ : ℝ)
    {ξ : Ω → EuclideanSpace ℝ n} {rVec : Ω → EuclideanSpace ℝ r}
    (hξ : HasLaw ξ (multivariateGaussian 0 (Matrix.diagonal fun i ↦ hVals i ^ 2)) P)
    (hr : HasLaw rVec (multivariateGaussian 0 ((δ ^ 2) • 1)) P) (hind : IndepFun ξ rVec P) :
    HasLaw (fun ω ↦ A.toEuclideanLin (g + ξ ω) + rVec ω)
      (multivariateGaussian (A.toEuclideanLin g) (noisyMeasurementCov A hVals δ)) P := by
  have hjoint := hasLaw_sumEquivProd_symm_of_indepFun
    (Matrix.PosSemidef.diagonal fun i ↦ sq_nonneg (hVals i))
    (Matrix.PosSemidef.one.smul (sq_nonneg δ)) hξ hr hind
  have h0 : EuclideanSpace.sumEquivProd.symm
      ((0 : EuclideanSpace ℝ n), (0 : EuclideanSpace ℝ r)) = 0 := map_zero _
  have hdiff := hasLaw_blockGaussian_noisyMeasurement_diff A hVals δ (h0 ▸ hjoint)
  have htr : Measurable (fun y : EuclideanSpace ℝ r ↦ y + A.toEuclideanLin g) := by fun_prop
  have heq_fn : (fun ω ↦ A.toEuclideanLin (g + ξ ω) + rVec ω) =
      (fun y ↦ y + A.toEuclideanLin g) ∘ fun ω ↦ A.toEuclideanLin (EuclideanSpace.sumEquivProd
        (EuclideanSpace.sumEquivProd.symm (ξ ω, rVec ω))).1 +
        (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd.symm (ξ ω, rVec ω))).2 := by
    ext ω i; simp [map_add, add_assoc, add_left_comm, add_comm]
  rw [heq_fn]; refine ⟨htr.comp_aemeasurable hdiff.aemeasurable, ?_⟩
  rw [← AEMeasurable.map_map_of_aemeasurable htr.aemeasurable hdiff.aemeasurable, hdiff.map_eq]
  simpa using TauCeti.Probability.map_affine_multivariateGaussian 0
    (posSemidef_noisyMeasurementCov A hVals δ) (1 : Matrix r r ℝ) (A.toEuclideanLin g)

/-- Centered single-realization perturbation law `ũ_R - u_R ~ N(0, Θ)`. -/
theorem hasLaw_noisyMeasurement_diff [IsProbabilityMeasure P] (A : Matrix r n ℝ)
    (hVals : n → ℝ) (δ : ℝ) {ξ : Ω → EuclideanSpace ℝ n} {rVec : Ω → EuclideanSpace ℝ r}
    (hξ : HasLaw ξ (multivariateGaussian 0 (Matrix.diagonal fun i ↦ hVals i ^ 2)) P)
    (hr : HasLaw rVec (multivariateGaussian 0 ((δ ^ 2) • 1)) P) (hind : IndepFun ξ rVec P) :
    HasLaw (fun ω ↦ A.toEuclideanLin (ξ ω) + rVec ω)
      (multivariateGaussian 0 (noisyMeasurementCov A hVals δ)) P := by
  simpa using hasLaw_noisyMeasurement A 0 hVals δ hξ hr hind
end SingleTrialGaussianLaw

/-- Empirical `N`-realization sample mean `𝔼_N(X) = N⁻¹ ∑_{l < N} X_l`. -/
noncomputable def sampleMean {E Ω : Type*} [AddCommGroup E] [Module ℝ E]
    (trials : ℕ → Ω → E) (N : ℕ) (ω : Ω) : E := (N : ℝ)⁻¹ • ∑ l ∈ Finset.range N, trials l ω

/-- Definitional expansion of `sampleMean`. -/
theorem sampleMean_def {E Ω : Type*} [AddCommGroup E] [Module ℝ E] (trials : ℕ → Ω → E) :
    sampleMean trials = fun (N : ℕ) ω ↦ (N : ℝ)⁻¹ • ∑ l ∈ Finset.range N, trials l ω := by rfl

/-- Pointwise evaluation of `sampleMean`. -/
@[simp, grind =]
theorem sampleMean_apply {E Ω : Type*} [AddCommGroup E] [Module ℝ E]
    (trials : ℕ → Ω → E) (N : ℕ) (ω : Ω) :
    sampleMean trials N ω = (N : ℝ)⁻¹ • ∑ l ∈ Finset.range N, trials l ω := by rfl

/-- Algebraic bridge between `√N • (sampleMean trials N ω - p)` and the normalized partial sum
`(√N)⁻¹ • (∑_{l < N} trials l ω - N • p)`. -/
theorem sqrt_smul_sampleMean_sub_eq {E Ω : Type*} [AddCommGroup E] [Module ℝ E]
    (trials : ℕ → Ω → E) (p : E) (N : ℕ) (ω : Ω) :
    √(N : ℝ) • (sampleMean trials N ω - p) =
      (√(N : ℝ))⁻¹ • (∑ l ∈ Finset.range N, trials l ω - (N : ℝ) • p) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [sampleMean_apply]
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hsqrt_ne : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
    have hmul : √(N : ℝ) * (N : ℝ)⁻¹ = (√(N : ℝ))⁻¹ := by
      calc √(N : ℝ) * (N : ℝ)⁻¹ = √(N : ℝ) * (√(N : ℝ) * √(N : ℝ))⁻¹ := by
            rw [Real.mul_self_sqrt hN_pos.le]
        _ = (√(N : ℝ))⁻¹ := by field_simp [hsqrt_ne]
    have hcancel : (√(N : ℝ))⁻¹ * (N : ℝ) = √(N : ℝ) := by
      calc (√(N : ℝ))⁻¹ * (N : ℝ) = (√(N : ℝ))⁻¹ * (√(N : ℝ) * √(N : ℝ)) := by
            rw [Real.mul_self_sqrt hN_pos.le]
        _ = √(N : ℝ) := inv_mul_cancel_left₀ hsqrt_ne _
    rw [sampleMean_apply, smul_sub, smul_smul, hmul, smul_sub, smul_smul, hcancel]

/-- Multivariate sample-mean CLT `√N • (sampleMean trials N - p) →^d N(0, Θ)`. -/
theorem tendstoInDistribution_sqrt_smul_sampleMean_sub
    {ι Ω Ω' : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {trials : ℕ → Ω → EuclideanSpace ℝ ι} {p : EuclideanSpace ℝ ι} {Θ : Matrix ι ι ℝ}
    {Z : Ω' → EuclideanSpace ℝ ι} (hindep : iIndepFun trials P)
    (hident : ∀ l, IdentDistrib (trials l) (trials 0) P P) (hLp : MemLp (trials 0) 2 P)
    (hmean : ∫ ω', trials 0 ω' ∂P = p) (hcov : TauCeti.covMatrix (P.map (trials 0)) = Θ)
    (hZ : HasLaw Z (multivariateGaussian 0 Θ) P') :
    TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • (sampleMean trials N ω - p))
      atTop Z (fun _ ↦ P) P' := by
  simpa only [hmean, sqrt_smul_sampleMean_sub_eq] using
    ProbabilityTheory.tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
      hindep hident hLp (hcov.symm ▸ hZ)

/-- Sample-mean CLT specialized to i.i.d. Gaussian noisy measurement trials. -/
theorem tendstoInDistribution_noisyMeasurement_sampleMean
    {r n Ω Ω' : Type*} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (A : Matrix r n ℝ) (p : EuclideanSpace ℝ r) (hVals : n → ℝ) (δ : ℝ)
    {trials : ℕ → Ω → EuclideanSpace ℝ r} {Z : Ω' → EuclideanSpace ℝ r}
    (hindep : iIndepFun trials P) (hident : ∀ l, IdentDistrib (trials l) (trials 0) P P)
    (hlaw0 : HasLaw (trials 0) (multivariateGaussian p (noisyMeasurementCov A hVals δ)) P)
    (hZ : HasLaw Z (multivariateGaussian 0 (noisyMeasurementCov A hVals δ)) P') :
    TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • (sampleMean trials N ω - p))
      atTop Z (fun _ ↦ P) P' := by
  have hΘ : (noisyMeasurementCov A hVals δ).PosSemidef := posSemidef_noisyMeasurementCov A hVals δ
  have hLp_id : MemLp (id : EuclideanSpace ℝ r → EuclideanSpace ℝ r) 2
      (multivariateGaussian p (noisyMeasurementCov A hVals δ)) := IsGaussian.memLp_two_id
  have hLp : MemLp (trials 0) 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id hlaw0.aemeasurable).mp (hlaw0.map_eq ▸ hLp_id)
  have hcov : TauCeti.covMatrix (P.map (trials 0)) = noisyMeasurementCov A hVals δ := by
    rw [hlaw0.map_eq, TauCeti.Probability.covMatrix_multivariateGaussian p hΘ]
  exact tendstoInDistribution_sqrt_smul_sampleMean_sub hindep hident hLp
    (TauCeti.Probability.integral_of_hasLaw_multivariateGaussian hlaw0) hcov hZ

section PerturbAndAsymptoticCov
variable {ι n : Type*} {m : ι → Type*} [Fintype ι] [LinearOrder ι]
  [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)] [Fintype n] [DecidableEq n]
  (blocks : ∀ j : ι, Matrix (m j) n ℝ)

/-- Linear `k`-step perturbation matrix `F_{γ, k} = (∑_{i < k} B̃_γ^i) * Aᵀ * M_γ`. -/
noncomputable def kaczmarzPerturbOp (γ : ℝ) (k : ℕ) : Matrix n (Σ j, m j) ℝ :=
  (∑ i ∈ Finset.range k, Matrix.kaczmarzProjErrorOp blocks γ ^ i) *
    (Matrix.kaczmarzStack blocks)ᵀ * Matrix.kaczmarzPrecondInv blocks γ

/-- Definitional expansion of `kaczmarzPerturbOp`. -/
theorem kaczmarzPerturbOp_def (γ : ℝ) (k : ℕ) : kaczmarzPerturbOp blocks γ k =
    (∑ i ∈ Finset.range k, Matrix.kaczmarzProjErrorOp blocks γ ^ i) *
      (Matrix.kaczmarzStack blocks)ᵀ * Matrix.kaczmarzPrecondInv blocks γ := by rfl

/-- Entry evaluation of `kaczmarzPerturbOp`. -/
@[simp, grind =]
theorem kaczmarzPerturbOp_apply (γ : ℝ) (k : ℕ) (l : n) (idx : Σ j, m j) :
    kaczmarzPerturbOp blocks γ k l idx =
      ((∑ i ∈ Finset.range k, Matrix.kaczmarzProjErrorOp blocks γ ^ i) *
        (Matrix.kaczmarzStack blocks)ᵀ * Matrix.kaczmarzPrecondInv blocks γ) l idx := by rfl

/-- Exact representation `q̃_γ^k - q_γ^k = kaczmarzPerturbOp blocks γ k *ᵥ (p̃ - p)` (`0 < γ`). -/
theorem kaczmarzIter_sub_eq_kaczmarzPerturbOp_mulVec {γ : ℝ} (hγ : 0 < γ)
    (p₁ p₂ : (Σ j, m j) → ℝ) (q₀ : n → ℝ) (k : ℕ) :
    Matrix.kaczmarzIter blocks γ (fun j i ↦ p₁ ⟨j, i⟩) q₀ k -
        Matrix.kaczmarzIter blocks γ (fun j i ↦ p₂ ⟨j, i⟩) q₀ k =
      kaczmarzPerturbOp blocks γ k *ᵥ (p₁ - p₂) := by
  rw [Matrix.kaczmarzIter_sub_eq blocks hγ (fun j i ↦ p₁ ⟨j, i⟩) (fun j i ↦ p₂ ⟨j, i⟩) q₀ k,
    kaczmarzPerturbOp_def, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.sum_mulVec]; rfl

/-- Operator-norm bound on `kaczmarzPerturbOp blocks γ k`. -/
theorem l2_opNorm_kaczmarzPerturbOp_le {γ : ℝ} (hγ : 0 < γ)
    (hA : Matrix.kaczmarzStack blocks ≠ 0) (k : ℕ) :
    let σ := (Matrix.kaczmarzNormOp blocks γ).minPosSingularValue
    ‖kaczmarzPerturbOp blocks γ k‖ ≤
      ((1 - (1 - σ ^ 2) ^ ((k : ℝ) / 2)) / (1 - (1 - σ ^ 2) ^ ((1 : ℝ) / 2))) *
        ‖(Matrix.kaczmarzStack blocks)ᵀ * Matrix.kaczmarzPrecondInv blocks γ‖ := by
  intro σ; rw [kaczmarzPerturbOp_def, Matrix.mul_assoc]
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right
    (l2_opNorm_sum_kaczmarzProjErrorOp_pow_le blocks hγ hA k) (norm_nonneg _))

/-- Asymptotic covariance matrix `Λ_k = F_{γ, k} * Θ * F_{γ, k}ᵀ` of `√N e^k`. -/
noncomputable def kaczmarzAsymptoticCov (γ : ℝ) (k : ℕ)
    (Θ : Matrix (Σ j, m j) (Σ j, m j) ℝ) : Matrix n n ℝ :=
  kaczmarzPerturbOp blocks γ k * Θ * (kaczmarzPerturbOp blocks γ k)ᵀ

/-- Definitional expansion of `kaczmarzAsymptoticCov`. -/
theorem kaczmarzAsymptoticCov_def (γ : ℝ) (k : ℕ) (Θ : Matrix (Σ j, m j) (Σ j, m j) ℝ) :
    kaczmarzAsymptoticCov blocks γ k Θ =
      kaczmarzPerturbOp blocks γ k * Θ * (kaczmarzPerturbOp blocks γ k)ᵀ := by rfl

/-- Entry evaluation of `kaczmarzAsymptoticCov`. -/
@[simp, grind =]
theorem kaczmarzAsymptoticCov_apply (γ : ℝ) (k : ℕ)
    (Θ : Matrix (Σ j, m j) (Σ j, m j) ℝ) (i l : n) :
    kaczmarzAsymptoticCov blocks γ k Θ i l =
      (kaczmarzPerturbOp blocks γ k * Θ * (kaczmarzPerturbOp blocks γ k)ᵀ) i l := by rfl

/-- Positive semidefiniteness of `kaczmarzAsymptoticCov blocks γ k Θ` when `Θ.PosSemidef`. -/
theorem posSemidef_kaczmarzAsymptoticCov (γ : ℝ) (k : ℕ)
    {Θ : Matrix (Σ j, m j) (Σ j, m j) ℝ} (hΘ : Θ.PosSemidef) :
    (kaczmarzAsymptoticCov blocks γ k Θ).PosSemidef := by
  rw [kaczmarzAsymptoticCov_def]
  exact ProbabilityTheory.posSemidef_mul_mul_transpose hΘ (kaczmarzPerturbOp blocks γ k)

/-- Spectral operator-norm bound on `Λ_k = kaczmarzAsymptoticCov blocks γ k Θ`. -/
theorem l2_opNorm_kaczmarzAsymptoticCov_le {γ : ℝ} (hγ : 0 < γ)
    (hA : Matrix.kaczmarzStack blocks ≠ 0) (k : ℕ) (Θ : Matrix (Σ j, m j) (Σ j, m j) ℝ) :
    let σ := (Matrix.kaczmarzNormOp blocks γ).minPosSingularValue
    ‖kaczmarzAsymptoticCov blocks γ k Θ‖ ≤
      ((1 - (1 - σ ^ 2) ^ ((k : ℝ) / 2)) / (1 - (1 - σ ^ 2) ^ ((1 : ℝ) / 2))) ^ 2 *
        ‖(Matrix.kaczmarzStack blocks)ᵀ * Matrix.kaczmarzPrecondInv blocks γ‖ ^ 2 * ‖Θ‖ := by
  intro σ; set F := kaczmarzPerturbOp blocks γ k
  have hF_le := l2_opNorm_kaczmarzPerturbOp_le blocks hγ hA k
  have hsq : ‖F‖ ^ 2 ≤
      ((1 - (1 - σ ^ 2) ^ ((k : ℝ) / 2)) / (1 - (1 - σ ^ 2) ^ ((1 : ℝ) / 2))) ^ 2 *
        ‖(Matrix.kaczmarzStack blocks)ᵀ * Matrix.kaczmarzPrecondInv blocks γ‖ ^ 2 := by
    simpa only [mul_pow] using sq_le_sq.mpr
      ((abs_of_nonneg (norm_nonneg F)).trans_le (hF_le.trans (le_abs_self _)))
  rw [kaczmarzAsymptoticCov_def]
  calc ‖F * Θ * Fᵀ‖
      ≤ (‖F‖ * ‖Θ‖) * ‖Fᵀ‖ := (Matrix.l2_opNorm_mul (F * Θ) Fᵀ).trans
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul F Θ) (norm_nonneg Fᵀ))
    _ = ‖F‖ ^ 2 * ‖Θ‖ := by rw [Matrix.l2_opNorm_transpose F]; ring
    _ ≤ (((1 - (1 - σ ^ 2) ^ ((k : ℝ) / 2)) / (1 - (1 - σ ^ 2) ^ ((1 : ℝ) / 2))) ^ 2 *
          ‖(Matrix.kaczmarzStack blocks)ᵀ * Matrix.kaczmarzPrecondInv blocks γ‖ ^ 2) * ‖Θ‖ :=
        mul_le_mul_of_nonneg_right hsq (norm_nonneg Θ)

/-- Asymptotic Gaussianity and covariance norm bound for `√N e^k = √N (q̃_γ^k - q_γ^k)` whenever
`√N (p̃_N - p) →^d N(0, Θ)` with `Θ.PosSemidef`. -/
theorem corollary_accumulated_error_distribution {Ω' Ω'' : Type*} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {γ : ℝ} (hγ : 0 < γ) (hA : Matrix.kaczmarzStack blocks ≠ 0) (k : ℕ)
    {pTilde : ∀ N : ℕ, Ω N → (Σ j, m j) → ℝ} {p : (Σ j, m j) → ℝ}
    {Θ : Matrix (Σ j, m j) (Σ j, m j) ℝ} (hΘ : Θ.PosSemidef)
    {Z : Ω' → EuclideanSpace ℝ (Σ j, m j)} {W : Ω'' → EuclideanSpace ℝ n}
    (hCLT : TendstoInDistribution
      (fun (N : ℕ) ω ↦ √(N : ℝ) • WithLp.toLp 2 (pTilde N ω - p)) atTop Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 Θ) P')
    (hW : HasLaw W (multivariateGaussian 0 (kaczmarzAsymptoticCov blocks γ k Θ)) P'') :
    let σ := (Matrix.kaczmarzNormOp blocks γ).minPosSingularValue
    let Λ_k := kaczmarzAsymptoticCov blocks γ k Θ
    Λ_k.PosSemidef ∧ TendstoInDistribution (fun (N : ℕ) ω ↦ WithLp.toLp 2 (√(N : ℝ) •
      (Matrix.kaczmarzIter blocks γ (fun j i ↦ pTilde N ω ⟨j, i⟩) 0 k -
        Matrix.kaczmarzIter blocks γ (fun j i ↦ p ⟨j, i⟩) 0 k))) atTop W P P'' ∧
      ‖Λ_k‖ ≤ ((1 - (1 - σ ^ 2) ^ ((k : ℝ) / 2)) / (1 - (1 - σ ^ 2) ^ ((1 : ℝ) / 2))) ^ 2 *
        ‖(Matrix.kaczmarzStack blocks)ᵀ * Matrix.kaczmarzPrecondInv blocks γ‖ ^ 2 * ‖Θ‖ := by
  intro σ Λ_k
  refine ⟨posSemidef_kaczmarzAsymptoticCov blocks γ k hΘ, ?_,
    l2_opNorm_kaczmarzAsymptoticCov_le blocks hγ hA k Θ⟩
  let F := kaczmarzPerturbOp blocks γ k
  let L : EuclideanSpace ℝ (Σ j, m j) →L[ℝ] EuclideanSpace ℝ n :=
    LinearMap.toContinuousLinearMap F.toEuclideanLin
  have hpush := hCLT.continuous_comp L.continuous
  have hpt : ∀ N : ℕ, (fun ω : Ω N ↦ WithLp.toLp 2 (√(N : ℝ) •
      (Matrix.kaczmarzIter blocks γ (fun j i ↦ pTilde N ω ⟨j, i⟩) 0 k -
        Matrix.kaczmarzIter blocks γ (fun j i ↦ p ⟨j, i⟩) 0 k))) =
      (L ∘ fun ω' ↦ √(N : ℝ) • WithLp.toLp 2 (pTilde N ω' - p)) := fun N ↦ by
    ext ω i
    rw [kaczmarzIter_sub_eq_kaczmarzPerturbOp_mulVec blocks hγ (pTilde N ω) p 0 k,
      ← Matrix.mulVec_smul]
    rfl
  have hLZ_map : P'.map (L ∘ Z) = multivariateGaussian 0 Λ_k := by
    have hfn : L ∘ Z = (fun x ↦ F.toEuclideanLin x + 0) ∘ Z := by ext ω'; simp [L]
    rw [hfn, ← AEMeasurable.map_map_of_aemeasurable
      (by fun_prop : Measurable (fun x ↦ F.toEuclideanLin x + 0)).aemeasurable hZ.aemeasurable,
      hZ.map_eq, TauCeti.Probability.map_affine_multivariateGaussian 0 hΘ F 0, map_zero, add_zero,
      ← kaczmarzAsymptoticCov_def]
  refine ⟨fun N ↦ (hpt N) ▸ hpush.forall_aemeasurable N, hW.aemeasurable, ?_⟩
  have hseq_eq :
      (fun N : ℕ ↦ (⟨(P N).map (fun ω ↦ WithLp.toLp 2 (√(N : ℝ) •
          (Matrix.kaczmarzIter blocks γ (fun j i ↦ pTilde N ω ⟨j, i⟩) 0 k -
            Matrix.kaczmarzIter blocks γ (fun j i ↦ p ⟨j, i⟩) 0 k))),
        (Measure.isProbabilityMeasure_map_iff
          ((hpt N) ▸ hpush.forall_aemeasurable N)).mpr inferInstance⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ n))) =
      fun N : ℕ ↦ ⟨(P N).map (L ∘ fun ω' ↦ √(N : ℝ) • WithLp.toLp 2 (pTilde N ω' - p)),
        (Measure.isProbabilityMeasure_map_iff
          (hpush.forall_aemeasurable N)).mpr inferInstance⟩ := by
    ext1 N
    exact Subtype.ext (by dsimp only; rw [hpt N])
  have hlim_eq :
      (⟨P''.map W, (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).mpr inferInstance⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ n)) =
      ⟨P'.map (L ∘ Z),
        (Measure.isProbabilityMeasure_map_iff hpush.aemeasurable_limit).mpr inferInstance⟩ :=
    Subtype.ext (hW.map_eq.trans hLZ_map.symm)
  change Tendsto _ atTop _
  rw [hseq_eq, hlim_eq]
  exact hpush.tendsto

/-- Full-row-rank specialization of `corollary_accumulated_error_distribution`. -/
theorem corollary_accumulated_error_distribution_of_surjective_mulVec [Nonempty (Σ j, m j)]
    {Ω' Ω'' : Type*} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {γ : ℝ} (hγ : 0 < γ) (hsurj : Function.Surjective (Matrix.kaczmarzStack blocks).mulVec)
    (k : ℕ) {pTilde : ∀ N : ℕ, Ω N → (Σ j, m j) → ℝ} {p : (Σ j, m j) → ℝ}
    {Θ : Matrix (Σ j, m j) (Σ j, m j) ℝ} (hΘ : Θ.PosSemidef)
    {Z : Ω' → EuclideanSpace ℝ (Σ j, m j)} {W : Ω'' → EuclideanSpace ℝ n}
    (hCLT : TendstoInDistribution
      (fun (N : ℕ) ω ↦ √(N : ℝ) • WithLp.toLp 2 (pTilde N ω - p)) atTop Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 Θ) P')
    (hW : HasLaw W (multivariateGaussian 0 (kaczmarzAsymptoticCov blocks γ k Θ)) P'') :
    let σ := (Matrix.kaczmarzNormOp blocks γ).minPosSingularValue
    let Λ_k := kaczmarzAsymptoticCov blocks γ k Θ
    Λ_k.PosSemidef ∧ TendstoInDistribution (fun (N : ℕ) ω ↦ WithLp.toLp 2 (√(N : ℝ) •
      (Matrix.kaczmarzIter blocks γ (fun j i ↦ pTilde N ω ⟨j, i⟩) 0 k -
        Matrix.kaczmarzIter blocks γ (fun j i ↦ p ⟨j, i⟩) 0 k))) atTop W P P'' ∧
      ‖Λ_k‖ ≤ ((1 - (1 - σ ^ 2) ^ ((k : ℝ) / 2)) / (1 - (1 - σ ^ 2) ^ ((1 : ℝ) / 2))) ^ 2 *
        ‖(Matrix.kaczmarzStack blocks)ᵀ * Matrix.kaczmarzPrecondInv blocks γ‖ ^ 2 * ‖Θ‖ := by
  exact corollary_accumulated_error_distribution blocks hγ
    (kaczmarzStack_ne_zero_of_surjective_mulVec hsurj) k hΘ hCLT hZ hW

/-- End-to-end i.i.d. `N`-realization Kaczmarz asymptotic normality theorem using `sampleMean`. -/
theorem corollary_accumulated_error_distribution_sampleMean
    {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {γ : ℝ} (hγ : 0 < γ) (hA : Matrix.kaczmarzStack blocks ≠ 0) (k : ℕ)
    (p : (Σ j, m j) → ℝ) (hVals : n → ℝ) (δ : ℝ)
    {trials : ℕ → Ω → EuclideanSpace ℝ (Σ j, m j)} {W : Ω' → EuclideanSpace ℝ n}
    (hindep : iIndepFun trials P) (hident : ∀ l, IdentDistrib (trials l) (trials 0) P P)
    (hlaw0 : HasLaw (trials 0) (multivariateGaussian (WithLp.toLp 2 p)
      (noisyMeasurementCov (Matrix.kaczmarzStack blocks) hVals δ)) P)
    (hW : HasLaw W (multivariateGaussian 0 (kaczmarzAsymptoticCov blocks γ k
      (noisyMeasurementCov (Matrix.kaczmarzStack blocks) hVals δ))) P') :
    let A := Matrix.kaczmarzStack blocks; let Θ := noisyMeasurementCov A hVals δ
    let σ := (Matrix.kaczmarzNormOp blocks γ).minPosSingularValue
    let Λ_k := kaczmarzAsymptoticCov blocks γ k Θ
    Λ_k.PosSemidef ∧ TendstoInDistribution (fun (N : ℕ) ω ↦ WithLp.toLp 2 (√(N : ℝ) •
      (kmIter blocks γ (fun j i ↦ (sampleMean trials N ω).ofLp ⟨j, i⟩) k -
        kmIter blocks γ (fun j i ↦ p ⟨j, i⟩) k))) atTop W (fun _ ↦ P) P' ∧
      ‖Λ_k‖ ≤ ((1 - (1 - σ ^ 2) ^ ((k : ℝ) / 2)) / (1 - (1 - σ ^ 2) ^ ((1 : ℝ) / 2))) ^ 2 *
        ‖Aᵀ * Matrix.kaczmarzPrecondInv blocks γ‖ ^ 2 * ‖Θ‖ := by
  let A := Matrix.kaczmarzStack blocks; let Θ := noisyMeasurementCov A hVals δ
  have hΘ : Θ.PosSemidef := posSemidef_noisyMeasurementCov A hVals δ
  have hZ_id : HasLaw (id : EuclideanSpace ℝ (Σ j, m j) → EuclideanSpace ℝ (Σ j, m j))
      (multivariateGaussian 0 Θ) (multivariateGaussian 0 Θ) :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hclt := tendstoInDistribution_noisyMeasurement_sampleMean A (WithLp.toLp 2 p) hVals δ
    hindep hident hlaw0 hZ_id
  simpa only [kmIter_eq_kaczmarzIter] using corollary_accumulated_error_distribution blocks hγ hA k
    (pTilde := fun N ω idx ↦ (sampleMean trials N ω).ofLp idx) (p := p) hΘ hclt hZ_id hW
end PerturbAndAsymptoticCov
end NoisyMeasurementsAndCLT

/-! ### 2. Concrete Intended-Domain Multi-Frequency Helmholtz Witness -/

section DomainWitness

private lemma exists_pos_besselYInt_zero_ne_zero :
    ∃ t₀ : ℝ, 0 < t₀ ∧ Real.besselYInt 0 t₀ ≠ 0 := by
  by_contra hall; push Not at hall
  have hev : Real.besselYInt 0 =ᶠ[𝓝 (1 : ℝ)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [eventually_gt_nhds one_pos] with t ht using hall t ht
  have hwr := Real.wronskian_besselJ_besselYInt 0 one_pos
  rw [hall 1 one_pos, hev.deriv_eq, deriv_const 1 (0 : ℝ), mul_zero, mul_zero, sub_self] at hwr
  linarith [div_pos zero_lt_two (mul_pos Real.pi_pos one_pos)]

private lemma exists_pos_besselYInt_zero_scale_sq_ne :
    ∃ κ₁ : ℝ, 0 < κ₁ ∧
      Real.besselYInt 0 ((3 / 2 : ℝ) * κ₁) ^ 2 ≠ Real.besselYInt 0 ((5 / 2 : ℝ) * κ₁) ^ 2 := by
  by_contra hall; push Not at hall
  obtain ⟨t₀, ht₀, hYt₀⟩ := exists_pos_besselYInt_zero_ne_zero
  let c : ℝ := 5 / 3
  have hc_pos : 0 < c := by norm_num [c]
  have hsq_eq : ∀ t : ℝ, 0 < t → Real.besselYInt 0 (c * t) ^ 2 = Real.besselYInt 0 t ^ 2 := by
    intro t ht; have h1 := hall ((2 / 3 : ℝ) * t) (mul_pos (by norm_num) ht)
    rw [show (3 / 2 : ℝ) * ((2 / 3 : ℝ) * t) = t by ring,
      show (5 / 2 : ℝ) * ((2 / 3 : ℝ) * t) = c * t by dsimp [c]; ring] at h1
    exact h1.symm
  have hc1_at := (Real.contDiffAt_besselYInt 0 (mul_pos hc_pos ht₀)).continuousAt
  have hc2_at := (Real.contDiffAt_besselYInt 0 ht₀).continuousAt
  have hchoice : ∃ s : ℝ, s ^ 2 = 1 ∧ Real.besselYInt 0 (c * t₀) + s * Real.besselYInt 0 t₀ ≠ 0 :=
    if h : Real.besselYInt 0 (c * t₀) + 1 * Real.besselYInt 0 t₀ ≠ 0 then ⟨1, by norm_num, h⟩
    else ⟨-1, by norm_num, fun h2 ↦ hYt₀ (by push Not at h; linarith)⟩
  obtain ⟨s, hs2, hsum_ne⟩ := hchoice
  have hs_ne : s ≠ 0 := fun h0 ↦ by norm_num [h0] at hs2
  have hev : (fun t ↦ Real.besselYInt 0 (c * t)) =ᶠ[𝓝 t₀] fun t ↦ s * Real.besselYInt 0 t := by
    have hcont : ContinuousAt (fun t ↦ Real.besselYInt 0 (c * t) + s * Real.besselYInt 0 t) t₀ :=
      (hc1_at.comp (continuousAt_const.mul continuousAt_id)).add (continuousAt_const.mul hc2_at)
    filter_upwards [eventually_gt_nhds ht₀, hcont.eventually_ne hsum_ne] with t ht hne
    have hprod_zero :
        (Real.besselYInt 0 (c * t) - s * Real.besselYInt 0 t) *
          (Real.besselYInt 0 (c * t) + s * Real.besselYInt 0 t) = 0 := by
      calc (Real.besselYInt 0 (c * t) - s * Real.besselYInt 0 t) *
              (Real.besselYInt 0 (c * t) + s * Real.besselYInt 0 t)
          = Real.besselYInt 0 (c * t) ^ 2 - s ^ 2 * Real.besselYInt 0 t ^ 2 := by ring
        _ = 0 := by rw [hsq_eq t ht, hs2, one_mul, sub_self]
    linarith [(mul_eq_zero.mp hprod_zero).resolve_right hne]
  have hYt_eq : Real.besselYInt 0 (c * t₀) = s * Real.besselYInt 0 t₀ := hev.eq_of_nhds
  have hd1_lhs : ∀ {t : ℝ}, 0 < t → HasDerivAt (fun u ↦ Real.besselYInt 0 (c * u))
      (c * deriv (Real.besselYInt 0) (c * t)) t := fun {t} ht ↦
    ((((Real.contDiffAt_besselYInt 0 (mul_pos hc_pos ht)).differentiableAt (by simp)).hasDerivAt
      |>.comp t (by simpa using (hasDerivAt_id' t).const_mul c))).congr_deriv (mul_comm _ _)
  have hd1_rhs : ∀ {t : ℝ}, 0 < t →
      HasDerivAt (fun u ↦ s * Real.besselYInt 0 u) (s * deriv (Real.besselYInt 0) t) t :=
    fun {t} ht ↦ (((Real.contDiffAt_besselYInt 0 ht).differentiableAt
      (by simp)).hasDerivAt).const_mul s
  have hd1_eq : c * deriv (Real.besselYInt 0) (c * t₀) = s * deriv (Real.besselYInt 0) t₀ := by
    rw [← (hd1_lhs ht₀).deriv, hev.deriv_eq, (hd1_rhs ht₀).deriv]
  have hev_d1 : deriv (fun u ↦ Real.besselYInt 0 (c * u)) =ᶠ[𝓝 t₀]
      deriv (fun u ↦ s * Real.besselYInt 0 u) := by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
    exact Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun t ht ↦ EventuallyEq.deriv_eq
      (Metric.eventually_nhds_iff.mpr ⟨ε - dist t t₀, sub_pos.mpr ht, fun u hu ↦
        hball (lt_of_le_of_lt (dist_triangle u t t₀) (by linarith))⟩)⟩
  have hd2_lhs : HasDerivAt (deriv (fun u ↦ Real.besselYInt 0 (c * u)))
      (c ^ 2 * deriv (deriv (Real.besselYInt 0)) (c * t₀)) t₀ := by
    have hev_l : deriv (fun u ↦ Real.besselYInt 0 (c * u)) =ᶠ[𝓝 t₀]
        fun u ↦ c * (deriv (Real.besselYInt 0) ∘ (c * ·)) u := by
      filter_upwards [eventually_gt_nhds ht₀] with u hu using (hd1_lhs hu).deriv
    have hdY2 := (((Real.contDiffAt_besselYInt 0 (mul_pos hc_pos ht₀)).derivWithin (m := 1)
      (by simp)).differentiableAt one_ne_zero).hasDerivAt
    exact (((hdY2.comp t₀ (by simpa using (hasDerivAt_id' t₀).const_mul c)).const_mul c
      |>.congr_deriv (by ring))).congr_of_eventuallyEq hev_l
  have hd2_rhs : HasDerivAt (deriv (fun u ↦ s * Real.besselYInt 0 u))
      (s * deriv (deriv (Real.besselYInt 0)) t₀) t₀ := by
    have hev_r : deriv (fun u ↦ s * Real.besselYInt 0 u) =ᶠ[𝓝 t₀]
        fun u ↦ s * deriv (Real.besselYInt 0) u := by
      filter_upwards [eventually_gt_nhds ht₀] with u hu using (hd1_rhs hu).deriv
    exact ((((Real.contDiffAt_besselYInt 0 ht₀).derivWithin (m := 1)
      (by simp)).differentiableAt one_ne_zero).hasDerivAt.const_mul s).congr_of_eventuallyEq hev_r
  have hd2_eq : c ^ 2 * deriv (deriv (Real.besselYInt 0)) (c * t₀) =
      s * deriv (deriv (Real.besselYInt 0)) t₀ := by
    rw [← hd2_lhs.deriv, hev_d1.deriv_eq, hd2_rhs.deriv]
  have hode1 := Real.sq_mul_deriv_deriv_besselYInt_add 0 (mul_pos hc_pos ht₀)
  have hode2 := Real.sq_mul_deriv_deriv_besselYInt_add 0 ht₀
  simp only [Int.cast_zero, zero_pow two_ne_zero, sub_zero] at hode1 hode2
  have hcomb : (c ^ 2 - 1) * s * t₀ ^ 2 * Real.besselYInt 0 t₀ = 0 := by
    linear_combination hode1 - s * hode2 - t₀ ^ 2 * hd2_eq - t₀ * hd1_eq - (c * t₀) ^ 2 * hYt_eq
  exact hYt₀ ((mul_eq_zero.mp hcomb).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num [c]) hs_ne) (pow_ne_zero 2 ht₀.ne')))

/-- Intended-domain multi-frequency Helmholtz Kaczmarz non-vacuity witness on `D = closedBall 0 1`
and `measurementCircle 2` with distinct positive wavenumbers `0 < κ₁ < κ₂`. -/
theorem kaczmarz_helmholtz_intended_domain_witness :
    let D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let R : ℝ := 2
    ∃ (κ₁ κ₂ : ℝ) (xPts : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 2))
      (yPts : Fin 2 → EuclideanSpace ℝ (Fin 2)) (weights : Fin 2 → ℝ),
      let blocks : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ :=
        fun j ↦ discretizedMeanRealBlock (![κ₁, κ₂] j) (xPts j) yPts weights
      closure D ⊆ openDisk R ∧ (∀ j i, xPts j i ∈ measurementCircle R) ∧
      (∀ l, yPts l ∈ D) ∧ (∀ l, 0 < weights l) ∧ 0 < κ₁ ∧ κ₁ < κ₂ ∧
      Function.Surjective (Matrix.kaczmarzStack blocks).mulVec ∧
      Matrix.kaczmarzStack blocks ≠ 0 ∧
      0 < (Matrix.kaczmarzNormOp blocks 1).minPosSingularValue ∧
      (Matrix.kaczmarzNormOp blocks 1).minPosSingularValue ≤ 1 ∧
      ‖Matrix.kaczmarzProjErrorOp blocks 1‖ =
        √(1 - (Matrix.kaczmarzNormOp blocks 1).minPosSingularValue ^ 2) ∧
      (noisyMeasurementCov (Matrix.kaczmarzStack blocks) (fun _ ↦ 1) 1).PosDef ∧
      ∀ k : ℕ, (kaczmarzAsymptoticCov blocks 1 k
        (noisyMeasurementCov (Matrix.kaczmarzStack blocks) (fun _ ↦ 1) 1)).PosSemidef := by
  intro D R; obtain ⟨κ₁, hκ₁, hsq_ne⟩ := exists_pos_besselYInt_zero_scale_sq_ne
  let detFn : ℝ → ℝ := fun κ₂ ↦
    Real.besselYInt 0 ((3 / 2 : ℝ) * κ₁) * Real.besselYInt 0 ((3 / 2 : ℝ) * κ₂) -
      Real.besselYInt 0 ((5 / 2 : ℝ) * κ₁) * Real.besselYInt 0 ((5 / 2 : ℝ) * κ₂)
  have hdet_κ₁ : detFn κ₁ ≠ 0 := fun h0 ↦ hsq_ne (by dsimp [detFn] at h0; linear_combination h0)
  have hY_cont (a : ℝ) (ha : 0 < a) : ContinuousAt (fun κ ↦ Real.besselYInt 0 (a * κ)) κ₁ :=
    ((Real.contDiffAt_besselYInt 0 (mul_pos ha hκ₁)).continuousAt).comp
      (continuousAt_const.mul continuousAt_id)
  have hdet_cont : ContinuousAt detFn κ₁ :=
    (continuousAt_const.mul (hY_cont _ (by norm_num))).sub
      (continuousAt_const.mul (hY_cont _ (by norm_num)))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hdet_cont.eventually_ne hdet_κ₁)
  let κ₂ : ℝ := κ₁ + ε / 2
  have hκ₁₂ : κ₁ < κ₂ := by dsimp [κ₂]; linarith
  have hdet_ne : detFn κ₂ ≠ 0 := hball (by
    rw [Real.dist_eq]; dsimp [κ₂]; rw [add_sub_cancel_left, abs_of_pos (half_pos hε)]; linarith)
  let xPts : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 2) := fun j _ ↦
    if j = 0 then Elasticity.planarRealVecMk 2 0 else Elasticity.planarRealVecMk (-2) 0
  let yPts : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun l ↦
    if l = 0 then Elasticity.planarRealVecMk (1 / 2) 0 else Elasticity.planarRealVecMk (-1 / 2) 0
  refine ⟨κ₁, κ₂, xPts, yPts, fun _ ↦ 1, ?_⟩; intro blocks
  have hnorm_single (a : ℝ) : ‖Elasticity.planarRealVecMk a 0‖ = |a| := by
    rw [← Real.sqrt_sq (norm_nonneg _), Elasticity.norm_sq_planarRealVecMk]
    simp [Real.sqrt_sq_eq_abs]
  have hnorm_sub_mk (a b : ℝ) :
      ‖Elasticity.planarRealVecMk a 0 - Elasticity.planarRealVecMk b 0‖ = |a - b| := by
    rw [sub_eq_add_neg, show -Elasticity.planarRealVecMk b 0 =
        (-1 : ℝ) • Elasticity.planarRealVecMk b 0 from (neg_one_smul _ _).symm,
      ← Elasticity.planarRealVecMk_smul, ← Elasticity.planarRealVecMk_add, mul_zero, add_zero,
      show a + -1 * b = a - b by ring, hnorm_single]
  have hcl : closure D ⊆ openDisk R := by
    rw [isClosed_closedBall.closure_eq]; exact fun y hy ↦ mem_openDisk_iff.mpr
      (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hy) (by norm_num [R]))
  have hx_mem : ∀ j i, xPts j i ∈ measurementCircle R := fun j _ ↦ by
    rw [mem_measurementCircle_iff]
    dsimp only [xPts, R]
    split_ifs <;> rw [hnorm_single] <;> norm_num
  have hy_mem : ∀ l, yPts l ∈ D := fun l ↦ by
    rw [mem_closedBall_zero_iff]; dsimp only [yPts]; split_ifs <;> rw [hnorm_single] <;> norm_num
  have hsurj : Function.Surjective (Matrix.kaczmarzStack blocks).mulVec := by
    intro b; let A := Matrix.kaczmarzStack blocks
    let a00 := A ⟨0, 0⟩ 0; let a01 := A ⟨0, 0⟩ 1; let a10 := A ⟨1, 0⟩ 0; let a11 := A ⟨1, 0⟩ 1
    have hblk (j l : Fin 2) : A ⟨j, 0⟩ l =
        (1 / 4 : ℝ) * Real.besselYInt 0 (![κ₁, κ₂] j * ‖xPts j 0 - yPts l‖) := by
      dsimp only [A, blocks]; rw [Matrix.kaczmarzStack_apply, discretizedMeanRealBlock_apply_bessel]
      simp
    let d := a00 * a11 - a01 * a10
    have hd_ne : d ≠ 0 := by
      have hd_eq : d = (1 / 16 : ℝ) * detFn κ₂ := by
        dsimp only [d, a00, a01, a10, a11, detFn]; rw [hblk, hblk, hblk, hblk]
        dsimp only [xPts, yPts, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
        rw [hnorm_sub_mk, hnorm_sub_mk, hnorm_sub_mk, hnorm_sub_mk]; norm_num; ring_nf
      rw [hd_eq]; exact mul_ne_zero (by norm_num) hdet_ne
    let q : Fin 2 → ℝ := ![(a11 * b ⟨0, 0⟩ - a01 * b ⟨1, 0⟩) / d,
      (a00 * b ⟨1, 0⟩ - a10 * b ⟨0, 0⟩) / d]
    refine ⟨q, ?_⟩; ext ⟨j, i⟩; fin_cases j <;> fin_cases i <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue]
    · change a00 * q 0 + a01 * q 1 = b ⟨0, 0⟩
      dsimp only [q, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hd_ne]; dsimp [d]; ring
    · change a10 * q 0 + a11 * q 1 = b ⟨1, 0⟩
      dsimp only [q, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp [hd_ne]; dsimp [d]; ring
  have : Nonempty (Σ _ : Fin 2, Fin 1) := ⟨⟨0, 0⟩⟩
  have hAne : Matrix.kaczmarzStack blocks ≠ 0 := kaczmarzStack_ne_zero_of_surjective_mulVec hsurj
  obtain ⟨hσ_pos, hσ_le, hB_norm⟩ := lemma_norm_B_tilde blocks one_pos hAne
  have hΘ_pd : (noisyMeasurementCov (Matrix.kaczmarzStack blocks) (fun _ ↦ 1) 1).PosDef :=
    posDef_noisyMeasurementCov (Matrix.kaczmarzStack blocks) (fun _ ↦ 1) one_ne_zero
  exact ⟨hcl, hx_mem, hy_mem, fun _ ↦ one_pos, hκ₁, hκ₁₂, hsurj, hAne, hσ_pos, hσ_le, hB_norm,
    hΘ_pd, fun k ↦ posSemidef_kaczmarzAsymptoticCov blocks 1 k hΘ_pd.posSemidef⟩
end DomainWitness

end Papers.arxiv_2303_16953
