module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhili Xiao, Shantanu Chakrabartty, "A
   Framework for Analyzing Cross-correlators using Price's Theorem and Piecewise-Linear
   Decomposition", arXiv:2304.09242 (v1), https://arxiv.org/abs/2304.09242. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2304_09242.Correlators
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Topology.Order.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts

/-!
# Price's Theorem and Bivariate Gaussian Correlation Model

This module formalizes the bivariate normal model, linear mixing representation, and Price's
theorem from Section 2 and Section 4.2 of Zhili Xiao and Shantanu Chakrabartty, *"A Framework
for Analyzing Cross-correlators using Price's Theorem and Piecewise-Linear Decomposition"*
(`arXiv:2304.09242v1`):

1. **Standard Bivariate Normal Density, Law, and Linear Mixing**: the correlation matrix
   `corrMatrix R`, the standard bivariate normal law `bivariateNormalLaw R` on
   `EuclideanSpace ℝ (Fin 2)` for $R \in [-1, 1]$, identification of its Lebesgue density on
   $R \in (-1, 1)$ with `bivariateNormalPDF R`, zero-mean unit-variance Pearson correlation
   `pearsonCorr_coords_bivariateNormalLaw`, marginal laws of $X + Y$ and $X - Y$, and the linear
   mixing representation $X_1 = S_1$, $X_2 = R S_1 + \sqrt{1 - R^2} S_2$ for independent standard
   normal $S_1, S_2$.
2. **Price's Theorem**: differentiation of $\mathbb{E}[F(X, Y)]$ with respect to the correlation
   parameter $R \in (-1, 1)$ for $C^2$ functions $F$ of at most exponential growth, proved via
   dominated differentiation under the integral sign, orthogonal rotation invariance of the
   2D standard Gaussian law, and Stein's Gaussian integration-by-parts identity.

## Main declarations

* `Papers.arxiv_2304_09242.corrMatrix`, `Papers.arxiv_2304_09242.bivariateNormalLaw`,
  `Papers.arxiv_2304_09242.bivariateNormalPDF`,
  `Papers.arxiv_2304_09242.multivariateGaussianPDFReal_corrMatrix`,
  `Papers.arxiv_2304_09242.bivariateNormalLaw_eq_withDensity`: standard bivariate Gaussian law
  and density.
* `Papers.arxiv_2304_09242.bivariateNormalLaw_eq_map_gaussianReal_prod`,
  `Papers.arxiv_2304_09242.hasLaw_linear_mixing`,
  `Papers.arxiv_2304_09242.pearsonCorr_coords_bivariateNormalLaw`: linear mixing representation
  and correlation identity.
* `Papers.arxiv_2304_09242.map_add_coords_bivariateNormalLaw`,
  `Papers.arxiv_2304_09242.map_sub_coords_bivariateNormalLaw`: Gaussian laws of $X + Y$ and
  $X - Y$.
* `Papers.arxiv_2304_09242.integrable_of_exp_growth_bivariateNormalLaw`,
  `Papers.arxiv_2304_09242.hasDerivAt_integral_bivariateNormalLaw`: Price's theorem
  $\frac{\partial}{\partial R} \mathbb{E}[F(X, Y)] = \mathbb{E}[\partial_x \partial_y F(X, Y)]$.

## Source correspondence

* `\label{eqn:pdf}` (`template.tex`, lines 263–267):
  `corrMatrix`, `bivariateNormalLaw`, `bivariateNormalPDF`,
  `multivariateGaussianPDFReal_corrMatrix`, `bivariateNormalLaw_eq_withDensity`.
* `\label{eq:price1}`, `\label{eq:pdf2}` (`template.tex`, lines 283–291):
  `hasDerivAt_integral_bivariateNormalLaw`.
* Linear mixing representation (`template.tex`, lines 509–516):
  `mixingMatrix`, `mixingMatrix_mul_transpose`, `bivariateNormalLaw_eq_map_gaussianReal_prod`,
  `hasLaw_linear_mixing`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology MatrixOrder

namespace Papers.arxiv_2304_09242

/-! ### 1. Standard Bivariate Normal Density, Law, and Linear Mixing -/

section BivariateNormal

/-- Standard $2 \times 2$ correlation matrix $\Sigma(R) = \begin{pmatrix} 1 & R \\ R & 1
\end{pmatrix}$. -/
def corrMatrix (R : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else R

/-- Entry evaluation of `corrMatrix`. -/
@[simp]
theorem corrMatrix_apply (R : ℝ) (i j : Fin 2) :
    corrMatrix R i j = if i = j then 1 else R := rfl

/-- `corrMatrix R` is symmetric. -/
theorem isSymm_corrMatrix (R : ℝ) : (corrMatrix R).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Determinant of `corrMatrix R`: $\det \Sigma(R) = 1 - R^2$. -/
@[simp]
theorem det_corrMatrix (R : ℝ) : (corrMatrix R).det = 1 - R ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [corrMatrix_apply, ↓reduceIte, zero_ne_one, one_ne_zero]
  ring

/-- Lower-triangular Cholesky / linear-mixing matrix
$M(R) = \begin{pmatrix} 1 & 0 \\ R & \sqrt{1 - R^2} \end{pmatrix}$. -/
def mixingMatrix (R : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then R else √(1 - R ^ 2))

/-- Entry evaluation of `mixingMatrix`. -/
@[simp]
theorem mixingMatrix_apply (R : ℝ) (i j : Fin 2) :
    mixingMatrix R i j =
      if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then R else √(1 - R ^ 2)) := rfl

/-- Factorization $\Sigma(R) = M(R) M(R)^\top$ for $R \in [-1, 1]$. -/
theorem mixingMatrix_mul_transpose {R : ℝ} (hR : R ∈ Set.Icc (-1) 1) :
    mixingMatrix R * (mixingMatrix R).transpose = corrMatrix R := by
  have h1 : 0 ≤ 1 - R ^ 2 := by nlinarith [hR.1, hR.2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ← sq, Real.sq_sqrt h1]

/-- For $R \in [-1, 1]$, `corrMatrix R` is symmetric positive semidefinite. -/
theorem posSemidef_corrMatrix {R : ℝ} (hR : R ∈ Set.Icc (-1) 1) :
    (corrMatrix R).PosSemidef := by
  have h1 := (Matrix.PosSemidef.one (n := Fin 2) (R := ℝ)).mul_mul_conjTranspose_same
    (mixingMatrix R)
  have heq : mixingMatrix R * (1 : Matrix (Fin 2) (Fin 2) ℝ) * (mixingMatrix R).conjTranspose =
      corrMatrix R := by
    rw [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial, mixingMatrix_mul_transpose hR]
  rwa [heq] at h1

/-- For $R \in (-1, 1)$, `corrMatrix R` is symmetric positive definite. -/
theorem posDef_corrMatrix {R : ℝ} (hR : R ∈ Set.Ioo (-1) 1) :
    (corrMatrix R).PosDef := by
  refine (posSemidef_corrMatrix ⟨hR.1.le, hR.2.le⟩).posDef_iff_det_ne_zero.mpr ?_
  rw [det_corrMatrix]
  nlinarith [hR.1, hR.2]

/-- Explicit inverse of `corrMatrix R` for $R \in (-1, 1)$:
$\Sigma(R)^{-1} = (1 - R^2)^{-1} \begin{pmatrix} 1 & -R \\ -R & 1 \end{pmatrix}$. -/
theorem inv_corrMatrix {R : ℝ} (hR : R ∈ Set.Ioo (-1) 1) :
    (corrMatrix R)⁻¹ = (1 - R ^ 2)⁻¹ • Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else -R := by
  have hdet : 1 - R ^ 2 ≠ 0 := by nlinarith [hR.1, hR.2]
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hdet] <;> ring

/-- Standard bivariate normal probability law $\mathcal{N}(0, \Sigma(R))$ on
`EuclideanSpace ℝ (Fin 2)`. -/
def bivariateNormalLaw (R : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ProbabilityTheory.multivariateGaussian 0 (corrMatrix R)

/-- Definitional unfolding of `bivariateNormalLaw`. -/
theorem bivariateNormalLaw_def (R : ℝ) :
    bivariateNormalLaw R = ProbabilityTheory.multivariateGaussian 0 (corrMatrix R) := rfl

instance instIsProbabilityMeasureBivariateNormalLaw (R : ℝ) :
    IsProbabilityMeasure (bivariateNormalLaw R) := by
  rw [bivariateNormalLaw_def]
  infer_instance

/-- Classical bivariate normal probability density function
$p(x, y; R) = \frac{1}{2\pi\sqrt{1 - R^2}} \exp\left[-\frac{x^2 + y^2 - 2Rxy}{2(1 - R^2)}\right]$.
-/
def bivariateNormalPDF (R x y : ℝ) : ℝ :=
  (2 * Real.pi * √(1 - R ^ 2))⁻¹ * Real.exp (-(x ^ 2 + y ^ 2 - 2 * R * x * y) / (2 * (1 - R ^ 2)))

/-- Definitional unfolding of `bivariateNormalPDF`. -/
theorem bivariateNormalPDF_def (R x y : ℝ) :
    bivariateNormalPDF R x y =
      (2 * Real.pi * √(1 - R ^ 2))⁻¹ *
        Real.exp (-(x ^ 2 + y ^ 2 - 2 * R * x * y) / (2 * (1 - R ^ 2))) := rfl

/-- Identification of `TauCeti.Probability.multivariateGaussianPDFReal 0 (corrMatrix R)` with
`bivariateNormalPDF R` for $R \in (-1, 1)$. -/
theorem multivariateGaussianPDFReal_corrMatrix {R : ℝ} (hR : R ∈ Set.Ioo (-1) 1)
    (z : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.Probability.multivariateGaussianPDFReal 0 (corrMatrix R) z =
      bivariateNormalPDF R (z 0) (z 1) := by
  have h1 : 0 < 1 - R ^ 2 := by nlinarith [hR.1, hR.2]
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def, bivariateNormalPDF_def]
  simp only [Fintype.card_fin, Nat.cast_ofNat, sub_zero, det_corrMatrix]
  have hpow1 : (2 * Real.pi) ^ (-(2 : ℝ) / 2) = (2 * Real.pi)⁻¹ := by
    rw [show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
  have hpow2 : (1 - R ^ 2) ^ (-(1 : ℝ) / 2) = (√(1 - R ^ 2))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h1.le]
    congr 1
    ring
  have hquad : -inner ℝ z ((corrMatrix R)⁻¹.toEuclideanLin z) / 2 =
      -((z 0) ^ 2 + (z 1) ^ 2 - 2 * R * z 0 * z 1) / (2 * (1 - R ^ 2)) := by
    rw [inv_corrMatrix hR]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
      Matrix.of_apply, ↓reduceIte, zero_ne_one, one_ne_zero]
    field_simp [h1.ne']
    ring
  rw [hpow1, hpow2, hquad, ← mul_inv]

/-- Lebesgue density presentation of `bivariateNormalLaw R` for $R \in (-1, 1)$. -/
theorem bivariateNormalLaw_eq_withDensity {R : ℝ} (hR : R ∈ Set.Ioo (-1) 1) :
    bivariateNormalLaw R =
      volume.withDensity (fun z : EuclideanSpace ℝ (Fin 2) ↦
        ENNReal.ofReal (bivariateNormalPDF R (z 0) (z 1))) := by
  rw [bivariateNormalLaw_def,
    TauCeti.Probability.multivariateGaussian_eq_withDensity (posDef_corrMatrix hR)]
  refine withDensity_congr_ae (.of_forall fun z ↦ ?_)
  simp only [TauCeti.Probability.multivariateGaussianPDF_def,
    multivariateGaussianPDFReal_corrMatrix hR z]

private noncomputable def stdProdToEuclidean : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
  fun p ↦ WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm p)

private lemma measurable_stdProdToEuclidean : Measurable stdProdToEuclidean := by
  unfold stdProdToEuclidean
  fun_prop

private lemma measurable_linearMixing (R : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then p.1 else R * p.1 + √(1 - R ^ 2) * p.2)) := by
  refine Measurable.comp (by fun_prop) (Measurable.of_eval fun i ↦ ?_)
  fin_cases i <;> fun_prop

private lemma map_stdProdToEuclidean_gaussianReal_prod :
    ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)).map
      stdProdToEuclidean =
      ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hpi :
      ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)).map
        MeasurableEquiv.finTwoArrow.symm =
        Measure.pi (fun _ : Fin 2 ↦ ProbabilityTheory.gaussianReal 0 1) := by
    rw [← (measurePreserving_finTwoArrow (ProbabilityTheory.gaussianReal 0 1)).map_eq,
      Measure.map_map MeasurableEquiv.finTwoArrow.symm.measurable
        MeasurableEquiv.finTwoArrow.measurable]
    have hcomp :
        (⇑MeasurableEquiv.finTwoArrow.symm ∘ ⇑MeasurableEquiv.finTwoArrow :
          (Fin 2 → ℝ) → (Fin 2 → ℝ)) = id :=
      funext fun f ↦ by ext i; fin_cases i <;> rfl
    rw [hcomp, Measure.map_id]
  have h0 :
      (fun i : Fin 2 ↦ ProbabilityTheory.gaussianReal ((0 : EuclideanSpace ℝ (Fin 2)) i) 1) =
        fun _ : Fin 2 ↦ ProbabilityTheory.gaussianReal 0 1 := rfl
  rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0, h0, ← hpi,
    Measure.map_map (by fun_prop) MeasurableEquiv.finTwoArrow.symm.measurable]
  rfl

/-- Linear mixing representation of `bivariateNormalLaw R` as the pushforward of two independent
standard normal variables $(S_1, S_2)$ under $(s_1, s_2) \mapsto (s_1, R s_1 + \sqrt{1 - R^2} s_2)$
for $R \in [-1, 1]$. -/
theorem bivariateNormalLaw_eq_map_gaussianReal_prod {R : ℝ} (hR : R ∈ Set.Icc (-1) 1) :
    bivariateNormalLaw R =
      ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦
          WithLp.toLp 2 (fun i : Fin 2 ↦
            if i = 0 then p.1 else R * p.1 + √(1 - R ^ 2) * p.2)) := by
  have haff := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin 2)) (Matrix.PosSemidef.one (n := Fin 2) (R := ℝ))
    (mixingMatrix R) 0
  have hcov :
      mixingMatrix R * (1 : Matrix (Fin 2) (Fin 2) ℝ) * (mixingMatrix R).transpose =
        corrMatrix R := by
    rw [Matrix.mul_one, mixingMatrix_mul_transpose hR]
  have hzero : (mixingMatrix R).toEuclideanLin (0 : EuclideanSpace ℝ (Fin 2)) + 0 = 0 := by simp
  rw [hcov, hzero] at haff
  rw [bivariateNormalLaw_def, ← haff, ← map_stdProdToEuclidean_gaussianReal_prod,
    Measure.map_map (by fun_prop) measurable_stdProdToEuclidean]
  congr 1
  ext p i
  fin_cases i <;>
    simp [stdProdToEuclidean, mixingMatrix, Matrix.toLpLin_apply,
      Matrix.vecHead, Matrix.vecTail];
    ring

/-- For independent standard normal random variables $S_1, S_2$, the mixed pair
$(S_1, R S_1 + \sqrt{1 - R^2} S_2)$ has law `bivariateNormalLaw R` for all $R \in [-1, 1]$. -/
theorem hasLaw_linear_mixing {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S₁ S₂ : Ω → ℝ}
    (hS₁ : HasLaw S₁ (ProbabilityTheory.gaussianReal 0 1) μ)
    (hS₂ : HasLaw S₂ (ProbabilityTheory.gaussianReal 0 1) μ)
    (hindep : S₁ ⟂ᵢ[μ] S₂) {R : ℝ} (hR : R ∈ Set.Icc (-1) 1) :
    HasLaw
      (fun ω ↦ WithLp.toLp 2 (fun i : Fin 2 ↦
        if i = 0 then S₁ ω else R * S₁ ω + √(1 - R ^ 2) * S₂ ω))
      (bivariateNormalLaw R) μ := by
  have : IsFiniteMeasure μ := hS₁.isFiniteMeasure
  have hprod : HasLaw (fun ω ↦ (S₁ ω, S₂ ω))
      ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)) μ :=
    hindep.hasLaw_prod hS₁ hS₂
  let φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then p.1 else R * p.1 + √(1 - R ^ 2) * p.2)
  have hφ_meas : Measurable φ := measurable_linearMixing R
  refine ⟨hφ_meas.comp_aemeasurable hprod.aemeasurable, ?_⟩
  change μ.map (φ ∘ fun ω ↦ (S₁ ω, S₂ ω)) = bivariateNormalLaw R
  rw [← AEMeasurable.map_map_of_aemeasurable hφ_meas.aemeasurable hprod.aemeasurable,
    hprod.map_eq, bivariateNormalLaw_eq_map_gaussianReal_prod hR]

/-- First coordinate of `bivariateNormalLaw R` has zero expectation. -/
@[simp]
theorem integral_coord_zero_bivariateNormalLaw (R : ℝ) :
    ∫ z : EuclideanSpace ℝ (Fin 2), z 0 ∂(bivariateNormalLaw R) = 0 := by
  simp [bivariateNormalLaw_def, TauCeti.Probability.integral_eval_multivariateGaussian]

/-- Second coordinate of `bivariateNormalLaw R` has zero expectation. -/
@[simp]
theorem integral_coord_one_bivariateNormalLaw (R : ℝ) :
    ∫ z : EuclideanSpace ℝ (Fin 2), z 1 ∂(bivariateNormalLaw R) = 0 := by
  simp [bivariateNormalLaw_def, TauCeti.Probability.integral_eval_multivariateGaussian]

/-- First coordinate of `bivariateNormalLaw R` has unit variance for $R \in [-1, 1]$. -/
theorem variance_coord_zero_bivariateNormalLaw {R : ℝ} (hR : R ∈ Set.Icc (-1) 1) :
    variance (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) (bivariateNormalLaw R) = 1 := by
  rw [bivariateNormalLaw_def,
    variance_eval_multivariateGaussian (posSemidef_corrMatrix hR) 0]
  rfl

/-- Second coordinate of `bivariateNormalLaw R` has unit variance for $R \in [-1, 1]$. -/
theorem variance_coord_one_bivariateNormalLaw {R : ℝ} (hR : R ∈ Set.Icc (-1) 1) :
    variance (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) (bivariateNormalLaw R) = 1 := by
  rw [bivariateNormalLaw_def,
    variance_eval_multivariateGaussian (posSemidef_corrMatrix hR) 1]
  rfl

/-- Cross-correlation expectation $\mathbb{E}[X Y] = R$ under `bivariateNormalLaw R` for
$R \in [-1, 1]$. -/
theorem integral_mul_coords_bivariateNormalLaw {R : ℝ} (hR : R ∈ Set.Icc (-1) 1) :
    ∫ z : EuclideanSpace ℝ (Fin 2), z 0 * z 1 ∂(bivariateNormalLaw R) = R := by
  have hcov : cov[fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0,
      fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1; bivariateNormalLaw R] = R := by
    simpa [bivariateNormalLaw_def] using
      covariance_eval_multivariateGaussian (posSemidef_corrMatrix hR) (μ := 0) 0 1
  have hm0 : MemLp (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) 2 (bivariateNormalLaw R) := by
    rw [bivariateNormalLaw_def]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp_memLp' IsGaussian.memLp_two_id
  have hm1 : MemLp (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) 2 (bivariateNormalLaw R) := by
    rw [bivariateNormalLaw_def]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp_memLp' IsGaussian.memLp_two_id
  rw [covariance_eq_sub hm0 hm1, integral_coord_zero_bivariateNormalLaw,
    integral_coord_one_bivariateNormalLaw] at hcov
  dsimp only [Pi.mul_apply] at hcov
  linarith

/-- Pearson correlation of the two coordinates under `bivariateNormalLaw R` equals $R$ for all
$R \in [-1, 1]$. -/
theorem pearsonCorr_coords_bivariateNormalLaw {R : ℝ} (hR : R ∈ Set.Icc (-1) 1) :
    ProbabilityTheory.pearsonCorr
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) (bivariateNormalLaw R) = R := by
  have hm0 : MemLp (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) 2 (bivariateNormalLaw R) := by
    rw [bivariateNormalLaw_def]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp_memLp' IsGaussian.memLp_two_id
  have hm1 : MemLp (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) 2 (bivariateNormalLaw R) := by
    rw [bivariateNormalLaw_def]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp_memLp' IsGaussian.memLp_two_id
  rw [pearsonCorr_eq_integral_mul_of_zero_mean_unit_var hm0 hm1
    (integral_coord_zero_bivariateNormalLaw R) (integral_coord_one_bivariateNormalLaw R)
    (variance_coord_zero_bivariateNormalLaw hR) (variance_coord_one_bivariateNormalLaw hR),
    integral_mul_coords_bivariateNormalLaw hR]

/-- Pushforward of `bivariateNormalLaw R` under $(x, y) \mapsto x + y$ is
$\mathcal{N}(0, 2(1 + R))$. -/
theorem map_add_coords_bivariateNormalLaw {R : ℝ} (hR : R ∈ Set.Icc (-1) 1) :
    (bivariateNormalLaw R).map (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 + z 1) =
      ProbabilityTheory.gaussianReal 0 ⟨2 * (1 + R), by linarith [hR.1]⟩ := by
  let L : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  have haff := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin 2)) (posSemidef_corrMatrix hR) L 0
  have h1 : (bivariateNormalLaw R).map (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 + z 1) =
      ((bivariateNormalLaw R).map (fun x ↦ L.toEuclideanLin x + 0)).map (fun w ↦ w 0) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    ext z
    simp [L, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [h1, bivariateNormalLaw_def, haff]
  have hS : (L * corrMatrix R * L.transpose).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_corrMatrix hR).mul_mul_conjTranspose_same L
  have hmp := measurePreserving_eval_multivariateGaussian (μ := L.toEuclideanLin 0 + 0) hS (i := 0)
  rw [hmp.map_eq]
  congr 1
  · simp
  · apply NNReal.coe_injective
    have hentry : (L * corrMatrix R * L.transpose) 0 0 = 2 * (1 + R) := by
      simp only [L, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, corrMatrix_apply,
        Fin.sum_univ_two, ↓reduceIte, zero_ne_one, one_ne_zero]
      ring
    simp [hentry, Real.coe_toNNReal _ (by linarith [hR.1] : 0 ≤ 2 * (1 + R))]
    rfl

/-- Pushforward of `bivariateNormalLaw R` under $(x, y) \mapsto x - y$ is
$\mathcal{N}(0, 2(1 - R))$. -/
theorem map_sub_coords_bivariateNormalLaw {R : ℝ} (hR : R ∈ Set.Icc (-1) 1) :
    (bivariateNormalLaw R).map (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 - z 1) =
      ProbabilityTheory.gaussianReal 0 ⟨2 * (1 - R), by linarith [hR.2]⟩ := by
  let L : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else -1
  have haff := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin 2)) (posSemidef_corrMatrix hR) L 0
  have h1 : (bivariateNormalLaw R).map (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 - z 1) =
      ((bivariateNormalLaw R).map (fun x ↦ L.toEuclideanLin x + 0)).map (fun w ↦ w 0) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    ext z
    simp [L, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
  rw [h1, bivariateNormalLaw_def, haff]
  have hS : (L * corrMatrix R * L.transpose).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_corrMatrix hR).mul_mul_conjTranspose_same L
  have hmp := measurePreserving_eval_multivariateGaussian (μ := L.toEuclideanLin 0 + 0) hS (i := 0)
  rw [hmp.map_eq]
  congr 1
  · simp
  · apply NNReal.coe_injective
    have hentry : (L * corrMatrix R * L.transpose) 0 0 = 2 * (1 - R) := by
      simp only [L, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, corrMatrix_apply,
        Fin.sum_univ_two, ↓reduceIte, zero_ne_one, one_ne_zero]
      ring
    simp [hentry, Real.coe_toNNReal _ (by linarith [hR.2] : 0 ≤ 2 * (1 - R))]
    rfl

end BivariateNormal

/-! ### 2. Price's Theorem -/

section PricesTheorem

private lemma continuous_euclidPair :
    Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0, z 1)) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.prodMk
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous

private lemma integrable_exp_abs_gaussianReal (B : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (B * |x|)) (ProbabilityTheory.gaussianReal 0 1) := by
  have h1 : Integrable (fun x : ℝ ↦ Real.exp (B * x)) (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.integrable_exp_mul_gaussianReal B
  have h2 : Integrable (fun x : ℝ ↦ Real.exp ((-B) * x)) (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.integrable_exp_mul_gaussianReal (-B)
  refine (h1.add h2).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  dsimp only [Pi.add_apply]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    linarith [Real.exp_pos ((-B) * x)]
  · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]
    linarith [Real.exp_pos (B * x)]

private lemma integrable_exp_abs_prod_gaussianReal (B : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ Real.exp (B * (|p.1| + |p.2|)))
      ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)) := by
  have heq : (fun p : ℝ × ℝ ↦ Real.exp (B * (|p.1| + |p.2|))) =
      fun p : ℝ × ℝ ↦ Real.exp (B * |p.1|) * Real.exp (B * |p.2|) := by
    ext p
    rw [mul_add, Real.exp_add]
  rw [heq]
  exact (integrable_exp_abs_gaussianReal B).mul_prod (integrable_exp_abs_gaussianReal B)

private lemma orthogonal_rotation_gaussianReal_prod {R : ℝ} (hR : R ∈ Set.Icc (-1) 1) :
    ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)).map
      (fun p : ℝ × ℝ ↦ (R * p.1 + √(1 - R ^ 2) * p.2, √(1 - R ^ 2) * p.1 - R * p.2)) =
      (ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1) := by
  have h1 : 0 ≤ 1 - R ^ 2 := by nlinarith [hR.1, hR.2]
  let O : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then R else √(1 - R ^ 2))
      else (if j = 0 then √(1 - R ^ 2) else -R)
  have hOO : O * (1 : Matrix (Fin 2) (Fin 2) ℝ) * O.transpose = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [O, Matrix.mul_apply, Fin.sum_univ_two, ← sq, Real.sq_sqrt h1] <;> ring
  have haff := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin 2)) (Matrix.PosSemidef.one (n := Fin 2) (R := ℝ)) O 0
  have hzero : O.toEuclideanLin (0 : EuclideanSpace ℝ (Fin 2)) + 0 = 0 := by simp
  rw [hOO, hzero] at haff
  have hmp := measurePreserving_finTwoArrow (ProbabilityTheory.gaussianReal 0 1)
  have hback :
      (ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).map
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0, z 1)) =
        (ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1) := by
    rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0,
      Measure.map_map (by fun_prop) (by fun_prop)]
    exact hmp.map_eq
  calc
    ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦ (R * p.1 + √(1 - R ^ 2) * p.2, √(1 - R ^ 2) * p.1 - R * p.2))
      = (((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)).map
          stdProdToEuclidean).map (fun z : EuclideanSpace ℝ (Fin 2) ↦
            (O.toEuclideanLin z + 0) |> fun w ↦ (w 0, w 1)) := by
          rw [Measure.map_map (by fun_prop) measurable_stdProdToEuclidean]
          congr 1
          ext p <;>
            simp [stdProdToEuclidean, O, Matrix.toLpLin_apply, Matrix.vecHead, Matrix.vecTail,
              sub_eq_add_neg] <;> ring
    _ = ((ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).map
          (fun x ↦ O.toEuclideanLin x + 0)).map
            (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 0, w 1)) := by
          rw [map_stdProdToEuclidean_gaussianReal_prod,
            Measure.map_map (by fun_prop) (by fun_prop)]
          rfl
    _ = (ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1) := by
          rw [haff, hback]

/-- Any continuous function $G : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ with at most
exponential growth $|G(x, y)| \le C \exp(A(|x| + |y|))$ is integrable under `bivariateNormalLaw R`
for all $R \in [-1, 1]$. -/
theorem integrable_of_exp_growth_bivariateNormalLaw {G : ℝ → ℝ → ℝ}
    (hG_cont : Continuous (Function.uncurry G))
    {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hgrowth : ∀ x y : ℝ, |G x y| ≤ C * Real.exp (A * (|x| + |y|)))
    {R : ℝ} (hR : R ∈ Set.Icc (-1) 1) :
    Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ G (z 0) (z 1)) (bivariateNormalLaw R) := by
  have h1 : 0 ≤ 1 - R ^ 2 := by nlinarith [hR.1, hR.2]
  have hR_abs : |R| ≤ 1 := abs_le.mpr hR
  have hsqrt_le : √(1 - R ^ 2) ≤ 1 :=
    (Real.sqrt_le_sqrt (by linarith [sq_nonneg R])).trans_eq Real.sqrt_one
  rw [bivariateNormalLaw_eq_map_gaussianReal_prod hR,
    integrable_map_measure (g := fun z : EuclideanSpace ℝ (Fin 2) ↦ G (z 0) (z 1))
      (hG_cont.comp continuous_euclidPair).aestronglyMeasurable
      (measurable_linearMixing R).aemeasurable]
  refine ((integrable_exp_abs_prod_gaussianReal (2 * A)).const_mul C).mono' (by fun_prop)
    (ae_of_all _ fun p ↦ ?_)
  dsimp only [Function.comp_apply]
  have hy_le : |R * p.1 + √(1 - R ^ 2) * p.2| ≤ |p.1| + |p.2| := by
    calc |R * p.1 + √(1 - R ^ 2) * p.2|
        ≤ |R * p.1| + |√(1 - R ^ 2) * p.2| := abs_add_le _ _
      _ = |R| * |p.1| + √(1 - R ^ 2) * |p.2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ 1 * |p.1| + 1 * |p.2| := add_le_add
          (mul_le_mul_of_nonneg_right hR_abs (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hsqrt_le (abs_nonneg _))
      _ = |p.1| + |p.2| := by ring
  have harg : A * (|p.1| + |R * p.1 + √(1 - R ^ 2) * p.2|) ≤ (2 * A) * (|p.1| + |p.2|) := by
    nlinarith [abs_nonneg p.1, abs_nonneg p.2]
  rw [Real.norm_eq_abs]
  exact (hgrowth p.1 (R * p.1 + √(1 - R ^ 2) * p.2)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) hC)

/-- **Price's Theorem**: for a $C^2$ function $F : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$
whose values and partial derivatives $\partial_y F$ and $\partial_x \partial_y F$ satisfy an
exponential growth bound $C \exp(A(|x| + |y|))$, the expected value $\mathbb{E}[F(X, Y)]$ under
the standard bivariate Gaussian law is differentiable on $R \in (-1, 1)$ with derivative
$$\frac{\partial}{\partial R} \mathbb{E}[F(X, Y)] =
\mathbb{E}\left[\frac{\partial^2 F}{\partial x \partial y}(X, Y)\right].$$ -/
theorem hasDerivAt_integral_bivariateNormalLaw {F F_y F_xy : ℝ → ℝ → ℝ}
    (hFy : ∀ x y, HasDerivAt (F x) (F_y x y) y)
    (hFxy : ∀ x y, HasDerivAt (fun x' ↦ F_y x' y) (F_xy x y) x)
    (hF_cont : Continuous (Function.uncurry F))
    (hFy_cont : Continuous (Function.uncurry F_y))
    (hFxy_cont : Continuous (Function.uncurry F_xy))
    {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hgrowth : ∀ x y : ℝ,
      |F x y| ≤ C * Real.exp (A * (|x| + |y|)) ∧
      |F_y x y| ≤ C * Real.exp (A * (|x| + |y|)) ∧
      |F_xy x y| ≤ C * Real.exp (A * (|x| + |y|)))
    {R : ℝ} (hR : R ∈ Set.Ioo (-1) 1) :
    HasDerivAt
      (fun ρ ↦ ∫ z : EuclideanSpace ℝ (Fin 2), F (z 0) (z 1) ∂(bivariateNormalLaw ρ))
      (∫ z : EuclideanSpace ℝ (Fin 2), F_xy (z 0) (z 1) ∂(bivariateNormalLaw R)) R := by
  let γ₂ : Measure (ℝ × ℝ) :=
    (ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)
  let G : ℝ → ℝ × ℝ → ℝ := fun ρ p ↦ F p.1 (ρ * p.1 + √(1 - ρ ^ 2) * p.2)
  let G' : ℝ → ℝ × ℝ → ℝ :=
    fun ρ p ↦ (p.1 - (ρ / √(1 - ρ ^ 2)) * p.2) * F_y p.1 (ρ * p.1 + √(1 - ρ ^ 2) * p.2)
  have h_eq_on :
      (fun ρ ↦ ∫ z : EuclideanSpace ℝ (Fin 2), F (z 0) (z 1) ∂(bivariateNormalLaw ρ)) =ᶠ[𝓝 R]
        (fun ρ ↦ ∫ p : ℝ × ℝ, G ρ p ∂γ₂) := by
    filter_upwards [Ioo_mem_nhds hR.1 hR.2] with ρ hρ
    rw [bivariateNormalLaw_eq_map_gaussianReal_prod ⟨hρ.1.le, hρ.2.le⟩,
      integral_map (f := fun z : EuclideanSpace ℝ (Fin 2) ↦ F (z 0) (z 1))
        (measurable_linearMixing ρ).aemeasurable
        (hF_cont.comp continuous_euclidPair).aestronglyMeasurable]
    rfl
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp (Ioo_mem_nhds hR.1 hR.2)
  let r₀ : ℝ := max (|R - ε / 2|) (|R + ε / 2|)
  have hr₀_lt : r₀ < 1 := by
    have h1 : R - ε / 2 ∈ Set.Ioo (-1) 1 := hε_sub (by
      rw [Metric.mem_ball, Real.dist_eq, show R - ε / 2 - R = -(ε / 2) by ring, abs_neg,
        abs_of_pos (half_pos hε_pos)]
      linarith)
    have h2 : R + ε / 2 ∈ Set.Ioo (-1) 1 := hε_sub (by
      rw [Metric.mem_ball, Real.dist_eq, show R + ε / 2 - R = ε / 2 by ring,
        abs_of_pos (half_pos hε_pos)]
      linarith)
    exact max_lt (abs_lt.mpr h1) (abs_lt.mpr h2)
  have hr₀_nn : 0 ≤ r₀ := le_max_of_le_left (abs_nonneg _)
  let δ : ℝ := √(1 - r₀ ^ 2)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by nlinarith)
  have hball_sub : Metric.ball R (ε / 2) ⊆ Set.Icc (-r₀) r₀ := by
    intro ρ hρ
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hρ
    refine abs_le.mp ?_
    rcases le_total 0 ρ with hρ0 | hρ0
    · rw [abs_of_nonneg hρ0]
      exact (le_abs_self (R + ε / 2)).trans' (by linarith) |>.trans (le_max_right _ _)
    · rw [abs_of_nonpos hρ0]
      exact (neg_le_abs (R - ε / 2)).trans' (by linarith) |>.trans (le_max_left _ _)
  have hG_int_R : Integrable (G R) γ₂ := by
    have h := integrable_of_exp_growth_bivariateNormalLaw hF_cont hC hA
      (fun x y ↦ (hgrowth x y).1) ⟨hR.1.le, hR.2.le⟩
    rw [bivariateNormalLaw_eq_map_gaussianReal_prod ⟨hR.1.le, hR.2.le⟩,
      integrable_map_measure (g := fun z : EuclideanSpace ℝ (Fin 2) ↦ F (z 0) (z 1))
        (hF_cont.comp continuous_euclidPair).aestronglyMeasurable
        (measurable_linearMixing R).aemeasurable] at h
    exact h
  have hG_meas : ∀ᶠ ρ in 𝓝 R, AEStronglyMeasurable (G ρ) γ₂ := by
    filter_upwards [Metric.ball_mem_nhds R (half_pos hε_pos)] with ρ hρ
    have hρ_oo : ρ ∈ Set.Ioo (-1) 1 := hε_sub (Metric.ball_subset_ball (by linarith) hρ)
    have hcont : Continuous (fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + √(1 - ρ ^ 2) * p.2)) := by fun_prop
    exact (hF_cont.comp hcont).aestronglyMeasurable
  have hG'_meas : AEStronglyMeasurable (G' R) γ₂ := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ (p.1, R * p.1 + √(1 - R ^ 2) * p.2)) := by fun_prop
    exact ((continuous_fst.sub (continuous_const.mul continuous_snd)).mul
      (hFy_cont.comp hcont)).aestronglyMeasurable
  let bound : ℝ × ℝ → ℝ := fun p ↦ (C / δ) * Real.exp ((2 * A + 1) * (|p.1| + |p.2|))
  have hbound_int : Integrable bound γ₂ :=
    (integrable_exp_abs_prod_gaussianReal (2 * A + 1)).const_mul (C / δ)
  have h_bound : ∀ᵐ p ∂γ₂, ∀ ρ ∈ Metric.ball R (ε / 2), ‖G' ρ p‖ ≤ bound p := by
    refine ae_of_all _ fun p ρ hρ ↦ ?_
    have hρ_r₀ : ρ ∈ Set.Icc (-r₀) r₀ := hball_sub hρ
    have hρ_abs : |ρ| ≤ 1 := (abs_le.mpr hρ_r₀).trans hr₀_lt.le
    have hsqrt_ge : δ ≤ √(1 - ρ ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [hρ_r₀.1, hρ_r₀.2])
    have hsqrt_le : √(1 - ρ ^ 2) ≤ 1 :=
      (Real.sqrt_le_sqrt (by linarith [sq_nonneg ρ])).trans_eq Real.sqrt_one
    have hfac_le : |p.1 - (ρ / √(1 - ρ ^ 2)) * p.2| ≤ (|p.1| + |p.2|) / δ := by
      calc |p.1 - (ρ / √(1 - ρ ^ 2)) * p.2|
          ≤ |p.1| + |(ρ / √(1 - ρ ^ 2)) * p.2| := abs_sub _ _
        _ = |p.1| + (|ρ| / √(1 - ρ ^ 2)) * |p.2| := by
            rw [abs_mul, abs_div, abs_of_pos (hδ_pos.trans_le hsqrt_ge)]
        _ ≤ |p.1| / δ + (1 / δ) * |p.2| := by
            have h1 : |p.1| ≤ |p.1| / δ := by
              rw [le_div_iff₀ hδ_pos]
              have hδ_le1 : δ ≤ 1 :=
                (Real.sqrt_le_sqrt (by linarith [sq_nonneg r₀])).trans_eq Real.sqrt_one
              nlinarith [abs_nonneg p.1]
            have h2 : |ρ| / √(1 - ρ ^ 2) ≤ 1 / δ :=
              div_le_div₀ zero_le_one hρ_abs hδ_pos hsqrt_ge
            exact add_le_add h1 (mul_le_mul_of_nonneg_right h2 (abs_nonneg p.2))
        _ = (|p.1| + |p.2|) / δ := by ring
    have hy_le : |ρ * p.1 + √(1 - ρ ^ 2) * p.2| ≤ |p.1| + |p.2| := by
      calc |ρ * p.1 + √(1 - ρ ^ 2) * p.2|
          ≤ |ρ| * |p.1| + √(1 - ρ ^ 2) * |p.2| := by
              simpa only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] using
                abs_add_le (ρ * p.1) (√(1 - ρ ^ 2) * p.2)
        _ ≤ 1 * |p.1| + 1 * |p.2| := add_le_add
            (mul_le_mul_of_nonneg_right hρ_abs (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hsqrt_le (abs_nonneg _))
        _ = |p.1| + |p.2| := by ring
    have hexp_le : (|p.1| + |p.2|) * Real.exp (A * (|p.1| + |ρ * p.1 + √(1 - ρ ^ 2) * p.2|)) ≤
        Real.exp ((2 * A + 1) * (|p.1| + |p.2|)) := by
      have hlin : |p.1| + |p.2| ≤ Real.exp (|p.1| + |p.2|) := by
        linarith [Real.add_one_le_exp (|p.1| + |p.2|)]
      have harg : A * (|p.1| + |ρ * p.1 + √(1 - ρ ^ 2) * p.2|) ≤ (2 * A) * (|p.1| + |p.2|) := by
        nlinarith [abs_nonneg p.1, abs_nonneg p.2]
      calc (|p.1| + |p.2|) * Real.exp (A * (|p.1| + |ρ * p.1 + √(1 - ρ ^ 2) * p.2|))
          ≤ Real.exp (|p.1| + |p.2|) * Real.exp ((2 * A) * (|p.1| + |p.2|)) :=
            mul_le_mul hlin (Real.exp_le_exp.mpr harg) (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp ((2 * A + 1) * (|p.1| + |p.2|)) := by
            rw [← Real.exp_add]; congr 1; ring
    rw [Real.norm_eq_abs, abs_mul]
    calc |p.1 - (ρ / √(1 - ρ ^ 2)) * p.2| * |F_y p.1 (ρ * p.1 + √(1 - ρ ^ 2) * p.2)|
        ≤ ((|p.1| + |p.2|) / δ) * (C * Real.exp (A * (|p.1| + |ρ * p.1 + √(1 - ρ ^ 2) * p.2|))) :=
          mul_le_mul hfac_le (hgrowth p.1 _).2.1 (abs_nonneg _) (by positivity)
      _ = (C / δ) * ((|p.1| + |p.2|) *
            Real.exp (A * (|p.1| + |ρ * p.1 + √(1 - ρ ^ 2) * p.2|))) := by
          ring
      _ ≤ bound p := mul_le_mul_of_nonneg_left hexp_le (by positivity)
  have h_diff : ∀ᵐ p ∂γ₂, ∀ ρ ∈ Metric.ball R (ε / 2), HasDerivAt (fun r ↦ G r p) (G' ρ p) ρ := by
    refine ae_of_all _ fun p ρ hρ ↦ ?_
    have hρ_oo : ρ ∈ Set.Ioo (-1) 1 := hε_sub (Metric.ball_subset_ball (by linarith) hρ)
    have hpos : 0 < 1 - ρ ^ 2 := by nlinarith [hρ_oo.1, hρ_oo.2]
    have hinner : HasDerivAt (fun r : ℝ ↦ r * p.1 + √(1 - r ^ 2) * p.2)
        (p.1 - (ρ / √(1 - ρ ^ 2)) * p.2) ρ := by
      have hd1 : HasDerivAt (fun r : ℝ ↦ r * p.1) (1 * p.1) ρ := (hasDerivAt_id ρ).mul_const p.1
      have hd_sub : HasDerivAt (fun r : ℝ ↦ 1 - r ^ 2) (0 - 2 * ρ) ρ :=
        ((hasDerivAt_const ρ (1 : ℝ)).sub ((hasDerivAt_id ρ).pow 2)).congr_deriv (by simp)
      have hd_sqrt : HasDerivAt (fun r : ℝ ↦ √(1 - r ^ 2)) ((0 - 2 * ρ) / (2 * √(1 - ρ ^ 2))) ρ :=
        hd_sub.sqrt hpos.ne'
      convert hd1.add (hd_sqrt.mul_const p.2) using 1
      have hsqrt_ne : √(1 - ρ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp [hsqrt_ne]
      ring
    have hcomp := (hFy p.1 (ρ * p.1 + √(1 - ρ ^ 2) * p.2)).comp ρ hinner
    exact hcomp.congr_deriv (mul_comm _ _)
  have hderiv_param := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds R (half_pos hε_pos)) hG_meas hG_int_R hG'_meas h_bound hbound_int
    h_diff).2
  have h1_pos : 0 < 1 - R ^ 2 := by nlinarith [hR.1, hR.2]
  have hsqrt_R : √(1 - R ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1_pos).ne'
  have hrot := orthogonal_rotation_gaussianReal_prod ⟨hR.1.le, hR.2.le⟩
  have hG'_meas_cont : Continuous (G' R) := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ (p.1, R * p.1 + √(1 - R ^ 2) * p.2)) := by fun_prop
    exact (continuous_fst.sub (continuous_const.mul continuous_snd)).mul (hFy_cont.comp hcont)
  have hstep1 : ∫ p : ℝ × ℝ, G' R p ∂γ₂ =
      (√(1 - R ^ 2))⁻¹ *
        ∫ u : ℝ,
          (∫ w : ℝ, w * F_y (R * u + √(1 - R ^ 2) * w) u ∂(ProbabilityTheory.gaussianReal 0 1))
          ∂(ProbabilityTheory.gaussianReal 0 1) := by
    have hmap_eq : ∫ p : ℝ × ℝ, G' R p ∂γ₂ =
        ∫ q : ℝ × ℝ,
          G' R (R * q.1 + √(1 - R ^ 2) * q.2, √(1 - R ^ 2) * q.1 - R * q.2) ∂γ₂ := by
      change ∫ p : ℝ × ℝ, G' R p
        ∂((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)) = _
      conv_lhs => rw [← hrot]
      exact integral_map (by fun_prop) hG'_meas_cont.aestronglyMeasurable
    have hpt : (fun q : ℝ × ℝ ↦
        G' R (R * q.1 + √(1 - R ^ 2) * q.2, √(1 - R ^ 2) * q.1 - R * q.2)) =
        fun q : ℝ × ℝ ↦ (√(1 - R ^ 2))⁻¹ * (q.2 * F_y (R * q.1 + √(1 - R ^ 2) * q.2) q.1) := by
      ext q
      dsimp only [G']
      have harg1 : (R * q.1 + √(1 - R ^ 2) * q.2) -
          (R / √(1 - R ^ 2)) * (√(1 - R ^ 2) * q.1 - R * q.2) = (√(1 - R ^ 2))⁻¹ * q.2 := by
        have hsq : √(1 - R ^ 2) ^ 2 = 1 - R ^ 2 := Real.sq_sqrt h1_pos.le
        field_simp [hsqrt_R]
        ring_nf
        rw [hsq]
        ring
      have harg2 : R * (R * q.1 + √(1 - R ^ 2) * q.2) +
          √(1 - R ^ 2) * (√(1 - R ^ 2) * q.1 - R * q.2) = q.1 := by
        have hsq : √(1 - R ^ 2) ^ 2 = 1 - R ^ 2 := Real.sq_sqrt h1_pos.le
        ring_nf
        rw [hsq]
        ring
      rw [harg1, harg2]
      ring
    have hint_prod : Integrable
        (fun q : ℝ × ℝ ↦ q.2 * F_y (R * q.1 + √(1 - R ^ 2) * q.2) q.1) γ₂ := by
      refine ((integrable_exp_abs_prod_gaussianReal (2 * A + 1)).const_mul C).mono' (by fun_prop)
        (ae_of_all _ fun q ↦ ?_)
      have hy_le : |R * q.1 + √(1 - R ^ 2) * q.2| ≤ |q.1| + |q.2| := by
        have hR_abs : |R| ≤ 1 := abs_le.mpr ⟨hR.1.le, hR.2.le⟩
        have hsqrt_le : √(1 - R ^ 2) ≤ 1 :=
          (Real.sqrt_le_sqrt (by linarith [sq_nonneg R])).trans_eq Real.sqrt_one
        calc |R * q.1 + √(1 - R ^ 2) * q.2|
            ≤ |R| * |q.1| + √(1 - R ^ 2) * |q.2| := by
                simpa only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] using
                  abs_add_le (R * q.1) (√(1 - R ^ 2) * q.2)
          _ ≤ 1 * |q.1| + 1 * |q.2| := add_le_add
              (mul_le_mul_of_nonneg_right hR_abs (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hsqrt_le (abs_nonneg _))
          _ = |q.1| + |q.2| := by ring
      have hq2 : |q.2| ≤ Real.exp (|q.1| + |q.2|) := by
        linarith [abs_nonneg q.1, Real.add_one_le_exp (|q.1| + |q.2|)]
      have harg : A * (|R * q.1 + √(1 - R ^ 2) * q.2| + |q.1|) ≤ (2 * A) * (|q.1| + |q.2|) := by
        nlinarith [abs_nonneg q.1, abs_nonneg q.2]
      rw [Real.norm_eq_abs, abs_mul]
      calc |q.2| * |F_y (R * q.1 + √(1 - R ^ 2) * q.2) q.1|
          ≤ Real.exp (|q.1| + |q.2|) *
              (C * Real.exp (A * (|R * q.1 + √(1 - R ^ 2) * q.2| + |q.1|))) :=
            mul_le_mul hq2 (hgrowth _ q.1).2.1 (abs_nonneg _) (Real.exp_pos _).le
        _ ≤ Real.exp (|q.1| + |q.2|) * (C * Real.exp ((2 * A) * (|q.1| + |q.2|))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) hC) (Real.exp_pos _).le
        _ = C * Real.exp ((2 * A + 1) * (|q.1| + |q.2|)) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
    rw [hmap_eq, hpt, integral_const_mul, integral_prod _ hint_prod]
  have hstep2 : ∀ u : ℝ,
      (∫ w : ℝ, w * F_y (R * u + √(1 - R ^ 2) * w) u ∂(ProbabilityTheory.gaussianReal 0 1)) =
        √(1 - R ^ 2) *
          ∫ w : ℝ, F_xy (R * u + √(1 - R ^ 2) * w) u ∂(ProbabilityTheory.gaussianReal 0 1) := by
    intro u
    let g : ℝ → ℝ := fun w ↦ F_y (R * u + √(1 - R ^ 2) * w) u
    have hg_diff : Differentiable ℝ g := fun w ↦ by
      have hinner : HasDerivAt (fun s : ℝ ↦ R * u + √(1 - R ^ 2) * s) (√(1 - R ^ 2)) w := by
        simpa using ((hasDerivAt_id w).const_mul (√(1 - R ^ 2))).const_add (R * u)
      exact ((hFxy (R * u + √(1 - R ^ 2) * w) u).comp w hinner).differentiableAt
    have hg_deriv : deriv g = fun w ↦ √(1 - R ^ 2) * F_xy (R * u + √(1 - R ^ 2) * w) u := by
      ext w
      have hinner : HasDerivAt (fun s : ℝ ↦ R * u + √(1 - R ^ 2) * s) (√(1 - R ^ 2)) w := by
        simpa using ((hasDerivAt_id w).const_mul (√(1 - R ^ 2))).const_add (R * u)
      exact ((hFxy (R * u + √(1 - R ^ 2) * w) u).comp w hinner).deriv.trans (mul_comm _ _)
    have hwg_int : Integrable (fun w : ℝ ↦ w * g w) (ProbabilityTheory.gaussianReal 0 1) := by
      refine ((integrable_exp_abs_gaussianReal (A + 1)).const_mul
        (C * Real.exp (A * (|R * u| + |u|)))).mono' (by fun_prop) (ae_of_all _ fun w ↦ ?_)
      have hw : |w| ≤ Real.exp |w| := by linarith [Real.add_one_le_exp |w|]
      have harg : A * (|R * u + √(1 - R ^ 2) * w| + |u|) ≤ A * (|R * u| + |u|) + A * |w| := by
        have hsqrt_le : √(1 - R ^ 2) ≤ 1 :=
          (Real.sqrt_le_sqrt (by linarith [sq_nonneg R])).trans_eq Real.sqrt_one
        have htri : |R * u + √(1 - R ^ 2) * w| ≤ |R * u| + |w| := by
          calc |R * u + √(1 - R ^ 2) * w|
              ≤ |R * u| + √(1 - R ^ 2) * |w| := by
                  simpa only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] using
                    abs_add_le (R * u) (√(1 - R ^ 2) * w)
            _ ≤ |R * u| + 1 * |w| := add_le_add_right
                (mul_le_mul_of_nonneg_right hsqrt_le (abs_nonneg _)) _
            _ = |R * u| + |w| := by ring
        nlinarith
      rw [Real.norm_eq_abs, abs_mul]
      calc |w| * |g w|
          ≤ Real.exp |w| * (C * Real.exp (A * (|R * u + √(1 - R ^ 2) * w| + |u|))) :=
            mul_le_mul hw (hgrowth _ u).2.1 (abs_nonneg _) (Real.exp_pos _).le
        _ ≤ Real.exp |w| * (C * Real.exp (A * (|R * u| + |u|) + A * |w|)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) hC) (Real.exp_pos _).le
        _ = C * Real.exp (A * (|R * u| + |u|)) * Real.exp ((A + 1) * |w|) := by
            rw [Real.exp_add (A * (|R * u| + |u|)) (A * |w|),
              show (A + 1) * |w| = A * |w| + |w| by ring, Real.exp_add (A * |w|) |w|]
            ring
    have hdg_int : Integrable (deriv g) (ProbabilityTheory.gaussianReal 0 1) := by
      rw [hg_deriv]
      refine ((integrable_exp_abs_gaussianReal A).const_mul
        (√(1 - R ^ 2) * C * Real.exp (A * (|R * u| + |u|)))).mono' (by fun_prop)
        (ae_of_all _ fun w ↦ ?_)
      have harg : A * (|R * u + √(1 - R ^ 2) * w| + |u|) ≤ A * (|R * u| + |u|) + A * |w| := by
        have hsqrt_le : √(1 - R ^ 2) ≤ 1 :=
          (Real.sqrt_le_sqrt (by linarith [sq_nonneg R])).trans_eq Real.sqrt_one
        have htri : |R * u + √(1 - R ^ 2) * w| ≤ |R * u| + |w| := by
          calc |R * u + √(1 - R ^ 2) * w|
              ≤ |R * u| + √(1 - R ^ 2) * |w| := by
                  simpa only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] using
                    abs_add_le (R * u) (√(1 - R ^ 2) * w)
            _ ≤ |R * u| + 1 * |w| := add_le_add_right
                (mul_le_mul_of_nonneg_right hsqrt_le (abs_nonneg _)) _
            _ = |R * u| + |w| := by ring
        nlinarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      calc √(1 - R ^ 2) * |F_xy (R * u + √(1 - R ^ 2) * w) u|
          ≤ √(1 - R ^ 2) * (C * Real.exp (A * (|R * u + √(1 - R ^ 2) * w| + |u|))) :=
            mul_le_mul_of_nonneg_left (hgrowth _ u).2.2 (Real.sqrt_nonneg _)
        _ ≤ √(1 - R ^ 2) * (C * Real.exp (A * (|R * u| + |u|) + A * |w|)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) hC) (Real.sqrt_nonneg _)
        _ = √(1 - R ^ 2) * C * Real.exp (A * (|R * u| + |u|)) * Real.exp (A * |w|) := by
            rw [Real.exp_add]; ring
    have hibp := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal g hg_diff
      hwg_int hdg_int
    rw [hg_deriv, integral_const_mul] at hibp
    exact hibp
  have hstep3 : ∫ p : ℝ × ℝ, G' R p ∂γ₂ =
      ∫ z : EuclideanSpace ℝ (Fin 2), F_xy (z 0) (z 1) ∂(bivariateNormalLaw R) := by
    have hint_xy_prod : Integrable
        (fun q : ℝ × ℝ ↦ F_xy (R * q.1 + √(1 - R ^ 2) * q.2) q.1) γ₂ := by
      refine ((integrable_exp_abs_prod_gaussianReal (2 * A)).const_mul C).mono' (by fun_prop)
        (ae_of_all _ fun q ↦ ?_)
      have hy_le : |R * q.1 + √(1 - R ^ 2) * q.2| ≤ |q.1| + |q.2| := by
        have hR_abs : |R| ≤ 1 := abs_le.mpr ⟨hR.1.le, hR.2.le⟩
        have hsqrt_le : √(1 - R ^ 2) ≤ 1 :=
          (Real.sqrt_le_sqrt (by linarith [sq_nonneg R])).trans_eq Real.sqrt_one
        calc |R * q.1 + √(1 - R ^ 2) * q.2|
            ≤ |R| * |q.1| + √(1 - R ^ 2) * |q.2| := by
                simpa only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] using
                  abs_add_le (R * q.1) (√(1 - R ^ 2) * q.2)
          _ ≤ 1 * |q.1| + 1 * |q.2| := add_le_add
              (mul_le_mul_of_nonneg_right hR_abs (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hsqrt_le (abs_nonneg _))
          _ = |q.1| + |q.2| := by ring
      have harg : A * (|R * q.1 + √(1 - R ^ 2) * q.2| + |q.1|) ≤ (2 * A) * (|q.1| + |q.2|) := by
        nlinarith [abs_nonneg q.1, abs_nonneg q.2]
      rw [Real.norm_eq_abs]
      exact (hgrowth _ q.1).2.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) hC)
    rw [hstep1]
    simp_rw [hstep2, integral_const_mul, ← mul_assoc, inv_mul_cancel₀ hsqrt_R, one_mul,
      ← integral_prod _ hint_xy_prod]
    have hmap_back :
        ∫ q : ℝ × ℝ, F_xy (R * q.1 + √(1 - R ^ 2) * q.2) q.1 ∂γ₂ =
          ∫ p : ℝ × ℝ, F_xy p.1 (R * p.1 + √(1 - R ^ 2) * p.2) ∂γ₂ := by
      change _ = ∫ p : ℝ × ℝ, F_xy p.1 (R * p.1 + √(1 - R ^ 2) * p.2)
        ∂((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1))
      conv_rhs => rw [← hrot]
      have hcont : Continuous (fun p : ℝ × ℝ ↦ (p.1, R * p.1 + √(1 - R ^ 2) * p.2)) := by fun_prop
      rw [integral_map (f := fun p : ℝ × ℝ ↦ F_xy p.1 (R * p.1 + √(1 - R ^ 2) * p.2))
        (by fun_prop) (hFxy_cont.comp hcont).aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
      have harg2 : R * (R * q.1 + √(1 - R ^ 2) * q.2) +
          √(1 - R ^ 2) * (√(1 - R ^ 2) * q.1 - R * q.2) = q.1 := by
        have hsq : √(1 - R ^ 2) ^ 2 = 1 - R ^ 2 := Real.sq_sqrt h1_pos.le
        ring_nf
        rw [hsq]
        ring
      dsimp only
      rw [harg2]
    rw [hmap_back, bivariateNormalLaw_eq_map_gaussianReal_prod ⟨hR.1.le, hR.2.le⟩,
      integral_map (f := fun z : EuclideanSpace ℝ (Fin 2) ↦ F_xy (z 0) (z 1))
        (measurable_linearMixing R).aemeasurable
        (hFxy_cont.comp continuous_euclidPair).aestronglyMeasurable]
    rfl
  rw [hstep3] at hderiv_param
  exact hderiv_param.congr_of_eventuallyEq h_eq_on

end PricesTheorem

end Papers.arxiv_2304_09242
