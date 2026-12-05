module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Żuławiński, Aleksandra Grzesiek,
   Radosław Zimroz, Agnieszka Wyłomańska, "Identification and validation of periodic
   autoregressive model with additive noise: finite-variance case", arXiv:2308.11265 (v2),
   https://arxiv.org/abs/2308.11265v2, DOI: https://doi.org/10.1016/j.cam.2023.115131. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11265.CharacteristicFunction
public import Papers.arxiv_2308_11265.ResidualMatrix
public import TauCeti.Probability.Distributions.Gaussian.Mixture.Basic
public import TauCeti.Probability.Distributions.Gaussian.Mixture.Multivariate

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Gaussian Mixture Noise and Eight-Component Bivariate Residual Law

This module formalizes finite mixtures of univariate Gaussian distributions (Appendix B), their
centered two-component variance and excess kurtosis formulas, and the resulting eight-component
centered bivariate Gaussian mixture law and density of the residual block
$\mathbf{R}_n = [R_{2n+1}, R_{2n+2}]$ for a $\mathrm{PAR}(1)$ model with period $T = 2$ disturbed
by two-component Gaussian mixture noise (Example 2 and Appendix C).

## Main declarations

- `Papers.arxiv_2308_11265.gaussianMixture1DMeasure`,
  `Papers.arxiv_2308_11265.gaussianMixture1DPDFReal`,
  `Papers.arxiv_2308_11265.gaussianMixture1DPDF`,
  `Papers.arxiv_2308_11265.charFun_gaussianMixture1DMeasure`: finite univariate Gaussian mixture
  law, Lebesgue density, and characteristic function (Appendix B, Eq. (B.1)).
- `Papers.arxiv_2308_11265.twoGaussianMixtureWeights`,
  `Papers.arxiv_2308_11265.gaussianMixture2CenteredMeasure`,
  `Papers.arxiv_2308_11265.gaussianMixture2Variance`,
  `Papers.arxiv_2308_11265.gaussianMixture2ExcessKurtosis`,
  `Papers.arxiv_2308_11265.gaussianMixture2ExcessKurtosis_pos`,
  `Papers.arxiv_2308_11265.gaussianMixture2_sim_params`: centered two-component Gaussian mixture
  variance and excess kurtosis $\mathrm{Kur} = \frac{3(a_1\sigma_1^4 + a_2\sigma_2^4)}
  {(a_1\sigma_1^2 + a_2\sigma_2^2)^2} - 3 > 0$ (Appendix B).
- `Papers.arxiv_2308_11265.example2CovMatrix`,
  `Papers.arxiv_2308_11265.posSemidef_example2CovMatrix`,
  `Papers.arxiv_2308_11265.posDef_example2CovMatrix`,
  `Papers.arxiv_2308_11265.example2MixtureWeights`,
  `Papers.arxiv_2308_11265.example2MixtureMeasure`: eight-component covariance matrices
  $\sigma_\xi^2 \mathbf{I}_2 + \mathbf{A}' \mathrm{diag}(\omega_1, \omega_2, \omega_3) \mathbf{A}$
  and simplex weights $\pi_{ijk}$ (Appendix C, Eqs. (C.1)–(C.5)).
- `Papers.arxiv_2308_11265.IsNoiseCorruptedPAR.charFun_residualVec_example2_eq_paper`,
  `IsNoiseCorruptedPAR.charFun_residualVec_example2_eq_multivariateGaussianMixture`,
  `Papers.arxiv_2308_11265.IsNoiseCorruptedPAR.hasLaw_residualVec_example2Mixture`,
  `Papers.arxiv_2308_11265.IsNoiseCorruptedPAR.hasPDF_residualVec_example2Mixture`,
  `Papers.arxiv_2308_11265.IsNoiseCorruptedPAR.pdf_residualVec_example2Mixture_eq`:
  explicit eight-term characteristic function (Example 2, Eq. (13)), eight-component bivariate
  Gaussian mixture law, and Lebesgue density (Appendix C).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2308.11265v2`):

- Appendix B, Eq. (B.1):
  `gaussianMixture1DMeasure`, `gaussianMixture1DMeasure_one`, `gaussianMixture1DPDFReal`,
  `gaussianMixture1DPDF`, `charFun_gaussianMixture1DMeasure`, `twoGaussianMixtureWeights`,
  `gaussianMixture2CenteredMeasure`, `gaussianMixture2Variance`,
  `gaussianMixture2ExcessKurtosis`, `gaussianMixture2ExcessKurtosis_pos`,
  `gaussianMixture2_sim_params`.
- Section 4, Example 2, Eq. (13) and Appendix C, Eqs. (C.1)–(C.5):
  `example2CovMatrix`, `posSemidef_example2CovMatrix`, `posDef_example2CovMatrix`,
  `example2MixtureWeights`, `example2MixtureMeasure`,
  `IsNoiseCorruptedPAR.charFun_residualVec_example2_eq_paper`,
  `IsNoiseCorruptedPAR.charFun_residualVec_example2_eq_multivariateGaussianMixture`,
  `IsNoiseCorruptedPAR.hasLaw_residualVec_example2Mixture`,
  `IsNoiseCorruptedPAR.hasPDF_residualVec_example2Mixture`,
  `IsNoiseCorruptedPAR.pdf_residualVec_example2Mixture_eq`.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix NNReal ProbabilityTheory

namespace Papers.arxiv_2308_11265

/-! ### Appendix B: Univariate Gaussian mixtures and two-component excess kurtosis -/

section UnivariateGaussianMixture

/-- Finite $m$-component univariate Gaussian mixture measure $\sum_{i=1}^m a_i \mathcal{N}(\mu_i,
\sigma_i^2)$ on `ℝ` (Appendix B of the source). -/
@[expose] noncomputable def gaussianMixture1DMeasure {m : ℕ}
    (w : Convexity.StdSimplex ℝ≥0 (Fin m)) (μ : Fin m → ℝ) (v : Fin m → ℝ≥0) : Measure ℝ :=
  TauCeti.Probability.gaussianMixtureMeasure w μ v

/-- Every finite univariate Gaussian mixture is a probability measure. -/
instance isProbabilityMeasure_gaussianMixture1DMeasure {m : ℕ}
    (w : Convexity.StdSimplex ℝ≥0 (Fin m)) (μ : Fin m → ℝ) (v : Fin m → ℝ≥0) :
    IsProbabilityMeasure (gaussianMixture1DMeasure w μ v) :=
  TauCeti.Probability.isProbabilityMeasure_gaussianMixtureMeasure w μ v

/-- For $m = 1$, a univariate Gaussian mixture reduces to a single Gaussian distribution
(Appendix B of the source). -/
theorem gaussianMixture1DMeasure_one (w : Convexity.StdSimplex ℝ≥0 (Fin 1)) (μ : Fin 1 → ℝ)
    (v : Fin 1 → ℝ≥0) :
    gaussianMixture1DMeasure w μ v = gaussianReal (μ 0) (v 0) := by
  have hμ : μ = fun _ ↦ μ 0 := funext fun i ↦ by rw [Subsingleton.elim i 0]
  have hv : v = fun _ ↦ v 0 := funext fun i ↦ by rw [Subsingleton.elim i 0]
  rw [gaussianMixture1DMeasure, hμ, hv, TauCeti.Probability.gaussianMixtureMeasure_const]

/-- Real-valued probability density function $f(z) = \sum_{i=1}^m a_i f_i(z)$ of an
$m$-component univariate Gaussian mixture (Appendix B, Eq. (B.1) of the source). -/
@[expose] noncomputable def gaussianMixture1DPDFReal {m : ℕ}
    (w : Convexity.StdSimplex ℝ≥0 (Fin m)) (μ : Fin m → ℝ) (v : Fin m → ℝ≥0) (z : ℝ) : ℝ :=
  ∑ i : Fin m, (w.weights i : ℝ) * gaussianPDFReal (μ i) (v i) z

/-- `ℝ≥0∞`-valued probability density function of an $m$-component univariate Gaussian mixture
(Appendix B, Eq. (B.1) of the source). -/
@[expose] noncomputable def gaussianMixture1DPDF {m : ℕ}
    (w : Convexity.StdSimplex ℝ≥0 (Fin m)) (μ : Fin m → ℝ) (v : Fin m → ℝ≥0) (z : ℝ) : ℝ≥0∞ :=
  ∑ i : Fin m, (w.weights i : ℝ≥0∞) * gaussianPDF (μ i) (v i) z

/-- Characteristic function of an $m$-component univariate Gaussian mixture:
$\Phi_Z(t) = \sum_{i=1}^m a_i \exp(\mathrm{i}\mu_i t - \frac{1}{2}\sigma_i^2 t^2)$. -/
theorem charFun_gaussianMixture1DMeasure {m : ℕ} (w : Convexity.StdSimplex ℝ≥0 (Fin m))
    (μ : Fin m → ℝ) (v : Fin m → ℝ≥0) (t : ℝ) :
    charFun (gaussianMixture1DMeasure w μ v) t =
      ∑ i : Fin m,
        (w.weights i : ℂ) * Complex.exp ((μ i : ℂ) * (t : ℂ) * Complex.I -
          (v i : ℂ) * (t : ℂ) ^ 2 / 2) := by
  rw [gaussianMixture1DMeasure, TauCeti.Probability.charFun_gaussianMixtureMeasure]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2
  ring

/-- Standard simplex weights $(a_1, a_2)$ for a two-component mixture with $a_1, a_2 \ge 0$ and
$a_1 + a_2 = 1$. -/
@[expose] noncomputable def twoGaussianMixtureWeights {a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hsum : a₁ + a₂ = 1) : Convexity.StdSimplex ℝ≥0 (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm ![NNReal.mk a₁ ha₁, NNReal.mk a₂ ha₂]
  nonneg _ := zero_le
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    change ![NNReal.mk a₁ ha₁, NNReal.mk a₂ ha₂] 0 + ![NNReal.mk a₁ ha₁, NNReal.mk a₂ ha₂] 1 = 1
    ext
    push_cast
    exact hsum

/-- Centered two-component univariate Gaussian mixture
$a_1 \mathcal{N}(0, \sigma_1^2) + a_2 \mathcal{N}(0, \sigma_2^2)$ (Appendix B of the source). -/
@[expose] noncomputable def gaussianMixture2CenteredMeasure {a₁ a₂ σ₁Sq σ₂Sq : ℝ} (ha₁ : 0 ≤ a₁)
    (ha₂ : 0 ≤ a₂) (hsum : a₁ + a₂ = 1) (hσ₁ : 0 ≤ σ₁Sq) (hσ₂ : 0 ≤ σ₂Sq) : Measure ℝ :=
  gaussianMixture1DMeasure (twoGaussianMixtureWeights ha₁ ha₂ hsum) (fun _ ↦ 0)
    ![NNReal.mk σ₁Sq hσ₁, NNReal.mk σ₂Sq hσ₂]

/-- Characteristic function of the centered two-component Gaussian mixture:
$\Phi_Z(t) = a_1 \exp(-\frac{1}{2}\sigma_1^2 t^2) + a_2 \exp(-\frac{1}{2}\sigma_2^2 t^2)$. -/
theorem charFun_gaussianMixture2Centered {a₁ a₂ σ₁Sq σ₂Sq : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hsum : a₁ + a₂ = 1) (hσ₁ : 0 ≤ σ₁Sq) (hσ₂ : 0 ≤ σ₂Sq) (t : ℝ) :
    charFun (gaussianMixture2CenteredMeasure ha₁ ha₂ hsum hσ₁ hσ₂) t =
      (a₁ : ℂ) * Complex.exp (-(σ₁Sq : ℂ) * (t : ℂ) ^ 2 / 2) +
        (a₂ : ℂ) * Complex.exp (-(σ₂Sq : ℂ) * (t : ℂ) ^ 2 / 2) := by
  rw [gaussianMixture2CenteredMeasure, charFun_gaussianMixture1DMeasure, Fin.sum_univ_two,
    twoGaussianMixtureWeights]
  change ((![NNReal.mk a₁ ha₁, NNReal.mk a₂ ha₂] 0 : ℝ≥0) : ℂ) *
      Complex.exp ((0 : ℂ) * (t : ℂ) * Complex.I -
        ((![NNReal.mk σ₁Sq hσ₁, NNReal.mk σ₂Sq hσ₂] 0 : ℝ≥0) : ℂ) * (t : ℂ) ^ 2 / 2) +
    ((![NNReal.mk a₁ ha₁, NNReal.mk a₂ ha₂] 1 : ℝ≥0) : ℂ) *
      Complex.exp ((0 : ℂ) * (t : ℂ) * Complex.I -
        ((![NNReal.mk σ₁Sq hσ₁, NNReal.mk σ₂Sq hσ₂] 1 : ℝ≥0) : ℂ) * (t : ℂ) ^ 2 / 2) = _
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, NNReal.coe_mk, zero_mul, zero_sub]
  ring

/-- Variance $a_1 \sigma_1^2 + a_2 \sigma_2^2$ of a centered two-component Gaussian mixture
$a_1 \mathcal{N}(0, \sigma_1^2) + a_2 \mathcal{N}(0, \sigma_2^2)$. -/
@[expose] def gaussianMixture2Variance (a₁ a₂ σ₁Sq σ₂Sq : ℝ) : ℝ :=
  a₁ * σ₁Sq + a₂ * σ₂Sq

/-- Fourth central moment $3(a_1 \sigma_1^4 + a_2 \sigma_2^4)$ of a centered two-component
Gaussian mixture $a_1 \mathcal{N}(0, \sigma_1^2) + a_2 \mathcal{N}(0, \sigma_2^2)$. -/
@[expose] def gaussianMixture2FourthMoment (a₁ a₂ σ₁Sq σ₂Sq : ℝ) : ℝ :=
  3 * (a₁ * σ₁Sq ^ 2 + a₂ * σ₂Sq ^ 2)

/-- Excess kurtosis $\mathrm{Kur} = \frac{3(a_1\sigma_1^4 + a_2\sigma_2^4)}
{(a_1\sigma_1^2 + a_2\sigma_2^2)^2} - 3$ of a centered two-component Gaussian mixture
(Appendix B of the source). -/
@[expose] noncomputable def gaussianMixture2ExcessKurtosis (a₁ a₂ σ₁Sq σ₂Sq : ℝ) : ℝ :=
  3 * (a₁ * σ₁Sq ^ 2 + a₂ * σ₂Sq ^ 2) / (a₁ * σ₁Sq + a₂ * σ₂Sq) ^ 2 - 3

/-- Algebraic identity expressing the excess kurtosis of a centered two-component Gaussian mixture
with $a_1 + a_2 = 1$ in terms of the squared variance gap $(\sigma_1^2 - \sigma_2^2)^2$:
$\mathrm{Kur} = \frac{3 a_1 a_2 (\sigma_1^2 - \sigma_2^2)^2}{(a_1\sigma_1^2 + a_2\sigma_2^2)^2}$. -/
theorem gaussianMixture2ExcessKurtosis_eq_sq_diff {a₁ a₂ σ₁Sq σ₂Sq : ℝ} (hsum : a₁ + a₂ = 1)
    (hv : a₁ * σ₁Sq + a₂ * σ₂Sq ≠ 0) :
    gaussianMixture2ExcessKurtosis a₁ a₂ σ₁Sq σ₂Sq =
      3 * a₁ * a₂ * (σ₁Sq - σ₂Sq) ^ 2 / (a₁ * σ₁Sq + a₂ * σ₂Sq) ^ 2 := by
  rw [gaussianMixture2ExcessKurtosis]
  have hv2 : (a₁ * σ₁Sq + a₂ * σ₂Sq) ^ 2 ≠ 0 := pow_ne_zero 2 hv
  field_simp [hv2]
  linear_combination -(a₁ * σ₁Sq ^ 2 + a₂ * σ₂Sq ^ 2) * hsum

/-- Any non-degenerate centered two-component Gaussian mixture ($a_1, a_2 > 0$, $a_1 + a_2 = 1$,
$\sigma_1^2, \sigma_2^2 \ge 0$, $\sigma_1^2 \neq \sigma_2^2$) has strictly positive excess kurtosis
(leptokurtic heavy-tailed noise, Section 5.1 and Appendix B of the source). -/
theorem gaussianMixture2ExcessKurtosis_pos {a₁ a₂ σ₁Sq σ₂Sq : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hsum : a₁ + a₂ = 1) (hσ₁ : 0 ≤ σ₁Sq) (hσ₂ : 0 ≤ σ₂Sq) (hne : σ₁Sq ≠ σ₂Sq) :
    0 < gaussianMixture2ExcessKurtosis a₁ a₂ σ₁Sq σ₂Sq := by
  have hv_pos : 0 < a₁ * σ₁Sq + a₂ * σ₂Sq := by
    by_cases h1 : σ₁Sq = 0
    · have h2 : 0 < σ₂Sq := lt_of_le_of_ne hσ₂ (h1 ▸ hne)
      rw [h1, mul_zero, zero_add]
      exact mul_pos ha₂ h2
    · have h1_pos : 0 < σ₁Sq := lt_of_le_of_ne hσ₁ (Ne.symm h1)
      exact add_pos_of_pos_of_nonneg (mul_pos ha₁ h1_pos) (mul_nonneg ha₂.le hσ₂)
  rw [gaussianMixture2ExcessKurtosis_eq_sq_diff hsum hv_pos.ne']
  have hgap : 0 < (σ₁Sq - σ₂Sq) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) ha₁) ha₂) hgap) (sq_pos_of_pos hv_pos)

/-- Exact variance and excess kurtosis for the simulation mixture parameters
$a_1 = a_2 = 1/2$, $\sigma_1^2 = 1/2$, $\sigma_2^2 = 3/2$ used in Section 5.1 of the source:
$\mathrm{Var} = 1$ and $\mathrm{Kur} = 3/4 > 0$. -/
theorem gaussianMixture2_sim_params :
    gaussianMixture2Variance (1 / 2) (1 / 2) (1 / 2) (3 / 2) = 1 ∧
      gaussianMixture2ExcessKurtosis (1 / 2) (1 / 2) (1 / 2) (3 / 2) = 3 / 4 ∧
      0 < gaussianMixture2ExcessKurtosis (1 / 2) (1 / 2) (1 / 2) (3 / 2) := by
  unfold gaussianMixture2Variance gaussianMixture2ExcessKurtosis
  norm_num

end UnivariateGaussianMixture

/-! ### Example 2 and Appendix C: Eight-component bivariate Gaussian mixture for $T = 2, p = 1$ -/

section Example2AndAppendixC

/-- Component covariance matrix $\sigma_\xi^2 \mathbf{I}_2 + \mathbf{A}'
\mathrm{diag}(\omega_{s_0}, \omega_{s_1}, \omega_{s_2}) \mathbf{A}$ indexed by
$s \in \mathrm{Fin}\, 3 \to \mathrm{Fin}\, 2$ for Example 2 and Appendix C (Eqs. (C.4)–(C.5) of
the source). -/
@[expose] noncomputable def example2CovMatrix (φ : ℕ → ℤ → ℝ) (σξSq σ₁Sq σ₂Sq : ℝ)
    (s : Fin 3 → Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  σξSq • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
    (residualMatrix 1 2 φ).transpose *
      Matrix.diagonal (fun k : Fin 3 ↦ if s k = 0 then σ₁Sq else σ₂Sq) *
      residualMatrix 1 2 φ

private lemma example2CovMatrix_quadratic (φ : ℕ → ℤ → ℝ) (σξSq σ₁Sq σ₂Sq : ℝ)
    (s : Fin 3 → Fin 2) (x : Fin 2 → ℝ) :
    star x ⬝ᵥ (example2CovMatrix φ σξSq σ₁Sq σ₂Sq s *ᵥ x) =
      σξSq * (x 0 ^ 2 + x 1 ^ 2) +
        ∑ k : Fin 3,
          (if s k = 0 then σ₁Sq else σ₂Sq) * ((residualMatrix 1 2 φ *ᵥ x) k) ^ 2 := by
  let A := residualMatrix 1 2 φ
  let d : Fin 3 → ℝ := fun k ↦ if s k = 0 then σ₁Sq else σ₂Sq
  change x ⬝ᵥ ((σξSq • (1 : Matrix (Fin 2) (Fin 2) ℝ) + A.transpose * Matrix.diagonal d * A) *ᵥ x) =
    σξSq * (x 0 ^ 2 + x 1 ^ 2) + ∑ k : Fin 3, d k * ((A *ᵥ x) k) ^ 2
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
    Matrix.one_mulVec, smul_eq_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct, dotProduct,
    Fin.sum_univ_two]
  simp only [Matrix.mulVec_diagonal, sq]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ mul_left_comm _ _ _

private lemma example2CovMatrix_eq_conjTranspose_mul_self (φ : ℕ → ℤ → ℝ) {σξSq σ₁Sq σ₂Sq : ℝ}
    (hσ₁ : 0 ≤ σ₁Sq) (hσ₂ : 0 ≤ σ₂Sq) (s : Fin 3 → Fin 2) :
    example2CovMatrix φ σξSq σ₁Sq σ₂Sq s =
      σξSq • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (Matrix.diagonal (fun k : Fin 3 ↦ Real.sqrt (if s k = 0 then σ₁Sq else σ₂Sq)) *
          residualMatrix 1 2 φ)ᴴ *
          (Matrix.diagonal (fun k : Fin 3 ↦ Real.sqrt (if s k = 0 then σ₁Sq else σ₂Sq)) *
            residualMatrix 1 2 φ) := by
  let r : Fin 3 → ℝ := fun k ↦ Real.sqrt (if s k = 0 then σ₁Sq else σ₂Sq)
  have hdiag :
      Matrix.diagonal (fun k : Fin 3 ↦ if s k = 0 then σ₁Sq else σ₂Sq) =
        (Matrix.diagonal r)ᴴ * Matrix.diagonal r := by
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]
    by_cases hij : i = j
    · subst hij
      have hd : 0 ≤ (if s i = 0 then σ₁Sq else σ₂Sq) := by split_ifs <;> assumption
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, r, Real.mul_self_sqrt hd]
      · intro k _ hki
        simp [hki]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    · simp only [hij, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hki : k = i
      · subst hki; simp [hij]
      · simp [hki]
  dsimp only [r] at hdiag
  rw [example2CovMatrix, hdiag, Matrix.conjTranspose_mul]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]

/-- Each of the eight component covariance matrices in Appendix C (Eq. (C.5)) of the source is
positive semidefinite whenever $\sigma_\xi^2, \sigma_1^2, \sigma_2^2 \ge 0$. -/
theorem posSemidef_example2CovMatrix (φ : ℕ → ℤ → ℝ) {σξSq σ₁Sq σ₂Sq : ℝ} (hσξ : 0 ≤ σξSq)
    (hσ₁ : 0 ≤ σ₁Sq) (hσ₂ : 0 ≤ σ₂Sq) (s : Fin 3 → Fin 2) :
    (example2CovMatrix φ σξSq σ₁Sq σ₂Sq s).PosSemidef := by
  rw [example2CovMatrix_eq_conjTranspose_mul_self φ hσ₁ hσ₂ s]
  exact (Matrix.PosSemidef.one.smul hσξ).add (Matrix.posSemidef_conjTranspose_mul_self _)

/-- Each of the eight component covariance matrices in Appendix C (Eq. (C.5)) of the source is
positive definite whenever $\sigma_\xi^2 > 0$ and $\sigma_1^2, \sigma_2^2 \ge 0$. -/
theorem posDef_example2CovMatrix (φ : ℕ → ℤ → ℝ) {σξSq σ₁Sq σ₂Sq : ℝ} (hσξ : 0 < σξSq)
    (hσ₁ : 0 ≤ σ₁Sq) (hσ₂ : 0 ≤ σ₂Sq) (s : Fin 3 → Fin 2) :
    (example2CovMatrix φ σξSq σ₁Sq σ₂Sq s).PosDef := by
  rw [example2CovMatrix_eq_conjTranspose_mul_self φ hσ₁ hσ₂ s]
  exact (Matrix.PosDef.one.smul hσξ).add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self _)

/-- Eight-component simplex mixing weights $\pi_s = \prod_{k=0}^2 a_{s_k}$ for
$s \in \mathrm{Fin}\, 3 \to \mathrm{Fin}\, 2$ (Appendix C of the source). -/
@[expose] noncomputable def example2MixtureWeights {a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hsum : a₁ + a₂ = 1) : Convexity.StdSimplex ℝ≥0 (Fin 3 → Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm fun s : Fin 3 → Fin 2 ↦
    ∏ k : Fin 3, if s k = 0 then NNReal.mk a₁ ha₁ else NNReal.mk a₂ ha₂
  nonneg _ := zero_le
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    change ∑ s : Fin 3 → Fin 2,
      (∏ k : Fin 3, if s k = 0 then NNReal.mk a₁ ha₁ else NNReal.mk a₂ ha₂) = 1
    have hps := Fintype.prod_sum (fun (_ : Fin 3) (j : Fin 2) ↦
      if j = 0 then NNReal.mk a₁ ha₁ else NNReal.mk a₂ ha₂)
    rw [← hps]
    refine Finset.prod_eq_one fun k _ ↦ ?_
    rw [Fin.sum_univ_two]
    ext
    push_cast
    exact hsum

/-- Eight-component centered bivariate Gaussian mixture measure
$\sum_{s \in \{0,1\}^3} \pi_s \mathcal{N}_2(\mathbf{0}, \mathbf{\Gamma}_s)$ on
`EuclideanSpace ℝ (Fin 2)` (Example 2 and Appendix C of the source). -/
@[expose] noncomputable def example2MixtureMeasure (φ : ℕ → ℤ → ℝ) {a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁)
    (ha₂ : 0 ≤ a₂) (hsum : a₁ + a₂ = 1) (σξSq σ₁Sq σ₂Sq : ℝ) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  TauCeti.Probability.multivariateGaussianMixtureMeasure (example2MixtureWeights ha₁ ha₂ hsum)
    (fun _ ↦ 0) (example2CovMatrix φ σξSq σ₁Sq σ₂Sq)

/-- `example2MixtureMeasure` is a probability measure. -/
instance isProbabilityMeasure_example2MixtureMeasure (φ : ℕ → ℤ → ℝ) {a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁)
    (ha₂ : 0 ≤ a₂) (hsum : a₁ + a₂ = 1) (σξSq σ₁Sq σ₂Sq : ℝ) :
    IsProbabilityMeasure (example2MixtureMeasure φ ha₁ ha₂ hsum σξSq σ₁Sq σ₂Sq) :=
  TauCeti.Probability.isProbabilityMeasure_multivariateGaussianMixtureMeasure _ _ _

private lemma residualMatrix_1_2_mulVec_gm (φ : ℕ → ℤ → ℝ) (t : EuclideanSpace ℝ (Fin 2)) :
    ((residualMatrix 1 2 φ) *ᵥ t) 0 = t 1 ∧
      ((residualMatrix 1 2 φ) *ᵥ t) 1 = t 0 - φ 1 2 * t 1 ∧
      ((residualMatrix 1 2 φ) *ᵥ t) 2 = -φ 1 1 * t 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, residualMatrix_apply]
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, residualMatrix_apply,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, zero_add, Nat.one_mod, Nat.cast_one]
    norm_num
    have h12 : extCoeff 1 φ 1 2 = φ 1 2 := extCoeff_natCast 1 φ le_rfl le_rfl 2
    rw [h12]
    ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, residualMatrix_apply,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, Nat.one_mod, Nat.cast_one]
    norm_num
    have h11 : extCoeff 1 φ 1 1 = φ 1 1 := extCoeff_natCast 1 φ le_rfl le_rfl 1
    rw [h11]
    exact Or.inl rfl

private def fin2TripleEquiv : Fin 2 × Fin 2 × Fin 2 ≃ (Fin 3 → Fin 2) where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun s := (s 0, s 1, s 2)
  left_inv p := by rcases p with ⟨a, b, c⟩; rfl
  right_inv s := by ext i; fin_cases i <;> rfl

private lemma sum_fin3_fin2 {M : Type*} [AddCommMonoid M] (f : (Fin 3 → Fin 2) → M) :
    (∑ s : Fin 3 → Fin 2, f s) =
      f ![0, 0, 0] + f ![1, 0, 0] + f ![0, 1, 0] + f ![1, 1, 0] +
        f ![0, 0, 1] + f ![1, 0, 1] + f ![0, 1, 1] + f ![1, 1, 1] := by
  rw [← fin2TripleEquiv.sum_comp]
  simp only [fin2TripleEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type, Fin.sum_univ_two]
  abel

private noncomputable def example2Term (φ : ℕ → ℤ → ℝ) (σξSq ω₁ ω₂ ω₃ : ℝ)
    (t : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Complex.exp (-(1 / 2 : ℂ) *
    ((t 0 : ℂ) ^ 2 * ((σξSq : ℂ) + (φ 1 1 : ℂ) ^ 2 * (ω₃ : ℂ) + (ω₂ : ℂ)) -
      2 * (t 0 : ℂ) * (t 1 : ℂ) * (φ 1 2 : ℂ) * (ω₂ : ℂ) +
      (t 1 : ℂ) ^ 2 * ((σξSq : ℂ) + (φ 1 2 : ℂ) ^ 2 * (ω₂ : ℂ) + (ω₁ : ℂ))))

/-- Eight-state mixture sum representation of the Example 2 ($T = 2, p = 1$) residual
characteristic function over $s \in \mathrm{Fin}\, 3 \to \mathrm{Fin}\, 2$. -/
theorem IsNoiseCorruptedPAR.charFun_residualVec_example2_eq_mixture_sum {φ : ℕ → ℤ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq a₁ a₂ σ₁Sq σ₂Sq : ℝ}
    {P : Measure Ω} (h : IsNoiseCorruptedPAR 1 2 φ Y X ξ Z σξSq σZSq P)
    (hσξ : 0 ≤ σξSq) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hsum : a₁ + a₂ = 1)
    (hσ₁ : 0 ≤ σ₁Sq) (hσ₂ : 0 ≤ σ₂Sq)
    (hξ_law : HasLaw (ξ 0) (gaussianReal 0 (NNReal.mk σξSq hσξ)) P)
    (hZ_law : HasLaw (Z 0) (gaussianMixture2CenteredMeasure ha₁ ha₂ hsum hσ₁ hσ₂) P)
    (n : ℤ) (t : EuclideanSpace ℝ (Fin 2)) :
    charFun (P.map (residualVec 2 (residual 1 φ Y) n)) t =
      ∑ s : Fin 3 → Fin 2,
        ((∏ k : Fin 3, if s k = 0 then (a₁ : ℂ) else (a₂ : ℂ)) *
          Complex.exp (-Complex.ofReal (t ⬝ᵥ (example2CovMatrix φ σξSq σ₁Sq σ₂Sq s *ᵥ t)) / 2)) :=
    by
  rw [h.charFun_residualVec_eq_matrix_prod n t, hξ_law.map_eq, hZ_law.map_eq, Fin.prod_univ_two]
  simp_rw [charFun_gaussianReal, charFun_gaussianMixture2Centered]
  simp only [NNReal.coe_mk, Complex.ofReal_zero]
  have hps := Fintype.prod_sum (fun (k : Fin 3) (j : Fin 2) ↦
    if j = 0 then
      (a₁ : ℂ) * Complex.exp (-(σ₁Sq : ℂ) * (((residualMatrix 1 2 φ) *ᵥ t) k : ℂ) ^ 2 / 2)
    else
      (a₂ : ℂ) * Complex.exp (-(σ₂Sq : ℂ) * (((residualMatrix 1 2 φ) *ᵥ t) k : ℂ) ^ 2 / 2))
  simp only [Fin.sum_univ_two, ↓reduceIte, one_ne_zero] at hps
  rw [hps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hprod_split :
      (∏ k : Fin 3,
          (if s k = 0 then
            (a₁ : ℂ) * Complex.exp (-(σ₁Sq : ℂ) * (((residualMatrix 1 2 φ) *ᵥ t) k : ℂ) ^ 2 / 2)
          else
            (a₂ : ℂ) * Complex.exp (-(σ₂Sq : ℂ) * (((residualMatrix 1 2 φ) *ᵥ t) k : ℂ) ^ 2 / 2))) =
        (∏ k : Fin 3, if s k = 0 then (a₁ : ℂ) else (a₂ : ℂ)) *
          ∏ k : Fin 3,
            Complex.exp (-((if s k = 0 then σ₁Sq else σ₂Sq : ℝ) : ℂ) *
              (((residualMatrix 1 2 φ) *ᵥ t) k : ℂ) ^ 2 / 2) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    split_ifs <;> rfl
  rw [hprod_split, mul_left_comm]
  congr 1
  rw [← Complex.exp_sum, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hquad :
      (t ⬝ᵥ (example2CovMatrix φ σξSq σ₁Sq σ₂Sq s *ᵥ t)) =
        σξSq * (t 0 ^ 2 + t 1 ^ 2) +
          ∑ k : Fin 3,
            (if s k = 0 then σ₁Sq else σ₂Sq) * ((residualMatrix 1 2 φ *ᵥ t) k) ^ 2 := by
    simpa [star_trivial] using example2CovMatrix_quadratic φ σξSq σ₁Sq σ₂Sq s t
  push_cast [hquad]
  simp only [div_eq_mul_inv, Finset.sum_neg_distrib, neg_mul]
  ring
  rw [Finset.sum_mul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun x _ ↦ by ring

/-- Exact eight-term characteristic function of $\mathbf{R}_n = [R_{2n+1}, R_{2n+2}]$ for
$T = 2, p = 1$ with Gaussian innovations and two-component centered Gaussian mixture noise
(Example 2, Eq. (13) of the source). -/
theorem IsNoiseCorruptedPAR.charFun_residualVec_example2_eq_paper {φ : ℕ → ℤ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq a₁ a₂ σ₁Sq σ₂Sq : ℝ}
    {P : Measure Ω} (h : IsNoiseCorruptedPAR 1 2 φ Y X ξ Z σξSq σZSq P)
    (hσξ : 0 ≤ σξSq) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hsum : a₁ + a₂ = 1)
    (hσ₁ : 0 ≤ σ₁Sq) (hσ₂ : 0 ≤ σ₂Sq)
    (hξ_law : HasLaw (ξ 0) (gaussianReal 0 (NNReal.mk σξSq hσξ)) P)
    (hZ_law : HasLaw (Z 0) (gaussianMixture2CenteredMeasure ha₁ ha₂ hsum hσ₁ hσ₂) P)
    (n : ℤ) (t : EuclideanSpace ℝ (Fin 2)) :
    charFun (P.map (residualVec 2 (residual 1 φ Y) n)) t =
      (a₁ : ℂ) ^ 3 *
          Complex.exp (-(1 / 2 : ℂ) *
            ((t 0 : ℂ) ^ 2 * ((σξSq : ℂ) + (φ 1 1 : ℂ) ^ 2 * (σ₁Sq : ℂ) + (σ₁Sq : ℂ)) -
              2 * (t 0 : ℂ) * (t 1 : ℂ) * (φ 1 2 : ℂ) * (σ₁Sq : ℂ) +
              (t 1 : ℂ) ^ 2 * ((σξSq : ℂ) + (φ 1 2 : ℂ) ^ 2 * (σ₁Sq : ℂ) + (σ₁Sq : ℂ)))) +
        (a₁ : ℂ) ^ 2 * (a₂ : ℂ) *
          Complex.exp (-(1 / 2 : ℂ) *
            ((t 0 : ℂ) ^ 2 * ((σξSq : ℂ) + (φ 1 1 : ℂ) ^ 2 * (σ₁Sq : ℂ) + (σ₁Sq : ℂ)) -
              2 * (t 0 : ℂ) * (t 1 : ℂ) * (φ 1 2 : ℂ) * (σ₁Sq : ℂ) +
              (t 1 : ℂ) ^ 2 * ((σξSq : ℂ) + (φ 1 2 : ℂ) ^ 2 * (σ₁Sq : ℂ) + (σ₂Sq : ℂ)))) +
        (a₁ : ℂ) ^ 2 * (a₂ : ℂ) *
          Complex.exp (-(1 / 2 : ℂ) *
            ((t 0 : ℂ) ^ 2 * ((σξSq : ℂ) + (φ 1 1 : ℂ) ^ 2 * (σ₁Sq : ℂ) + (σ₂Sq : ℂ)) -
              2 * (t 0 : ℂ) * (t 1 : ℂ) * (φ 1 2 : ℂ) * (σ₂Sq : ℂ) +
              (t 1 : ℂ) ^ 2 * ((σξSq : ℂ) + (φ 1 2 : ℂ) ^ 2 * (σ₂Sq : ℂ) + (σ₁Sq : ℂ)))) +
        (a₁ : ℂ) * (a₂ : ℂ) ^ 2 *
          Complex.exp (-(1 / 2 : ℂ) *
            ((t 0 : ℂ) ^ 2 * ((σξSq : ℂ) + (φ 1 1 : ℂ) ^ 2 * (σ₁Sq : ℂ) + (σ₂Sq : ℂ)) -
              2 * (t 0 : ℂ) * (t 1 : ℂ) * (φ 1 2 : ℂ) * (σ₂Sq : ℂ) +
              (t 1 : ℂ) ^ 2 * ((σξSq : ℂ) + (φ 1 2 : ℂ) ^ 2 * (σ₂Sq : ℂ) + (σ₂Sq : ℂ)))) +
        (a₁ : ℂ) ^ 2 * (a₂ : ℂ) *
          Complex.exp (-(1 / 2 : ℂ) *
            ((t 0 : ℂ) ^ 2 * ((σξSq : ℂ) + (φ 1 1 : ℂ) ^ 2 * (σ₂Sq : ℂ) + (σ₁Sq : ℂ)) -
              2 * (t 0 : ℂ) * (t 1 : ℂ) * (φ 1 2 : ℂ) * (σ₁Sq : ℂ) +
              (t 1 : ℂ) ^ 2 * ((σξSq : ℂ) + (φ 1 2 : ℂ) ^ 2 * (σ₁Sq : ℂ) + (σ₁Sq : ℂ)))) +
        (a₁ : ℂ) * (a₂ : ℂ) ^ 2 *
          Complex.exp (-(1 / 2 : ℂ) *
            ((t 0 : ℂ) ^ 2 * ((σξSq : ℂ) + (φ 1 1 : ℂ) ^ 2 * (σ₂Sq : ℂ) + (σ₁Sq : ℂ)) -
              2 * (t 0 : ℂ) * (t 1 : ℂ) * (φ 1 2 : ℂ) * (σ₁Sq : ℂ) +
              (t 1 : ℂ) ^ 2 * ((σξSq : ℂ) + (φ 1 2 : ℂ) ^ 2 * (σ₁Sq : ℂ) + (σ₂Sq : ℂ)))) +
        (a₁ : ℂ) * (a₂ : ℂ) ^ 2 *
          Complex.exp (-(1 / 2 : ℂ) *
            ((t 0 : ℂ) ^ 2 * ((σξSq : ℂ) + (φ 1 1 : ℂ) ^ 2 * (σ₂Sq : ℂ) + (σ₂Sq : ℂ)) -
              2 * (t 0 : ℂ) * (t 1 : ℂ) * (φ 1 2 : ℂ) * (σ₂Sq : ℂ) +
              (t 1 : ℂ) ^ 2 * ((σξSq : ℂ) + (φ 1 2 : ℂ) ^ 2 * (σ₂Sq : ℂ) + (σ₁Sq : ℂ)))) +
        (a₂ : ℂ) ^ 3 *
          Complex.exp (-(1 / 2 : ℂ) *
            ((t 0 : ℂ) ^ 2 * ((σξSq : ℂ) + (φ 1 1 : ℂ) ^ 2 * (σ₂Sq : ℂ) + (σ₂Sq : ℂ)) -
              2 * (t 0 : ℂ) * (t 1 : ℂ) * (φ 1 2 : ℂ) * (σ₂Sq : ℂ) +
              (t 1 : ℂ) ^ 2 * ((σξSq : ℂ) + (φ 1 2 : ℂ) ^ 2 * (σ₂Sq : ℂ) + (σ₂Sq : ℂ)))) := by
  rw [IsNoiseCorruptedPAR.charFun_residualVec_example2_eq_mixture_sum h
      hσξ ha₁ ha₂ hsum hσ₁ hσ₂ hξ_law hZ_law n t,
    sum_fin3_fin2]
  obtain ⟨hu0, hu1, hu2⟩ := residualMatrix_1_2_mulVec_gm φ t
  have hquad_eval : ∀ (b₀ b₁ b₂ : Fin 2),
      Complex.exp
          (-Complex.ofReal (t ⬝ᵥ (example2CovMatrix φ σξSq σ₁Sq σ₂Sq ![b₀, b₁, b₂] *ᵥ t)) / 2) =
        example2Term φ σξSq (if b₀ = 0 then σ₁Sq else σ₂Sq) (if b₁ = 0 then σ₁Sq else σ₂Sq)
          (if b₂ = 0 then σ₁Sq else σ₂Sq) t := by
    intro b₀ b₁ b₂
    have hq :
        (t ⬝ᵥ (example2CovMatrix φ σξSq σ₁Sq σ₂Sq ![b₀, b₁, b₂] *ᵥ t)) =
          σξSq * (t 0 ^ 2 + t 1 ^ 2) +
            ((if b₀ = 0 then σ₁Sq else σ₂Sq) * t 1 ^ 2 +
              (if b₁ = 0 then σ₁Sq else σ₂Sq) * (t 0 - φ 1 2 * t 1) ^ 2 +
              (if b₂ = 0 then σ₁Sq else σ₂Sq) * (-φ 1 1 * t 0) ^ 2) := by
      have h0 := example2CovMatrix_quadratic φ σξSq σ₁Sq σ₂Sq ![b₀, b₁, b₂] t
      simp only [star_trivial, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        hu0, hu1, hu2] at h0
      exact h0
    rw [example2Term]
    congr 1
    push_cast [hq]
    ring
  have hv2 : ∀ (x y z : Fin 2), ![x, y, z] 2 = z := fun _ _ _ ↦ rfl
  simp only [Fin.prod_univ_three, hquad_eval, example2Term, Matrix.cons_val_zero,
    Matrix.cons_val_one, hv2, ↓reduceIte, one_ne_zero]
  ring

/-- Equality between the Example 2 ($T = 2, p = 1$) residual characteristic function and the
characteristic function of the eight-component centered bivariate Gaussian mixture
`example2MixtureMeasure` (Example 2 and Appendix C of the source). -/
theorem IsNoiseCorruptedPAR.charFun_residualVec_example2_eq_multivariateGaussianMixture
    {φ : ℕ → ℤ → ℝ} {Ω : Type*} [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ}
    {σξSq σZSq a₁ a₂ σ₁Sq σ₂Sq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR 1 2 φ Y X ξ Z σξSq σZSq P)
    (hσξ : 0 ≤ σξSq) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hsum : a₁ + a₂ = 1)
    (hσ₁ : 0 ≤ σ₁Sq) (hσ₂ : 0 ≤ σ₂Sq)
    (hξ_law : HasLaw (ξ 0) (gaussianReal 0 (NNReal.mk σξSq hσξ)) P)
    (hZ_law : HasLaw (Z 0) (gaussianMixture2CenteredMeasure ha₁ ha₂ hsum hσ₁ hσ₂) P)
    (n : ℤ) (t : EuclideanSpace ℝ (Fin 2)) :
    charFun (P.map (residualVec 2 (residual 1 φ Y) n)) t =
      charFun (example2MixtureMeasure φ ha₁ ha₂ hsum σξSq σ₁Sq σ₂Sq) t := by
  rw [IsNoiseCorruptedPAR.charFun_residualVec_example2_eq_mixture_sum h
      hσξ ha₁ ha₂ hsum hσ₁ hσ₂ hξ_law hZ_law n t,
    example2MixtureMeasure,
    TauCeti.Probability.charFun_multivariateGaussianMixtureMeasure
      (fun s _ ↦ posSemidef_example2CovMatrix φ hσξ hσ₁ hσ₂ s) t]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hw :
      ((example2MixtureWeights ha₁ ha₂ hsum).weights s : ℂ) =
        ∏ k : Fin 3, if s k = 0 then (a₁ : ℂ) else (a₂ : ℂ) := by
    change ((∏ k : Fin 3, if s k = 0 then NNReal.mk a₁ ha₁ else NNReal.mk a₂ ha₂ : ℝ≥0) : ℂ) = _
    push_cast
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    split_ifs <;> rfl
  rw [hw]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, neg_div]

/-- When innovations $\{\xi_t\}$ are i.i.d. centered Gaussian and additive noise $\{Z_t\}$ is a
centered two-component Gaussian mixture, the bivariate residual block $\mathbf{R}_n = [R_{2n+1},
R_{2n+2}]$ for $T = 2, p = 1$ has the eight-component centered bivariate Gaussian mixture law
`example2MixtureMeasure` (Example 2 and Appendix C of the source). -/
theorem IsNoiseCorruptedPAR.hasLaw_residualVec_example2Mixture {φ : ℕ → ℤ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq a₁ a₂ σ₁Sq σ₂Sq : ℝ}
    {P : Measure Ω} (h : IsNoiseCorruptedPAR 1 2 φ Y X ξ Z σξSq σZSq P)
    (hσξ : 0 ≤ σξSq) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hsum : a₁ + a₂ = 1)
    (hσ₁ : 0 ≤ σ₁Sq) (hσ₂ : 0 ≤ σ₂Sq)
    (hξ_law : HasLaw (ξ 0) (gaussianReal 0 (NNReal.mk σξSq hσξ)) P)
    (hZ_law : HasLaw (Z 0) (gaussianMixture2CenteredMeasure ha₁ ha₂ hsum hσ₁ hσ₂) P)
    (n : ℤ) :
    HasLaw (residualVec 2 (residual 1 φ Y) n)
      (example2MixtureMeasure φ ha₁ ha₂ hsum σξSq σ₁Sq σ₂Sq) P := by
  have _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hae : AEMeasurable (residualVec 2 (residual 1 φ Y) n) P :=
    IsNoiseCorruptedPAR.aemeasurable_residualVec h n
  have _ : IsProbabilityMeasure (P.map (residualVec 2 (residual 1 φ Y) n)) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hae MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  refine ⟨hae, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
  exact IsNoiseCorruptedPAR.charFun_residualVec_example2_eq_multivariateGaussianMixture h
    hσξ ha₁ ha₂ hsum hσ₁ hσ₂ hξ_law hZ_law n t

/-- When $\sigma_\xi^2 > 0$, the bivariate residual block $\mathbf{R}_n = [R_{2n+1}, R_{2n+2}]$
in Example 2 admits a Lebesgue density. -/
theorem IsNoiseCorruptedPAR.hasPDF_residualVec_example2Mixture {φ : ℕ → ℤ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq a₁ a₂ σ₁Sq σ₂Sq : ℝ}
    {P : Measure Ω} (h : IsNoiseCorruptedPAR 1 2 φ Y X ξ Z σξSq σZSq P)
    (hσξ : 0 < σξSq) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hsum : a₁ + a₂ = 1)
    (hσ₁ : 0 ≤ σ₁Sq) (hσ₂ : 0 ≤ σ₂Sq)
    (hξ_law : HasLaw (ξ 0) (gaussianReal 0 (NNReal.mk σξSq hσξ.le)) P)
    (hZ_law : HasLaw (Z 0) (gaussianMixture2CenteredMeasure ha₁ ha₂ hsum hσ₁ hσ₂) P)
    (n : ℤ) :
    HasPDF (residualVec 2 (residual 1 φ Y) n) P volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_multivariateGaussianMixtureMeasure
    (fun s _ ↦ posDef_example2CovMatrix φ hσξ hσ₁ hσ₂ s)
    (h.hasLaw_residualVec_example2Mixture hσξ.le ha₁ ha₂ hsum hσ₁ hσ₂ hξ_law hZ_law n)

/-- When $\sigma_\xi^2 > 0$, the Lebesgue PDF of $\mathbf{R}_n = [R_{2n+1}, R_{2n+2}]$ in
Example 2 agrees a.e. with the eight-component bivariate Gaussian mixture PDF
$\sum_{s \in \{0,1\}^3} \pi_s f_{\mathcal{N}_2(\mathbf{0}, \mathbf{\Gamma}_s)}$ (Example 2 and
Appendix C of the source). -/
theorem IsNoiseCorruptedPAR.pdf_residualVec_example2Mixture_eq {φ : ℕ → ℤ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq a₁ a₂ σ₁Sq σ₂Sq : ℝ}
    {P : Measure Ω} (h : IsNoiseCorruptedPAR 1 2 φ Y X ξ Z σξSq σZSq P)
    (hσξ : 0 < σξSq) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hsum : a₁ + a₂ = 1)
    (hσ₁ : 0 ≤ σ₁Sq) (hσ₂ : 0 ≤ σ₂Sq)
    (hξ_law : HasLaw (ξ 0) (gaussianReal 0 (NNReal.mk σξSq hσξ.le)) P)
    (hZ_law : HasLaw (Z 0) (gaussianMixture2CenteredMeasure ha₁ ha₂ hsum hσ₁ hσ₂) P)
    (n : ℤ) :
    pdf (residualVec 2 (residual 1 φ Y) n) P volume =ᵐ[volume]
      fun x ↦ ENNReal.ofReal
        (∑ s : Fin 3 → Fin 2,
          ((example2MixtureWeights ha₁ ha₂ hsum).weights s : ℝ) *
            TauCeti.Probability.multivariateGaussianPDFReal 0
              (example2CovMatrix φ σξSq σ₁Sq σ₂Sq s) x) := by
  open TauCeti.Probability in
  have hpdf := pdf_eq_multivariateGaussianMixturePDF_of_hasLaw_multivariateGaussianMixtureMeasure
    (fun s _ ↦ posDef_example2CovMatrix φ hσξ hσ₁ hσ₂ s)
      (h.hasLaw_residualVec_example2Mixture hσξ.le ha₁ ha₂ hsum hσ₁ hσ₂ hξ_law hZ_law n)
  refine hpdf.mono fun x hx ↦ ?_
  rw [hx, TauCeti.Probability.multivariateGaussianMixturePDF_eq_ofReal,
    TauCeti.Probability.multivariateGaussianMixturePDFReal_eq_sum_of_posDef
      (fun s _ ↦ posDef_example2CovMatrix φ hσξ hσ₁ hσ₂ s)]

end Example2AndAppendixC

end Papers.arxiv_2308_11265
