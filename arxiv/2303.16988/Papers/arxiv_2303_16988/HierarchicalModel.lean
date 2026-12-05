module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Calvetti, Erkki Somersalo,
   "Computationally efficient sampling methods for sparsity promoting hierarchical Bayesian
   models", arXiv:2303.16988, https://arxiv.org/abs/2303.16988. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.GeneralizedGamma.Moments
public import TauCeti.Probability.Distributions.GeneralizedGamma.PDF
public import PaperLib.Statistics.Bayesian.GibbsPosterior
public import PaperLib.Statistics.Whitening.Basic

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Sparsity-Promoting Hierarchical Bayesian Models, Non-Dimensionalization, and SNR-Exchangeability

This module formalizes under standard Lean axioms the variational baseline, additive Gaussian
observation model, conditionally Gaussian and generalized-gamma hierarchical prior,
non-dimensionalization change of variables, Gibbs posterior measure, and signal-to-noise ratio
(SNR) exchangeability characterization from Sections 1 and 2 of Calvetti and Somersalo
(`arXiv:2303.16988`).

## Main declarations

* `Papers.arxiv_2303_16988.lassoObjective`, `exists_isMinOn_lassoObjective`: the
  $\ell^1$-penalized least-squares functional $F_\alpha(x) = \|b - f(x)\|^2 + \alpha \|x\|_1$, its
  coercivity, and existence of a global minimizer for continuous $f$ and $\alpha > 0$.
* `Papers.arxiv_2303_16988.obsGaussianLikelihoodPDF`, `whitening_inner_inv_eq_norm_sq`,
  `whitenedLikelihood`, `misfitPotential`: Gaussian observation likelihood density, precision
  factorization whitening identity, and unit-covariance reduction.
* `Papers.arxiv_2303_16988.scaleDiagSqrt`, `condGaussianPriorPDF`, `hyperpriorPDF`,
  `hyperpriorMeasure`, `jointPriorPDF`, `jointPriorPDF_eq_prod_mul_exp`: diagonal square-root
  scaling, conditionally Gaussian prior and generalized-gamma hyperprior densities, and the joint
  prior log-density decomposition.
* `Papers.arxiv_2303_16988.coordPriorMeasure`, `coordScaledPriorMeasure`, `pairPiEquiv`,
  `jointPriorMeasure`, `scaledPriorMeasure`, `toNondim`, `fromNondim`,
  `jointPriorMeasure_map_toNondim`: single-coordinate and $n$-dimensional hierarchical prior laws
  and exact pushforward under non-dimensionalization to an i.i.d. parameter-free reference prior.
* `Papers.arxiv_2303_16988.scaledPosteriorMeasure`, `scaledPosteriorUnnormPDF`: normalized Gibbs
  posterior probability measure and unnormalized posterior density in $(\xi, \lambda)$ coordinates.
* `Papers.arxiv_2303_16988.restrictSupport`, `linearObsLaw`, `linearModelSNR`,
  `linearModelSNRENNReal`, `linearModelSNR_eq`, `IsSNRExchangeable`,
  `isSNRExchangeable_iff_exists_pos_vartheta_eq_div_colNorm_sq`: support-restricted linear SNR,
  closed-form SNR formula under finite prior variance ($\beta + r^{-1} > 0$), and the
  inverse-squared column-norm characterization of SNR-exchangeability.

## Source correspondence

* Section 1 (`UQ_hypermodels_final_Submission_Arxiv2.tex`, line 95): `lassoObjective`,
  `exists_isMinOn_lassoObjective`.
* Section 2, Eqs. `\label{obs model}` and `\label{lkh}` (lines 107–128):
  `obsGaussianLikelihoodPDF`, `whitening_inner_inv_eq_norm_sq`, `whitenedLikelihood`,
  `misfitPotential`, `obsGaussianLikelihoodPDF_one_eq`.
* Section 2, Eqs. `\label{joint prior}`, and
  `\label{linear}` (lines 129–162, 188–191): `scaleDiagSqrt`, `toEuclideanLin_scaleDiagSqrt`,
  `norm_fderiv_toEuclideanLin_single`, `condGaussianPriorPDF`, `hyperpriorPDF`, `hyperpriorMeasure`,
  `jointPriorPDF`, `jointPriorPDF_eq_prod_mul_exp`, `coordPriorMeasure`, `jointPriorMeasure`,
  `scaledPriorMeasure`, `toNondim`, `fromNondim`, `jointPriorMeasure_map_toNondim`,
  `scaledPosteriorMeasure`, `scaledPosteriorUnnormPDF`.
* Section 2, Definition 2.1 and Theorem 2.2 (lines 163–191): `restrictSupport`, `linearObsLaw`,
  `linearModelSNR`, `linearModelSNRENNReal`, `linearModelSNR_eq`, `IsSNRExchangeable`,
  `isSNRExchangeable_iff_exists_pos_vartheta_eq_div_colNorm_sq`,
  `vartheta_eq_explicit_of_isSNRExchangeable`, `norm_col_mul_diagonal_sqrt_eq_sqrt`.

## Formalization Notes

* **Finite hyperprior mean requirement ($\beta + r^{-1} > 0$) in Theorem 2.2** (lines 179–185):
  The generalized-gamma hyperprior permits any $r \neq 0$ and $\beta > 0$ (line 138), including
  inverse-gamma regimes $r < 0$ with $\beta + r^{-1} \le 0$ in which $\mathbb{E}[\Theta_j] = \infty$
  and $\mathbb{E}[\|B\|^2] = \infty$ on every nonempty support $S$ when columns of $\mathsf{A}$ are
  nonzero. In `exists_infinite_mean_snrENNReal_counterexample` ($m = 1$, $n = 2$, $r = -1$,
  $\beta = 1/2$, $\vartheta = (1, 1)$ for $[1, 2]$), `linearModelSNRENNReal` equals $1$ on
  $\emptyset$ and $\infty$ on every nonempty $S$, so equal-cardinality subsets have equal SNR while
  $\vartheta_j = C / \|a^{(j)}\|^2$ fails. Adding $0 < \beta + r^{-1}$ (with $m, n > 0$,
  $\vartheta_j > 0$, and nonzero columns) gives the sharp equivalence
  `isSNRExchangeable_iff_exists_pos_vartheta_eq_div_colNorm_sq`.
* **Prior coordinate exchangeability versus SNR-exchangeability** (line 177):
  For a linear forward matrix with unequal nonzero column norms, constant $\vartheta_j$ yields a
  coordinate-exchangeable prior marginal `priorMarginalX` (`isPriorExchangeable_const`), yet fails
  `IsSNRExchangeable` (`exists_priorExchangeable_and_snrExchangeable_contrast`); implication holds
  when columns have equal Euclidean norm (`isSNRExchangeable_const_of_colNorm_eq`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal NNReal RealInnerProductSpace Matrix

namespace Papers.arxiv_2303_16988

/-! ### Section 1: Basis pursuit / LASSO objective -/

/-- The $\ell^1$-penalized least-squares objective
$F_\alpha(x) = \|b - f(x)\|^2 + \alpha \sum_{j=1}^n |x_j|$ on $\mathbb{R}^n$. -/
def lassoObjective {m n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖b - f x‖ ^ 2 + α * ∑ j, |x j|

/-- Defining formula for `lassoObjective`. -/
theorem lassoObjective_def {m n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) :
    lassoObjective f b α = fun x ↦ ‖b - f x‖ ^ 2 + α * ∑ j, |x j| := by rfl

/-- Pointwise evaluation of `lassoObjective`. -/
@[simp, grind =]
theorem lassoObjective_apply {m n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lassoObjective f b α x = ‖b - f x‖ ^ 2 + α * ∑ j, |x j| := by rfl

/-- Nonnegativity of `lassoObjective` for $\alpha \ge 0$. -/
theorem lassoObjective_nonneg {m n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα : 0 ≤ α) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ lassoObjective f b α x := by
  rw [lassoObjective_apply]
  exact add_nonneg (sq_nonneg _) (mul_nonneg hα (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))

private lemma norm_le_sum_abs {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ‖x‖ ≤ ∑ j, |x j| := by
  have hsum_nn : 0 ≤ ∑ j : Fin n, |x j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hsq : ‖x‖ ^ 2 ≤ (∑ j : Fin n, |x j|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [Real.norm_eq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (f := fun j : Fin n ↦ |x j|) fun _ _ ↦ abs_nonneg _
  nlinarith [norm_nonneg x]

/-- Linear norm lower bound $\alpha \|x\| \le F_\alpha(x)$ for $\alpha \ge 0$. -/
theorem mul_norm_le_lassoObjective {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα : 0 ≤ α) (x : EuclideanSpace ℝ (Fin n)) :
    α * ‖x‖ ≤ lassoObjective f b α x := by
  rw [lassoObjective_apply]; linarith [mul_le_mul_of_nonneg_left (norm_le_sum_abs x) hα,
    sq_nonneg ‖b - f x‖]

/-- Coercivity of `lassoObjective` along the cocompact filter when $\alpha > 0$. -/
theorem tendsto_lassoObjective_cocompact_atTop {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα : 0 < α) :
    Tendsto (lassoObjective f b α) (cocompact (EuclideanSpace ℝ (Fin n))) atTop :=
  tendsto_atTop_mono (mul_norm_le_lassoObjective f b hα.le)
    (tendsto_norm_cocompact_atTop.const_mul_atTop' hα)

/-- Continuity of `lassoObjective` when $f$ is continuous. -/
@[fun_prop]
theorem continuous_lassoObjective {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : Continuous f)
    (b : EuclideanSpace ℝ (Fin m)) (α : ℝ) : Continuous (lassoObjective f b α) := by
  rw [lassoObjective_def]; fun_prop

/-- Existence of a global minimizer of `lassoObjective` for continuous $f$ and $\alpha > 0$. -/
theorem exists_isMinOn_lassoObjective {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : Continuous f)
    (b : EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα : 0 < α) :
    ∃ xStar, IsMinOn (lassoObjective f b α) Set.univ xStar :=
  let ⟨xStar, hxStar⟩ := (continuous_lassoObjective hf b α).exists_forall_le
    (tendsto_lassoObjective_cocompact_atTop f b hα); ⟨xStar, fun y _ ↦ hxStar y⟩

/-! ### Section 2: Additive Gaussian observation model and whitening -/

/-- Additive zero-mean Gaussian observation likelihood density $\mathcal{N}(b; f(x), S_0)$. -/
def obsGaussianLikelihoodPDF {m n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (S₀ : Matrix (Fin m) (Fin m) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal (f x) S₀ b

/-- Defining formula for `obsGaussianLikelihoodPDF`. -/
theorem obsGaussianLikelihoodPDF_def {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (S₀ : Matrix (Fin m) (Fin m) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    obsGaussianLikelihoodPDF f S₀ b =
      fun x ↦ TauCeti.Probability.multivariateGaussianPDFReal (f x) S₀ b := by rfl

/-- Pointwise evaluation of `obsGaussianLikelihoodPDF`. -/
@[simp, grind =]
theorem obsGaussianLikelihoodPDF_apply {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (S₀ : Matrix (Fin m) (Fin m) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    obsGaussianLikelihoodPDF f S₀ b x =
      TauCeti.Probability.multivariateGaussianPDFReal (f x) S₀ b := by rfl

/-- For positive-definite $S_0$, `Matrix.IsWhiteningMatrix S₀ S` is equivalent to
$S_0^{-1} = S^{\mathsf{T}} S$. -/
theorem isWhiteningMatrix_iff_inv_eq_transpose_mul_self {m : ℕ}
    {S₀ S : Matrix (Fin m) (Fin m) ℝ} (hS₀ : S₀.PosDef) :
    Matrix.IsWhiteningMatrix S₀ S ↔ S₀⁻¹ = Sᵀ * S :=
  hS₀.isWhiteningMatrix_iff_transpose_mul_self_eq_inv.trans eq_comm

/-- Precision factorization $S_0^{-1} = S^{\mathsf{T}} S$ transforms
$\langle b - f(x), S_0^{-1}(b - f(x)) \rangle$ into $\|S b - S f(x)\|^2$. -/
theorem whitening_inner_inv_eq_norm_sq {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {S₀ S : Matrix (Fin m) (Fin m) ℝ} (hfac : S₀⁻¹ = Sᵀ * S)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪b - f x, S₀⁻¹.toEuclideanLin (b - f x)⟫ =
      ‖S.toEuclideanLin b - S.toEuclideanLin (f x)‖ ^ 2 := by
  rw [← map_sub, ← real_inner_self_eq_norm_sq]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hfac] using
    (Matrix.inner_toEuclideanLin_toEuclideanLin S (1 : Matrix (Fin m) (Fin m) ℝ) (b - f x)).symm

/-- Whitening quadratic-form identity under `S₀.PosDef` and `Matrix.IsWhiteningMatrix S₀ S`. -/
theorem whitening_inner_inv_eq_norm_sq_of_isWhiteningMatrix {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {S₀ S : Matrix (Fin m) (Fin m) ℝ} (hS₀ : S₀.PosDef) (hW : Matrix.IsWhiteningMatrix S₀ S)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪b - f x, S₀⁻¹.toEuclideanLin (b - f x)⟫ =
      ‖S.toEuclideanLin b - S.toEuclideanLin (f x)‖ ^ 2 :=
  whitening_inner_inv_eq_norm_sq f ((isWhiteningMatrix_iff_inv_eq_transpose_mul_self hS₀).mp hW) b x

/-- Unnormalized whitened Gaussian likelihood $\exp(-\|b - f(x)\|^2 / 2)$. -/
def whitenedLikelihood {m n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (-‖b - f x‖ ^ 2 / 2)

/-- Defining formula for `whitenedLikelihood`. -/
theorem whitenedLikelihood_def {m n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) :
    whitenedLikelihood f b = fun x ↦ Real.exp (-‖b - f x‖ ^ 2 / 2) := by rfl

/-- Pointwise evaluation of `whitenedLikelihood`. -/
@[simp, grind =]
theorem whitenedLikelihood_apply {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    whitenedLikelihood f b x = Real.exp (-‖b - f x‖ ^ 2 / 2) := by rfl

/-- Quadratic data-misfit potential $\Phi(x) = \|b - f(x)\|^2 / 2$. -/
def misfitPotential {m n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) : ℝ := ‖b - f x‖ ^ 2 / 2

/-- Defining formula for `misfitPotential`. -/
theorem misfitPotential_def {m n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) : misfitPotential f b = fun x ↦ ‖b - f x‖ ^ 2 / 2 := by rfl

/-- Pointwise evaluation of `misfitPotential`. -/
@[simp, grind =]
theorem misfitPotential_apply {m n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    misfitPotential f b x = ‖b - f x‖ ^ 2 / 2 := by rfl

/-- `whitenedLikelihood` equals $\exp(-\Phi(x))$ for `misfitPotential`. -/
theorem whitenedLikelihood_eq_exp_neg_misfitPotential {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    whitenedLikelihood f b x = Real.exp (-misfitPotential f b x) := by simp [neg_div]

/-- At unit covariance $I_m$, `obsGaussianLikelihoodPDF` equals $(2\pi)^{-m/2}$ times
`whitenedLikelihood`. -/
theorem obsGaussianLikelihoodPDF_one_eq {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    obsGaussianLikelihoodPDF f 1 b x =
      (2 * Real.pi) ^ (-(m : ℝ) / 2) * whitenedLikelihood f b x := by
  rw [obsGaussianLikelihoodPDF_apply, TauCeti.Probability.multivariateGaussianPDFReal_def,
    whitenedLikelihood_apply]; simp

/-- Gaussian likelihood density under positive-definite $S_0$ and $S_0^{-1} = S^{\mathsf{T}} S$. -/
theorem obsGaussianLikelihoodPDF_whitening_eq {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {S₀ S : Matrix (Fin m) (Fin m) ℝ} (hS₀ : S₀.PosDef) (hfac : S₀⁻¹ = Sᵀ * S)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    obsGaussianLikelihoodPDF f S₀ b x = (2 * Real.pi) ^ (-(m : ℝ) / 2) * |S.det| *
      whitenedLikelihood (fun y ↦ S.toEuclideanLin (f y)) (S.toEuclideanLin b) x := by
  have hdet_inv : (S₀⁻¹).det = S.det ^ 2 := by
    simpa [Matrix.det_mul, Matrix.det_transpose, sq] using congrArg Matrix.det hfac
  have hpos : 0 < S₀.det := hS₀.det_pos
  have hdet_rpow : S₀.det ^ (-(1 : ℝ) / 2) = |S.det| := by
    rw [show S₀.det ^ (-(1 : ℝ) / 2) = √((S₀⁻¹).det) by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Real.sqrt_eq_rpow,
        Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le]; ring_nf, hdet_inv, Real.sqrt_sq_eq_abs]
  rw [obsGaussianLikelihoodPDF_apply, TauCeti.Probability.multivariateGaussianPDFReal_def,
    whitenedLikelihood_apply]
  dsimp only
  rw [Fintype.card_fin, hdet_rpow, whitening_inner_inv_eq_norm_sq f hfac b x]

/-! ### Section 2: Diagonal scaling and hierarchical prior densities -/

/-- Diagonal square-root scaling $D_\vartheta^{1/2} \xi$ with entries $\sqrt{\vartheta_j}\xi_j$. -/
def scaleDiagSqrt {n : ℕ} (ϑ : Fin n → ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ √(ϑ j) * ξ j)

/-- Defining formula for `scaleDiagSqrt`. -/
theorem scaleDiagSqrt_def {n : ℕ} (ϑ : Fin n → ℝ) :
    scaleDiagSqrt ϑ = fun ξ ↦ WithLp.toLp 2 (fun j ↦ √(ϑ j) * ξ j) := by rfl

/-- Coordinatewise evaluation of `scaleDiagSqrt`. -/
@[simp, grind =]
theorem scaleDiagSqrt_apply {n : ℕ} (ϑ : Fin n → ℝ) (ξ : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    scaleDiagSqrt ϑ ξ j = √(ϑ j) * ξ j := by rfl

/-- Continuity of `scaleDiagSqrt`. -/
@[fun_prop]
theorem continuous_scaleDiagSqrt {n : ℕ} (ϑ : Fin n → ℝ) : Continuous (scaleDiagSqrt ϑ) := by
  rw [scaleDiagSqrt_def]; fun_prop

/-- Measurability of `scaleDiagSqrt`. -/
@[fun_prop]
theorem measurable_scaleDiagSqrt {n : ℕ} (ϑ : Fin n → ℝ) : Measurable (scaleDiagSqrt ϑ) :=
  (continuous_scaleDiagSqrt ϑ).measurable

/-- `scaleDiagSqrt` agrees with the Euclidean linear map of $\mathrm{diag}(\sqrt{\vartheta})$. -/
theorem scaleDiagSqrt_eq_diagonal_toEuclideanLin {n : ℕ} (ϑ : Fin n → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    scaleDiagSqrt ϑ ξ = (Matrix.diagonal (fun j ↦ √(ϑ j))).toEuclideanLin ξ := by
  ext j; simp [Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

/-- Column-scaling identity $A (D_\vartheta^{1/2} \xi) = (A D_\vartheta^{1/2}) \xi$. -/
theorem toEuclideanLin_scaleDiagSqrt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ϑ : Fin n → ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    A.toEuclideanLin (scaleDiagSqrt ϑ ξ) =
      (A * Matrix.diagonal (fun j ↦ √(ϑ j))).toEuclideanLin ξ := by
  rw [scaleDiagSqrt_eq_diagonal_toEuclideanLin]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

/-- Directional Fréchet derivative of $x \mapsto A x$ along standard basis vector $e_j$. -/
theorem fderiv_toEuclideanLin_single {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    fderiv ℝ A.toEuclideanLin x (EuclideanSpace.single j 1) = WithLp.toLp 2 (fun i ↦ A i j) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    A.toEuclideanLin.toContinuousLinearMap
  rw [show fderiv ℝ A.toEuclideanLin x = L from L.fderiv]; ext i; simp [L, Matrix.toLpLin_apply]

/-- Sensitivity of linear data $x \mapsto A x$ with respect to $x_j$ equals $\|a^{(j)}\|$. -/
theorem norm_fderiv_toEuclideanLin_single {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    ‖fderiv ℝ A.toEuclideanLin x (EuclideanSpace.single j 1)‖ =
      ‖WithLp.toLp 2 (fun i ↦ A i j)‖ := by rw [fderiv_toEuclideanLin_single]

/-- Conditionally Gaussian prior density $\pi_{X \mid \Theta}(x \mid \theta)$ on $\theta_j > 0$. -/
def condGaussianPriorPDF {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (θ : Fin n → ℝ) : ℝ :=
  if ∀ j, 0 < θ j then
    ((2 * Real.pi) ^ n * ∏ j, θ j) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 2) * ∑ j, (x j) ^ 2 / θ j)
  else 0

/-- Defining formula for `condGaussianPriorPDF`. -/
theorem condGaussianPriorPDF_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (θ : Fin n → ℝ) :
    condGaussianPriorPDF x θ =
      if ∀ j, 0 < θ j then
        ((2 * Real.pi) ^ n * ∏ j, θ j) ^ (-(1 : ℝ) / 2) *
          Real.exp (-(1 / 2) * ∑ j, (x j) ^ 2 / θ j)
      else 0 := by rfl

/-- Evaluation of `condGaussianPriorPDF` on strictly positive variance vectors. -/
@[simp]
theorem condGaussianPriorPDF_of_pos {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {θ : Fin n → ℝ}
    (hθ : ∀ j, 0 < θ j) :
    condGaussianPriorPDF x θ =
      ((2 * Real.pi) ^ n * ∏ j, θ j) ^ (-(1 : ℝ) / 2) *
        Real.exp (-(1 / 2) * ∑ j, (x j) ^ 2 / θ j) := by simp [condGaussianPriorPDF, hθ]

/-- `condGaussianPriorPDF` vanishes outside the positive orthant $\theta_j > 0$. -/
@[simp]
theorem condGaussianPriorPDF_of_not_pos {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {θ : Fin n → ℝ}
    (hθ : ¬ ∀ j, 0 < θ j) : condGaussianPriorPDF x θ = 0 := by simp [condGaussianPriorPDF, hθ]

/-- Logarithmic-exponent representation of `condGaussianPriorPDF` on $\theta_j > 0$. -/
theorem condGaussianPriorPDF_eq_exp_sub_log {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    {θ : Fin n → ℝ} (hθ : ∀ j, 0 < θ j) :
    condGaussianPriorPDF x θ =
      (2 * Real.pi) ^ (-(n : ℝ) / 2) *
        Real.exp (-(1 / 2) * ∑ j, (x j) ^ 2 / θ j - (1 / 2) * ∑ j, Real.log (θ j)) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hprod_pos : 0 < ∏ j, θ j := Finset.prod_pos fun j _ ↦ hθ j
  have h2pi_pow : ((2 * Real.pi) ^ n) ^ (-(1 : ℝ) / 2) = (2 * Real.pi) ^ (-(n : ℝ) / 2) := by
    rw [← Real.rpow_natCast (2 * Real.pi) n, ← Real.rpow_mul h2pi.le]; congr 1; ring
  have hprod_rpow :
      (∏ j, θ j) ^ (-(1 : ℝ) / 2) = Real.exp (-(1 / 2) * ∑ j, Real.log (θ j)) := by
    rw [Real.rpow_def_of_pos hprod_pos, Real.log_prod fun j _ ↦ (hθ j).ne']; congr 1; ring
  rw [condGaussianPriorPDF_of_pos x hθ, Real.mul_rpow (pow_nonneg h2pi.le n) hprod_pos.le,
    h2pi_pow, hprod_rpow, mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- Independent generalized-gamma hyperprior product density. -/
def hyperpriorPDF {n : ℕ} (ϑ : Fin n → ℝ) (β r : ℝ) (θ : Fin n → ℝ) : ℝ :=
  ∏ j, TauCeti.Probability.generalizedGammaPDFReal β r (ϑ j) (θ j)

/-- Defining formula for `hyperpriorPDF`. -/
theorem hyperpriorPDF_def {n : ℕ} (ϑ : Fin n → ℝ) (β r : ℝ) :
    hyperpriorPDF ϑ β r =
      fun θ ↦ ∏ j, TauCeti.Probability.generalizedGammaPDFReal β r (ϑ j) (θ j) := by rfl

/-- Pointwise evaluation of `hyperpriorPDF`. -/
@[simp, grind =]
theorem hyperpriorPDF_apply {n : ℕ} (ϑ : Fin n → ℝ) (β r : ℝ) (θ : Fin n → ℝ) :
    hyperpriorPDF ϑ β r θ =
      ∏ j, TauCeti.Probability.generalizedGammaPDFReal β r (ϑ j) (θ j) := by rfl

/-- Product generalized-gamma hyperprior measure on $\mathbb{R}^n$. -/
def hyperpriorMeasure {n : ℕ} (ϑ : Fin n → ℝ) (β r : ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun j ↦ TauCeti.Probability.generalizedGammaMeasure β r (ϑ j)

/-- Defining formula for `hyperpriorMeasure`. -/
theorem hyperpriorMeasure_def {n : ℕ} (ϑ : Fin n → ℝ) (β r : ℝ) :
    hyperpriorMeasure ϑ β r =
      Measure.pi fun j ↦ TauCeti.Probability.generalizedGammaMeasure β r (ϑ j) := by rfl

/-- `hyperpriorMeasure` is a probability measure for $\beta > 0$, $r \neq 0$, $\vartheta_j > 0$. -/
theorem isProbabilityMeasure_hyperpriorMeasure {n : ℕ} {ϑ : Fin n → ℝ} {β r : ℝ}
    (hβ : 0 < β) (hr : r ≠ 0) (hϑ : ∀ j, 0 < ϑ j) :
    IsProbabilityMeasure (hyperpriorMeasure ϑ β r) := by
  rw [hyperpriorMeasure_def]
  let _ : ∀ j, IsProbabilityMeasure (TauCeti.Probability.generalizedGammaMeasure β r (ϑ j)) :=
    fun j ↦ TauCeti.Probability.isProbabilityMeasure_generalizedGammaMeasure hβ hr (hϑ j)
  infer_instance

/-- Joint hierarchical prior density $\pi_{X, \Theta}(x, \theta)$. -/
def jointPriorPDF {n : ℕ} (ϑ : Fin n → ℝ) (β r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (θ : Fin n → ℝ) : ℝ :=
  condGaussianPriorPDF x θ * hyperpriorPDF ϑ β r θ

/-- Defining formula for `jointPriorPDF`. -/
theorem jointPriorPDF_def {n : ℕ} (ϑ : Fin n → ℝ) (β r : ℝ) :
    jointPriorPDF ϑ β r = fun x θ ↦ condGaussianPriorPDF x θ * hyperpriorPDF ϑ β r θ := by rfl

/-- Pointwise evaluation of `jointPriorPDF`. -/
@[simp, grind =]
theorem jointPriorPDF_apply {n : ℕ} (ϑ : Fin n → ℝ) (β r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (θ : Fin n → ℝ) :
    jointPriorPDF ϑ β r x θ = condGaussianPriorPDF x θ * hyperpriorPDF ϑ β r θ := by rfl

private lemma coordPriorPDF_factor {β r ϑ₀ x₀ θ₀ : ℝ}
    (hβ : 0 < β) (hr : r ≠ 0) (hϑ₀ : 0 < ϑ₀) (hθ₀ : 0 < θ₀) :
    (2 * Real.pi * θ₀) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 2) * (x₀ ^ 2 / θ₀)) *
      TauCeti.Probability.generalizedGammaPDFReal β r ϑ₀ θ₀ =
      (|r| / (√(2 * Real.pi) * Real.Gamma β * ϑ₀ ^ ((3 : ℝ) / 2))) *
        Real.exp (-(1 / 2) * (x₀ ^ 2 / θ₀) - (θ₀ / ϑ₀) ^ r +
          (r * β - 3 / 2) * Real.log (θ₀ / ϑ₀)) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hdiv : 0 < θ₀ / ϑ₀ := div_pos hθ₀ hϑ₀
  rw [TauCeti.Probability.generalizedGammaPDFReal_of_pos hβ hr hϑ₀ hθ₀,
    Real.mul_rpow h2pi.le hθ₀.le,
    show (2 * Real.pi) ^ (-(1 : ℝ) / 2) = (√(2 * Real.pi))⁻¹ by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h2pi.le]; congr 1; ring,
    show θ₀ ^ (-(1 : ℝ) / 2) = ϑ₀ ^ (-(1 : ℝ) / 2) * (θ₀ / ϑ₀) ^ (-(1 : ℝ) / 2) by
      conv_lhs => rw [← mul_div_cancel₀ θ₀ hϑ₀.ne']
      exact Real.mul_rpow hϑ₀.le hdiv.le]
  have hϑ_c : ϑ₀ ^ (-(1 : ℝ) / 2) * ϑ₀⁻¹ = (ϑ₀ ^ ((3 : ℝ) / 2))⁻¹ := by
    rw [← Real.rpow_neg_one ϑ₀, ← Real.rpow_add hϑ₀, ← Real.rpow_neg hϑ₀.le]; congr 1; ring
  have hdiv_c : (θ₀ / ϑ₀) ^ (-(1 : ℝ) / 2) * (θ₀ / ϑ₀) ^ (β * r - 1) =
      Real.exp ((r * β - 3 / 2) * Real.log (θ₀ / ϑ₀)) := by
    rw [← Real.rpow_add hdiv, Real.rpow_def_of_pos hdiv]; congr 1; ring
  set u := θ₀ / ϑ₀
  have hpre : (√(2 * Real.pi))⁻¹ * (ϑ₀ ^ (-(1 : ℝ) / 2) * u ^ (-(1 : ℝ) / 2)) *
      (|r| / (ϑ₀ * Real.Gamma β) * u ^ (β * r - 1)) =
      (|r| / (√(2 * Real.pi) * Real.Gamma β * ϑ₀ ^ ((3 : ℝ) / 2))) *
        (u ^ (-(1 : ℝ) / 2) * u ^ (β * r - 1)) := by
    rw [show (√(2 * Real.pi))⁻¹ * (ϑ₀ ^ (-(1 : ℝ) / 2) * u ^ (-(1 : ℝ) / 2)) *
        (|r| / (ϑ₀ * Real.Gamma β) * u ^ (β * r - 1)) =
      |r| * (√(2 * Real.pi))⁻¹ * (Real.Gamma β)⁻¹ * (ϑ₀ ^ (-(1 : ℝ) / 2) * ϑ₀⁻¹) *
        (u ^ (-(1 : ℝ) / 2) * u ^ (β * r - 1)) by simp only [div_eq_mul_inv, mul_inv]; ring, hϑ_c]
    simp only [div_eq_mul_inv, mul_inv]; ring
  rw [show (√(2 * Real.pi))⁻¹ * (ϑ₀ ^ (-(1 : ℝ) / 2) * u ^ (-(1 : ℝ) / 2)) *
      Real.exp (-(1 / 2) * (x₀ ^ 2 / θ₀)) *
      (|r| / (ϑ₀ * Real.Gamma β) * u ^ (β * r - 1) * Real.exp (-(u ^ r))) =
    ((√(2 * Real.pi))⁻¹ * (ϑ₀ ^ (-(1 : ℝ) / 2) * u ^ (-(1 : ℝ) / 2)) *
      (|r| / (ϑ₀ * Real.Gamma β) * u ^ (β * r - 1))) *
      (Real.exp (-(1 / 2) * (x₀ ^ 2 / θ₀)) * Real.exp (-(u ^ r))) by ring,
    hpre, hdiv_c, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2; ring

/-- Exact normalized algebraic decomposition of `jointPriorPDF` on $\beta > 0$, $r \neq 0$,
$\vartheta_j > 0$, and $\theta_j > 0$. -/
theorem jointPriorPDF_eq_prod_mul_exp {n : ℕ} {ϑ : Fin n → ℝ} {β r : ℝ}
    (hβ : 0 < β) (hr : r ≠ 0) (hϑ : ∀ j, 0 < ϑ j)
    (x : EuclideanSpace ℝ (Fin n)) {θ : Fin n → ℝ} (hθ : ∀ j, 0 < θ j) :
    jointPriorPDF ϑ β r x θ =
      (∏ j, (|r| / (√(2 * Real.pi) * Real.Gamma β * (ϑ j) ^ ((3 : ℝ) / 2)))) *
        Real.exp (-(1 / 2) * ∑ j, (x j) ^ 2 / θ j - ∑ j, (θ j / ϑ j) ^ r +
          (r * β - 3 / 2) * ∑ j, Real.log (θ j / ϑ j)) := by
  have hpos : ∀ j : Fin n, 0 < 2 * Real.pi * θ j := fun j ↦ mul_pos (by positivity) (hθ j)
  have hcond_prod : condGaussianPriorPDF x θ =
      ∏ j : Fin n, (2 * Real.pi * θ j) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 2) * ((x j) ^ 2 / θ j)) :=
    by
      rw [condGaussianPriorPDF_of_pos x hθ,
        show (2 * Real.pi) ^ n * ∏ j : Fin n, θ j = ∏ j : Fin n, (2 * Real.pi * θ j) by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin],
        Real.rpow_def_of_pos (Finset.prod_pos fun j _ ↦ hpos j),
        Real.log_prod fun j _ ↦ (hpos j).ne', Finset.sum_mul, Real.exp_sum,
        Finset.prod_congr rfl fun j _ ↦ (Real.rpow_def_of_pos (hpos j) _).symm,
        Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  rw [jointPriorPDF_apply, hcond_prod, hyperpriorPDF_apply, ← Finset.prod_mul_distrib]
  simp_rw [coordPriorPDF_factor hβ hr (hϑ _) (hθ _)]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]; congr 2
  simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]

/-! ### Section 2: Hierarchical prior measures, non-dimensionalization, and scaled posterior -/

private def condGaussianKernel : Kernel ℝ ℝ :=
  Kernel.mk (fun t : ℝ ↦ ProbabilityTheory.gaussianReal 0 t.toNNReal) (by fun_prop)

private instance : IsMarkovKernel condGaussianKernel :=
  ⟨fun t ↦ by dsimp [condGaussianKernel]; infer_instance⟩

/-- Single-coordinate hierarchical prior measure on $(x_j, \theta_j) \in \mathbb{R}^2$. -/
def coordPriorMeasure (ϑ₀ β r : ℝ) : Measure (ℝ × ℝ) :=
  ((TauCeti.Probability.generalizedGammaMeasure β r ϑ₀).compProd
    (Kernel.mk (fun t : ℝ ↦ ProbabilityTheory.gaussianReal 0 t.toNNReal) (by fun_prop))).map
      Prod.swap

/-- Defining formula for `coordPriorMeasure`. -/
theorem coordPriorMeasure_def (ϑ₀ β r : ℝ) :
    coordPriorMeasure ϑ₀ β r =
      ((TauCeti.Probability.generalizedGammaMeasure β r ϑ₀).compProd
        (Kernel.mk (fun t : ℝ ↦ ProbabilityTheory.gaussianReal 0 t.toNNReal) (by fun_prop))).map
          Prod.swap := by rfl

private lemma coordPriorMeasure_eq_condGaussianKernel (ϑ₀ β r : ℝ) :
    coordPriorMeasure ϑ₀ β r =
      ((TauCeti.Probability.generalizedGammaMeasure β r ϑ₀).compProd condGaussianKernel).map
        Prod.swap := rfl

/-- `coordPriorMeasure` is finite for all real parameters. -/
instance isFiniteMeasure_coordPriorMeasure (ϑ₀ β r : ℝ) :
    IsFiniteMeasure (coordPriorMeasure ϑ₀ β r) := by
  rw [coordPriorMeasure_eq_condGaussianKernel]; infer_instance

/-- `coordPriorMeasure` is a probability measure when $\beta > 0$, $r \neq 0$, $\vartheta_0 > 0$. -/
theorem isProbabilityMeasure_coordPriorMeasure {ϑ₀ β r : ℝ}
    (hβ : 0 < β) (hr : r ≠ 0) (hϑ₀ : 0 < ϑ₀) : IsProbabilityMeasure (coordPriorMeasure ϑ₀ β r) := by
  rw [coordPriorMeasure_eq_condGaussianKernel]
  let _ := TauCeti.Probability.isProbabilityMeasure_generalizedGammaMeasure hβ hr hϑ₀
  infer_instance

/-- Unit-scale single-coordinate hierarchical prior measure on $(\xi_j, \lambda_j)$. -/
def coordScaledPriorMeasure (β r : ℝ) : Measure (ℝ × ℝ) := coordPriorMeasure 1 β r

/-- Defining formula for `coordScaledPriorMeasure`. -/
theorem coordScaledPriorMeasure_def (β r : ℝ) :
    coordScaledPriorMeasure β r = coordPriorMeasure 1 β r := by rfl

/-- `coordScaledPriorMeasure` is finite for all real parameters. -/
instance isFiniteMeasure_coordScaledPriorMeasure (β r : ℝ) :
    IsFiniteMeasure (coordScaledPriorMeasure β r) := by
  rw [coordScaledPriorMeasure_def]; infer_instance

/-- `coordScaledPriorMeasure` is a probability measure when $\beta > 0$ and $r \neq 0$. -/
theorem isProbabilityMeasure_coordScaledPriorMeasure {β r : ℝ} (hβ : 0 < β) (hr : r ≠ 0) :
    IsProbabilityMeasure (coordScaledPriorMeasure β r) :=
  isProbabilityMeasure_coordPriorMeasure hβ hr zero_lt_one

/-- Single-coordinate pushforward under $(x_j, \theta_j) \mapsto (x_j / \sqrt{\vartheta_0},
\theta_j / \vartheta_0)$ for $\vartheta_0 > 0$. -/
theorem coordPriorMeasure_map_div {ϑ₀ : ℝ} (hϑ₀ : 0 < ϑ₀) (β r : ℝ) :
    (coordPriorMeasure ϑ₀ β r).map (fun p : ℝ × ℝ ↦ (p.1 / √ϑ₀, p.2 / ϑ₀)) =
      coordScaledPriorMeasure β r := by
  have hgauss_div : ∀ t : ℝ, (condGaussianKernel t).map (· / √ϑ₀) = condGaussianKernel (t / ϑ₀) :=
    fun t ↦ by
      dsimp [condGaussianKernel]; rw [gaussianReal_map_div_const, zero_div]
      congr 1; apply NNReal.eq; rw [NNReal.coe_div, NNReal.coe_mk, Real.sq_sqrt hϑ₀.le]
      rcases le_or_gt t 0 with ht | ht
      · rw [Real.coe_toNNReal', Real.coe_toNNReal', max_eq_right ht,
          max_eq_right (div_nonpos_of_nonpos_of_nonneg ht hϑ₀.le), zero_div]
      · rw [Real.coe_toNNReal t ht.le, Real.coe_toNNReal _ (div_pos ht hϑ₀).le]
  have hgg_div : (TauCeti.Probability.generalizedGammaMeasure β r ϑ₀).map (· / ϑ₀) =
      TauCeti.Probability.generalizedGammaMeasure β r 1 := by
    rw [show (fun t : ℝ ↦ t / ϑ₀) = fun t : ℝ ↦ ϑ₀⁻¹ * t by ext; ring,
      TauCeti.Probability.generalizedGammaMeasure_map_const_mul (inv_pos.mpr hϑ₀),
      inv_mul_cancel₀ hϑ₀.ne']
  ext s hs
  rw [coordPriorMeasure_eq_condGaussianKernel, coordScaledPriorMeasure_def,
    coordPriorMeasure_eq_condGaussianKernel, Measure.map_map (by fun_prop) measurable_swap,
    Measure.map_apply (by fun_prop) hs, Measure.map_apply measurable_swap hs,
    Measure.compProd_apply (hs.preimage (by fun_prop)),
    Measure.compProd_apply (hs.preimage measurable_swap)]
  have hinner : ∀ t : ℝ, condGaussianKernel t (Prod.mk t ⁻¹'
      (((fun p : ℝ × ℝ ↦ (p.1 / √ϑ₀, p.2 / ϑ₀)) ∘ Prod.swap) ⁻¹' s)) =
      condGaussianKernel (t / ϑ₀) (Prod.mk (t / ϑ₀) ⁻¹' (Prod.swap ⁻¹' s)) := fun t ↦ by
    rw [← hgauss_div t,
      Measure.map_apply (by fun_prop) ((hs.preimage measurable_swap).preimage (by fun_prop))]; rfl
  simp_rw [hinner]; rw [← hgg_div, lintegral_map _ (by fun_prop)]
  exact Kernel.measurable_kernel_prodMk_left (hs.preimage measurable_swap)

/-- Measurable equivalence identifying `Fin n → ℝ × ℝ` with
`EuclideanSpace ℝ (Fin n) × (Fin n → ℝ)`. -/
def pairPiEquiv (n : ℕ) : (Fin n → ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) :=
  (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).trans
    ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).prodCongr (MeasurableEquiv.refl (Fin n → ℝ)))

/-- Defining formula for `pairPiEquiv`. -/
theorem pairPiEquiv_def (n : ℕ) : pairPiEquiv n =
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).trans
      ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).prodCongr (MeasurableEquiv.refl (Fin n → ℝ))) := by rfl

/-- Evaluation of `pairPiEquiv` on a coordinate tuple of pairs. -/
@[simp, grind =]
theorem pairPiEquiv_apply (n : ℕ) (z : Fin n → ℝ × ℝ) :
    pairPiEquiv n z = (WithLp.toLp 2 (fun j ↦ (z j).1), fun j ↦ (z j).2) := by rfl

/-- Inverse evaluation of `pairPiEquiv`. -/
@[simp, grind =]
theorem pairPiEquiv_symm_apply (n : ℕ) (p : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ)) (j : Fin n) :
    (pairPiEquiv n).symm p j = (p.1 j, p.2 j) := by rfl

/-- Joint hierarchical prior measure on $(X, \Theta) \in \mathbb{R}^n \times \mathbb{R}^n$. -/
def jointPriorMeasure {n : ℕ} (ϑ : Fin n → ℝ) (β r : ℝ) :
    Measure (EuclideanSpace ℝ (Fin n) × (Fin n → ℝ)) :=
  (Measure.pi fun j ↦ coordPriorMeasure (ϑ j) β r).map (pairPiEquiv n)

/-- Defining formula for `jointPriorMeasure`. -/
theorem jointPriorMeasure_def {n : ℕ} (ϑ : Fin n → ℝ) (β r : ℝ) :
    jointPriorMeasure ϑ β r =
      (Measure.pi fun j ↦ coordPriorMeasure (ϑ j) β r).map (pairPiEquiv n) := by rfl

/-- `jointPriorMeasure` is finite for all parameters. -/
instance isFiniteMeasure_jointPriorMeasure {n : ℕ} (ϑ : Fin n → ℝ) (β r : ℝ) :
    IsFiniteMeasure (jointPriorMeasure ϑ β r) := by rw [jointPriorMeasure_def]; infer_instance

/-- `jointPriorMeasure` is a probability measure when $\beta > 0$, $r \neq 0$, $\vartheta_j > 0$. -/
theorem isProbabilityMeasure_jointPriorMeasure {n : ℕ} {ϑ : Fin n → ℝ} {β r : ℝ}
    (hβ : 0 < β) (hr : r ≠ 0) (hϑ : ∀ j, 0 < ϑ j) :
    IsProbabilityMeasure (jointPriorMeasure ϑ β r) := by
  rw [jointPriorMeasure_def]
  let _ : ∀ j, IsProbabilityMeasure (coordPriorMeasure (ϑ j) β r) :=
    fun j ↦ isProbabilityMeasure_coordPriorMeasure hβ hr (hϑ j)
  exact (Measure.isProbabilityMeasure_map_iff (pairPiEquiv n).measurable.aemeasurable).mpr
    inferInstance

/-- Second marginal of `jointPriorMeasure` equals `hyperpriorMeasure`. -/
theorem jointPriorMeasure_map_snd {n : ℕ} (ϑ : Fin n → ℝ) (β r : ℝ) :
    (jointPriorMeasure ϑ β r).map Prod.snd = hyperpriorMeasure ϑ β r := by
  have hcoord : ∀ ϑ₀ : ℝ, (coordPriorMeasure ϑ₀ β r).map Prod.snd =
      TauCeti.Probability.generalizedGammaMeasure β r ϑ₀ := fun ϑ₀ ↦ by
    rw [coordPriorMeasure_eq_condGaussianKernel, Measure.map_map measurable_snd measurable_swap]
    exact Measure.fst_compProd _ _
  rw [jointPriorMeasure_def, Measure.map_map measurable_snd (pairPiEquiv n).measurable,
    show (Prod.snd : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) → Fin n → ℝ) ∘ pairPiEquiv n =
      fun z j ↦ (z j).2 from rfl, Measure.pi_map_pi fun _ ↦ measurable_snd.aemeasurable]
  simp_rw [hcoord]; rfl

/-- Non-dimensionalized i.i.d. prior measure on $(\Xi, \Lambda) \in \mathbb{R}^n \times
\mathbb{R}^n$. -/
def scaledPriorMeasure (n : ℕ) (β r : ℝ) : Measure (EuclideanSpace ℝ (Fin n) × (Fin n → ℝ)) :=
  (Measure.pi fun _ : Fin n ↦ coordScaledPriorMeasure β r).map (pairPiEquiv n)

/-- Defining formula for `scaledPriorMeasure`. -/
theorem scaledPriorMeasure_def (n : ℕ) (β r : ℝ) : scaledPriorMeasure n β r =
    (Measure.pi fun _ : Fin n ↦ coordScaledPriorMeasure β r).map (pairPiEquiv n) := by rfl

/-- `scaledPriorMeasure` coincides with `jointPriorMeasure` at unit scale $\vartheta \equiv 1$. -/
@[simp]
theorem scaledPriorMeasure_eq_jointPriorMeasure_one (n : ℕ) (β r : ℝ) :
    scaledPriorMeasure n β r = jointPriorMeasure (fun _ : Fin n ↦ 1) β r := by rfl

/-- `scaledPriorMeasure` is finite for all parameters. -/
instance isFiniteMeasure_scaledPriorMeasure (n : ℕ) (β r : ℝ) :
    IsFiniteMeasure (scaledPriorMeasure n β r) := by rw [scaledPriorMeasure_def]; infer_instance

/-- `scaledPriorMeasure` is a probability measure when $\beta > 0$ and $r \neq 0$. -/
theorem isProbabilityMeasure_scaledPriorMeasure (n : ℕ) {β r : ℝ} (hβ : 0 < β) (hr : r ≠ 0) :
    IsProbabilityMeasure (scaledPriorMeasure n β r) :=
  isProbabilityMeasure_jointPriorMeasure hβ hr fun _ ↦ zero_lt_one

/-- Non-dimensionalization map $(x, \theta) \mapsto (\xi, \lambda)$ with
$\xi_j = x_j / \sqrt{\vartheta_j}$ and $\lambda_j = \theta_j / \vartheta_j$. -/
def toNondim {n : ℕ} (ϑ : Fin n → ℝ) (p : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ)) :
    EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) :=
  (WithLp.toLp 2 (fun j ↦ p.1 j / √(ϑ j)), fun j ↦ p.2 j / ϑ j)

/-- Inverse non-dimensionalization map $(\xi, \lambda) \mapsto (D_\vartheta^{1/2} \xi,
\vartheta \odot \lambda)$. -/
def fromNondim {n : ℕ} (ϑ : Fin n → ℝ) (q : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ)) :
    EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) :=
  (scaleDiagSqrt ϑ q.1, fun j ↦ ϑ j * q.2 j)

/-- Defining formula for `toNondim`. -/
theorem toNondim_def {n : ℕ} (ϑ : Fin n → ℝ) :
    toNondim ϑ = fun p ↦ (WithLp.toLp 2 (fun j ↦ p.1 j / √(ϑ j)), fun j ↦ p.2 j / ϑ j) := by rfl

/-- Defining formula for `fromNondim`. -/
theorem fromNondim_def {n : ℕ} (ϑ : Fin n → ℝ) :
    fromNondim ϑ = fun q ↦ (scaleDiagSqrt ϑ q.1, fun j ↦ ϑ j * q.2 j) := by rfl

/-- First-component coordinate evaluation of `toNondim`. -/
@[simp, grind =]
theorem toNondim_fst_apply {n : ℕ} (ϑ : Fin n → ℝ) (p : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ))
    (j : Fin n) : (toNondim ϑ p).1 j = p.1 j / √(ϑ j) := by rfl

/-- Second-component coordinate evaluation of `toNondim`. -/
@[simp, grind =]
theorem toNondim_snd_apply {n : ℕ} (ϑ : Fin n → ℝ) (p : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ))
    (j : Fin n) : (toNondim ϑ p).2 j = p.2 j / ϑ j := by rfl

/-- First component of `fromNondim`. -/
@[simp, grind =]
theorem fromNondim_fst {n : ℕ} (ϑ : Fin n → ℝ) (q : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ)) :
    (fromNondim ϑ q).1 = scaleDiagSqrt ϑ q.1 := by rfl

/-- Second-component coordinate evaluation of `fromNondim`. -/
@[simp, grind =]
theorem fromNondim_snd_apply {n : ℕ} (ϑ : Fin n → ℝ) (q : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ))
    (j : Fin n) : (fromNondim ϑ q).2 j = ϑ j * q.2 j := by rfl

/-- Measurability of `toNondim`. -/
@[fun_prop]
theorem measurable_toNondim {n : ℕ} (ϑ : Fin n → ℝ) : Measurable (toNondim ϑ) := by
  rw [toNondim_def]; fun_prop

/-- Measurability of `fromNondim`. -/
@[fun_prop]
theorem measurable_fromNondim {n : ℕ} (ϑ : Fin n → ℝ) : Measurable (fromNondim ϑ) := by
  rw [fromNondim_def]; fun_prop

/-- `fromNondim ϑ` is a left inverse to `toNondim ϑ` when all $\vartheta_j > 0$. -/
theorem fromNondim_toNondim {n : ℕ} {ϑ : Fin n → ℝ} (hϑ : ∀ j, 0 < ϑ j)
    (p : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ)) : fromNondim ϑ (toNondim ϑ p) = p := by
  rcases p with ⟨x, θ⟩; ext j
  · simp [mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr (hϑ j))]
  · simp [mul_div_cancel₀ _ (hϑ j).ne']

/-- `toNondim ϑ` is a left inverse to `fromNondim ϑ` when all $\vartheta_j > 0$. -/
theorem toNondim_fromNondim {n : ℕ} {ϑ : Fin n → ℝ} (hϑ : ∀ j, 0 < ϑ j)
    (q : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ)) : toNondim ϑ (fromNondim ϑ q) = q := by
  rcases q with ⟨ξ, lam⟩; ext j
  · simp [mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr (hϑ j))]
  · simp [mul_div_cancel_left₀ _ (hϑ j).ne']

/-- **Non-dimensionalization pushforward**: mapping `jointPriorMeasure ϑ β r` along `toNondim ϑ`
yields `scaledPriorMeasure n β r` when all $\vartheta_j > 0$. -/
theorem jointPriorMeasure_map_toNondim {n : ℕ} {ϑ : Fin n → ℝ} (hϑ : ∀ j, 0 < ϑ j) (β r : ℝ) :
    (jointPriorMeasure ϑ β r).map (toNondim ϑ) = scaledPriorMeasure n β r := by
  rw [jointPriorMeasure_def, scaledPriorMeasure_def,
    Measure.map_map (measurable_toNondim ϑ) (pairPiEquiv n).measurable,
    show toNondim ϑ ∘ pairPiEquiv n =
      pairPiEquiv n ∘ fun (z : Fin n → ℝ × ℝ) j ↦ ((z j).1 / √(ϑ j), (z j).2 / ϑ j) by
      ext z j <;> rfl, ← Measure.map_map (pairPiEquiv n).measurable (by fun_prop),
    Measure.pi_map_pi fun j ↦ (by fun_prop : Measurable fun p : ℝ × ℝ ↦
      (p.1 / √(ϑ j), p.2 / ϑ j)).aemeasurable]
  simp_rw [coordPriorMeasure_map_div (hϑ _)]

/-- Inverse pushforward: mapping `scaledPriorMeasure n β r` along `fromNondim ϑ` recovers
`jointPriorMeasure ϑ β r` when all $\vartheta_j > 0$. -/
theorem scaledPriorMeasure_map_fromNondim {n : ℕ} {ϑ : Fin n → ℝ} (hϑ : ∀ j, 0 < ϑ j) (β r : ℝ) :
    (scaledPriorMeasure n β r).map (fromNondim ϑ) = jointPriorMeasure ϑ β r := by
  rw [← jointPriorMeasure_map_toNondim hϑ β r,
    Measure.map_map (measurable_fromNondim ϑ) (measurable_toNondim ϑ),
    show fromNondim ϑ ∘ toNondim ϑ = id from funext (fromNondim_toNondim hϑ), Measure.map_id]

/-- Normalized posterior probability measure in non-dimensionalized $(\xi, \lambda)$ coordinates,
defined as the Gibbs posterior of `scaledPriorMeasure` with potential
$\Phi(\xi, \lambda) = \|b - f(D_\vartheta^{1/2} \xi)\|^2 / 2$. -/
def scaledPosteriorMeasure {m n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ϑ : Fin n → ℝ) (β r : ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    Measure (EuclideanSpace ℝ (Fin n) × (Fin n → ℝ)) :=
  ProbabilityTheory.gibbsPosterior (scaledPriorMeasure n β r)
    (fun p ↦ ‖b - f (scaleDiagSqrt ϑ p.1)‖ ^ 2 / 2)

/-- Defining formula for `scaledPosteriorMeasure`. -/
theorem scaledPosteriorMeasure_def {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ϑ : Fin n → ℝ) (β r : ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    scaledPosteriorMeasure f ϑ β r b =
      ProbabilityTheory.gibbsPosterior (scaledPriorMeasure n β r)
        (fun p ↦ ‖b - f (scaleDiagSqrt ϑ p.1)‖ ^ 2 / 2) := by rfl

/-- `scaledPosteriorMeasure` is a probability measure whenever $f$ is measurable, $\beta > 0$, and
$r \neq 0$. -/
theorem isProbabilityMeasure_scaledPosteriorMeasure {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : Measurable f)
    (ϑ : Fin n → ℝ) {β r : ℝ} (hβ : 0 < β) (hr : r ≠ 0) (b : EuclideanSpace ℝ (Fin m)) :
    IsProbabilityMeasure (scaledPosteriorMeasure f ϑ β r b) := by
  let _ : IsProbabilityMeasure (scaledPriorMeasure n β r) :=
    isProbabilityMeasure_scaledPriorMeasure n hβ hr
  have hΦ_meas : Measurable (fun p : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) ↦
      ‖b - f (scaleDiagSqrt ϑ p.1)‖ ^ 2 / 2) := by
    have hcomp : Measurable (fun p : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) ↦
        f (scaleDiagSqrt ϑ p.1)) := hf.comp ((measurable_scaleDiagSqrt ϑ).comp measurable_fst)
    fun_prop
  have hL : Integrable
      (fun p : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) ↦
        Real.exp (-(‖b - f (scaleDiagSqrt ϑ p.1)‖ ^ 2 / 2))) (scaledPriorMeasure n β r) := by
    simpa [ProbabilityTheory.weightedGibbsLikelihood_def] using
      ProbabilityTheory.integrable_weightedGibbsLikelihood
        (integrable_const (1 : ℝ)) hΦ_meas.aestronglyMeasurable
        (ae_of_all _ fun _ ↦ by positivity : ∀ᵐ p ∂scaledPriorMeasure n β r,
          (0 : ℝ) ≤ ‖b - f (scaleDiagSqrt ϑ p.1)‖ ^ 2 / 2)
  exact ProbabilityTheory.isProbabilityMeasure_gibbsPosterior hL

/-- Unnormalized scaled posterior Lebesgue density in $(\xi, \lambda)$ coordinates on
$\lambda_j > 0$. -/
def scaledPosteriorUnnormPDF {m n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ϑ : Fin n → ℝ) (β r : ℝ) (b : EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin n)) (lam : Fin n → ℝ) : ℝ :=
  if ∀ j, 0 < lam j then
    Real.exp (-(1 / 2) * ‖b - f (scaleDiagSqrt ϑ ξ)‖ ^ 2 -
      (1 / 2) * ∑ j, (ξ j) ^ 2 / lam j - ∑ j, (lam j) ^ r +
      (r * β - 3 / 2) * ∑ j, Real.log (lam j))
  else 0

/-- Defining formula for `scaledPosteriorUnnormPDF`. -/
theorem scaledPosteriorUnnormPDF_def {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ϑ : Fin n → ℝ) (β r : ℝ) (b : EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin n)) (lam : Fin n → ℝ) :
    scaledPosteriorUnnormPDF f ϑ β r b ξ lam =
      if ∀ j, 0 < lam j then
        Real.exp (-(1 / 2) * ‖b - f (scaleDiagSqrt ϑ ξ)‖ ^ 2 -
          (1 / 2) * ∑ j, (ξ j) ^ 2 / lam j - ∑ j, (lam j) ^ r +
          (r * β - 3 / 2) * ∑ j, Real.log (lam j))
      else 0 := by rfl

/-- Evaluation of `scaledPosteriorUnnormPDF` when all $\lambda_j > 0$. -/
@[simp]
theorem scaledPosteriorUnnormPDF_of_pos {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ϑ : Fin n → ℝ) (β r : ℝ) (b : EuclideanSpace ℝ (Fin m))
    (ξ : EuclideanSpace ℝ (Fin n)) {lam : Fin n → ℝ} (hlam : ∀ j, 0 < lam j) :
    scaledPosteriorUnnormPDF f ϑ β r b ξ lam =
      Real.exp (-(1 / 2) * ‖b - f (scaleDiagSqrt ϑ ξ)‖ ^ 2 -
        (1 / 2) * ∑ j, (ξ j) ^ 2 / lam j - ∑ j, (lam j) ^ r +
        (r * β - 3 / 2) * ∑ j, Real.log (lam j)) := by simp [scaledPosteriorUnnormPDF, hlam]

/-- Exact proportionality between the whitened likelihood times unit-scale joint prior density and
`scaledPosteriorUnnormPDF` on $\lambda_j > 0$. -/
theorem whitenedLikelihood_mul_scaled_jointPriorPDF_eq {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ϑ : Fin n → ℝ) {β r : ℝ} (hβ : 0 < β) (hr : r ≠ 0)
    (b : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin n))
    {lam : Fin n → ℝ} (hlam : ∀ j, 0 < lam j) :
    whitenedLikelihood f b (scaleDiagSqrt ϑ ξ) *
        jointPriorPDF (fun _ : Fin n ↦ 1) β r ξ lam =
      (|r| / (√(2 * Real.pi) * Real.Gamma β)) ^ n *
        scaledPosteriorUnnormPDF f ϑ β r b ξ lam := by
  rw [jointPriorPDF_eq_prod_mul_exp hβ hr (fun _ ↦ zero_lt_one) ξ hlam,
    scaledPosteriorUnnormPDF_of_pos f ϑ β r b ξ hlam, whitenedLikelihood_apply]
  simp only [Real.one_rpow, mul_one, div_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

/-! ### Section 2: Support-restricted SNR and SNR-exchangeability characterization -/

/-- Support restriction projecting $x \in \mathbb{R}^n$ onto coordinates in $S$. -/
def restrictSupport {n : ℕ} (S : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ if j ∈ S then x j else 0)

/-- Defining formula for `restrictSupport`. -/
theorem restrictSupport_def {n : ℕ} (S : Finset (Fin n)) :
    restrictSupport S = fun x ↦ WithLp.toLp 2 (fun j ↦ if j ∈ S then x j else 0) := by rfl

/-- Coordinatewise evaluation of `restrictSupport`. -/
@[simp, grind =]
theorem restrictSupport_apply {n : ℕ} (S : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (j : Fin n) : restrictSupport S x j = if j ∈ S then x j else 0 := by rfl

/-- Restricting to the empty support gives the zero vector. -/
@[simp]
theorem restrictSupport_empty {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    restrictSupport ∅ x = 0 := by ext j; simp

/-- Restricting to `Finset.univ` is the identity map. -/
@[simp]
theorem restrictSupport_univ {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    restrictSupport Finset.univ x = x := by ext j; simp

/-- Measurability of `restrictSupport`. -/
@[fun_prop]
theorem measurable_restrictSupport {n : ℕ} (S : Finset (Fin n)) :
    Measurable (restrictSupport S) := by rw [restrictSupport_def]; fun_prop

/-- Joint law of $((X, \Theta), E)$ for the whitened linear observation model $B = A X + E$. -/
def linearObsLaw {n : ℕ} (m : ℕ) (ϑ : Fin n → ℝ) (β r : ℝ) :
    Measure ((EuclideanSpace ℝ (Fin n) × (Fin n → ℝ)) × EuclideanSpace ℝ (Fin m)) :=
  (jointPriorMeasure ϑ β r).prod (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin m)))

/-- Defining formula for `linearObsLaw`. -/
theorem linearObsLaw_def {n : ℕ} (m : ℕ) (ϑ : Fin n → ℝ) (β r : ℝ) :
    linearObsLaw m ϑ β r =
      (jointPriorMeasure ϑ β r).prod (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin m))) :=
  by rfl

/-- `linearObsLaw` is a probability measure when $\beta > 0$, $r \neq 0$, $\vartheta_j > 0$. -/
theorem isProbabilityMeasure_linearObsLaw {n : ℕ} (m : ℕ) {ϑ : Fin n → ℝ} {β r : ℝ}
    (hβ : 0 < β) (hr : r ≠ 0) (hϑ : ∀ j, 0 < ϑ j) :
    IsProbabilityMeasure (linearObsLaw m ϑ β r) := by
  rw [linearObsLaw_def]
  let _ : IsProbabilityMeasure (jointPriorMeasure ϑ β r) :=
    isProbabilityMeasure_jointPriorMeasure hβ hr hϑ
  infer_instance

/-- Real-valued signal-to-noise ratio $\mathrm{SNR}_S = \mathbb{E}[\|A x_S + E\|^2] /
\mathbb{E}[\|E\|^2]$. -/
def linearModelSNR {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ϑ : Fin n → ℝ) (β r : ℝ)
    (S : Finset (Fin n)) : ℝ :=
  (∫ ω, ‖A.toEuclideanLin (restrictSupport S ω.1.1) + ω.2‖ ^ 2 ∂linearObsLaw m ϑ β r) /
    (∫ ω, ‖ω.2‖ ^ 2 ∂linearObsLaw m ϑ β r)

/-- Extended-nonnegative signal-to-noise ratio $\mathrm{SNR}_S \in [0, \infty]$ via Lebesgue
integrals, evaluating infinite-variance regimes ($\beta + r^{-1} \le 0$) to $\top$. -/
def linearModelSNRENNReal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ϑ : Fin n → ℝ) (β r : ℝ)
    (S : Finset (Fin n)) : ℝ≥0∞ :=
  (∫⁻ ω, ENNReal.ofReal (‖A.toEuclideanLin (restrictSupport S ω.1.1) + ω.2‖ ^ 2)
      ∂linearObsLaw m ϑ β r) /
    (∫⁻ ω, ENNReal.ofReal (‖ω.2‖ ^ 2) ∂linearObsLaw m ϑ β r)

/-- Defining formula for `linearModelSNR`. -/
theorem linearModelSNR_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ϑ : Fin n → ℝ)
    (β r : ℝ) (S : Finset (Fin n)) :
    linearModelSNR A ϑ β r S =
      (∫ ω, ‖A.toEuclideanLin (restrictSupport S ω.1.1) + ω.2‖ ^ 2 ∂linearObsLaw m ϑ β r) /
        (∫ ω, ‖ω.2‖ ^ 2 ∂linearObsLaw m ϑ β r) := by rfl

/-- Defining formula for `linearModelSNRENNReal`. -/
theorem linearModelSNRENNReal_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ϑ : Fin n → ℝ)
    (β r : ℝ) (S : Finset (Fin n)) :
    linearModelSNRENNReal A ϑ β r S =
      (∫⁻ ω, ENNReal.ofReal (‖A.toEuclideanLin (restrictSupport S ω.1.1) + ω.2‖ ^ 2)
          ∂linearObsLaw m ϑ β r) /
        (∫⁻ ω, ENNReal.ofReal (‖ω.2‖ ^ 2) ∂linearObsLaw m ϑ β r) := by rfl

private lemma ofReal_norm_add_sq_add_neg {m : ℕ} (u w : EuclideanSpace ℝ (Fin m)) :
    ENNReal.ofReal (‖u + w‖ ^ 2) + ENNReal.ofReal (‖-u + w‖ ^ 2) =
      2 * (ENNReal.ofReal (‖u‖ ^ 2) + ENNReal.ofReal (‖w‖ ^ 2)) := by
  have hreal : ‖u + w‖ ^ 2 + ‖-u + w‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖w‖ ^ 2) := by
    have h1 := norm_add_sq_real w u; have h2 := norm_sub_sq_real w u
    rw [add_comm u w, show -u + w = w - u by abel]; linarith
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), hreal,
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ENNReal.ofReal_ofNat]

private lemma lintegral_norm_sq_stdGaussian (m : ℕ) :
    ∫⁻ e : EuclideanSpace ℝ (Fin m), ENNReal.ofReal (‖e‖ ^ 2)
        ∂stdGaussian (EuclideanSpace ℝ (Fin m)) = (m : ℝ≥0∞) := by
  rw [← map_pi_eq_stdGaussian, lintegral_map (by fun_prop) (by fun_prop)]
  have hnorm : ∀ y : Fin m → ℝ, ENNReal.ofReal (‖WithLp.toLp 2 y‖ ^ 2) =
      ∑ i : Fin m, ENNReal.ofReal ((y i) ^ 2) := fun y ↦ by
    rw [EuclideanSpace.norm_sq_eq, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
    simp [Real.norm_eq_abs]
  simp_rw [hnorm]; rw [lintegral_finsetSum Finset.univ fun i _ ↦ by fun_prop]
  have hcoord : ∀ i : Fin m,
      (∫⁻ y : Fin m → ℝ, ENNReal.ofReal ((y i) ^ 2) ∂Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) =
        1 := fun i ↦ by
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) i
    have hsq : Integrable (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 1) :=
      (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mp
        (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top)
    rw [← lintegral_map (f := fun t : ℝ ↦ ENNReal.ofReal (t ^ 2)) (by fun_prop)
      (measurable_pi_apply i), hmp.map_eq,
      ← ofReal_integral_eq_lintegral_ofReal hsq (ae_of_all _ fun _ ↦ sq_nonneg _),
      TauCeti.Probability.integral_sq_gaussianReal]; norm_num
  simp [hcoord]

private lemma lintegral_norm_add_sq_stdGaussian {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    ∫⁻ e : EuclideanSpace ℝ (Fin m), ENNReal.ofReal (‖v + e‖ ^ 2)
        ∂stdGaussian (EuclideanSpace ℝ (Fin m)) = ENNReal.ofReal (‖v‖ ^ 2) + (m : ℝ≥0∞) := by
  let γ := stdGaussian (EuclideanSpace ℝ (Fin m))
  have hneg_map : γ.map (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin m))) = γ :=
    stdGaussian_map _
  have hflip :
      ∫⁻ e, ENNReal.ofReal (‖v + -e‖ ^ 2) ∂γ = ∫⁻ e, ENNReal.ofReal (‖v + e‖ ^ 2) ∂γ := by
    conv_rhs => rw [← hneg_map]
    rw [lintegral_map (by fun_prop) (by fun_prop)]; rfl
  have htwo : 2 * ∫⁻ e, ENNReal.ofReal (‖v + e‖ ^ 2) ∂γ =
      2 * (ENNReal.ofReal (‖v‖ ^ 2) + (m : ℝ≥0∞)) := by
    rw [two_mul]; conv_lhs => arg 2; rw [← hflip]
    rw [← lintegral_add_left (by fun_prop)]
    have hpt : ∀ e : EuclideanSpace ℝ (Fin m),
        ENNReal.ofReal (‖v + e‖ ^ 2) + ENNReal.ofReal (‖v + -e‖ ^ 2) =
          2 * (ENNReal.ofReal (‖v‖ ^ 2) + ENNReal.ofReal (‖e‖ ^ 2)) := fun e ↦ by
      rw [add_comm v e, show v + -e = -e + v by abel, ofReal_norm_add_sq_add_neg e v, add_comm]
    rw [lintegral_congr hpt, lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop),
      lintegral_const, measure_univ, mul_one, lintegral_norm_sq_stdGaussian]
  exact (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).mp htwo

private lemma lintegral_fst_sq_coordPriorMeasure (ϑ₀ β r : ℝ) :
    ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (p.1 ^ 2) ∂coordPriorMeasure ϑ₀ β r =
      ∫⁻ t : ℝ, ENNReal.ofReal t ∂TauCeti.Probability.generalizedGammaMeasure β r ϑ₀ := by
  rw [coordPriorMeasure_eq_condGaussianKernel, lintegral_map (by fun_prop) measurable_swap,
    Measure.lintegral_compProd (by fun_prop)]
  refine lintegral_congr fun t ↦ ?_
  dsimp [condGaussianKernel]
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 t.toNNReal) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mp
      (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top)
  rw [← ofReal_integral_eq_lintegral_ofReal hsq (ae_of_all _ fun _ ↦ sq_nonneg _),
    TauCeti.Probability.integral_sq_gaussianReal]
  rcases le_or_gt t 0 with ht | ht
  · rw [Real.toNNReal_of_nonpos ht, ENNReal.ofReal_of_nonpos ht]; norm_num
  · rw [Real.coe_toNNReal t ht.le]; norm_num

private lemma coordPriorMeasure_map_neg_fst (ϑ₀ β r : ℝ) :
    (coordPriorMeasure ϑ₀ β r).map (fun p : ℝ × ℝ ↦ (-p.1, p.2)) = coordPriorMeasure ϑ₀ β r := by
  ext s hs
  rw [coordPriorMeasure_eq_condGaussianKernel, Measure.map_map (by fun_prop) measurable_swap,
    Measure.map_apply (by fun_prop) hs, Measure.map_apply measurable_swap hs,
    Measure.compProd_apply (hs.preimage (by fun_prop)),
    Measure.compProd_apply (hs.preimage measurable_swap)]
  refine lintegral_congr fun t ↦ ?_
  dsimp [condGaussianKernel]
  have hneg : (gaussianReal 0 t.toNNReal).map (fun x : ℝ ↦ -x) = gaussianReal 0 t.toNNReal := by
    simpa using gaussianReal_map_neg (μ := 0) (v := t.toNNReal)
  conv_rhs => rw [← hneg]
  rw [Measure.map_apply (by fun_prop) ((hs.preimage measurable_swap).preimage (by fun_prop))]; rfl

private lemma jointPriorMeasure_map_flipCoord {n : ℕ} (ϑ : Fin n → ℝ) (β r : ℝ) (j₀ : Fin n) :
    (jointPriorMeasure ϑ β r).map
      (fun p : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) ↦
        (WithLp.toLp 2 (fun j ↦ if j = j₀ then -(p.1 j) else p.1 j), p.2)) =
      jointPriorMeasure ϑ β r := by
  let flipPair (j : Fin n) (q : ℝ × ℝ) : ℝ × ℝ := if j = j₀ then (-q.1, q.2) else q
  have hmeas : ∀ j, Measurable (flipPair j) := fun j ↦ by
    by_cases hj : j = j₀ <;> simp only [flipPair, hj, ↓reduceIte] <;> fun_prop
  have hmap : ∀ j, (coordPriorMeasure (ϑ j) β r).map (flipPair j) = coordPriorMeasure (ϑ j) β r :=
    fun j ↦ by
      by_cases hj : j = j₀
      · simpa [flipPair, hj] using coordPriorMeasure_map_neg_fst (ϑ j) β r
      · rw [show flipPair j = id by ext q <;> simp [flipPair, hj], Measure.map_id]
  let _ : ∀ j, SigmaFinite ((coordPriorMeasure (ϑ j) β r).map (flipPair j)) := fun j ↦ by
    rw [hmap j]; infer_instance
  rw [jointPriorMeasure_def, Measure.map_map (by fun_prop) (pairPiEquiv n).measurable,
    show (fun p : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) ↦
      (WithLp.toLp 2 (fun j ↦ if j = j₀ then -(p.1 j) else p.1 j), p.2)) ∘ pairPiEquiv n =
      pairPiEquiv n ∘ fun (z : Fin n → ℝ × ℝ) j ↦ flipPair j (z j) by
      ext z j <;> (by_cases hj : j = j₀ <;> simp [flipPair, hj]),
    ← Measure.map_map (pairPiEquiv n).measurable (by fun_prop),
    Measure.pi_map_pi fun j ↦ (hmeas j).aemeasurable]
  simp_rw [hmap]

private lemma lintegral_coord_sq_jointPriorMeasure {n : ℕ} {ϑ : Fin n → ℝ} {β r : ℝ}
    (hβ : 0 < β) (hr : r ≠ 0) (hϑ : ∀ j, 0 < ϑ j) (j₀ : Fin n) :
    ∫⁻ p : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ), ENNReal.ofReal ((p.1 j₀) ^ 2)
      ∂jointPriorMeasure ϑ β r =
      ∫⁻ t : ℝ, ENNReal.ofReal t ∂TauCeti.Probability.generalizedGammaMeasure β r (ϑ j₀) := by
  let _ : ∀ j, IsProbabilityMeasure (coordPriorMeasure (ϑ j) β r) :=
    fun j ↦ isProbabilityMeasure_coordPriorMeasure hβ hr (hϑ j)
  have hmp := MeasureTheory.measurePreserving_eval (fun j ↦ coordPriorMeasure (ϑ j) β r) j₀
  rw [jointPriorMeasure_def, lintegral_map (by fun_prop) (pairPiEquiv n).measurable,
    ← lintegral_fst_sq_coordPriorMeasure (ϑ j₀) β r, ← hmp.map_eq,
    lintegral_map (by fun_prop) (measurable_pi_apply j₀)]; rfl

private lemma lintegral_norm_restrictSupport_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {ϑ : Fin n → ℝ} {β r : ℝ} (hβ : 0 < β) (hr : r ≠ 0) (hϑ : ∀ j, 0 < ϑ j) (S : Finset (Fin n)) :
    ∫⁻ p, ENNReal.ofReal (‖A.toEuclideanLin (restrictSupport S p.1)‖ ^ 2)
      ∂jointPriorMeasure ϑ β r =
      ∑ j ∈ S, ENNReal.ofReal (‖WithLp.toLp 2 (fun i ↦ A i j)‖ ^ 2) *
        ∫⁻ t : ℝ, ENNReal.ofReal t ∂TauCeti.Probability.generalizedGammaMeasure β r (ϑ j) := by
  induction S using Finset.induction_on with
  | empty => simp [restrictSupport_empty]
  | @insert j₀ S hj₀ ih =>
    let col : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ A i j₀)
    let flip (p : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ)) :
        EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) :=
      (WithLp.toLp 2 (fun j ↦ if j = j₀ then -(p.1 j) else p.1 j), p.2)
    have hsplit : ∀ x, A.toEuclideanLin (restrictSupport (insert j₀ S) x) =
        (x j₀) • col + A.toEuclideanLin (restrictSupport S x) := fun x ↦ by
      rw [show restrictSupport (insert j₀ S) x =
          (x j₀) • EuclideanSpace.single j₀ 1 + restrictSupport S x by
        ext j; by_cases hj : j = j₀ <;> simp [hj, hj₀], map_add, map_smul,
        show A.toEuclideanLin (EuclideanSpace.single j₀ 1) = col by
          ext i; simp [col, Matrix.toLpLin_apply]]
    have hflip_S : ∀ p, restrictSupport S (flip p).1 = restrictSupport S p.1 := fun p ↦ by
      ext j; by_cases hj : j = j₀
      · subst hj; simp [hj₀]
      · simp [flip, hj]
    have hflip_int : ∫⁻ p, ENNReal.ofReal
        (‖A.toEuclideanLin (restrictSupport (insert j₀ S) (flip p).1)‖ ^ 2)
        ∂jointPriorMeasure ϑ β r = ∫⁻ p, ENNReal.ofReal
        (‖A.toEuclideanLin (restrictSupport (insert j₀ S) p.1)‖ ^ 2) ∂jointPriorMeasure ϑ β r := by
      conv_rhs => rw [← jointPriorMeasure_map_flipCoord ϑ β r j₀]
      rw [lintegral_map (by fun_prop) (by fun_prop)]
    have hcoord_sq : ∫⁻ p, ENNReal.ofReal (‖(p.1 j₀) • col‖ ^ 2) ∂jointPriorMeasure ϑ β r =
        ENNReal.ofReal (‖col‖ ^ 2) *
          ∫⁻ t, ENNReal.ofReal t ∂TauCeti.Probability.generalizedGammaMeasure β r (ϑ j₀) := by
      have hsmul : ∀ p : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ),
          ENNReal.ofReal (‖(p.1 j₀) • col‖ ^ 2) =
            ENNReal.ofReal (‖col‖ ^ 2) * ENNReal.ofReal ((p.1 j₀) ^ 2) := fun p ↦ by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm ((p.1 j₀) ^ 2),
          ENNReal.ofReal_mul (sq_nonneg _)]
      simp_rw [hsmul]
      rw [lintegral_const_mul _ (by fun_prop), lintegral_coord_sq_jointPriorMeasure hβ hr hϑ j₀]
    have htwo : 2 * ∫⁻ p, ENNReal.ofReal
        (‖A.toEuclideanLin (restrictSupport (insert j₀ S) p.1)‖ ^ 2) ∂jointPriorMeasure ϑ β r =
        2 * (ENNReal.ofReal (‖col‖ ^ 2) *
            (∫⁻ t, ENNReal.ofReal t ∂TauCeti.Probability.generalizedGammaMeasure β r (ϑ j₀)) +
          ∫⁻ p, ENNReal.ofReal (‖A.toEuclideanLin (restrictSupport S p.1)‖ ^ 2)
            ∂jointPriorMeasure ϑ β r) := by
      rw [two_mul]; conv_lhs => arg 2; rw [← hflip_int]
      rw [← lintegral_add_left (by fun_prop)]
      have hpt : ∀ p, ENNReal.ofReal
          (‖A.toEuclideanLin (restrictSupport (insert j₀ S) p.1)‖ ^ 2) + ENNReal.ofReal
          (‖A.toEuclideanLin (restrictSupport (insert j₀ S) (flip p).1)‖ ^ 2) =
          2 * (ENNReal.ofReal (‖(p.1 j₀) • col‖ ^ 2) +
            ENNReal.ofReal (‖A.toEuclideanLin (restrictSupport S p.1)‖ ^ 2)) := fun p ↦ by
        have hfp : (flip p).1 j₀ = -(p.1 j₀) := by simp only [flip, ↓reduceIte]
        rw [hsplit p.1, hsplit (flip p).1, hfp, neg_smul, hflip_S p]
        exact ofReal_norm_add_sq_add_neg _ _
      rw [lintegral_congr hpt, lintegral_const_mul _ (by fun_prop),
        lintegral_add_left (by fun_prop), hcoord_sq]
    rw [(ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).mp htwo, ih, Finset.sum_insert hj₀]

private lemma lintegral_obs_norm_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {ϑ : Fin n → ℝ} {β r : ℝ} (hβ : 0 < β) (hr : r ≠ 0) (hϑ : ∀ j, 0 < ϑ j) (S : Finset (Fin n)) :
    ∫⁻ ω, ENNReal.ofReal (‖A.toEuclideanLin (restrictSupport S ω.1.1) + ω.2‖ ^ 2)
      ∂linearObsLaw m ϑ β r =
      (∑ j ∈ S, ENNReal.ofReal (‖WithLp.toLp 2 (fun i ↦ A i j)‖ ^ 2) *
        ∫⁻ t, ENNReal.ofReal t ∂TauCeti.Probability.generalizedGammaMeasure β r (ϑ j)) +
        (m : ℝ≥0∞) := by
  let _ := isProbabilityMeasure_jointPriorMeasure hβ hr hϑ
  rw [linearObsLaw_def, lintegral_prod _ (by fun_prop)]
  simp_rw [lintegral_norm_add_sq_stdGaussian]
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_norm_restrictSupport_sq A hβ hr hϑ S]

private lemma lintegral_noise_norm_sq {n : ℕ} (m : ℕ) {ϑ : Fin n → ℝ} {β r : ℝ}
    (hβ : 0 < β) (hr : r ≠ 0) (hϑ : ∀ j, 0 < ϑ j) :
    ∫⁻ ω, ENNReal.ofReal (‖ω.2‖ ^ 2) ∂linearObsLaw m ϑ β r = (m : ℝ≥0∞) := by
  let _ := isProbabilityMeasure_jointPriorMeasure hβ hr hϑ
  rw [linearObsLaw_def, lintegral_prod _ (by fun_prop)]
  simp_rw [lintegral_norm_sq_stdGaussian m]; rw [lintegral_const, measure_univ, mul_one]

private lemma lintegral_generalizedGamma_of_pos_shifted {β r ϑ₀ : ℝ}
    (hβ : 0 < β) (hr : r ≠ 0) (hϑ₀ : 0 < ϑ₀) (hmean : 0 < β + r⁻¹) :
    ∫⁻ t : ℝ, ENNReal.ofReal t ∂TauCeti.Probability.generalizedGammaMeasure β r ϑ₀ =
      ENNReal.ofReal (ϑ₀ * Real.Gamma (β + r⁻¹) / Real.Gamma β) := by
  have hint : Integrable (fun t : ℝ ↦ t) (TauCeti.Probability.generalizedGammaMeasure β r ϑ₀) :=
    (TauCeti.Probability.integrable_id_generalizedGammaMeasure_iff hβ hϑ₀).mpr hmean
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((TauCeti.Probability.ae_pos_generalizedGammaMeasure β r ϑ₀).mono fun _ ht ↦ ht.le),
    TauCeti.Probability.integral_id_generalizedGammaMeasure hβ hr hϑ₀ hmean]

/-- Consistency between `linearModelSNRENNReal` and closed-form real SNR when $\beta + r^{-1} > 0$.
-/
private lemma linearModelSNRENNReal_closedForm {m n : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin n) ℝ) {ϑ : Fin n → ℝ} {β r : ℝ}
    (hβ : 0 < β) (hr : r ≠ 0) (hϑ : ∀ j, 0 < ϑ j) (hmean : 0 < β + r⁻¹) (S : Finset (Fin n)) :
    linearModelSNRENNReal A ϑ β r S =
      ENNReal.ofReal (1 + (Real.Gamma (β + r⁻¹) / ((m : ℝ) * Real.Gamma β)) *
        ∑ j ∈ S, ϑ j * ‖WithLp.toLp 2 (fun i ↦ A i j)‖ ^ 2) := by
  have hterm_nn : ∀ j : Fin n, 0 ≤ ϑ j * Real.Gamma (β + r⁻¹) / Real.Gamma β := fun j ↦
    div_nonneg (mul_nonneg (hϑ j).le (Real.Gamma_pos_of_pos hmean).le)
      (Real.Gamma_pos_of_pos hβ).le
  rw [linearModelSNRENNReal_def, lintegral_obs_norm_sq A hβ hr hϑ S,
    lintegral_noise_norm_sq m hβ hr hϑ]
  simp_rw [lintegral_generalizedGamma_of_pos_shifted hβ hr (hϑ _) hmean]
  have hsum_eq :
      (∑ j ∈ S, ENNReal.ofReal (‖WithLp.toLp 2 (fun i ↦ A i j)‖ ^ 2) *
          ENNReal.ofReal (ϑ j * Real.Gamma (β + r⁻¹) / Real.Gamma β)) =
        ENNReal.ofReal (∑ j ∈ S, ‖WithLp.toLp 2 (fun i ↦ A i j)‖ ^ 2 *
          (ϑ j * Real.Gamma (β + r⁻¹) / Real.Gamma β)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (hterm_nn j)]
    exact Finset.sum_congr rfl fun j _ ↦ (ENNReal.ofReal_mul (sq_nonneg _)).symm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [hsum_eq, ← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_add
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (hterm_nn j)) hm_pos.le,
    ← ENNReal.ofReal_div_of_pos hm_pos]
  congr 1
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hGamma_ne : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hsum_rewrite :
      (∑ j ∈ S, ‖WithLp.toLp 2 (fun i ↦ A i j)‖ ^ 2 *
          (ϑ j * Real.Gamma (β + r⁻¹) / Real.Gamma β)) =
        (Real.Gamma (β + r⁻¹) / Real.Gamma β) *
          ∑ j ∈ S, ϑ j * ‖WithLp.toLp 2 (fun i ↦ A i j)‖ ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum_rewrite]; set G₂ := Real.Gamma (β + r⁻¹); field_simp [hm_ne, hGamma_ne]; ring

/-- **Closed-form SNR formula**: for $m > 0$, $\beta > 0$, $r \neq 0$, $\vartheta_j > 0$, and
finite hyperprior mean $\beta + r^{-1} > 0$,
$\mathrm{SNR}_S = 1 + \frac{\Gamma(\beta + r^{-1})}{m\,\Gamma(\beta)} \sum_{j \in S}
\vartheta_j \|a^{(j)}\|^2$. -/
theorem linearModelSNR_eq {m n : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ)
    {ϑ : Fin n → ℝ} {β r : ℝ} (hβ : 0 < β) (hr : r ≠ 0) (hϑ : ∀ j, 0 < ϑ j)
    (hmean : 0 < β + r⁻¹) (S : Finset (Fin n)) :
    linearModelSNR A ϑ β r S =
      1 + (Real.Gamma (β + r⁻¹) / ((m : ℝ) * Real.Gamma β)) *
        ∑ j ∈ S, ϑ j * ‖WithLp.toLp 2 (fun i ↦ A i j)‖ ^ 2 := by
  have hnum_lt :
      (∫⁻ ω, ENNReal.ofReal (‖A.toEuclideanLin (restrictSupport S ω.1.1) + ω.2‖ ^ 2)
          ∂linearObsLaw m ϑ β r) < ⊤ := by
    rw [lintegral_obs_norm_sq A hβ hr hϑ S]
    simp_rw [lintegral_generalizedGamma_of_pos_shifted hβ hr (hϑ _) hmean]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.sum_lt_top.mpr fun _ _ ↦
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top, ENNReal.natCast_lt_top m⟩
  have hden_lint := lintegral_noise_norm_sq m hβ hr hϑ
  have hnum_int : Integrable
      (fun ω : (EuclideanSpace ℝ (Fin n) × (Fin n → ℝ)) × EuclideanSpace ℝ (Fin m) ↦
        ‖A.toEuclideanLin (restrictSupport S ω.1.1) + ω.2‖ ^ 2) (linearObsLaw m ϑ β r) :=
    ⟨(by fun_prop : Measurable _).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)).mpr hnum_lt⟩
  have hden_int : Integrable
      (fun ω : (EuclideanSpace ℝ (Fin n) × (Fin n → ℝ)) × EuclideanSpace ℝ (Fin m) ↦ ‖ω.2‖ ^ 2)
      (linearObsLaw m ϑ β r) :=
    ⟨(by fun_prop : Measurable _).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)).mpr
        (hden_lint ▸ ENNReal.natCast_lt_top m)⟩
  have hcf := congrArg ENNReal.toReal (linearModelSNRENNReal_closedForm hm A hβ hr hϑ hmean S)
  have hrhs_nn : 0 ≤ 1 + (Real.Gamma (β + r⁻¹) / ((m : ℝ) * Real.Gamma β)) *
      ∑ j ∈ S, ϑ j * ‖WithLp.toLp 2 (fun i ↦ A i j)‖ ^ 2 :=
    add_nonneg zero_le_one (mul_nonneg (div_nonneg (Real.Gamma_pos_of_pos hmean).le
      (mul_nonneg (Nat.cast_nonneg m) (Real.Gamma_pos_of_pos hβ).le))
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hϑ j).le (sq_nonneg _)))
  rw [ENNReal.toReal_ofReal hrhs_nn, linearModelSNRENNReal_def, ENNReal.toReal_div,
    ← ofReal_integral_eq_lintegral_ofReal hnum_int (ae_of_all _ fun _ ↦ sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hden_int (ae_of_all _ fun _ ↦ sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] at hcf
  exact hcf

/-- Consistency between `linearModelSNRENNReal` and `linearModelSNR` when $\beta + r^{-1} > 0$. -/
theorem linearModelSNRENNReal_eq_ofReal {m n : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ)
    {ϑ : Fin n → ℝ} {β r : ℝ} (hβ : 0 < β) (hr : r ≠ 0) (hϑ : ∀ j, 0 < ϑ j)
    (hmean : 0 < β + r⁻¹) (S : Finset (Fin n)) :
    linearModelSNRENNReal A ϑ β r S = ENNReal.ofReal (linearModelSNR A ϑ β r S) := by
  rw [linearModelSNR_eq hm A hβ hr hϑ hmean S]
  exact linearModelSNRENNReal_closedForm hm A hβ hr hϑ hmean S

/-- SNR-exchangeability predicate: subsets $S, S' \subseteq \{1, \dots, n\}$ of equal cardinality
have equal support-restricted signal-to-noise ratio. -/
def IsSNRExchangeable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ϑ : Fin n → ℝ) (β r : ℝ) : Prop :=
  ∀ S S' : Finset (Fin n), S.card = S'.card →
    linearModelSNR A ϑ β r S = linearModelSNR A ϑ β r S'

/-- Defining equivalence for `IsSNRExchangeable`. -/
theorem isSNRExchangeable_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ϑ : Fin n → ℝ) (β r : ℝ) :
    IsSNRExchangeable A ϑ β r ↔
      ∀ S S' : Finset (Fin n), S.card = S'.card →
        linearModelSNR A ϑ β r S = linearModelSNR A ϑ β r S' := by rfl

/-- Unfolding simp/grind equivalence for `IsSNRExchangeable`. -/
@[simp, grind =]
theorem isSNRExchangeable_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {ϑ : Fin n → ℝ} {β r : ℝ} :
    IsSNRExchangeable A ϑ β r ↔
      ∀ S S' : Finset (Fin n), S.card = S'.card →
        linearModelSNR A ϑ β r S = linearModelSNR A ϑ β r S' := by rfl

private lemma colNorm_pos_of_ne_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {j : Fin n}
    (hj : (fun i ↦ A i j) ≠ 0) : 0 < ‖WithLp.toLp 2 (fun i ↦ A i j)‖ :=
  norm_pos_iff.mpr fun h0 ↦ hj (funext fun i ↦ congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) h0)

private lemma colNorm_sq_pos_of_ne_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {j : Fin n}
    (hj : (fun i ↦ A i j) ≠ 0) : 0 < ‖WithLp.toLp 2 (fun i ↦ A i j)‖ ^ 2 :=
  sq_pos_of_pos (colNorm_pos_of_ne_zero hj)

/-- **Characterization of SNR-exchangeability**: for $m, n > 0$, $\beta > 0$, $r \neq 0$,
$\beta + r^{-1} > 0$, $\vartheta_j > 0$, and nonzero columns of $A$, `IsSNRExchangeable A ϑ β r`
holds if and only if $\vartheta_j = C / \|a^{(j)}\|^2$ for a single constant $C > 0$. -/
theorem isSNRExchangeable_iff_exists_pos_vartheta_eq_div_colNorm_sq {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) {A : Matrix (Fin m) (Fin n) ℝ}
    {ϑ : Fin n → ℝ} {β r : ℝ} (hβ : 0 < β) (hr : r ≠ 0) (hmean : 0 < β + r⁻¹)
    (hϑ : ∀ j, 0 < ϑ j) (hA : ∀ j, (fun i ↦ A i j) ≠ 0) :
    IsSNRExchangeable A ϑ β r ↔
      ∃ C > 0, ∀ j : Fin n, ϑ j = C / ‖WithLp.toLp 2 (fun i ↦ A i j)‖ ^ 2 := by
  have hκ_pos : 0 < Real.Gamma (β + r⁻¹) / ((m : ℝ) * Real.Gamma β) :=
    div_pos (Real.Gamma_pos_of_pos hmean)
      (mul_pos (Nat.cast_pos.mpr hm) (Real.Gamma_pos_of_pos hβ))
  constructor
  · intro hEx
    let j₀ : Fin n := ⟨0, hn⟩
    refine ⟨ϑ j₀ * ‖WithLp.toLp 2 (fun i ↦ A i j₀)‖ ^ 2,
      mul_pos (hϑ j₀) (colNorm_sq_pos_of_ne_zero (hA j₀)), fun j ↦ ?_⟩
    have hsnr := hEx {j} {j₀} (by simp)
    rw [linearModelSNR_eq hm A hβ hr hϑ hmean {j},
      linearModelSNR_eq hm A hβ hr hϑ hmean {j₀}] at hsnr
    simp only [Finset.sum_singleton] at hsnr
    exact eq_div_of_mul_eq (colNorm_sq_pos_of_ne_zero (hA j)).ne'
      (mul_left_cancel₀ hκ_pos.ne' (add_left_cancel hsnr))
  · rintro ⟨C, _, hC⟩ S S' hcard
    rw [linearModelSNR_eq hm A hβ hr hϑ hmean S, linearModelSNR_eq hm A hβ hr hϑ hmean S']
    have hterm : ∀ j : Fin n, ϑ j * ‖WithLp.toLp 2 (fun i ↦ A i j)‖ ^ 2 = C := fun j ↦ by
      rw [hC j, div_mul_cancel₀ _ (colNorm_sq_pos_of_ne_zero (hA j)).ne']
    simp [hterm, hcard]

/-- Explicit identification of the SNR-exchangeability proportionality constant $C$ in terms of
`linearModelSNR A ϑ β r Finset.univ`. -/
theorem eq_snr_scaling_const_of_forall_vartheta_eq {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) {A : Matrix (Fin m) (Fin n) ℝ}
    {ϑ : Fin n → ℝ} {β r C : ℝ} (hβ : 0 < β) (hr : r ≠ 0) (hmean : 0 < β + r⁻¹)
    (hϑ : ∀ j, 0 < ϑ j) (hA : ∀ j, (fun i ↦ A i j) ≠ 0)
    (hC : ∀ j : Fin n, ϑ j = C / ‖WithLp.toLp 2 (fun i ↦ A i j)‖ ^ 2) :
    C = (linearModelSNR A ϑ β r Finset.univ - 1) * (m : ℝ) * Real.Gamma β /
      ((n : ℝ) * Real.Gamma (β + r⁻¹)) := by
  have hsnr := linearModelSNR_eq hm A hβ hr hϑ hmean Finset.univ
  have hterm : ∀ j : Fin n, ϑ j * ‖WithLp.toLp 2 (fun i ↦ A i j)‖ ^ 2 = C := fun j ↦ by
    rw [hC j, div_mul_cancel₀ _ (colNorm_sq_pos_of_ne_zero (hA j)).ne']
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsnr
  rw [hsnr]; set G₂ := Real.Gamma (β + r⁻¹); have hG₂ : G₂ ≠ 0 := (Real.Gamma_pos_of_pos hmean).ne'
  field_simp [Nat.cast_ne_zero.mpr hm.ne', Nat.cast_ne_zero.mpr hn.ne',
    (Real.Gamma_pos_of_pos hβ).ne', hG₂]; ring

/-- Direct closed-form expression for $\vartheta_j$ under `IsSNRExchangeable`. -/
theorem vartheta_eq_explicit_of_isSNRExchangeable {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) {A : Matrix (Fin m) (Fin n) ℝ}
    {ϑ : Fin n → ℝ} {β r : ℝ} (hβ : 0 < β) (hr : r ≠ 0) (hmean : 0 < β + r⁻¹)
    (hϑ : ∀ j, 0 < ϑ j) (hA : ∀ j, (fun i ↦ A i j) ≠ 0)
    (hEx : IsSNRExchangeable A ϑ β r) (j : Fin n) :
    ϑ j = ((linearModelSNR A ϑ β r Finset.univ - 1) * (m : ℝ) * Real.Gamma β /
        ((n : ℝ) * Real.Gamma (β + r⁻¹))) / ‖WithLp.toLp 2 (fun i ↦ A i j)‖ ^ 2 := by
  obtain ⟨C, _, hC⟩ :=
    (isSNRExchangeable_iff_exists_pos_vartheta_eq_div_colNorm_sq hm hn hβ hr hmean hϑ hA).mp hEx
  rw [← eq_snr_scaling_const_of_forall_vartheta_eq hm hn hβ hr hmean hϑ hA hC, hC j]

/-- Under the SNR-exchangeable scaling $\vartheta_j = C / \|a^{(j)}\|^2$ ($C \ge 0$), every column
of $A D_\vartheta^{1/2}$ has Euclidean norm $\sqrt{C}$. -/
theorem norm_col_mul_diagonal_sqrt_eq_sqrt {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {ϑ : Fin n → ℝ} {C : ℝ} (hC_nn : 0 ≤ C) (hA : ∀ j, (fun i ↦ A i j) ≠ 0)
    (hC : ∀ j : Fin n, ϑ j = C / ‖WithLp.toLp 2 (fun i ↦ A i j)‖ ^ 2) (j : Fin n) :
    ‖WithLp.toLp 2 (fun i ↦ (A * Matrix.diagonal (fun k ↦ √(ϑ k))) i j)‖ = √C := by
  have hcol_eq :
      WithLp.toLp 2 (fun i ↦ (A * Matrix.diagonal (fun k ↦ √(ϑ k))) i j) =
        √(ϑ j) • WithLp.toLp 2 (fun i ↦ A i j) := by ext i; simp [Matrix.mul_diagonal, mul_comm]
  have hnorm_pos : 0 < ‖WithLp.toLp 2 (fun i ↦ A i j)‖ := colNorm_pos_of_ne_zero (hA j)
  rw [hcol_eq, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), hC j,
    Real.sqrt_div hC_nn, Real.sqrt_sq hnorm_pos.le, div_mul_cancel₀ _ hnorm_pos.ne']

/-! ### Contrast with coordinate prior exchangeability -/

/-- Coordinate permutation on `EuclideanSpace ℝ (Fin n)`. -/
def permEuclidean {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ x (σ j))

/-- Marginal prior measure of $X \in \mathbb{R}^n$ before non-dimensionalization. -/
def priorMarginalX {n : ℕ} (ϑ : Fin n → ℝ) (β r : ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (jointPriorMeasure ϑ β r).map Prod.fst

/-- Coordinate exchangeability of the prior marginal law of $X$. -/
def IsPriorExchangeable {n : ℕ} (ϑ : Fin n → ℝ) (β r : ℝ) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), (priorMarginalX ϑ β r).map (permEuclidean σ) = priorMarginalX ϑ β r

/-- Constant scale parameters $\vartheta_j = \vartheta_0$ yield a coordinate-exchangeable prior
marginal for $X$. -/
theorem isPriorExchangeable_const {n : ℕ} (ϑ₀ β r : ℝ) :
    IsPriorExchangeable (fun _ : Fin n ↦ ϑ₀) β r := fun σ ↦ by
  rw [priorMarginalX, jointPriorMeasure_def,
    Measure.map_map measurable_fst (pairPiEquiv n).measurable,
    Measure.map_map (by unfold permEuclidean; fun_prop) (by fun_prop)]
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ × ℝ) σ.symm
  have he : ∀ (z : Fin n → ℝ × ℝ) (j : Fin n), e z j = z (σ j) := fun z j ↦ by
    simpa [e, MeasurableEquiv.coe_piCongrLeft] using
      Equiv.piCongrLeft_apply_apply (P := fun _ : Fin n ↦ ℝ × ℝ) (e := σ.symm) z (σ j)
  rw [show permEuclidean σ ∘ (Prod.fst ∘ pairPiEquiv n) = (Prod.fst ∘ pairPiEquiv n) ∘ ⇑e by
      ext z j; simp [permEuclidean, he], ← Measure.map_map (by fun_prop) e.measurable,
    Measure.pi_map_piCongrLeft σ.symm (fun _ : Fin n ↦ coordPriorMeasure ϑ₀ β r)]

/-- When all columns of $A$ have equal Euclidean norm, constant $\vartheta_j = \vartheta_0$
satisfies `IsSNRExchangeable`. -/
theorem isSNRExchangeable_const_of_colNorm_eq {m n : ℕ} (hm : 0 < m)
    {A : Matrix (Fin m) (Fin n) ℝ} (hcol : ∀ j k : Fin n,
      ‖WithLp.toLp 2 (fun i ↦ A i j)‖ = ‖WithLp.toLp 2 (fun i ↦ A i k)‖)
    {ϑ₀ β r : ℝ} (hβ : 0 < β) (hr : r ≠ 0) (hϑ₀ : 0 < ϑ₀) (hmean : 0 < β + r⁻¹) :
    IsSNRExchangeable A (fun _ : Fin n ↦ ϑ₀) β r := fun S S' hcard ↦ by
  cases n with
  | zero => rw [Subsingleton.elim S S']
  | succ n' =>
    rw [linearModelSNR_eq hm A hβ hr (fun _ ↦ hϑ₀) hmean S,
      linearModelSNR_eq hm A hβ hr (fun _ ↦ hϑ₀) hmean S']
    simp [fun j ↦ hcol j 0, hcard]

/-- On `Fin 2`, prior coordinate exchangeability (constant $\vartheta$) does **not** imply
`IsSNRExchangeable` for distinct column norms, and `IsSNRExchangeable` does **not** imply equal
$\vartheta_j$ or `IsPriorExchangeable`. -/
theorem exists_priorExchangeable_and_snrExchangeable_contrast :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (ϑ_const ϑ_snr : Fin 2 → ℝ) (β r : ℝ),
      0 < β ∧ r ≠ 0 ∧ 0 < β + r⁻¹ ∧
      (∀ j, 0 < ϑ_const j) ∧ (∀ j, 0 < ϑ_snr j) ∧ (∀ j, (fun i ↦ A i j) ≠ 0) ∧
      (IsPriorExchangeable ϑ_const β r ∧ ¬ IsSNRExchangeable A ϑ_const β r) ∧
      (IsSNRExchangeable A ϑ_snr β r ∧ ϑ_snr 0 ≠ ϑ_snr 1 ∧ ¬ IsPriorExchangeable ϑ_snr β r) := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 2]]
  let ϑ_snr : Fin 2 → ℝ := ![1, 1 / 4]
  have hβ : (0 : ℝ) < 2 := by norm_num
  have hmean : (0 : ℝ) < 2 + (1 : ℝ)⁻¹ := by norm_num
  have h0 : ‖WithLp.toLp 2 (fun i : Fin 1 ↦ A i 0)‖ ^ 2 = 1 := by
    simp [EuclideanSpace.norm_sq_eq, A]
  have h1 : ‖WithLp.toLp 2 (fun i : Fin 1 ↦ A i 1)‖ ^ 2 = 4 := by
    simp [EuclideanSpace.norm_sq_eq, A]; norm_num
  have hϑ_pos : ∀ j : Fin 2, 0 < ϑ_snr j := fun j ↦ by fin_cases j <;> simp [ϑ_snr]
  have hA_nz : ∀ j : Fin 2, (fun i : Fin 1 ↦ A i j) ≠ 0 := fun j ↦ by
    fin_cases j <;> intro h <;> have hc := congrFun h 0 <;> simp [A] at hc
  refine ⟨A, fun _ ↦ 1, ϑ_snr, 2, 1, hβ, one_ne_zero, hmean, fun _ ↦ zero_lt_one, hϑ_pos, hA_nz,
    ⟨isPriorExchangeable_const 1 2 1, fun hEx ↦ ?_⟩, ?_⟩
  · obtain ⟨C, _, hC⟩ := (isSNRExchangeable_iff_exists_pos_vartheta_eq_div_colNorm_sq
      zero_lt_one (by decide) hβ one_ne_zero hmean (fun _ ↦ zero_lt_one) hA_nz).mp hEx
    have hc0 := hC 0; rw [h0] at hc0; have hc1 := hC 1; rw [h1] at hc1; linarith
  · have hEx : IsSNRExchangeable A ϑ_snr 2 1 :=
      (isSNRExchangeable_iff_exists_pos_vartheta_eq_div_colNorm_sq
        zero_lt_one (by decide) hβ one_ne_zero hmean hϑ_pos hA_nz).mpr
        ⟨1, zero_lt_one, fun j ↦ by fin_cases j <;> simp [ϑ_snr, h0, h1]⟩
    refine ⟨hEx, by simp [ϑ_snr], fun hPEx ↦ ?_⟩
    have hlhs : (∫⁻ x, ENNReal.ofReal ((x 0) ^ 2)
        ∂(priorMarginalX ϑ_snr 2 1).map (permEuclidean (Equiv.swap 0 1))) =
        ENNReal.ofReal (ϑ_snr 1 * Real.Gamma (2 + (1 : ℝ)⁻¹) / Real.Gamma 2) := by
      rw [lintegral_map (by fun_prop) (by unfold permEuclidean; fun_prop), priorMarginalX,
        lintegral_map (by unfold permEuclidean; fun_prop) measurable_fst]
      have h1_lint := (lintegral_coord_sq_jointPriorMeasure hβ one_ne_zero hϑ_pos 1).trans
        (lintegral_generalizedGamma_of_pos_shifted hβ one_ne_zero (hϑ_pos 1) hmean)
      simpa [permEuclidean] using h1_lint
    have hrhs : (∫⁻ x, ENNReal.ofReal ((x 0) ^ 2) ∂priorMarginalX ϑ_snr 2 1) =
        ENNReal.ofReal (ϑ_snr 0 * Real.Gamma (2 + (1 : ℝ)⁻¹) / Real.Gamma 2) := by
      rw [priorMarginalX, lintegral_map (by fun_prop) measurable_fst]
      exact (lintegral_coord_sq_jointPriorMeasure hβ one_ne_zero hϑ_pos 0).trans
        (lintegral_generalizedGamma_of_pos_shifted hβ one_ne_zero (hϑ_pos 0) hmean)
    rw [hPEx (Equiv.swap 0 1), hrhs] at hlhs
    have hG3 := Real.Gamma_pos_of_pos hmean; have hG2 := Real.Gamma_pos_of_pos hβ
    have hreal := congrArg ENNReal.toReal hlhs
    rw [ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (hϑ_pos 0).le hG3.le) hG2.le),
      ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (hϑ_pos 1).le hG3.le) hG2.le)] at hreal
    have heq01 := mul_right_cancel₀ hG3.ne' ((div_left_inj₀ hG2.ne').mp hreal)
    simp [ϑ_snr] at heq01

/-! ### Source erratum: infinite-mean hyperprior regime ($\beta + r^{-1} \le 0$) -/

/-- When $\beta + r^{-1} \le 0$ (with $m > 0$, $\beta > 0$, $r \neq 0$, $\vartheta_j > 0$, and
nonzero columns of $A$), `linearModelSNRENNReal A ϑ β r S` equals `1` on `∅` and `⊤` on every
nonempty support `S`. -/
theorem linearModelSNRENNReal_of_nonpos_shifted_shape {m n : ℕ} (hm : 0 < m)
    {A : Matrix (Fin m) (Fin n) ℝ} {ϑ : Fin n → ℝ} {β r : ℝ}
    (hβ : 0 < β) (hr : r ≠ 0) (hϑ : ∀ j, 0 < ϑ j)
    (hA : ∀ j, (fun i ↦ A i j) ≠ 0) (hinf : β + r⁻¹ ≤ 0) (S : Finset (Fin n)) :
    linearModelSNRENNReal A ϑ β r S = if S = ∅ then 1 else ⊤ := by
  rw [linearModelSNRENNReal_def, lintegral_obs_norm_sq A hβ hr hϑ S,
    lintegral_noise_norm_sq m hβ hr hϑ]
  have hm_ne_top : (m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top m
  split_ifs with hS
  · subst hS; simp [ENNReal.div_self (Nat.cast_ne_zero.mpr hm.ne') hm_ne_top]
  · obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    have hnot_int : ¬ Integrable (fun t : ℝ ↦ t)
        (TauCeti.Probability.generalizedGammaMeasure β r (ϑ j₀)) := by
      change ¬ Integrable id _
      rw [TauCeti.Probability.integrable_id_generalizedGammaMeasure_iff hβ (hϑ j₀)]; linarith
    have hnn :=
      (TauCeti.Probability.ae_pos_generalizedGammaMeasure β r (ϑ j₀)).mono fun _ ht ↦ ht.le
    have hlint_top : (∫⁻ t, ENNReal.ofReal t
        ∂TauCeti.Probability.generalizedGammaMeasure β r (ϑ j₀)) = ⊤ := by
      by_contra hne
      exact hnot_int ⟨measurable_id.aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal hnn).mpr (lt_top_iff_ne_top.mpr hne)⟩
    let g (j : Fin n) : ℝ≥0∞ := ENNReal.ofReal (‖WithLp.toLp 2 (fun i ↦ A i j)‖ ^ 2) *
      ∫⁻ t, ENNReal.ofReal t ∂TauCeti.Probability.generalizedGammaMeasure β r (ϑ j)
    have hterm_top : g j₀ = ⊤ := by
      dsimp [g]; rw [hlint_top,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (colNorm_sq_pos_of_ne_zero (hA j₀))).ne']
    have hsum_top : ∑ j ∈ S, g j = ⊤ :=
      eq_top_iff.mpr (hterm_top ▸ Finset.single_le_sum (f := g) (fun _ _ ↦ zero_le) hj₀)
    rw [hsum_top, top_add, ENNReal.top_div_of_lt_top hm_ne_top.lt_top]

/-- **Counterexample in the infinite-mean inverse-gamma regime**: at $m = 1$, $n = 2$, $r = -1$,
$\beta = 1/2$, $\vartheta = (1, 1)$, and $A = [1, 2]$, `linearModelSNRENNReal A ϑ β r` equals `1`
on `∅` and `⊤` on every nonempty subset, yet no $C \in \mathbb{R}$ satisfies
$\vartheta_j = C / \|a^{(j)}\|^2$. -/
theorem exists_infinite_mean_snrENNReal_counterexample :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 2]]
    let ϑ : Fin 2 → ℝ := ![1, 1]
    let β : ℝ := 1 / 2
    let r : ℝ := -1
    0 < β ∧ r ≠ 0 ∧ (∀ j, 0 < ϑ j) ∧ (∀ j, (fun i ↦ A i j) ≠ 0) ∧ β + r⁻¹ ≤ 0 ∧
      linearModelSNRENNReal A ϑ β r ∅ = 1 ∧
      (∀ S : Finset (Fin 2), S.Nonempty → linearModelSNRENNReal A ϑ β r S = ⊤) ∧
      (∀ S S' : Finset (Fin 2), S.card = S'.card →
        linearModelSNRENNReal A ϑ β r S = linearModelSNRENNReal A ϑ β r S') ∧
      ¬ ∃ C : ℝ, ∀ j : Fin 2, ϑ j = C / ‖WithLp.toLp 2 (fun i ↦ A i j)‖ ^ 2 := by
  dsimp only
  have hβ : (0 : ℝ) < 1 / 2 := by norm_num
  have hr : (-1 : ℝ) ≠ 0 := by norm_num
  have hϑ : ∀ j : Fin 2, (0 : ℝ) < (![1, 1] : Fin 2 → ℝ) j := fun j ↦ by fin_cases j <;> simp
  have hA : ∀ j : Fin 2, (fun i : Fin 1 ↦ Matrix.of ![![1, (2 : ℝ)]] i j) ≠ 0 := fun j ↦ by
    fin_cases j <;> intro h <;> have hc := congrFun h 0 <;> simp at hc
  have hinf : (1 / 2 : ℝ) + (-1 : ℝ)⁻¹ ≤ 0 := by norm_num
  have hformula := fun S : Finset (Fin 2) ↦
    linearModelSNRENNReal_of_nonpos_shifted_shape zero_lt_one hβ hr hϑ hA hinf S
  refine ⟨hβ, hr, hϑ, hA, hinf, by rw [hformula ∅]; simp,
    fun S hS ↦ by rw [hformula S]; simp [hS.ne_empty], fun S S' hcard ↦ ?_, ?_⟩
  · rw [hformula S, hformula S']
    have hempty : (S = ∅) ↔ (S' = ∅) := by rw [← Finset.card_eq_zero, ← Finset.card_eq_zero, hcard]
    by_cases hS : S = ∅ <;> simp [hS, hempty.mp, mt hempty.mpr]
  · rintro ⟨C, hC⟩
    have hn0 : ‖WithLp.toLp 2 (fun i : Fin 1 ↦ Matrix.of ![![1, (2 : ℝ)]] i 0)‖ ^ 2 = 1 := by
      simp [EuclideanSpace.norm_sq_eq]
    have hn1 : ‖WithLp.toLp 2 (fun i : Fin 1 ↦ Matrix.of ![![1, (2 : ℝ)]] i 1)‖ ^ 2 = 4 := by
      simp [EuclideanSpace.norm_sq_eq]; norm_num
    have hc0 := hC 0; rw [hn0] at hc0; have hc1 := hC 1; rw [hn1] at hc1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc0 hc1
    linarith

end Papers.arxiv_2303_16988
