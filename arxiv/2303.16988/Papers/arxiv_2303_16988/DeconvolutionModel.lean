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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Distributions.GeneralizedGamma.Moments
public import Papers.arxiv_2303_16988.HierarchicalModel

import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# One-Dimensional Gaussian Deconvolution, Whitened Increment Representation, and Sample Diagnostics

This module formalizes under standard Lean axioms the one-dimensional Gaussian deconvolution
benchmark problem, its piecewise-constant and quadrature discretizations, the backward
finite-difference sparsity operator $\mathsf{L}$ and cumulative-sum inverse $\mathsf{L}^{-1}$, the
noise-whitened linear reduction and resulting non-uniform column sensitivity, and the empirical
MCMC autocorrelation, $\delta$-compressibility, and Gamma mean-plus-one-standard-deviation
threshold from Section 4 of Calvetti and Somersalo (`arXiv:2303.16988`).

## Main declarations

* `Papers.arxiv_2303_16988.gaussianConvKernel`, `continuousConvForward`,
  `piecewiseConstConvMatrix`, `quadratureConvMatrix`, `everySixthNodeIndex`,
  `piecewiseConstSignal`, `continuousConvForward_piecewiseConstSignal`: the one-dimensional
  Gaussian convolution kernel $a(t) = A_0 \exp(-t^2 / (2 w^2))$, continuous observation operator on
  $[0, 1]$, cell-integrated and node-quadrature discretization matrices, every-sixth-node
  subsampling map, and exact reduction of the continuous integral forward model on
  piecewise-constant signals.
* `Papers.arxiv_2303_16988.finiteDiffMatrix`, `cumsumMatrix`, `finiteDiffMatrix_mul_cumsumMatrix`,
  `cumsumMatrix_mul_finiteDiffMatrix`, `det_finiteDiffMatrix`, `inv_finiteDiffMatrix`,
  `toEuclideanLin_finiteDiffMatrix_eq_iff`: the lower-bidiagonal backward finite-difference matrix
  $\mathsf{L}$ with implicit homogeneous boundary condition $z_0 = 0$ and its exact unit-triangular
  cumulative-sum inverse $\mathsf{L}^{-1}$.
* `Papers.arxiv_2303_16988.whitenedData`, `whitenedDeconvMatrix`,
  `whitenedData_eq_whitenedDeconvMatrix_add`, `map_inv_smul_multivariateGaussian_sq_smul_one`,
  `whitenedDeconvMatrix_colNorm_strictAnti`,
  `not_isSNRExchangeable_whitenedDeconvMatrix_const`,
  `isSNRExchangeable_whitenedDeconvMatrix_inv_colNorm_sq`: reduction of $b = \mathsf{A} z +
  \varepsilon$ with $\varepsilon \sim \mathcal{N}(0, \sigma^2 I_m)$ and $\mathsf{L} z = x$ to unit
  white noise $\widehat{b} = \widehat{\mathsf{A}} x + e$, strict decrease of the column norms of
  $\widehat{\mathsf{A}} = \sigma^{-1} \mathsf{A} \mathsf{L}^{-1}$ for any entrywise positive
  forward matrix $\mathsf{A}$, and failure of constant hyperparameter $\vartheta$ to achieve
  `IsSNRExchangeable`.
* `Papers.arxiv_2303_16988.sampleMean`, `sampleL2Norm`, `sampleAutocorr`,
  `deltaCompressibility`, `gammaThreshold`, `integral_id_gammaHyperprior`,
  `variance_id_gammaHyperprior`, `stdDev_gammaHyperprior`,
  `mean_add_stdDev_gammaHyperprior_eq_gammaThreshold`: empirical sample autocorrelation
  $C(x)(\ell)$, the $\delta$-compressibility functional $\|\theta\|_{0, \delta}$, and derivation of
  the Gamma threshold $\delta = \beta_1 \vartheta + \sqrt{\beta_1}\,\vartheta$ from the mean and
  variance of `TauCeti.Probability.generalizedGammaMeasure β₁ 1 ϑ`.

## Source correspondence

* Section 4.1, Eq. `\label{forward model}` (`UQ_hypermodels_final_Submission_Arxiv2.tex`,
  lines 382–394): `gaussianConvKernel`, `continuousConvForward`, `piecewiseConstConvMatrix`,
  `quadratureConvMatrix`, `everySixthNodeIndex`, `subsampledObsNodes`, `piecewiseConstSignal`,
  `continuousConvForward_piecewiseConstSignal`, `piecewiseConstConvMatrix_entry_pos`,
  `quadratureConvMatrix_entry_pos`.
* Section 4.1, Eq. `\label{linear}` (`UQ_hypermodels_final_Submission_Arxiv2.tex`, lines 395–413):
  `finiteDiffMatrix`, `cumsumMatrix`, `finiteDiffMatrix_mul_cumsumMatrix`,
  `cumsumMatrix_mul_finiteDiffMatrix`, `det_finiteDiffMatrix`, `inv_finiteDiffMatrix`,
  `toEuclideanLin_finiteDiffMatrix_eq_iff`, `whitenedData`, `whitenedDeconvMatrix`,
  `whitenedData_eq_whitenedDeconvMatrix_add`, `map_inv_smul_multivariateGaussian_sq_smul_one`,
  `hasLaw_inv_smul_stdGaussian`, `whitenedDeconvMatrix_colNorm_strictAnti`,
  `not_isSNRExchangeable_whitenedDeconvMatrix_const`,
  `isSNRExchangeable_whitenedDeconvMatrix_inv_colNorm_sq`, `deconv_benchmark_128_22_properties`.
* Section 4.3, Eq. `\label{threshold}` (`UQ_hypermodels_final_Submission_Arxiv2.tex`,
  lines 510–518 and 665–679): `sampleMean`, `sampleL2Norm`, `sampleAutocorr`,
  `sampleAutocorr_zero`, `sampleAutocorr_zero_nonneg`, `sampleAutocorr_eq_zero_of_two_mul_ge`,
  `deltaCompressibility`, `deltaCompressibility_le`, `deltaCompressibility_antitone`,
  `deltaCompressibility_const_mul`, `deltaCompressibility_eq_support_card`, `gammaThreshold`,
  `integral_id_gammaHyperprior`, `variance_id_gammaHyperprior`, `stdDev_gammaHyperprior`,
  `mean_add_stdDev_gammaHyperprior_eq_gammaThreshold`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Matrix

namespace Papers.arxiv_2303_16988

/-! ### Section 4.1: One-dimensional Gaussian convolution kernel and continuous forward map -/

/-- One-dimensional Gaussian convolution kernel
$a(t) = A_0 \exp(-t^2 / (2 w^2))$ with amplitude $A_0$ and width $w$. -/
def gaussianConvKernel (A₀ w t : ℝ) : ℝ := A₀ * Real.exp (-t ^ 2 / (2 * w ^ 2))

/-- Defining formula for `gaussianConvKernel`. -/
theorem gaussianConvKernel_def (A₀ w : ℝ) :
    gaussianConvKernel A₀ w = fun t ↦ A₀ * Real.exp (-t ^ 2 / (2 * w ^ 2)) := by rfl

/-- Pointwise evaluation of `gaussianConvKernel`. -/
@[simp, grind =]
theorem gaussianConvKernel_apply (A₀ w t : ℝ) :
    gaussianConvKernel A₀ w t = A₀ * Real.exp (-t ^ 2 / (2 * w ^ 2)) := by rfl

/-- Even symmetry $a(-t) = a(t)$ of `gaussianConvKernel`. -/
theorem gaussianConvKernel_neg (A₀ w t : ℝ) :
    gaussianConvKernel A₀ w (-t) = gaussianConvKernel A₀ w t := by simp [gaussianConvKernel]

/-- Peak evaluation $a(0) = A_0$ of `gaussianConvKernel` at the origin. -/
theorem gaussianConvKernel_zero (A₀ w : ℝ) : gaussianConvKernel A₀ w 0 = A₀ := by
  simp [gaussianConvKernel]

/-- Strict positivity of `gaussianConvKernel` everywhere on $\mathbb{R}$ when $A_0 > 0$. -/
theorem gaussianConvKernel_pos {A₀ : ℝ} (hA₀ : 0 < A₀) (w t : ℝ) :
    0 < gaussianConvKernel A₀ w t := mul_pos hA₀ (Real.exp_pos _)

/-- Nonnegativity of `gaussianConvKernel` when $A_0 \ge 0$. -/
theorem gaussianConvKernel_nonneg {A₀ : ℝ} (hA₀ : 0 ≤ A₀) (w t : ℝ) :
    0 ≤ gaussianConvKernel A₀ w t := mul_nonneg hA₀ (Real.exp_pos _).le

/-- Upper bound `gaussianConvKernel A₀ w t ≤ A₀` for $A_0 \ge 0$. -/
theorem gaussianConvKernel_le_self {A₀ : ℝ} (hA₀ : 0 ≤ A₀) (w t : ℝ) :
    gaussianConvKernel A₀ w t ≤ A₀ := by
  rw [gaussianConvKernel_apply]
  exact mul_le_of_le_one_right hA₀ (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t)) (by positivity)))

/-- Continuity of `t ↦ gaussianConvKernel A₀ w t`. -/
@[fun_prop]
theorem continuous_gaussianConvKernel (A₀ w : ℝ) : Continuous (gaussianConvKernel A₀ w) := by
  rw [gaussianConvKernel_def]; fun_prop

/-- Continuous one-dimensional convolution observation operator mapping $g : \mathbb{R} \to
\mathbb{R}$ to the vector with components $\int_0^1 a(t_j - s) g(s)\, \mathrm{d}s$. -/
def continuousConvForward {m : ℕ} (A₀ w : ℝ) (tNodes : Fin m → ℝ) (g : ℝ → ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun j ↦ ∫ s in (0 : ℝ)..1, gaussianConvKernel A₀ w (tNodes j - s) * g s)

/-- Defining formula for `continuousConvForward`. -/
theorem continuousConvForward_def {m : ℕ} (A₀ w : ℝ) (tNodes : Fin m → ℝ) :
    continuousConvForward A₀ w tNodes = fun g ↦
      WithLp.toLp 2 (fun j ↦ ∫ s in (0 : ℝ)..1, gaussianConvKernel A₀ w (tNodes j - s) * g s) := by
  rfl

/-- Coordinatewise evaluation of `continuousConvForward`. -/
@[simp, grind =]
theorem continuousConvForward_apply {m : ℕ} (A₀ w : ℝ) (tNodes : Fin m → ℝ) (g : ℝ → ℝ)
    (j : Fin m) :
    continuousConvForward A₀ w tNodes g j =
      ∫ s in (0 : ℝ)..1, gaussianConvKernel A₀ w (tNodes j - s) * g s := by rfl

/-- Scalar homogeneity of `continuousConvForward`. -/
theorem continuousConvForward_smul {m : ℕ} (A₀ w : ℝ) (tNodes : Fin m → ℝ) (c : ℝ) (g : ℝ → ℝ) :
    continuousConvForward A₀ w tNodes (fun s ↦ c * g s) =
      c • continuousConvForward A₀ w tNodes g := by
  ext j; simp only [continuousConvForward_apply, PiLp.smul_apply, smul_eq_mul,
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-! ### Section 4.1: Piecewise-constant and quadrature discretizations on $[0, 1]$ -/

/-- Zero-indexed every-sixth-node subsampling map $j \mapsto 6 j$ (corresponding to the one-indexed
relation $1 + 6(j - 1)$ between observation points and discretization nodes). -/
def everySixthNodeIndex (j : ℕ) : ℕ := 6 * j

/-- Defining formula for `everySixthNodeIndex`. -/
theorem everySixthNodeIndex_def : everySixthNodeIndex = fun j ↦ 6 * j := by rfl

/-- Evaluation of `everySixthNodeIndex`. -/
@[simp, grind =]
theorem everySixthNodeIndex_apply (j : ℕ) : everySixthNodeIndex j = 6 * j := by rfl

/-- Strict monotonicity of `everySixthNodeIndex`. -/
theorem strictMono_everySixthNodeIndex : StrictMono everySixthNodeIndex :=
  fun _ _ h ↦ Nat.mul_lt_mul_of_pos_left h (by decide)

/-- Correspondence between zero-indexed `everySixthNodeIndex (j - 1) + 1` and the one-indexed node
formula $1 + 6(j - 1) = 6 j - 5$ for $j \ge 1$. -/
theorem everySixthNodeIndex_sub_one_add_one {j : ℕ} (hj : 1 ≤ j) :
    everySixthNodeIndex (j - 1) + 1 = 6 * j - 5 := by
  simp only [everySixthNodeIndex_apply]; omega

/-- Endpoint index check `everySixthNodeIndex 21 = 126` for $m = 22$ observations on $n = 128$
subintervals. -/
theorem everySixthNodeIndex_twentyOne : everySixthNodeIndex 21 = 126 := by decide

/-- Every observation index $j \in \{0, \dots, 21\}$ maps inside $\{0, \dots, 127\}$. -/
theorem everySixthNodeIndex_lt_128 (j : Fin 22) : everySixthNodeIndex j.val < 128 := by
  simp only [everySixthNodeIndex_apply]; omega

/-- Subsampled observation-node family extracting every sixth discretization node from a
$128$-point grid. -/
def subsampledObsNodes {α : Type*} (sNodes : Fin 128 → α) (j : Fin 22) : α :=
  sNodes ⟨everySixthNodeIndex j.val, everySixthNodeIndex_lt_128 j⟩

/-- Defining formula for `subsampledObsNodes`. -/
theorem subsampledObsNodes_def {α : Type*} (sNodes : Fin 128 → α) :
    subsampledObsNodes sNodes =
      fun j ↦ sNodes ⟨everySixthNodeIndex j.val, everySixthNodeIndex_lt_128 j⟩ := by rfl

/-- Evaluation of `subsampledObsNodes`. -/
@[simp, grind =]
theorem subsampledObsNodes_apply {α : Type*} (sNodes : Fin 128 → α) (j : Fin 22) :
    subsampledObsNodes sNodes j =
      sNodes ⟨everySixthNodeIndex j.val, everySixthNodeIndex_lt_128 j⟩ := by rfl

/-- Exact cell-integrated convolution matrix on $n$ uniform subintervals $[k/n, (k+1)/n]$ with
entries $\mathsf{A}_{j,k} = \int_{k/n}^{(k+1)/n} a(t_j - s)\, \mathrm{d}s$. -/
def piecewiseConstConvMatrix {m n : ℕ} (A₀ w : ℝ) (tNodes : Fin m → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun j k ↦
    ∫ s in ((k : ℝ) / n)..(((k : ℝ) + 1) / n), gaussianConvKernel A₀ w (tNodes j - s)

/-- Defining formula for `piecewiseConstConvMatrix`. -/
theorem piecewiseConstConvMatrix_def {m n : ℕ} (A₀ w : ℝ) (tNodes : Fin m → ℝ) :
    piecewiseConstConvMatrix A₀ w tNodes = Matrix.of fun (j : Fin m) (k : Fin n) ↦
      ∫ s in ((k : ℝ) / n)..(((k : ℝ) + 1) / n), gaussianConvKernel A₀ w (tNodes j - s) := by rfl

/-- Entrywise evaluation of `piecewiseConstConvMatrix`. -/
@[simp, grind =]
theorem piecewiseConstConvMatrix_apply {m n : ℕ} (A₀ w : ℝ) (tNodes : Fin m → ℝ)
    (j : Fin m) (k : Fin n) :
    piecewiseConstConvMatrix A₀ w tNodes j k =
      ∫ s in ((k : ℝ) / n)..(((k : ℝ) + 1) / n), gaussianConvKernel A₀ w (tNodes j - s) := by rfl

/-- Node-quadrature convolution matrix on $n$ uniform subintervals with entries
$\mathsf{A}_{j,k} = n^{-1} a(t_j - s_k)$. -/
def quadratureConvMatrix {m n : ℕ} (A₀ w : ℝ) (tNodes : Fin m → ℝ) (sNodes : Fin n → ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun j k ↦ (1 / (n : ℝ)) * gaussianConvKernel A₀ w (tNodes j - sNodes k)

/-- Defining formula for `quadratureConvMatrix`. -/
theorem quadratureConvMatrix_def {m n : ℕ} (A₀ w : ℝ) (tNodes : Fin m → ℝ) (sNodes : Fin n → ℝ) :
    quadratureConvMatrix A₀ w tNodes sNodes =
      Matrix.of fun j k ↦ (1 / (n : ℝ)) * gaussianConvKernel A₀ w (tNodes j - sNodes k) := by rfl

/-- Entrywise evaluation of `quadratureConvMatrix`. -/
@[simp, grind =]
theorem quadratureConvMatrix_apply {m n : ℕ} (A₀ w : ℝ) (tNodes : Fin m → ℝ) (sNodes : Fin n → ℝ)
    (j : Fin m) (k : Fin n) :
    quadratureConvMatrix A₀ w tNodes sNodes j k =
      (1 / (n : ℝ)) * gaussianConvKernel A₀ w (tNodes j - sNodes k) := by rfl

/-- Every entry of `piecewiseConstConvMatrix` is strictly positive when $n > 0$ and $A_0 > 0$. -/
theorem piecewiseConstConvMatrix_entry_pos {m n : ℕ} (hn : 0 < n) {A₀ : ℝ} (hA₀ : 0 < A₀)
    (w : ℝ) (tNodes : Fin m → ℝ) (j : Fin m) (k : Fin n) :
    0 < piecewiseConstConvMatrix A₀ w tNodes j k := by
  rw [piecewiseConstConvMatrix_apply]
  have hab : ((k : ℝ) / n) < (((k : ℝ) + 1) / n) :=
    div_lt_div_of_pos_right (lt_add_one (k : ℝ)) (Nat.cast_pos.mpr hn)
  have hcont : Continuous fun s ↦ gaussianConvKernel A₀ w (tNodes j - s) :=
    (continuous_gaussianConvKernel A₀ w).comp (by fun_prop)
  exact intervalIntegral.intervalIntegral_pos_of_pos (hcont.intervalIntegrable _ _)
    (fun s ↦ gaussianConvKernel_pos hA₀ w (tNodes j - s)) hab

/-- Every entry of `quadratureConvMatrix` is strictly positive when $n > 0$ and $A_0 > 0$. -/
theorem quadratureConvMatrix_entry_pos {m n : ℕ} (hn : 0 < n) {A₀ : ℝ} (hA₀ : 0 < A₀)
    (w : ℝ) (tNodes : Fin m → ℝ) (sNodes : Fin n → ℝ) (j : Fin m) (k : Fin n) :
    0 < quadratureConvMatrix A₀ w tNodes sNodes j k :=
  mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr hn))
    (gaussianConvKernel_pos hA₀ w (tNodes j - sNodes k))

/-- Piecewise-constant signal $g(s) = \sum_{k=0}^{n-1} z_k \mathbf{1}_{[k/n, (k+1)/n)}(s)$ on
$[0, 1)$ associated to a coefficient vector $z \in \mathbb{R}^n$. -/
def piecewiseConstSignal {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (s : ℝ) : ℝ :=
  ∑ k : Fin n, (Set.Ico ((k : ℝ) / n) (((k : ℝ) + 1) / n)).indicator (fun _ ↦ z k) s

/-- Defining formula for `piecewiseConstSignal`. -/
theorem piecewiseConstSignal_def {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    piecewiseConstSignal z = fun s ↦
      ∑ k : Fin n, (Set.Ico ((k : ℝ) / n) (((k : ℝ) + 1) / n)).indicator (fun _ ↦ z k) s := by rfl

/-- Pointwise evaluation of `piecewiseConstSignal`. -/
@[simp, grind =]
theorem piecewiseConstSignal_apply {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    piecewiseConstSignal z s =
      ∑ k : Fin n, (Set.Ico ((k : ℝ) / n) (((k : ℝ) + 1) / n)).indicator (fun _ ↦ z k) s := by rfl

/-- On each subinterval $[k/n, (k+1)/n)$ ($n > 0$), `piecewiseConstSignal z` equals `z k`. -/
theorem piecewiseConstSignal_eq_of_mem_Ico {n : ℕ} (hn : 0 < n)
    (z : EuclideanSpace ℝ (Fin n)) (k : Fin n)
    {s : ℝ} (hs : s ∈ Set.Ico ((k : ℝ) / n) (((k : ℝ) + 1) / n)) :
    piecewiseConstSignal z s = z k := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [piecewiseConstSignal_apply, Finset.sum_eq_single k]
  · exact Set.indicator_of_mem hs _
  · intro m _ hmk
    rw [Set.indicator_apply, ite_eq_right_iff]; intro hms; exfalso
    rcases lt_trichotomy m.val k.val with hlt | heq | hgt
    · have hle : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      exact not_lt_of_ge ((div_le_div_iff_of_pos_right hn_pos).mpr hle |>.trans hs.1) hms.2
    · exact hmk (Fin.ext heq)
    · have hle : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      exact not_lt_of_ge (hms.1.trans' ((div_le_div_iff_of_pos_right hn_pos).mpr hle)) hs.2
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- **Exact discretization of the continuous convolution model on piecewise-constant signals**:
for $n > 0$ and $g = \mathrm{piecewiseConstSignal}\ z$, `continuousConvForward A₀ w tNodes g`
coincides with `(piecewiseConstConvMatrix A₀ w tNodes).toEuclideanLin z`. -/
theorem continuousConvForward_piecewiseConstSignal {m n : ℕ} (hn : 0 < n) (A₀ w : ℝ)
    (tNodes : Fin m → ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    continuousConvForward A₀ w tNodes (piecewiseConstSignal z) =
      (piecewiseConstConvMatrix A₀ w tNodes).toEuclideanLin z := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) / n
  have ha0 : a 0 = 0 := by simp [a]
  have han : a n = 1 := div_self hn_pos.ne'
  ext j
  let K : ℝ → ℝ := fun s ↦ gaussianConvKernel A₀ w (tNodes j - s)
  have hK_cont : Continuous K := (continuous_gaussianConvKernel A₀ w).comp (by fun_prop)
  have heq_Ioo : ∀ (k : ℕ) (hk : k < n),
      Set.EqOn (fun s ↦ K s * piecewiseConstSignal z s) (fun s ↦ K s * z ⟨k, hk⟩)
        (Set.Ioo (a k) (a (k + 1))) := fun k hk s hs ↦ by
    have hs_Ico : s ∈ Set.Ico (((⟨k, hk⟩ : Fin n) : ℝ) / n)
        ((((⟨k, hk⟩ : Fin n) : ℝ) + 1) / n) := by
      simpa [a, Nat.cast_add, Nat.cast_one] using Set.Ioo_subset_Ico_self hs
    dsimp only; rw [piecewiseConstSignal_eq_of_mem_Ico hn z ⟨k, hk⟩ hs_Ico]
  have hint : ∀ k < n,
      IntervalIntegrable (fun s ↦ K s * piecewiseConstSignal z s) volume (a k) (a (k + 1)) :=
    fun k hk ↦ by
      have hab : a k ≤ a (k + 1) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hn_pos.le
      have hcont_k : Continuous (fun s ↦ K s * z ⟨k, hk⟩) := hK_cont.mul continuous_const
      refine (hcont_k.intervalIntegrable (a k) (a (k + 1))).congr_uIoo ?_
      rw [Set.uIoo_of_le hab]; exact (heq_Ioo k hk).symm
  rw [continuousConvForward_apply, Matrix.toLpLin_apply, ← ha0, ← han,
    ← intervalIntegral.sum_integral_adjacent_intervals hint, ← Fin.sum_univ_eq_sum_range]
  change ∑ x : Fin n, ∫ s in a x.val..a (x.val + 1), K s * piecewiseConstSignal z s =
    ∑ x : Fin n, piecewiseConstConvMatrix A₀ w tNodes j x * z x
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hab : a k.val ≤ a (k.val + 1) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k.val) hn_pos.le
  rw [intervalIntegral.integral_congr_Ioo_of_le hab (heq_Ioo k.val k.isLt),
    intervalIntegral.integral_mul_const, piecewiseConstConvMatrix_apply]
  simp [a, K, Nat.cast_add, Nat.cast_one]

/-- Inline indicator-sum form of `continuousConvForward_piecewiseConstSignal` for
$g(s) = \sum_{k=0}^{n-1} z_k \mathbf{1}_{[k/n, (k+1)/n)}(s)$ with $n > 0$. -/
theorem continuousConvForward_sum_indicator_eq_toEuclideanLin {m n : ℕ} (hn : 0 < n) (A₀ w : ℝ)
    (tNodes : Fin m → ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    continuousConvForward A₀ w tNodes
        (fun s ↦ ∑ k : Fin n,
          (Set.Ico ((k : ℝ) / n) (((k : ℝ) + 1) / n)).indicator (fun _ ↦ z k) s) =
      (piecewiseConstConvMatrix A₀ w tNodes).toEuclideanLin z :=
  continuousConvForward_piecewiseConstSignal hn A₀ w tNodes z

/-! ### Section 4.1: Backward finite-difference matrix $\mathsf{L}$ and cumulative-sum inverse -/

/-- Lower-bidiagonal backward finite-difference matrix $\mathsf{L} \in \mathbb{R}^{n \times n}$
with $1$ on the main diagonal, $-1$ on the first subdiagonal, and $0$ elsewhere, encoding
homogeneous boundary value $z_0 = 0$. -/
def finiteDiffMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i.val = j.val then 1 else if i.val = j.val + 1 then -1 else 0

/-- Defining formula for `finiteDiffMatrix`. -/
theorem finiteDiffMatrix_def (n : ℕ) : finiteDiffMatrix n = Matrix.of fun i j ↦
    if i.val = j.val then 1 else if i.val = j.val + 1 then -1 else 0 := by rfl

/-- Entrywise evaluation of `finiteDiffMatrix`. -/
@[simp, grind =]
theorem finiteDiffMatrix_apply (n : ℕ) (i j : Fin n) : finiteDiffMatrix n i j =
    if i.val = j.val then 1 else if i.val = j.val + 1 then -1 else 0 := by rfl

/-- Lower-triangular cumulative-sum matrix $\mathsf{C} \in \mathbb{R}^{n \times n}$ with entries
$\mathsf{C}_{i,j} = 1$ for $j \le i$ and $0$ otherwise. -/
def cumsumMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if j ≤ i then 1 else 0

/-- Defining formula for `cumsumMatrix`. -/
theorem cumsumMatrix_def (n : ℕ) : cumsumMatrix n = Matrix.of fun i j ↦ if j ≤ i then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `cumsumMatrix`. -/
@[simp, grind =]
theorem cumsumMatrix_apply (n : ℕ) (i j : Fin n) : cumsumMatrix n i j = if j ≤ i then 1 else 0 := by
  rfl

/-- `finiteDiffMatrix n` vanishes strictly above the main diagonal. -/
theorem finiteDiffMatrix_of_lt {n : ℕ} {i j : Fin n} (hij : i < j) :
    finiteDiffMatrix n i j = 0 := by
  have h1 : i.val ≠ j.val := Nat.ne_of_lt hij
  have h2 : i.val ≠ j.val + 1 := by omega
  simp [finiteDiffMatrix_apply, h1, h2]

/-- Right-inverse identity `finiteDiffMatrix n * cumsumMatrix n = 1`. -/
theorem finiteDiffMatrix_mul_cumsumMatrix (n : ℕ) :
    finiteDiffMatrix n * cumsumMatrix n = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  rcases eq_or_ne i.val 0 with hi0 | hi_pos
  · rw [Finset.sum_eq_single i]
    · simp only [finiteDiffMatrix_apply, ↓reduceIte, cumsumMatrix_apply, one_mul]
      by_cases hij : i = j
      · subst hij; simp
      · have hnot : ¬ j ≤ i := fun hle ↦ hij (Fin.ext (by omega))
        simp [hij, hnot]
    · intro k _ hki
      have hne1 : i.val ≠ k.val := fun h ↦ hki (Fin.ext h.symm)
      have hne2 : i.val ≠ k.val + 1 := by omega
      simp [finiteDiffMatrix_apply, hne1, hne2]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · let i' : Fin n := ⟨i.val - 1, by omega⟩
    have hii' : i ≠ i' := fun h ↦ by have hv := congrArg Fin.val h; dsimp [i'] at hv; omega
    let term (k : Fin n) : ℝ := finiteDiffMatrix n i k * cumsumMatrix n k j
    have hpair : ∑ k : Fin n, term k = term i + term i' := by
      rw [← Finset.sum_pair hii']
      refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hne1 : i.val ≠ k.val := fun h ↦ hk.1 (Fin.ext h).symm
      have hne2 : i.val ≠ k.val + 1 := fun h ↦ hk.2 (Fin.ext (by dsimp [i']; omega))
      simp [term, finiteDiffMatrix_apply, hne1, hne2]
    change ∑ k : Fin n, term k = _; rw [hpair]; dsimp only [term]
    have hi'_val : i.val = i'.val + 1 := by dsimp [i']; omega
    have hf_i : finiteDiffMatrix n i i = 1 := by simp [finiteDiffMatrix_apply]
    have hf_i' : finiteDiffMatrix n i i' = -1 := by simp [finiteDiffMatrix_apply, hi'_val]
    rw [hf_i, hf_i', one_mul, neg_one_mul]; simp only [cumsumMatrix_apply]
    by_cases hij : i = j
    · subst hij
      have hnot : ¬ i ≤ i' := by simp [Fin.le_def, i']; omega
      simp [hnot]
    · simp only [hij, ↓reduceIte]
      by_cases hji : j ≤ i
      · have hj_ne : j.val ≠ i.val := fun h ↦ hij (Fin.ext h.symm)
        have hji' : j ≤ i' := by simp only [Fin.le_def, i'] at hji ⊢; omega
        simp [hji, hji']
      · have hji' : ¬ j ≤ i' := by simp only [Fin.le_def, i'] at hji ⊢; omega
        simp [hji, hji']

/-- Left-inverse identity `cumsumMatrix n * finiteDiffMatrix n = 1`. -/
theorem cumsumMatrix_mul_finiteDiffMatrix (n : ℕ) :
    cumsumMatrix n * finiteDiffMatrix n = 1 :=
  mul_eq_one_comm.mp (finiteDiffMatrix_mul_cumsumMatrix n)

/-- Determinant of `finiteDiffMatrix n` equals `1`. -/
@[simp]
theorem det_finiteDiffMatrix (n : ℕ) : (finiteDiffMatrix n).det = 1 := by
  have htri : (finiteDiffMatrix n).IsLowerTriangular := fun _ _ hij ↦ finiteDiffMatrix_of_lt hij
  rw [Matrix.det_of_isLowerTriangular (finiteDiffMatrix n) htri]
  exact Finset.prod_eq_one fun _ _ ↦ by simp [finiteDiffMatrix_apply]

/-- Determinant of `cumsumMatrix n` equals `1`. -/
@[simp]
theorem det_cumsumMatrix (n : ℕ) : (cumsumMatrix n).det = 1 := by
  simpa [Matrix.det_mul] using congrArg Matrix.det (finiteDiffMatrix_mul_cumsumMatrix n)

/-- `finiteDiffMatrix n` is a unit in `Matrix (Fin n) (Fin n) ℝ`. -/
theorem isUnit_finiteDiffMatrix (n : ℕ) : IsUnit (finiteDiffMatrix n) :=
  ⟨⟨finiteDiffMatrix n, cumsumMatrix n, finiteDiffMatrix_mul_cumsumMatrix n,
    cumsumMatrix_mul_finiteDiffMatrix n⟩, rfl⟩

/-- `cumsumMatrix n` is a unit in `Matrix (Fin n) (Fin n) ℝ`. -/
theorem isUnit_cumsumMatrix (n : ℕ) : IsUnit (cumsumMatrix n) :=
  ⟨⟨cumsumMatrix n, finiteDiffMatrix n, cumsumMatrix_mul_finiteDiffMatrix n,
    finiteDiffMatrix_mul_cumsumMatrix n⟩, rfl⟩

/-- Exact inverse identity `(finiteDiffMatrix n)⁻¹ = cumsumMatrix n`. -/
@[simp]
theorem inv_finiteDiffMatrix (n : ℕ) : (finiteDiffMatrix n)⁻¹ = cumsumMatrix n :=
  Matrix.inv_eq_right_inv (finiteDiffMatrix_mul_cumsumMatrix n)

/-- Exact inverse identity `(cumsumMatrix n)⁻¹ = finiteDiffMatrix n`. -/
@[simp]
theorem inv_cumsumMatrix (n : ℕ) : (cumsumMatrix n)⁻¹ = finiteDiffMatrix n :=
  Matrix.inv_eq_right_inv (cumsumMatrix_mul_finiteDiffMatrix n)

/-- Equivalence between the increment equation $\mathsf{L} z = x$ and cumulative-sum
reconstruction $z = \mathsf{L}^{-1} x$ on `EuclideanSpace ℝ (Fin n)`. -/
theorem toEuclideanLin_finiteDiffMatrix_eq_iff {n : ℕ} (z x : EuclideanSpace ℝ (Fin n)) :
    (finiteDiffMatrix n).toEuclideanLin z = x ↔ z = (cumsumMatrix n).toEuclideanLin x := by
  constructor <;> rintro rfl <;> ext i <;>
    simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, cumsumMatrix_mul_finiteDiffMatrix,
      finiteDiffMatrix_mul_cumsumMatrix]

/-- Initial coordinate boundary identity $(\mathsf{L} z)_0 = z_0$ (reflecting the implicit
boundary condition $z_{-1} = g(0) = 0$). -/
theorem toEuclideanLin_finiteDiffMatrix_zero {n : ℕ} (hn : 0 < n)
    (z : EuclideanSpace ℝ (Fin n)) :
    (finiteDiffMatrix n).toEuclideanLin z ⟨0, hn⟩ = z ⟨0, hn⟩ := by
  rw [Matrix.toLpLin_apply]
  change ∑ k : Fin n, finiteDiffMatrix n ⟨0, hn⟩ k * z k = z ⟨0, hn⟩
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · simp [finiteDiffMatrix_apply]
  · intro k _ hk0
    simp [finiteDiffMatrix_apply, show (0 : ℕ) ≠ k.val from fun h ↦ hk0 (Fin.ext h.symm)]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Interior backward-difference identity $(\mathsf{L} z)_{k+1} = z_{k+1} - z_k$ for
$k + 1 < n$. -/
theorem toEuclideanLin_finiteDiffMatrix_succ {n k : ℕ} (hk : k + 1 < n)
    (z : EuclideanSpace ℝ (Fin n)) :
    (finiteDiffMatrix n).toEuclideanLin z ⟨k + 1, hk⟩ =
      z ⟨k + 1, hk⟩ - z ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  let i₁ : Fin n := ⟨k + 1, hk⟩
  let i₀ : Fin n := ⟨k, Nat.lt_of_succ_lt hk⟩
  have hne : i₁ ≠ i₀ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [i₁, i₀] at hv; omega
  rw [Matrix.toLpLin_apply]
  let term (j : Fin n) : ℝ := finiteDiffMatrix n i₁ j * z j
  change ∑ j : Fin n, term j = z i₁ - z i₀
  have hpair : ∑ j : Fin n, term j = term i₁ + term i₀ := by
    rw [← Finset.sum_pair hne]
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have h1 : i₁.val ≠ j.val := fun h ↦ hj.1 (Fin.ext h).symm
    have h2 : i₁.val ≠ j.val + 1 := fun h ↦ hj.2 (Fin.ext (by dsimp [i₁, i₀] at h ⊢; omega)).symm
    simp [term, finiteDiffMatrix_apply, h1, h2]
  rw [hpair]; dsimp only [term]
  have hsucc : i₁.val = i₀.val + 1 := rfl
  have hf₁ : finiteDiffMatrix n i₁ i₁ = 1 := by simp [finiteDiffMatrix_apply]
  have hf₀ : finiteDiffMatrix n i₁ i₀ = -1 := by simp [finiteDiffMatrix_apply, hsucc]
  rw [hf₁, hf₀]; ring

/-- Cumulative-sum coordinate formula $(\mathsf{L}^{-1} x)_i = \sum_{j \le i} x_j$. -/
theorem toEuclideanLin_cumsumMatrix_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (cumsumMatrix n).toEuclideanLin x i = ∑ j ∈ Finset.univ.filter (· ≤ i), x j := by
  rw [Matrix.toLpLin_apply]
  change ∑ j : Fin n, cumsumMatrix n i j * x j = ∑ j ∈ Finset.univ.filter (· ≤ i), x j
  simp only [cumsumMatrix_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite,
    Finset.sum_const_zero, add_zero]

/-! ### Section 4.1: Noise-whitened standard form and non-uniform column sensitivity -/

/-- Noise-whitened observation vector $\widehat{b} = \sigma^{-1} b$. -/
def whitenedData {m : ℕ} (σ : ℝ) (b : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  (1 / σ) • b

/-- Defining formula for `whitenedData`. -/
theorem whitenedData_def {m : ℕ} (σ : ℝ) :
    whitenedData σ = fun b : EuclideanSpace ℝ (Fin m) ↦ (1 / σ) • b := by rfl

/-- Evaluation of `whitenedData`. -/
@[simp, grind =]
theorem whitenedData_apply {m : ℕ} (σ : ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    whitenedData σ b = (1 / σ) • b := by rfl

/-- Noise-whitened increment forward matrix $\widehat{\mathsf{A}} = \sigma^{-1} \mathsf{A}
\mathsf{L}^{-1}$. -/
def whitenedDeconvMatrix {m n : ℕ} (σ : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ := (1 / σ) • (A * (finiteDiffMatrix n)⁻¹)

/-- Defining formula for `whitenedDeconvMatrix`. -/
theorem whitenedDeconvMatrix_def {m n : ℕ} (σ : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    whitenedDeconvMatrix σ A = (1 / σ) • (A * (finiteDiffMatrix n)⁻¹) := by rfl

/-- Entrywise evaluation of `whitenedDeconvMatrix`. -/
@[simp, grind =]
theorem whitenedDeconvMatrix_apply {m n : ℕ} (σ : ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    whitenedDeconvMatrix σ A i j = (1 / σ) * (A * (finiteDiffMatrix n)⁻¹) i j := by rfl

/-- Explicit cumulative-sum factorization
`whitenedDeconvMatrix σ A = (1 / σ) • (A * cumsumMatrix n)`. -/
theorem whitenedDeconvMatrix_eq_smul_mul_cumsumMatrix {m n : ℕ} (σ : ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    whitenedDeconvMatrix σ A = (1 / σ) • (A * cumsumMatrix n) := by
  rw [whitenedDeconvMatrix_def, inv_finiteDiffMatrix]

/-- Entrywise tail-sum formula
$(\widehat{\mathsf{A}})_{i,j} = \sigma^{-1} \sum_{k \ge j} \mathsf{A}_{i,k}$. -/
theorem whitenedDeconvMatrix_entry_eq_tailSum {m n : ℕ} (σ : ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    whitenedDeconvMatrix σ A i j =
      (1 / σ) * ∑ k ∈ Finset.univ.filter (fun k ↦ j ≤ k), A i k := by
  rw [whitenedDeconvMatrix_eq_smul_mul_cumsumMatrix]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, cumsumMatrix_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero]

/-- Algebraic reduction from $b = \mathsf{A} z + \varepsilon$ and $\mathsf{L} z = x$ to the
standard-form model $\widehat{b} = \widehat{\mathsf{A}} x + \sigma^{-1} \varepsilon$. -/
theorem whitenedData_eq_whitenedDeconvMatrix_add {m n : ℕ} (σ : ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) {b ε : EuclideanSpace ℝ (Fin m)}
    {z x : EuclideanSpace ℝ (Fin n)}
    (hb : b = A.toEuclideanLin z + ε) (hz : (finiteDiffMatrix n).toEuclideanLin z = x) :
    whitenedData σ b = (whitenedDeconvMatrix σ A).toEuclideanLin x + (1 / σ) • ε := by
  rw [whitenedData_apply, hb, (toEuclideanLin_finiteDiffMatrix_eq_iff z x).mp hz, smul_add,
    whitenedDeconvMatrix_eq_smul_mul_cumsumMatrix]
  congr 1; ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- Bidirectional algebraic equivalence between $b = \mathsf{A} z + \varepsilon$ and
$\widehat{b} = \widehat{\mathsf{A}} x + \sigma^{-1} \varepsilon$ when $\sigma > 0$ and
$\mathsf{L} z = x$. -/
theorem obs_eq_iff_whitenedData_eq {m n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (A : Matrix (Fin m) (Fin n) ℝ) {b ε : EuclideanSpace ℝ (Fin m)}
    {z x : EuclideanSpace ℝ (Fin n)} (hz : (finiteDiffMatrix n).toEuclideanLin z = x) :
    b = A.toEuclideanLin z + ε ↔
      whitenedData σ b = (whitenedDeconvMatrix σ A).toEuclideanLin x + (1 / σ) • ε := by
  refine ⟨fun hb ↦ whitenedData_eq_whitenedDeconvMatrix_add σ A hb hz, fun hw ↦ ?_⟩
  have hmul := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ σ • v) hw
  have hcancel : ∀ v : EuclideanSpace ℝ (Fin m), σ • ((1 / σ) • v) = v := fun v ↦ by
    rw [smul_smul, mul_one_div_cancel hσ.ne', one_smul]
  simp only [whitenedData_apply, smul_add, hcancel] at hmul
  rw [hmul, (toEuclideanLin_finiteDiffMatrix_eq_iff z x).mp hz,
    whitenedDeconvMatrix_eq_smul_mul_cumsumMatrix]
  congr 1; ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, mul_inv_cancel_left₀ hσ.ne']

/-- **Gaussian noise whitening**: scaling $\varepsilon \sim \mathcal{N}(0, \sigma^2 I_m)$ by
$1 / \sigma$ ($\sigma > 0$) yields `ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin m))`. -/
theorem map_inv_smul_multivariateGaussian_sq_smul_one {m : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    (ProbabilityTheory.multivariateGaussian 0
        ((σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ))).map
        (fun ε : EuclideanSpace ℝ (Fin m) ↦ (1 / σ) • ε) =
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin m)) := by
  have hmap := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin m)) (Matrix.PosSemidef.one.smul (sq_nonneg σ)) 0 (1 / σ)
  simp only [zero_add, smul_zero, smul_smul] at hmap
  have hsq : (1 / σ) ^ 2 * σ ^ 2 = 1 := by field_simp [hσ.ne']
  rw [hmap, hsq, one_smul, ProbabilityTheory.multivariateGaussian_zero_one]

/-- Random-variable `HasLaw` formulation of Gaussian noise whitening for $\sigma > 0$. -/
theorem hasLaw_inv_smul_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {σ : ℝ} (hσ : 0 < σ) {ε : Ω → EuclideanSpace ℝ (Fin m)}
    (hε : ProbabilityTheory.HasLaw ε
      (ProbabilityTheory.multivariateGaussian 0
        ((σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ))) P) :
    ProbabilityTheory.HasLaw (fun ω ↦ (1 / σ) • ε ω)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin m))) P := by
  refine ⟨by fun_prop, ?_⟩
  rw [← Function.comp_def, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hε.aemeasurable,
    hε.map_eq, map_inv_smul_multivariateGaussian_sq_smul_one hσ]

/-- Entrywise strict positivity of `whitenedDeconvMatrix σ A` when $\sigma > 0$ and every entry of
$\mathsf{A}$ is strictly positive. -/
theorem whitenedDeconvMatrix_entry_pos {m n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : ∀ i j, 0 < A i j) (i : Fin m) (j : Fin n) :
    0 < whitenedDeconvMatrix σ A i j := by
  rw [whitenedDeconvMatrix_entry_eq_tailSum]
  exact mul_pos (one_div_pos.mpr hσ) (lt_of_lt_of_le (hA i j)
    (Finset.single_le_sum (fun k _ ↦ (hA i k).le) (by simp)))

/-- Strict decrease of each row of `whitenedDeconvMatrix σ A` across column index when $\sigma > 0$
and $\mathsf{A}$ has strictly positive entries. -/
theorem whitenedDeconvMatrix_entry_strictAnti_col {m n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : ∀ i j, 0 < A i j) (i : Fin m)
    {j₁ j₂ : Fin n} (hj : j₁ < j₂) :
    whitenedDeconvMatrix σ A i j₂ < whitenedDeconvMatrix σ A i j₁ := by
  rw [whitenedDeconvMatrix_entry_eq_tailSum, whitenedDeconvMatrix_entry_eq_tailSum]
  refine mul_lt_mul_of_pos_left ?_ (one_div_pos.mpr hσ)
  have hsub : Finset.univ.filter (fun k : Fin n ↦ j₂ ≤ k) ⊆
      Finset.univ.filter (fun k : Fin n ↦ j₁ ≤ k) := fun k hk ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hj.le.trans hk
  exact Finset.sum_lt_sum_of_subset hsub (by simp) (by simp [not_le_of_gt hj]) (hA i j₁)
    fun k _ _ ↦ (hA i k).le

/-- **Non-uniform column sensitivity theorem**: for $m > 0$, $\sigma > 0$, and any matrix
$\mathsf{A} \in \mathbb{R}^{m \times n}$ with strictly positive entries, the Euclidean column
norms of `whitenedDeconvMatrix σ A` are strictly decreasing with the column index
($j_1 < j_2 \implies \|\widehat{a}^{(j_2)}\| < \|\widehat{a}^{(j_1)}\|$). -/
theorem whitenedDeconvMatrix_colNorm_strictAnti {m n : ℕ} (hm : 0 < m) {σ : ℝ} (hσ : 0 < σ)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : ∀ i j, 0 < A i j) {j₁ j₂ : Fin n} (hj : j₁ < j₂) :
    ‖WithLp.toLp 2 (fun i ↦ whitenedDeconvMatrix σ A i j₂)‖ <
      ‖WithLp.toLp 2 (fun i ↦ whitenedDeconvMatrix σ A i j₁)‖ := by
  have hsq : ‖WithLp.toLp 2 (fun i ↦ whitenedDeconvMatrix σ A i j₂)‖ ^ 2 <
      ‖WithLp.toLp 2 (fun i ↦ whitenedDeconvMatrix σ A i j₁)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun i _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs]
    exact sq_lt_sq' (by linarith [whitenedDeconvMatrix_entry_pos hσ hA i j₂,
      whitenedDeconvMatrix_entry_pos hσ hA i j₁])
      (whitenedDeconvMatrix_entry_strictAnti_col hσ hA i hj)
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun i ↦ whitenedDeconvMatrix σ A i j₂)),
    norm_nonneg (WithLp.toLp 2 (fun i ↦ whitenedDeconvMatrix σ A i j₁))]

private lemma whitenedDeconvMatrix_col_ne_zero {m n : ℕ} (hm : 0 < m) {σ : ℝ} (hσ : 0 < σ)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : ∀ i j, 0 < A i j) (j : Fin n) :
    (fun i ↦ whitenedDeconvMatrix σ A i j) ≠ 0 := fun h0 ↦
  (whitenedDeconvMatrix_entry_pos hσ hA ⟨0, hm⟩ j).ne' (congrFun h0 ⟨0, hm⟩)

/-- **Failure of SNR-exchangeability for constant scale parameter $\vartheta$**: when $m > 0$,
$n \ge 2$, $\sigma > 0$, and $\mathsf{A}$ has strictly positive entries, no constant vector
$\vartheta \equiv \vartheta_0 > 0$ satisfies `IsSNRExchangeable (whitenedDeconvMatrix σ A)` in the
finite-mean regime ($\beta > 0$, $r \neq 0$, $\beta + r^{-1} > 0$). -/
theorem not_isSNRExchangeable_whitenedDeconvMatrix_const {m n : ℕ} (hm : 0 < m) (hn : 2 ≤ n)
    {σ : ℝ} (hσ : 0 < σ) {A : Matrix (Fin m) (Fin n) ℝ} (hA : ∀ i j, 0 < A i j)
    {ϑ₀ β r : ℝ} (hϑ₀ : 0 < ϑ₀) (hβ : 0 < β) (hr : r ≠ 0) (hmean : 0 < β + r⁻¹) :
    ¬ IsSNRExchangeable (whitenedDeconvMatrix σ A) (fun _ ↦ ϑ₀) β r := by
  intro hEx
  have hcol_nz := whitenedDeconvMatrix_col_ne_zero hm hσ hA
  obtain ⟨C, _, hC⟩ := (isSNRExchangeable_iff_exists_pos_vartheta_eq_div_colNorm_sq
    hm (by omega) hβ hr hmean (fun _ ↦ hϑ₀) hcol_nz).mp hEx
  let j₀ : Fin n := ⟨0, by omega⟩
  let j₁ : Fin n := ⟨1, by omega⟩
  have hlt := whitenedDeconvMatrix_colNorm_strictAnti hm hσ hA (show j₀ < j₁ by simp [j₀, j₁])
  have hpos₀ : 0 < ‖WithLp.toLp 2 (fun i ↦ whitenedDeconvMatrix σ A i j₀)‖ :=
    (norm_nonneg _).trans_lt hlt
  have hpos₁ : 0 < ‖WithLp.toLp 2 (fun i ↦ whitenedDeconvMatrix σ A i j₁)‖ :=
    norm_pos_iff.mpr fun h0 ↦ hcol_nz j₁ (funext fun i ↦ congrArg (fun v ↦ v i) h0)
  have heq₀ : ϑ₀ * ‖WithLp.toLp 2 (fun i ↦ whitenedDeconvMatrix σ A i j₀)‖ ^ 2 = C := by
    rw [hC j₀, div_mul_cancel₀ _ (sq_pos_of_pos hpos₀).ne']
  have heq₁ : ϑ₀ * ‖WithLp.toLp 2 (fun i ↦ whitenedDeconvMatrix σ A i j₁)‖ ^ 2 = C := by
    rw [hC j₁, div_mul_cancel₀ _ (sq_pos_of_pos hpos₁).ne']
  have hsq_eq := mul_left_cancel₀ hϑ₀.ne' (heq₀.trans heq₁.symm)
  nlinarith

/-- **Restoration of SNR-exchangeability via inverse-squared column-norm scaling**: for $m, n > 0$,
$\sigma > 0$, entrywise positive $\mathsf{A}$, and $C > 0$, setting
$\vartheta_j = C / \|\widehat{a}^{(j)}\|^2$ makes `whitenedDeconvMatrix σ A` SNR-exchangeable. -/
theorem isSNRExchangeable_whitenedDeconvMatrix_inv_colNorm_sq {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {σ : ℝ} (hσ : 0 < σ) {A : Matrix (Fin m) (Fin n) ℝ} (hA : ∀ i j, 0 < A i j)
    {C β r : ℝ} (hC : 0 < C) (hβ : 0 < β) (hr : r ≠ 0) (hmean : 0 < β + r⁻¹) :
    IsSNRExchangeable (whitenedDeconvMatrix σ A)
      (fun j ↦ C / ‖WithLp.toLp 2 (fun i ↦ whitenedDeconvMatrix σ A i j)‖ ^ 2) β r := by
  have hcol_nz := whitenedDeconvMatrix_col_ne_zero hm hσ hA
  have hϑ_pos : ∀ j : Fin n,
      0 < C / ‖WithLp.toLp 2 (fun i ↦ whitenedDeconvMatrix σ A i j)‖ ^ 2 := fun j ↦
    div_pos hC (sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦
      hcol_nz j (funext fun i ↦ congrArg (fun v ↦ v i) h0)))
  exact (isSNRExchangeable_iff_exists_pos_vartheta_eq_div_colNorm_sq
    hm hn hβ hr hmean hϑ_pos hcol_nz).mpr ⟨C, hC, fun _ ↦ rfl⟩

/-- Concrete instantiation on the benchmark dimensions $(m, n) = (22, 128)$ with amplitude
$A_0 = 6.2$, width $w = 0.02$, noise level $\sigma = 0.03$, and Gamma hyperprior $(r, \beta) =
(1, 2)$: both `piecewiseConstConvMatrix` and `quadratureConvMatrix` produce whitened increment
matrices with strictly decreasing column norms, non-exchangeable constant $\vartheta$, and
SNR-exchangeable sensitivity-weighted $\vartheta$. -/
theorem deconv_benchmark_128_22_properties :
    let sNodes : Fin 128 → ℝ := fun k ↦ ((k : ℝ) + 1 / 2) / 128
    let tNodes : Fin 22 → ℝ := subsampledObsNodes sNodes
    let A_cell := piecewiseConstConvMatrix (6.2 : ℝ) (0.02 : ℝ) tNodes
    let A_quad := quadratureConvMatrix (6.2 : ℝ) (0.02 : ℝ) tNodes sNodes
    let W_cell := whitenedDeconvMatrix (0.03 : ℝ) A_cell
    let W_quad := whitenedDeconvMatrix (0.03 : ℝ) A_quad
    (∀ j₁ j₂ : Fin 128, j₁ < j₂ →
      ‖WithLp.toLp 2 (fun i ↦ W_cell i j₂)‖ < ‖WithLp.toLp 2 (fun i ↦ W_cell i j₁)‖) ∧
    (∀ j₁ j₂ : Fin 128, j₁ < j₂ →
      ‖WithLp.toLp 2 (fun i ↦ W_quad i j₂)‖ < ‖WithLp.toLp 2 (fun i ↦ W_quad i j₁)‖) ∧
    ¬ IsSNRExchangeable W_cell (fun _ ↦ 1) 2 1 ∧
    ¬ IsSNRExchangeable W_quad (fun _ ↦ 1) 2 1 ∧
    IsSNRExchangeable W_cell (fun j ↦ 1 / ‖WithLp.toLp 2 (fun i ↦ W_cell i j)‖ ^ 2) 2 1 ∧
    IsSNRExchangeable W_quad (fun j ↦ 1 / ‖WithLp.toLp 2 (fun i ↦ W_quad i j)‖ ^ 2) 2 1 := by
  dsimp only
  have hn : 0 < 128 := by decide
  have hA₀ : (0 : ℝ) < 6.2 := by norm_num
  have hσ : (0 : ℝ) < 0.03 := by norm_num
  have hβ : (0 : ℝ) < 2 := by norm_num
  have hmean : (0 : ℝ) < 2 + (1 : ℝ)⁻¹ := by norm_num
  have hcell_pos := piecewiseConstConvMatrix_entry_pos (m := 22) hn hA₀ (0.02 : ℝ)
    (subsampledObsNodes fun k : Fin 128 ↦ ((k : ℝ) + 1 / 2) / 128)
  have hquad_pos := quadratureConvMatrix_entry_pos (m := 22) hn hA₀ (0.02 : ℝ)
    (subsampledObsNodes fun k : Fin 128 ↦ ((k : ℝ) + 1 / 2) / 128)
    (fun k : Fin 128 ↦ ((k : ℝ) + 1 / 2) / 128)
  exact ⟨fun _ _ hj ↦ whitenedDeconvMatrix_colNorm_strictAnti (by decide) hσ hcell_pos hj,
    fun _ _ hj ↦ whitenedDeconvMatrix_colNorm_strictAnti (by decide) hσ hquad_pos hj,
    not_isSNRExchangeable_whitenedDeconvMatrix_const (by decide) (by decide) hσ hcell_pos
      zero_lt_one hβ one_ne_zero hmean,
    not_isSNRExchangeable_whitenedDeconvMatrix_const (by decide) (by decide) hσ hquad_pos
      zero_lt_one hβ one_ne_zero hmean,
    isSNRExchangeable_whitenedDeconvMatrix_inv_colNorm_sq (by decide) hn hσ hcell_pos
      zero_lt_one hβ one_ne_zero hmean,
    isSNRExchangeable_whitenedDeconvMatrix_inv_colNorm_sq (by decide) hn hσ hquad_pos
      zero_lt_one hβ one_ne_zero hmean⟩

/-! ### Section 4.3: Empirical sample autocorrelation -/

/-- Sample arithmetic mean $\overline{x} = N^{-1} \sum_{k=0}^{N-1} x_k$ of `x : Fin N → ℝ`. -/
def sampleMean {N : ℕ} (x : Fin N → ℝ) : ℝ := (1 / (N : ℝ)) * ∑ k, x k

/-- Defining formula for `sampleMean`. -/
theorem sampleMean_def {N : ℕ} (x : Fin N → ℝ) : sampleMean x = (1 / (N : ℝ)) * ∑ k, x k := by rfl

/-- Sample $\ell^2$ norm $\|x\| = (\sum_{k=0}^{N-1} x_k^2)^{1/2}$ of `x : Fin N → ℝ`. -/
def sampleL2Norm {N : ℕ} (x : Fin N → ℝ) : ℝ := √(∑ k, (x k) ^ 2)

/-- Defining formula for `sampleL2Norm`. -/
theorem sampleL2Norm_def {N : ℕ} (x : Fin N → ℝ) : sampleL2Norm x = √(∑ k, (x k) ^ 2) := by rfl

/-- Nonnegativity of `sampleL2Norm`. -/
theorem sampleL2Norm_nonneg {N : ℕ} (x : Fin N → ℝ) : 0 ≤ sampleL2Norm x := Real.sqrt_nonneg _

/-- Squared `sampleL2Norm` equals the sum of squares $\sum_k x_k^2$. -/
theorem sampleL2Norm_sq {N : ℕ} (x : Fin N → ℝ) : (sampleL2Norm x) ^ 2 = ∑ k, (x k) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `sampleL2Norm x = 0` if and only if every sample value vanishes. -/
theorem sampleL2Norm_eq_zero_iff {N : ℕ} (x : Fin N → ℝ) :
    sampleL2Norm x = 0 ↔ ∀ k, x k = 0 := by
  rw [sampleL2Norm_def, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp

/-- Centered deviations from `sampleMean x` sum to zero for every `N : ℕ`. -/
theorem sum_sub_sampleMean_eq_zero {N : ℕ} (x : Fin N → ℝ) :
    ∑ k, (x k - sampleMean x) = 0 := by
  cases N with
  | zero => simp
  | succ m =>
    have hN : (Nat.succ m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sampleMean_def]
    field_simp [hN]; ring

/-- Empirical autocorrelation function
$C(x)(\ell) = \|x\|^{-1} \sum_{\ell \le k < N - \ell} (x_k - \overline{x})(x_{k-\ell} -
\overline{x})$ (zero-indexed translation of $\sum_{k=1+\ell}^{N-\ell}$). -/
def sampleAutocorr {N : ℕ} (x : Fin N → ℝ) (ℓ : ℕ) : ℝ :=
  (1 / sampleL2Norm x) *
    ∑ k : {k : Fin N // ℓ ≤ k.val ∧ k.val + ℓ < N},
      (x k.1 - sampleMean x) * (x ⟨k.1.val - ℓ, by omega⟩ - sampleMean x)

/-- Defining formula for `sampleAutocorr`. -/
theorem sampleAutocorr_def {N : ℕ} (x : Fin N → ℝ) :
    sampleAutocorr x = fun ℓ ↦ (1 / sampleL2Norm x) *
      ∑ k : {k : Fin N // ℓ ≤ k.val ∧ k.val + ℓ < N},
        (x k.1 - sampleMean x) * (x ⟨k.1.val - ℓ, by omega⟩ - sampleMean x) := by rfl

/-- Evaluation of `sampleAutocorr` at lag `ℓ`. -/
@[simp, grind =]
theorem sampleAutocorr_apply {N : ℕ} (x : Fin N → ℝ) (ℓ : ℕ) :
    sampleAutocorr x ℓ = (1 / sampleL2Norm x) *
      ∑ k : {k : Fin N // ℓ ≤ k.val ∧ k.val + ℓ < N},
        (x k.1 - sampleMean x) * (x ⟨k.1.val - ℓ, by omega⟩ - sampleMean x) := by rfl

/-- Zero-lag empirical autocorrelation identity
$C(x)(0) = (\sum_k (x_k - \overline{x})^2) / \|x\|$. -/
theorem sampleAutocorr_zero {N : ℕ} (x : Fin N → ℝ) :
    sampleAutocorr x 0 = (∑ k, (x k - sampleMean x) ^ 2) / sampleL2Norm x := by
  rw [sampleAutocorr_apply, one_div_mul_eq_div]; congr 1
  let e : {k : Fin N // 0 ≤ k.val ∧ k.val + 0 < N} ≃ Fin N :=
    ⟨Subtype.val, fun k ↦ ⟨k, Nat.zero_le _, by omega⟩, fun k ↦ by ext; rfl, fun _ ↦ rfl⟩
  rw [Fintype.sum_equiv e _ (fun k ↦ (x k - sampleMean x) ^ 2)]
  intro k; simp [e, sq]

/-- Zero-lag empirical autocorrelation identity with explicit nonzero-norm hypothesis. -/
theorem mul_sampleAutocorr_zero {N : ℕ} {x : Fin N → ℝ} (hx : sampleL2Norm x ≠ 0) :
    sampleL2Norm x * sampleAutocorr x 0 = ∑ k, (x k - sampleMean x) ^ 2 := by
  rw [sampleAutocorr_zero, mul_div_cancel₀ _ hx]

/-- Nonnegativity $C(x)(0) \ge 0$ of the zero-lag empirical autocorrelation. -/
theorem sampleAutocorr_zero_nonneg {N : ℕ} (x : Fin N → ℝ) : 0 ≤ sampleAutocorr x 0 := by
  rw [sampleAutocorr_zero]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sampleL2Norm_nonneg x)

/-- `sampleAutocorr x ℓ` vanishes whenever $2 \ell \ge N$ (empty lag-overlap window). -/
theorem sampleAutocorr_eq_zero_of_two_mul_ge {N : ℕ} (x : Fin N → ℝ) {ℓ : ℕ} (hℓ : N ≤ 2 * ℓ) :
    sampleAutocorr x ℓ = 0 := by
  have hempty : IsEmpty {k : Fin N // ℓ ≤ k.val ∧ k.val + ℓ < N} :=
    ⟨fun ⟨_, hk1, hk2⟩ ↦ by omega⟩
  simp [sampleAutocorr_apply]

/-! ### Section 4.3: $\delta$-compressibility and Gamma mean-plus-one-SD threshold -/

/-- The $\delta$-compressibility functional
$\|\theta\|_{0, \delta} = \mathrm{card}\{k \in \{0, \dots, n-1\} \mid \theta_k > \delta\}$. -/
def deltaCompressibility {n : ℕ} (δ : ℝ) (θ : Fin n → ℝ) : ℕ :=
  (Finset.univ.filter fun k ↦ δ < θ k).card

/-- Defining formula for `deltaCompressibility`. -/
theorem deltaCompressibility_def {n : ℕ} (δ : ℝ) :
    deltaCompressibility δ = fun θ : Fin n → ℝ ↦ (Finset.univ.filter fun k ↦ δ < θ k).card := by
  rfl

/-- Pointwise evaluation of `deltaCompressibility`. -/
@[simp, grind =]
theorem deltaCompressibility_apply {n : ℕ} (δ : ℝ) (θ : Fin n → ℝ) :
    deltaCompressibility δ θ = (Finset.univ.filter fun k ↦ δ < θ k).card := by rfl

/-- Dimension bound $\|\theta\|_{0, \delta} \le n$. -/
theorem deltaCompressibility_le {n : ℕ} (δ : ℝ) (θ : Fin n → ℝ) :
    deltaCompressibility δ θ ≤ n := (Finset.card_filter_le _ _).trans_eq (by simp)

/-- Antitonicity of `deltaCompressibility` in the threshold parameter $\delta$. -/
theorem deltaCompressibility_antitone {n : ℕ} (θ : Fin n → ℝ) :
    Antitone (fun δ ↦ deltaCompressibility δ θ) :=
  fun _ _ hδ ↦ Finset.card_le_card fun _ hk ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hδ.trans_lt hk

/-- Explicit threshold-monotonicity inequality
$\delta_1 \le \delta_2 \implies \|\theta\|_{0, \delta_2} \le \|\theta\|_{0, \delta_1}$. -/
theorem deltaCompressibility_le_of_le {n : ℕ} {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (θ : Fin n → ℝ) :
    deltaCompressibility δ₂ θ ≤ deltaCompressibility δ₁ θ :=
  deltaCompressibility_antitone θ hδ

/-- Positive scale invariance $\|c \theta\|_{0, c \delta} = \|\theta\|_{0, \delta}$ for $c > 0$. -/
theorem deltaCompressibility_const_mul {n : ℕ} {c : ℝ} (hc : 0 < c) (δ : ℝ) (θ : Fin n → ℝ) :
    deltaCompressibility (c * δ) (fun k ↦ c * θ k) = deltaCompressibility δ θ := by
  simp only [deltaCompressibility_apply, mul_lt_mul_iff_right₀ hc]

/-- Exact support-cardinality recovery: when $\theta_k \ge 0$ for all $k$ and $0 < \delta$ lies
strictly below all positive entries of $\theta$, `deltaCompressibility δ θ` equals the exact
cardinality of $\{k \mid \theta_k \neq 0\}$. -/
theorem deltaCompressibility_eq_support_card {n : ℕ} {δ : ℝ} {θ : Fin n → ℝ}
    (hθ : ∀ k, 0 ≤ θ k) (hδ : 0 < δ) (hsep : ∀ k, 0 < θ k → δ < θ k) :
    deltaCompressibility δ θ = (Finset.univ.filter fun k ↦ θ k ≠ 0).card := by
  rw [deltaCompressibility_apply]; congr 1; ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hk ↦ (hδ.trans hk).ne', fun hne ↦ hsep k ((hθ k).lt_of_ne' hne)⟩

/-- Expected $\delta$-compressibility under the product generalized-gamma hyperprior
`hyperpriorMeasure ϑ β r` equals $\sum_k \mathbb{P}(\Theta_k > \delta)$. -/
theorem integral_deltaCompressibility_hyperpriorMeasure {n : ℕ} {ϑ : Fin n → ℝ} {β r : ℝ}
    (hβ : 0 < β) (hr : r ≠ 0) (hϑ : ∀ k, 0 < ϑ k) (δ : ℝ) :
    ∫ θ, (deltaCompressibility δ θ : ℝ) ∂hyperpriorMeasure ϑ β r =
      ∑ k : Fin n,
        (TauCeti.Probability.generalizedGammaMeasure β r (ϑ k)).real (Set.Ioi δ) := by
  let _ : ∀ k, IsProbabilityMeasure (TauCeti.Probability.generalizedGammaMeasure β r (ϑ k)) :=
    fun k ↦ TauCeti.Probability.isProbabilityMeasure_generalizedGammaMeasure hβ hr (hϑ k)
  let _ : IsProbabilityMeasure (hyperpriorMeasure ϑ β r) :=
    isProbabilityMeasure_hyperpriorMeasure hβ hr hϑ
  have hcast : ∀ θ : Fin n → ℝ, (deltaCompressibility δ θ : ℝ) =
      ∑ k : Fin n, ({θ : Fin n → ℝ | δ < θ k}).indicator (fun _ ↦ (1 : ℝ)) θ := fun θ ↦ by
    rw [deltaCompressibility_apply, Finset.card_eq_sum_ones, Nat.cast_sum]
    simp [Set.indicator_apply]
  have hmeas : ∀ k : Fin n, MeasurableSet {θ : Fin n → ℝ | δ < θ k} := fun k ↦
    measurableSet_lt measurable_const (measurable_pi_apply k)
  simp_rw [hcast]
  rw [integral_finsetSum _ fun k _ ↦ (integrable_const (1 : ℝ)).indicator (hmeas k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_indicator_const _ (hmeas k), smul_eq_mul, mul_one]
  have hproj : MeasurePreserving (Function.eval k) (hyperpriorMeasure ϑ β r)
      (TauCeti.Probability.generalizedGammaMeasure β r (ϑ k)) := by
    rw [hyperpriorMeasure_def]; exact MeasureTheory.measurePreserving_eval _ k
  rw [show {θ : Fin n → ℝ | δ < θ k} = Function.eval k ⁻¹' Set.Ioi δ from rfl,
    Measure.real, Measure.real, hproj.measure_preimage measurableSet_Ioi.nullMeasurableSet]

/-- Gamma hyperprior mean-plus-one-standard-deviation compressibility threshold
$\delta = \beta_1 \vartheta + \sqrt{\beta_1}\,\vartheta$. -/
def gammaThreshold (β₁ ϑ : ℝ) : ℝ := β₁ * ϑ + √β₁ * ϑ

/-- Defining formula for `gammaThreshold`. -/
theorem gammaThreshold_def : gammaThreshold = fun β₁ ϑ ↦ β₁ * ϑ + √β₁ * ϑ := by rfl

/-- Evaluation of `gammaThreshold`. -/
@[simp, grind =]
theorem gammaThreshold_apply (β₁ ϑ : ℝ) : gammaThreshold β₁ ϑ = β₁ * ϑ + √β₁ * ϑ := by rfl

/-- Factored form `gammaThreshold β₁ ϑ = (β₁ + √β₁) * ϑ`. -/
theorem gammaThreshold_eq_mul (β₁ ϑ : ℝ) : gammaThreshold β₁ ϑ = (β₁ + √β₁) * ϑ := by
  rw [gammaThreshold_apply]; ring

/-- Strict positivity of `gammaThreshold β₁ ϑ` when $\beta_1 > 0$ and $\vartheta > 0$. -/
theorem gammaThreshold_pos {β₁ ϑ : ℝ} (hβ₁ : 0 < β₁) (hϑ : 0 < ϑ) :
    0 < gammaThreshold β₁ ϑ := by rw [gammaThreshold_apply]; positivity

/-- Mean of the $r = 1$ Gamma hyperprior `TauCeti.Probability.generalizedGammaMeasure β₁ 1 ϑ`
equals $\beta_1 \vartheta$ for $\beta_1 > 0$ and $\vartheta > 0$. -/
theorem integral_id_gammaHyperprior {β₁ ϑ : ℝ} (hβ₁ : 0 < β₁) (hϑ : 0 < ϑ) :
    ∫ t, t ∂(TauCeti.Probability.generalizedGammaMeasure β₁ 1 ϑ) = β₁ * ϑ := by
  have hmean : 0 < β₁ + (1 : ℝ)⁻¹ := by positivity
  rw [TauCeti.Probability.integral_id_generalizedGammaMeasure hβ₁ one_ne_zero hϑ hmean,
    inv_one, Real.Gamma_add_one hβ₁.ne']
  have hG : Real.Gamma β₁ ≠ 0 := (Real.Gamma_pos_of_pos hβ₁).ne'
  field_simp [hG]

/-- Variance of the $r = 1$ Gamma hyperprior `TauCeti.Probability.generalizedGammaMeasure β₁ 1 ϑ`
equals $\beta_1 \vartheta^2$ for $\beta_1 > 0$ and $\vartheta > 0$. -/
theorem variance_id_gammaHyperprior {β₁ ϑ : ℝ} (hβ₁ : 0 < β₁) (hϑ : 0 < ϑ) :
    ProbabilityTheory.variance id
        (TauCeti.Probability.generalizedGammaMeasure β₁ 1 ϑ) = β₁ * ϑ ^ 2 := by
  have hvar : 0 < β₁ + 2 / (1 : ℝ) := by positivity
  have hβ₁1 : β₁ + 1 ≠ 0 := by positivity
  have hG : Real.Gamma β₁ ≠ 0 := (Real.Gamma_pos_of_pos hβ₁).ne'
  rw [TauCeti.Probability.variance_id_generalizedGammaMeasure hβ₁ one_ne_zero hϑ hvar,
    inv_one, div_one, show β₁ + 2 = (β₁ + 1) + 1 by ring, Real.Gamma_add_one hβ₁1,
    Real.Gamma_add_one hβ₁.ne']
  field_simp [hG]; ring

/-- Standard deviation of `TauCeti.Probability.generalizedGammaMeasure β₁ 1 ϑ` equals
$\sqrt{\beta_1}\,\vartheta$ for $\beta_1 > 0$ and $\vartheta > 0$. -/
theorem stdDev_gammaHyperprior {β₁ ϑ : ℝ} (hβ₁ : 0 < β₁) (hϑ : 0 < ϑ) :
    √(ProbabilityTheory.variance id
        (TauCeti.Probability.generalizedGammaMeasure β₁ 1 ϑ)) = √β₁ * ϑ := by
  rw [variance_id_gammaHyperprior hβ₁ hϑ, Real.sqrt_mul hβ₁.le, Real.sqrt_sq hϑ.le]

/-- **Gamma threshold moment identity**: for $\beta_1 > 0$ and $\vartheta > 0$, one standard
deviation above the mean of `TauCeti.Probability.generalizedGammaMeasure β₁ 1 ϑ` equals
`gammaThreshold β₁ ϑ`. -/
theorem mean_add_stdDev_gammaHyperprior_eq_gammaThreshold {β₁ ϑ : ℝ}
    (hβ₁ : 0 < β₁) (hϑ : 0 < ϑ) :
    ∫ t, t ∂(TauCeti.Probability.generalizedGammaMeasure β₁ 1 ϑ) +
      √(ProbabilityTheory.variance id
        (TauCeti.Probability.generalizedGammaMeasure β₁ 1 ϑ)) =
      gammaThreshold β₁ ϑ := by
  rw [integral_id_gammaHyperprior hβ₁ hϑ, stdDev_gammaHyperprior hβ₁ hϑ, gammaThreshold_apply]

end Papers.arxiv_2303_16988
