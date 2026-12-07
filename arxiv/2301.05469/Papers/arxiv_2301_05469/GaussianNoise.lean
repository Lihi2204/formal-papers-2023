module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min Fu, Weidong Mei, Rui Zhang,
   "Multi-Active/Passive-IRS Enabled Wireless Information and Power Transfer: Active IRS
   Deployment and Performance Analysis", arXiv:2301.05469 (v2),
   https://arxiv.org/abs/2301.05469v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.CircularGaussian
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Circularly-Symmetric Complex Gaussian Noise Space and Second-Order Expectations

This module formalizes the stochastic noise model for `arXiv:2301.05469v2` under standard Lean
axioms:
1. General second-order expectation identities for uncorrelated complex random variables and finite
   linear combinations on an arbitrary measurable/probability space.
2. A concrete circularly-symmetric complex Gaussian probability space `ComplexGaussianSpace Na`
   equipped with `complexGaussianMeasure Na σ`, instantiated directly via
   `TauCeti.Probability.properComplexGaussianMeasure` and linked to
   `ProbabilityTheory.circularComplexGaussianMeasure`, realizing independent complex Gaussian
   random variables `s ~ CN(0, 1)`, `n_a ~ CN(0, σ² I_{Na})`, and `z ~ CN(0, σ²)`.
3. Exact distributional laws, zero-mean, second-moment, circular-properness, pairwise independence,
   pairwise uncorrelation, and linear-combination power identities used in the received signal,
   AIRS power constraint, SNR, and harvested power expressions.

## Main declarations

- **General second-order lemmas**: `integrable_normSq_const_mul`, `integral_normSq_const_mul`,
  `integrable_normSq_add`, `integral_normSq_add_of_uncorrelated`,
  `integral_normSq_add_of_uncorrelated_memLp`, `integrable_normSq_sum`,
  `integral_normSq_sum_of_uncorrelated'`, `integral_normSq_sum_of_uncorrelated`,
  `integral_normSq_sum_of_uncorrelated_memLp`, `integrable_mul_conj_sum_right`,
  `integral_mul_conj_sum_right_eq_zero`, `integrable_sum_mul_conj_left`,
  `integral_sum_mul_conj_left_eq_zero`.
- **Canonical complex Gaussian space**: `ComplexGaussianSpace`, `complexGaussianVar`,
  `complexGaussianCov`, `complexGaussianCov_posSemidef`, `complexGaussianMeasure`,
  `instIsProbabilityMeasureComplexGaussianMeasure`, `instIsGaussianComplexGaussianMeasure`,
  `gaussSignal`, `gaussAirsNoise`, `gaussAwgn`.
- **Independence and laws**: `iIndepFun_complexGaussianCoords`,
  `indepFun_gaussSignal_gaussAirsNoise`, `indepFun_gaussSignal_gaussAwgn`,
  `indepFun_gaussAirsNoise_gaussAwgn`, `indepFun_gaussAirsNoise_apply`, `hasLaw_gaussSignal`,
  `hasLaw_gaussAwgn`, `hasLaw_gaussAirsNoise_apply`, `hasLaw_gaussAirsNoise`.
- **Moments, properness, and linear combinations**: `integral_gaussSignal`,
  `integral_gaussAirsNoise`, `integral_gaussAirsNoise_apply`, `integral_gaussAwgn`,
  `integral_normSq_gaussSignal`, `integral_normSq_gaussAirsNoise`, `integral_normSq_gaussAwgn`,
  `integral_gaussAirsNoise_mul_conj_gaussAirsNoise`,
  `integral_gaussSignal_mul_conj_gaussAirsNoise`, `integral_gaussSignal_mul_conj_gaussAwgn`,
  `integral_gaussAirsNoise_mul_conj_gaussAwgn`, `integral_mul_properComplexGaussian`,
  `integral_normSq_weighted_gaussAirsNoise`, `integral_normSq_signal_add_single_airsNoise`,
  `integral_normSq_signal_add_airsNoise`, `integral_normSq_signal_add_airsNoise_add_awgn`.

## Source correspondence

- `Deployment_CL_final.tex` (`arXiv:2301.05469v2`):
  - Section II, `\eqref{Eq:received signal}` and `\eqref{Cons:activeIRS}`:
    `complexGaussianMeasure`, `gaussSignal`, `gaussAirsNoise`, `gaussAwgn`, and
    `integral_normSq_signal_add_single_airsNoise`.
  - Section III-A, `\eqref{Eq:SNR}`: `integral_normSq_signal_add_airsNoise_add_awgn`.
  - Section IV-A, `\eqref{Eq:power}`: `integral_normSq_signal_add_airsNoise`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_05469

open MeasureTheory ProbabilityTheory Complex TauCeti.Probability
open scoped BigOperators ENNReal NNReal ComplexOrder

/-! ### 1. General Second-Order Expectation Lemmas -/

section SecondOrderExpectation

private lemma norm_add_sq_eq_re (x y : ℂ) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * (x * star y).re + ‖y‖ ^ 2 := by
  have h1 : ‖x + y‖ ^ 2 = Complex.normSq (x + y) := (Complex.normSq_eq_norm_sq _).symm
  have h2 : ‖x‖ ^ 2 = Complex.normSq x := (Complex.normSq_eq_norm_sq _).symm
  have h3 : ‖y‖ ^ 2 = Complex.normSq y := (Complex.normSq_eq_norm_sq _).symm
  rw [h1, h2, h3]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma norm_sum_sq_eq_re {ι : Type*} [DecidableEq ι] (s : Finset ι) (z : ι → ℂ) :
    ‖∑ i ∈ s, z i‖ ^ 2 =
      ∑ i ∈ s, ‖z i‖ ^ 2 + ∑ i ∈ s, ∑ j ∈ s.erase i, (z i * star (z j)).re := by
  have hns (w : ℂ) : (‖w‖ ^ 2 : ℝ) = (w * star w).re := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, Complex.mul_re]
  rw [hns (∑ i ∈ s, z i)]
  have hexp : (∑ i ∈ s, z i) * star (∑ j ∈ s, z j) =
      ∑ i ∈ s, (z i * star (z i) + ∑ j ∈ s.erase i, z i * star (z j)) := by
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum, ← Finset.add_sum_erase s (fun j ↦ z i * star (z j)) hi]
  rw [hexp, Complex.re_sum]
  simp_rw [Complex.add_re, Complex.re_sum, Finset.sum_add_distrib, ← hns]

/-- Scaling a complex random variable scales the integrability of its squared modulus. -/
theorem integrable_normSq_const_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (c : ℂ) {X : Ω → ℂ} (hX : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ ‖c * X ω‖ ^ 2) μ := by
  have hrew : (fun ω ↦ ‖c * X ω‖ ^ 2) = fun ω ↦ ‖c‖ ^ 2 * ‖X ω‖ ^ 2 := by
    ext ω
    rw [norm_mul, mul_pow]
  rw [hrew]
  exact hX.const_mul _

/-- Expectation of `‖c * X‖²` factors out `‖c‖²`. -/
theorem integral_normSq_const_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (c : ℂ) (X : Ω → ℂ) :
    ∫ ω, ‖c * X ω‖ ^ 2 ∂μ = ‖c‖ ^ 2 * ∫ ω, ‖X ω‖ ^ 2 ∂μ := by
  have hrew : (fun ω ↦ ‖c * X ω‖ ^ 2) = fun ω ↦ ‖c‖ ^ 2 * ‖X ω‖ ^ 2 := by
    ext ω
    rw [norm_mul, mul_pow]
  rw [hrew, integral_const_mul]

/-- The squared modulus of the sum of two square-integrable complex random variables with
integrable cross product is integrable. -/
theorem integrable_normSq_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℂ}
    (hX : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ)
    (hY : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ)
    (hXY : Integrable (fun ω ↦ X ω * star (Y ω)) μ) :
    Integrable (fun ω ↦ ‖X ω + Y ω‖ ^ 2) μ := by
  have hrew : (fun ω ↦ ‖X ω + Y ω‖ ^ 2) =
      fun ω ↦ ‖X ω‖ ^ 2 + 2 * (X ω * star (Y ω)).re + ‖Y ω‖ ^ 2 := by
    ext ω
    exact norm_add_sq_eq_re (X ω) (Y ω)
  rw [hrew]
  exact (hX.add (hXY.re.const_mul 2)).add hY

/-- The expected squared norm of a sum of two uncorrelated complex random variables equals the
sum of their expected squared norms. -/
theorem integral_normSq_add_of_uncorrelated {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℂ}
    (hX : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ)
    (hY : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ)
    (hXY : Integrable (fun ω ↦ X ω * star (Y ω)) μ)
    (h_uncorr : ∫ ω, X ω * star (Y ω) ∂μ = 0) :
    ∫ ω, ‖X ω + Y ω‖ ^ 2 ∂μ = ∫ ω, ‖X ω‖ ^ 2 ∂μ + ∫ ω, ‖Y ω‖ ^ 2 ∂μ := by
  have hrew : (fun ω ↦ ‖X ω + Y ω‖ ^ 2) =
      fun ω ↦ ‖X ω‖ ^ 2 + 2 * (X ω * star (Y ω)).re + ‖Y ω‖ ^ 2 := by
    ext ω
    exact norm_add_sq_eq_re (X ω) (Y ω)
  have hre_int : ∫ ω, (X ω * star (Y ω)).re ∂μ = 0 := by
    change ∫ ω, RCLike.re (X ω * star (Y ω)) ∂μ = 0
    rw [integral_re hXY, h_uncorr, map_zero]
  have h2 : Integrable (fun ω ↦ 2 * (X ω * star (Y ω)).re) μ := hXY.re.const_mul 2
  have h1 : Integrable (fun ω ↦ ‖X ω‖ ^ 2 + 2 * (X ω * star (Y ω)).re) μ := hX.add h2
  rw [hrew, integral_add h1 hY, integral_add hX h2, integral_const_mul, hre_int, mul_zero,
    add_zero]

private lemma memLp_star {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
    {Y : Ω → ℂ} (hY : MemLp Y p μ) : MemLp (fun ω ↦ star (Y ω)) p μ :=
  hY.congr_norm (continuous_star.comp_aestronglyMeasurable hY.aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ (norm_star (Y ω)).symm)

/-- `MemLp 2` formulation of `integral_normSq_add_of_uncorrelated`. -/
theorem integral_normSq_add_of_uncorrelated_memLp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X Y : Ω → ℂ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (h_uncorr : ∫ ω, X ω * star (Y ω) ∂μ = 0) :
    ∫ ω, ‖X ω + Y ω‖ ^ 2 ∂μ = ∫ ω, ‖X ω‖ ^ 2 ∂μ + ∫ ω, ‖Y ω‖ ^ 2 ∂μ :=
  integral_normSq_add_of_uncorrelated (hX.integrable_norm_pow two_ne_zero)
    (hY.integrable_norm_pow two_ne_zero) (hX.integrable_mul (memLp_star hY)) h_uncorr

/-- The squared modulus of a finite weighted sum of complex random variables with square-integrable
coordinates and integrable pairwise cross products is integrable. -/
theorem integrable_normSq_sum {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
    (b : ι → ℂ) (X : Ω → ι → ℂ)
    (hX_sq : ∀ i, Integrable (fun ω ↦ ‖X ω i‖ ^ 2) μ)
    (hX_prod : ∀ i j, i ≠ j → Integrable (fun ω ↦ X ω i * star (X ω j)) μ) :
    Integrable (fun ω ↦ ‖∑ i, b i * X ω i‖ ^ 2) μ := by
  classical
  have hrew : (fun ω ↦ ‖∑ i, b i * X ω i‖ ^ 2) =
      fun ω ↦ ∑ i, ‖b i * X ω i‖ ^ 2 +
        ∑ i, ∑ j ∈ Finset.univ.erase i, ((b i * X ω i) * star (b j * X ω j)).re := by
    ext ω
    exact norm_sum_sq_eq_re Finset.univ (fun i ↦ b i * X ω i)
  rw [hrew]
  refine Integrable.add ?_ ?_
  · exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_normSq_const_mul (b i) (hX_sq i)
  · refine integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum (Finset.univ.erase i) fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hmul : (fun ω ↦ (b i * X ω i) * star (b j * X ω j)) =
        fun ω ↦ (b i * star (b j)) * (X ω i * star (X ω j)) := by
      ext ω
      rw [star_mul']
      ring
    exact (hmul ▸ (hX_prod i j hij).const_mul (b i * star (b j))).re

/-- Expected squared norm of a finite weighted sum of pairwise uncorrelated complex random
variables with arbitrary per-coordinate second moments. -/
theorem integral_normSq_sum_of_uncorrelated' {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} (b : ι → ℂ) (X : Ω → ι → ℂ)
    (hX_sq : ∀ i, Integrable (fun ω ↦ ‖X ω i‖ ^ 2) μ)
    (hX_prod : ∀ i j, i ≠ j → Integrable (fun ω ↦ X ω i * star (X ω j)) μ)
    (hX_uncorr : ∀ i j, i ≠ j → ∫ ω, X ω i * star (X ω j) ∂μ = 0) :
    ∫ ω, ‖∑ i, b i * X ω i‖ ^ 2 ∂μ = ∑ i, ‖b i‖ ^ 2 * ∫ ω, ‖X ω i‖ ^ 2 ∂μ := by
  classical
  have hrew : (fun ω ↦ ‖∑ i, b i * X ω i‖ ^ 2) =
      fun ω ↦ ∑ i, ‖b i * X ω i‖ ^ 2 +
        ∑ i, ∑ j ∈ Finset.univ.erase i, ((b i * X ω i) * star (b j * X ω j)).re := by
    ext ω
    exact norm_sum_sq_eq_re Finset.univ (fun i ↦ b i * X ω i)
  have hdiag_int : Integrable (fun ω ↦ ∑ i, ‖b i * X ω i‖ ^ 2) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ integrable_normSq_const_mul (b i) (hX_sq i)
  have hcross_term_int : ∀ i, ∀ j ∈ Finset.univ.erase i,
      Integrable (fun ω ↦ ((b i * X ω i) * star (b j * X ω j)).re) μ := by
    intro i j hj
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hmul : (fun ω ↦ (b i * X ω i) * star (b j * X ω j)) =
        fun ω ↦ (b i * star (b j)) * (X ω i * star (X ω j)) := by
      ext ω
      rw [star_mul']
      ring
    exact (hmul ▸ (hX_prod i j hij).const_mul (b i * star (b j))).re
  have hcross_int : Integrable
      (fun ω ↦ ∑ i, ∑ j ∈ Finset.univ.erase i, ((b i * X ω i) * star (b j * X ω j)).re) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum (Finset.univ.erase i) (hcross_term_int i)
  have hcross_zero :
      ∫ ω, ∑ i, ∑ j ∈ Finset.univ.erase i, ((b i * X ω i) * star (b j * X ω j)).re ∂μ = 0 := by
    rw [integral_finsetSum _ fun i _ ↦
      integrable_finsetSum (Finset.univ.erase i) (hcross_term_int i)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_finsetSum _ (hcross_term_int i)]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hmul : (fun ω ↦ (b i * X ω i) * star (b j * X ω j)) =
        fun ω ↦ (b i * star (b j)) * (X ω i * star (X ω j)) := by
      ext ω
      rw [star_mul']
      ring
    have hint_c : Integrable (fun ω ↦ (b i * X ω i) * star (b j * X ω j)) μ :=
      hmul ▸ (hX_prod i j hij).const_mul (b i * star (b j))
    change ∫ ω, RCLike.re ((b i * X ω i) * star (b j * X ω j)) ∂μ = 0
    rw [integral_re hint_c, hmul, integral_const_mul, hX_uncorr i j hij, mul_zero, map_zero]
  rw [hrew, integral_add hdiag_int hcross_int, hcross_zero, add_zero,
    integral_finsetSum _ fun i _ ↦ integrable_normSq_const_mul (b i) (hX_sq i)]
  refine Finset.sum_congr rfl fun i _ ↦ integral_normSq_const_mul (b i) (fun ω ↦ X ω i)

/-- Expected squared norm of a finite weighted sum of pairwise uncorrelated complex random
variables with common second moment `v`. -/
theorem integral_normSq_sum_of_uncorrelated {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} (b : ι → ℂ) (X : Ω → ι → ℂ) {v : ℝ}
    (hX_sq : ∀ i, Integrable (fun ω ↦ ‖X ω i‖ ^ 2) μ)
    (hX_prod : ∀ i j, i ≠ j → Integrable (fun ω ↦ X ω i * star (X ω j)) μ)
    (hX_uncorr : ∀ i j, i ≠ j → ∫ ω, X ω i * star (X ω j) ∂μ = 0)
    (hX_var : ∀ i, ∫ ω, ‖X ω i‖ ^ 2 ∂μ = v) :
    ∫ ω, ‖∑ i, b i * X ω i‖ ^ 2 ∂μ = (∑ i, ‖b i‖ ^ 2) * v := by
  rw [integral_normSq_sum_of_uncorrelated' b X hX_sq hX_prod hX_uncorr]
  simp_rw [hX_var, ← Finset.sum_mul]

/-- `MemLp 2` formulation of `integral_normSq_sum_of_uncorrelated`. -/
theorem integral_normSq_sum_of_uncorrelated_memLp {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} (b : ι → ℂ) (X : Ω → ι → ℂ) {v : ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ)
    (hX_uncorr : ∀ i j, i ≠ j → ∫ ω, X ω i * star (X ω j) ∂μ = 0)
    (hX_var : ∀ i, ∫ ω, ‖X ω i‖ ^ 2 ∂μ = v) :
    ∫ ω, ‖∑ i, b i * X ω i‖ ^ 2 ∂μ = (∑ i, ‖b i‖ ^ 2) * v :=
  integral_normSq_sum_of_uncorrelated b X
    (fun i ↦ (hX i).integrable_norm_pow two_ne_zero)
    (fun i j _ ↦ (hX i).integrable_mul (memLp_star (hX j)))
    hX_uncorr hX_var

/-- Integrability of `Y * star (∑ i, b i * X i)` from coordinatewise product integrabilities. -/
theorem integrable_mul_conj_sum_right {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} (b : ι → ℂ) (Y : Ω → ℂ) (X : Ω → ι → ℂ)
    (h_int : ∀ i, Integrable (fun ω ↦ Y ω * star (X ω i)) μ) :
    Integrable (fun ω ↦ Y ω * star (∑ i, b i * X ω i)) μ := by
  have hrew : (fun ω ↦ Y ω * star (∑ i, b i * X ω i)) =
      fun ω ↦ ∑ i, star (b i) * (Y ω * star (X ω i)) := by
    ext ω
    rw [star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [star_mul']
    ring
  rw [hrew]
  exact integrable_finsetSum Finset.univ fun i _ ↦ (h_int i).const_mul (star (b i))

/-- Vanishing cross-expectation `∫ Y * star (∑ i, b i * X i) = 0` from coordinatewise
uncorrelation. -/
theorem integral_mul_conj_sum_right_eq_zero {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} (b : ι → ℂ) (Y : Ω → ℂ) (X : Ω → ι → ℂ)
    (h_int : ∀ i, Integrable (fun ω ↦ Y ω * star (X ω i)) μ)
    (h_zero : ∀ i, ∫ ω, Y ω * star (X ω i) ∂μ = 0) :
    ∫ ω, Y ω * star (∑ i, b i * X ω i) ∂μ = 0 := by
  have hrew : (fun ω ↦ Y ω * star (∑ i, b i * X ω i)) =
      fun ω ↦ ∑ i, star (b i) * (Y ω * star (X ω i)) := by
    ext ω
    rw [star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [star_mul']
    ring
  rw [hrew, integral_finsetSum _ fun i _ ↦ (h_int i).const_mul (star (b i))]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_const_mul, h_zero i, mul_zero]

/-- Integrability of `(∑ i, b i * X i) * star Y` from coordinatewise product integrabilities. -/
theorem integrable_sum_mul_conj_left {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} (b : ι → ℂ) (X : Ω → ι → ℂ) (Y : Ω → ℂ)
    (h_int : ∀ i, Integrable (fun ω ↦ X ω i * star (Y ω)) μ) :
    Integrable (fun ω ↦ (∑ i, b i * X ω i) * star (Y ω)) μ := by
  have hrew : (fun ω ↦ (∑ i, b i * X ω i) * star (Y ω)) =
      fun ω ↦ ∑ i, b i * (X ω i * star (Y ω)) := by
    ext ω
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hrew]
  exact integrable_finsetSum Finset.univ fun i _ ↦ (h_int i).const_mul (b i)

/-- Vanishing cross-expectation `∫ (∑ i, b i * X i) * star Y = 0` from coordinatewise
uncorrelation. -/
theorem integral_sum_mul_conj_left_eq_zero {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} (b : ι → ℂ) (X : Ω → ι → ℂ) (Y : Ω → ℂ)
    (h_int : ∀ i, Integrable (fun ω ↦ X ω i * star (Y ω)) μ)
    (h_zero : ∀ i, ∫ ω, X ω i * star (Y ω) ∂μ = 0) :
    ∫ ω, (∑ i, b i * X ω i) * star (Y ω) ∂μ = 0 := by
  have hrew : (fun ω ↦ (∑ i, b i * X ω i) * star (Y ω)) =
      fun ω ↦ ∑ i, b i * (X ω i * star (Y ω)) := by
    ext ω
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hrew, integral_finsetSum _ fun i _ ↦ (h_int i).const_mul (b i)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_const_mul, h_zero i, mul_zero]

end SecondOrderExpectation

/-! ### 2. Canonical Circularly-Symmetric Complex Gaussian Space -/

section ComplexGaussianSpace

/-- Sample space of `Na + 2` independent circularly-symmetric complex Gaussian coordinates:
the information symbol (`0`), receiver AWGN (`1`), and `Na`-element AIRS noise vector
(`i + 2`). -/
abbrev ComplexGaussianSpace (Na : ℕ) : Type := Fin (Na + 2) → ℂ

/-- Per-coordinate circular complex Gaussian variance: `1` for the transmitted symbol (`k = 0`)
and `σ²` for receiver AWGN (`k = 1`) and every AIRS noise element (`k = i + 2`). -/
noncomputable def complexGaussianVar (Na : ℕ) (σ : ℝ) (k : Fin (Na + 2)) : ℝ :=
  if k = 0 then 1 else σ ^ 2

/-- Definitional unfolding of `complexGaussianVar`. -/
theorem complexGaussianVar_def (Na : ℕ) (σ : ℝ) (k : Fin (Na + 2)) :
    complexGaussianVar Na σ k = if k = 0 then 1 else σ ^ 2 := by
  rfl

/-- The variance at coordinate `0` (transmitted symbol) is `1`. -/
@[simp]
theorem complexGaussianVar_zero (Na : ℕ) (σ : ℝ) :
    complexGaussianVar Na σ 0 = 1 := by
  simp [complexGaussianVar_def]

/-- The variance at every nonzero coordinate (AWGN and AIRS noise) is `σ²`. -/
@[simp]
theorem complexGaussianVar_ne_zero (Na : ℕ) (σ : ℝ) {k : Fin (Na + 2)} (hk : k ≠ 0) :
    complexGaussianVar Na σ k = σ ^ 2 := by
  simp [complexGaussianVar_def, hk]

/-- Every coordinate variance of `complexGaussianVar` is nonnegative. -/
theorem complexGaussianVar_nonneg (Na : ℕ) (σ : ℝ) (k : Fin (Na + 2)) :
    0 ≤ complexGaussianVar Na σ k := by
  rw [complexGaussianVar_def]
  split_ifs
  · exact zero_le_one
  · exact sq_nonneg σ

/-- Diagonal covariance matrix `diag(1, σ², ..., σ²)` on `Fin (Na + 2) → ℂ`. -/
noncomputable def complexGaussianCov (Na : ℕ) (σ : ℝ) :
    Matrix (Fin (Na + 2)) (Fin (Na + 2)) ℂ :=
  Matrix.diagonal (fun k ↦ (complexGaussianVar Na σ k : ℂ))

/-- Definitional unfolding of `complexGaussianCov`. -/
theorem complexGaussianCov_def (Na : ℕ) (σ : ℝ) :
    complexGaussianCov Na σ = Matrix.diagonal (fun k ↦ (complexGaussianVar Na σ k : ℂ)) := by
  rfl

/-- The covariance matrix `complexGaussianCov Na σ` is positive semidefinite for all `σ : ℝ`. -/
theorem complexGaussianCov_posSemidef (Na : ℕ) (σ : ℝ) :
    (complexGaussianCov Na σ).PosSemidef := by
  rw [complexGaussianCov_def]
  refine Matrix.PosSemidef.diagonal fun k ↦ ?_
  exact Complex.zero_le_real.mpr (complexGaussianVar_nonneg Na σ k)

/-- Joint proper complex Gaussian probability measure on `ComplexGaussianSpace Na` realizing
independent `s ~ CN(0, 1)`, `n_a ~ CN(0, σ² I_{Na})`, and `z ~ CN(0, σ²)`. -/
noncomputable def complexGaussianMeasure (Na : ℕ) (σ : ℝ) :
    Measure (ComplexGaussianSpace Na) :=
  properComplexGaussianMeasure 0 (complexGaussianCov Na σ)

/-- Definitional unfolding of `complexGaussianMeasure`. -/
theorem complexGaussianMeasure_def (Na : ℕ) (σ : ℝ) :
    complexGaussianMeasure Na σ = properComplexGaussianMeasure 0 (complexGaussianCov Na σ) := by
  rfl

instance instIsProbabilityMeasureComplexGaussianMeasure (Na : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (complexGaussianMeasure Na σ) := by
  rw [complexGaussianMeasure_def]
  infer_instance

instance instIsGaussianComplexGaussianMeasure (Na : ℕ) (σ : ℝ) :
    IsGaussian (complexGaussianMeasure Na σ) := by
  rw [complexGaussianMeasure_def]
  infer_instance

/-- Transmitted information/energy symbol `s ~ CN(0, 1)` on `ComplexGaussianSpace Na`. -/
def gaussSignal {Na : ℕ} (ω : ComplexGaussianSpace Na) : ℂ := ω 0

/-- Active-IRS amplification noise vector `n_a ~ CN(0, σ² I_{Na})` on
`ComplexGaussianSpace Na`. -/
def gaussAirsNoise {Na : ℕ} (ω : ComplexGaussianSpace Na) (i : Fin Na) : ℂ := ω i.succ.succ

/-- Receiver AWGN `z ~ CN(0, σ²)` on `ComplexGaussianSpace Na`. -/
def gaussAwgn {Na : ℕ} (ω : ComplexGaussianSpace Na) : ℂ := ω 1

/-- Definitional unfolding of `gaussSignal`. -/
theorem gaussSignal_def {Na : ℕ} (ω : ComplexGaussianSpace Na) :
    gaussSignal ω = ω 0 := by
  rfl

/-- Definitional unfolding of `gaussAirsNoise`. -/
theorem gaussAirsNoise_def {Na : ℕ} (ω : ComplexGaussianSpace Na) :
    gaussAirsNoise ω = fun i : Fin Na ↦ ω i.succ.succ := by
  rfl

/-- Entrywise evaluation of `gaussAirsNoise`. -/
@[grind =]
theorem gaussAirsNoise_apply {Na : ℕ} (ω : ComplexGaussianSpace Na) (i : Fin Na) :
    gaussAirsNoise ω i = ω i.succ.succ := by
  rfl

/-- Definitional unfolding of `gaussAwgn`. -/
theorem gaussAwgn_def {Na : ℕ} (ω : ComplexGaussianSpace Na) :
    gaussAwgn ω = ω 1 := by
  rfl

/-- Continuity of `gaussSignal`. -/
@[continuity, fun_prop]
theorem continuous_gaussSignal {Na : ℕ} : Continuous (gaussSignal (Na := Na)) := by
  have h : (gaussSignal (Na := Na)) = fun ω ↦ ω 0 := funext gaussSignal_def
  rw [h]
  exact continuous_apply 0

/-- Measurability of `gaussSignal`. -/
@[fun_prop]
theorem measurable_gaussSignal {Na : ℕ} : Measurable (gaussSignal (Na := Na)) :=
  continuous_gaussSignal.measurable

/-- Continuity of each coordinate `gaussAirsNoise · i`. -/
@[continuity, fun_prop]
theorem continuous_gaussAirsNoise_apply {Na : ℕ} (i : Fin Na) :
    Continuous (fun ω : ComplexGaussianSpace Na ↦ gaussAirsNoise ω i) := by
  simp only [gaussAirsNoise_apply]
  exact continuous_apply i.succ.succ

/-- Measurability of each coordinate `gaussAirsNoise · i`. -/
@[fun_prop]
theorem measurable_gaussAirsNoise_apply {Na : ℕ} (i : Fin Na) :
    Measurable (fun ω : ComplexGaussianSpace Na ↦ gaussAirsNoise ω i) :=
  (continuous_gaussAirsNoise_apply i).measurable

/-- Continuity of the vector `gaussAirsNoise`. -/
@[continuity, fun_prop]
theorem continuous_gaussAirsNoise {Na : ℕ} : Continuous (gaussAirsNoise (Na := Na)) :=
  continuous_pi continuous_gaussAirsNoise_apply

/-- Measurability of the vector `gaussAirsNoise`. -/
@[fun_prop]
theorem measurable_gaussAirsNoise {Na : ℕ} :
    Measurable (gaussAirsNoise (Na := Na)) :=
  continuous_gaussAirsNoise.measurable

/-- Continuity of `gaussAwgn`. -/
@[continuity, fun_prop]
theorem continuous_gaussAwgn {Na : ℕ} : Continuous (gaussAwgn (Na := Na)) := by
  have h : (gaussAwgn (Na := Na)) = fun ω ↦ ω 1 := funext gaussAwgn_def
  rw [h]
  exact continuous_apply 1

/-- Measurability of `gaussAwgn`. -/
@[fun_prop]
theorem measurable_gaussAwgn {Na : ℕ} : Measurable (gaussAwgn (Na := Na)) :=
  continuous_gaussAwgn.measurable

private lemma one_ne_zero_fin {Na : ℕ} : (1 : Fin (Na + 2)) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  change (1 : ℕ) % (Na + 2) = 0 at hv
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  omega

private lemma succ_succ_ne_zero {Na : ℕ} (i : Fin Na) : i.succ.succ ≠ 0 :=
  Fin.succ_ne_zero _

private lemma succ_succ_ne_one {Na : ℕ} (i : Fin Na) : i.succ.succ ≠ (1 : Fin (Na + 2)) := by
  intro h
  have hv := congrArg Fin.val h
  change i.val + 1 + 1 = (1 : ℕ) % (Na + 2) at hv
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  omega

private lemma succ_succ_ne_succ_succ {Na : ℕ} {i j : Fin Na} (hij : i ≠ j) :
    i.succ.succ ≠ j.succ.succ := fun h ↦
  hij (Fin.succ_inj.mp (Fin.succ_inj.mp h))

/-- Mutual independence of all complex coordinate projections under `complexGaussianMeasure`. -/
theorem iIndepFun_complexGaussianCoords (Na : ℕ) (σ : ℝ) :
    iIndepFun (fun (k : Fin (Na + 2)) (ω : ComplexGaussianSpace Na) ↦ ω k)
      (complexGaussianMeasure Na σ) := by
  rw [complexGaussianMeasure_def, complexGaussianCov_def]
  exact iIndepFun_eval_properComplexGaussianMeasure_diagonal (complexGaussianVar_nonneg Na σ)

/-- `gaussSignal` and `gaussAirsNoise · i` are independent. -/
theorem indepFun_gaussSignal_gaussAirsNoise (Na : ℕ) (σ : ℝ) (i : Fin Na) :
    gaussSignal ⟂ᵢ[complexGaussianMeasure Na σ] (fun ω ↦ gaussAirsNoise ω i) :=
  (iIndepFun_complexGaussianCoords Na σ).indepFun (succ_succ_ne_zero i).symm

/-- `gaussSignal` and `gaussAwgn` are independent. -/
theorem indepFun_gaussSignal_gaussAwgn (Na : ℕ) (σ : ℝ) :
    gaussSignal ⟂ᵢ[complexGaussianMeasure Na σ] gaussAwgn :=
  (iIndepFun_complexGaussianCoords Na σ).indepFun (one_ne_zero_fin (Na := Na)).symm

/-- `gaussAirsNoise · i` and `gaussAwgn` are independent. -/
theorem indepFun_gaussAirsNoise_gaussAwgn (Na : ℕ) (σ : ℝ) (i : Fin Na) :
    (fun ω ↦ gaussAirsNoise ω i) ⟂ᵢ[complexGaussianMeasure Na σ] gaussAwgn :=
  (iIndepFun_complexGaussianCoords Na σ).indepFun (succ_succ_ne_one i)

/-- Distinct coordinates of `gaussAirsNoise` are independent. -/
theorem indepFun_gaussAirsNoise_apply (Na : ℕ) (σ : ℝ) {i j : Fin Na} (hij : i ≠ j) :
    (fun ω ↦ gaussAirsNoise ω i) ⟂ᵢ[complexGaussianMeasure Na σ] (fun ω ↦ gaussAirsNoise ω j) :=
  (iIndepFun_complexGaussianCoords Na σ).indepFun (succ_succ_ne_succ_succ hij)

private lemma hasLaw_coord_eval (Na : ℕ) (σ : ℝ) (k : Fin (Na + 2)) :
    HasLaw (fun ω : ComplexGaussianSpace Na ↦ ω k)
      (circularComplexGaussianMeasure (complexGaussianVar Na σ k))
      (complexGaussianMeasure Na σ) := by
  rw [complexGaussianMeasure_def, complexGaussianCov_def]
  exact hasLaw_eval_properComplexGaussianMeasure_diagonal (complexGaussianVar_nonneg Na σ) k

/-- `gaussSignal` has law `CN(0, 1)` (`circularComplexGaussianMeasure 1`). -/
theorem hasLaw_gaussSignal (Na : ℕ) (σ : ℝ) :
    HasLaw gaussSignal (circularComplexGaussianMeasure 1) (complexGaussianMeasure Na σ) := by
  have h : (gaussSignal (Na := Na)) = fun ω ↦ ω 0 := funext gaussSignal_def
  rw [h, ← complexGaussianVar_zero Na σ]
  exact hasLaw_coord_eval Na σ 0

/-- `gaussAwgn` has law `CN(0, σ²)` (`circularComplexGaussianMeasure (σ ^ 2)`). -/
theorem hasLaw_gaussAwgn (Na : ℕ) (σ : ℝ) :
    HasLaw gaussAwgn (circularComplexGaussianMeasure (σ ^ 2)) (complexGaussianMeasure Na σ) := by
  have h : (gaussAwgn (Na := Na)) = fun ω ↦ ω 1 := funext gaussAwgn_def
  rw [h, ← complexGaussianVar_ne_zero Na σ (one_ne_zero_fin (Na := Na))]
  exact hasLaw_coord_eval Na σ 1

/-- Each AIRS noise component `gaussAirsNoise · i` has law `CN(0, σ²)`. -/
theorem hasLaw_gaussAirsNoise_apply (Na : ℕ) (σ : ℝ) (i : Fin Na) :
    HasLaw (fun ω ↦ gaussAirsNoise ω i) (circularComplexGaussianMeasure (σ ^ 2))
      (complexGaussianMeasure Na σ) := by
  simp only [gaussAirsNoise_apply]
  rw [← complexGaussianVar_ne_zero Na σ (succ_succ_ne_zero i)]
  exact hasLaw_coord_eval Na σ i.succ.succ

/-- The AIRS noise vector `gaussAirsNoise` has proper complex Gaussian law
`CN(0, σ² I_{Na})`. -/
theorem hasLaw_gaussAirsNoise (Na : ℕ) (σ : ℝ) :
    HasLaw gaussAirsNoise
      (properComplexGaussianMeasure 0
        (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin Na) (Fin Na) ℂ)))
      (complexGaussianMeasure Na σ) := by
  refine ⟨measurable_gaussAirsNoise.aemeasurable, ?_⟩
  let f : Fin Na → Fin (Na + 2) := fun i ↦ i.succ.succ
  have hcomp : (gaussAirsNoise (Na := Na)) = fun ω ↦ ω ∘ f := by
    funext ω i
    exact gaussAirsNoise_apply ω i
  have hsub : (complexGaussianCov Na σ).submatrix f f =
      ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin Na) (Fin Na) ℂ) := by
    ext i j
    simp only [Matrix.submatrix_apply, complexGaussianCov_def, Matrix.diagonal_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, f]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij, succ_succ_ne_succ_succ hij]
  have hzero : ((0 : Fin (Na + 2) → ℂ) ∘ f) = (0 : Fin Na → ℂ) := rfl
  rw [hcomp, complexGaussianMeasure_def,
    map_comp_properComplexGaussianMeasure 0 (complexGaussianCov_posSemidef Na σ) f, hzero, hsub]

private lemma memLp_two_coord_eval (Na : ℕ) (σ : ℝ) (k : Fin (Na + 2)) :
    MemLp (fun ω : ComplexGaussianSpace Na ↦ ω k) 2 (complexGaussianMeasure Na σ) := by
  rw [complexGaussianMeasure_def]
  exact memLp_apply_properComplexGaussianMeasure 0 (complexGaussianCov Na σ) k 2
    ENNReal.ofNat_ne_top

private lemma integrable_coord_eval (Na : ℕ) (σ : ℝ) (k : Fin (Na + 2)) :
    Integrable (fun ω : ComplexGaussianSpace Na ↦ ω k) (complexGaussianMeasure Na σ) :=
  (memLp_two_coord_eval Na σ k).integrable one_le_two

private lemma integrable_normSq_coord_eval (Na : ℕ) (σ : ℝ) (k : Fin (Na + 2)) :
    Integrable (fun ω : ComplexGaussianSpace Na ↦ ‖ω k‖ ^ 2) (complexGaussianMeasure Na σ) := by
  rw [complexGaussianMeasure_def]
  simpa only [Pi.zero_apply, sub_zero] using
    integrable_norm_sq_sub_eval_properComplexGaussianMeasure 0 (complexGaussianCov Na σ) k

private lemma integrable_coord_mul_conj (Na : ℕ) (σ : ℝ) (k₁ k₂ : Fin (Na + 2)) :
    Integrable (fun ω : ComplexGaussianSpace Na ↦ ω k₁ * star (ω k₂))
      (complexGaussianMeasure Na σ) := by
  rw [complexGaussianMeasure_def]
  simpa only [Pi.zero_apply, sub_zero] using
    integrable_mul_conj_sub_properComplexGaussianMeasure 0 (complexGaussianCov Na σ) k₁ k₂

private lemma integral_coord_eval (Na : ℕ) (σ : ℝ) (k : Fin (Na + 2)) :
    ∫ ω : ComplexGaussianSpace Na, ω k ∂(complexGaussianMeasure Na σ) = 0 := by
  have hlaw := hasLaw_coord_eval Na σ k
  have hid : ∫ z : ℂ, z ∂((complexGaussianMeasure Na σ).map (fun ω ↦ ω k)) =
      ∫ ω : ComplexGaussianSpace Na, ω k ∂(complexGaussianMeasure Na σ) :=
    integral_map hlaw.aemeasurable aestronglyMeasurable_id
  rw [← hid, hlaw.map_eq, integral_id_circularComplexGaussian]

private lemma integral_normSq_coord_eval (Na : ℕ) (σ : ℝ) (k : Fin (Na + 2)) :
    ∫ ω : ComplexGaussianSpace Na, ‖ω k‖ ^ 2 ∂(complexGaussianMeasure Na σ) =
      complexGaussianVar Na σ k := by
  rw [complexGaussianMeasure_def]
  have h := integral_norm_sq_sub_eval_properComplexGaussianMeasure 0
    (complexGaussianCov_posSemidef Na σ) k
  simpa only [Pi.zero_apply, sub_zero, complexGaussianCov_def, Matrix.diagonal_apply_eq,
    Complex.ofReal_re] using h

private lemma integral_coord_mul_conj_of_ne (Na : ℕ) (σ : ℝ) {k₁ k₂ : Fin (Na + 2)}
    (hk : k₁ ≠ k₂) :
    ∫ ω : ComplexGaussianSpace Na, ω k₁ * star (ω k₂) ∂(complexGaussianMeasure Na σ) = 0 := by
  rw [complexGaussianMeasure_def]
  have h := integral_mul_conj_sub_properComplexGaussianMeasure 0
    (complexGaussianCov_posSemidef Na σ) k₁ k₂
  simpa only [Pi.zero_apply, sub_zero, complexGaussianCov_def,
    Matrix.diagonal_apply_ne _ hk] using h

/-- `gaussSignal` is integrable under `complexGaussianMeasure`. -/
theorem integrable_gaussSignal (Na : ℕ) (σ : ℝ) :
    Integrable gaussSignal (complexGaussianMeasure Na σ) :=
  integrable_coord_eval Na σ 0

/-- Each coordinate `gaussAirsNoise · i` is integrable under `complexGaussianMeasure`. -/
theorem integrable_gaussAirsNoise_apply (Na : ℕ) (σ : ℝ) (i : Fin Na) :
    Integrable (fun ω ↦ gaussAirsNoise ω i) (complexGaussianMeasure Na σ) :=
  integrable_coord_eval Na σ i.succ.succ

/-- The vector `gaussAirsNoise` is integrable under `complexGaussianMeasure`. -/
theorem integrable_gaussAirsNoise (Na : ℕ) (σ : ℝ) :
    Integrable gaussAirsNoise (complexGaussianMeasure Na σ) := by
  have hrew : (gaussAirsNoise (Na := Na)) =
      fun ω ↦ ∑ i : Fin Na, (gaussAirsNoise ω i) • (Pi.single i (1 : ℂ) : Fin Na → ℂ) := by
    funext ω j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hrew]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    (integrable_gaussAirsNoise_apply Na σ i).smul_const (β := Fin Na → ℂ)
      (Pi.single i (1 : ℂ))

/-- `gaussAwgn` is integrable under `complexGaussianMeasure`. -/
theorem integrable_gaussAwgn (Na : ℕ) (σ : ℝ) :
    Integrable gaussAwgn (complexGaussianMeasure Na σ) :=
  integrable_coord_eval Na σ 1

/-- `‖gaussSignal‖²` is integrable under `complexGaussianMeasure`. -/
theorem integrable_normSq_gaussSignal (Na : ℕ) (σ : ℝ) :
    Integrable (fun ω ↦ ‖gaussSignal ω‖ ^ 2) (complexGaussianMeasure Na σ) :=
  integrable_normSq_coord_eval Na σ 0

/-- `‖gaussAirsNoise · i‖²` is integrable under `complexGaussianMeasure`. -/
theorem integrable_normSq_gaussAirsNoise (Na : ℕ) (σ : ℝ) (i : Fin Na) :
    Integrable (fun ω ↦ ‖gaussAirsNoise ω i‖ ^ 2) (complexGaussianMeasure Na σ) :=
  integrable_normSq_coord_eval Na σ i.succ.succ

/-- `‖gaussAwgn‖²` is integrable under `complexGaussianMeasure`. -/
theorem integrable_normSq_gaussAwgn (Na : ℕ) (σ : ℝ) :
    Integrable (fun ω ↦ ‖gaussAwgn ω‖ ^ 2) (complexGaussianMeasure Na σ) :=
  integrable_normSq_coord_eval Na σ 1

/-- `gaussSignal ∈ L²(complexGaussianMeasure Na σ)`. -/
theorem memLp_two_gaussSignal (Na : ℕ) (σ : ℝ) :
    MemLp gaussSignal 2 (complexGaussianMeasure Na σ) :=
  memLp_two_coord_eval Na σ 0

/-- `gaussAirsNoise · i ∈ L²(complexGaussianMeasure Na σ)`. -/
theorem memLp_two_gaussAirsNoise (Na : ℕ) (σ : ℝ) (i : Fin Na) :
    MemLp (fun ω ↦ gaussAirsNoise ω i) 2 (complexGaussianMeasure Na σ) :=
  memLp_two_coord_eval Na σ i.succ.succ

/-- `gaussAwgn ∈ L²(complexGaussianMeasure Na σ)`. -/
theorem memLp_two_gaussAwgn (Na : ℕ) (σ : ℝ) :
    MemLp gaussAwgn 2 (complexGaussianMeasure Na σ) :=
  memLp_two_coord_eval Na σ 1

/-- Distinct-coordinate AIRS noise cross products are integrable. -/
theorem integrable_gaussAirsNoise_mul_conj_gaussAirsNoise (Na : ℕ) (σ : ℝ)
    {i j : Fin Na} (_hij : i ≠ j) :
    Integrable (fun ω ↦ gaussAirsNoise ω i * star (gaussAirsNoise ω j))
      (complexGaussianMeasure Na σ) :=
  integrable_coord_mul_conj Na σ i.succ.succ j.succ.succ

/-- The cross product `gaussSignal * star (gaussAirsNoise · i)` is integrable. -/
theorem integrable_gaussSignal_mul_conj_gaussAirsNoise (Na : ℕ) (σ : ℝ) (i : Fin Na) :
    Integrable (fun ω ↦ gaussSignal ω * star (gaussAirsNoise ω i))
      (complexGaussianMeasure Na σ) :=
  integrable_coord_mul_conj Na σ 0 i.succ.succ

/-- The cross product `gaussSignal * star gaussAwgn` is integrable. -/
theorem integrable_gaussSignal_mul_conj_gaussAwgn (Na : ℕ) (σ : ℝ) :
    Integrable (fun ω ↦ gaussSignal ω * star (gaussAwgn ω)) (complexGaussianMeasure Na σ) :=
  integrable_coord_mul_conj Na σ 0 1

/-- The cross product `gaussAirsNoise · i * star gaussAwgn` is integrable. -/
theorem integrable_gaussAirsNoise_mul_conj_gaussAwgn (Na : ℕ) (σ : ℝ) (i : Fin Na) :
    Integrable (fun ω ↦ gaussAirsNoise ω i * star (gaussAwgn ω))
      (complexGaussianMeasure Na σ) :=
  integrable_coord_mul_conj Na σ i.succ.succ 1

/-- `gaussSignal` has zero mean. -/
@[simp]
theorem integral_gaussSignal (Na : ℕ) (σ : ℝ) :
    ∫ ω, gaussSignal ω ∂(complexGaussianMeasure Na σ) = 0 :=
  integral_coord_eval Na σ 0

/-- Each coordinate `gaussAirsNoise · i` has zero mean. -/
@[simp]
theorem integral_gaussAirsNoise_apply (Na : ℕ) (σ : ℝ) (i : Fin Na) :
    ∫ ω, gaussAirsNoise ω i ∂(complexGaussianMeasure Na σ) = 0 :=
  integral_coord_eval Na σ i.succ.succ

/-- The AIRS noise vector `gaussAirsNoise` has zero mean. -/
@[simp]
theorem integral_gaussAirsNoise (Na : ℕ) (σ : ℝ) :
    ∫ ω, gaussAirsNoise ω ∂(complexGaussianMeasure Na σ) = 0 := by
  have hlaw := hasLaw_gaussAirsNoise Na σ
  have hid : ∫ z : Fin Na → ℂ, z ∂((complexGaussianMeasure Na σ).map gaussAirsNoise) =
      ∫ ω, gaussAirsNoise ω ∂(complexGaussianMeasure Na σ) :=
    integral_map hlaw.aemeasurable aestronglyMeasurable_id
  rw [← hid, hlaw.map_eq, integral_id_properComplexGaussianMeasure]

/-- `gaussAwgn` has zero mean. -/
@[simp]
theorem integral_gaussAwgn (Na : ℕ) (σ : ℝ) :
    ∫ ω, gaussAwgn ω ∂(complexGaussianMeasure Na σ) = 0 :=
  integral_coord_eval Na σ 1

/-- The signal symbol has unit expected squared modulus: `𝔼[‖s‖²] = 1`. -/
@[simp]
theorem integral_normSq_gaussSignal (Na : ℕ) (σ : ℝ) :
    ∫ ω, ‖gaussSignal ω‖ ^ 2 ∂(complexGaussianMeasure Na σ) = 1 := by
  simp only [gaussSignal_def]
  rw [integral_normSq_coord_eval Na σ 0, complexGaussianVar_zero]

/-- Each AIRS noise component has expected squared modulus `σ²`: `𝔼[‖n_{a,i}‖²] = σ²`. -/
@[simp]
theorem integral_normSq_gaussAirsNoise (Na : ℕ) (σ : ℝ) (i : Fin Na) :
    ∫ ω, ‖gaussAirsNoise ω i‖ ^ 2 ∂(complexGaussianMeasure Na σ) = σ ^ 2 := by
  simp only [gaussAirsNoise_apply]
  rw [integral_normSq_coord_eval Na σ i.succ.succ,
    complexGaussianVar_ne_zero Na σ (succ_succ_ne_zero i)]

/-- The receiver AWGN has expected squared modulus `σ²`: `𝔼[‖z‖²] = σ²`. -/
@[simp]
theorem integral_normSq_gaussAwgn (Na : ℕ) (σ : ℝ) :
    ∫ ω, ‖gaussAwgn ω‖ ^ 2 ∂(complexGaussianMeasure Na σ) = σ ^ 2 := by
  simp only [gaussAwgn_def]
  rw [integral_normSq_coord_eval Na σ 1,
    complexGaussianVar_ne_zero Na σ (one_ne_zero_fin (Na := Na))]

/-- Distinct AIRS noise components are uncorrelated: `𝔼[n_{a,i} * star n_{a,j}] = 0`. -/
theorem integral_gaussAirsNoise_mul_conj_gaussAirsNoise (Na : ℕ) (σ : ℝ)
    {i j : Fin Na} (hij : i ≠ j) :
    ∫ ω, gaussAirsNoise ω i * star (gaussAirsNoise ω j) ∂(complexGaussianMeasure Na σ) = 0 :=
  integral_coord_mul_conj_of_ne Na σ (succ_succ_ne_succ_succ hij)

/-- The signal and each AIRS noise component are uncorrelated:
`𝔼[s * star n_{a,i}] = 0`. -/
theorem integral_gaussSignal_mul_conj_gaussAirsNoise (Na : ℕ) (σ : ℝ) (i : Fin Na) :
    ∫ ω, gaussSignal ω * star (gaussAirsNoise ω i) ∂(complexGaussianMeasure Na σ) = 0 :=
  integral_coord_mul_conj_of_ne Na σ (succ_succ_ne_zero i).symm

/-- The signal and receiver AWGN are uncorrelated: `𝔼[s * star z] = 0`. -/
theorem integral_gaussSignal_mul_conj_gaussAwgn (Na : ℕ) (σ : ℝ) :
    ∫ ω, gaussSignal ω * star (gaussAwgn ω) ∂(complexGaussianMeasure Na σ) = 0 :=
  integral_coord_mul_conj_of_ne Na σ (one_ne_zero_fin (Na := Na)).symm

/-- Each AIRS noise component and receiver AWGN are uncorrelated:
`𝔼[n_{a,i} * star z] = 0`. -/
theorem integral_gaussAirsNoise_mul_conj_gaussAwgn (Na : ℕ) (σ : ℝ) (i : Fin Na) :
    ∫ ω, gaussAirsNoise ω i * star (gaussAwgn ω) ∂(complexGaussianMeasure Na σ) = 0 :=
  integral_coord_mul_conj_of_ne Na σ (succ_succ_ne_one i)

/-- Circular properness (vanishing pseudo-covariance): `𝔼[Z_i Z_j] = 0` for all coordinates
`i, j` of `complexGaussianMeasure Na σ`. -/
theorem integral_mul_properComplexGaussian (Na : ℕ) (σ : ℝ) (i j : Fin (Na + 2)) :
    ∫ ω : ComplexGaussianSpace Na, ω i * ω j ∂(complexGaussianMeasure Na σ) = 0 := by
  rw [complexGaussianMeasure_def]
  simpa only [Pi.zero_apply, sub_zero] using
    integral_mul_sub_properComplexGaussianMeasure 0 (complexGaussianCov_posSemidef Na σ) i j

/-- Expected squared norm of a deterministic linear combination of the AIRS noise vector:
`𝔼[‖∑ i, b i * n_{a,i}‖²] = (∑ i, ‖b i‖²) * σ²`. -/
theorem integral_normSq_weighted_gaussAirsNoise (Na : ℕ) (σ : ℝ) (b : Fin Na → ℂ) :
    ∫ ω, ‖∑ i, b i * gaussAirsNoise ω i‖ ^ 2 ∂(complexGaussianMeasure Na σ) =
      (∑ i, ‖b i‖ ^ 2) * σ ^ 2 :=
  integral_normSq_sum_of_uncorrelated b (fun ω i ↦ gaussAirsNoise ω i)
    (fun i ↦ integrable_normSq_gaussAirsNoise Na σ i)
    (fun _ _ hij ↦ integrable_gaussAirsNoise_mul_conj_gaussAirsNoise Na σ hij)
    (fun _ _ hij ↦ integral_gaussAirsNoise_mul_conj_gaussAirsNoise Na σ hij)
    (fun i ↦ integral_normSq_gaussAirsNoise Na σ i)

/-- Expected reflected signal power at a single AIRS element:
`𝔼[‖c * s + d * n_{a,i}‖²] = ‖c‖² + ‖d‖² * σ²`. -/
theorem integral_normSq_signal_add_single_airsNoise (Na : ℕ) (σ : ℝ) (c d : ℂ) (i : Fin Na) :
    ∫ ω, ‖c * gaussSignal ω + d * gaussAirsNoise ω i‖ ^ 2 ∂(complexGaussianMeasure Na σ) =
      ‖c‖ ^ 2 + ‖d‖ ^ 2 * σ ^ 2 := by
  have hX := integrable_normSq_const_mul c (integrable_normSq_gaussSignal Na σ)
  have hY := integrable_normSq_const_mul d (integrable_normSq_gaussAirsNoise Na σ i)
  have hXY_rew : (fun ω : ComplexGaussianSpace Na ↦
      (c * gaussSignal ω) * star (d * gaussAirsNoise ω i)) =
      fun ω ↦ (c * star d) * (gaussSignal ω * star (gaussAirsNoise ω i)) := by
    ext ω
    rw [star_mul']
    ring
  have hXY : Integrable (fun ω : ComplexGaussianSpace Na ↦
      (c * gaussSignal ω) * star (d * gaussAirsNoise ω i)) (complexGaussianMeasure Na σ) :=
    hXY_rew ▸ (integrable_gaussSignal_mul_conj_gaussAirsNoise Na σ i).const_mul (c * star d)
  have h_uncorr : ∫ ω : ComplexGaussianSpace Na,
      (c * gaussSignal ω) * star (d * gaussAirsNoise ω i) ∂(complexGaussianMeasure Na σ) = 0 := by
    rw [hXY_rew, integral_const_mul, integral_gaussSignal_mul_conj_gaussAirsNoise, mul_zero]
  rw [integral_normSq_add_of_uncorrelated hX hY hXY h_uncorr, integral_normSq_const_mul,
    integral_normSq_const_mul, integral_normSq_gaussSignal, integral_normSq_gaussAirsNoise,
    mul_one]

/-- Expected received WPT power (signal plus amplified AIRS noise, excluding receiver AWGN):
`𝔼[‖a * s + ∑ i, b i * n_{a,i}‖²] = ‖a‖² + (∑ i, ‖b i‖²) * σ²`. -/
theorem integral_normSq_signal_add_airsNoise (Na : ℕ) (σ : ℝ) (a : ℂ) (b : Fin Na → ℂ) :
    ∫ ω, ‖a * gaussSignal ω + ∑ i, b i * gaussAirsNoise ω i‖ ^ 2
        ∂(complexGaussianMeasure Na σ) =
      ‖a‖ ^ 2 + (∑ i, ‖b i‖ ^ 2) * σ ^ 2 := by
  have hX := integrable_normSq_const_mul a (integrable_normSq_gaussSignal Na σ)
  have hY := integrable_normSq_sum b (fun ω i ↦ gaussAirsNoise ω i)
    (fun i ↦ integrable_normSq_gaussAirsNoise Na σ i)
    (fun _ _ hij ↦ integrable_gaussAirsNoise_mul_conj_gaussAirsNoise Na σ hij)
  have hXY_rew : (fun ω : ComplexGaussianSpace Na ↦
      (a * gaussSignal ω) * star (∑ i, b i * gaussAirsNoise ω i)) =
      fun ω ↦ a * (gaussSignal ω * star (∑ i, b i * gaussAirsNoise ω i)) := by
    ext ω
    ring
  have hXY0 : Integrable (fun ω : ComplexGaussianSpace Na ↦
      gaussSignal ω * star (∑ i, b i * gaussAirsNoise ω i)) (complexGaussianMeasure Na σ) :=
    integrable_mul_conj_sum_right b gaussSignal (fun ω i ↦ gaussAirsNoise ω i)
      (fun i ↦ integrable_gaussSignal_mul_conj_gaussAirsNoise Na σ i)
  have hXY : Integrable (fun ω : ComplexGaussianSpace Na ↦
      (a * gaussSignal ω) * star (∑ i, b i * gaussAirsNoise ω i))
      (complexGaussianMeasure Na σ) :=
    hXY_rew ▸ hXY0.const_mul a
  have h_uncorr0 : ∫ ω : ComplexGaussianSpace Na,
      gaussSignal ω * star (∑ i, b i * gaussAirsNoise ω i) ∂(complexGaussianMeasure Na σ) = 0 :=
    integral_mul_conj_sum_right_eq_zero b gaussSignal (fun ω i ↦ gaussAirsNoise ω i)
      (fun i ↦ integrable_gaussSignal_mul_conj_gaussAirsNoise Na σ i)
      (fun i ↦ integral_gaussSignal_mul_conj_gaussAirsNoise Na σ i)
  have h_uncorr : ∫ ω : ComplexGaussianSpace Na,
      (a * gaussSignal ω) * star (∑ i, b i * gaussAirsNoise ω i)
        ∂(complexGaussianMeasure Na σ) = 0 := by
    rw [hXY_rew, integral_const_mul, h_uncorr0, mul_zero]
  rw [integral_normSq_add_of_uncorrelated hX hY hXY h_uncorr, integral_normSq_const_mul,
    integral_normSq_gaussSignal, mul_one, integral_normSq_weighted_gaussAirsNoise]

/-- Expected total received signal power at the user (signal plus amplified AIRS noise plus
receiver AWGN):
`𝔼[‖a * s + ∑ i, b i * n_{a,i} + z‖²] = ‖a‖² + (∑ i, ‖b i‖²) * σ² + σ²`. -/
theorem integral_normSq_signal_add_airsNoise_add_awgn (Na : ℕ) (σ : ℝ) (a : ℂ)
    (b : Fin Na → ℂ) :
    ∫ ω, ‖a * gaussSignal ω + (∑ i, b i * gaussAirsNoise ω i) + gaussAwgn ω‖ ^ 2
        ∂(complexGaussianMeasure Na σ) =
      ‖a‖ ^ 2 + (∑ i, ‖b i‖ ^ 2) * σ ^ 2 + σ ^ 2 := by
  have hX1 := integrable_normSq_const_mul a (integrable_normSq_gaussSignal Na σ)
  have hX2 := integrable_normSq_sum b (fun ω i ↦ gaussAirsNoise ω i)
    (fun i ↦ integrable_normSq_gaussAirsNoise Na σ i)
    (fun _ _ hij ↦ integrable_gaussAirsNoise_mul_conj_gaussAirsNoise Na σ hij)
  have hX12_rew : (fun ω : ComplexGaussianSpace Na ↦
      (a * gaussSignal ω) * star (∑ i, b i * gaussAirsNoise ω i)) =
      fun ω ↦ a * (gaussSignal ω * star (∑ i, b i * gaussAirsNoise ω i)) := by
    ext ω
    ring
  have hX12 : Integrable (fun ω : ComplexGaussianSpace Na ↦
      (a * gaussSignal ω) * star (∑ i, b i * gaussAirsNoise ω i))
      (complexGaussianMeasure Na σ) :=
    hX12_rew ▸ (integrable_mul_conj_sum_right b gaussSignal (fun ω i ↦ gaussAirsNoise ω i)
      (fun i ↦ integrable_gaussSignal_mul_conj_gaussAirsNoise Na σ i)).const_mul a
  have hX : Integrable (fun ω : ComplexGaussianSpace Na ↦
      ‖a * gaussSignal ω + ∑ i, b i * gaussAirsNoise ω i‖ ^ 2)
      (complexGaussianMeasure Na σ) :=
    integrable_normSq_add hX1 hX2 hX12
  have hY := integrable_normSq_gaussAwgn Na σ
  have hXY_rew : (fun ω : ComplexGaussianSpace Na ↦
      (a * gaussSignal ω + ∑ i, b i * gaussAirsNoise ω i) * star (gaussAwgn ω)) =
      fun ω ↦ a * (gaussSignal ω * star (gaussAwgn ω)) +
        (∑ i, b i * gaussAirsNoise ω i) * star (gaussAwgn ω) := by
    ext ω
    ring
  have h_sig_z : Integrable (fun ω : ComplexGaussianSpace Na ↦
      a * (gaussSignal ω * star (gaussAwgn ω))) (complexGaussianMeasure Na σ) :=
    (integrable_gaussSignal_mul_conj_gaussAwgn Na σ).const_mul a
  have h_na_z : Integrable (fun ω : ComplexGaussianSpace Na ↦
      (∑ i, b i * gaussAirsNoise ω i) * star (gaussAwgn ω)) (complexGaussianMeasure Na σ) :=
    integrable_sum_mul_conj_left b (fun ω i ↦ gaussAirsNoise ω i) gaussAwgn
      (fun i ↦ integrable_gaussAirsNoise_mul_conj_gaussAwgn Na σ i)
  have hXY : Integrable (fun ω : ComplexGaussianSpace Na ↦
      (a * gaussSignal ω + ∑ i, b i * gaussAirsNoise ω i) * star (gaussAwgn ω))
      (complexGaussianMeasure Na σ) :=
    hXY_rew ▸ h_sig_z.add h_na_z
  have h_uncorr : ∫ ω : ComplexGaussianSpace Na,
      (a * gaussSignal ω + ∑ i, b i * gaussAirsNoise ω i) * star (gaussAwgn ω)
        ∂(complexGaussianMeasure Na σ) = 0 := by
    rw [hXY_rew, integral_add h_sig_z h_na_z, integral_const_mul,
      integral_gaussSignal_mul_conj_gaussAwgn, mul_zero,
      integral_sum_mul_conj_left_eq_zero b (fun ω i ↦ gaussAirsNoise ω i) gaussAwgn
        (fun i ↦ integrable_gaussAirsNoise_mul_conj_gaussAwgn Na σ i)
        (fun i ↦ integral_gaussAirsNoise_mul_conj_gaussAwgn Na σ i),
      add_zero]
  rw [integral_normSq_add_of_uncorrelated hX hY hXY h_uncorr,
    integral_normSq_signal_add_airsNoise, integral_normSq_gaussAwgn]

end ComplexGaussianSpace

end Papers.arxiv_2301_05469
