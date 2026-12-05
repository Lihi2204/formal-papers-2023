module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vered Paslev, Wasim Huleihel, "Testing
   Dependency of Unlabeled Databases", arXiv:2311.05874, https://arxiv.org/abs/2311.05874, DOI:
   https://doi.org/10.1109/tit.2024.3442977. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05874.LowerBounds
public import Papers.arxiv_2311_05874.LikelihoodRatioTests
public import Papers.arxiv_2311_05874.SumTest
public import Papers.arxiv_2311_05874.CountTest
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.Hermite.Basis
import PaperLib.Analysis.SpecialFunctions.Mehler
import TauCeti.Probability.Distributions.Gaussian.Mehler
import TauCeti.Probability.Distributions.Gaussian.Hermite.Parseval
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.RingTheory.Polynomial.Hermite.Derivative
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Correlated Gaussian Database Examples (arXiv:2311.05874)

Formalization of the correlated bivariate Gaussian database examples from Vered Paslev and
Wasim Huleihel, *Testing Dependency of Unlabeled Databases* (`arXiv:2311.05874v1`), covering
both lower-bound specialization (Example 1) and upper-bound specialization for the GLRT, sum test,
and count test (Example 3), using only standard Lean axioms.

## Main results

- **Gaussian pair measures and Mehler kernel**: `stdGaussian1D`, `gaussianNullMeasure`,
  `gaussianJointMeasure`, `gaussianLikelihoodKernel`, `gaussianJointMeasure_eq_withDensity`,
  `likelihoodKernel_gaussianJointMeasure_ae_eq`, `llr_gaussianJointMeasure_ae_eq`.
- **Example 1 (Mehler expansion, Hermite spectrum, and lower bounds)**:
  `hasSum_gaussianLikelihoodKernel`, `memLp_likelihoodKernel_gaussianJointMeasure`,
  `integral_sq_likelihoodKernel_gaussianJointMeasure`, `likelihoodIntegralCLM_gaussianHermite`,
  `kernelSingVals_gaussianJointMeasure`, `spectralRatioSum_gaussian_le`, `eigPowSum_gaussian_one`,
  `gaussian_weak_detection_lower_bound`, `gaussian_strong_detection_lower_bound_const_d`.
- **Example 3 (CGFs, KL divergences, Cramér exponents, and test upper bounds)**:
  `integrableExpSet_gaussianLLR_Q`, `cgf_gaussianLLR_Q`, `integrableExpSet_gaussianLLR_P`,
  `cgf_gaussianLLR_P`, `klDiv_gaussian_P_Q`, `klDiv_gaussian_Q_P`, `symmKLDiv_gaussian`,
  `cramerRate_gaussian_Q_zero_ge`, `cramerRate_gaussian_P_zero_ge`,
  `eighth_sq_le_cramerRate_gaussian_zero`, `gaussian_glrt_strong_detection`,
  `centeredLLR_gaussian_ae_eq`, `variance_centeredLLR_gaussian_Q`,
  `variance_centeredLLR_gaussian_P`, `gaussian_sum_strong_detection`,
  `gaussian_count_strong_detection`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2311.05874v1`):
- Example 1 (`\label{exmp:Gaussian}`, `\eqref{eqn:GaussianLike}`, `\eqref{eqn:condExample1}`,
  `\eqref{eqn:condExample2}`, lines 276--308).
- Example 3 (`\eqref{eqn:EQExamp}`, lines 426--465).

## Formalization Notes

In `main.tex` (`arXiv:2311.05874v1`), Example 3 contains algebraic
typos in the null-hypothesis MGF/CGF and Cramér exponent formulas (lines 437, 441, 445, 450):
- Line 437 writes `1 - (1 - 2\lambda)^2 \rho^2` and line 441 writes `1 - (1 - 2\lambda^2)\rho^2`
  instead of `1 - (1 - \lambda)^2 \rho^2` (domain `|1 - \lambda| \cdot |\rho| < 1`).
- Line 445 omits `+\frac{1}{2}\log(1 - \rho^2/4)` from `-\psi_Q(1/2)`, whereas the exact value
  equals `-\psi_P(-1/2) = -\frac{1}{4}\log(1 - \rho^2) + \frac{1}{2}\log(1 - \rho^2/4)`.
- Line 450 writes the convergence domain of `\psi_P(\lambda)` as `-1/\rho^2 < \lambda < 1/\rho^2`
  instead of `|\lambda| \cdot |\rho| < 1`.
The sharp corrected formulas are proved below and yield all stated asymptotic thresholds
(`d \rho^2 = \omega(\log n)` for GLRT, `d \rho^2 = \omega(1)` for the sum test, and
`\rho^2 = 1 - o(n^{-4/d})` for the count test).
-/

public section

namespace Papers.arxiv_2311_05874

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators InnerProductSpace

/-! ### 1. Canonical Gaussian pair measures and Mehler likelihood kernel -/

section GaussianPairMeasures

/-- Standard one-dimensional Gaussian measure $\mathcal{N}(0, 1)$ on $\mathbb{R}$. -/
noncomputable abbrev stdGaussian1D : Measure ℝ := ProbabilityTheory.gaussianReal 0 1

/-- Definitional unfolding of `stdGaussian1D`. -/
theorem stdGaussian1D_def : stdGaussian1D = ProbabilityTheory.gaussianReal 0 1 := by rfl

/-- Null product measure $Q_{XY} = \mathcal{N}(0, 1) \otimes \mathcal{N}(0, 1)$ on
$\mathbb{R} \times \mathbb{R}$. -/
noncomputable abbrev gaussianNullMeasure : Measure (ℝ × ℝ) :=
  stdGaussian1D.prod stdGaussian1D

/-- Definitional unfolding of `gaussianNullMeasure`. -/
theorem gaussianNullMeasure_def : gaussianNullMeasure = stdGaussian1D.prod stdGaussian1D := by rfl

/-- Correlated bivariate Gaussian measure $P_{XY} = \mathcal{N}(0, \Sigma_\rho)$ with unit
variances and correlation $\rho$, realized as the pushforward of `gaussianNullMeasure` under
$(x, z) \mapsto (x, \rho x + \sqrt{1 - \rho^2} z)$. -/
noncomputable def gaussianJointMeasure (ρ : ℝ) : Measure (ℝ × ℝ) :=
  gaussianNullMeasure.map (fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2))

/-- Definitional unfolding of `gaussianJointMeasure`. -/
theorem gaussianJointMeasure_def (ρ : ℝ) :
    gaussianJointMeasure ρ =
      gaussianNullMeasure.map (fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2)) := by
  rfl

/-- Mehler likelihood-ratio kernel `\mathcal{L}(x, y)` (`\eqref{eqn:GaussianLike}`). -/
noncomputable def gaussianLikelihoodKernel (ρ x y : ℝ) : ℝ :=
  (Real.sqrt (1 - ρ ^ 2))⁻¹ *
    Real.exp ((-(x ^ 2 + y ^ 2) * ρ ^ 2 + 2 * x * y * ρ) / (2 * (1 - ρ ^ 2)))

/-- Definitional unfolding of `gaussianLikelihoodKernel`. -/
theorem gaussianLikelihoodKernel_def (ρ x y : ℝ) :
    gaussianLikelihoodKernel ρ x y =
      (Real.sqrt (1 - ρ ^ 2))⁻¹ *
        Real.exp ((-(x ^ 2 + y ^ 2) * ρ ^ 2 + 2 * x * y * ρ) / (2 * (1 - ρ ^ 2))) := by
  rfl

private lemma one_sub_sq_pos {ρ : ℝ} (hρ : |ρ| < 1) : 0 < 1 - ρ ^ 2 := by
  have : ρ ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg ρ]
  linarith

private lemma measurable_gaussianMap (ρ : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2)) :=
  measurable_fst.prodMk
    ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd))

/-- `gaussianJointMeasure ρ` is a probability measure for every `ρ : ℝ`. -/
theorem isProbabilityMeasure_gaussianJointMeasure (ρ : ℝ) :
    IsProbabilityMeasure (gaussianJointMeasure ρ) := by
  rw [gaussianJointMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_gaussianMap ρ).aemeasurable).mpr
    inferInstance

/-- First marginal of `gaussianJointMeasure ρ` is `stdGaussian1D`. -/
theorem gaussianJointMeasure_map_fst (ρ : ℝ) :
    (gaussianJointMeasure ρ).map Prod.fst = stdGaussian1D := by
  rw [gaussianJointMeasure_def, Measure.map_map measurable_fst (measurable_gaussianMap ρ)]
  change gaussianNullMeasure.map Prod.fst = stdGaussian1D
  rw [gaussianNullMeasure_def, Measure.map_fst_prod]; simp

/-- Second marginal of `gaussianJointMeasure ρ` is `stdGaussian1D` whenever `|ρ| < 1`. -/
theorem gaussianJointMeasure_map_snd {ρ : ℝ} (hρ : |ρ| < 1) :
    (gaussianJointMeasure ρ).map Prod.snd = stdGaussian1D := by
  rw [gaussianJointMeasure_def, Measure.map_map measurable_snd (measurable_gaussianMap ρ)]
  change gaussianNullMeasure.map (fun p : ℝ × ℝ ↦ ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2) =
    stdGaussian1D
  rw [gaussianNullMeasure_def, stdGaussian1D_def]
  have hab : ρ ^ 2 + Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 := by
    rw [Real.sq_sqrt (one_sub_sq_pos hρ).le]; ring
  exact TauCeti.Probability.gaussianReal_map_linear_combination ρ (Real.sqrt (1 - ρ ^ 2)) hab

private lemma gaussianLikelihoodKernel_pos {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    0 < gaussianLikelihoodKernel ρ x y := by
  rw [gaussianLikelihoodKernel_def]
  have h1 : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr (one_sub_sq_pos hρ)
  positivity

private lemma gaussianLikelihoodKernel_symm (ρ x y : ℝ) :
    gaussianLikelihoodKernel ρ x y = gaussianLikelihoodKernel ρ y x := by
  rw [gaussianLikelihoodKernel_def, gaussianLikelihoodKernel_def]; congr 2; ring

private lemma measurable_gaussianLikelihoodKernel (ρ : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ gaussianLikelihoodKernel ρ p.1 p.2) :=
  (by simp only [gaussianLikelihoodKernel_def]; fun_prop : Continuous _).measurable

private lemma gaussianPDFReal_shift_eq {ρ : ℝ} (hρ : |ρ| < 1) (x z : ℝ) :
    (Real.sqrt (1 - ρ ^ 2))⁻¹ *
        gaussianPDFReal 0 1 ((z - ρ * x) / Real.sqrt (1 - ρ ^ 2)) =
      gaussianLikelihoodKernel ρ x z * gaussianPDFReal 0 1 z := by
  have h1 : 0 < 1 - ρ ^ 2 := one_sub_sq_pos hρ
  have hsq : Real.sqrt (1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1.le
  rw [gaussianLikelihoodKernel_def, gaussianPDFReal_def]
  simp only [sub_zero, NNReal.coe_one, mul_one]
  have hexp : -((z - ρ * x) / Real.sqrt (1 - ρ ^ 2)) ^ 2 / 2 =
      (-(x ^ 2 + z ^ 2) * ρ ^ 2 + 2 * x * z * ρ) / (2 * (1 - ρ ^ 2)) + -(z ^ 2) / 2 := by
    rw [div_pow, hsq]; field_simp [h1.ne']; ring
  rw [hexp, Real.exp_add]; ring

private lemma lintegral_comp_add_mul_left {a s : ℝ} (hs : 0 < s) {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ y : ℝ, g (a + s * y) ∂volume = ENNReal.ofReal s⁻¹ * ∫⁻ z : ℝ, g z ∂volume := by
  have h1 : ∫⁻ y : ℝ, g (a + s * y) ∂volume = ∫⁻ u : ℝ, g (a + u) ∂(volume.map (s * ·)) :=
    (lintegral_map (hg.comp (measurable_const_add a)) (measurable_const_mul s)).symm
  rw [h1, Real.map_volume_mul_left hs.ne', lintegral_smul_measure, smul_eq_mul,
    abs_of_pos (inv_pos.mpr hs), lintegral_add_left_eq_self g a]

private lemma lintegral_stdGaussian1D (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ y : ℝ, f y ∂stdGaussian1D =
      ∫⁻ y : ℝ, f y * ENNReal.ofReal (gaussianPDFReal 0 1 y) ∂volume := by
  rw [stdGaussian1D_def, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hf]
  congr 1; ext y; simp only [Pi.mul_apply, gaussianPDF_def]; rw [mul_comm]

/-- Exact density representation `gaussianJointMeasure ρ = gaussianNullMeasure.withDensity L`
for `|ρ| < 1`. -/
theorem gaussianJointMeasure_eq_withDensity {ρ : ℝ} (hρ : |ρ| < 1) :
    gaussianJointMeasure ρ =
      gaussianNullMeasure.withDensity
        (fun p ↦ ENNReal.ofReal (gaussianLikelihoodKernel ρ p.1 p.2)) := by
  classical
  have hs : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr (one_sub_sq_pos hρ)
  set s := Real.sqrt (1 - ρ ^ 2)
  ext A hA
  have hL_meas := (measurable_gaussianLikelihoodKernel ρ).ennreal_ofReal
  rw [gaussianJointMeasure_def, Measure.map_apply (measurable_gaussianMap ρ) hA,
    withDensity_apply _ hA, ← lintegral_indicator_one (measurable_gaussianMap ρ hA),
    ← lintegral_indicator hA, gaussianNullMeasure_def,
    lintegral_prod _ (measurable_one.indicator (measurable_gaussianMap ρ hA)).aemeasurable,
    lintegral_prod _ (hL_meas.indicator hA).aemeasurable]
  congr 1; ext x
  have hmL : Measurable (fun y : ℝ ↦
      ((fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + s * p.2)) ⁻¹' A).indicator
        (1 : ℝ × ℝ → ℝ≥0∞) (x, y)) :=
    (measurable_one.indicator (measurable_gaussianMap ρ hA)).comp
      (measurable_const.prodMk measurable_id)
  have hmR : Measurable (fun z : ℝ ↦
      A.indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal (gaussianLikelihoodKernel ρ p.1 p.2)) (x, z)) :=
    (hL_meas.indicator hA).comp (measurable_const.prodMk measurable_id)
  rw [lintegral_stdGaussian1D _ hmL, lintegral_stdGaussian1D _ hmR]
  let g : ℝ → ℝ≥0∞ := fun z ↦
    A.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, z) *
      ENNReal.ofReal (gaussianPDFReal 0 1 ((z - ρ * x) / s))
  have hg : Measurable g :=
    ((measurable_one.indicator hA).comp (measurable_const.prodMk measurable_id)).mul
      (((measurable_gaussianPDFReal 0 1).comp
        ((measurable_id.sub measurable_const).div_const s)).ennreal_ofReal)
  simp_rw [show ∀ y : ℝ,
      ((fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + s * p.2)) ⁻¹' A).indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, y) *
          ENNReal.ofReal (gaussianPDFReal 0 1 y) = g (ρ * x + s * y) from fun y ↦ by
    have hdiv : (ρ * x + s * y - ρ * x) / s = y := by field_simp [hs.ne']; ring
    simp only [g, hdiv, Set.indicator_apply, Set.mem_preimage, Pi.one_apply]]
  rw [lintegral_comp_add_mul_left hs hg, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1; ext z
  simp only [g, Set.indicator_apply, Pi.one_apply]
  split_ifs with hz
  · rw [one_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hs.le),
      gaussianPDFReal_shift_eq hρ x z,
      ENNReal.ofReal_mul (gaussianLikelihoodKernel_pos hρ x z).le]
  · simp

/-- Symmetry of `gaussianJointMeasure ρ` under swapping coordinates. -/
theorem gaussianJointMeasure_map_swap {ρ : ℝ} (hρ : |ρ| < 1) :
    (gaussianJointMeasure ρ).map Prod.swap = gaussianJointMeasure ρ := by
  classical
  rw [gaussianJointMeasure_eq_withDensity hρ]
  ext A hA
  rw [Measure.map_apply measurable_swap hA, withDensity_apply _ (measurable_swap hA),
    withDensity_apply _ hA, ← lintegral_indicator (measurable_swap hA), ← lintegral_indicator hA]
  have hmp : MeasurePreserving Prod.swap gaussianNullMeasure gaussianNullMeasure :=
    ⟨measurable_swap, by rw [gaussianNullMeasure_def, Measure.prod_swap]⟩
  rw [← hmp.lintegral_comp_emb MeasurableEquiv.prodComm.measurableEmbedding]
  congr 1; ext ⟨x, y⟩
  simp only [Set.indicator_apply, Set.mem_preimage, Prod.swap_prod_mk,
    gaussianLikelihoodKernel_symm ρ y x]

/-- Absolute continuity `gaussianJointMeasure ρ ≪ gaussianNullMeasure` for `|ρ| < 1`. -/
theorem gaussianJointMeasure_ac_null {ρ : ℝ} (hρ : |ρ| < 1) :
    gaussianJointMeasure ρ ≪ gaussianNullMeasure := by
  rw [gaussianJointMeasure_eq_withDensity hρ]; exact withDensity_absolutelyContinuous _ _

/-- Reverse absolute continuity `gaussianNullMeasure ≪ gaussianJointMeasure ρ` for `|ρ| < 1`. -/
theorem gaussianNullMeasure_ac_joint {ρ : ℝ} (hρ : |ρ| < 1) :
    gaussianNullMeasure ≪ gaussianJointMeasure ρ := by
  rw [gaussianJointMeasure_eq_withDensity hρ]
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
  rw [withDensity_apply _ hs, lintegral_eq_zero_iff
    (measurable_gaussianLikelihoodKernel ρ).ennreal_ofReal] at h0
  have hfalse : ∀ᵐ p ∂gaussianNullMeasure.restrict s, False := by
    filter_upwards [h0] with p hp
    exact (ENNReal.ofReal_pos.mpr (gaussianLikelihoodKernel_pos hρ p.1 p.2)).ne' hp
  have huniv : (gaussianNullMeasure.restrict s) Set.univ = 0 := by
    have h1 : (gaussianNullMeasure.restrict s) {p : ℝ × ℝ | ¬ False} = 0 := hfalse
    simpa only [not_false_eq_true, Set.ofPred_true] using h1
  simpa [Measure.restrict_apply_univ] using huniv

/-- Almost-everywhere identification of the Radon--Nikodym likelihood kernel with
`gaussianLikelihoodKernel ρ`. -/
theorem likelihoodKernel_gaussianJointMeasure_ae_eq {ρ : ℝ} (hρ : |ρ| < 1) :
    likelihoodKernel stdGaussian1D (gaussianJointMeasure ρ) =ᵐ[gaussianNullMeasure]
      fun p ↦ gaussianLikelihoodKernel ρ p.1 p.2 := by
  have hrn : (gaussianJointMeasure ρ).rnDeriv gaussianNullMeasure =ᵐ[gaussianNullMeasure]
      fun p ↦ ENNReal.ofReal (gaussianLikelihoodKernel ρ p.1 p.2) := by
    rw [gaussianJointMeasure_eq_withDensity hρ]
    exact Measure.rnDeriv_withDensity gaussianNullMeasure
      (measurable_gaussianLikelihoodKernel ρ).ennreal_ofReal
  filter_upwards [hrn] with p hp
  rw [likelihoodKernel_apply, ← gaussianNullMeasure_def, hp,
    ENNReal.toReal_ofReal (gaussianLikelihoodKernel_pos hρ p.1 p.2).le]

/-- Almost-everywhere formula for `llr (gaussianJointMeasure ρ) gaussianNullMeasure` under
`gaussianNullMeasure`. -/
theorem llr_gaussianJointMeasure_ae_eq {ρ : ℝ} (hρ : |ρ| < 1) :
    llr (gaussianJointMeasure ρ) gaussianNullMeasure =ᵐ[gaussianNullMeasure]
      fun p ↦ -(1 / 2 : ℝ) * Real.log (1 - ρ ^ 2) +
        (-(p.1 ^ 2 + p.2 ^ 2) * ρ ^ 2 + 2 * p.1 * p.2 * ρ) / (2 * (1 - ρ ^ 2)) := by
  have h1 : 0 < 1 - ρ ^ 2 := one_sub_sq_pos hρ
  have hs : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr h1
  filter_upwards [likelihoodKernel_gaussianJointMeasure_ae_eq hρ] with p hp
  have hrn : ((gaussianJointMeasure ρ).rnDeriv gaussianNullMeasure p).toReal =
      gaussianLikelihoodKernel ρ p.1 p.2 := by
    simpa only [likelihoodKernel_apply, ← gaussianNullMeasure_def] using hp
  rw [llr_def]; dsimp only
  rw [hrn, gaussianLikelihoodKernel_def, Real.log_mul (inv_ne_zero hs.ne') (Real.exp_pos _).ne',
    Real.log_inv, Real.log_sqrt h1.le, Real.log_exp]
  ring

/-- Almost-everywhere formula for `llr (gaussianJointMeasure ρ) gaussianNullMeasure` under
`gaussianJointMeasure ρ`. -/
theorem llr_gaussianJointMeasure_ae_eq_P {ρ : ℝ} (hρ : |ρ| < 1) :
    llr (gaussianJointMeasure ρ) gaussianNullMeasure =ᵐ[gaussianJointMeasure ρ]
      fun p ↦ -(1 / 2 : ℝ) * Real.log (1 - ρ ^ 2) +
        (-(p.1 ^ 2 + p.2 ^ 2) * ρ ^ 2 + 2 * p.1 * p.2 * ρ) / (2 * (1 - ρ ^ 2)) :=
  (gaussianJointMeasure_ac_null hρ).ae_eq (llr_gaussianJointMeasure_ae_eq hρ)

end GaussianPairMeasures

/-! ### 2. Quadratic Gaussian integral helper (shared by $L^2$ norm and CGFs) -/

section QuadraticGaussianIntegral

private lemma lintegral_gaussian_shift_ofReal {c : ℝ} (hc : 0 < c) (m : ℝ) :
    ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-c * (y - m) ^ 2)) ∂volume =
      ENNReal.ofReal (Real.sqrt (Real.pi / c)) := by
  have hint : Integrable (fun y : ℝ ↦ Real.exp (-c * (y - m) ^ 2)) volume :=
    (integrable_exp_neg_mul_sq hc).comp_sub_right m
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
    integral_sub_right_eq_self (fun y ↦ Real.exp (-c * y ^ 2)) m, integral_gaussian c]

private lemma lintegral_bivariate_quad_gaussian {a b : ℝ} (ha : 0 < a) (hdet : b ^ 2 < a ^ 2) :
    ∫⁻ p : ℝ × ℝ,
        ENNReal.ofReal (Real.exp (-((a - 1) * (p.1 ^ 2 + p.2 ^ 2) - 2 * b * p.1 * p.2) / 2))
        ∂gaussianNullMeasure =
      ENNReal.ofReal (Real.sqrt (a ^ 2 - b ^ 2))⁻¹ := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hdet_pos : 0 < a ^ 2 - b ^ 2 := sub_pos.mpr hdet
  rw [gaussianNullMeasure_def, lintegral_prod _
    (by fun_prop : Continuous _).measurable.ennreal_ofReal.aemeasurable]
  have hinner : ∀ x : ℝ,
      ∫⁻ y : ℝ, ENNReal.ofReal
          (Real.exp (-((a - 1) * (x ^ 2 + y ^ 2) - 2 * b * x * y) / 2)) ∂stdGaussian1D =
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / (a / 2)) *
          Real.exp (-((a ^ 2 - b ^ 2) / (2 * a)) * x ^ 2 + x ^ 2 / 2)) := fun x ↦ by
    rw [lintegral_stdGaussian1D _ (by fun_prop : Continuous _).measurable.ennreal_ofReal]
    have hpt : ∀ y : ℝ,
        ENNReal.ofReal (Real.exp (-((a - 1) * (x ^ 2 + y ^ 2) - 2 * b * x * y) / 2)) *
            ENNReal.ofReal (gaussianPDFReal 0 1 y) =
          ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ *
            Real.exp (-((a ^ 2 - b ^ 2) / (2 * a)) * x ^ 2 + x ^ 2 / 2)) *
            ENNReal.ofReal (Real.exp (-(a / 2) * (y - b / a * x) ^ 2)) := fun y ↦ by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [gaussianPDFReal_def]; simp only [sub_zero, NNReal.coe_one, mul_one]
      have hexp : -((a - 1) * (x ^ 2 + y ^ 2) - 2 * b * x * y) / 2 + -(y ^ 2) / 2 =
          (-((a ^ 2 - b ^ 2) / (2 * a)) * x ^ 2 + x ^ 2 / 2) +
            -(a / 2) * (y - b / a * x) ^ 2 := by field_simp [ha.ne']; ring
      rw [mul_left_comm (Real.exp _) (Real.sqrt (2 * Real.pi))⁻¹, ← Real.exp_add, hexp,
        Real.exp_add]; ring
    simp_rw [hpt]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_gaussian_shift_ofReal (by positivity) (b / a * x),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  simp_rw [hinner]
  rw [lintegral_stdGaussian1D _ (by fun_prop : Continuous _).measurable.ennreal_ofReal]
  have hpt_x : ∀ x : ℝ,
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / (a / 2)) *
          Real.exp (-((a ^ 2 - b ^ 2) / (2 * a)) * x ^ 2 + x ^ 2 / 2)) *
          ENNReal.ofReal (gaussianPDFReal 0 1 x) =
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
          Real.sqrt (Real.pi / (a / 2))) *
          ENNReal.ofReal (Real.exp (-((a ^ 2 - b ^ 2) / (2 * a)) * (x - 0) ^ 2)) := fun x ↦ by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [gaussianPDFReal_def]; simp only [sub_zero, NNReal.coe_one, mul_one]
    rw [mul_assoc, mul_left_comm (Real.exp _) (Real.sqrt (2 * Real.pi))⁻¹, ← Real.exp_add,
      show -((a ^ 2 - b ^ 2) / (2 * a)) * x ^ 2 + x ^ 2 / 2 + -(x ^ 2) / 2 =
        -((a ^ 2 - b ^ 2) / (2 * a)) * x ^ 2 by ring]
    ring
  simp_rw [hpt_x]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_gaussian_shift_ofReal (by positivity) 0, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ by
      rw [← mul_inv, Real.mul_self_sqrt hpi.le],
    mul_assoc, ← Real.sqrt_mul (by positivity),
    show Real.pi / (a / 2) * (Real.pi / ((a ^ 2 - b ^ 2) / (2 * a))) =
      (2 * Real.pi) ^ 2 * (a ^ 2 - b ^ 2)⁻¹ by field_simp [ha.ne', hdet_pos.ne'],
    Real.sqrt_mul (by positivity), Real.sqrt_sq hpi.le, Real.sqrt_inv]
  field_simp [hpi.ne']

private lemma gaussian_exp_quad_integrable_and_integral {ρ t : ℝ} (hρ : |ρ| < 1)
    (ht : |1 - t| * |ρ| < 1) :
    Integrable (fun p : ℝ × ℝ ↦
        Real.exp (t * (-(p.1 ^ 2 + p.2 ^ 2) * ρ ^ 2 + 2 * p.1 * p.2 * ρ) / (2 * (1 - ρ ^ 2))))
      gaussianNullMeasure ∧
      ∫ p : ℝ × ℝ,
          Real.exp (t * (-(p.1 ^ 2 + p.2 ^ 2) * ρ ^ 2 + 2 * p.1 * p.2 * ρ) / (2 * (1 - ρ ^ 2)))
          ∂gaussianNullMeasure =
        Real.sqrt (1 - ρ ^ 2) / Real.sqrt (1 - (1 - t) ^ 2 * ρ ^ 2) := by
  have h1 : 0 < 1 - ρ ^ 2 := one_sub_sq_pos hρ
  set a : ℝ := 1 + t * ρ ^ 2 / (1 - ρ ^ 2)
  set b : ℝ := t * ρ / (1 - ρ ^ 2)
  have h1t : |(1 - t) * ρ| < 1 := by rwa [abs_mul]
  have h1t_sq : (1 - t) ^ 2 * ρ ^ 2 < 1 := by
    nlinarith [abs_nonneg ((1 - t) * ρ), sq_abs ((1 - t) * ρ), h1t]
  have h1m : 0 < 1 - ρ := by linarith [(abs_lt.mp hρ).2]
  have h1p : 0 < 1 + ρ := by linarith [(abs_lt.mp hρ).1]
  have ham : a - b = (1 + (1 - t) * ρ) / (1 + ρ) := by
    dsimp only [a, b]; field_simp [h1.ne', h1p.ne']; ring
  have hap : a + b = (1 - (1 - t) * ρ) / (1 - ρ) := by
    dsimp only [a, b]; field_simp [h1.ne', h1m.ne']; ring
  have ham_pos : 0 < a - b := by rw [ham]; exact div_pos (by linarith [(abs_lt.mp h1t).1]) h1p
  have hap_pos : 0 < a + b := by rw [hap]; exact div_pos (by linarith [(abs_lt.mp h1t).2]) h1m
  have hdet_eq : a ^ 2 - b ^ 2 = (1 - (1 - t) ^ 2 * ρ ^ 2) / (1 - ρ ^ 2) := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, ham, hap]
    field_simp [h1.ne', h1p.ne', h1m.ne']; ring
  have hlint : ∫⁻ p : ℝ × ℝ,
      ENNReal.ofReal (Real.exp (t * (-(p.1 ^ 2 + p.2 ^ 2) * ρ ^ 2 + 2 * p.1 * p.2 * ρ) /
        (2 * (1 - ρ ^ 2)))) ∂gaussianNullMeasure =
      ENNReal.ofReal (Real.sqrt (1 - ρ ^ 2) / Real.sqrt (1 - (1 - t) ^ 2 * ρ ^ 2)) := by
    simp_rw [show ∀ p : ℝ × ℝ,
      Real.exp (t * (-(p.1 ^ 2 + p.2 ^ 2) * ρ ^ 2 + 2 * p.1 * p.2 * ρ) / (2 * (1 - ρ ^ 2))) =
        Real.exp (-((a - 1) * (p.1 ^ 2 + p.2 ^ 2) - 2 * b * p.1 * p.2) / 2) from fun p ↦ by
      congr 1; dsimp only [a, b]; field_simp [h1.ne']; ring]
    rw [lintegral_bivariate_quad_gaussian (by linarith) (by nlinarith), hdet_eq,
      Real.sqrt_div (sub_pos.mpr h1t_sq).le, inv_div]
  have hcont : Continuous (fun p : ℝ × ℝ ↦
      Real.exp (t * (-(p.1 ^ 2 + p.2 ^ 2) * ρ ^ 2 + 2 * p.1 * p.2 * ρ) / (2 * (1 - ρ ^ 2)))) := by
    fun_prop
  refine ⟨⟨hcont.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le), hlint]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      hcont.aestronglyMeasurable, hlint, ENNReal.toReal_ofReal (by positivity)]

end QuadraticGaussianIntegral

/-! ### 3. Example 1: Mehler expansion, Hermite eigenbasis, spectrum, and lower bounds -/

section ExampleOne

/-- Mehler bilinear expansion of the Gaussian likelihood kernel in probabilists' Hermite
polynomials (`\label{exmp:Gaussian}`, `main.tex` line 293). -/
theorem hasSum_gaussianLikelihoodKernel {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    HasSum (fun l : ℕ ↦
        ρ ^ l / (l.factorial : ℝ) * Polynomial.aeval x (Polynomial.hermite l) *
          Polynomial.aeval y (Polynomial.hermite l))
      (gaussianLikelihoodKernel ρ x y) := by
  convert Real.hasSum_hermite_bilinear hρ x y using 1
  rw [gaussianLikelihoodKernel_def, one_div]; congr 2; ring

/-- The Gaussian likelihood kernel belongs to $L^2(Q_{XY})$ for every $|\rho| < 1$. -/
theorem memLp_likelihoodKernel_gaussianJointMeasure {ρ : ℝ} (hρ : |ρ| < 1) :
    MemLp (likelihoodKernel stdGaussian1D (gaussianJointMeasure ρ)) 2 gaussianNullMeasure := by
  have h1 : 0 < 1 - ρ ^ 2 := one_sub_sq_pos hρ
  have hint_sq : Integrable (fun p : ℝ × ℝ ↦ gaussianLikelihoodKernel ρ p.1 p.2 ^ 2)
      gaussianNullMeasure := by
    refine ((gaussian_exp_quad_integrable_and_integral hρ
      (by norm_num; exact hρ : |1 - (2 : ℝ)| * |ρ| < 1)).1.const_mul (1 - ρ ^ 2)⁻¹).congr
      (Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [gaussianLikelihoodKernel_def, mul_pow, inv_pow, Real.sq_sqrt h1.le, ← Real.exp_nat_mul]
    congr 2; ring
  exact ((memLp_two_iff_integrable_sq
    (measurable_gaussianLikelihoodKernel ρ).aestronglyMeasurable).mpr hint_sq).ae_eq
    (likelihoodKernel_gaussianJointMeasure_ae_eq hρ).symm

/-- Exact $L^2$ norm squared of the Gaussian likelihood kernel:
$\int \mathcal{L}(x, y)^2 \, dQ_{XY} = (1 - \rho^2)^{-1}$. -/
theorem integral_sq_likelihoodKernel_gaussianJointMeasure {ρ : ℝ} (hρ : |ρ| < 1) :
    ∫ p, likelihoodKernel stdGaussian1D (gaussianJointMeasure ρ) p ^ 2 ∂gaussianNullMeasure =
      (1 - ρ ^ 2)⁻¹ := by
  have h1 : 0 < 1 - ρ ^ 2 := one_sub_sq_pos hρ
  have hae : (fun p : ℝ × ℝ ↦ likelihoodKernel stdGaussian1D (gaussianJointMeasure ρ) p ^ 2)
      =ᵐ[gaussianNullMeasure] fun p ↦ (1 - ρ ^ 2)⁻¹ *
        Real.exp ((2 : ℝ) * (-(p.1 ^ 2 + p.2 ^ 2) * ρ ^ 2 + 2 * p.1 * p.2 * ρ) /
          (2 * (1 - ρ ^ 2))) := by
    filter_upwards [likelihoodKernel_gaussianJointMeasure_ae_eq hρ] with p hp
    rw [hp, gaussianLikelihoodKernel_def, mul_pow, inv_pow, Real.sq_sqrt h1.le,
      ← Real.exp_nat_mul]
    congr 2; ring
  rw [integral_congr_ae hae, integral_const_mul,
    (gaussian_exp_quad_integrable_and_integral hρ (by norm_num; exact hρ)).2,
    show Real.sqrt (1 - (1 - (2 : ℝ)) ^ 2 * ρ ^ 2) = Real.sqrt (1 - ρ ^ 2) by congr 1; ring,
    div_self (Real.sqrt_pos.mpr h1).ne', mul_one]

private lemma integral_gaussianLikelihoodKernel_mul {ρ : ℝ} (hρ : |ρ| < 1) (f : ℝ → ℝ) (x : ℝ) :
    ∫ y : ℝ, gaussianLikelihoodKernel ρ x y * f y ∂stdGaussian1D =
      ∫ z : ℝ, f (ρ * x + Real.sqrt (1 - ρ ^ 2) * z) ∂stdGaussian1D := by
  have hs : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr (one_sub_sq_pos hρ)
  set s := Real.sqrt (1 - ρ ^ 2)
  rw [stdGaussian1D_def, integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  have hlhs : ∀ y : ℝ, gaussianPDFReal 0 1 y * (gaussianLikelihoodKernel ρ x y * f y) =
      s⁻¹ * (gaussianPDFReal 0 1 ((y - ρ * x) / s) * f y) := fun y ↦ by
    linear_combination f y * (gaussianPDFReal_shift_eq hρ x y).symm
  simp_rw [hlhs]; rw [integral_const_mul]
  let g : ℝ → ℝ := fun y ↦ gaussianPDFReal 0 1 ((y - ρ * x) / s) * f y
  have hsub : ∫ z : ℝ, g (ρ * x + s * z) ∂volume = s⁻¹ * ∫ y : ℝ, g y ∂volume := by
    have hmul := Measure.integral_comp_mul_left (fun u ↦ g (ρ * x + u)) s
    simp only [smul_eq_mul, abs_of_pos (inv_pos.mpr hs)] at hmul
    rw [hmul, integral_add_left_eq_self g (ρ * x)]
  rw [← hsub]; congr 1; ext z
  simp only [g, show (ρ * x + s * z - ρ * x) / s = z by field_simp [hs.ne']; ring]

private lemma integral_hermite_mehler_all_rho {ρ : ℝ} (hρ : |ρ| < 1) (l : ℕ) (x : ℝ) :
    ∫ z : ℝ, Polynomial.aeval (ρ * x + Real.sqrt (1 - ρ ^ 2) * z) (Polynomial.hermite l)
        ∂stdGaussian1D =
      ρ ^ l * Polynomial.aeval x (Polynomial.hermite l) := by
  have hpos_case : ∀ {r : ℝ}, 0 < r → r < 1 → ∀ x' : ℝ,
      ∫ z : ℝ, Polynomial.aeval (r * x' + Real.sqrt (1 - r ^ 2) * z) (Polynomial.hermite l)
          ∂stdGaussian1D =
        r ^ l * Polynomial.aeval x' (Polynomial.hermite l) := fun {r} hr0 hr1 x' ↦ by
    set t : ℝ := -Real.log r
    have ht : 0 ≤ t := neg_nonneg.mpr (Real.log_nonpos hr0.le hr1.le)
    have hexp_t : Real.exp (-t) = r := by simp only [t, neg_neg, Real.exp_log hr0]
    have hmeh := TauCeti.Probability.mehler_aeval_hermite l ht x'
    rwa [TauCeti.Probability.mehler_def, hexp_t,
      show Real.exp (-2 * t) = r ^ 2 by
        rw [show (-2 : ℝ) * t = ((2 : ℕ) : ℝ) * (-t) by push_cast; ring,
          Real.exp_nat_mul, hexp_t],
      show Real.exp (-(l : ℝ) * t) = r ^ l by
        rw [show -(l : ℝ) * t = (l : ℝ) * (-t) by ring, Real.exp_nat_mul, hexp_t]] at hmeh
  rcases lt_trichotomy ρ 0 with hneg | rfl | hpos
  · have hneg_pdf : ∀ f : ℝ → ℝ,
        ∫ z : ℝ, f (-z) ∂stdGaussian1D = ∫ z : ℝ, f z ∂stdGaussian1D := fun f ↦ by
      rw [stdGaussian1D_def, integral_gaussianReal_eq_integral_smul one_ne_zero,
        integral_gaussianReal_eq_integral_smul one_ne_zero]
      simp only [smul_eq_mul]
      have hsym : ∀ z : ℝ, gaussianPDFReal 0 1 (-z) = gaussianPDFReal 0 1 z := fun z ↦ by
        rw [gaussianPDFReal_def]; simp
      have hcomp := Measure.integral_comp_mul_left (fun z ↦ gaussianPDFReal 0 1 z * f z) (-1)
      simpa only [neg_one_mul, hsym, inv_neg, inv_one, abs_neg, abs_one, one_smul] using hcomp
    simp_rw [show ∀ z : ℝ,
      Polynomial.aeval (ρ * x + Real.sqrt (1 - ρ ^ 2) * z) (Polynomial.hermite l) =
        (-1 : ℝ) ^ l * Polynomial.aeval
          ((-ρ) * x + Real.sqrt (1 - (-ρ) ^ 2) * (-z)) (Polynomial.hermite l) from fun z ↦ by
      rw [show ρ * x + Real.sqrt (1 - ρ ^ 2) * z =
        -((-ρ) * x + Real.sqrt (1 - (-ρ) ^ 2) * (-z)) by rw [neg_sq]; ring,
        Polynomial.hermite_aeval_neg]]
    rw [integral_const_mul, hneg_pdf (fun z ↦ Polynomial.aeval
      ((-ρ) * x + Real.sqrt (1 - (-ρ) ^ 2) * z) (Polynomial.hermite l)),
      hpos_case (neg_pos.mpr hneg) (by linarith [(abs_lt.mp hρ).1]) x, ← mul_assoc, ← mul_pow]
    congr 2; ring
  · simp only [zero_mul, sq, mul_zero, sub_zero, Real.sqrt_one, one_mul, zero_add]
    have h0 := TauCeti.integral_hermite_mul_hermite_gaussianReal 0 l
    simp only [Polynomial.hermite_zero, map_one, one_mul] at h0
    rw [stdGaussian1D_def, h0]; cases l <;> simp
  · exact hpos_case hpos (abs_lt.mp hρ).2 x

/-- The `l`-th normalized Hermite polynomial `TauCeti.gaussianHermiteHilbertBasis ℝ l` is an
eigenfunction of `likelihoodIntegralCLM` with eigenvalue `ρ ^ l` (`main.tex` line 295). -/
theorem likelihoodIntegralCLM_gaussianHermite {ρ : ℝ} (hρ : |ρ| < 1) (l : ℕ) :
    likelihoodIntegralCLM (memLp_likelihoodKernel_gaussianJointMeasure hρ)
      (TauCeti.gaussianHermiteHilbertBasis ℝ l) =
    (ρ ^ l) • TauCeti.gaussianHermiteHilbertBasis ℝ l := by
  have hmem := memLp_likelihoodKernel_gaussianJointMeasure hρ
  let e : Lp ℝ 2 stdGaussian1D := TauCeti.gaussianHermiteHilbertBasis ℝ l
  change likelihoodIntegralCLM hmem e = (ρ ^ l) • e
  apply Lp.ext
  have hbas : (e : ℝ → ℝ) =ᵐ[stdGaussian1D]
      fun x ↦ Polynomial.aeval x (Polynomial.hermite l) / Real.sqrt (l.factorial : ℝ) := by
    simpa [e] using TauCeti.coeFn_gaussianHermiteHilbertBasis (𝕜 := ℝ) l
  filter_upwards [coeFn_likelihoodIntegralCLM hmem e,
    Measure.ae_ae_of_ae_prod (likelihoodKernel_gaussianJointMeasure_ae_eq hρ), hbas,
    Lp.coeFn_smul (ρ ^ l) e] with x hx hkx hbx hsmx
  rw [hx, hsmx, Pi.smul_apply, smul_eq_mul, hbx, integral_congr_ae (by
      filter_upwards [hkx, hbas] with y hky hby; rw [hky, hby]),
    integral_gaussianLikelihoodKernel_mul hρ _ x]
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const, integral_hermite_mehler_all_rho hρ l x]; ring

private lemma decreasingRearrangement_antitone {r : ℕ → ℝ} (hr0 : ∀ i, 0 ≤ r i)
    (hanti : Antitone r) (n : ℕ) : TauCeti.decreasingRearrangement r n = r n := by
  have hbdd : BddAbove (Set.range r) := ⟨r 0, by rintro _ ⟨i, rfl⟩; exact hanti (Nat.zero_le i)⟩
  exact le_antisymm
    (TauCeti.decreasingRearrangement_le_of_card_le (hr0 n) (s := Finset.range n) (by simp)
      fun i hi ↦ hanti (not_lt.mp (by simpa [Finset.mem_range] using hi)))
    (TauCeti.le_decreasingRearrangement hbdd (s := Finset.range (n + 1)) (by simp)
      fun i hi ↦ hanti (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

private lemma gaussianHermiteHilbertBasis_zero_eq_constOneLp :
    TauCeti.gaussianHermiteHilbertBasis ℝ 0 = constOneLp stdGaussian1D := by
  let e0 : Lp ℝ 2 stdGaussian1D := TauCeti.gaussianHermiteHilbertBasis ℝ 0
  change e0 = constOneLp stdGaussian1D
  apply Lp.ext
  have h0 : (e0 : ℝ → ℝ) =ᵐ[stdGaussian1D] fun _ ↦ (1 : ℝ) := by
    simpa [e0] using TauCeti.coeFn_gaussianHermiteHilbertBasis (𝕜 := ℝ) 0
  filter_upwards [h0, constOneLp_ae_eq_one stdGaussian1D] with x hx1 hx2; rw [hx1, hx2]

private lemma gaussianHermiteHilbertBasis_succ_mem_orth (k : ℕ) :
    TauCeti.gaussianHermiteHilbertBasis ℝ (k + 1) ∈ orthSubmodule stdGaussian1D := by
  rw [mem_orthSubmodule_iff, ← gaussianHermiteHilbertBasis_zero_eq_constOneLp]
  exact (TauCeti.gaussianHermiteHilbertBasis ℝ).orthonormal.inner_eq_zero (Nat.zero_ne_add_one k)

private noncomputable def gaussianOrthHermiteBasis :
    HilbertBasis ℕ ℝ ↥(orthSubmodule stdGaussian1D) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (v := fun k : ℕ ↦
      ⟨TauCeti.gaussianHermiteHilbertBasis ℝ (k + 1),
        gaussianHermiteHilbertBasis_succ_mem_orth k⟩)
    ⟨fun k ↦ (TauCeti.gaussianHermiteHilbertBasis ℝ).orthonormal.1 (k + 1),
      fun _ _ hij ↦ (TauCeti.gaussianHermiteHilbertBasis ℝ).orthonormal.2 (by omega)⟩
    (by
      rw [Submodule.eq_bot_iff]; intro v hv
      apply Subtype.ext; apply (TauCeti.gaussianHermiteHilbertBasis ℝ).repr.injective; ext m
      rw [Submodule.coe_zero, map_zero, HilbertBasis.repr_apply_apply]
      simp only [lp.coeFn_zero, Pi.zero_apply]
      cases m with
      | zero =>
        rw [gaussianHermiteHilbertBasis_zero_eq_constOneLp]; exact mem_orthSubmodule_iff.mp v.2
      | succ k =>
        exact hv ⟨_, gaussianHermiteHilbertBasis_succ_mem_orth k⟩
          (Submodule.subset_span ⟨k, rfl⟩))

/-- Exact singular values of the Gaussian likelihood operator:
`kernelSingVals (memLp_likelihoodKernel_gaussianJointMeasure hρ) i = |ρ| ^ i`. -/
theorem kernelSingVals_gaussianJointMeasure {ρ : ℝ} (hρ : |ρ| < 1) (i : ℕ) :
    kernelSingVals (memLp_likelihoodKernel_gaussianJointMeasure hρ) i = |ρ| ^ i := by
  cases i with
  | zero => simp
  | succ n =>
    have hmem := memLp_likelihoodKernel_gaussianJointMeasure hρ
    let b := gaussianOrthHermiteBasis
    have hb_coe : ∀ k : ℕ, (b k : Lp ℝ 2 stdGaussian1D) =
        TauCeti.gaussianHermiteHilbertBasis ℝ (k + 1) := fun k ↦
      congrArg Subtype.val (congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) k)
    have happly : ∀ k : ℕ, likelihoodOrthCLM hmem (b k) = (ρ ^ (k + 1)) • b k := fun k ↦ by
      apply Subtype.ext
      rw [coe_likelihoodOrthCLM_apply (gaussianJointMeasure_map_swap hρ)
        (gaussianJointMeasure_ac_null hρ) (gaussianJointMeasure_map_fst ρ) hmem (b k),
        Submodule.coe_smul_of_tower, hb_coe]
      exact likelihoodIntegralCLM_gaussianHermite hρ (k + 1)
    have horth : Pairwise fun j k : ℕ ↦
        ⟪likelihoodOrthCLM hmem (b j), likelihoodOrthCLM hmem (b k)⟫_ℝ = 0 := fun j k hjk ↦ by
      dsimp only
      rw [happly j, happly k, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        b.orthonormal.inner_eq_zero hjk, mul_zero, mul_zero]
    rw [kernelSingVals_succ, b.singularValue_eq_decreasingRearrangement horth n]
    simp_rw [show ∀ k : ℕ, ‖likelihoodOrthCLM hmem (b k)‖ = |ρ| ^ (k + 1) from fun k ↦ by
      rw [happly k, norm_smul, Real.norm_eq_abs, abs_pow, b.orthonormal.1 k, mul_one]]
    exact decreasingRearrangement_antitone (fun k ↦ pow_nonneg (abs_nonneg ρ) _)
      (fun _ _ hjk ↦ pow_le_pow_of_le_one (abs_nonneg ρ) hρ.le (Nat.add_le_add_right hjk 1)) n

/-- Upper bound `\sum_{i \ge 1} \frac{\rho^{2i}}{1 - \rho^{2i}} \le \frac{\rho^2}{(1 - \rho^2)^2}`
(`\eqref{eqn:condExample1}`--`\eqref{eqn:condExample2}`, `main.tex` lines 297--302). -/
theorem spectralRatioSum_gaussian_le {ρ : ℝ} (hρ : |ρ| < 1) :
    spectralRatioSum (kernelSingVals (memLp_likelihoodKernel_gaussianJointMeasure hρ)) ≤
      ρ ^ 2 / (1 - ρ ^ 2) ^ 2 := by
  have h1 : 0 < 1 - ρ ^ 2 := one_sub_sq_pos hρ
  have hsq_lt : ρ ^ 2 < 1 := by linarith
  have hgeom : Summable (fun i : ℕ ↦ (ρ ^ 2) ^ (i + 1) / (1 - ρ ^ 2)) :=
    ((summable_geometric_of_lt_one (sq_nonneg ρ) hsq_lt).mul_right
      (ρ ^ 2 / (1 - ρ ^ 2))).congr fun i ↦ by rw [pow_succ]; ring
  have hle_term : ∀ i : ℕ,
      (ρ ^ 2) ^ (i + 1) / (1 - (ρ ^ 2) ^ (i + 1)) ≤ (ρ ^ 2) ^ (i + 1) / (1 - ρ ^ 2) := fun i ↦ by
    have hpow : (ρ ^ 2) ^ (i + 1) ≤ ρ ^ 2 := by
      simpa using pow_le_pow_of_le_one (sq_nonneg ρ) hsq_lt.le (Nat.succ_le_succ (Nat.zero_le i))
    exact div_le_div_of_nonneg_left (pow_nonneg (sq_nonneg ρ) _) h1 (by linarith)
  have hnn_term : ∀ i : ℕ, 0 ≤ (ρ ^ 2) ^ (i + 1) / (1 - (ρ ^ 2) ^ (i + 1)) := fun i ↦
    div_nonneg (pow_nonneg (sq_nonneg ρ) _)
      (sub_pos.mpr (pow_lt_one₀ (sq_nonneg ρ) hsq_lt (Nat.succ_ne_zero i))).le
  rw [spectralRatioSum_def]
  simp_rw [show ∀ i : ℕ, kernelSingVals (memLp_likelihoodKernel_gaussianJointMeasure hρ)
      (i + 1) ^ 2 = (ρ ^ 2) ^ (i + 1) from fun i ↦ by
    rw [kernelSingVals_gaussianJointMeasure hρ (i + 1), ← pow_mul, mul_comm (i + 1) 2,
      pow_mul, sq_abs]]
  refine ((hgeom.of_nonneg_of_le hnn_term hle_term).tsum_le_tsum hle_term hgeom).trans_eq ?_
  rw [show (∑' i : ℕ, (ρ ^ 2) ^ (i + 1) / (1 - ρ ^ 2)) =
      (ρ ^ 2 / (1 - ρ ^ 2)) * ∑' i : ℕ, (ρ ^ 2) ^ i by
      rw [← tsum_mul_left]; congr 1; ext i; rw [pow_succ']; ring,
    tsum_geometric_of_lt_one (sq_nonneg ρ) hsq_lt]
  field_simp [h1.ne']

/-- Exact trace-square power sum `eigPowSum (kernelSingVals ...) 1 = (1 - ρ ^ 2)⁻¹`. -/
theorem eigPowSum_gaussian_one {ρ : ℝ} (hρ : |ρ| < 1) :
    eigPowSum (kernelSingVals (memLp_likelihoodKernel_gaussianJointMeasure hρ)) 1 =
      (1 - ρ ^ 2)⁻¹ := by
  rw [eigPowSum_def]
  simp_rw [show ∀ i : ℕ, kernelSingVals (memLp_likelihoodKernel_gaussianJointMeasure hρ) i ^
      (2 * 1) = (ρ ^ 2) ^ i from fun i ↦ by
    rw [kernelSingVals_gaussianJointMeasure hρ i, mul_one, ← pow_mul, mul_comm i 2,
      pow_mul, sq_abs]]
  exact tsum_geometric_of_lt_one (sq_nonneg ρ) (by linarith [one_sub_sq_pos hρ])

/-- **Example 1 (Weak detection lower bound)**: if `1 ≤ d k` eventually and `d k * ρ k ^ 2 → 0`,
then the minimax risk converges to `1` and weak detection is impossible (`main.tex` lines
297--303). -/
theorem gaussian_weak_detection_lower_bound (n d : ℕ → ℕ) (ρ : ℕ → ℝ)
    (hρ : ∀ k, |ρ k| < 1) (hd : ∀ᶠ k in atTop, 1 ≤ d k)
    (htend : Tendsto (fun k ↦ (d k : ℝ) * ρ k ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k ↦
        ∫ z, ((avgAltDbMeasure (n k) (d k) (gaussianJointMeasure (ρ k))).rnDeriv
          (nullDbMeasure (n k) (d k) gaussianNullMeasure) z).toReal ^ 2
          ∂(nullDbMeasure (n k) (d k) gaussianNullMeasure)) atTop (𝓝 1) ∧
      Tendsto (fun k ↦
        minimaxRisk (n k) (d k) gaussianNullMeasure (gaussianJointMeasure (ρ k))) atTop (𝓝 1) ∧
      ¬ IsWeakDetectionAdmissible n d (fun _ ↦ gaussianNullMeasure)
        (fun k ↦ gaussianJointMeasure (ρ k)) := by
  let _ : ∀ k, IsProbabilityMeasure (gaussianJointMeasure (ρ k)) :=
    fun k ↦ isProbabilityMeasure_gaussianJointMeasure (ρ k)
  have hρ_sq_lim : Tendsto (fun k ↦ ρ k ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
      (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
    filter_upwards [hd] with k hdk
    have hd1 : (1 : ℝ) ≤ d k := by exact_mod_cast hdk
    nlinarith [sq_nonneg (ρ k)]
  have hub_lim : Tendsto (fun k ↦ ((d k : ℝ) * ρ k ^ 2) / (1 - ρ k ^ 2) ^ 2) atTop (𝓝 0) := by
    simpa only [Pi.div_def, zero_div] using Tendsto.div htend
      (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hρ_sq_lim).pow 2) one_ne_zero
  have hspec_lim : Tendsto (fun k ↦ (d k : ℝ) *
      spectralRatioSum (kernelSingVals (memLp_likelihoodKernel_gaussianJointMeasure (hρ k))))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_lim
      (Eventually.of_forall fun k ↦ mul_nonneg (Nat.cast_nonneg _) ?_)
      (Eventually.of_forall fun k ↦ by
        have := mul_le_mul_of_nonneg_left (spectralRatioSum_gaussian_le (hρ k))
          (Nat.cast_nonneg (α := ℝ) (d k))
        linarith [show (d k : ℝ) * (ρ k ^ 2 / (1 - ρ k ^ 2) ^ 2) =
          ((d k : ℝ) * ρ k ^ 2) / (1 - ρ k ^ 2) ^ 2 by ring])
    rw [spectralRatioSum_def]
    refine tsum_nonneg fun i ↦ ?_
    rw [kernelSingVals_gaussianJointMeasure (hρ k) (i + 1), ← pow_mul, mul_comm (i + 1) 2,
      pow_mul, sq_abs]
    exact div_nonneg (pow_nonneg (sq_nonneg _) _)
      (sub_pos.mpr (pow_lt_one₀ (sq_nonneg _) (by linarith [one_sub_sq_pos (hρ k)])
        (Nat.succ_ne_zero i))).le
  refine th_LB n d (μ := fun _ ↦ stdGaussian1D) (fun _ ↦ rfl)
    (Eventually.of_forall fun k ↦ gaussianJointMeasure_ac_null (hρ k))
    (Eventually.of_forall fun k ↦ gaussianJointMeasure_map_swap (hρ k))
    (Eventually.of_forall fun k ↦ gaussianJointMeasure_map_fst (ρ k))
    (fun k ↦ memLp_likelihoodKernel_gaussianJointMeasure (hρ k))
    (Eventually.of_forall fun k i ↦ ?_) hspec_lim
  rw [kernelSingVals_gaussianJointMeasure (hρ k) (i + 1), ← pow_mul, mul_comm (i + 1) 2,
    pow_mul, sq_abs]
  exact pow_lt_one₀ (sq_nonneg _) (by linarith [one_sub_sq_pos (hρ k)]) (Nat.succ_ne_zero i)

/-- **Example 1 (Strong detection lower bound for constant `d`)**: for fixed `1 ≤ d`, fixed
`0 < |ρ| < 1`, `n → ∞`, and `d < log(ρ^2) / log(1 - ρ^2)`, strong detection is impossible
(`main.tex` line 305). -/
theorem gaussian_strong_detection_lower_bound_const_d {n : ℕ → ℕ} {d : ℕ} {ρ : ℝ}
    (hd : 1 ≤ d) (hρ0 : 0 < |ρ|) (hρ1 : |ρ| < 1) (hn : Tendsto n atTop atTop)
    (hcond : (d : ℝ) < Real.log (ρ ^ 2) / Real.log (1 - ρ ^ 2)) :
    0 < liminf (fun k ↦ minimaxRisk (n k) d gaussianNullMeasure (gaussianJointMeasure ρ)) atTop ∧
      ¬ IsStrongDetectionAdmissible n (fun _ ↦ d) (fun _ ↦ gaussianNullMeasure)
        (fun _ ↦ gaussianJointMeasure ρ) := by
  let _ := isProbabilityMeasure_gaussianJointMeasure ρ
  have hlog_neg : Real.log (1 - ρ ^ 2) < 0 :=
    Real.log_neg (one_sub_sq_pos hρ1) (by nlinarith [sq_abs ρ, hρ0])
  have hmem := memLp_likelihoodKernel_gaussianJointMeasure hρ1
  have hcond' : (d : ℝ) <
      -Real.log (kernelSingVals hmem 1 ^ 2) / Real.log (eigPowSum (kernelSingVals hmem) 1) := by
    rw [kernelSingVals_gaussianJointMeasure hρ1 1, pow_one, sq_abs,
      eigPowSum_gaussian_one hρ1, Real.log_inv, lt_div_iff₀ (neg_pos.mpr hlog_neg)]
    linarith [(lt_div_iff_of_neg hlog_neg).mp hcond]
  exact th_LB2_part1 hd rfl (gaussianJointMeasure_ac_null hρ1)
    (gaussianJointMeasure_map_swap hρ1) (gaussianJointMeasure_map_fst ρ) hmem hn hcond'

end ExampleOne

/-! ### 4. Example 3: CGFs, KL divergences, Cramér rates, and upper bounds -/

section ExampleThree

/-- Exponential-integrability domain for the Gaussian LLR under `Q`:
`|1 - t| * |ρ| < 1`. -/
theorem integrableExpSet_gaussianLLR_Q {ρ t : ℝ} (hρ : |ρ| < 1) (ht : |1 - t| * |ρ| < 1) :
    t ∈ integrableExpSet (llr (gaussianJointMeasure ρ) gaussianNullMeasure)
      gaussianNullMeasure := by
  simp only [integrableExpSet, mem_ofPred_eq]
  refine ((gaussian_exp_quad_integrable_and_integral hρ ht).1.const_mul
    (Real.exp (-(t / 2) * Real.log (1 - ρ ^ 2)))).congr ?_
  filter_upwards [llr_gaussianJointMeasure_ae_eq hρ] with p hp
  rw [hp, ← Real.exp_add]; congr 1; ring

/-- Exact CGF of the Gaussian LLR under `Q` (repaired from `main.tex` line 441):
`\psi_Q(t) = -((t - 1)/2) \log(1 - \rho^2) - (1/2) \log(1 - (1 - t)^2 \rho^2)`
for `|1 - t| * |ρ| < 1`. -/
theorem cgf_gaussianLLR_Q {ρ t : ℝ} (hρ : |ρ| < 1) (ht : |1 - t| * |ρ| < 1) :
    cgf (llr (gaussianJointMeasure ρ) gaussianNullMeasure) gaussianNullMeasure t =
      -((t - 1) / 2) * Real.log (1 - ρ ^ 2) -
        (1 / 2 : ℝ) * Real.log (1 - (1 - t) ^ 2 * ρ ^ 2) := by
  have h1 : 0 < 1 - ρ ^ 2 := one_sub_sq_pos hρ
  have hden : 0 < 1 - (1 - t) ^ 2 * ρ ^ 2 := by
    have h1t : |(1 - t) * ρ| < 1 := by rwa [abs_mul]
    nlinarith [abs_nonneg ((1 - t) * ρ), sq_abs ((1 - t) * ρ), h1t]
  have hs1 : 0 < Real.sqrt (1 - ρ ^ 2) := Real.sqrt_pos.mpr h1
  have hsd : 0 < Real.sqrt (1 - (1 - t) ^ 2 * ρ ^ 2) := Real.sqrt_pos.mpr hden
  rw [cgf, mgf]
  have hae : (fun p : ℝ × ℝ ↦
      Real.exp (t * llr (gaussianJointMeasure ρ) gaussianNullMeasure p)) =ᵐ[gaussianNullMeasure]
      fun p ↦ Real.exp (-(t / 2) * Real.log (1 - ρ ^ 2)) *
        Real.exp (t * (-(p.1 ^ 2 + p.2 ^ 2) * ρ ^ 2 + 2 * p.1 * p.2 * ρ) /
          (2 * (1 - ρ ^ 2))) := by
    filter_upwards [llr_gaussianJointMeasure_ae_eq hρ] with p hp
    rw [hp, ← Real.exp_add]; congr 1; ring
  rw [integral_congr_ae hae, integral_const_mul,
    (gaussian_exp_quad_integrable_and_integral hρ ht).2,
    Real.log_mul (Real.exp_pos _).ne' (div_pos hs1 hsd).ne', Real.log_exp,
    Real.log_div hs1.ne' hsd.ne', Real.log_sqrt h1.le, Real.log_sqrt hden.le]
  ring

/-- Exponential-integrability domain for the Gaussian LLR under `P`: `|t| * |ρ| < 1`
(repaired from `main.tex` line 450). -/
theorem integrableExpSet_gaussianLLR_P {ρ t : ℝ} (hρ : |ρ| < 1) (ht : |t| * |ρ| < 1) :
    t ∈ integrableExpSet (llr (gaussianJointMeasure ρ) gaussianNullMeasure)
      (gaussianJointMeasure ρ) := by
  let _ := isProbabilityMeasure_gaussianJointMeasure ρ
  rw [integrableExpSet_llr_P_iff _ _ (gaussianJointMeasure_ac_null hρ)
    (gaussianNullMeasure_ac_joint hρ)]
  exact integrableExpSet_gaussianLLR_Q hρ (by simpa using ht)

/-- Exact CGF of the Gaussian LLR under `P` (`main.tex` line 449):
`\psi_P(t) = -(t / 2) \log(1 - \rho^2) - (1 / 2) \log(1 - t^2 \rho^2)` for `|t| * |ρ| < 1`. -/
theorem cgf_gaussianLLR_P {ρ t : ℝ} (hρ : |ρ| < 1) (ht : |t| * |ρ| < 1) :
    cgf (llr (gaussianJointMeasure ρ) gaussianNullMeasure) (gaussianJointMeasure ρ) t =
      -(t / 2) * Real.log (1 - ρ ^ 2) - (1 / 2 : ℝ) * Real.log (1 - t ^ 2 * ρ ^ 2) := by
  let _ := isProbabilityMeasure_gaussianJointMeasure ρ
  rw [cgf_llr_P_eq_add_one _ _ (gaussianJointMeasure_ac_null hρ)
    (gaussianNullMeasure_ac_joint hρ), cgf_gaussianLLR_Q hρ (by simpa using ht)]
  ring_nf

/-! #### Elementary Gaussian polynomial moments for KL, centered LLR, and variances -/

private lemma integrable_pow_stdGaussian1D (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) stdGaussian1D :=
  TauCeti.integrable_pow_gaussianReal 0 1 k

private lemma integral_id_stdGaussian1D : ∫ x : ℝ, x ∂stdGaussian1D = 0 := by
  rw [stdGaussian1D_def]; simp

private lemma integral_sq_stdGaussian1D : ∫ x : ℝ, x ^ 2 ∂stdGaussian1D = 1 := by
  simpa [stdGaussian1D_def, Polynomial.hermite_one, sq] using
    TauCeti.integral_hermite_mul_hermite_gaussianReal 1 1

private lemma integral_pow_four_stdGaussian1D : ∫ x : ℝ, x ^ 4 ∂stdGaussian1D = 3 := by
  have h := TauCeti.integral_hermite_mul_hermite_gaussianReal 2 2
  have hexp : ∀ x : ℝ, Polynomial.aeval x (Polynomial.hermite 2) *
      Polynomial.aeval x (Polynomial.hermite 2) = (x ^ 4 + (-2 : ℝ) * x ^ 2) + 1 := fun x ↦ by
    simp [Polynomial.hermite_succ, Polynomial.hermite_zero, sq]; ring
  simp_rw [hexp] at h
  have i4 := integrable_pow_stdGaussian1D 4
  have i2 := (integrable_pow_stdGaussian1D 2).const_mul (-2 : ℝ)
  have i42 : Integrable (fun x : ℝ ↦ x ^ 4 + (-2 : ℝ) * x ^ 2) stdGaussian1D := i4.add i2
  rw [← stdGaussian1D_def, integral_add i42 (integrable_const 1), integral_add i4 i2,
    integral_const_mul, integral_sq_stdGaussian1D, integral_const] at h
  simp only [probReal_univ, smul_eq_mul, mul_one, ite_true, Nat.factorial_two,
    Nat.cast_ofNat] at h
  linarith

private lemma integrable_prod_pow_gaussianNull (i j : ℕ) :
    Integrable (fun p : ℝ × ℝ ↦ p.1 ^ i * p.2 ^ j) gaussianNullMeasure :=
  (integrable_pow_stdGaussian1D i).mul_prod (integrable_pow_stdGaussian1D j)

private lemma integral_prod_pow_gaussianNull (i j : ℕ) :
    ∫ p : ℝ × ℝ, p.1 ^ i * p.2 ^ j ∂gaussianNullMeasure =
      (∫ x : ℝ, x ^ i ∂stdGaussian1D) * (∫ y : ℝ, y ^ j ∂stdGaussian1D) :=
  integral_prod_mul (fun x : ℝ ↦ x ^ i) (fun y : ℝ ↦ y ^ j)

private lemma memLp_quad_gaussianNull (c₀ c₁ c₂ c₃ : ℝ) :
    MemLp (fun p : ℝ × ℝ ↦ c₀ + c₁ * p.1 ^ 2 + c₂ * p.2 ^ 2 + c₃ * (p.1 * p.2)) 2
      gaussianNullMeasure := by
  have h1 : MemLp (fun p : ℝ × ℝ ↦ p.1 ^ 2) 2 gaussianNullMeasure :=
    (memLp_two_iff_integrable_sq (by fun_prop : Continuous _).aestronglyMeasurable).mpr
      ((integrable_prod_pow_gaussianNull 4 0).congr (Eventually.of_forall fun p ↦ by ring))
  have h2 : MemLp (fun p : ℝ × ℝ ↦ p.2 ^ 2) 2 gaussianNullMeasure :=
    (memLp_two_iff_integrable_sq (by fun_prop : Continuous _).aestronglyMeasurable).mpr
      ((integrable_prod_pow_gaussianNull 0 4).congr (Eventually.of_forall fun p ↦ by ring))
  have h3 : MemLp (fun p : ℝ × ℝ ↦ p.1 * p.2) 2 gaussianNullMeasure :=
    (memLp_two_iff_integrable_sq (by fun_prop : Continuous _).aestronglyMeasurable).mpr
      ((integrable_prod_pow_gaussianNull 2 2).congr (Eventually.of_forall fun p ↦ by ring))
  exact (((memLp_const c₀).add (h1.const_mul c₁)).add (h2.const_mul c₂)).add (h3.const_mul c₃)

private lemma integral_quad_gaussianNull (c₀ c₁ c₂ c₃ : ℝ) :
    ∫ p : ℝ × ℝ, (c₀ + c₁ * p.1 ^ 2 + c₂ * p.2 ^ 2 + c₃ * (p.1 * p.2)) ∂gaussianNullMeasure =
      c₀ + c₁ + c₂ := by
  have i0 : Integrable (fun _ : ℝ × ℝ ↦ c₀) gaussianNullMeasure := integrable_const c₀
  have i1 : Integrable (fun p : ℝ × ℝ ↦ c₁ * p.1 ^ 2) gaussianNullMeasure :=
    ((integrable_prod_pow_gaussianNull 2 0).const_mul c₁).congr
      (Eventually.of_forall fun _ ↦ by simp)
  have i2 : Integrable (fun p : ℝ × ℝ ↦ c₂ * p.2 ^ 2) gaussianNullMeasure :=
    ((integrable_prod_pow_gaussianNull 0 2).const_mul c₂).congr
      (Eventually.of_forall fun _ ↦ by simp)
  have i3 : Integrable (fun p : ℝ × ℝ ↦ c₃ * (p.1 * p.2)) gaussianNullMeasure :=
    ((integrable_prod_pow_gaussianNull 1 1).const_mul c₃).congr
      (Eventually.of_forall fun _ ↦ by simp)
  have i01 : Integrable (fun p : ℝ × ℝ ↦ c₀ + c₁ * p.1 ^ 2) gaussianNullMeasure := i0.add i1
  have i012 : Integrable (fun p : ℝ × ℝ ↦ c₀ + c₁ * p.1 ^ 2 + c₂ * p.2 ^ 2) gaussianNullMeasure :=
    i01.add i2
  rw [integral_add i012 i3, integral_add i01 i2, integral_add i0 i1,
    integral_const, integral_const_mul, integral_const_mul, integral_const_mul,
    show ∫ p : ℝ × ℝ, p.1 ^ 2 ∂gaussianNullMeasure = 1 by
      simpa [integral_sq_stdGaussian1D] using integral_prod_pow_gaussianNull 2 0,
    show ∫ p : ℝ × ℝ, p.2 ^ 2 ∂gaussianNullMeasure = 1 by
      simpa [integral_sq_stdGaussian1D] using integral_prod_pow_gaussianNull 0 2,
    show ∫ p : ℝ × ℝ, p.1 * p.2 ∂gaussianNullMeasure = 0 by
      simpa [integral_id_stdGaussian1D] using integral_prod_pow_gaussianNull 1 1]
  simp

private lemma gaussian_llr_comp_eq {ρ : ℝ} (hρ : |ρ| < 1) (p : ℝ × ℝ) :
    -(1 / 2 : ℝ) * Real.log (1 - ρ ^ 2) +
        (-(p.1 ^ 2 + (ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2) ^ 2) * ρ ^ 2 +
          2 * p.1 * (ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2) * ρ) / (2 * (1 - ρ ^ 2)) =
      -(1 / 2 : ℝ) * Real.log (1 - ρ ^ 2) + (ρ ^ 2 / 2) * p.1 ^ 2 +
        (-(ρ ^ 2 / 2)) * p.2 ^ 2 + (ρ * Real.sqrt (1 - ρ ^ 2)) * (p.1 * p.2) := by
  have h1 : 0 < 1 - ρ ^ 2 := one_sub_sq_pos hρ
  have hexp : (ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2) ^ 2 =
      ρ ^ 2 * p.1 ^ 2 + 2 * ρ * Real.sqrt (1 - ρ ^ 2) * p.1 * p.2 + (1 - ρ ^ 2) * p.2 ^ 2 := by
    linear_combination p.2 ^ 2 * Real.sq_sqrt h1.le
  rw [hexp]; field_simp [h1.ne']; ring

private lemma memLp_llr_gaussian_Q {ρ : ℝ} (hρ : |ρ| < 1) :
    MemLp (llr (gaussianJointMeasure ρ) gaussianNullMeasure) 2 gaussianNullMeasure := by
  have h1 : 1 - ρ ^ 2 ≠ 0 := (one_sub_sq_pos hρ).ne'
  refine (memLp_quad_gaussianNull (-(1 / 2 : ℝ) * Real.log (1 - ρ ^ 2))
    (-(ρ ^ 2 / (2 * (1 - ρ ^ 2)))) (-(ρ ^ 2 / (2 * (1 - ρ ^ 2)))) (ρ / (1 - ρ ^ 2))).ae_eq ?_
  filter_upwards [llr_gaussianJointMeasure_ae_eq hρ] with p hp
  rw [hp]; field_simp [h1]; ring

private lemma memLp_llr_gaussian_P {ρ : ℝ} (hρ : |ρ| < 1) :
    MemLp (llr (gaussianJointMeasure ρ) gaussianNullMeasure) 2 (gaussianJointMeasure ρ) := by
  let _ := isProbabilityMeasure_gaussianJointMeasure ρ
  let f : ℝ × ℝ → ℝ := fun p ↦ -(1 / 2 : ℝ) * Real.log (1 - ρ ^ 2) +
    (-(p.1 ^ 2 + p.2 ^ 2) * ρ ^ 2 + 2 * p.1 * p.2 * ρ) / (2 * (1 - ρ ^ 2))
  have hmem_f : MemLp f 2 (gaussianJointMeasure ρ) := by
    rw [gaussianJointMeasure_def, memLp_map_measure_iff
      (by dsimp only [f]; fun_prop : Continuous f).aestronglyMeasurable
      (measurable_gaussianMap ρ).aemeasurable]
    exact (memLp_quad_gaussianNull (-(1 / 2 : ℝ) * Real.log (1 - ρ ^ 2))
      (ρ ^ 2 / 2) (-(ρ ^ 2 / 2)) (ρ * Real.sqrt (1 - ρ ^ 2))).ae_eq
      (Eventually.of_forall fun p ↦ (gaussian_llr_comp_eq hρ p).symm)
  exact hmem_f.ae_eq (llr_gaussianJointMeasure_ae_eq_P hρ).symm

private lemma integrable_llr_gaussian_P {ρ : ℝ} (hρ : |ρ| < 1) :
    Integrable (llr (gaussianJointMeasure ρ) gaussianNullMeasure) (gaussianJointMeasure ρ) := by
  let _ := isProbabilityMeasure_gaussianJointMeasure ρ
  exact (memLp_llr_gaussian_P hρ).integrable one_le_two

private lemma integrable_llr_gaussian_Q {ρ : ℝ} (hρ : |ρ| < 1) :
    Integrable (llr gaussianNullMeasure (gaussianJointMeasure ρ)) gaussianNullMeasure := by
  let _ := isProbabilityMeasure_gaussianJointMeasure ρ
  rw [← integrable_llr_Q_iff (gaussianNullMeasure_ac_joint hρ)]
  exact (memLp_llr_gaussian_Q hρ).integrable one_le_two

/-- Exact KL divergence `D_KL(P_{XY} ‖ Q_{XY}) = -(1/2) * log(1 - ρ^2)` (`main.tex` line 457). -/
theorem klDiv_gaussian_P_Q {ρ : ℝ} (hρ : |ρ| < 1) :
    (InformationTheory.klDiv (gaussianJointMeasure ρ) gaussianNullMeasure).toReal =
      -(1 / 2 : ℝ) * Real.log (1 - ρ ^ 2) := by
  let _ := isProbabilityMeasure_gaussianJointMeasure ρ
  rw [← integral_llr_P_eq _ _ (gaussianJointMeasure_ac_null hρ),
    integral_congr_ae (llr_gaussianJointMeasure_ae_eq_P hρ), gaussianJointMeasure_def,
    integral_map (measurable_gaussianMap ρ).aemeasurable
      (by fun_prop : Continuous _).aestronglyMeasurable]
  simp_rw [gaussian_llr_comp_eq hρ]
  rw [integral_quad_gaussianNull]; ring

/-- Exact reverse KL divergence `D_KL(Q_{XY} ‖ P_{XY}) = (1/2) * log(1 - ρ^2) + ρ^2 / (1 - ρ^2)`
(`main.tex` line 458). -/
theorem klDiv_gaussian_Q_P {ρ : ℝ} (hρ : |ρ| < 1) :
    (InformationTheory.klDiv gaussianNullMeasure (gaussianJointMeasure ρ)).toReal =
      (1 / 2 : ℝ) * Real.log (1 - ρ ^ 2) + ρ ^ 2 / (1 - ρ ^ 2) := by
  let _ := isProbabilityMeasure_gaussianJointMeasure ρ
  have h1 : 0 < 1 - ρ ^ 2 := one_sub_sq_pos hρ
  have hneg := integral_llr_Q_eq (gaussianJointMeasure ρ) gaussianNullMeasure
    (gaussianNullMeasure_ac_joint hρ)
  rw [integral_congr_ae (llr_gaussianJointMeasure_ae_eq hρ),
    show (fun p : ℝ × ℝ ↦ -(1 / 2 : ℝ) * Real.log (1 - ρ ^ 2) +
        (-(p.1 ^ 2 + p.2 ^ 2) * ρ ^ 2 + 2 * p.1 * p.2 * ρ) / (2 * (1 - ρ ^ 2))) =
      fun p ↦ -(1 / 2 : ℝ) * Real.log (1 - ρ ^ 2) + (-(ρ ^ 2 / (2 * (1 - ρ ^ 2)))) * p.1 ^ 2 +
        (-(ρ ^ 2 / (2 * (1 - ρ ^ 2)))) * p.2 ^ 2 + (ρ / (1 - ρ ^ 2)) * (p.1 * p.2) by
      ext p; field_simp [h1.ne']; ring,
    integral_quad_gaussianNull] at hneg
  have hsum : -(ρ ^ 2 / (2 * (1 - ρ ^ 2))) + -(ρ ^ 2 / (2 * (1 - ρ ^ 2))) =
      -(ρ ^ 2 / (1 - ρ ^ 2)) := by field_simp [h1.ne']; ring
  linarith

/-- Exact symmetric KL (Jeffreys) divergence `symmKLDiv P Q = ρ^2 / (1 - ρ^2)`. -/
theorem symmKLDiv_gaussian {ρ : ℝ} (hρ : |ρ| < 1) :
    symmKLDiv (gaussianJointMeasure ρ) gaussianNullMeasure = ρ ^ 2 / (1 - ρ ^ 2) := by
  let _ := isProbabilityMeasure_gaussianJointMeasure ρ
  have hfin := jeffreysDiv_ne_top_of_ac (gaussianJointMeasure_ac_null hρ)
    (gaussianNullMeasure_ac_joint hρ) (integrable_llr_gaussian_P hρ)
    (integrable_llr_gaussian_Q hρ)
  rw [symmKLDiv_eq_toReal_klDiv_add hfin, klDiv_gaussian_P_Q hρ, klDiv_gaussian_Q_P hρ]; ring

private lemma klDiv_gaussian_P_Q_pos {ρ : ℝ} (hρ : |ρ| < 1) (hρ0 : ρ ≠ 0) :
    0 < (InformationTheory.klDiv (gaussianJointMeasure ρ) gaussianNullMeasure).toReal := by
  rw [klDiv_gaussian_P_Q hρ]
  linarith [Real.log_neg (one_sub_sq_pos hρ) (by nlinarith [sq_pos_of_ne_zero hρ0])]

private lemma klDiv_gaussian_Q_P_pos {ρ : ℝ} (hρ : |ρ| < 1) (hρ0 : ρ ≠ 0) :
    0 < (InformationTheory.klDiv gaussianNullMeasure (gaussianJointMeasure ρ)).toReal := by
  rw [klDiv_gaussian_Q_P hρ]
  have h1 : 0 < 1 - ρ ^ 2 := one_sub_sq_pos hρ
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
  rw [Real.log_inv] at hinv
  have heq : (1 - ρ ^ 2)⁻¹ - 1 = ρ ^ 2 / (1 - ρ ^ 2) := by field_simp [h1.ne']; ring
  linarith [div_pos (sq_pos_of_ne_zero hρ0) h1]

private lemma eighth_le_log_chernoff {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    (1 / 8 : ℝ) * x ≤ -(1 / 4 : ℝ) * Real.log (1 - x) + (1 / 2 : ℝ) * Real.log (1 - x / 4) := by
  have h1 : 0 < 1 - x := by linarith
  have h4 : 0 < 1 - x / 4 := by linarith
  have hstep1 : 1 - x ≤ (1 - x / 2) * Real.exp (-(x / 2)) :=
    (by nlinarith : 1 - x ≤ (1 - x / 2) ^ 2).trans (by
      rw [sq]
      exact mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp (-(x / 2))]) (by linarith))
  have hmul := mul_le_mul_of_nonneg_right hstep1 (Real.exp_pos (x / 2)).le
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  have hstep3 : Real.exp (x / 2) ≤ (1 - x / 4) ^ 2 / (1 - x) :=
    (le_div_iff₀ h1).mpr (by nlinarith)
  have hlog := Real.log_le_log (Real.exp_pos (x / 2)) hstep3
  rw [Real.log_exp, Real.log_div (pow_pos h4 2).ne' h1.ne', Real.log_pow] at hlog
  push_cast at hlog; linarith

private lemma cramerRate_gaussian_Q_zero_ne_top {ρ : ℝ} (hρ : |ρ| < 1) :
    cramerRate (llr (gaussianJointMeasure ρ) gaussianNullMeasure) gaussianNullMeasure 0 ≠ ⊤ := by
  let _ : IsProbabilityMeasure (gaussianJointMeasure ρ) :=
    isProbabilityMeasure_gaussianJointMeasure ρ
  exact cramerRate_llr_Q_ne_top_of_mem_Icc (gaussianJointMeasure ρ) gaussianNullMeasure
    (gaussianJointMeasure_ac_null hρ) (gaussianNullMeasure_ac_joint hρ)
    (integrable_llr_gaussian_P hρ) (integrable_llr_gaussian_Q hρ)
    ⟨neg_nonpos.mpr ENNReal.toReal_nonneg, ENNReal.toReal_nonneg⟩

private lemma cramerRate_gaussian_P_zero_eq_Q {ρ : ℝ} (hρ : |ρ| < 1) :
    (cramerRate (llr (gaussianJointMeasure ρ) gaussianNullMeasure)
        (gaussianJointMeasure ρ) 0).toReal =
      (cramerRate (llr (gaussianJointMeasure ρ) gaussianNullMeasure)
        gaussianNullMeasure 0).toReal := by
  let _ : IsProbabilityMeasure (gaussianJointMeasure ρ) :=
    isProbabilityMeasure_gaussianJointMeasure ρ
  rw [toReal_cramerRate_llr_P_eq_sub _ _ (gaussianJointMeasure_ac_null hρ)
    (gaussianNullMeasure_ac_joint hρ) 0 (cramerRate_gaussian_Q_zero_ne_top hρ), sub_zero]

/-- Sharp Chernoff lower bound at `τ = 0` under `Q` (repaired from `\eqref{eqn:EQExamp}`,
`main.tex` line 445):
`-(1/4) * log(1 - ρ^2) + (1/2) * log(1 - ρ^2 / 4) ≤ (cramerRate ... Q 0).toReal`. -/
theorem cramerRate_gaussian_Q_zero_ge {ρ : ℝ} (hρ : |ρ| < 1) :
    -(1 / 4 : ℝ) * Real.log (1 - ρ ^ 2) + (1 / 2 : ℝ) * Real.log (1 - ρ ^ 2 / 4) ≤
      (cramerRate (llr (gaussianJointMeasure ρ) gaussianNullMeasure)
        gaussianNullMeasure 0).toReal := by
  have hhalf : |1 - (1 / 2 : ℝ)| * |ρ| < 1 := by
    rw [show |1 - (1 / 2 : ℝ)| = 1 / 2 by norm_num]; linarith [abs_nonneg ρ]
  have hle := le_cramerRate_of_mem (integrableExpSet_gaussianLLR_Q hρ hhalf) 0
  rw [cgf_gaussianLLR_Q hρ hhalf] at hle
  have htoReal := ENNReal.toReal_mono (cramerRate_gaussian_Q_zero_ne_top hρ) hle
  have hsimp : (1 / 2 : ℝ) * 0 - (-((1 / 2 - 1) / 2) * Real.log (1 - ρ ^ 2) -
      (1 / 2 : ℝ) * Real.log (1 - (1 - 1 / 2) ^ 2 * ρ ^ 2)) =
      -(1 / 4 : ℝ) * Real.log (1 - ρ ^ 2) + (1 / 2 : ℝ) * Real.log (1 - ρ ^ 2 / 4) := by ring_nf
  have hnn : 0 ≤ -(1 / 4 : ℝ) * Real.log (1 - ρ ^ 2) + (1 / 2 : ℝ) * Real.log (1 - ρ ^ 2 / 4) :=
    (by positivity : (0 : ℝ) ≤ (1 / 8 : ℝ) * ρ ^ 2).trans
      (eighth_le_log_chernoff (sq_nonneg ρ) (by linarith [one_sub_sq_pos hρ]))
  rwa [hsimp, ENNReal.toReal_ofReal hnn] at htoReal

/-- Sharp Chernoff lower bound at `τ = 0` under `P` (`main.tex` line 453):
`-(1/4) * log(1 - ρ^2) + (1/2) * log(1 - ρ^2 / 4) ≤ (cramerRate ... P 0).toReal`. -/
theorem cramerRate_gaussian_P_zero_ge {ρ : ℝ} (hρ : |ρ| < 1) :
    -(1 / 4 : ℝ) * Real.log (1 - ρ ^ 2) + (1 / 2 : ℝ) * Real.log (1 - ρ ^ 2 / 4) ≤
      (cramerRate (llr (gaussianJointMeasure ρ) gaussianNullMeasure)
        (gaussianJointMeasure ρ) 0).toReal := by
  rw [cramerRate_gaussian_P_zero_eq_Q hρ]; exact cramerRate_gaussian_Q_zero_ge hρ

/-- Quadratic lower bound `(1 / 8) * ρ ^ 2 ≤ (cramerRate ... Q 0).toReal` for all `|ρ| < 1`. -/
theorem eighth_sq_le_cramerRate_gaussian_zero {ρ : ℝ} (hρ : |ρ| < 1) :
    (1 / 8 : ℝ) * ρ ^ 2 ≤
      (cramerRate (llr (gaussianJointMeasure ρ) gaussianNullMeasure)
        gaussianNullMeasure 0).toReal :=
  (eighth_le_log_chernoff (sq_nonneg ρ) (by linarith [one_sub_sq_pos hρ])).trans
    (cramerRate_gaussian_Q_zero_ge hρ)

/-- Quadratic lower bound `(1 / 8) * ρ ^ 2 ≤ (cramerRate ... P 0).toReal` for all `|ρ| < 1`. -/
theorem eighth_sq_le_cramerRate_gaussian_P_zero {ρ : ℝ} (hρ : |ρ| < 1) :
    (1 / 8 : ℝ) * ρ ^ 2 ≤
      (cramerRate (llr (gaussianJointMeasure ρ) gaussianNullMeasure)
        (gaussianJointMeasure ρ) 0).toReal :=
  (eighth_le_log_chernoff (sq_nonneg ρ) (by linarith [one_sub_sq_pos hρ])).trans
    (cramerRate_gaussian_P_zero_ge hρ)

/-- **Example 3 (GLRT strong detection)**: when `n, d → ∞`, `|ρ k| < 1`, `ρ k ≠ 0` eventually,
and `d k * ρ k ^ 2 / log(n k) → ∞` (`d ρ^2 = ω(log n)`), `glrtTest` at threshold `τ = 0` achieves
vanishing worst-case risk and strong detection (`main.tex` line 455). -/
theorem gaussian_glrt_strong_detection {n d : ℕ → ℕ} {ρ : ℕ → ℝ}
    (hn : Tendsto n atTop atTop) (hd : Tendsto d atTop atTop)
    (hρ : ∀ k, |ρ k| < 1) (hρ0 : ∀ᶠ k in atTop, ρ k ≠ 0)
    (hcond : Tendsto (fun k ↦ (d k : ℝ) * ρ k ^ 2 / Real.log (n k : ℝ)) atTop atTop) :
    Tendsto (fun k ↦ worstCaseRisk (n k) (d k) gaussianNullMeasure (gaussianJointMeasure (ρ k))
        (glrtTest (n k) (d k) gaussianNullMeasure (gaussianJointMeasure (ρ k)) 0)) atTop (𝓝 0) ∧
      IsStrongDetectionAdmissible n d (fun _ ↦ gaussianNullMeasure)
        (fun k ↦ gaussianJointMeasure (ρ k)) := by
  let _ : ∀ k, IsProbabilityMeasure (gaussianJointMeasure (ρ k)) :=
    fun k ↦ isProbabilityMeasure_gaussianJointMeasure (ρ k)
  have hn_real : Tendsto (fun k ↦ (n k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hlog_n : Tendsto (fun k ↦ Real.log (n k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hn_real
  have hn_log : Tendsto (fun k ↦ (n k : ℝ) * Real.log (n k : ℝ)) atTop atTop :=
    hn_real.atTop_mul_atTop₀ hlog_n
  have hτ : ∀ᶠ k in atTop, (0 : ℝ) ∈ Ioo
      (-(InformationTheory.klDiv gaussianNullMeasure (gaussianJointMeasure (ρ k))).toReal)
      (InformationTheory.klDiv (gaussianJointMeasure (ρ k)) gaussianNullMeasure).toReal := by
    filter_upwards [hρ0] with k hk0
    exact ⟨neg_lt_zero.mpr (klDiv_gaussian_Q_P_pos (hρ k) hk0), klDiv_gaussian_P_Q_pos (hρ k) hk0⟩
  have hEQ : Tendsto (fun k ↦ (d k * n k : ℝ) *
      (cramerRate (llr (gaussianJointMeasure (ρ k)) gaussianNullMeasure)
        gaussianNullMeasure 0).toReal -
      ((n k : ℝ) * Real.log ((n k : ℝ) / Real.exp 1) + Real.log (n k : ℝ) + 1)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ hn_log
    filter_upwards [hn.eventually (eventually_ge_atTop 2),
      hlog_n.eventually (eventually_gt_atTop 0),
      hcond.eventually (eventually_ge_atTop 16)] with k hnk hlk hck
    have hnk_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (by omega)
    have hlog_div : Real.log ((n k : ℝ) / Real.exp 1) = Real.log (n k : ℝ) - 1 := by
      rw [Real.log_div hnk_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
    have hlog_le : Real.log (n k : ℝ) ≤ (n k : ℝ) - 1 := Real.log_le_sub_one_of_pos hnk_pos
    have hmul : 16 * Real.log (n k : ℝ) ≤ (d k : ℝ) * ρ k ^ 2 := (le_div_iff₀ hlk).mp hck
    have hdn : 2 * ((n k : ℝ) * Real.log (n k : ℝ)) ≤ (d k * n k : ℝ) *
        (cramerRate (llr (gaussianJointMeasure (ρ k)) gaussianNullMeasure)
          gaussianNullMeasure 0).toReal := by
      have h1 := mul_le_mul_of_nonneg_left (eighth_sq_le_cramerRate_gaussian_zero (hρ k))
        (by positivity : (0 : ℝ) ≤ d k * n k)
      nlinarith
    rw [hlog_div]; nlinarith
  have hEP : Tendsto (fun k ↦ (d k * n k : ℝ) *
      (cramerRate (llr (gaussianJointMeasure (ρ k)) gaussianNullMeasure)
        (gaussianJointMeasure (ρ k)) 0).toReal) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ hn_log
    filter_upwards [hlog_n.eventually (eventually_gt_atTop 0),
      hcond.eventually (eventually_ge_atTop 8)] with k hlk hck
    have hmul : 8 * Real.log (n k : ℝ) ≤ (d k : ℝ) * ρ k ^ 2 := (le_div_iff₀ hlk).mp hck
    have h1 := mul_le_mul_of_nonneg_left (eighth_sq_le_cramerRate_gaussian_P_zero (hρ k))
      (by positivity : (0 : ℝ) ≤ d k * n k)
    nlinarith [Nat.cast_nonneg (α := ℝ) (n k)]
  have hlim := tendsto_worstCaseRisk_glrtTest_zero (μX := fun _ ↦ stdGaussian1D)
    (μY := fun _ ↦ stdGaussian1D) (fun _ ↦ rfl) hn hd
    (Eventually.of_forall fun k ↦ gaussianJointMeasure_ac_null (hρ k))
    (Eventually.of_forall fun k ↦ gaussianNullMeasure_ac_joint (hρ k))
    (Eventually.of_forall fun k ↦ integrable_llr_gaussian_P (hρ k))
    (Eventually.of_forall fun k ↦ integrable_llr_gaussian_Q (hρ k)) hτ hEQ hEP
  exact ⟨hlim, isStrongDetectionAdmissible_of_tendsto_worstCaseRisk
    (fun k ↦ measurable_glrtTest _ _ _ _ _) hlim⟩

/-- Almost-everywhere formula for the centered Gaussian LLR kernel under `Q`:
`\mathcal{K}(x, y) = \frac{\rho}{1 - \rho^2} x y` (`main.tex` line 462). -/
theorem centeredLLR_gaussian_ae_eq {ρ : ℝ} (hρ : |ρ| < 1) :
    (fun p : ℝ × ℝ ↦ centeredLLR (gaussianJointMeasure ρ) p.1 p.2) =ᵐ[gaussianNullMeasure]
      fun p ↦ (ρ / (1 - ρ ^ 2)) * (p.1 * p.2) := by
  have h1 : 0 < 1 - ρ ^ 2 := one_sub_sq_pos hρ
  let f : ℝ × ℝ → ℝ := fun p ↦ -(1 / 2 : ℝ) * Real.log (1 - ρ ^ 2) +
    (-(p.1 ^ 2 + p.2 ^ 2) * ρ ^ 2 + 2 * p.1 * p.2 * ρ) / (2 * (1 - ρ ^ 2))
  have hae_Q : llr (gaussianJointMeasure ρ) gaussianNullMeasure =ᵐ[gaussianNullMeasure] f :=
    llr_gaussianJointMeasure_ae_eq hρ
  have hmarg_x : ∀ᵐ x ∂stdGaussian1D,
      (∫ b : ℝ, llr (gaussianJointMeasure ρ) gaussianNullMeasure (x, b) ∂stdGaussian1D) =
        ∫ b : ℝ, f (x, b) ∂stdGaussian1D := by
    filter_upwards [Measure.ae_ae_of_ae_prod hae_Q] with x hx; exact integral_congr_ae hx
  have hmarg_y : ∀ᵐ y ∂stdGaussian1D,
      (∫ a : ℝ, llr (gaussianJointMeasure ρ) gaussianNullMeasure (a, y) ∂stdGaussian1D) =
        ∫ a : ℝ, f (a, y) ∂stdGaussian1D := by
    have hmp : MeasurePreserving Prod.swap gaussianNullMeasure gaussianNullMeasure :=
      ⟨measurable_swap, by rw [gaussianNullMeasure_def, Measure.prod_swap]⟩
    filter_upwards [Measure.ae_ae_of_ae_prod (hmp.quasiMeasurePreserving.ae_eq_comp hae_Q)]
      with y hy
    exact integral_congr_ae hy
  have hf_int_y : ∀ x : ℝ, ∫ b : ℝ, f (x, b) ∂stdGaussian1D =
      -(1 / 2 : ℝ) * Real.log (1 - ρ ^ 2) + (-(x ^ 2 + 1) * ρ ^ 2) / (2 * (1 - ρ ^ 2)) := by
    intro x
    set c₀ : ℝ := -(1 / 2 : ℝ) * Real.log (1 - ρ ^ 2) - x ^ 2 * ρ ^ 2 / (2 * (1 - ρ ^ 2))
    set c₂ : ℝ := -(ρ ^ 2 / (2 * (1 - ρ ^ 2)))
    set c₁ : ℝ := x * ρ / (1 - ρ ^ 2)
    have hsplit : (fun b : ℝ ↦ f (x, b)) = fun b ↦ (c₀ + c₂ * b ^ 2) + c₁ * b := by
      ext b; dsimp only [f, c₀, c₁, c₂]; field_simp [h1.ne']; ring
    have i0 : Integrable (fun _ : ℝ ↦ c₀) stdGaussian1D := integrable_const c₀
    have i2 : Integrable (fun b : ℝ ↦ c₂ * b ^ 2) stdGaussian1D :=
      (integrable_pow_stdGaussian1D 2).const_mul c₂
    have i02 : Integrable (fun b : ℝ ↦ c₀ + c₂ * b ^ 2) stdGaussian1D := i0.add i2
    have i1 : Integrable (fun b : ℝ ↦ c₁ * b) stdGaussian1D :=
      ((integrable_pow_stdGaussian1D 1).const_mul c₁).congr (Eventually.of_forall fun _ ↦ by simp)
    rw [hsplit, integral_add i02 i1, integral_add i0 i2, integral_const, integral_const_mul,
      integral_const_mul, integral_sq_stdGaussian1D, integral_id_stdGaussian1D]
    simp only [probReal_univ, smul_eq_mul, one_mul, mul_one, mul_zero, add_zero]
    dsimp only [c₀, c₂]; field_simp [h1.ne']; ring
  have hf_int_x : ∀ y : ℝ, ∫ a : ℝ, f (a, y) ∂stdGaussian1D =
      -(1 / 2 : ℝ) * Real.log (1 - ρ ^ 2) + (-(1 + y ^ 2) * ρ ^ 2) / (2 * (1 - ρ ^ 2)) := by
    intro y
    rw [show (fun a : ℝ ↦ f (a, y)) = fun a ↦ f (y, a) by ext a; dsimp only [f]; ring,
      hf_int_y y]; ring
  filter_upwards [hae_Q, Measure.quasiMeasurePreserving_fst.ae hmarg_x,
    Measure.quasiMeasurePreserving_snd.ae hmarg_y] with p hp hmx hmy
  rw [centeredLLR_def, gaussianJointMeasure_map_fst ρ, gaussianJointMeasure_map_snd hρ,
    ← gaussianNullMeasure_def]
  dsimp only
  rw [show llr (gaussianJointMeasure ρ) gaussianNullMeasure (p.1, p.2) = f p from hp,
    hmx, hmy, hf_int_y p.1, hf_int_x p.2, klDiv_gaussian_Q_P hρ]
  dsimp only [f]; field_simp [h1.ne']; ring

/-- Almost-everywhere formula for the centered Gaussian LLR kernel under `P`. -/
theorem centeredLLR_gaussian_ae_eq_P {ρ : ℝ} (hρ : |ρ| < 1) :
    (fun p : ℝ × ℝ ↦ centeredLLR (gaussianJointMeasure ρ) p.1 p.2) =ᵐ[gaussianJointMeasure ρ]
      fun p ↦ (ρ / (1 - ρ ^ 2)) * (p.1 * p.2) :=
  (gaussianJointMeasure_ac_null hρ).ae_eq (centeredLLR_gaussian_ae_eq hρ)

/-- Exact null variance of the centered Gaussian LLR kernel (`main.tex` line 464):
`\mathrm{Var}_{Q_{XY}}(\mathcal{K}(A, B)) = \frac{\rho^2}{(1 - \rho^2)^2}`. -/
theorem variance_centeredLLR_gaussian_Q {ρ : ℝ} (hρ : |ρ| < 1) :
    variance (fun p : ℝ × ℝ ↦ centeredLLR (gaussianJointMeasure ρ) p.1 p.2) gaussianNullMeasure =
      ρ ^ 2 / (1 - ρ ^ 2) ^ 2 := by
  rw [variance_congr (centeredLLR_gaussian_ae_eq hρ), variance_const_mul]
  have hmem : MemLp (fun p : ℝ × ℝ ↦ p.1 * p.2) 2 gaussianNullMeasure := by
    rw [memLp_two_iff_integrable_sq (by fun_prop : Continuous _).aestronglyMeasurable]
    exact (integrable_prod_pow_gaussianNull 2 2).congr (Eventually.of_forall fun p ↦ by ring)
  rw [variance_eq_sub hmem]; simp only [Pi.pow_apply]
  have hsq : ∫ p : ℝ × ℝ, (p.1 * p.2) ^ 2 ∂gaussianNullMeasure = 1 := by
    rw [show (fun p : ℝ × ℝ ↦ (p.1 * p.2) ^ 2) = fun p ↦ p.1 ^ 2 * p.2 ^ 2 by ext p; ring,
      integral_prod_pow_gaussianNull 2 2, integral_sq_stdGaussian1D, mul_one]
  have hmean : ∫ p : ℝ × ℝ, p.1 * p.2 ∂gaussianNullMeasure = 0 := by
    simpa [integral_id_stdGaussian1D] using integral_prod_pow_gaussianNull 1 1
  rw [hsq, hmean, div_pow]; ring

/-- Exact alternative variance of the centered Gaussian LLR kernel:
`\mathrm{Var}_{P_{XY}}(\mathcal{K}(A, B)) = \frac{\rho^2 (1 + \rho^2)}{(1 - \rho^2)^2}`. -/
theorem variance_centeredLLR_gaussian_P {ρ : ℝ} (hρ : |ρ| < 1) :
    variance (fun p : ℝ × ℝ ↦ centeredLLR (gaussianJointMeasure ρ) p.1 p.2)
        (gaussianJointMeasure ρ) =
      ρ ^ 2 * (1 + ρ ^ 2) / (1 - ρ ^ 2) ^ 2 := by
  let _ : IsProbabilityMeasure (gaussianJointMeasure ρ) :=
    isProbabilityMeasure_gaussianJointMeasure ρ
  set s : ℝ := Real.sqrt (1 - ρ ^ 2)
  have hsq_s : s ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (one_sub_sq_pos hρ).le
  rw [variance_congr (centeredLLR_gaussian_ae_eq_P hρ), variance_const_mul]
  have hmem : MemLp (fun p : ℝ × ℝ ↦ p.1 * p.2) 2 (gaussianJointMeasure ρ) := by
    rw [gaussianJointMeasure_def, memLp_map_measure_iff
      (by fun_prop : Continuous _).aestronglyMeasurable (measurable_gaussianMap ρ).aemeasurable]
    exact (memLp_quad_gaussianNull 0 ρ 0 s).ae_eq (Eventually.of_forall fun p ↦ by
      dsimp only [Function.comp_apply]; ring)
  rw [variance_eq_sub hmem]; simp only [Pi.pow_apply]
  have hmean : ∫ p : ℝ × ℝ, p.1 * p.2 ∂gaussianJointMeasure ρ = ρ := by
    rw [gaussianJointMeasure_def, integral_map (measurable_gaussianMap ρ).aemeasurable
      (by fun_prop : Continuous _).aestronglyMeasurable,
      show (fun p : ℝ × ℝ ↦ p.1 * (ρ * p.1 + s * p.2)) =
        fun p ↦ 0 + ρ * p.1 ^ 2 + 0 * p.2 ^ 2 + s * (p.1 * p.2) by ext p; ring,
      integral_quad_gaussianNull]; ring
  have hsec : ∫ p : ℝ × ℝ, (p.1 * p.2) ^ 2 ∂gaussianJointMeasure ρ = 1 + 2 * ρ ^ 2 := by
    rw [gaussianJointMeasure_def, integral_map (measurable_gaussianMap ρ).aemeasurable
      (by fun_prop : Continuous _).aestronglyMeasurable]
    have i40 := (integrable_prod_pow_gaussianNull 4 0).const_mul (ρ ^ 2)
    have i31 := (integrable_prod_pow_gaussianNull 3 1).const_mul (2 * ρ * s)
    have i43 : Integrable (fun p : ℝ × ℝ ↦
        ρ ^ 2 * (p.1 ^ 4 * p.2 ^ 0) + (2 * ρ * s) * (p.1 ^ 3 * p.2 ^ 1)) gaussianNullMeasure :=
      i40.add i31
    have i22 := (integrable_prod_pow_gaussianNull 2 2).const_mul (s ^ 2)
    rw [show (fun p : ℝ × ℝ ↦ (p.1 * (ρ * p.1 + s * p.2)) ^ 2) =
      fun p ↦ (ρ ^ 2 * (p.1 ^ 4 * p.2 ^ 0) + (2 * ρ * s) * (p.1 ^ 3 * p.2 ^ 1)) +
        s ^ 2 * (p.1 ^ 2 * p.2 ^ 2) by ext p; ring,
      integral_add i43 i22, integral_add i40 i31, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_prod_pow_gaussianNull 4 0,
      integral_prod_pow_gaussianNull 3 1, integral_prod_pow_gaussianNull 2 2]
    simp only [pow_zero, pow_one, integral_const, probReal_univ, smul_eq_mul, mul_one,
      integral_id_stdGaussian1D, integral_sq_stdGaussian1D, integral_pow_four_stdGaussian1D,
      mul_zero, add_zero]
    linarith [hsq_s]
  rw [hsec, hmean, div_pow]; ring

/-- **Example 3 (Sum test strong detection)**: when `1 ≤ n k` and `1 ≤ d k` eventually,
`|ρ k| < 1`, `ρ k ≠ 0` eventually, and `d k * ρ k ^ 2 → ∞` (`d ρ^2 = ω(1)`), `sumTest` achieves
vanishing worst-case risk and strong detection (`main.tex` line 464). -/
theorem gaussian_sum_strong_detection {n d : ℕ → ℕ} {ρ : ℕ → ℝ}
    (hn : ∀ᶠ k in atTop, 1 ≤ n k) (hd : ∀ᶠ k in atTop, 1 ≤ d k)
    (hρ : ∀ k, |ρ k| < 1) (hρ0 : ∀ᶠ k in atTop, ρ k ≠ 0)
    (hcond : Tendsto (fun k ↦ (d k : ℝ) * ρ k ^ 2) atTop atTop) :
    Tendsto (fun k ↦ worstCaseRisk (n k) (d k) gaussianNullMeasure (gaussianJointMeasure (ρ k))
        (sumTest (n k) (d k) (gaussianJointMeasure (ρ k))
          ((1 / 2 : ℝ) * (d k : ℝ) * (n k : ℝ) *
            symmKLDiv (gaussianJointMeasure (ρ k)) gaussianNullMeasure))) atTop (𝓝 0) ∧
      IsStrongDetectionAdmissible n d (fun _ ↦ gaussianNullMeasure)
        (fun k ↦ gaussianJointMeasure (ρ k)) := by
  let _ : ∀ k, IsProbabilityMeasure (gaussianJointMeasure (ρ k)) :=
    fun k ↦ isProbabilityMeasure_gaussianJointMeasure (ρ k)
  have hQ : ∀ k, gaussianNullMeasure =
      ((gaussianJointMeasure (ρ k)).map Prod.fst).prod
        ((gaussianJointMeasure (ρ k)).map Prod.snd) := fun k ↦ by
    rw [gaussianJointMeasure_map_fst, gaussianJointMeasure_map_snd (hρ k),
      gaussianNullMeasure_def]
  have hkl : ∀ᶠ k in atTop, 0 < symmKLDiv (gaussianJointMeasure (ρ k)) gaussianNullMeasure := by
    filter_upwards [hρ0] with k hk0
    rw [symmKLDiv_gaussian (hρ k)]
    exact div_pos (sq_pos_of_ne_zero hk0) (one_sub_sq_pos (hρ k))
  have htend_var : Tendsto (fun k ↦
      variance (fun p : ℝ × ℝ ↦ centeredLLR (gaussianJointMeasure (ρ k)) p.1 p.2)
        (gaussianJointMeasure (ρ k)) / ((d k : ℝ) * (n k : ℝ) *
          symmKLDiv (gaussianJointMeasure (ρ k)) gaussianNullMeasure ^ 2) +
        variance (fun p : ℝ × ℝ ↦ centeredLLR (gaussianJointMeasure (ρ k)) p.1 p.2)
          gaussianNullMeasure / ((d k : ℝ) *
            symmKLDiv (gaussianJointMeasure (ρ k)) gaussianNullMeasure ^ 2)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop hcond : Tendsto (fun k ↦ (3 : ℝ) / ((d k : ℝ) * ρ k ^ 2)) _ _)
      (Eventually.of_forall fun _ ↦ add_nonneg
        (div_nonneg (variance_nonneg _ _) (by positivity))
        (div_nonneg (variance_nonneg _ _) (by positivity))) ?_
    filter_upwards [hn, hd, hρ0] with k hnk hdk hk0
    rw [variance_centeredLLR_gaussian_P (hρ k), variance_centeredLLR_gaussian_Q (hρ k),
      symmKLDiv_gaussian (hρ k)]
    have h1 : 0 < 1 - ρ k ^ 2 := one_sub_sq_pos (hρ k)
    have hsq_pos : 0 < ρ k ^ 2 := sq_pos_of_ne_zero hk0
    have hdk_pos : (0 : ℝ) < d k := Nat.cast_pos.mpr hdk
    have hnk_ge : (1 : ℝ) ≤ n k := by exact_mod_cast hnk
    have hnk_pos : (0 : ℝ) < n k := by linarith
    have ht1 : ρ k ^ 2 * (1 + ρ k ^ 2) / (1 - ρ k ^ 2) ^ 2 /
        ((d k : ℝ) * (n k : ℝ) * (ρ k ^ 2 / (1 - ρ k ^ 2)) ^ 2) =
        (1 + ρ k ^ 2) / ((d k : ℝ) * (n k : ℝ) * ρ k ^ 2) := by
      field_simp [h1.ne', hsq_pos.ne', hdk_pos.ne', hnk_pos.ne']
    have ht2 : ρ k ^ 2 / (1 - ρ k ^ 2) ^ 2 / ((d k : ℝ) * (ρ k ^ 2 / (1 - ρ k ^ 2)) ^ 2) =
        1 / ((d k : ℝ) * ρ k ^ 2) := by field_simp [h1.ne', hsq_pos.ne', hdk_pos.ne']
    rw [ht1, ht2]
    have hle1 : (1 + ρ k ^ 2) / ((d k : ℝ) * (n k : ℝ) * ρ k ^ 2) ≤ 2 / ((d k : ℝ) * ρ k ^ 2) :=
      (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans
        (div_le_div_of_nonneg_left (by norm_num) (mul_pos hdk_pos hsq_pos)
          (by nlinarith [mul_pos hdk_pos hsq_pos]))
    linarith [show 2 / ((d k : ℝ) * ρ k ^ 2) + 1 / ((d k : ℝ) * ρ k ^ 2) =
      3 / ((d k : ℝ) * ρ k ^ 2) by ring]
  have hlim := tendsto_worstCaseRisk_sumTest_zero hQ hn hd
    (Eventually.of_forall fun k ↦ gaussianJointMeasure_ac_null (hρ k))
    (Eventually.of_forall fun k ↦ gaussianNullMeasure_ac_joint (hρ k))
    (Eventually.of_forall fun k ↦ memLp_llr_gaussian_P (hρ k))
    (Eventually.of_forall fun k ↦ memLp_llr_gaussian_Q (hρ k)) hkl htend_var
  exact ⟨hlim, isStrongDetectionAdmissible_of_tendsto_worstCaseRisk
    (fun k ↦ measurable_sumTest _ _ _ _) hlim⟩

/-- **Example 3 (Count test strong detection for fixed `d`)**: for fixed `1 ≤ d`, `n → ∞`,
`|ρ k| < 1`, `ρ k ≠ 0` eventually, and `(n k : ℝ) ^ (4 / (d : ℝ)) * (1 - ρ k ^ 2) → 0`
(`ρ^2 = 1 - o(n^{-4/d})`, `main.tex` line 464), `countTest` at threshold `τ = 0` achieves
vanishing worst-case risk and strong detection. -/
theorem gaussian_count_strong_detection {d : ℕ} (hd : 1 ≤ d) {n : ℕ → ℕ} {ρ : ℕ → ℝ}
    (hn : Tendsto n atTop atTop) (hρ : ∀ k, |ρ k| < 1) (hρ0 : ∀ᶠ k in atTop, ρ k ≠ 0)
    (hcond : Tendsto (fun k ↦ (n k : ℝ) ^ (4 / (d : ℝ)) * (1 - ρ k ^ 2)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ worstCaseRisk (n k) d gaussianNullMeasure (gaussianJointMeasure (ρ k))
        (countTest (n k) d gaussianNullMeasure (gaussianJointMeasure (ρ k)) 0)) atTop (𝓝 0) ∧
      IsStrongDetectionAdmissible n (fun _ ↦ d) (fun _ ↦ gaussianNullMeasure)
        (fun k ↦ gaussianJointMeasure (ρ k)) := by
  let _ : ∀ k, IsProbabilityMeasure (gaussianJointMeasure (ρ k)) :=
    fun k ↦ isProbabilityMeasure_gaussianJointMeasure (ρ k)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd4_pos : (0 : ℝ) < (d : ℝ) / 4 := by positivity
  set C : ℝ := (3 / 4 : ℝ) ^ (-(d : ℝ) / 2)
  let eQ : ℕ → ℝ := fun k ↦
    (cramerRate (llr (gaussianJointMeasure (ρ k)) gaussianNullMeasure)
      gaussianNullMeasure 0).toReal
  have hexp_Q_le : ∀ k, Real.exp (-(d : ℝ) * eQ k) ≤ C * (1 - ρ k ^ 2) ^ ((d : ℝ) / 4) := by
    intro k
    have h1 : 0 < 1 - ρ k ^ 2 := one_sub_sq_pos (hρ k)
    have hlog34 : Real.log (3 / 4) ≤ Real.log (1 - ρ k ^ 2 / 4) :=
      Real.log_le_log (by norm_num) (by linarith)
    have hrate := cramerRate_gaussian_Q_zero_ge (hρ k)
    calc Real.exp (-(d : ℝ) * eQ k)
        ≤ Real.exp ((-(d : ℝ) / 2) * Real.log (3 / 4) + ((d : ℝ) / 4) * Real.log (1 - ρ k ^ 2)) :=
          Real.exp_le_exp.mpr (by nlinarith)
      _ = C * (1 - ρ k ^ 2) ^ ((d : ℝ) / 4) := by
          dsimp only [C]
          rw [Real.exp_add, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 4),
            Real.rpow_def_of_pos h1]
          congr 2 <;> ring
  have hpow_lim : Tendsto (fun k ↦ (n k : ℝ) * (1 - ρ k ^ 2) ^ ((d : ℝ) / 4)) atTop (𝓝 0) := by
    have hrpow : Tendsto (fun k ↦ ((n k : ℝ) ^ (4 / (d : ℝ)) * (1 - ρ k ^ 2)) ^ ((d : ℝ) / 4))
        atTop (𝓝 0) := by
      rw [← Real.zero_rpow hd4_pos.ne']
      exact (Real.continuous_rpow_const hd4_pos.le).continuousAt.tendsto.comp hcond
    refine hrpow.congr' ?_
    filter_upwards [hn.eventually (eventually_ge_atTop 1)] with k hnk
    have hnk_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr hnk
    rw [Real.mul_rpow (Real.rpow_nonneg hnk_pos.le _) (one_sub_sq_pos (hρ k)).le,
      ← Real.rpow_mul hnk_pos.le, show 4 / (d : ℝ) * ((d : ℝ) / 4) = 1 by field_simp [hd_pos.ne'],
      Real.rpow_one]
  have hnum_lim : Tendsto (fun k ↦ (n k : ℝ) * Real.exp (-(d : ℝ) * eQ k)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hpow_lim.const_mul C)
      (Eventually.of_forall fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
      (Eventually.of_forall fun k ↦ by
        have := mul_le_mul_of_nonneg_left (hexp_Q_le k) (Nat.cast_nonneg (α := ℝ) (n k))
        linarith)
  have hexp_lim : Tendsto (fun k ↦ Real.exp (-(d : ℝ) * eQ k)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnum_lim
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) ?_
    filter_upwards [hn.eventually (eventually_ge_atTop 1)] with k hnk
    have h1 : (1 : ℝ) ≤ n k := by exact_mod_cast hnk
    nlinarith [Real.exp_pos (-(d : ℝ) * eQ k)]
  have hden_lim : Tendsto (fun k ↦ 1 - Real.exp (-(d : ℝ) * eQ k)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp_lim
  have hterm1 : Tendsto (fun k ↦ 2 * ((n k : ℝ) * Real.exp (-(d : ℝ) * eQ k)) /
      (1 - Real.exp (-(d : ℝ) * eQ k))) atTop (𝓝 0) := by
    have h2num : Tendsto (fun k ↦ 2 * ((n k : ℝ) * Real.exp (-(d : ℝ) * eQ k))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hnum_lim.const_mul 2
    simpa only [Pi.div_def, zero_div] using Tendsto.div h2num hden_lim one_ne_zero
  have hterm2 : Tendsto (fun k ↦ 4 / ((n k : ℝ) * (1 - Real.exp (-(d : ℝ) * eQ k))))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.comp hn).atTop_mul_pos zero_lt_one hden_lim)
  have hlim : Tendsto (fun k ↦ worstCaseRisk (n k) d gaussianNullMeasure
      (gaussianJointMeasure (ρ k))
      (countTest (n k) d gaussianNullMeasure (gaussianJointMeasure (ρ k)) 0)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hterm1.add hterm2)
      (Eventually.of_forall fun _ ↦ worstCaseRisk_nonneg _ _ _ _ _) ?_
    filter_upwards [hn.eventually (eventually_ge_atTop 1), hρ0,
      hden_lim.eventually (eventually_gt_nhds zero_lt_one)] with k hnk hk0 hden_pos
    have h0_mem : (0 : ℝ) ∈ Icc
        (-(InformationTheory.klDiv gaussianNullMeasure (gaussianJointMeasure (ρ k))).toReal)
        (InformationTheory.klDiv (gaussianJointMeasure (ρ k)) gaussianNullMeasure).toReal :=
      Ioo_subset_Icc_self ⟨neg_lt_zero.mpr (klDiv_gaussian_Q_P_pos (hρ k) hk0),
        klDiv_gaussian_P_Q_pos (hρ k) hk0⟩
    have hwc := worstCaseRisk_countTest_le hnk hd (μX := stdGaussian1D) (μY := stdGaussian1D)
      (P := gaussianJointMeasure (ρ k)) (gaussianJointMeasure_ac_null (hρ k))
      (gaussianNullMeasure_ac_joint (hρ k)) (integrable_llr_gaussian_P (hρ k))
      (integrable_llr_gaussian_Q (hρ k)) h0_mem
      (by rw [cramerRate_gaussian_P_zero_eq_Q (hρ k)]; exact hden_pos)
    rw [cramerRate_gaussian_P_zero_eq_Q (hρ k)] at hwc
    simpa only [mul_assoc, neg_mul] using hwc
  exact ⟨hlim, isStrongDetectionAdmissible_of_tendsto_worstCaseRisk
    (fun k ↦ measurable_countTest _ _ _ _ _) hlim⟩

end ExampleThree

end Papers.arxiv_2311_05874
