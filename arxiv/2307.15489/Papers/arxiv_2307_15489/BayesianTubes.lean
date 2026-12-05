module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fabian Parzer, Clemens Kirisits, and Otmar Scherzer, "Uncertainty Quantification for Scale-Space
Blob Detection", arXiv:2307.15489 (arXiv:2307.15489v1, 2023-07-28 preprint),
https://arxiv.org/abs/2307.15489. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Statistics.Bayesian.HilbertInverse
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Bayesian Scale-Space Pushforward, Linear-Gaussian Deconvolution, and Empirical MCMC Tubes

Formalization of the Bayesian uncertainty quantification and empirical tube-estimation components
of Fabian Parzer, Clemens Kirisits, and Otmar Scherzer, "Uncertainty Quantification for Scale-Space
Blob Detection" (`arXiv:2307.15489v1`, 2023-07-28 preprint):

1. **Posterior scale-space pushforward and credibility**: `posteriorScaleSpaceKernel` pushes a
   posterior kernel `postF : Kernel Y ℐ` forward along `Φ : ℐ → 𝒮`, connecting directly with
   `ProbabilityTheory.condDistrib_eq_gibbsPosteriorKernel` and the credibility condition
   `IsCredibleTube μ T α`.
2. **Bayesian linear-Gaussian deconvolution**: for prior $\mathcal{N}(0, S_0)$ ($S_0 \succ 0$),
   forward matrix $G$, and noise $\gamma^2 I$ ($\gamma > 0$), `gibbsPosterior` equals Lebesgue
   measure weighted by $Z^{-1}\exp(-\frac{1}{2\gamma^2}\|Gf-y\|^2 - \frac{1}{2}\|S_0^{-1/2}f\|^2)$
   and coincides with $\mathcal{N}(\mu_{\mathrm{post}}, \Sigma_{\mathrm{post}})$ where
   $\Sigma_{\mathrm{post}} = (S_0^{-1} + \gamma^{-2} G^\top G)^{-1}$ and
   $\mu_{\mathrm{post}} = \gamma^{-2} \Sigma_{\mathrm{post}} G^\top y$.
3. **Empirical MCMC tubes**: empirical probabilities `empiricalProb` (and permutation invariance),
   posterior-density sample sorting `posteriorSamplePerm`, discrete box tubes `boxTube` and volumes
   `tubeVolume`, ordered sample-spanned tubes `mcmcSpanTube` (monotonicity, inclusion-minimality,
   minimal volume, ceiling-index credibility), bisection search `mcmcBisectionSearch`, and the
   end-to-end unsorted-sample tube estimator `mcmcCredibleTubeFromSamples`.

## Main declarations

* `Papers.«arxiv-2307.15489».posteriorScaleSpaceKernel` (`_def`, `_eval`, `_apply`),
  `Papers.«arxiv-2307.15489».condDistrib_map_eq_gibbsPosteriorKernel_map`,
  `Papers.«arxiv-2307.15489».condDistrib_map_apply_eq_gibbsPosterior`,
  `Papers.«arxiv-2307.15489».condDistrib_comp_eq_posteriorScaleSpaceKernel`: pushforward posterior
  kernel and regular conditional distribution identification.
* `Papers.«arxiv-2307.15489».IsCredibleTube` (`_def`, `_iff`, `_map_iff`,
  `_posteriorScaleSpaceKernel_iff`, `Papers.«arxiv-2307.15489».isCredibleTube_condDistrib_map_iff`):
  Bayesian credibility condition.
* `Papers.«arxiv-2307.15489».isOpenPosMeasure_multivariateGaussian`,
  `Papers.«arxiv-2307.15489».norm_sq_inv_cfcSqrt_toEuclideanLin`,
  `Papers.«arxiv-2307.15489».deconvPostPrec`, `Papers.«arxiv-2307.15489».deconvPostCov`,
  `Papers.«arxiv-2307.15489».deconvPostMean`, `Papers.«arxiv-2307.15489».posDef_deconvPostPrec`,
  `Papers.«arxiv-2307.15489».posDef_deconvPostCov`,
  `Papers.«arxiv-2307.15489».gibbsPartition_deconvolution_pos`,
  `Papers.«arxiv-2307.15489».gibbsPosterior_deconvolution_eq_withDensity`,
  `Papers.«arxiv-2307.15489».gibbsPosterior_deconvolution_eq_multivariateGaussian`,
  `Papers.«arxiv-2307.15489».condDistrib_deconvolution_eq_multivariateGaussian`,
  `Papers.«arxiv-2307.15489».map_linear_gibbsPosterior_deconvolution`: linear-Gaussian
  deconvolution density and conjugate multivariate Gaussian identification.
* `Papers.«arxiv-2307.15489».empiricalCount` (`_comp_equiv`),
  `Papers.«arxiv-2307.15489».empiricalProb` (`_comp_equiv`),
  `Papers.«arxiv-2307.15489».empiricalProb_eq_sum_indicator`,
  `Papers.«arxiv-2307.15489».empiricalPushforward_eq_card_div`,
  `Papers.«arxiv-2307.15489».one_sub_le_empiricalPushforward_iff`: empirical MCMC probabilities,
  sample-count equivalences, and permutation invariance.
* `Papers.«arxiv-2307.15489».posteriorSamplePerm`,
  `Papers.«arxiv-2307.15489».antitone_posteriorSamplePerm`: descending posterior-density sample
  permutation.
* `Papers.«arxiv-2307.15489».boxTube`, `Papers.«arxiv-2307.15489».tubeVolume`,
  `Papers.«arxiv-2307.15489».volume_boxTube_eq_ofReal_tubeVolume`,
  `Papers.«arxiv-2307.15489».mcmcTubeLower`, `Papers.«arxiv-2307.15489».mcmcTubeUpper`,
  `Papers.«arxiv-2307.15489».mcmcSpanTube` (`_mono`, `_subset_of_forall_mem`),
  `Papers.«arxiv-2307.15489».tubeVolume_mcmcSpanTube_le`,
  `Papers.«arxiv-2307.15489».min_le_card_mcmcSpanTube`,
  `Papers.«arxiv-2307.15489».one_sub_mul_le_card_mcmcSpanTube_ceil`,
  `Papers.«arxiv-2307.15489».one_sub_le_empiricalProb_mcmcSpanTube_ceil`,
  `Papers.«arxiv-2307.15489».mcmcBisectionSearch` (`_mem_Icc`, `le_card_mcmcBisectionSearch`,
  `_minimal_of_pow_lt`, `tubeVolume_mcmcBisectionSearch_le`),
  `Papers.«arxiv-2307.15489».mcmcCredibleTubeFromSamples` (`_def`, `_spec`): minimal-volume
  sample-spanned tubes, bisection search, and end-to-end unsorted-sample credible tube estimation.

## Source correspondence

From `ParKirSch23_preprint.tex` (`arXiv:2307.15489v1`, 2023-07-28 preprint):
* `\label{eq:tube}`, `\label{eq:discrete_tube}`: `Papers.«arxiv-2307.15489».boxTube`.
* `\label{subsec:scale_space_uq}`, `\label{eq:pushforward_continuous}`, `\label{eq:pushforward}`:
  `Papers.«arxiv-2307.15489».posteriorScaleSpaceKernel`,
  `Papers.«arxiv-2307.15489».posteriorScaleSpaceKernel_apply`,
  `Papers.«arxiv-2307.15489».condDistrib_map_eq_gibbsPosteriorKernel_map`,
  `Papers.«arxiv-2307.15489».condDistrib_map_apply_eq_gibbsPosterior`,
  `Papers.«arxiv-2307.15489».condDistrib_comp_eq_posteriorScaleSpaceKernel`.
* `\label{eq:credibility_condition}`, `\label{eq:bayesian_credibility_condition}`:
  `Papers.«arxiv-2307.15489».IsCredibleTube`,
  `Papers.«arxiv-2307.15489».isCredibleTube_posteriorScaleSpaceKernel_iff`.
* `\label{subsec:deconvolution}`, `\label{eq:deconvolution_prior}`,
  `\label{eq:deconvolution_likelihood}`:
  `Papers.«arxiv-2307.15489».gibbsPosterior_deconvolution_eq_withDensity`,
  `Papers.«arxiv-2307.15489».gibbsPosterior_deconvolution_eq_multivariateGaussian`,
  `Papers.«arxiv-2307.15489».condDistrib_deconvolution_eq_multivariateGaussian`.
* `\label{app:tubes_from_mcmc}`, `\label{eq:mcmc_approx}`, `\label{eq:approximate_credibility}`:
  `Papers.«arxiv-2307.15489».empiricalProb`,
  `Papers.«arxiv-2307.15489».empiricalProb_eq_sum_indicator`,
  `Papers.«arxiv-2307.15489».empiricalPushforward_eq_card_div`,
  `Papers.«arxiv-2307.15489».one_sub_le_empiricalPushforward_iff`,
  `Papers.«arxiv-2307.15489».empiricalCount_comp_equiv`,
  `Papers.«arxiv-2307.15489».empiricalProb_comp_equiv`.
* `\label{eq:ordered_samples}`: `Papers.«arxiv-2307.15489».posteriorSamplePerm`,
  `Papers.«arxiv-2307.15489».antitone_posteriorSamplePerm`.
* `\label{eq:llowslupps}`: `Papers.«arxiv-2307.15489».mcmcTubeLower`,
  `Papers.«arxiv-2307.15489».mcmcTubeUpper`, `Papers.«arxiv-2307.15489».mcmcSpanTube`,
  `Papers.«arxiv-2307.15489».mcmcSpanTube_mono`,
  `Papers.«arxiv-2307.15489».mcmcSpanTube_subset_of_forall_mem`,
  `Papers.«arxiv-2307.15489».tubeVolume_mcmcSpanTube_le`,
  `Papers.«arxiv-2307.15489».one_sub_le_empiricalProb_mcmcSpanTube_ceil`.
* `\label{alg:credible_tubes}`: `Papers.«arxiv-2307.15489».mcmcBisectionSearch`,
  `Papers.«arxiv-2307.15489».mcmcBisectionSearch_mem_Icc`,
  `Papers.«arxiv-2307.15489».le_card_mcmcBisectionSearch`,
  `Papers.«arxiv-2307.15489».mcmcBisectionSearch_minimal_of_pow_lt`,
  `Papers.«arxiv-2307.15489».tubeVolume_mcmcBisectionSearch_le`,
  `Papers.«arxiv-2307.15489».mcmcCredibleTubeFromSamples`,
  `Papers.«arxiv-2307.15489».mcmcCredibleTubeFromSamples_def`,
  `Papers.«arxiv-2307.15489».mcmcCredibleTubeFromSamples_spec`.
-/

@[expose] public section

namespace Papers.arxiv_2307_15489

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

/-! ### 1. Posterior Scale-Space Pushforward and Credibility Condition -/

section ScaleSpacePushforward

variable {Y ℐ 𝒮 : Type*} [MeasurableSpace Y] [MeasurableSpace ℐ] [MeasurableSpace 𝒮]

/-- Pushforward of a posterior Markov kernel `postF : Kernel Y ℐ` along a measurable
scale-space representation map `Φ : ℐ → 𝒮`. -/
noncomputable def posteriorScaleSpaceKernel (postF : Kernel Y ℐ) (Φ : ℐ → 𝒮)
    (hΦ : Measurable Φ) : Kernel Y 𝒮 :=
  Kernel.mapOfMeasurable postF Φ hΦ

/-- Identification of `Papers.«arxiv-2307.15489».posteriorScaleSpaceKernel` with
`ProbabilityTheory.Kernel.map`. -/
theorem posteriorScaleSpaceKernel_def (postF : Kernel Y ℐ) (Φ : ℐ → 𝒮) (hΦ : Measurable Φ) :
    posteriorScaleSpaceKernel postF Φ hΦ = postF.map Φ :=
  Kernel.mapOfMeasurable_eq_map postF hΦ

/-- Measure-valued evaluation of `Papers.«arxiv-2307.15489».posteriorScaleSpaceKernel` at an
observation `y`. -/
theorem posteriorScaleSpaceKernel_eval (postF : Kernel Y ℐ) (Φ : ℐ → 𝒮) (hΦ : Measurable Φ)
    (y : Y) :
    posteriorScaleSpaceKernel postF Φ hΦ y = (postF y).map Φ := rfl

/-- Set-valued pushforward formula for `Papers.«arxiv-2307.15489».posteriorScaleSpaceKernel`,
matching
$\mathbb{P}_{U|Y}(A \mid y) = \mathbb{P}_{F|Y}(\Phi^{-1}(A) \mid y)$. -/
@[simp, grind =]
theorem posteriorScaleSpaceKernel_apply (postF : Kernel Y ℐ) (Φ : ℐ → 𝒮) (hΦ : Measurable Φ)
    (y : Y) {A : Set 𝒮} (hA : MeasurableSet A) :
    (posteriorScaleSpaceKernel postF Φ hΦ y) A = postF y (Φ ⁻¹' A) := by
  rw [posteriorScaleSpaceKernel_eval, Measure.map_apply hΦ hA]

/-- `Papers.«arxiv-2307.15489».posteriorScaleSpaceKernel` preserves the Markov-kernel property. -/
instance instIsMarkovKernelPosteriorScaleSpaceKernel (postF : Kernel Y ℐ)
    [IsMarkovKernel postF] (Φ : ℐ → 𝒮) (hΦ : Measurable Φ) :
    IsMarkovKernel (posteriorScaleSpaceKernel postF Φ hΦ) := by
  rw [posteriorScaleSpaceKernel_def]
  exact Kernel.IsMarkovKernel.map postF hΦ

/-- Bayesian credibility condition: a region `T` is `(1 - α)`-credible under a measure `μ` if
`1 - α ≤ μ.real T`. -/
def IsCredibleTube (μ : Measure 𝒮) (T : Set 𝒮) (α : ℝ) : Prop :=
  1 - α ≤ μ.real T

/-- Unfolding equation for `Papers.«arxiv-2307.15489».IsCredibleTube`. -/
theorem isCredibleTube_def (μ : Measure 𝒮) (T : Set 𝒮) (α : ℝ) :
    IsCredibleTube μ T α = (1 - α ≤ μ.real T) := rfl

/-- Equivalence characterization of `Papers.«arxiv-2307.15489».IsCredibleTube`. -/
@[simp, grind =]
theorem isCredibleTube_iff (μ : Measure 𝒮) (T : Set 𝒮) (α : ℝ) :
    IsCredibleTube μ T α ↔ 1 - α ≤ μ.real T := Iff.rfl

/-- Credibility under a pushforward measure `μ.map Φ` reduces to credibility of `Φ ⁻¹' T` under
`μ`. -/
theorem isCredibleTube_map_iff (μ : Measure ℐ) {Φ : ℐ → 𝒮} (hΦ : Measurable Φ)
    {T : Set 𝒮} (hT : MeasurableSet T) (α : ℝ) :
    IsCredibleTube (μ.map Φ) T α ↔ 1 - α ≤ μ.real (Φ ⁻¹' T) := by
  rw [isCredibleTube_iff, map_measureReal_apply hΦ hT]

/-- Credibility under `Papers.«arxiv-2307.15489».posteriorScaleSpaceKernel postF Φ hΦ y` in terms
of `postF y` on
`Φ ⁻¹' T`. -/
theorem isCredibleTube_posteriorScaleSpaceKernel_iff (postF : Kernel Y ℐ) (Φ : ℐ → 𝒮)
    (hΦ : Measurable Φ) (y : Y) {T : Set 𝒮} (hT : MeasurableSet T) (α : ℝ) :
    IsCredibleTube (posteriorScaleSpaceKernel postF Φ hΦ y) T α ↔
      1 - α ≤ (postF y).real (Φ ⁻¹' T) := by
  rw [posteriorScaleSpaceKernel_eval, isCredibleTube_map_iff _ hΦ hT]

end ScaleSpacePushforward

section CondDistribPushforward

variable {E κ 𝒮 : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [StandardBorelSpace E] [Fintype κ] [DecidableEq κ] [MeasurableSpace 𝒮]

/-- Pushforward of the regular conditional distribution `condDistrib F Y P` along a measurable
scale-space map `Φ : E → 𝒮` agrees `P.map Y`-almost surely with
`(gibbsPosteriorKernel π₀ hγ.ne' G).map Φ` (equivalently
`posteriorScaleSpaceKernel (gibbsPosteriorKernel π₀ hγ.ne' G) Φ hΦ`) for an additive Gaussian
inverse problem `Y = G ∘ F + W`. -/
theorem condDistrib_map_eq_gibbsPosteriorKernel_map
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {π₀ : Measure E} [IsProbabilityMeasure π₀] [π₀.IsOpenPosMeasure]
    {γ : ℝ} (hγ : 0 < γ) {G : E → EuclideanSpace ℝ κ} (hG : Continuous G)
    {F : Ω → E} {W : Ω → EuclideanSpace ℝ κ}
    (hF_meas : Measurable F) (hW_meas : Measurable W) (hF_law : P.map F = π₀)
    (hW_law : P.map W = multivariateGaussian 0 (γ ^ 2 • (1 : Matrix κ κ ℝ)))
    (hindep : IndepFun F W P) {Φ : E → 𝒮} (hΦ : Measurable Φ) :
    (condDistrib F (fun ω ↦ G (F ω) + W ω) P).map Φ =ᵐ[P.map (fun ω ↦ G (F ω) + W ω)]
      (gibbsPosteriorKernel π₀ hγ.ne' hG).map Φ := by
  have hcond := condDistrib_eq_gibbsPosteriorKernel hγ hG hF_meas hW_meas hF_law hW_law hindep
  filter_upwards [hcond] with y hy
  rw [Kernel.map_apply _ hΦ, Kernel.map_apply _ hΦ, hy]

/-- Almost-sure evaluation of `(condDistrib F Y P).map Φ` on measurable sets `A : Set 𝒮` via the
Gibbs posterior on `Φ ⁻¹' A`. -/
theorem condDistrib_map_apply_eq_gibbsPosterior
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {π₀ : Measure E} [IsProbabilityMeasure π₀] [π₀.IsOpenPosMeasure]
    {γ : ℝ} (hγ : 0 < γ) {G : E → EuclideanSpace ℝ κ} (hG : Continuous G)
    {F : Ω → E} {W : Ω → EuclideanSpace ℝ κ}
    (hF_meas : Measurable F) (hW_meas : Measurable W) (hF_law : P.map F = π₀)
    (hW_law : P.map W = multivariateGaussian 0 (γ ^ 2 • (1 : Matrix κ κ ℝ)))
    (hindep : IndepFun F W P) {Φ : E → 𝒮} (hΦ : Measurable Φ) :
    ∀ᵐ y ∂(P.map (fun ω ↦ G (F ω) + W ω)), ∀ {A : Set 𝒮}, MeasurableSet A →
      ((condDistrib F (fun ω ↦ G (F ω) + W ω) P).map Φ) y A =
        gibbsPosterior π₀ (gaussianMisfitPotential γ G y) (Φ ⁻¹' A) := by
  filter_upwards [condDistrib_map_eq_gibbsPosteriorKernel_map hγ hG hF_meas hW_meas hF_law hW_law
    hindep hΦ] with y hy A hA
  rw [hy, Kernel.map_apply' _ hΦ _ hA, gibbsPosteriorKernel_apply]

/-- Credibility equivalence for the pushforward posterior `(condDistrib F Y P).map Φ` at
`P.map Y`-almost every observation `y`. -/
theorem isCredibleTube_condDistrib_map_iff
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {π₀ : Measure E} [IsProbabilityMeasure π₀] [π₀.IsOpenPosMeasure]
    {γ : ℝ} (hγ : 0 < γ) {G : E → EuclideanSpace ℝ κ} (hG : Continuous G)
    {F : Ω → E} {W : Ω → EuclideanSpace ℝ κ}
    (hF_meas : Measurable F) (hW_meas : Measurable W) (hF_law : P.map F = π₀)
    (hW_law : P.map W = multivariateGaussian 0 (γ ^ 2 • (1 : Matrix κ κ ℝ)))
    (hindep : IndepFun F W P) {Φ : E → 𝒮} (hΦ : Measurable Φ) (α : ℝ) :
    ∀ᵐ y ∂(P.map (fun ω ↦ G (F ω) + W ω)), ∀ {T : Set 𝒮}, MeasurableSet T →
      (IsCredibleTube (((condDistrib F (fun ω ↦ G (F ω) + W ω) P).map Φ) y) T α ↔
        1 - α ≤ (gibbsPosterior π₀ (gaussianMisfitPotential γ G y)).real (Φ ⁻¹' T)) := by
  filter_upwards [condDistrib_map_eq_gibbsPosteriorKernel_map hγ hG hF_meas hW_meas hF_law hW_law
    hindep hΦ] with y hy T hT
  rw [hy, ← posteriorScaleSpaceKernel_def (gibbsPosteriorKernel π₀ hγ.ne' hG) Φ hΦ,
    isCredibleTube_posteriorScaleSpaceKernel_iff, gibbsPosteriorKernel_apply]
  exact hT

/-- When the scale-space carrier `𝒮` is a nonempty standard Borel space, the regular conditional
distribution of `U = Φ ∘ F` given `Y = G ∘ F + W` agrees `P.map Y`-almost surely with
`posteriorScaleSpaceKernel (gibbsPosteriorKernel π₀ hγ.ne' hG) Φ hΦ`. -/
theorem condDistrib_comp_eq_posteriorScaleSpaceKernel [StandardBorelSpace 𝒮] [Nonempty 𝒮]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {π₀ : Measure E} [IsProbabilityMeasure π₀] [π₀.IsOpenPosMeasure]
    {γ : ℝ} (hγ : 0 < γ) {G : E → EuclideanSpace ℝ κ} (hG : Continuous G)
    {F : Ω → E} {W : Ω → EuclideanSpace ℝ κ}
    (hF_meas : Measurable F) (hW_meas : Measurable W) (hF_law : P.map F = π₀)
    (hW_law : P.map W = multivariateGaussian 0 (γ ^ 2 • (1 : Matrix κ κ ℝ)))
    (hindep : IndepFun F W P) {Φ : E → 𝒮} (hΦ : Measurable Φ) :
    condDistrib (Φ ∘ F) (fun ω ↦ G (F ω) + W ω) P =ᵐ[P.map (fun ω ↦ G (F ω) + W ω)]
      posteriorScaleSpaceKernel (gibbsPosteriorKernel π₀ hγ.ne' hG) Φ hΦ := by
  have hY_meas : Measurable (fun ω ↦ G (F ω) + W ω) := (hG.measurable.comp hF_meas).add hW_meas
  have hcomp := ProbabilityTheory.condDistrib_comp (μ := P) hY_meas.aemeasurable
    hF_meas.aemeasurable hΦ
  have hmap := condDistrib_map_eq_gibbsPosteriorKernel_map hγ hG hF_meas hW_meas hF_law hW_law
    hindep hΦ
  rw [posteriorScaleSpaceKernel_def]
  exact hcomp.trans hmap

end CondDistribPushforward

/-! ### 2. Bayesian Linear-Gaussian Deconvolution -/

section LinearGaussianDeconvolution

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A nondegenerate multivariate Gaussian measure on `EuclideanSpace ℝ ι` is positive on all
nonempty open sets. -/
theorem isOpenPosMeasure_multivariateGaussian (m : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ}
    (hS₀ : S₀.PosDef) : (multivariateGaussian m S₀).IsOpenPosMeasure := by
  have hac : (volume : Measure (EuclideanSpace ℝ ι)) ≪ multivariateGaussian m S₀ := by
    rw [multivariateGaussian_eq_withDensity hS₀ m, multivariateGaussianPDF_def]
    exact absolutelyContinuous_withDensity_ofReal
      (measurable_multivariateGaussianPDFReal m S₀).aemeasurable
      (.of_forall (multivariateGaussianPDFReal_pos hS₀.det_pos m))
  exact hac.isOpenPosMeasure

/-- Equivalence between the squared norm of `(CFC.sqrt S₀)⁻¹ f` and the precision quadratic form
`⟪f, S₀⁻¹ f⟫_ℝ` for positive-definite `S₀`. -/
theorem norm_sq_inv_cfcSqrt_toEuclideanLin {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef)
    (f : EuclideanSpace ℝ ι) :
    ‖(CFC.sqrt S₀)⁻¹.toEuclideanLin f‖ ^ 2 = ⟪f, S₀⁻¹.toEuclideanLin f⟫_ℝ := by
  have hR : (CFC.sqrt S₀).PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S₀)
  have hRR : CFC.sqrt S₀ * CFC.sqrt S₀ = S₀ := CFC.sqrt_mul_sqrt_self S₀ hS₀.posSemidef.nonneg
  have hconj : ((CFC.sqrt S₀)⁻¹)ᴴ * 1 * (CFC.sqrt S₀)⁻¹ = S₀⁻¹ := by
    rw [Matrix.mul_one, hR.isHermitian.inv.eq, ← Matrix.mul_inv_rev, hRR]
  rw [← real_inner_self_eq_norm_sq, ← hconj,
    ← Matrix.inner_toEuclideanLin_toEuclideanLin (CFC.sqrt S₀)⁻¹ 1 f]
  simp only [Matrix.toLpLin_one, LinearMap.id_apply]

section WithObsDim

variable {κ : Type*} [Fintype κ]

/-- Posterior precision matrix $\Sigma_{\mathrm{post}}^{-1} = S_0^{-1} + \gamma^{-2} G^\top G$
for linear-Gaussian deconvolution with prior covariance `S₀`, forward matrix `G`, and noise level
`γ`. -/
noncomputable def deconvPostPrec (S₀ : Matrix ι ι ℝ) (G : Matrix κ ι ℝ) (γ : ℝ) : Matrix ι ι ℝ :=
  S₀⁻¹ + (γ ^ 2)⁻¹ • (Gᵀ * G)

/-- Unfolding equation for `Papers.«arxiv-2307.15489».deconvPostPrec`. -/
theorem deconvPostPrec_def (S₀ : Matrix ι ι ℝ) (G : Matrix κ ι ℝ) (γ : ℝ) :
    deconvPostPrec S₀ G γ = S₀⁻¹ + (γ ^ 2)⁻¹ • (Gᵀ * G) := rfl

/-- Posterior covariance matrix $\Sigma_{\mathrm{post}} = (S_0^{-1} + \gamma^{-2}
G^\top G)^{-1}$ for linear-Gaussian deconvolution. -/
noncomputable def deconvPostCov (S₀ : Matrix ι ι ℝ) (G : Matrix κ ι ℝ) (γ : ℝ) : Matrix ι ι ℝ :=
  (deconvPostPrec S₀ G γ)⁻¹

/-- Unfolding equation for `Papers.«arxiv-2307.15489».deconvPostCov`. -/
theorem deconvPostCov_def (S₀ : Matrix ι ι ℝ) (G : Matrix κ ι ℝ) (γ : ℝ) :
    deconvPostCov S₀ G γ = (deconvPostPrec S₀ G γ)⁻¹ := rfl

/-- Posterior mean $\mu_{\mathrm{post}} = \Sigma_{\mathrm{post}} (\gamma^{-2} G^\top y)$ for
linear-Gaussian deconvolution. -/
noncomputable def deconvPostMean [DecidableEq κ] (S₀ : Matrix ι ι ℝ) (G : Matrix κ ι ℝ) (γ : ℝ)
    (y : EuclideanSpace ℝ κ) : EuclideanSpace ℝ ι :=
  (deconvPostCov S₀ G γ).toEuclideanLin ((γ ^ 2)⁻¹ • Gᵀ.toEuclideanLin y)

/-- Unfolding equation for `Papers.«arxiv-2307.15489».deconvPostMean`. -/
theorem deconvPostMean_def [DecidableEq κ] (S₀ : Matrix ι ι ℝ) (G : Matrix κ ι ℝ) (γ : ℝ)
    (y : EuclideanSpace ℝ κ) :
    deconvPostMean S₀ G γ y =
      (deconvPostCov S₀ G γ).toEuclideanLin ((γ ^ 2)⁻¹ • Gᵀ.toEuclideanLin y) := rfl

/-- The deconvolution posterior precision matrix `deconvPostPrec S₀ G γ` is positive definite
whenever `S₀` is positive definite. -/
theorem posDef_deconvPostPrec {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (G : Matrix κ ι ℝ) (γ : ℝ) :
    (deconvPostPrec S₀ G γ).PosDef := by
  rw [deconvPostPrec_def, add_comm]
  have hgram : (Gᵀ * G).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self G
  exact hS₀.inv.posSemidef_add (hgram.smul (inv_nonneg.mpr (sq_nonneg γ)))

/-- The deconvolution posterior covariance matrix `deconvPostCov S₀ G γ` is positive definite
whenever `S₀` is positive definite. -/
theorem posDef_deconvPostCov {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (G : Matrix κ ι ℝ) (γ : ℝ) :
    (deconvPostCov S₀ G γ).PosDef := by
  rw [deconvPostCov_def]
  exact (posDef_deconvPostPrec hS₀ G γ).inv

/-- Strict positivity of the Gibbs partition function for linear-Gaussian deconvolution with a
nondegenerate Gaussian prior and positive noise level. -/
theorem gibbsPartition_deconvolution_pos {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (G : Matrix κ ι ℝ)
    {γ : ℝ} (hγ : 0 < γ) (y : EuclideanSpace ℝ κ) :
    0 < gibbsPartition (multivariateGaussian 0 S₀)
      (gaussianMisfitPotential γ G.toEuclideanLin y) := by
  have hop : (multivariateGaussian 0 S₀).IsOpenPosMeasure :=
    isOpenPosMeasure_multivariateGaussian 0 hS₀
  exact gibbsPartition_gaussianMisfitPotential_pos (π₀ := multivariateGaussian 0 S₀) hγ.ne'
    G.toEuclideanLin.toContinuousLinearMap.continuous y

/-- Exact Bayes posterior density formula for linear-Gaussian deconvolution:
`gibbsPosterior (multivariateGaussian 0 S₀) (gaussianMisfitPotential γ G.toEuclideanLin y)` equals
Lebesgue measure weighted by
$Z^{-1} \exp(-\frac{1}{2\gamma^2} \|Gf - y\|^2 - \frac{1}{2} \|S_0^{-1/2} f\|^2)$
for an explicit positive normalizing constant `Z > 0`. -/
theorem gibbsPosterior_deconvolution_eq_withDensity {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef)
    (G : Matrix κ ι ℝ) {γ : ℝ} (hγ : 0 < γ) (y : EuclideanSpace ℝ κ) :
    ∃ Z > 0,
      gibbsPosterior (multivariateGaussian 0 S₀) (gaussianMisfitPotential γ G.toEuclideanLin y) =
        volume.withDensity (fun f ↦
          ENNReal.ofReal (Z⁻¹ * Real.exp
            (-(1 / (2 * γ ^ 2)) * ‖G.toEuclideanLin f - y‖ ^ 2 -
              (1 / 2 : ℝ) * ‖(CFC.sqrt S₀)⁻¹.toEuclideanLin f‖ ^ 2))) := by
  let π₀ : Measure (EuclideanSpace ℝ ι) := multivariateGaussian 0 S₀
  let Φ : EuclideanSpace ℝ ι → ℝ := gaussianMisfitPotential γ G.toEuclideanLin y
  let Z₀ : ℝ := gibbsPartition π₀ Φ
  let c₀ : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S₀.det ^ (-(1 : ℝ) / 2)
  have hZ₀_pos : 0 < Z₀ := gibbsPartition_deconvolution_pos hS₀ G hγ y
  have hdet_pos : 0 < S₀.det := hS₀.det_pos
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  refine ⟨Z₀ / c₀, div_pos hZ₀_pos hc₀_pos, ?_⟩
  have hwd_post : gibbsPosterior π₀ Φ =
      (volume.withDensity (multivariateGaussianPDF 0 S₀)).withDensity
        (fun f ↦ ENNReal.ofReal (gibbsDensity π₀ Φ f)) := by
    rw [gibbsPosterior_def, weightedGibbsPosterior_def]
    simp_rw [← gibbsDensity_def]
    exact congrArg (fun ν : Measure (EuclideanSpace ℝ ι) ↦
      ν.withDensity (fun f ↦ ENNReal.ofReal (gibbsDensity π₀ Φ f)))
      (multivariateGaussian_eq_withDensity hS₀ 0)
  have hmeas_Φ : Measurable Φ :=
    (continuous_gaussianMisfitPotential γ
      G.toEuclideanLin.toContinuousLinearMap.continuous y).measurable
  rw [hwd_post,
    ← withDensity_mul volume (measurable_multivariateGaussianPDF 0 S₀)
      (measurable_gibbsDensity π₀ hmeas_Φ).ennreal_ofReal]
  refine withDensity_congr_ae (ae_of_all _ fun f ↦ ?_)
  dsimp only [Pi.mul_apply, Φ]
  rw [multivariateGaussianPDF_def, multivariateGaussianPDFReal_def, gibbsDensity_apply,
    gaussianMisfitPotential_apply]
  dsimp only
  have hprior_nn : 0 ≤ c₀ * Real.exp (-⟪f - 0, S₀⁻¹.toEuclideanLin (f - 0)⟫_ℝ / 2) := by
    dsimp [c₀]; positivity
  rw [← ENNReal.ofReal_mul hprior_nn, sub_zero, norm_sq_inv_cfcSqrt_toEuclideanLin hS₀ f]
  congr 1
  have heq_sub : ‖y - G.toEuclideanLin f‖ ^ 2 = ‖G.toEuclideanLin f - y‖ ^ 2 := by
    rw [norm_sub_rev]
  rw [heq_sub]
  calc (c₀ * Real.exp (-⟪f, S₀⁻¹.toEuclideanLin f⟫_ℝ / 2)) *
        (Z₀⁻¹ * Real.exp (-(‖G.toEuclideanLin f - y‖ ^ 2 / (2 * γ ^ 2))))
      = (c₀ * Z₀⁻¹) * (Real.exp (-(‖G.toEuclideanLin f - y‖ ^ 2 / (2 * γ ^ 2))) *
          Real.exp (-⟪f, S₀⁻¹.toEuclideanLin f⟫_ℝ / 2)) := by ring
    _ = (Z₀ / c₀)⁻¹ * Real.exp (-(1 / (2 * γ ^ 2)) * ‖G.toEuclideanLin f - y‖ ^ 2 -
          (1 / 2 : ℝ) * ⟪f, S₀⁻¹.toEuclideanLin f⟫_ℝ) := by
        rw [← Real.exp_add, inv_div, div_eq_mul_inv]
        congr 2
        ring

section DecidableObsDim

variable [DecidableEq κ]

private lemma deconv_quadratic_identity {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (G : Matrix κ ι ℝ)
    (γ : ℝ) (y : EuclideanSpace ℝ κ) (f : EuclideanSpace ℝ ι) :
    -(1 / (2 * γ ^ 2)) * ‖G.toEuclideanLin f - y‖ ^ 2 -
        (1 / 2 : ℝ) * ‖(CFC.sqrt S₀)⁻¹.toEuclideanLin f‖ ^ 2 =
      -⟪f - deconvPostMean S₀ G γ y,
        (deconvPostCov S₀ G γ)⁻¹.toEuclideanLin (f - deconvPostMean S₀ G γ y)⟫_ℝ / 2 -
      ((γ ^ 2)⁻¹ * ‖y‖ ^ 2 -
        ⟪deconvPostMean S₀ G γ y, (γ ^ 2)⁻¹ • Gᵀ.toEuclideanLin y⟫_ℝ) / 2 := by
  set P := deconvPostPrec S₀ G γ
  set C := deconvPostCov S₀ G γ
  set μ := deconvPostMean S₀ G γ y
  set b : EuclideanSpace ℝ ι := (γ ^ 2)⁻¹ • Gᵀ.toEuclideanLin y
  have hP_pd : P.PosDef := posDef_deconvPostPrec hS₀ G γ
  have hP_unit : IsUnit P.det := isUnit_iff_ne_zero.mpr hP_pd.det_pos.ne'
  have hC_inv : C⁻¹ = P := by
    dsimp [C]
    rw [deconvPostCov_def]
    exact Matrix.nonsing_inv_nonsing_inv P hP_unit
  have hPμ : P.toEuclideanLin μ = b := by
    dsimp [μ, C]
    rw [deconvPostMean_def, deconvPostCov_def, ← LinearMap.comp_apply,
      ← Matrix.toLpLin_mul_same, Matrix.mul_nonsing_inv P hP_unit,
      Matrix.toLpLin_one, LinearMap.id_apply]
  have hG_norm : ‖G.toEuclideanLin f‖ ^ 2 = ⟪f, (Gᵀ * G).toEuclideanLin f⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq,
      show ⟪G.toEuclideanLin f, G.toEuclideanLin f⟫_ℝ =
        ⟪G.toEuclideanLin f, (1 : Matrix κ κ ℝ).toEuclideanLin (G.toEuclideanLin f)⟫_ℝ by
        simp only [Matrix.toLpLin_one, LinearMap.id_apply],
      Matrix.inner_toEuclideanLin_toEuclideanLin, Matrix.mul_one,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  have hGy_inner : ⟪G.toEuclideanLin f, y⟫_ℝ = ⟪f, Gᵀ.toEuclideanLin y⟫_ℝ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial G,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  have hnorm_sub : ‖G.toEuclideanLin f - y‖ ^ 2 =
      ⟪f, (Gᵀ * G).toEuclideanLin f⟫_ℝ - 2 * ⟪f, Gᵀ.toEuclideanLin y⟫_ℝ + ‖y‖ ^ 2 := by
    rw [norm_sub_sq_real, hG_norm, hGy_inner]
  have hP_quad : ⟪f, P.toEuclideanLin f⟫_ℝ =
      ⟪f, S₀⁻¹.toEuclideanLin f⟫_ℝ + (γ ^ 2)⁻¹ * ⟪f, (Gᵀ * G).toEuclideanLin f⟫_ℝ := by
    dsimp [P]
    rw [deconvPostPrec_def, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      inner_add_right, inner_smul_right]
  have hP_symm : ∀ u v : EuclideanSpace ℝ ι,
      ⟪u, P.toEuclideanLin v⟫_ℝ = ⟪v, P.toEuclideanLin u⟫_ℝ := fun u v ↦ by
    have hadj : P.toEuclideanLin = LinearMap.adjoint P.toEuclideanLin := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hP_pd.isHermitian.eq]
    nth_rw 1 [hadj]
    rw [LinearMap.adjoint_inner_right, real_inner_comm]
  have hcomp : ⟪f - μ, C⁻¹.toEuclideanLin (f - μ)⟫_ℝ =
      ⟪f, P.toEuclideanLin f⟫_ℝ - 2 * ⟪f, b⟫_ℝ + ⟪μ, b⟫_ℝ := by
    rw [hC_inv, map_sub, inner_sub_left, inner_sub_right, inner_sub_right, ← hP_symm f μ, hPμ]
    ring
  have hfb : ⟪f, b⟫_ℝ = (γ ^ 2)⁻¹ * ⟪f, Gᵀ.toEuclideanLin y⟫_ℝ := by
    dsimp [b]
    rw [inner_smul_right]
  rw [norm_sq_inv_cfcSqrt_toEuclideanLin hS₀ f, hnorm_sub, hcomp, hP_quad, hfb]
  ring

/-- Explicit conjugate Gaussian identification for Bayesian linear-Gaussian deconvolution:
`gibbsPosterior (multivariateGaussian 0 S₀) (gaussianMisfitPotential γ G.toEuclideanLin y)` equals
`multivariateGaussian (deconvPostMean S₀ G γ y) (deconvPostCov S₀ G γ)`. -/
theorem gibbsPosterior_deconvolution_eq_multivariateGaussian
    {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (G : Matrix κ ι ℝ)
    {γ : ℝ} (hγ : 0 < γ) (y : EuclideanSpace ℝ κ) :
    gibbsPosterior (multivariateGaussian 0 S₀) (gaussianMisfitPotential γ G.toEuclideanLin y) =
      multivariateGaussian (deconvPostMean S₀ G γ y) (deconvPostCov S₀ G γ) := by
  obtain ⟨Z, hZ_pos, hpost_wd⟩ := gibbsPosterior_deconvolution_eq_withDensity hS₀ G hγ y
  set μ := deconvPostMean S₀ G γ y
  set C := deconvPostCov S₀ G γ
  have hC_pd : C.PosDef := posDef_deconvPostCov hS₀ G γ
  have hgauss_wd : multivariateGaussian μ C = volume.withDensity (multivariateGaussianPDF μ C) :=
    multivariateGaussian_eq_withDensity hC_pd μ
  let h : EuclideanSpace ℝ ι → ℝ := fun f ↦
    Real.exp (-⟪f - μ, C⁻¹.toEuclideanLin (f - μ)⟫_ℝ / 2)
  let K₁ : ℝ := Z⁻¹ * Real.exp (-((γ ^ 2)⁻¹ * ‖y‖ ^ 2 -
    ⟪μ, (γ ^ 2)⁻¹ • Gᵀ.toEuclideanLin y⟫_ℝ) / 2)
  let K₂ : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * C.det ^ (-(1 : ℝ) / 2)
  have hK₁_pos : 0 < K₁ := by dsimp [K₁]; positivity
  have hdetC_pos : 0 < C.det := hC_pd.det_pos
  have hK₂_pos : 0 < K₂ := by dsimp [K₂]; positivity
  have hpost_eq : gibbsPosterior (multivariateGaussian 0 S₀)
      (gaussianMisfitPotential γ G.toEuclideanLin y) =
      volume.withDensity (fun f ↦ ENNReal.ofReal (K₁ * h f)) := by
    rw [hpost_wd]
    refine withDensity_congr_ae (ae_of_all _ fun f ↦ ?_)
    dsimp [K₁, h]
    rw [mul_assoc, ← Real.exp_add, deconv_quadratic_identity hS₀ G γ y f]
    congr 3
    dsimp only [μ, C]
    ring
  have hgauss_eq : multivariateGaussian μ C =
      volume.withDensity (fun f ↦ ENNReal.ofReal (K₂ * h f)) := by
    rw [hgauss_wd]
    refine withDensity_congr_ae (ae_of_all _ fun f ↦ ?_)
    rw [multivariateGaussianPDF_def, multivariateGaussianPDFReal_def]
  have hprob_post : IsProbabilityMeasure (gibbsPosterior (multivariateGaussian 0 S₀)
      (gaussianMisfitPotential γ G.toEuclideanLin y)) :=
    isProbabilityMeasure_gibbsPosterior_gaussianMisfitPotential γ
      G.toEuclideanLin.toContinuousLinearMap.continuous y
  have hm_h : Measurable (fun f ↦ ENNReal.ofReal (h f)) := by
    dsimp [h]
    fun_prop
  let I : ℝ≥0∞ := ∫⁻ f, ENNReal.ofReal (h f) ∂volume
  have heval : ∀ (K : ℝ), 0 ≤ K →
      (volume.withDensity (fun f ↦ ENNReal.ofReal (K * h f))) Set.univ =
        ENNReal.ofReal K * I := fun K hK ↦ by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← lintegral_const_mul _ hm_h]
    refine lintegral_congr fun f ↦ ?_
    exact ENNReal.ofReal_mul hK
  have h1 : ENNReal.ofReal K₁ * I = 1 := by
    rw [← heval K₁ hK₁_pos.le, ← hpost_eq, measure_univ]
  have h2 : ENNReal.ofReal K₂ * I = 1 := by
    rw [← heval K₂ hK₂_pos.le, ← hgauss_eq, measure_univ]
  have hI_ne_zero : I ≠ 0 := fun h0 ↦ by simp [h0] at h2
  have hI_ne_top : I ≠ ∞ := fun htop ↦ by
    have hK₂_ne_zero : ENNReal.ofReal K₂ ≠ 0 := (ENNReal.ofReal_pos.mpr hK₂_pos).ne'
    rw [htop, ENNReal.mul_top hK₂_ne_zero] at h2
    exact ENNReal.top_ne_one h2
  have hK_eq : ENNReal.ofReal K₁ = ENNReal.ofReal K₂ :=
    (ENNReal.mul_left_inj hI_ne_zero hI_ne_top).mp (h1.trans h2.symm)
  rw [hpost_eq, hgauss_eq]
  refine withDensity_congr_ae (ae_of_all _ fun f ↦ ?_)
  dsimp only
  rw [ENNReal.ofReal_mul hK₁_pos.le, ENNReal.ofReal_mul hK₂_pos.le, hK_eq]

/-- Regular conditional distribution identification for Bayesian linear-Gaussian deconvolution:
when `F ~ N(0, S₀)` and `W ~ N(0, γ² I)` are independent and `Y = G F + W`, `condDistrib F Y P`
coincides `P.map Y`-almost surely with `y ↦ N(deconvPostMean S₀ G γ y, deconvPostCov S₀ G γ)`. -/
theorem condDistrib_deconvolution_eq_multivariateGaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (G : Matrix κ ι ℝ)
    {γ : ℝ} (hγ : 0 < γ)
    {F : Ω → EuclideanSpace ℝ ι} {W : Ω → EuclideanSpace ℝ κ}
    (hF_meas : Measurable F) (hW_meas : Measurable W)
    (hF_law : P.map F = multivariateGaussian 0 S₀)
    (hW_law : P.map W = multivariateGaussian 0 (γ ^ 2 • (1 : Matrix κ κ ℝ)))
    (hindep : IndepFun F W P) :
    condDistrib F (fun ω ↦ G.toEuclideanLin (F ω) + W ω) P =ᵐ[
        P.map (fun ω ↦ G.toEuclideanLin (F ω) + W ω)]
      fun y ↦ multivariateGaussian (deconvPostMean S₀ G γ y) (deconvPostCov S₀ G γ) := by
  have hop : (multivariateGaussian (0 : EuclideanSpace ℝ ι) S₀).IsOpenPosMeasure :=
    isOpenPosMeasure_multivariateGaussian 0 hS₀
  have hcond := condDistrib_eq_gibbsPosteriorKernel hγ
    G.toEuclideanLin.toContinuousLinearMap.continuous hF_meas hW_meas hF_law hW_law hindep
  filter_upwards [hcond] with y hy
  change (condDistrib F (fun ω ↦ G.toEuclideanLin (F ω) + W ω) P) y =
      gibbsPosteriorKernel (multivariateGaussian 0 S₀) hγ.ne'
        G.toEuclideanLin.toContinuousLinearMap.continuous y at hy
  rw [hy, gibbsPosteriorKernel_apply]
  change gibbsPosterior (multivariateGaussian 0 S₀)
      (gaussianMisfitPotential γ G.toEuclideanLin y) = _
  exact gibbsPosterior_deconvolution_eq_multivariateGaussian hS₀ G hγ y

/-- Pushforward of the Bayesian linear-Gaussian deconvolution posterior under a linear
scale-space operator `M : Matrix ℓ ι ℝ` is explicitly Gaussian with transformed mean and
covariance. -/
theorem map_linear_gibbsPosterior_deconvolution {ℓ : Type*} [Fintype ℓ] [DecidableEq ℓ]
    {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (G : Matrix κ ι ℝ) (M : Matrix ℓ ι ℝ)
    {γ : ℝ} (hγ : 0 < γ) (y : EuclideanSpace ℝ κ) :
    (gibbsPosterior (multivariateGaussian 0 S₀)
        (gaussianMisfitPotential γ G.toEuclideanLin y)).map M.toEuclideanLin =
      multivariateGaussian (M.toEuclideanLin (deconvPostMean S₀ G γ y))
        (M * deconvPostCov S₀ G γ * Mᵀ) := by
  rw [gibbsPosterior_deconvolution_eq_multivariateGaussian hS₀ G hγ y]
  simpa using TauCeti.Probability.map_affine_multivariateGaussian (deconvPostMean S₀ G γ y)
    (posDef_deconvPostCov hS₀ G γ).posSemidef M 0

end DecidableObsDim

end WithObsDim

end LinearGaussianDeconvolution

/-! ### 3. Empirical MCMC Tube Estimation and Minimal-Volume Spanned Tubes -/

section EmpiricalMCMC

/-- Empirical sample count of `samples : Fin S → ℐ` falling into a set `A : Set ℐ`. -/
noncomputable def empiricalCount {S : ℕ} {ℐ : Type*} (samples : Fin S → ℐ) (A : Set ℐ) : ℕ :=
  (@Finset.filter (Fin S) (fun s ↦ samples s ∈ A) (Classical.decPred _) Finset.univ).card

/-- Unfolding equation for `Papers.«arxiv-2307.15489».empiricalCount`. -/
theorem empiricalCount_def {S : ℕ} {ℐ : Type*} (samples : Fin S → ℐ) (A : Set ℐ) :
    empiricalCount samples A =
      (@Finset.filter (Fin S) (fun s ↦ samples s ∈ A) (Classical.decPred _) Finset.univ).card :=
  rfl

/-- Compatibility of `Papers.«arxiv-2307.15489».empiricalCount` with any `DecidablePred` instance
for
`s ↦ samples s ∈ A`. -/
theorem empiricalCount_eq_card {S : ℕ} {ℐ : Type*} (samples : Fin S → ℐ) (A : Set ℐ)
    [inst : DecidablePred (fun s ↦ samples s ∈ A)] :
    empiricalCount samples A = (Finset.univ.filter (fun s ↦ samples s ∈ A)).card := by
  rw [empiricalCount_def]
  congr 1; ext s; simp

/-- Empirical MCMC probability $\frac{1}{S} |\{s \in [S] : f^{(s)} \in A\}|$. -/
noncomputable def empiricalProb {S : ℕ} {ℐ : Type*} (samples : Fin S → ℐ) (A : Set ℐ) : ℝ :=
  (empiricalCount samples A : ℝ) / S

/-- Unfolding equation for `Papers.«arxiv-2307.15489».empiricalProb`. -/
theorem empiricalProb_def {S : ℕ} {ℐ : Type*} (samples : Fin S → ℐ) (A : Set ℐ) :
    empiricalProb samples A = (empiricalCount samples A : ℝ) / S := rfl

/-- Indicator-sum representation $\frac{1}{S} \sum_{s=1}^S \mathbf{1}_A(f^{(s)})$ of
`Papers.«arxiv-2307.15489».empiricalProb`. -/
theorem empiricalProb_eq_sum_indicator {S : ℕ} {ℐ : Type*} (samples : Fin S → ℐ) (A : Set ℐ) :
    empiricalProb samples A =
      (∑ s : Fin S, A.indicator (fun _ ↦ (1 : ℝ)) (samples s)) / S := by
  classical
  rw [empiricalProb_def, empiricalCount_eq_card]
  congr 1
  rw [← Finset.sum_boole]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : samples s ∈ A
  · simp [hs]
  · simp [hs]

/-- Empirical pushforward probability formula:
`empiricalProb samples (Φ ⁻¹' T) = |{s : Φ (samples s) ∈ T}| / S`. -/
theorem empiricalPushforward_eq_card_div {S : ℕ} {ℐ 𝒮 : Type*} (samples : Fin S → ℐ)
    (Φ : ℐ → 𝒮) (T : Set 𝒮) [DecidablePred (fun s ↦ Φ (samples s) ∈ T)] :
    empiricalProb samples (Φ ⁻¹' T) =
      ((Finset.univ.filter (fun s ↦ Φ (samples s) ∈ T)).card : ℝ) / S := by
  have hcard :
      (@Finset.filter (Fin S) (fun s ↦ samples s ∈ Φ ⁻¹' T)
          (Classical.decPred _) Finset.univ).card =
        (Finset.univ.filter (fun s ↦ Φ (samples s) ∈ T)).card := by
    congr 1; ext s; simp
  rw [empiricalProb_def, empiricalCount_def, hcard]

/-- Approximate MCMC credibility condition for `0 < S`:
`1 - α ≤ empiricalProb samples (Φ ⁻¹' T)` holds if and only if
`(1 - α) * S ≤ |{s : Φ (samples s) ∈ T}|`. -/
theorem one_sub_le_empiricalPushforward_iff {S : ℕ} (hS : 0 < S) {ℐ 𝒮 : Type*}
    (samples : Fin S → ℐ) (Φ : ℐ → 𝒮) (T : Set 𝒮) (α : ℝ)
    [DecidablePred (fun s ↦ Φ (samples s) ∈ T)] :
    1 - α ≤ empiricalProb samples (Φ ⁻¹' T) ↔
      (1 - α) * S ≤ ((Finset.univ.filter (fun s ↦ Φ (samples s) ∈ T)).card : ℝ) := by
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  rw [empiricalPushforward_eq_card_div, le_div_iff₀ hS_pos]

/-- Discrete scale-space box tube `[a, b] = {u : ι → ℝ | ∀ p, a p ≤ u p ∧ u p ≤ b p}`. -/
def boxTube {ι : Type*} (a b : ι → ℝ) : Set (ι → ℝ) :=
  {u | ∀ p, a p ≤ u p ∧ u p ≤ b p}

/-- Unfolding equation for `Papers.«arxiv-2307.15489».boxTube`. -/
theorem boxTube_def {ι : Type*} (a b : ι → ℝ) :
    boxTube a b = {u | ∀ p, a p ≤ u p ∧ u p ≤ b p} := rfl

/-- Membership characterization for `Papers.«arxiv-2307.15489».boxTube`. -/
@[simp, grind =]
theorem mem_boxTube_iff {ι : Type*} (a b u : ι → ℝ) :
    u ∈ boxTube a b ↔ ∀ p, a p ≤ u p ∧ u p ≤ b p := Iff.rfl

private lemma boxTube_eq_pi {ι : Type*} (a b : ι → ℝ) :
    boxTube a b = Set.univ.pi (fun p ↦ Set.Icc (a p) (b p)) := by
  ext u
  simp only [mem_boxTube_iff, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc]

/-- `Papers.«arxiv-2307.15489».boxTube` is measurable whenever `ι` is countable. -/
theorem measurableSet_boxTube {ι : Type*} [Countable ι] (a b : ι → ℝ) :
    MeasurableSet (boxTube a b) := by
  rw [boxTube_eq_pi]
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-- Volume `∏ p, max (b p - a p) 0` of a discrete box tube `boxTube a b`. -/
def tubeVolume {ι : Type*} [Fintype ι] (a b : ι → ℝ) : ℝ :=
  ∏ p, max (b p - a p) 0

/-- Unfolding equation for `Papers.«arxiv-2307.15489».tubeVolume`. -/
theorem tubeVolume_def {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    tubeVolume a b = ∏ p, max (b p - a p) 0 := rfl

/-- Nonnegativity of `Papers.«arxiv-2307.15489».tubeVolume`. -/
theorem tubeVolume_nonneg {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    0 ≤ tubeVolume a b := by
  rw [tubeVolume_def]
  exact Finset.prod_nonneg fun _ _ ↦ le_max_right _ _

/-- The Lebesgue volume of `boxTube a b` equals `ENNReal.ofReal (tubeVolume a b)`. -/
theorem volume_boxTube_eq_ofReal_tubeVolume {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    (volume : Measure (ι → ℝ)) (boxTube a b) = ENNReal.ofReal (tubeVolume a b) := by
  rw [boxTube_eq_pi, MeasureTheory.volume_pi, Measure.pi_pi]
  simp only [Real.volume_Icc, tubeVolume_def]
  have hprod : (∏ p : ι, ENNReal.ofReal (b p - a p)) =
      ∏ p : ι, ENNReal.ofReal (max (b p - a p) 0) := by
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rcases le_total (b p - a p) 0 with hp | hp
    · rw [ENNReal.ofReal_of_nonpos hp, max_eq_right hp, ENNReal.ofReal_zero]
    · rw [max_eq_left hp]
  rw [hprod, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ le_max_right _ _]

/-- Lower bound of the discrete tube spanned by the first `s` ordered samples `u r` (`r.1 < s`),
defaulting to `0` when the index range `{r : Fin S | r.1 < s}` is empty. -/
noncomputable def mcmcTubeLower {S : ℕ} {ι : Type*} (u : Fin S → (ι → ℝ)) (s : ℕ) (p : ι) : ℝ :=
  let I : Finset (Fin S) := Finset.univ.filter (fun r ↦ r.1 < s)
  if h : I.Nonempty then I.inf' h (fun r ↦ u r p) else 0

/-- Unfolding equation for `Papers.«arxiv-2307.15489».mcmcTubeLower`. -/
theorem mcmcTubeLower_def {S : ℕ} {ι : Type*} (u : Fin S → (ι → ℝ)) (s : ℕ) (p : ι) :
    mcmcTubeLower u s p =
      let I : Finset (Fin S) := Finset.univ.filter (fun r ↦ r.1 < s)
      if h : I.Nonempty then I.inf' h (fun r ↦ u r p) else 0 := rfl

/-- Upper bound of the discrete tube spanned by the first `s` ordered samples `u r` (`r.1 < s`),
defaulting to `0` when the index range `{r : Fin S | r.1 < s}` is empty. -/
noncomputable def mcmcTubeUpper {S : ℕ} {ι : Type*} (u : Fin S → (ι → ℝ)) (s : ℕ) (p : ι) : ℝ :=
  let I : Finset (Fin S) := Finset.univ.filter (fun r ↦ r.1 < s)
  if h : I.Nonempty then I.sup' h (fun r ↦ u r p) else 0

/-- Unfolding equation for `Papers.«arxiv-2307.15489».mcmcTubeUpper`. -/
theorem mcmcTubeUpper_def {S : ℕ} {ι : Type*} (u : Fin S → (ι → ℝ)) (s : ℕ) (p : ι) :
    mcmcTubeUpper u s p =
      let I : Finset (Fin S) := Finset.univ.filter (fun r ↦ r.1 < s)
      if h : I.Nonempty then I.sup' h (fun r ↦ u r p) else 0 := rfl

/-- Discrete scale-space tube `[u^{low, s}, u^{upp, s}]` spanned by the first `s` ordered
samples `u r` (`r.1 < s`). -/
noncomputable def mcmcSpanTube {S : ℕ} {ι : Type*} (u : Fin S → (ι → ℝ)) (s : ℕ) :
    Set (ι → ℝ) :=
  boxTube (mcmcTubeLower u s) (mcmcTubeUpper u s)

/-- Unfolding equation for `Papers.«arxiv-2307.15489».mcmcSpanTube`. -/
theorem mcmcSpanTube_def {S : ℕ} {ι : Type*} (u : Fin S → (ι → ℝ)) (s : ℕ) :
    mcmcSpanTube u s = boxTube (mcmcTubeLower u s) (mcmcTubeUpper u s) := rfl

/-- Membership characterization for `Papers.«arxiv-2307.15489».mcmcSpanTube`. -/
@[simp, grind =]
theorem mem_mcmcSpanTube_iff {S : ℕ} {ι : Type*} (u : Fin S → (ι → ℝ)) (s : ℕ) (x : ι → ℝ) :
    x ∈ mcmcSpanTube u s ↔ ∀ p, mcmcTubeLower u s p ≤ x p ∧ x p ≤ mcmcTubeUpper u s p :=
  Iff.rfl

private lemma mcmcFilter_nonempty_of_pos {S : ℕ} (hS : 0 < S) {s : ℕ} (hs : 0 < s) :
    (Finset.univ.filter (fun r : Fin S ↦ r.1 < s)).Nonempty :=
  ⟨⟨0, hS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩

private lemma mcmcTubeLower_eq_inf' {S : ℕ} {ι : Type*} (u : Fin S → (ι → ℝ)) {s : ℕ}
    (hne : (Finset.univ.filter (fun r : Fin S ↦ r.1 < s)).Nonempty) (p : ι) :
    mcmcTubeLower u s p =
      (Finset.univ.filter (fun r : Fin S ↦ r.1 < s)).inf' hne (fun r ↦ u r p) :=
  dite_eq_left_of_eq_true (eq_true hne)

private lemma mcmcTubeUpper_eq_sup' {S : ℕ} {ι : Type*} (u : Fin S → (ι → ℝ)) {s : ℕ}
    (hne : (Finset.univ.filter (fun r : Fin S ↦ r.1 < s)).Nonempty) (p : ι) :
    mcmcTubeUpper u s p =
      (Finset.univ.filter (fun r : Fin S ↦ r.1 < s)).sup' hne (fun r ↦ u r p) :=
  dite_eq_left_of_eq_true (eq_true hne)

/-- Pointwise ordering `mcmcTubeLower u s p ≤ mcmcTubeUpper u s p`. -/
theorem mcmcTubeLower_le_mcmcTubeUpper {S : ℕ} {ι : Type*} (u : Fin S → (ι → ℝ)) (s : ℕ)
    (p : ι) : mcmcTubeLower u s p ≤ mcmcTubeUpper u s p := by
  dsimp [mcmcTubeLower, mcmcTubeUpper]
  split_ifs with h
  · obtain ⟨r, hr⟩ := h
    exact (Finset.inf'_le (fun r ↦ u r p) hr).trans (Finset.le_sup' (fun r ↦ u r p) hr)
  · exact le_rfl

/-- Every sample `u r` with `r.1 < s` belongs to `mcmcSpanTube u s`. -/
theorem mem_mcmcSpanTube_of_lt {S : ℕ} {ι : Type*} (u : Fin S → (ι → ℝ)) (s : ℕ)
    {r : Fin S} (hr : r.1 < s) : u r ∈ mcmcSpanTube u s := by
  intro p
  have hmem : r ∈ Finset.univ.filter (fun r' : Fin S ↦ r'.1 < s) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩
  have hne : (Finset.univ.filter (fun r' : Fin S ↦ r'.1 < s)).Nonempty := ⟨r, hmem⟩
  rw [mcmcTubeLower_eq_inf' u hne, mcmcTubeUpper_eq_sup' u hne]
  exact ⟨Finset.inf'_le (fun r' ↦ u r' p) hmem, Finset.le_sup' (fun r' ↦ u r' p) hmem⟩

private lemma mcmcTubeLower_anti {S : ℕ} {ι : Type*} (u : Fin S → (ι → ℝ))
    {s₁ s₂ : ℕ} (hs₁ : 0 < s₁) (hle : s₁ ≤ s₂) (p : ι) :
    mcmcTubeLower u s₂ p ≤ mcmcTubeLower u s₁ p := by
  rcases Nat.eq_zero_or_pos S with rfl | hS_pos
  · exact le_rfl
  · have hne1 := mcmcFilter_nonempty_of_pos hS_pos hs₁
    have hne2 := mcmcFilter_nonempty_of_pos hS_pos (lt_of_lt_of_le hs₁ hle)
    rw [mcmcTubeLower_eq_inf' u hne1, mcmcTubeLower_eq_inf' u hne2]
    refine Finset.le_inf' hne1 (fun r ↦ u r p) fun r hr ↦ ?_
    have hr' : r ∈ Finset.univ.filter (fun r' : Fin S ↦ r'.1 < s₂) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ r, lt_of_lt_of_le (Finset.mem_filter.mp hr).2 hle⟩
    exact Finset.inf'_le (fun r' ↦ u r' p) hr'

private lemma mcmcTubeUpper_mono {S : ℕ} {ι : Type*} (u : Fin S → (ι → ℝ))
    {s₁ s₂ : ℕ} (hs₁ : 0 < s₁) (hle : s₁ ≤ s₂) (p : ι) :
    mcmcTubeUpper u s₁ p ≤ mcmcTubeUpper u s₂ p := by
  rcases Nat.eq_zero_or_pos S with rfl | hS_pos
  · exact le_rfl
  · have hne1 := mcmcFilter_nonempty_of_pos hS_pos hs₁
    have hne2 := mcmcFilter_nonempty_of_pos hS_pos (lt_of_lt_of_le hs₁ hle)
    rw [mcmcTubeUpper_eq_sup' u hne1, mcmcTubeUpper_eq_sup' u hne2]
    refine Finset.sup'_le hne1 (fun r ↦ u r p) fun r hr ↦ ?_
    have hr' : r ∈ Finset.univ.filter (fun r' : Fin S ↦ r'.1 < s₂) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ r, lt_of_lt_of_le (Finset.mem_filter.mp hr).2 hle⟩
    exact Finset.le_sup' (fun r' ↦ u r' p) hr'

/-- Monotonicity of sample-spanned tubes `mcmcSpanTube u s₁ ⊆ mcmcSpanTube u s₂` for
`0 < s₁ ≤ s₂`. -/
theorem mcmcSpanTube_mono {S : ℕ} {ι : Type*} (u : Fin S → (ι → ℝ))
    {s₁ s₂ : ℕ} (hs₁ : 0 < s₁) (hle : s₁ ≤ s₂) :
    mcmcSpanTube u s₁ ⊆ mcmcSpanTube u s₂ := fun _ hx p ↦
  ⟨(mcmcTubeLower_anti u hs₁ hle p).trans (hx p).1,
    (hx p).2.trans (mcmcTubeUpper_mono u hs₁ hle p)⟩

private lemma mcmcTubeLower_ge_of_forall {S : ℕ} {ι : Type*} (u : Fin S → (ι → ℝ))
    {s : ℕ} (hs : 0 < s) (hS : 0 < S) {a b : ι → ℝ}
    (hmem : ∀ r : Fin S, r.1 < s → u r ∈ boxTube a b) (p : ι) :
    a p ≤ mcmcTubeLower u s p := by
  have hne := mcmcFilter_nonempty_of_pos hS hs
  rw [mcmcTubeLower_eq_inf' u hne]
  exact Finset.le_inf' hne (fun r ↦ u r p) fun r hr ↦ (hmem r (Finset.mem_filter.mp hr).2 p).1

private lemma mcmcTubeUpper_le_of_forall {S : ℕ} {ι : Type*} (u : Fin S → (ι → ℝ))
    {s : ℕ} (hs : 0 < s) (hS : 0 < S) {a b : ι → ℝ}
    (hmem : ∀ r : Fin S, r.1 < s → u r ∈ boxTube a b) (p : ι) :
    mcmcTubeUpper u s p ≤ b p := by
  have hne := mcmcFilter_nonempty_of_pos hS hs
  rw [mcmcTubeUpper_eq_sup' u hne]
  exact Finset.sup'_le hne (fun r ↦ u r p) fun r hr ↦ (hmem r (Finset.mem_filter.mp hr).2 p).2

/-- Inclusion-minimality of `mcmcSpanTube u s`: any `boxTube a b` containing the first `s`
samples contains `mcmcSpanTube u s` (for `0 < s`, `0 < S`). -/
theorem mcmcSpanTube_subset_of_forall_mem {S : ℕ} {ι : Type*} (u : Fin S → (ι → ℝ))
    {s : ℕ} (hs : 0 < s) (hS : 0 < S) {a b : ι → ℝ}
    (hmem : ∀ r : Fin S, r.1 < s → u r ∈ boxTube a b) :
    mcmcSpanTube u s ⊆ boxTube a b := fun _ hx p ↦
  ⟨(mcmcTubeLower_ge_of_forall u hs hS hmem p).trans (hx p).1,
    (hx p).2.trans (mcmcTubeUpper_le_of_forall u hs hS hmem p)⟩

/-- Smallest-volume property of `mcmcSpanTube u s`: any `boxTube a b` containing the first `s`
samples has volume at least `tubeVolume (mcmcTubeLower u s) (mcmcTubeUpper u s)`
(for `0 < s`, `0 < S`). -/
theorem tubeVolume_mcmcSpanTube_le {S : ℕ} {ι : Type*} [Fintype ι] (u : Fin S → (ι → ℝ))
    {s : ℕ} (hs : 0 < s) (hS : 0 < S) {a b : ι → ℝ}
    (hmem : ∀ r : Fin S, r.1 < s → u r ∈ boxTube a b) :
    tubeVolume (mcmcTubeLower u s) (mcmcTubeUpper u s) ≤ tubeVolume a b := by
  rw [tubeVolume_def, tubeVolume_def]
  refine Finset.prod_le_prod₀ (fun p _ ↦ le_max_right _ _) fun p _ ↦ ?_
  have hlow := mcmcTubeLower_ge_of_forall u hs hS hmem p
  have hupp := mcmcTubeUpper_le_of_forall u hs hS hmem p
  exact max_le_max (sub_le_sub hupp hlow) le_rfl

private lemma card_fin_lt_eq_min (S s : ℕ) :
    (Finset.univ.filter (fun r : Fin S ↦ r.1 < s)).card = min s S := by
  rcases le_total s S with hsS | hSs
  · rw [min_eq_left hsS]
    refine Finset.card_eq_of_bijective (fun i hi ↦ ⟨i, lt_of_lt_of_le hi hsS⟩)
      (fun r hr ↦ ⟨r.1, (Finset.mem_filter.mp hr).2, rfl⟩)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      (fun i j _ _ hij ↦ by simpa using hij)
  · rw [min_eq_right hSs]
    have hfilt : Finset.univ.filter (fun r : Fin S ↦ r.1 < s) = Finset.univ := by
      ext r
      simp [lt_of_lt_of_le r.isLt hSs]
    rw [hfilt, Finset.card_univ, Fintype.card_fin]

/-- At least `min s S` samples lie in `mcmcSpanTube u s`. -/
theorem min_le_card_mcmcSpanTube {S : ℕ} {ι : Type*} (u : Fin S → (ι → ℝ)) (s : ℕ)
    [DecidablePred (fun r ↦ u r ∈ mcmcSpanTube u s)] :
    min s S ≤ (Finset.univ.filter (fun r ↦ u r ∈ mcmcSpanTube u s)).card := by
  rw [← card_fin_lt_eq_min S s]
  refine Finset.card_le_card fun r hr ↦ ?_
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, mem_mcmcSpanTube_of_lt u s
    (Finset.mem_filter.mp hr).2⟩

/-- Bounds `1 ≤ Nat.ceil ((1 - α) * S) ≤ S` for `0 < S` and `0 < α < 1`. -/
theorem ceil_one_sub_mul_pos_and_le {S : ℕ} (hS : 0 < S) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    1 ≤ Nat.ceil ((1 - α) * S) ∧ Nat.ceil ((1 - α) * S) ≤ S := by
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hpos : 0 < (1 - α) * S := mul_pos (sub_pos.mpr hα1) hS_pos
  have hle : (1 - α) * S ≤ S := mul_le_of_le_one_left hS_pos.le (by linarith)
  exact ⟨Nat.ceil_pos.mpr hpos, Nat.ceil_le.mpr hle⟩

/-- Credibility sample-count bound at the ceiling index `s = ⌈(1 - α) S⌉`:
`(1 - α) * S ≤ |{r : u r ∈ mcmcSpanTube u s}|`. -/
theorem one_sub_mul_le_card_mcmcSpanTube_ceil {S : ℕ} (hS : 0 < S) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {ι : Type*} (u : Fin S → (ι → ℝ))
    [DecidablePred (fun r ↦ u r ∈ mcmcSpanTube u (Nat.ceil ((1 - α) * S)))] :
    (1 - α) * S ≤
      ((Finset.univ.filter (fun r ↦ u r ∈ mcmcSpanTube u (Nat.ceil ((1 - α) * S)))).card : ℝ) := by
  let s := Nat.ceil ((1 - α) * S)
  have hs_le : s ≤ S := (ceil_one_sub_mul_pos_and_le hS hα0 hα1).2
  have hcard_nat : s ≤ (Finset.univ.filter (fun r ↦ u r ∈ mcmcSpanTube u s)).card := by
    simpa [min_eq_left hs_le] using min_le_card_mcmcSpanTube u s
  exact (Nat.le_ceil ((1 - α) * S)).trans (Nat.cast_le.mpr hcard_nat)

/-- Credibility probability bound at the ceiling index `s = ⌈(1 - α) S⌉`:
`1 - α ≤ empiricalProb u (mcmcSpanTube u s)`. -/
theorem one_sub_le_empiricalProb_mcmcSpanTube_ceil {S : ℕ} (hS : 0 < S) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {ι : Type*} (u : Fin S → (ι → ℝ)) :
    1 - α ≤ empiricalProb u (mcmcSpanTube u (Nat.ceil ((1 - α) * S))) := by
  classical
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  rw [empiricalProb_def, empiricalCount_eq_card, le_div_iff₀ hS_pos]
  exact one_sub_mul_le_card_mcmcSpanTube_ceil hS hα0 hα1 u

/-- Recursive integer index bisection search on `[lo, hi]` returning a tube index `k` such that
`mcmcSpanTube u k` contains at least `sTarget` samples whenever `lo ≤ hi` and `mcmcSpanTube u hi`
contains at least `sTarget` samples. -/
noncomputable def mcmcBisectionSearch {S : ℕ} {ι : Type*} (u : Fin S → (ι → ℝ))
    (sTarget lo hi : ℕ) : ℕ → ℕ
  | 0 => hi
  | steps + 1 =>
    if hi ≤ lo then hi
    else
      let mid := (lo + hi) / 2
      if sTarget ≤ empiricalCount u (mcmcSpanTube u mid) then
        mcmcBisectionSearch u sTarget lo mid steps
      else
        mcmcBisectionSearch u sTarget (mid + 1) hi steps

/-- The index returned by `Papers.«arxiv-2307.15489».mcmcBisectionSearch` always lies in `Set.Icc
lo hi` when
`lo ≤ hi`. -/
theorem mcmcBisectionSearch_mem_Icc {S : ℕ} {ι : Type*} (u : Fin S → (ι → ℝ))
    (sTarget lo hi steps : ℕ) (hlo : lo ≤ hi) :
    mcmcBisectionSearch u sTarget lo hi steps ∈ Set.Icc lo hi := by
  induction steps generalizing lo hi with
  | zero => exact ⟨hlo, le_rfl⟩
  | succ steps ih =>
    dsimp [mcmcBisectionSearch]
    split_ifs with hle hcnt
    · exact ⟨hlo, le_rfl⟩
    · obtain ⟨h1, h2⟩ := ih lo ((lo + hi) / 2) (by omega)
      exact ⟨h1, h2.trans (by omega)⟩
    · obtain ⟨h1, h2⟩ := ih ((lo + hi) / 2 + 1) hi (by omega)
      exact ⟨le_trans (by omega) h1, h2⟩

/-- Credibility invariant of `Papers.«arxiv-2307.15489».mcmcBisectionSearch`: whenever `lo ≤ hi`
and
`mcmcSpanTube u hi` contains at least `sTarget` samples, the returned tube index also contains
at least `sTarget` samples. -/
theorem le_card_mcmcBisectionSearch {S : ℕ} {ι : Type*} (u : Fin S → (ι → ℝ))
    (sTarget lo hi steps : ℕ) (hlo : lo ≤ hi)
    [DecidablePred (fun r ↦ u r ∈ mcmcSpanTube u hi)]
    [DecidablePred (fun r ↦ u r ∈ mcmcSpanTube u (mcmcBisectionSearch u sTarget lo hi steps))]
    (hhi : sTarget ≤ (Finset.univ.filter (fun r ↦ u r ∈ mcmcSpanTube u hi)).card) :
    sTarget ≤ (Finset.univ.filter (fun r ↦
      u r ∈ mcmcSpanTube u (mcmcBisectionSearch u sTarget lo hi steps))).card := by
  have hcount : ∀ lo hi (_ : lo ≤ hi),
      sTarget ≤ empiricalCount u (mcmcSpanTube u hi) →
      sTarget ≤ empiricalCount u (mcmcSpanTube u (mcmcBisectionSearch u sTarget lo hi steps)) := by
    clear hlo hhi
    induction steps with
    | zero => exact fun _ _ _ hhi' ↦ hhi'
    | succ steps ih =>
      intro lo hi hlo' hhi'
      dsimp [mcmcBisectionSearch]
      split_ifs with hle hcnt
      · exact hhi'
      · exact ih lo ((lo + hi) / 2) (by omega) hcnt
      · exact ih ((lo + hi) / 2 + 1) hi (by omega) hhi'
  rw [← empiricalCount_eq_card] at hhi ⊢
  exact hcount lo hi hlo hhi

private lemma empiricalCount_mcmcSpanTube_mono {S : ℕ} {ι : Type*} (u : Fin S → (ι → ℝ))
    {s₁ s₂ : ℕ} (hs₁ : 0 < s₁) (hle : s₁ ≤ s₂) :
    empiricalCount u (mcmcSpanTube u s₁) ≤ empiricalCount u (mcmcSpanTube u s₂) := by
  classical
  rw [empiricalCount_eq_card, empiricalCount_eq_card]
  exact Finset.card_le_card fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ r,
    mcmcSpanTube_mono u hs₁ hle (Finset.mem_filter.mp hr).2⟩

/-- Minimality of `Papers.«arxiv-2307.15489».mcmcBisectionSearch` after `steps` iterations with
`hi - lo < 2 ^ steps`
and `0 < lo`: every index `j ∈ [lo, k)` fails the threshold `sTarget`. -/
theorem mcmcBisectionSearch_minimal_of_pow_lt {S : ℕ} {ι : Type*} (u : Fin S → (ι → ℝ))
    (sTarget lo hi steps : ℕ) (hlo_pos : 0 < lo) (hlo : lo ≤ hi) (hpow : hi - lo < 2 ^ steps) :
    ∀ j, lo ≤ j → j < mcmcBisectionSearch u sTarget lo hi steps →
      empiricalCount u (mcmcSpanTube u j) < sTarget := by
  induction steps generalizing lo hi with
  | zero =>
    intro j hj1 hj2
    simp only [pow_zero] at hpow; dsimp [mcmcBisectionSearch] at hj2; omega
  | succ steps ih =>
    intro j hj1 hj2
    dsimp [mcmcBisectionSearch] at hj2
    split_ifs at hj2 with hle hcnt
    · omega
    · have hpow_l : (lo + hi) / 2 - lo < 2 ^ steps := by rw [pow_succ] at hpow; omega
      exact ih lo ((lo + hi) / 2) hlo_pos (by omega) hpow_l j hj1 hj2
    · have hpow_r : hi - ((lo + hi) / 2 + 1) < 2 ^ steps := by rw [pow_succ] at hpow; omega
      by_cases hjmid : j ≤ (lo + hi) / 2
      · have hle_cnt := empiricalCount_mcmcSpanTube_mono u (lt_of_lt_of_le hlo_pos hj1) hjmid
        exact lt_of_le_of_lt hle_cnt (lt_of_not_ge hcnt)
      · exact ih ((lo + hi) / 2 + 1) hi (by omega) (by omega) hpow_r j (by omega) hj2

/-- Volume comparison for `Papers.«arxiv-2307.15489».mcmcBisectionSearch`: when `0 < lo ≤ hi`, the
tube returned by
bisection has volume no greater than `mcmcSpanTube u hi`. -/
theorem tubeVolume_mcmcBisectionSearch_le {S : ℕ} {ι : Type*} [Fintype ι]
    (u : Fin S → (ι → ℝ)) (sTarget lo hi steps : ℕ) (hlo_pos : 0 < lo) (hlo : lo ≤ hi) :
    let k := mcmcBisectionSearch u sTarget lo hi steps
    tubeVolume (mcmcTubeLower u k) (mcmcTubeUpper u k) ≤
      tubeVolume (mcmcTubeLower u hi) (mcmcTubeUpper u hi) := by
  intro k
  obtain ⟨hk_lo, hk_hi⟩ := mcmcBisectionSearch_mem_Icc u sTarget lo hi steps hlo
  have hk_pos : 0 < k := lt_of_lt_of_le hlo_pos hk_lo
  rw [tubeVolume_def, tubeVolume_def]
  refine Finset.prod_le_prod₀ (fun p _ ↦ le_max_right _ _) fun p _ ↦
    max_le_max (sub_le_sub (mcmcTubeUpper_mono u hk_pos hk_hi p)
      (mcmcTubeLower_anti u hk_pos hk_hi p)) le_rfl

/-- End-to-end MCMC bisection guarantee: starting from `[1, ⌈(1 - α) S⌉]` with `0 < S`,
`0 < α < 1`, and `⌈(1 - α) S⌉ - 1 < 2 ^ steps`, `mcmcBisectionSearch` returns an index
`k ∈ [1, ⌈(1 - α) S⌉]` whose tube satisfies the empirical credibility condition
`1 - α ≤ empiricalProb u (mcmcSpanTube u k)`, is minimal among `[1, k]`, and has volume no larger
than `mcmcSpanTube u ⌈(1 - α) S⌉`. -/
theorem one_sub_le_empiricalProb_mcmcBisectionSearch {S : ℕ} (hS : 0 < S) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {ι : Type*} [Fintype ι] (u : Fin S → (ι → ℝ))
    {steps : ℕ} (hpow : Nat.ceil ((1 - α) * S) - 1 < 2 ^ steps) :
    let sAlpha := Nat.ceil ((1 - α) * S)
    let k := mcmcBisectionSearch u sAlpha 1 sAlpha steps
    k ∈ Set.Icc 1 sAlpha ∧
      1 - α ≤ empiricalProb u (mcmcSpanTube u k) ∧
      (∀ j, 1 ≤ j → j < k → empiricalProb u (mcmcSpanTube u j) < 1 - α) ∧
      tubeVolume (mcmcTubeLower u k) (mcmcTubeUpper u k) ≤
        tubeVolume (mcmcTubeLower u sAlpha) (mcmcTubeUpper u sAlpha) := by
  classical
  dsimp only
  set sAlpha := Nat.ceil ((1 - α) * S)
  set k := mcmcBisectionSearch u sAlpha 1 sAlpha steps
  obtain ⟨hs_pos, hs_le⟩ := ceil_one_sub_mul_pos_and_le hS hα0 hα1
  have hk_mem := mcmcBisectionSearch_mem_Icc u sAlpha 1 sAlpha steps hs_pos
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hcard_hi : sAlpha ≤ (Finset.univ.filter (fun r ↦ u r ∈ mcmcSpanTube u sAlpha)).card := by
    have hmin := min_le_card_mcmcSpanTube u sAlpha
    rwa [min_eq_left hs_le] at hmin
  have hcard_k : sAlpha ≤ (Finset.univ.filter (fun r ↦ u r ∈ mcmcSpanTube u k)).card :=
    le_card_mcmcBisectionSearch u sAlpha 1 sAlpha steps hs_pos hcard_hi
  have hprob_k : 1 - α ≤ empiricalProb u (mcmcSpanTube u k) := by
    rw [empiricalProb_def, empiricalCount_eq_card, le_div_iff₀ hS_pos]
    exact (Nat.le_ceil ((1 - α) * S)).trans (Nat.cast_le.mpr hcard_k)
  have hmin_k : ∀ j, 1 ≤ j → j < k → empiricalProb u (mcmcSpanTube u j) < 1 - α := by
    intro j hj1 hj2
    have hlt_cnt : empiricalCount u (mcmcSpanTube u j) < sAlpha :=
      mcmcBisectionSearch_minimal_of_pow_lt u sAlpha 1 sAlpha steps one_pos hs_pos hpow j hj1 hj2
    rw [empiricalProb_def, div_lt_iff₀ hS_pos]
    exact Nat.lt_ceil.mp hlt_cnt
  exact ⟨hk_mem, hprob_k, hmin_k, tubeVolume_mcmcBisectionSearch_le u sAlpha 1 sAlpha steps one_pos
    hs_pos⟩

/-- Preprint bisection loop (with integer division for `(1/2)(K_min + K)`), where the sample
count `K` overwrites the tube index variable and is fed directly into the next `mcmcSpanTube u K`
call. -/
noncomputable def preprintAlgCredibleTubesLoop {S : ℕ} {ι : Type*}
    (u : Fin S → (ι → ℝ)) (sAlpha : ℕ) : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (1, sAlpha, sAlpha, empiricalCount u (mcmcSpanTube u sAlpha))
  | m + 1 =>
    let st := preprintAlgCredibleTubesLoop u sAlpha m
    let lo := st.1
    let hi := st.2.1
    let idx := st.2.2.1
    let k := st.2.2.2
    if sAlpha < k then
      let idx' := (lo + k) / 2
      (lo, k, idx', empiricalCount u (mcmcSpanTube u idx'))
    else if k < sAlpha then
      let idx' := (k + hi) / 2
      (k, hi, idx', empiricalCount u (mcmcSpanTube u idx'))
    else
      (lo, hi, idx, k)

/-- Disproof of the aliased MCMC bisection pseudocode: because `K` overwrites the tube index with
the sample count `|{s : u_s ∈ T}|`, the `K > S_α` branch sets `K_max := K` and
`K := (K_min + K) / 2` (even with integer division), so on `S = 4`, `α = 1/4` (`S_α = 3`),
`M = 1`, and ordered samples `![0, 1, 3, 2]`, it returns index `2` with count `2 < 3` and
empirical probability `1/2 < 3/4`, whereas `mcmcBisectionSearch` preserves credibility. -/
theorem erratum_alg_credibleTubes_fails_credibility :
    let u : Fin 4 → (Unit → ℝ) := fun r _ ↦ ![0, 1, 3, 2] r
    let sAlpha := Nat.ceil ((1 - (1 / 4 : ℝ)) * 4)
    let st1 := preprintAlgCredibleTubesLoop u sAlpha 1
    sAlpha = 3 ∧
      st1.2.2.1 = 2 ∧
      empiricalCount u (mcmcSpanTube u st1.2.2.1) = 2 ∧
      empiricalProb u (mcmcSpanTube u st1.2.2.1) < 1 - (1 / 4 : ℝ) ∧
      1 - (1 / 4 : ℝ) ≤
        empiricalProb u (mcmcSpanTube u (mcmcBisectionSearch u sAlpha 1 sAlpha 2)) := by
  classical
  dsimp only
  let u : Fin 4 → (Unit → ℝ) := fun r _ ↦ ![0, 1, 3, 2] r
  have hsAlpha : Nat.ceil ((1 - (1 / 4 : ℝ)) * 4) = 3 := by norm_num
  have hmem3 : ∀ r : Fin 4, u r ∈ mcmcSpanTube u 3 := fun r _ ↦ by
    have hlow : mcmcTubeLower u 3 () = 0 := by
      have hne : (Finset.univ.filter (fun s : Fin 4 ↦ s.1 < 3)).Nonempty :=
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩
      rw [mcmcTubeLower_eq_inf' u hne]
      refine le_antisymm
        (Finset.inf'_le (fun s ↦ u s ()) (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by decide⟩))
        (Finset.le_inf' hne (fun s ↦ u s ()) fun s hs ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      fin_cases s <;> first | exact absurd hs (by decide) | norm_num [u]
    have hupp : mcmcTubeUpper u 3 () = 3 := by
      have hne : (Finset.univ.filter (fun s : Fin 4 ↦ s.1 < 3)).Nonempty :=
        ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩
      rw [mcmcTubeUpper_eq_sup' u hne]
      refine le_antisymm (Finset.sup'_le hne (fun s ↦ u s ()) fun s hs ↦ ?_)
        (Finset.le_sup' (fun s ↦ u s ()) (Finset.mem_filter.mpr ⟨Finset.mem_univ 2, by decide⟩))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      fin_cases s <;> first | exact absurd hs (by decide) | norm_num [u]
    rw [hlow, hupp]
    fin_cases r <;> norm_num [u]
  have hcnt3 : empiricalCount u (mcmcSpanTube u 3) = 4 := by
    rw [empiricalCount_eq_card]
    have hfilt : Finset.univ.filter (fun r : Fin 4 ↦ u r ∈ mcmcSpanTube u 3) = Finset.univ :=
      Finset.filter_eq_self.mpr fun r _ ↦ hmem3 r
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  have hcnt2 : empiricalCount u (mcmcSpanTube u 2) = 2 := by
    have hlow : mcmcTubeLower u 2 () = 0 := by
      have hne : (Finset.univ.filter (fun s : Fin 4 ↦ s.1 < 2)).Nonempty :=
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩
      rw [mcmcTubeLower_eq_inf' u hne]
      refine le_antisymm
        (Finset.inf'_le (fun s ↦ u s ()) (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by decide⟩))
        (Finset.le_inf' hne (fun s ↦ u s ()) fun s hs ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      fin_cases s <;> first | exact absurd hs (by decide) | norm_num [u]
    have hupp : mcmcTubeUpper u 2 () = 1 := by
      have hne : (Finset.univ.filter (fun s : Fin 4 ↦ s.1 < 2)).Nonempty :=
        ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩
      rw [mcmcTubeUpper_eq_sup' u hne]
      refine le_antisymm (Finset.sup'_le hne (fun s ↦ u s ()) fun s hs ↦ ?_)
        (Finset.le_sup' (fun s ↦ u s ()) (Finset.mem_filter.mpr ⟨Finset.mem_univ 1, by decide⟩))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      fin_cases s <;> first | exact absurd hs (by decide) | norm_num [u]
    rw [empiricalCount_eq_card]
    have hfilt : Finset.univ.filter (fun r : Fin 4 ↦ u r ∈ mcmcSpanTube u 2) = {0, 1} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_mcmcSpanTube_iff,
        Unique.forall_iff, PUnit.default_eq_unit, hlow, hupp, Finset.mem_insert,
        Finset.mem_singleton]
      fin_cases r <;> norm_num [u]
    rw [hfilt]
    decide
  have hst1 : preprintAlgCredibleTubesLoop u 3 1 = (1, 4, 2, 2) := by
    simp [preprintAlgCredibleTubesLoop, hcnt3, hcnt2]
  refine ⟨hsAlpha, ?_, ?_, ?_, ?_⟩
  · rw [hsAlpha, hst1]
  · rw [hsAlpha, hst1]; exact hcnt2
  · rw [hsAlpha, hst1, empiricalProb_def, hcnt2]
    norm_num
  · rw [hsAlpha]
    have hbis := (one_sub_le_empiricalProb_mcmcBisectionSearch (by decide : 0 < 4)
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1) u
      (steps := 2) (by norm_num)).2.1
    rw [show Nat.ceil ((1 - (1 / 4 : ℝ)) * ((4 : ℕ) : ℝ)) = 3 by norm_num] at hbis
    exact hbis

/-- Concrete Bayesian linear-Gaussian deconvolution and linear scale-space pushforward witness:
for `S₀ = I₂`, `G = I₂`, `γ = 1`, scale-space matrix `M = diag(1, 2)`, and data `y = (1, 0)`,
the Gibbs posterior equals `N((1/2, 0), (1/2) I₂)` and pushes forward under `M` to
`N((1/2, 0), diag(1/2, 2))`. -/
theorem deconv_gaussian_scaleSpace_witness :
    let S₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let G : Matrix (Fin 2) (Fin 2) ℝ := 1
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let y : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    S₀.PosDef ∧
      deconvPostCov S₀ G 1 = (2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      deconvPostMean S₀ G 1 y = !₂[1 / 2, 0] ∧
      (gibbsPosterior (multivariateGaussian 0 S₀)
          (gaussianMisfitPotential 1 G.toEuclideanLin y)).map M.toEuclideanLin =
        multivariateGaussian (M.toEuclideanLin (deconvPostMean S₀ G 1 y))
          (M * deconvPostCov S₀ G 1 * Mᵀ) := by
  dsimp only
  have hS₀ : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := Matrix.PosDef.one
  have hprec : deconvPostPrec (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 =
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [deconvPostPrec_def] <;> norm_num
  have hcov : deconvPostCov (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 =
      (2 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [deconvPostCov_def, hprec]
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hmean : deconvPostMean (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) 1
      !₂[1, 0] = !₂[1 / 2, 0] := by
    rw [deconvPostMean_def, hcov]
    ext i
    fin_cases i <;> simp [Matrix.toEuclideanLin]
  exact ⟨hS₀, hcov, hmean, map_linear_gibbsPosterior_deconvolution hS₀
    (1 : Matrix (Fin 2) (Fin 2) ℝ) _ one_pos !₂[1, 0]⟩

end EmpiricalMCMC

end Papers.arxiv_2307_15489

end

public section

namespace Papers.arxiv_2307_15489

section PosteriorSampleSorting

/-- Permutation of `Fin S` sorting MCMC samples `samples : Fin S → ℐ` in descending order of
their posterior density values `dens (samples s)`. -/
noncomputable def posteriorSamplePerm {S : ℕ} {ℐ : Type*} (dens : ℐ → ℝ)
    (samples : Fin S → ℐ) : Equiv.Perm (Fin S) :=
  Tuple.sort (fun s : Fin S ↦ OrderDual.toDual (dens (samples s)))

/-- Reordering `samples` by `Papers.«arxiv-2307.15489».posteriorSamplePerm` arranges posterior
density values `dens (samples (posteriorSamplePerm dens samples s))` in descending (`Antitone`)
order. -/
theorem antitone_posteriorSamplePerm {S : ℕ} {ℐ : Type*} (dens : ℐ → ℝ)
    (samples : Fin S → ℐ) :
    Antitone (fun s : Fin S ↦ dens (samples (posteriorSamplePerm dens samples s))) :=
  fun _ _ hab ↦ Tuple.monotone_sort (fun s : Fin S ↦ OrderDual.toDual (dens (samples s))) hab

/-- Permutation invariance of `Papers.«arxiv-2307.15489».empiricalCount`: reordering the sample
index tuple by any permutation `σ : Equiv.Perm (Fin S)` preserves the empirical count in `A`. -/
theorem empiricalCount_comp_equiv {S : ℕ} {ℐ : Type*} (samples : Fin S → ℐ)
    (σ : Equiv.Perm (Fin S)) (A : Set ℐ) :
    empiricalCount (samples ∘ σ) A = empiricalCount samples A := by
  classical
  rw [empiricalCount_eq_card, empiricalCount_eq_card]
  refine Finset.card_bij (fun s _ ↦ σ s)
    (fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩)
    (fun _ _ _ _ h ↦ σ.injective h)
    (fun s hs ↦ ⟨σ.symm s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.apply_symm_apply s⟩)
  simpa [Function.comp_apply] using (Finset.mem_filter.mp hs).2

/-- Permutation invariance of `Papers.«arxiv-2307.15489».empiricalProb`: reordering the sample
index tuple by any permutation `σ : Equiv.Perm (Fin S)` preserves the empirical probability of
`A`. -/
theorem empiricalProb_comp_equiv {S : ℕ} {ℐ : Type*} (samples : Fin S → ℐ)
    (σ : Equiv.Perm (Fin S)) (A : Set ℐ) :
    empiricalProb (samples ∘ σ) A = empiricalProb samples A := by
  rw [empiricalProb_def, empiricalProb_def, empiricalCount_comp_equiv]

private lemma empiricalProb_pushed_perm_eq {S : ℕ} {ℐ 𝒮 : Type*} (Φ : ℐ → 𝒮)
    (samples : Fin S → ℐ) (σ : Equiv.Perm (Fin S)) (T : Set 𝒮) :
    empiricalProb (fun s ↦ Φ (samples (σ s))) T = empiricalProb samples (Φ ⁻¹' T) := by
  have hpre : empiricalProb (fun s ↦ Φ (samples (σ s))) T =
      empiricalProb (samples ∘ σ) (Φ ⁻¹' T) := by
    classical
    rw [empiricalProb_def, empiricalProb_def, empiricalCount_eq_card, empiricalCount_eq_card]
    rfl
  rw [hpre, empiricalProb_comp_equiv]

/-- End-to-end MCMC credible scale-space tube constructed from unsorted posterior image samples
`samples : Fin S → ℐ`, posterior density function `dens : ℐ → ℝ`, discrete scale-space map
`Φ : ℐ → (ι → ℝ)`, credibility parameter `α`, and `steps` bisection iterations. -/
@[expose] noncomputable def mcmcCredibleTubeFromSamples {S : ℕ} {ℐ ι : Type*} (dens : ℐ → ℝ)
    (Φ : ℐ → (ι → ℝ)) (samples : Fin S → ℐ) (α : ℝ) (steps : ℕ) : Set (ι → ℝ) :=
  let σ := posteriorSamplePerm dens samples
  let u : Fin S → (ι → ℝ) := fun s ↦ Φ (samples (σ s))
  let sAlpha := Nat.ceil ((1 - α) * S)
  let k := mcmcBisectionSearch u sAlpha 1 sAlpha steps
  mcmcSpanTube u k

/-- Unfolding equation for `Papers.«arxiv-2307.15489».mcmcCredibleTubeFromSamples`. -/
theorem mcmcCredibleTubeFromSamples_def {S : ℕ} {ℐ ι : Type*} (dens : ℐ → ℝ)
    (Φ : ℐ → (ι → ℝ)) (samples : Fin S → ℐ) (α : ℝ) (steps : ℕ) :
    mcmcCredibleTubeFromSamples dens Φ samples α steps =
      let σ := posteriorSamplePerm dens samples
      let u : Fin S → (ι → ℝ) := fun s ↦ Φ (samples (σ s))
      let sAlpha := Nat.ceil ((1 - α) * S)
      let k := mcmcBisectionSearch u sAlpha 1 sAlpha steps
      mcmcSpanTube u k := rfl

/-- Full specification of `Papers.«arxiv-2307.15489».mcmcCredibleTubeFromSamples` for `0 < S`,
`0 < α < 1`, and `⌈(1 - α) S⌉ - 1 < 2 ^ steps`: `posteriorSamplePerm` orders posterior densities
descendingly, the returned tube achieves empirical pushforward probability at least `1 - α` on the
original unsorted samples, its bisection index `k ∈ [1, ⌈(1 - α) S⌉]` is minimal among `[1, k]`,
and its volume is at most that of the `⌈(1 - α) S⌉`-sample spanned tube. -/
theorem mcmcCredibleTubeFromSamples_spec {S : ℕ} (hS : 0 < S) {ℐ ι : Type*} [Fintype ι]
    (dens : ℐ → ℝ) (Φ : ℐ → (ι → ℝ)) (samples : Fin S → ℐ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {steps : ℕ} (hpow : Nat.ceil ((1 - α) * S) - 1 < 2 ^ steps) :
    Antitone (fun s ↦ dens (samples (posteriorSamplePerm dens samples s))) ∧
      1 - α ≤ empiricalProb samples
        (Φ ⁻¹' mcmcCredibleTubeFromSamples dens Φ samples α steps) ∧
      (let u := fun s ↦ Φ (samples (posteriorSamplePerm dens samples s))
      let sAlpha := Nat.ceil ((1 - α) * S)
      let k := mcmcBisectionSearch u sAlpha 1 sAlpha steps
      k ∈ Set.Icc 1 sAlpha ∧
        (∀ j, 1 ≤ j → j < k → empiricalProb samples (Φ ⁻¹' mcmcSpanTube u j) < 1 - α) ∧
        tubeVolume (mcmcTubeLower u k) (mcmcTubeUpper u k) ≤
          tubeVolume (mcmcTubeLower u sAlpha) (mcmcTubeUpper u sAlpha)) := by
  dsimp only
  set σ := posteriorSamplePerm dens samples
  set u : Fin S → (ι → ℝ) := fun s ↦ Φ (samples (σ s))
  set sAlpha := Nat.ceil ((1 - α) * S)
  set k := mcmcBisectionSearch u sAlpha 1 sAlpha steps
  obtain ⟨hk_mem, hprob, hmin, hvol⟩ :=
    one_sub_le_empiricalProb_mcmcBisectionSearch hS hα0 hα1 u hpow
  refine ⟨antitone_posteriorSamplePerm dens samples, ?_, hk_mem, ?_, hvol⟩
  · rw [mcmcCredibleTubeFromSamples_def]
    dsimp only
    rwa [← empiricalProb_pushed_perm_eq Φ samples σ]
  · intro j hj1 hj2
    rw [← empiricalProb_pushed_perm_eq Φ samples σ]
    exact hmin j hj1 hj2

end PosteriorSampleSorting

end Papers.arxiv_2307_15489
