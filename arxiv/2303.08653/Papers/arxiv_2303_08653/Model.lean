module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiafeng Chen,
   "On the robustness of posterior means", arXiv:2303.08653 (v2),
   https://arxiv.org/abs/2303.08653v2. Original paper copyright (c) 2023 Jiafeng Chen,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.TweedieFreeEnergy

import Mathlib.Analysis.Convex.Integral
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Normal Location Disagreement Model, Bayesian Disintegration, and Small-Noise Bounds

This module formalizes the scalar normal location model $X \mid \theta \sim \mathcal{N}(\theta,
\sigma^2)$ under prior disagreement between centered bounded-variance probability priors $G_0$ and
$G_1$ on $\mathbb{R}$. It defines the standing centered bounded-variance predicate
`IsCenteredVarLe`, the observation Markov kernel `normalLocationKernel`, the marginal observation
law `normalMarginalLaw`, the canonical regular conditional posterior kernel `normalPosteriorKernel`,
the posterior mean decision rule `normalPosteriorMean`, the Bayes risk under prior disagreement
`disagreementBayesRisk`, and the posterior-mean second moment `posteriorMeanSecondMoment`.

It proves exact joint-law disintegration and `condDistrib`/`condExp` identifications for all
$\sigma \in \mathbb{R}$, convolution and Lebesgue density representations with mutual absolute
continuity for $\sigma \neq 0$, Bayes optimality under prior agreement ($G_1 = G_0$), the inline
risk-to-second-moment reduction, Jensen's marginal density lower bound, Jiang's score-negentropy
bound, the pointwise Tweedie residual bound $(\mathbb{E}_{G_1}[\theta \mid X] - X)^2 \le X^2 + V$,
and the uniform small-noise second-moment bound $\mathbb{E}_{G_0}[\mathbb{E}_{G_1}[\theta \mid X]^2]
\le 6 V + 4 \sigma^2$.

## Main declarations

- `IsCenteredVarLe`: centered bounded-variance condition (`MemLp id 2 G`, `∫ θ, θ ∂G = 0`, and
  `variance id G ≤ V`).
- `normalLocationKernel`, `normalMarginalLaw`: normal location Markov channel
  $\theta \mapsto \mathcal{N}(\theta, \sigma^2)$ and marginal observation law.
- `normalPosteriorKernel`, `normalPosteriorMean`: canonical Bayesian posterior Markov kernel and
  posterior mean decision rule, with exact disintegration (`map_swap_compProd_normalLocationKernel`,
  `condDistrib_normalLocation`) and conditional-expectation identification
  (`normalPosteriorMean_ae_eq_condExp`).
- `disagreementBayesRisk`, `posteriorMeanSecondMoment`: Bayes risk $R(G_1, \sigma; G_0)$ under
  prior disagreement and posterior-mean second moment, with version-invariant `condDistrib` forms,
  random-variable bridges, Bayes optimality at $G_1 = G_0$ (`disagreementBayesRisk_self_le`), and
  risk-to-second-moment reductions (`disagreementBayesRisk_le_two_mul_add`,
  `disagreementBayesRisk_le_two_mul_var_add`).
- `gaussianSmoothedPDF_ge_of_isCenteredVarLe`, `inv_gaussianSmoothedPDF_le_of_isCenteredVarLe`:
  Jensen's marginal density lower bound and reciprocal upper bound.
- `sq_deriv_div_gaussianSmoothedPDF_le`, `sq_normalPosteriorMean_sub_le`,
  `posteriorMeanSecondMoment_le_six_mul_add_four_mul_sq`: Jiang's score inequality, pointwise
  Tweedie residual bound, and small-noise second-moment bound $6 V + 4 \sigma^2$.

## Source correspondence

- Standing prior assumptions, normal location channel, Bayes risk under disagreement, and inline
  second-moment reduction: `IsCenteredVarLe`, `normalLocationKernel`, `normalMarginalLaw`,
  `normalPosteriorKernel`, `normalPosteriorMean`, `disagreementBayesRisk`,
  `posteriorMeanSecondMoment`, `disagreementBayesRisk_self_le`,
  `disagreementBayesRisk_le_two_mul_add`, `disagreementBayesRisk_le_two_mul_var_add`.
- `\label{lemma:jensen_denom}` and `\label{eq:jensen_denom}`:
  `gaussianSmoothedPDF_ge_of_isCenteredVarLe`, `inv_gaussianSmoothedPDF_le_of_isCenteredVarLe`.
- `\label{lemma:bound_small_sigma}` (including Jiang's score bound and Tweedie's formula step):
  `sq_deriv_div_gaussianSmoothedPDF_le`, `sq_normalPosteriorMean_sub_le`,
  `sq_normalPosteriorMean_le`, `integrable_sq_normalPosteriorMean`,
  `posteriorMeanSecondMoment_le_six_mul_add_four_mul_sq`,
  `posteriorMeanSecondMoment_le_of_memLp`,
  `posteriorMeanSecondMoment_condDistrib_le_six_mul_add_four_mul_sq`,
  `disagreementBayesRisk_le_fourteen_mul_add_eight_mul_sq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_08653

open MeasureTheory Filter Set ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Real ProbabilityTheory Topology

/-! ### 1. Centered bounded-variance prior condition -/

section CenteredVarLe

/-- Standing prior condition stating that a Borel measure $G$ on $\mathbb{R}$ has finite second
moment (`MemLp id 2 G`), mean zero ($\int \theta\,\mathrm{d}G(\theta) = 0$), and variance at most
$V$ (`Var[id; G] ≤ V`). -/
def IsCenteredVarLe (G : Measure ℝ) (V : ℝ) : Prop :=
  MemLp id 2 G ∧ (∫ θ, θ ∂G = 0) ∧ variance id G ≤ V

/-- Unfolding equivalence for `IsCenteredVarLe`. -/
@[simp, grind =]
lemma isCenteredVarLe_iff {G : Measure ℝ} {V : ℝ} :
    IsCenteredVarLe G V ↔ MemLp id 2 G ∧ (∫ θ, θ ∂G = 0) ∧ variance id G ≤ V :=
  Iff.rfl

/-- Equivalent second-moment characterization of `IsCenteredVarLe` for any
Borel measure $G$ on $\mathbb{R}$. -/
lemma isCenteredVarLe_iff_integral_sq {G : Measure ℝ} {V : ℝ} :
    IsCenteredVarLe G V ↔
      Integrable (fun θ : ℝ ↦ θ ^ 2) G ∧ (∫ θ, θ ∂G = 0) ∧ (∫ θ, θ ^ 2 ∂G ≤ V) := by
  rw [isCenteredVarLe_iff]
  refine ⟨fun ⟨hlp, hm, hv⟩ ↦ ⟨hlp.integrable_sq, hm, ?_⟩, fun ⟨hsq, hm, hv⟩ ↦ ?_⟩
  · rwa [variance_of_integral_eq_zero measurable_id.aemeasurable hm] at hv
  · have hlp : MemLp id 2 G :=
      (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr hsq
    refine ⟨hlp, hm, ?_⟩
    rwa [variance_of_integral_eq_zero measurable_id.aemeasurable hm]

/-- Any variance bound $V$ witnessing `IsCenteredVarLe G V` is nonnegative. -/
lemma IsCenteredVarLe.nonneg {G : Measure ℝ} {V : ℝ} (h : IsCenteredVarLe G V) : 0 ≤ V :=
  (variance_nonneg id G).trans h.2.2

/-- Extraction of `MemLp id 2 G` from `IsCenteredVarLe G V`. -/
lemma IsCenteredVarLe.memLp_two {G : Measure ℝ} {V : ℝ} (h : IsCenteredVarLe G V) :
    MemLp id 2 G :=
  h.1

/-- Extraction of the zero-mean property $\int \theta\,\mathrm{d}G(\theta) = 0$ from
`IsCenteredVarLe G V`. -/
lemma IsCenteredVarLe.integral_eq_zero {G : Measure ℝ} {V : ℝ} (h : IsCenteredVarLe G V) :
    ∫ θ, θ ∂G = 0 :=
  h.2.1

/-- Extraction of the variance bound `variance id G ≤ V` from `IsCenteredVarLe G V`. -/
lemma IsCenteredVarLe.variance_le {G : Measure ℝ} {V : ℝ} (h : IsCenteredVarLe G V) :
    variance id G ≤ V :=
  h.2.2

/-- First-moment integrability of a finite measure satisfying `IsCenteredVarLe G V`. -/
lemma IsCenteredVarLe.integrable_id {G : Measure ℝ} [IsFiniteMeasure G] {V : ℝ}
    (h : IsCenteredVarLe G V) : Integrable (fun θ : ℝ ↦ θ) G :=
  h.1.integrable one_le_two

/-- Second-moment integrability under `IsCenteredVarLe G V`. -/
lemma IsCenteredVarLe.integrable_sq {G : Measure ℝ} {V : ℝ} (h : IsCenteredVarLe G V) :
    Integrable (fun θ : ℝ ↦ θ ^ 2) G :=
  h.1.integrable_sq

/-- Under `IsCenteredVarLe G V`, $\int \theta^2\,\mathrm{d}G(\theta) \le V$. -/
lemma IsCenteredVarLe.integral_sq_le {G : Measure ℝ} {V : ℝ}
    (h : IsCenteredVarLe G V) : ∫ θ, θ ^ 2 ∂G ≤ V :=
  (isCenteredVarLe_iff_integral_sq.mp h).2.2

/-- Monotonicity of `IsCenteredVarLe G V` in the variance bound $V$. -/
lemma IsCenteredVarLe.mono {G : Measure ℝ} {V₁ V₂ : ℝ} (h : IsCenteredVarLe G V₁)
    (hV : V₁ ≤ V₂) : IsCenteredVarLe G V₂ :=
  ⟨h.1, h.2.1, h.2.2.trans hV⟩

/-- First absolute moment bound $\int |\theta|\,\mathrm{d}G(\theta) \le \sqrt{V}$ for any
probability measure $G$ satisfying `IsCenteredVarLe G V`. -/
lemma IsCenteredVarLe.integral_abs_le_sqrt {G : Measure ℝ} [IsProbabilityMeasure G] {V : ℝ}
    (h : IsCenteredVarLe G V) : ∫ θ, |θ| ∂G ≤ Real.sqrt V := by
  have habs_int : Integrable (fun θ : ℝ ↦ |θ|) G := h.integrable_id.abs
  have hjensen : (∫ θ, |θ| ∂G) ^ 2 ≤ ∫ θ, |θ| ^ 2 ∂G := by
    have hc : ConvexOn ℝ (Set.Ici 0) (fun u : ℝ ↦ u ^ 2) := convexOn_pow 2
    simpa [Function.comp_def] using hc.map_integral_le
      (continuous_pow 2).continuousOn isClosed_Ici
      (ae_of_all G fun θ ↦ abs_nonneg θ) habs_int
      (h.integrable_sq.congr (ae_of_all G fun θ ↦ (sq_abs θ).symm))
  have hsq : ∫ θ, |θ| ^ 2 ∂G ≤ V := by
    simpa only [sq_abs] using h.integral_sq_le
  exact Real.le_sqrt_of_sq_le (hjensen.trans hsq)

/-- Negation pushforward preserves `IsCenteredVarLe`: if $G$ is a probability measure with mean zero
and variance at most $V$, then $G \circ (-\cdot)^{-1}$ also has mean zero and variance at most $V$.
-/
lemma IsCenteredVarLe.map_neg {G : Measure ℝ} [IsProbabilityMeasure G] {V : ℝ}
    (h : IsCenteredVarLe G V) : IsCenteredVarLe (G.map Neg.neg) V := by
  have : IsProbabilityMeasure (G.map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  rw [isCenteredVarLe_iff_integral_sq]
  refine ⟨?_, ?_, ?_⟩
  · rw [integrable_map_measure (Continuous.measurable (by fun_prop)).aestronglyMeasurable
      measurable_neg.aemeasurable]
    exact h.integrable_sq.congr (ae_of_all G fun θ ↦ (neg_sq θ).symm)
  · rw [integral_map measurable_neg.aemeasurable (f := fun θ : ℝ ↦ θ)
      measurable_id.aestronglyMeasurable, integral_neg, h.integral_eq_zero, neg_zero]
  · rw [integral_map measurable_neg.aemeasurable (f := fun θ : ℝ ↦ θ ^ 2)
      (Continuous.measurable (by fun_prop)).aestronglyMeasurable]
    simpa [Function.comp_def] using h.integral_sq_le

/-- A centered Gaussian distribution $\mathcal{N}(0, v)$ satisfies `IsCenteredVarLe` whenever
$v \le V$. -/
lemma isCenteredVarLe_gaussianReal {v : ℝ≥0} {V : ℝ} (hv : (v : ℝ) ≤ V) :
    IsCenteredVarLe (gaussianReal 0 v) V :=
  ⟨memLp_id_gaussianReal 2, by simp, by simpa using hv⟩

end CenteredVarLe

/-! ### 2. Normal location observation channel and marginal law -/

section NormalLocationChannel

/-- Normal location Markov kernel $\theta \mapsto \mathcal{N}(\theta, \sigma^2)$ on $\mathbb{R}$,
reducing to the deterministic Dirac kernel $\theta \mapsto \delta_\theta$ at $\sigma = 0$. -/
noncomputable def normalLocationKernel (σ : ℝ) : Kernel ℝ ℝ where
  toFun θ := gaussianReal θ (σ ^ 2).toNNReal
  measurable' := measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)

/-- Unfolding equation for `normalLocationKernel`. -/
lemma normalLocationKernel_def (σ : ℝ) :
    (normalLocationKernel σ : ℝ → Measure ℝ) = fun θ ↦ gaussianReal θ (σ ^ 2).toNNReal := by
  rfl

/-- Evaluation of `normalLocationKernel` at location parameter $\theta$. -/
@[simp, grind =]
lemma normalLocationKernel_apply (σ θ : ℝ) :
    normalLocationKernel σ θ = gaussianReal θ (σ ^ 2).toNNReal := by
  rfl

/-- Sign invariance of `normalLocationKernel` in the noise scale $\sigma$. -/
@[simp, grind =]
lemma normalLocationKernel_neg (σ : ℝ) :
    normalLocationKernel (-σ) = normalLocationKernel σ := by
  ext θ
  simp

/-- At $\sigma = 0$, `normalLocationKernel` coincides with the deterministic
identity kernel. -/
@[simp, grind =]
lemma normalLocationKernel_zero :
    normalLocationKernel 0 = Kernel.deterministic id measurable_id := by
  ext θ
  simp [Kernel.deterministic_apply]

/-- For every $\sigma \in \mathbb{R}$, `normalLocationKernel` is a Markov kernel.
-/
instance instIsMarkovKernelNormalLocationKernel (σ : ℝ) :
    IsMarkovKernel (normalLocationKernel σ) where
  isProbabilityMeasure θ := by
    rw [normalLocationKernel_apply]
    infer_instance

/-- Marginal observation law of $X$ under prior $\theta \sim G$ and likelihood
$X \mid \theta \sim \mathcal{N}(\theta, \sigma^2)$, defined as the second marginal of the joint
law `G ⊗ₘ normalLocationKernel σ`. -/
noncomputable def normalMarginalLaw (G : Measure ℝ) (σ : ℝ) : Measure ℝ :=
  (G ⊗ₘ normalLocationKernel σ).snd

/-- Unfolding equation for `normalMarginalLaw`. -/
lemma normalMarginalLaw_def (G : Measure ℝ) (σ : ℝ) :
    normalMarginalLaw G σ = (G ⊗ₘ normalLocationKernel σ).snd := by
  rfl

/-- Under a probability prior $G$, `normalMarginalLaw` is a probability measure
for every $\sigma \in \mathbb{R}$. -/
instance instIsProbabilityMeasureNormalMarginalLaw (G : Measure ℝ) [IsProbabilityMeasure G]
    (σ : ℝ) : IsProbabilityMeasure (normalMarginalLaw G σ) := by
  rw [normalMarginalLaw_def]
  infer_instance

/-- `normalMarginalLaw` vanishes under the zero measure. -/
@[simp, grind =]
lemma normalMarginalLaw_zero_measure (σ : ℝ) :
    normalMarginalLaw 0 σ = 0 := by
  simp [normalMarginalLaw_def]

/-- Sign invariance of `normalMarginalLaw` in $\sigma$. -/
@[simp, grind =]
lemma normalMarginalLaw_neg (G : Measure ℝ) (σ : ℝ) :
    normalMarginalLaw G (-σ) = normalMarginalLaw G σ := by
  simp [normalMarginalLaw_def]

/-- Kernel-composition representation of `normalMarginalLaw` for an s-finite
prior $G$. -/
lemma normalMarginalLaw_eq_comp (G : Measure ℝ) [SFinite G] (σ : ℝ) :
    normalMarginalLaw G σ = normalLocationKernel σ ∘ₘ G := by
  rw [normalMarginalLaw_def, Measure.snd_compProd]

/-- Monadic `Measure.bind` representation of `normalMarginalLaw` for an s-finite
prior $G$. -/
lemma normalMarginalLaw_eq_bind (G : Measure ℝ) [SFinite G] (σ : ℝ) :
    normalMarginalLaw G σ = G.bind (fun θ ↦ gaussianReal θ (σ ^ 2).toNNReal) :=
  normalMarginalLaw_eq_comp G σ

/-- At $\sigma = 0$, the marginal observation law of an s-finite prior $G$ equals $G$. -/
@[simp, grind =]
lemma normalMarginalLaw_zero (G : Measure ℝ) [SFinite G] :
    normalMarginalLaw G 0 = G := by
  rw [normalMarginalLaw_eq_comp, normalLocationKernel_zero, Measure.deterministic_comp_eq_map,
    Measure.map_id]

/-- Additive convolution representation $X \sim G \star \mathcal{N}(0, \sigma^2)$ of
`normalMarginalLaw` for an s-finite prior $G$ and all $\sigma \in \mathbb{R}$. -/
theorem normalMarginalLaw_eq_conv (G : Measure ℝ) [SFinite G] (σ : ℝ) :
    normalMarginalLaw G σ = G ∗ gaussianReal 0 (σ ^ 2).toNNReal := by
  ext s hs
  rw [normalMarginalLaw_eq_comp, Measure.bind_apply hs (normalLocationKernel σ).aemeasurable,
    Measure.conv, Measure.map_apply measurable_add hs,
    Measure.prod_apply (measurable_add hs)]
  refine lintegral_congr fun θ ↦ ?_
  have hmap : (gaussianReal 0 (σ ^ 2).toNNReal).map (θ + ·) = gaussianReal θ (σ ^ 2).toNNReal := by
    simpa using gaussianReal_map_const_add (μ := 0) (v := (σ ^ 2).toNNReal) θ
  rw [normalLocationKernel_apply, ← hmap, Measure.map_apply (measurable_const_add θ) hs]
  rfl

/-- Commuted convolution representation $X \sim \mathcal{N}(0, \sigma^2) \star G$ matching the
additive Gaussian smoothing convention. -/
theorem normalMarginalLaw_eq_gaussianReal_conv (G : Measure ℝ) [SFinite G] (σ : ℝ) :
    normalMarginalLaw G σ = gaussianReal 0 (σ ^ 2).toNNReal ∗ G := by
  rw [normalMarginalLaw_eq_conv, Measure.conv_comm]

/-- Negation equivariance of `normalMarginalLaw`: pushing an s-finite prior $G$
forward by negation pushes the marginal observation law forward by negation. -/
theorem normalMarginalLaw_map_neg (G : Measure ℝ) [SFinite G] (σ : ℝ) :
    normalMarginalLaw (G.map Neg.neg) σ = (normalMarginalLaw G σ).map Neg.neg := by
  rw [normalMarginalLaw_eq_conv, normalMarginalLaw_eq_conv]
  let L : ℝ →L[ℝ] ℝ := -(ContinuousLinearMap.id ℝ ℝ)
  have hL : (G ∗ gaussianReal 0 (σ ^ 2).toNNReal).map L =
      (G.map L) ∗ ((gaussianReal 0 (σ ^ 2).toNNReal).map L) :=
    Measure.map_conv_continuousLinearMap L
  have hcoe : (L : ℝ → ℝ) = Neg.neg := funext fun x ↦ by simp [L]
  rw [hcoe] at hL
  rw [hL]
  congr 1
  exact ((gaussianReal_map_neg (μ := 0) (v := (σ ^ 2).toNNReal)).trans (by simp)).symm

/-- For any finite measure $G$ on $\mathbb{R}$ and nonzero noise $\sigma \neq 0$, the marginal
observation law `normalMarginalLaw G σ` has Lebesgue density `gaussianSmoothedPDF G (σ ^ 2)`. -/
theorem normalMarginalLaw_eq_withDensity (G : Measure ℝ) [IsFiniteMeasure G] {σ : ℝ}
    (hσ : σ ≠ 0) :
    normalMarginalLaw G σ =
      volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianSmoothedPDF G (σ ^ 2) x)) := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hv : (σ ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hσ2).ne'
  ext s hs
  rw [normalMarginalLaw_eq_comp, Measure.bind_apply hs (normalLocationKernel σ).aemeasurable,
    withDensity_apply _ hs]
  have h_lhs : (∫⁻ θ, normalLocationKernel σ θ s ∂G) =
      ∫⁻ θ, ∫⁻ x in s, ENNReal.ofReal (gaussianPDFReal θ (σ ^ 2).toNNReal x) ∂volume ∂G := by
    refine lintegral_congr fun θ ↦ ?_
    rw [normalLocationKernel_apply, gaussianReal_apply θ hv s, gaussianPDF_def]
  rw [h_lhs]
  have hm : Measurable (Function.uncurry fun θ x ↦
      ENNReal.ofReal (gaussianPDFReal θ (σ ^ 2).toNNReal x)) := by
    have h1 : Measurable (fun p : ℝ × ℝ ↦ gaussianPDFReal p.1 (σ ^ 2).toNNReal p.2) := by
      simp only [gaussianPDFReal_def]
      fun_prop
    exact h1.ennreal_ofReal
  rw [lintegral_lintegral_swap (μ := G) (ν := volume.restrict s) hm.aemeasurable]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  rw [gaussianSmoothedPDF_def,
    ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal_left G hσ2 x)
      (ae_of_all G fun θ ↦ gaussianPDFReal_nonneg θ (σ ^ 2).toNNReal x)]

/-- For $\sigma \neq 0$ and any finite measure $G$, `normalMarginalLaw G σ` is absolutely continuous
with respect to Lebesgue measure. -/
theorem normalMarginalLaw_absolutelyContinuous_volume (G : Measure ℝ) [IsFiniteMeasure G] {σ : ℝ}
    (hσ : σ ≠ 0) : normalMarginalLaw G σ ≪ volume := by
  rw [normalMarginalLaw_eq_withDensity G hσ]
  exact withDensity_absolutelyContinuous _ _

/-- For $\sigma \neq 0$ and any probability measure $G$, Lebesgue measure is absolutely continuous
with respect to `normalMarginalLaw G σ`. -/
theorem volume_absolutelyContinuous_normalMarginalLaw (G : Measure ℝ) [IsProbabilityMeasure G]
    {σ : ℝ} (hσ : σ ≠ 0) : volume ≪ normalMarginalLaw G σ := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hm : Measurable (gaussianSmoothedPDF G (σ ^ 2)) :=
    (continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_gaussianSmoothedPDF G hσ2 x).continuousAt).measurable
  rw [normalMarginalLaw_eq_withDensity G hσ]
  refine withDensity_absolutelyContinuous' hm.ennreal_ofReal.aemeasurable ?_
  exact ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (gaussianSmoothedPDF_pos G hσ2 x)).ne'

/-- Mutual absolute continuity between `normalMarginalLaw G₀ σ` and `normalMarginalLaw G₁ σ` for
any finite measure $G_0$, probability measure $G_1$, and nonzero noise $\sigma \neq 0$. -/
theorem normalMarginalLaw_absolutelyContinuous (G₀ G₁ : Measure ℝ) [IsFiniteMeasure G₀]
    [IsProbabilityMeasure G₁] {σ : ℝ} (hσ : σ ≠ 0) :
    normalMarginalLaw G₀ σ ≪ normalMarginalLaw G₁ σ :=
  (normalMarginalLaw_absolutelyContinuous_volume G₀ hσ).trans
    (volume_absolutelyContinuous_normalMarginalLaw G₁ hσ)

/-- Bochner integral representation of expectations under `normalMarginalLaw G σ` via
`gaussianSmoothedPDF` when $\sigma \neq 0$. -/
theorem integral_normalMarginalLaw_of_ne_zero (G : Measure ℝ) [IsFiniteMeasure G] {σ : ℝ}
    (hσ : σ ≠ 0) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) :
    ∫ x, g x ∂normalMarginalLaw G σ = ∫ x, gaussianSmoothedPDF G (σ ^ 2) x • g x := by
  have hm : Measurable (fun x ↦ ENNReal.ofReal (gaussianSmoothedPDF G (σ ^ 2) x)) := by
    have h_meas : Measurable (gaussianSmoothedPDF G (σ ^ 2)) := by
      have h_eq : gaussianSmoothedPDF G (σ ^ 2) =
          fun x ↦ ∫ θ, gaussianPDFReal θ (σ ^ 2).toNNReal x ∂G :=
        funext (gaussianSmoothedPDF_def G (σ ^ 2))
      rw [h_eq]
      exact (StronglyMeasurable.integral_prod_right' (ν := G)
        (f := fun p : ℝ × ℝ ↦ gaussianPDFReal p.2 (σ ^ 2).toNNReal p.1)
        (Continuous.stronglyMeasurable (by simp only [gaussianPDFReal_def]; fun_prop))).measurable
    exact h_meas.ennreal_ofReal
  rw [normalMarginalLaw_eq_withDensity G hσ,
    integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have hnn : 0 ≤ gaussianSmoothedPDF G (σ ^ 2) x :=
    integral_nonneg fun θ ↦ gaussianPDFReal_nonneg θ (σ ^ 2).toNNReal x
  rw [ENNReal.toReal_ofReal hnn]

/-- Scalar expectation formula under `normalMarginalLaw G σ` when $\sigma \neq 0$. -/
theorem integral_real_normalMarginalLaw_of_ne_zero (G : Measure ℝ) [IsFiniteMeasure G] {σ : ℝ}
    (hσ : σ ≠ 0) (g : ℝ → ℝ) :
    ∫ x, g x ∂normalMarginalLaw G σ = ∫ x, g x * gaussianSmoothedPDF G (σ ^ 2) x := by
  rw [integral_normalMarginalLaw_of_ne_zero G hσ g]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]

/-- Second-moment integrability of the observation $X$ under `normalMarginalLaw G σ` for all
$\sigma \in \mathbb{R}$ when `MemLp id 2 G`. -/
theorem integrable_sq_normalMarginalLaw (G : Measure ℝ) [IsProbabilityMeasure G]
    (hG : MemLp id 2 G) (σ : ℝ) :
    Integrable (fun x : ℝ ↦ x ^ 2) (normalMarginalLaw G σ) := by
  by_cases hσ : σ = 0
  · subst hσ
    simpa using hG.integrable_sq
  · have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
    have hm : Measurable (fun x ↦ ENNReal.ofReal (gaussianSmoothedPDF G (σ ^ 2) x)) :=
      (continuous_iff_continuousAt.mpr fun x ↦
        (hasDerivAt_gaussianSmoothedPDF G hσ2 x).continuousAt).measurable.ennreal_ofReal
    rw [normalMarginalLaw_eq_withDensity G hσ,
      integrable_withDensity_iff_integrable_smul₀' hm.aemeasurable
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine (integrable_sq_mul_gaussianSmoothedPDF G hG hσ2).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (gaussianSmoothedPDF_pos G hσ2 x).le, smul_eq_mul, mul_comm]

/-- Exact marginal second-moment identity
$\int x^2\,\mathrm{d}(\mathrm{normalMarginalLaw}\;G\;\sigma)(x) =
\int \theta^2\,\mathrm{d}G(\theta) + \sigma^2$ valid for all $\sigma \in \mathbb{R}$ (including
$\sigma = 0$). -/
theorem integral_sq_normalMarginalLaw (G : Measure ℝ) [IsProbabilityMeasure G]
    (hG : MemLp id 2 G) (σ : ℝ) :
    ∫ x, x ^ 2 ∂normalMarginalLaw G σ = (∫ θ, θ ^ 2 ∂G) + σ ^ 2 := by
  by_cases hσ : σ = 0
  · subst hσ
    simp
  · rw [integral_real_normalMarginalLaw_of_ne_zero G hσ (fun x ↦ x ^ 2),
      integral_sq_mul_gaussianSmoothedPDF G hG (sq_pos_of_ne_zero hσ)]

end NormalLocationChannel

/-! ### 3. Bayesian posterior kernel, disintegration, and posterior mean -/

section BayesianPosteriorAndDisintegration

/-- Measurability of the exponentially tilted normal-location posterior family
$x \mapsto \mathrm{tiltedPosterior}\;G\;(\sigma^2)^{-1}\;(x / \sigma^2)$ in the Giry measurable
space on `Measure ℝ`. -/
lemma measurable_tiltedPosterior_normal (G : Measure ℝ) {σ : ℝ} :
    Measurable (fun x : ℝ ↦ tiltedPosterior G (σ ^ 2)⁻¹ (x / σ ^ 2)) := by
  classical
  by_cases hG : SFinite G
  · refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp_rw [tiltedPosterior_def, MeasureTheory.tilted_apply' G _ hs]
    have hZ_meas : Measurable (fun x : ℝ ↦
        ∫ θ, Real.exp ((x / σ ^ 2) * θ - (σ ^ 2)⁻¹ * θ ^ 2 / 2) ∂G) :=
      (StronglyMeasurable.integral_prod_right' (ν := G)
        (f := fun p : ℝ × ℝ ↦ Real.exp ((p.1 / σ ^ 2) * p.2 - (σ ^ 2)⁻¹ * p.2 ^ 2 / 2))
        (Continuous.stronglyMeasurable (by fun_prop))).measurable
    have h_uncurry : Measurable (Function.uncurry fun x θ : ℝ ↦
        ENNReal.ofReal (Real.exp ((x / σ ^ 2) * θ - (σ ^ 2)⁻¹ * θ ^ 2 / 2) /
          ∫ u, Real.exp ((x / σ ^ 2) * u - (σ ^ 2)⁻¹ * u ^ 2 / 2) ∂G)) := by
      have hnum : Measurable (fun p : ℝ × ℝ ↦
          Real.exp ((p.1 / σ ^ 2) * p.2 - (σ ^ 2)⁻¹ * p.2 ^ 2 / 2)) :=
        Continuous.measurable (by fun_prop)
      exact (hnum.div (hZ_meas.comp measurable_fst)).ennreal_ofReal
    exact h_uncurry.lintegral_prod_right
  · refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    by_cases hσ : σ = 0
    · subst hσ
      have hconst : (fun x : ℝ ↦ tiltedPosterior G ((0 : ℝ) ^ 2)⁻¹ (x / (0 : ℝ) ^ 2) s) =
          fun _ ↦ ((G Set.univ)⁻¹ • G) s := by
        ext x
        simp [tiltedPosterior_def]
      rw [hconst]
      exact measurable_const
    · have hn : ∀ x : ℝ,
          ¬ Integrable (fun θ ↦ Real.exp ((x / σ ^ 2) * θ - (σ ^ 2)⁻¹ * θ ^ 2 / 2)) G := by
        intro x hint
        apply hG
        let g : ℝ → ℝ := fun θ ↦ (x / σ ^ 2) * θ - (σ ^ 2)⁻¹ * θ ^ 2 / 2
        have hg_meas : Measurable g := Continuous.measurable (by dsimp [g]; fun_prop)
        have hng_meas : Measurable (fun θ ↦ -g θ) := hg_meas.neg
        have hfin : IsFiniteMeasure (G.withDensity fun θ ↦ ENNReal.ofReal (Real.exp (g θ))) := by
          refine isFiniteMeasure_withDensity ?_
          rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
          exact ENNReal.ofReal_ne_top
        have heq : G = (G.withDensity fun θ ↦ ENNReal.ofReal (Real.exp (g θ))).withDensity
            (fun θ ↦ ENNReal.ofReal (Real.exp (-g θ))) := by
          ext t ht
          rw [withDensity_apply _ ht, setLIntegral_withDensity_eq_setLIntegral_mul _
            hg_meas.exp.ennreal_ofReal hng_meas.exp.ennreal_ofReal ht]
          have h1 : (fun θ : ℝ ↦ ENNReal.ofReal (Real.exp (g θ))) *
              (fun θ : ℝ ↦ ENNReal.ofReal (Real.exp (-g θ))) = 1 := by
            ext θ
            simp only [Pi.mul_apply, Pi.one_apply]
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel,
              Real.exp_zero, ENNReal.ofReal_one]
          rw [h1]
          simp
        rw [heq]
        infer_instance
      have hzero : (fun x : ℝ ↦ tiltedPosterior G (σ ^ 2)⁻¹ (x / σ ^ 2) s) = fun _ ↦ 0 := by
        ext x
        rw [tiltedPosterior_def, MeasureTheory.tilted_of_not_integrable (hn x), FunLike.coe_zero,
          Pi.zero_apply]
      rw [hzero]
      exact measurable_const

/-- Canonical regular conditional posterior kernel of $\theta \mid X = x$ under prior $G$ and
likelihood $X \mid \theta \sim \mathcal{N}(\theta, \sigma^2)$: equal to $\delta_x$ when
$\sigma = 0$ and to the exponentially tilted posterior `tiltedPosterior G (σ ^ 2)⁻¹ (x / σ ^ 2)`
when $\sigma \neq 0$. -/
noncomputable def normalPosteriorKernel (G : Measure ℝ) (σ : ℝ) : Kernel ℝ ℝ :=
  if σ = 0 then Kernel.deterministic id measurable_id
  else
    { toFun := fun x ↦ tiltedPosterior G (σ ^ 2)⁻¹ (x / σ ^ 2)
      measurable' := measurable_tiltedPosterior_normal G }

/-- Unfolding equation for `normalPosteriorKernel`. -/
lemma normalPosteriorKernel_def (G : Measure ℝ) (σ : ℝ) :
    (normalPosteriorKernel G σ : ℝ → Measure ℝ) =
      fun x ↦ if σ = 0 then Measure.dirac x else tiltedPosterior G (σ ^ 2)⁻¹ (x / σ ^ 2) := by
  ext x
  by_cases hσ : σ = 0 <;> simp [normalPosteriorKernel, hσ, Kernel.deterministic_apply]

/-- Pointwise unfolding of `normalPosteriorKernel`. -/
lemma normalPosteriorKernel_apply (G : Measure ℝ) (σ x : ℝ) :
    normalPosteriorKernel G σ x =
      if σ = 0 then Measure.dirac x else tiltedPosterior G (σ ^ 2)⁻¹ (x / σ ^ 2) :=
  congr_fun (normalPosteriorKernel_def G σ) x

/-- At $\sigma = 0$, `normalPosteriorKernel G 0` is the deterministic identity kernel. -/
@[simp, grind =]
lemma normalPosteriorKernel_zero_sigma (G : Measure ℝ) :
    normalPosteriorKernel G 0 = Kernel.deterministic id measurable_id := by
  simp [normalPosteriorKernel]

/-- Pointwise evaluation of `normalPosteriorKernel G 0` at $x$. -/
lemma normalPosteriorKernel_zero_sigma_apply (G : Measure ℝ) (x : ℝ) :
    normalPosteriorKernel G 0 x = Measure.dirac x := by
  simp [normalPosteriorKernel_zero_sigma, Kernel.deterministic_apply]

/-- Pointwise evaluation of `normalPosteriorKernel G σ` when $\sigma \neq 0$. -/
lemma normalPosteriorKernel_of_ne_zero (G : Measure ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x : ℝ) :
    normalPosteriorKernel G σ x = tiltedPosterior G (σ ^ 2)⁻¹ (x / σ ^ 2) := by
  rw [normalPosteriorKernel_apply, ite_eq_right hσ]

/-- Sign invariance of `normalPosteriorKernel` in $\sigma$. -/
@[simp, grind =]
lemma normalPosteriorKernel_neg_sigma (G : Measure ℝ) (σ : ℝ) :
    normalPosteriorKernel G (-σ) = normalPosteriorKernel G σ := by
  ext x
  by_cases hσ : σ = 0 <;> simp [normalPosteriorKernel_apply, hσ]

/-- Under any nonzero finite prior $G$, `normalPosteriorKernel G σ` is a Markov kernel for every
$\sigma \in \mathbb{R}$. -/
instance instIsMarkovKernelNormalPosteriorKernel (G : Measure ℝ) [IsFiniteMeasure G] [NeZero G]
    (σ : ℝ) : IsMarkovKernel (normalPosteriorKernel G σ) where
  isProbabilityMeasure x := by
    by_cases hσ : σ = 0
    · subst hσ
      rw [normalPosteriorKernel_zero_sigma_apply]
      infer_instance
    · rw [normalPosteriorKernel_of_ne_zero G hσ x]
      exact isProbabilityMeasure_tiltedPosterior G (inv_pos.mpr (sq_pos_of_ne_zero hσ)) (x / σ ^ 2)

/-- Exact Bayes joint-law disintegration for all $\sigma \in \mathbb{R}$: swapping coordinates of
the forward joint law `G ⊗ₘ normalLocationKernel σ` equals the marginal-posterior composition
product `normalMarginalLaw G σ ⊗ₘ normalPosteriorKernel G σ`. -/
theorem map_swap_compProd_normalLocationKernel (G : Measure ℝ) [IsProbabilityMeasure G] (σ : ℝ) :
    (G ⊗ₘ normalLocationKernel σ).map Prod.swap =
      normalMarginalLaw G σ ⊗ₘ normalPosteriorKernel G σ := by
  by_cases hσ : σ = 0
  · subst hσ
    rw [normalLocationKernel_zero, normalMarginalLaw_zero, normalPosteriorKernel_zero_sigma]
    calc (G ⊗ₘ Kernel.deterministic id measurable_id).map Prod.swap
        = (G.map (fun a ↦ (a, id a))).map Prod.swap := by rw [Measure.compProd_deterministic]
      _ = G.map (fun a ↦ (a, id a)) := by
          rw [Measure.map_map measurable_swap ((measurable_id' : Measurable fun a : ℝ ↦ a).prodMk
            measurable_id)]
          rfl
      _ = G ⊗ₘ Kernel.deterministic id measurable_id := (Measure.compProd_deterministic _).symm
  · have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
    have hσ2_inv : 0 < (σ ^ 2)⁻¹ := inv_pos.mpr hσ2
    have hv : (σ ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hσ2).ne'
    ext s hs
    rw [Measure.map_apply measurable_swap hs,
      Measure.compProd_apply (measurable_swap hs),
      Measure.compProd_apply hs,
      normalMarginalLaw_eq_withDensity G hσ]
    have hm_q : Measurable (fun x ↦ ENNReal.ofReal (gaussianSmoothedPDF G (σ ^ 2) x)) :=
      (continuous_iff_continuousAt.mpr fun x ↦
        (hasDerivAt_gaussianSmoothedPDF G hσ2 x).continuousAt).measurable.ennreal_ofReal
    rw [lintegral_withDensity_eq_lintegral_mul _ hm_q
      (Kernel.measurable_kernel_prodMk_left hs)]
    have h_lhs : (∫⁻ θ, normalLocationKernel σ θ (Prod.mk θ ⁻¹' (Prod.swap ⁻¹' s)) ∂G) =
        ∫⁻ θ, ∫⁻ x, s.indicator
          (fun p : ℝ × ℝ ↦ ENNReal.ofReal (gaussianPDFReal θ (σ ^ 2).toNNReal p.1)) (x, θ)
          ∂volume ∂G := by
      refine lintegral_congr fun θ ↦ ?_
      have hsec : MeasurableSet (Prod.mk θ ⁻¹' (Prod.swap ⁻¹' s)) :=
        measurable_prodMk_left (measurable_swap hs)
      rw [normalLocationKernel_apply, gaussianReal_apply θ hv _,
        ← lintegral_indicator hsec]
      refine lintegral_congr fun x ↦ ?_
      by_cases hmem : (x, θ) ∈ s <;> simp [hmem, gaussianPDF_def]
    rw [h_lhs]
    have hm_ind : Measurable (Function.uncurry fun θ x : ℝ ↦
        s.indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal (gaussianPDFReal θ (σ ^ 2).toNNReal p.1))
          (x, θ)) := by
      have h1 : Measurable (fun p : ℝ × ℝ ↦
          ENNReal.ofReal (gaussianPDFReal p.1 (σ ^ 2).toNNReal p.2)) := by
        simp only [gaussianPDFReal_def]
        exact (Continuous.measurable (by fun_prop)).ennreal_ofReal
      exact Measurable.ite (measurable_swap hs) h1 measurable_const
    rw [lintegral_lintegral_swap hm_ind.aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    simp only [Pi.mul_apply]
    have hsx : MeasurableSet (Prod.mk x ⁻¹' s) := measurable_prodMk_left hs
    rw [normalPosteriorKernel_of_ne_zero G hσ x, tiltedPosterior_def,
      MeasureTheory.tilted_apply' G _ hsx, ← lintegral_indicator hsx]
    have hq_pos : 0 < gaussianSmoothedPDF G (σ ^ 2) x := gaussianSmoothedPDF_pos G hσ2 x
    rw [← lintegral_const_mul _
      (((Continuous.measurable (by fun_prop)).div_const _).ennreal_ofReal.indicator hsx)]
    refine lintegral_congr fun θ ↦ ?_
    by_cases hmem : (x, θ) ∈ s
    · have hmem' : θ ∈ Prod.mk x ⁻¹' s := hmem
      simp only [hmem, indicator_of_mem, hmem']
      rw [← ENNReal.ofReal_mul hq_pos.le,
        gaussianSmoothedPDF_eq_mul_tiltedPartitionZ G hσ2 x,
        tiltedPartitionZ_def]
      congr 1
      have hZ_pos : 0 < ∫ u, Real.exp (x / σ ^ 2 * u - (σ ^ 2)⁻¹ * u ^ 2 / 2) ∂G :=
        tiltedPartitionZ_pos_of_pos G hσ2_inv (x / σ ^ 2)
      rw [gaussianPDFReal_toNNReal_of_pos hσ2 θ x, gaussianPDFReal_toNNReal_of_pos hσ2 0 x,
        sub_zero]
      have hexp : Real.exp (-(x - θ) ^ 2 / (2 * σ ^ 2)) =
          Real.exp (-x ^ 2 / (2 * σ ^ 2)) *
            Real.exp (x / σ ^ 2 * θ - (σ ^ 2)⁻¹ * θ ^ 2 / 2) := by
        rw [← Real.exp_add]
        congr 1
        field_simp [hσ2.ne']
        ring
      rw [hexp]
      have hZ_ne : (∫ u, Real.exp (x / σ ^ 2 * u - (σ ^ 2)⁻¹ * u ^ 2 / 2) ∂G) ≠ 0 := hZ_pos.ne'
      linear_combination -(Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-x ^ 2 / (2 * σ ^ 2)) *
        Real.exp (x / σ ^ 2 * θ - (σ ^ 2)⁻¹ * θ ^ 2 / 2) * (div_self hZ_ne)
    · have hmem' : θ ∉ Prod.mk x ⁻¹' s := hmem
      simp [hmem, hmem']

/-- Regular conditional distribution identification: for any probability prior $G$ and any
$\sigma \in \mathbb{R}$, `condDistrib Prod.fst Prod.snd (G ⊗ₘ normalLocationKernel σ)` agrees with
`normalPosteriorKernel G σ` almost everywhere under `normalMarginalLaw G σ`. -/
theorem condDistrib_normalLocation (G : Measure ℝ) [IsProbabilityMeasure G] (σ : ℝ) :
    condDistrib Prod.fst Prod.snd (G ⊗ₘ normalLocationKernel σ) =ᵐ[normalMarginalLaw G σ]
      normalPosteriorKernel G σ := by
  have hswap : (G ⊗ₘ normalLocationKernel σ).map (fun p : ℝ × ℝ ↦ (p.2, p.1)) =
      (G ⊗ₘ normalLocationKernel σ).map Prod.snd ⊗ₘ normalPosteriorKernel G σ :=
    map_swap_compProd_normalLocationKernel G σ
  exact condDistrib_ae_eq_of_measure_eq_compProd_of_measurable measurable_snd measurable_fst hswap

/-- Posterior mean decision rule $\mathbb{E}_G[\theta \mid X = x]$ in the scalar normal location
model: equal to $x$ at $\sigma = 0$ and to `tiltedPosteriorMean G (σ ^ 2)⁻¹ (x / σ ^ 2)` when
$\sigma \neq 0$. -/
noncomputable def normalPosteriorMean (G : Measure ℝ) (σ x : ℝ) : ℝ :=
  if σ = 0 then x else tiltedPosteriorMean G (σ ^ 2)⁻¹ (x / σ ^ 2)

/-- Unfolding equation for `normalPosteriorMean`. -/
lemma normalPosteriorMean_def (G : Measure ℝ) (σ x : ℝ) :
    normalPosteriorMean G σ x =
      if σ = 0 then x else tiltedPosteriorMean G (σ ^ 2)⁻¹ (x / σ ^ 2) := by
  rfl

/-- At $\sigma = 0$, the posterior mean decision rule equals the observation $x$. -/
@[simp, grind =]
lemma normalPosteriorMean_zero_sigma (G : Measure ℝ) (x : ℝ) :
    normalPosteriorMean G 0 x = x := by
  simp [normalPosteriorMean_def]

/-- For $\sigma \neq 0$, `normalPosteriorMean G σ x` equals
`tiltedPosteriorMean G (σ ^ 2)⁻¹ (x / σ ^ 2)`. -/
lemma normalPosteriorMean_of_ne_zero (G : Measure ℝ) {σ : ℝ} (hσ : σ ≠ 0) (x : ℝ) :
    normalPosteriorMean G σ x = tiltedPosteriorMean G (σ ^ 2)⁻¹ (x / σ ^ 2) := by
  rw [normalPosteriorMean_def, ite_eq_right hσ]

/-- Sign invariance of `normalPosteriorMean` in $\sigma$. -/
@[simp, grind =]
lemma normalPosteriorMean_neg_sigma (G : Measure ℝ) (σ x : ℝ) :
    normalPosteriorMean G (-σ) x = normalPosteriorMean G σ x := by
  by_cases hσ : σ = 0 <;> simp [normalPosteriorMean_def, hσ]

/-- Integrating the identity under `normalPosteriorKernel G σ x` recovers
`normalPosteriorMean G σ x` for all $G$, $\sigma$, and $x$. -/
@[simp, grind =]
theorem integral_id_normalPosteriorKernel (G : Measure ℝ) (σ x : ℝ) :
    ∫ θ, θ ∂normalPosteriorKernel G σ x = normalPosteriorMean G σ x := by
  by_cases hσ : σ = 0
  · subst hσ
    rw [normalPosteriorKernel_zero_sigma_apply, normalPosteriorMean_zero_sigma, integral_dirac]
  · rw [normalPosteriorKernel_of_ne_zero G hσ x, normalPosteriorMean_of_ne_zero G hσ x,
      integral_id_tiltedPosterior]

/-- Measurability of the posterior mean decision rule $x \mapsto \mathbb{E}_G[\theta \mid X = x]$
for any prior $G$ and $\sigma \in \mathbb{R}$. -/
@[fun_prop]
theorem measurable_normalPosteriorMean (G : Measure ℝ) (σ : ℝ) :
    Measurable (normalPosteriorMean G σ) := by
  have h_eq : normalPosteriorMean G σ = fun x ↦ ∫ θ, θ ∂normalPosteriorKernel G σ x :=
    funext fun x ↦ (integral_id_normalPosteriorKernel G σ x).symm
  rw [h_eq]
  exact (StronglyMeasurable.integral_kernel stronglyMeasurable_id).measurable

/-- Every power $\theta \mapsto \theta^k$ ($k \in \mathbb{N}$) is integrable under the posterior
measure `normalPosteriorKernel G σ x` for any finite measure $G$ and any $\sigma, x \in \mathbb{R}$
(with no prior moment assumptions). -/
theorem integrable_pow_normalPosteriorKernel (G : Measure ℝ) [IsFiniteMeasure G] (σ x : ℝ)
    (k : ℕ) :
    Integrable (fun θ : ℝ ↦ θ ^ k) (normalPosteriorKernel G σ x) := by
  by_cases hσ : σ = 0
  · subst hσ
    rw [normalPosteriorKernel_zero_sigma_apply]
    exact integrable_dirac (by simp)
  · have hσ2_inv : 0 < (σ ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_ne_zero hσ)
    rw [normalPosteriorKernel_of_ne_zero G hσ x, tiltedPosterior_def,
      MeasureTheory.integrable_tilted_iff (integrable_exp_tilted G hσ2_inv (x / σ ^ 2))]
    exact (integrable_pow_mul_exp_tilted G hσ2_inv (x / σ ^ 2) k).congr
      (ae_of_all G fun θ ↦ by simp [smul_eq_mul, mul_comm])

/-- Unconditional posterior second-moment integrability: for any finite prior $G$ and any
$\sigma, x \in \mathbb{R}$, $\theta \mapsto \theta^2$ is integrable under
`normalPosteriorKernel G σ x`. -/
theorem integrable_sq_normalPosteriorKernel (G : Measure ℝ) [IsFiniteMeasure G] (σ x : ℝ) :
    Integrable (fun θ : ℝ ↦ θ ^ 2) (normalPosteriorKernel G σ x) :=
  integrable_pow_normalPosteriorKernel G σ x 2

/-- Unconditional posterior first-moment integrability: for any finite prior $G$ and any
$\sigma, x \in \mathbb{R}$, `id` is integrable under `normalPosteriorKernel G σ x`. -/
theorem integrable_id_normalPosteriorKernel (G : Measure ℝ) [IsFiniteMeasure G] (σ x : ℝ) :
    Integrable id (normalPosteriorKernel G σ x) := by
  exact (integrable_pow_normalPosteriorKernel G σ x 1).congr (ae_of_all _ fun _ ↦ pow_one _)

/-- Conditional-expectation identification: under any probability prior $G$ with integrable first
moment and any $\sigma \in \mathbb{R}$, `(θ, x) ↦ normalPosteriorMean G σ x` is a version of the
conditional expectation `(G ⊗ₘ normalLocationKernel σ)[Prod.fst | comap Prod.snd]`. -/
theorem normalPosteriorMean_ae_eq_condExp (G : Measure ℝ) [IsProbabilityMeasure G]
    (hG : Integrable id G) (σ : ℝ) :
    (fun p : ℝ × ℝ ↦ normalPosteriorMean G σ p.2) =ᵐ[G ⊗ₘ normalLocationKernel σ]
      (G ⊗ₘ normalLocationKernel σ)[Prod.fst | MeasurableSpace.comap Prod.snd inferInstance] := by
  have hfst_int : Integrable Prod.fst (G ⊗ₘ normalLocationKernel σ) := by
    have hm : Measure.fst (G ⊗ₘ normalLocationKernel σ) = G := Measure.fst_compProd G _
    have h1 : Integrable id (Measure.fst (G ⊗ₘ normalLocationKernel σ)) := hm.symm ▸ hG
    rwa [Measure.fst, integrable_map_measure measurable_id.aestronglyMeasurable
      measurable_fst.aemeasurable] at h1
  have hce := condExp_ae_eq_integral_condDistrib' (μ := G ⊗ₘ normalLocationKernel σ)
    (Y := Prod.fst) measurable_snd hfst_int
  have hcd_snd : ∀ᵐ x ∂(G ⊗ₘ normalLocationKernel σ).map Prod.snd,
      (∫ θ, θ ∂condDistrib Prod.fst Prod.snd (G ⊗ₘ normalLocationKernel σ) x) =
        normalPosteriorMean G σ x := by
    filter_upwards [condDistrib_normalLocation G σ] with x hx
    rw [hx, integral_id_normalPosteriorKernel]
  have hcd_joint : ∀ᵐ p ∂(G ⊗ₘ normalLocationKernel σ),
      (∫ θ, θ ∂condDistrib Prod.fst Prod.snd (G ⊗ₘ normalLocationKernel σ) p.2) =
        normalPosteriorMean G σ p.2 :=
    ae_of_ae_map measurable_snd.aemeasurable hcd_snd
  filter_upwards [hce, hcd_joint] with p hp1 hp2
  exact (hp1.trans hp2).symm

/-- Negation equivariance of `normalPosteriorKernel`: reflecting the prior by
negation and evaluating at $-x$ pushes the posterior distribution forward by negation. -/
theorem normalPosteriorKernel_map_neg (G : Measure ℝ) (σ x : ℝ) :
    normalPosteriorKernel (G.map Neg.neg) σ (-x) =
      (normalPosteriorKernel G σ x).map Neg.neg := by
  by_cases hσ : σ = 0
  · subst hσ
    rw [normalPosteriorKernel_zero_sigma_apply, normalPosteriorKernel_zero_sigma_apply,
      Measure.map_dirac' measurable_neg]
  · rw [normalPosteriorKernel_of_ne_zero _ hσ (-x), normalPosteriorKernel_of_ne_zero G hσ x,
      tiltedPosterior_def, tiltedPosterior_def]
    ext s hs
    rw [Measure.map_apply measurable_neg hs,
      MeasureTheory.tilted_apply' _ _ hs,
      MeasureTheory.tilted_apply' _ _ (measurable_neg hs),
      setLIntegral_map hs ?_ measurable_neg]
    · have hZ : (∫ θ, Real.exp (-x / σ ^ 2 * θ - (σ ^ 2)⁻¹ * θ ^ 2 / 2) ∂G.map Neg.neg) =
          ∫ θ, Real.exp (x / σ ^ 2 * θ - (σ ^ 2)⁻¹ * θ ^ 2 / 2) ∂G := by
        rw [integral_map measurable_neg.aemeasurable
          (Continuous.measurable (by fun_prop)).aestronglyMeasurable]
        refine integral_congr_ae (ae_of_all G fun θ ↦ ?_)
        dsimp only [Function.comp_def]
        ring_nf
      rw [hZ]
      refine setLIntegral_congr_fun (measurable_neg hs) fun θ _ ↦ ?_
      congr 2
      have harg : -x / σ ^ 2 * -θ - (σ ^ 2)⁻¹ * (-θ) ^ 2 / 2 =
          x / σ ^ 2 * θ - (σ ^ 2)⁻¹ * θ ^ 2 / 2 := by ring
      rw [harg]
    · exact ((Continuous.measurable (by fun_prop)).div_const _).ennreal_ofReal

/-- Negation oddness/equivariance of `normalPosteriorMean`: reflecting the prior
by negation and negating the observation negates the posterior mean. -/
theorem normalPosteriorMean_map_neg (G : Measure ℝ) (σ x : ℝ) :
    normalPosteriorMean (G.map Neg.neg) σ (-x) = -normalPosteriorMean G σ x := by
  rw [← integral_id_normalPosteriorKernel, ← integral_id_normalPosteriorKernel,
    normalPosteriorKernel_map_neg,
    integral_map measurable_neg.aemeasurable (f := fun θ : ℝ ↦ θ)
      measurable_id.aestronglyMeasurable]
  exact integral_neg (fun θ : ℝ ↦ θ)

end BayesianPosteriorAndDisintegration

/-! ### 4. Bayes risk under disagreement and second-moment reduction -/

section DisagreementRiskAndReduction

/-- Bayes risk under prior disagreement
$R(G_1, \sigma; G_0) = \mathbb{E}_{(\theta, X) \sim G_0 \otimes \mathcal{N}(\cdot, \sigma^2)}
[(\mathbb{E}_{G_1}[\theta \mid X] - \theta)^2]$, measuring the squared-error risk under $G_0$ of
the Bayes posterior mean rule computed from $G_1$. -/
noncomputable def disagreementBayesRisk (G₁ : Measure ℝ) (σ : ℝ) (G₀ : Measure ℝ) : ℝ :=
  ∫ p, (normalPosteriorMean G₁ σ p.2 - p.1) ^ 2 ∂(G₀ ⊗ₘ normalLocationKernel σ)

/-- Unfolding equation for `disagreementBayesRisk`. -/
lemma disagreementBayesRisk_def (G₁ : Measure ℝ) (σ : ℝ) (G₀ : Measure ℝ) :
    disagreementBayesRisk G₁ σ G₀ =
      ∫ p, (normalPosteriorMean G₁ σ p.2 - p.1) ^ 2 ∂(G₀ ⊗ₘ normalLocationKernel σ) := by
  rfl

/-- Nonnegativity of `disagreementBayesRisk`. -/
lemma disagreementBayesRisk_nonneg (G₁ : Measure ℝ) (σ : ℝ) (G₀ : Measure ℝ) :
    0 ≤ disagreementBayesRisk G₁ σ G₀ := by
  rw [disagreementBayesRisk_def]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Sign invariance of `disagreementBayesRisk` in $\sigma$. -/
@[simp, grind =]
lemma disagreementBayesRisk_neg_sigma (G₁ : Measure ℝ) (σ : ℝ) (G₀ : Measure ℝ) :
    disagreementBayesRisk G₁ (-σ) G₀ = disagreementBayesRisk G₁ σ G₀ := by
  simp [disagreementBayesRisk_def]

/-- At $\sigma = 0$, the posterior mean equals $X = \theta$ almost surely, so the disagreement
Bayes risk vanishes for any s-finite prior $G_0$ and any $G_1$. -/
@[simp, grind =]
lemma disagreementBayesRisk_zero_sigma (G₁ G₀ : Measure ℝ) [SFinite G₀] :
    disagreementBayesRisk G₁ 0 G₀ = 0 := by
  rw [disagreementBayesRisk_def, normalLocationKernel_zero, Measure.compProd_deterministic,
    integral_map ((measurable_id' : Measurable fun a : ℝ ↦ a).prodMk measurable_id).aemeasurable
      (f := fun p : ℝ × ℝ ↦ (normalPosteriorMean G₁ 0 p.2 - p.1) ^ 2)]
  · simp
  · exact ((measurable_normalPosteriorMean G₁ 0).comp measurable_snd
      |>.sub measurable_fst |>.pow_const 2).aestronglyMeasurable

/-- Posterior-mean second moment
$\mathbb{E}_{X \sim \mathrm{normalMarginalLaw}\;G_0\;\sigma}[\mathbb{E}_{G_1}[\theta \mid X]^2]$
of $G_1$'s posterior mean evaluated under $G_0$'s marginal observation law. -/
noncomputable def posteriorMeanSecondMoment (G₁ : Measure ℝ) (σ : ℝ) (G₀ : Measure ℝ) : ℝ :=
  ∫ x, (normalPosteriorMean G₁ σ x) ^ 2 ∂normalMarginalLaw G₀ σ

/-- Unfolding equation for `posteriorMeanSecondMoment`. -/
lemma posteriorMeanSecondMoment_def (G₁ : Measure ℝ) (σ : ℝ) (G₀ : Measure ℝ) :
    posteriorMeanSecondMoment G₁ σ G₀ =
      ∫ x, (normalPosteriorMean G₁ σ x) ^ 2 ∂normalMarginalLaw G₀ σ := by
  rfl

/-- Nonnegativity of `posteriorMeanSecondMoment`. -/
lemma posteriorMeanSecondMoment_nonneg (G₁ : Measure ℝ) (σ : ℝ) (G₀ : Measure ℝ) :
    0 ≤ posteriorMeanSecondMoment G₁ σ G₀ := by
  rw [posteriorMeanSecondMoment_def]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Sign invariance of `posteriorMeanSecondMoment` in $\sigma$. -/
@[simp, grind =]
lemma posteriorMeanSecondMoment_neg_sigma (G₁ : Measure ℝ) (σ : ℝ) (G₀ : Measure ℝ) :
    posteriorMeanSecondMoment G₁ (-σ) G₀ = posteriorMeanSecondMoment G₁ σ G₀ := by
  simp [posteriorMeanSecondMoment_def]

/-- Joint-law expectation representation of `posteriorMeanSecondMoment`. -/
lemma posteriorMeanSecondMoment_eq_integral_compProd (G₁ : Measure ℝ) (σ : ℝ) (G₀ : Measure ℝ) :
    posteriorMeanSecondMoment G₁ σ G₀ =
      ∫ p, (normalPosteriorMean G₁ σ p.2) ^ 2 ∂(G₀ ⊗ₘ normalLocationKernel σ) := by
  rw [posteriorMeanSecondMoment_def, normalMarginalLaw_def, Measure.snd,
    integral_map measurable_snd.aemeasurable
      ((measurable_normalPosteriorMean G₁ σ).pow_const 2).aestronglyMeasurable]

/-- Version-invariant `condDistrib` identification of `posteriorMeanSecondMoment` for nonzero
noise $\sigma \neq 0$: because `normalMarginalLaw G₀ σ ≪ normalMarginalLaw G₁ σ`, any regular
conditional distribution `condDistrib Prod.fst Prod.snd (G₁ ⊗ₘ normalLocationKernel σ)` yields the
exact same second moment under `normalMarginalLaw G₀ σ`. -/
theorem posteriorMeanSecondMoment_eq_condDistrib (G₁ G₀ : Measure ℝ) [IsProbabilityMeasure G₁]
    [IsFiniteMeasure G₀] {σ : ℝ} (hσ : σ ≠ 0) :
    posteriorMeanSecondMoment G₁ σ G₀ =
      ∫ x, (∫ θ, θ ∂condDistrib Prod.fst Prod.snd (G₁ ⊗ₘ normalLocationKernel σ) x) ^ 2
        ∂normalMarginalLaw G₀ σ := by
  rw [posteriorMeanSecondMoment_def]
  refine integral_congr_ae ?_
  have hae₁ := condDistrib_normalLocation G₁ σ
  have hae₀ : condDistrib Prod.fst Prod.snd (G₁ ⊗ₘ normalLocationKernel σ)
      =ᵐ[normalMarginalLaw G₀ σ] normalPosteriorKernel G₁ σ :=
    (normalMarginalLaw_absolutelyContinuous G₀ G₁ hσ).ae_eq hae₁
  filter_upwards [hae₀] with x hx
  rw [hx, integral_id_normalPosteriorKernel]

/-- Version-invariant `condDistrib` identification of `disagreementBayesRisk` for nonzero noise
$\sigma \neq 0$. -/
theorem disagreementBayesRisk_eq_condDistrib (G₁ G₀ : Measure ℝ) [IsProbabilityMeasure G₁]
    [IsFiniteMeasure G₀] {σ : ℝ} (hσ : σ ≠ 0) :
    disagreementBayesRisk G₁ σ G₀ =
      ∫ p, ((∫ θ, θ ∂condDistrib Prod.fst Prod.snd (G₁ ⊗ₘ normalLocationKernel σ) p.2) - p.1) ^ 2
        ∂(G₀ ⊗ₘ normalLocationKernel σ) := by
  rw [disagreementBayesRisk_def]
  refine integral_congr_ae ?_
  have hae₀ : condDistrib Prod.fst Prod.snd (G₁ ⊗ₘ normalLocationKernel σ)
      =ᵐ[normalMarginalLaw G₀ σ] normalPosteriorKernel G₁ σ :=
    (normalMarginalLaw_absolutelyContinuous G₀ G₁ hσ).ae_eq (condDistrib_normalLocation G₁ σ)
  have hae_joint : ∀ᵐ p ∂(G₀ ⊗ₘ normalLocationKernel σ),
      condDistrib Prod.fst Prod.snd (G₁ ⊗ₘ normalLocationKernel σ) p.2 =
        normalPosteriorKernel G₁ σ p.2 :=
    ae_of_ae_map measurable_snd.aemeasurable hae₀
  filter_upwards [hae_joint] with p hp
  rw [hp, integral_id_normalPosteriorKernel]

/-- Random-variable bridge for `disagreementBayesRisk`: on any measure space $(\Omega, P)$ carrying
measurable random variables $\Theta, X : \Omega \to \mathbb{R}$ with joint law
`G₀ ⊗ₘ normalLocationKernel σ`, the squared estimation error equals `disagreementBayesRisk G₁ σ G₀`.
-/
theorem integral_sq_normalPosteriorMean_sub_eq_disagreementBayesRisk {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Θ X : Ω → ℝ} (G₁ : Measure ℝ) (σ : ℝ) (G₀ : Measure ℝ)
    (hΘ : Measurable Θ) (hX : Measurable X)
    (hlaw : P.map (fun ω ↦ (Θ ω, X ω)) = G₀ ⊗ₘ normalLocationKernel σ) :
    ∫ ω, (normalPosteriorMean G₁ σ (X ω) - Θ ω) ^ 2 ∂P = disagreementBayesRisk G₁ σ G₀ := by
  rw [disagreementBayesRisk_def, ← hlaw,
    integral_map (hΘ.prodMk hX).aemeasurable
      (f := fun p : ℝ × ℝ ↦ (normalPosteriorMean G₁ σ p.2 - p.1) ^ 2)
      (((measurable_normalPosteriorMean G₁ σ).comp measurable_snd
        |>.sub measurable_fst |>.pow_const 2).aestronglyMeasurable)]

/-- Random-variable bridge for `posteriorMeanSecondMoment`: on any measure space $(\Omega, P)$
carrying measurable $\Theta, X : \Omega \to \mathbb{R}$ with joint law
`G₀ ⊗ₘ normalLocationKernel σ`, the second moment of $\mathbb{E}_{G_1}[\theta \mid X]$ equals
`posteriorMeanSecondMoment G₁ σ G₀`. -/
theorem integral_sq_normalPosteriorMean_eq_posteriorMeanSecondMoment {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Θ X : Ω → ℝ} (G₁ : Measure ℝ) (σ : ℝ) (G₀ : Measure ℝ)
    (hΘ : Measurable Θ) (hX : Measurable X)
    (hlaw : P.map (fun ω ↦ (Θ ω, X ω)) = G₀ ⊗ₘ normalLocationKernel σ) :
    ∫ ω, (normalPosteriorMean G₁ σ (X ω)) ^ 2 ∂P = posteriorMeanSecondMoment G₁ σ G₀ := by
  rw [posteriorMeanSecondMoment_eq_integral_compProd, ← hlaw,
    integral_map (hΘ.prodMk hX).aemeasurable
      (f := fun p : ℝ × ℝ ↦ (normalPosteriorMean G₁ σ p.2) ^ 2)
      (((measurable_normalPosteriorMean G₁ σ).comp measurable_snd
        |>.pow_const 2).aestronglyMeasurable)]

private lemma integral_sub_condExp_sq_le_of_memLp {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {μ : Measure[m₀] Ω} [IsFiniteMeasure μ] (hm : m ≤ m₀) {X Z : Ω → ℝ}
    (hX : MemLp X 2 μ) (hZm : AEStronglyMeasurable[m] Z μ) (hZ : MemLp Z 2 μ) :
    ∫ ω, (X ω - μ[X | m] ω) ^ 2 ∂μ ≤ ∫ ω, (X ω - Z ω) ^ 2 ∂μ := by
  have hcond : MemLp (μ[X | m]) 2 μ := hX.condExp one_le_two
  have hres : MemLp (fun ω ↦ X ω - μ[X | m] ω) 2 μ := hX.sub hcond
  have hdiff : MemLp (fun ω ↦ μ[X | m] ω - Z ω) 2 μ := hcond.sub hZ
  have hdiff_m : AEStronglyMeasurable[m] (fun ω ↦ μ[X | m] ω - Z ω) μ :=
    stronglyMeasurable_condExp.aestronglyMeasurable.sub hZm
  have horth : ∫ ω, (X ω - μ[X | m] ω) * (μ[X | m] ω - Z ω) ∂μ = 0 := by
    have h_inner : ∫ ω, inner ℝ (X ω - μ[X | m] ω) (μ[X | m] ω - Z ω) ∂μ =
        inner ℝ (hres.toLp _) (hdiff.toLp _) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hres.coeFn_toLp, hdiff.coeFn_toLp] with ω h1 h2
      rw [h1, h2]
    have h_ae : hres.toLp (fun ω ↦ X ω - μ[X | m] ω) =
        hX.toLp X - (condExpL2 ℝ ℝ hm (hX.toLp X) : Ω →₂[μ] ℝ) := by
      rw [Lp.ext_iff]
      refine hres.coeFn_toLp.trans ?_
      filter_upwards [Lp.coeFn_sub (hX.toLp X) (condExpL2 ℝ ℝ hm (hX.toLp X) : Ω →₂[μ] ℝ),
        hX.coeFn_toLp, hX.condExpL2_ae_eq_condExp (𝕜 := ℝ) hm] with ω h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    have hZm' : AEStronglyMeasurable[m] (hdiff.toLp _ : Ω → ℝ) μ :=
      hdiff_m.congr hdiff.coeFn_toLp.symm
    have h0 : inner ℝ (hres.toLp _) (hdiff.toLp _) = 0 := by
      rw [h_ae, inner_sub_left, inner_condExpL2_eq_inner_fun hm (hX.toLp X) (hdiff.toLp _) hZm',
        sub_self]
    have heq' : (fun ω ↦ (X ω - μ[X | m] ω) * (μ[X | m] ω - Z ω)) =
        fun ω ↦ inner ℝ (X ω - μ[X | m] ω) (μ[X | m] ω - Z ω) := by
      ext ω
      simp [mul_comm]
    rw [heq', h_inner, h0]
  have hres_sq : Integrable (fun ω ↦ (X ω - μ[X | m] ω) ^ 2) μ := hres.integrable_sq
  have hdiff_sq : Integrable (fun ω ↦ (μ[X | m] ω - Z ω) ^ 2) μ := hdiff.integrable_sq
  have hsum_sq : Integrable (fun ω ↦ (X ω - μ[X | m] ω) ^ 2 + (μ[X | m] ω - Z ω) ^ 2) μ :=
    hres_sq.add hdiff_sq
  have hprod_int : Integrable (fun ω ↦ (X ω - μ[X | m] ω) * (μ[X | m] ω - Z ω)) μ :=
    hres.integrable_mul hdiff
  have h2prod : Integrable (fun ω ↦ 2 * ((X ω - μ[X | m] ω) * (μ[X | m] ω - Z ω))) μ :=
    hprod_int.const_mul 2
  have h_pt : (fun ω ↦ (X ω - Z ω) ^ 2) = fun ω ↦
      ((X ω - μ[X | m] ω) ^ 2 + (μ[X | m] ω - Z ω) ^ 2) +
        2 * ((X ω - μ[X | m] ω) * (μ[X | m] ω - Z ω)) := by
    ext ω
    ring
  rw [h_pt, integral_add hsum_sq h2prod,
    integral_add hres_sq hdiff_sq, integral_const_mul, horth, mul_zero, add_zero]
  linarith [integral_nonneg (μ := μ) fun ω ↦ sq_nonneg (μ[X | m] ω - Z ω)]

/-- Bayes optimality under prior agreement ($G_1 = G_0$): for any probability prior $G_0$ with
finite second moment (`MemLp id 2 G₀`), any $\sigma \in \mathbb{R}$, and any measurable decision
rule $\delta : \mathbb{R} \to \mathbb{R}$ whose evaluation belongs to
$L^2(G_0 \otimes \mathcal{N}(\cdot, \sigma^2))$, the posterior mean `normalPosteriorMean G₀ σ`
minimizes squared-error risk:
$R(G_0, \sigma; G_0) \le \int (\delta(x) - \theta)^2\,\mathrm{d}(G_0 \otimes \mathcal{N}(\cdot,
\sigma^2))$. -/
theorem disagreementBayesRisk_self_le (G₀ : Measure ℝ) [IsProbabilityMeasure G₀]
    (hG₀ : MemLp id 2 G₀) (σ : ℝ) {δ : ℝ → ℝ} (hδ_meas : Measurable δ)
    (hδ_lp : MemLp (fun p : ℝ × ℝ ↦ δ p.2) 2 (G₀ ⊗ₘ normalLocationKernel σ)) :
    disagreementBayesRisk G₀ σ G₀ ≤
      ∫ p, (δ p.2 - p.1) ^ 2 ∂(G₀ ⊗ₘ normalLocationKernel σ) := by
  set μ := G₀ ⊗ₘ normalLocationKernel σ
  have hm : MeasurableSpace.comap (Prod.snd : ℝ × ℝ → ℝ) inferInstance ≤ Prod.instMeasurableSpace :=
    measurable_snd.comap_le
  have hfst_lp : MemLp Prod.fst 2 μ := by
    have hfst : Measure.fst μ = G₀ := Measure.fst_compProd G₀ _
    have hmp : MeasurePreserving Prod.fst μ G₀ := ⟨measurable_fst, hfst⟩
    exact hG₀.comp_measurePreserving hmp
  have hZm_sm : StronglyMeasurable[MeasurableSpace.comap (Prod.snd : ℝ × ℝ → ℝ) inferInstance]
      (fun p : ℝ × ℝ ↦ δ p.2) :=
    StronglyMeasurable.comp_measurable (α := ℝ) (γ := ℝ × ℝ) hδ_meas.stronglyMeasurable
      (Measurable.of_comap_le le_rfl)
  have hZm : AEStronglyMeasurable[MeasurableSpace.comap (Prod.snd : ℝ × ℝ → ℝ) inferInstance]
      (fun p : ℝ × ℝ ↦ δ p.2) μ :=
    ⟨fun p ↦ δ p.2, hZm_sm, EventuallyEq.rfl⟩
  have hopt := integral_sub_condExp_sq_le_of_memLp (μ := μ) hm hfst_lp hZm hδ_lp
  have hae := normalPosteriorMean_ae_eq_condExp G₀ (hG₀.integrable one_le_two) σ
  have hlhs : disagreementBayesRisk G₀ σ G₀ =
      ∫ p, (p.1 - μ[Prod.fst | MeasurableSpace.comap Prod.snd inferInstance] p) ^ 2 ∂μ := by
    rw [disagreementBayesRisk_def]
    refine integral_congr_ae ?_
    filter_upwards [hae] with p hp
    rw [hp]
    ring
  have hrhs : (∫ p, (p.1 - δ p.2) ^ 2 ∂μ) = ∫ p, (δ p.2 - p.1) ^ 2 ∂μ :=
    integral_congr_ae (ae_of_all μ fun p ↦ by ring)
  linarith

/-- Inline second-moment risk reduction (unpacked form): whenever `G₀` has finite second moment and
`(normalPosteriorMean G₁ σ)^2` is integrable under `normalMarginalLaw G₀ σ`,
$R(G_1, \sigma; G_0) \le 2 (\mathbb{E}_{G_0}[\mathbb{E}_{G_1}[\theta \mid X]^2] +
\mathbb{E}_{G_0}[\theta^2])$. -/
theorem disagreementBayesRisk_le_two_mul_add (G₁ G₀ : Measure ℝ) [IsProbabilityMeasure G₀]
    (hG₀ : MemLp id 2 G₀) (σ : ℝ)
    (h_int : Integrable (fun x ↦ (normalPosteriorMean G₁ σ x) ^ 2) (normalMarginalLaw G₀ σ)) :
    disagreementBayesRisk G₁ σ G₀ ≤
      2 * (posteriorMeanSecondMoment G₁ σ G₀ + ∫ θ, θ ^ 2 ∂G₀) := by
  set μ := G₀ ⊗ₘ normalLocationKernel σ
  have h1 : Integrable (fun p : ℝ × ℝ ↦ (normalPosteriorMean G₁ σ p.2) ^ 2) μ := by
    have hmap : μ.map Prod.snd = normalMarginalLaw G₀ σ := rfl
    have hi : Integrable (fun x ↦ (normalPosteriorMean G₁ σ x) ^ 2) (μ.map Prod.snd) :=
      hmap ▸ h_int
    exact (integrable_map_measure
      ((measurable_normalPosteriorMean G₁ σ).pow_const 2).aestronglyMeasurable
      measurable_snd.aemeasurable).mp hi
  have h2 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) μ := by
    have hfst : μ.map Prod.fst = G₀ := Measure.fst_compProd G₀ _
    have hi : Integrable (fun θ : ℝ ↦ θ ^ 2) (μ.map Prod.fst) := hfst ▸ hG₀.integrable_sq
    exact (integrable_map_measure (Continuous.measurable (by fun_prop)).aestronglyMeasurable
      measurable_fst.aemeasurable).mp hi
  have h_sub_int : Integrable (fun p : ℝ × ℝ ↦ (normalPosteriorMean G₁ σ p.2 - p.1) ^ 2) μ := by
    refine ((h1.add h2).const_mul 2).mono'
      (((measurable_normalPosteriorMean G₁ σ).comp measurable_snd
        |>.sub measurable_fst |>.pow_const 2).aestronglyMeasurable)
      (ae_of_all μ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (normalPosteriorMean G₁ σ p.2 + p.1)]
  have hmono : disagreementBayesRisk G₁ σ G₀ ≤
      ∫ p, 2 * ((normalPosteriorMean G₁ σ p.2) ^ 2 + p.1 ^ 2) ∂μ := by
    rw [disagreementBayesRisk_def]
    exact integral_mono h_sub_int ((h1.add h2).const_mul 2) fun p ↦ by
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (normalPosteriorMean G₁ σ p.2 + p.1)]
  have heq_p1 : (∫ p : ℝ × ℝ, p.1 ^ 2 ∂μ) = ∫ θ, θ ^ 2 ∂G₀ := by
    have hfst : μ.map Prod.fst = G₀ := Measure.fst_compProd G₀ _
    conv_rhs => rw [← hfst]
    exact (integral_map measurable_fst.aemeasurable (f := fun θ : ℝ ↦ θ ^ 2)
      (Continuous.measurable (by fun_prop)).aestronglyMeasurable).symm
  rw [integral_const_mul, integral_add h1 h2, ← posteriorMeanSecondMoment_eq_integral_compProd,
    heq_p1] at hmono
  exact hmono

/-- Inline second-moment risk reduction under `IsCenteredVarLe G₀ V`:
$R(G_1, \sigma; G_0) \le 2 V + 2 \mathbb{E}_{G_0}[\mathbb{E}_{G_1}[\theta \mid X]^2]$. -/
theorem disagreementBayesRisk_le_two_mul_var_add (G₁ G₀ : Measure ℝ) [IsProbabilityMeasure G₀]
    {V : ℝ} (hG₀ : IsCenteredVarLe G₀ V) (σ : ℝ)
    (h_int : Integrable (fun x ↦ (normalPosteriorMean G₁ σ x) ^ 2) (normalMarginalLaw G₀ σ)) :
    disagreementBayesRisk G₁ σ G₀ ≤ 2 * V + 2 * posteriorMeanSecondMoment G₁ σ G₀ := by
  have h1 := disagreementBayesRisk_le_two_mul_add G₁ G₀ hG₀.memLp_two σ h_int
  have h2 := hG₀.integral_sq_le
  linarith

end DisagreementRiskAndReduction

/-! ### 5. Jensen marginal density lower bound -/

section JensenDenominatorBound

/-- **Jensen marginal density lower bound**: for any probability measure $G_1$ on $\mathbb{R}$ with
mean zero and variance at most $V$ (`IsCenteredVarLe G₁ V`), any $\sigma > 0$, and any
$x \in \mathbb{R}$, the smoothed marginal density $f_{G_1, \sigma}(x) =
\mathrm{gaussianSmoothedPDF}\;G_1\;(\sigma^2)\;x$ satisfies
$\frac{1}{\sqrt{2\pi}\sigma} \exp(-\frac{x^2 + V}{2\sigma^2}) \le f_{G_1, \sigma}(x)$. -/
theorem gaussianSmoothedPDF_ge_of_isCenteredVarLe (G₁ : Measure ℝ) [IsProbabilityMeasure G₁]
    {V : ℝ} (hG₁ : IsCenteredVarLe G₁ V) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    (1 / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (-(x ^ 2 + V) / (2 * σ ^ 2)) ≤
      gaussianSmoothedPDF G₁ (σ ^ 2) x := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have h2σ2 : 0 < 2 * σ ^ 2 := by positivity
  have h_quad_int : Integrable (fun θ : ℝ ↦ -(x - θ) ^ 2 / (2 * σ ^ 2)) G₁ := by
    have hsub : Integrable (fun θ : ℝ ↦ (x - θ) ^ 2) G₁ := by
      have h1 : Integrable (fun θ : ℝ ↦ x ^ 2 - 2 * x * θ) G₁ :=
        (integrable_const (x ^ 2)).sub (hG₁.integrable_id.const_mul (2 * x))
      exact (h1.add hG₁.integrable_sq).congr
        (ae_of_all G₁ fun θ ↦ by dsimp only [Pi.add_apply]; ring)
    exact hsub.neg.div_const (2 * σ ^ 2)
  have h_exp_int : Integrable (fun θ : ℝ ↦ Real.exp (-(x - θ) ^ 2 / (2 * σ ^ 2))) G₁ := by
    refine (integrable_const (1 : ℝ)).mono'
      (Continuous.measurable (by fun_prop)).aestronglyMeasurable (ae_of_all G₁ fun θ ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) h2σ2.le
  have hjensen := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all G₁ fun _ ↦ Set.mem_univ _) h_quad_int
    (show Integrable (Real.exp ∘ fun θ : ℝ ↦ -(x - θ) ^ 2 / (2 * σ ^ 2)) G₁ from h_exp_int)
  have h_quad_mean : (∫ θ : ℝ, (x - θ) ^ 2 ∂G₁) ≤ x ^ 2 + V := by
    have h1 : Integrable (fun θ : ℝ ↦ x ^ 2 - 2 * x * θ) G₁ :=
      (integrable_const (x ^ 2)).sub (hG₁.integrable_id.const_mul (2 * x))
    rw [show (fun θ : ℝ ↦ (x - θ) ^ 2) = fun θ ↦ (x ^ 2 - 2 * x * θ) + θ ^ 2 by ext θ; ring,
      integral_add h1 hG₁.integrable_sq,
      integral_sub (integrable_const (x ^ 2)) (hG₁.integrable_id.const_mul (2 * x)),
      integral_const, probReal_univ, one_smul, integral_const_mul, hG₁.integral_eq_zero,
      mul_zero, sub_zero]
    linarith [hG₁.integral_sq_le]
  have h_arg_ge : -(x ^ 2 + V) / (2 * σ ^ 2) ≤ ∫ θ : ℝ, -(x - θ) ^ 2 / (2 * σ ^ 2) ∂G₁ := by
    rw [integral_div, integral_neg]
    simp only [neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_right h_quad_mean h2σ2.le)
  have h_exp_le : Real.exp (-(x ^ 2 + V) / (2 * σ ^ 2)) ≤
      ∫ θ : ℝ, Real.exp (-(x - θ) ^ 2 / (2 * σ ^ 2)) ∂G₁ :=
    (Real.exp_le_exp.mpr h_arg_ge).trans hjensen
  have h_pre : 1 / (Real.sqrt (2 * Real.pi) * σ) = (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), Real.sqrt_sq hσ.le, one_div]
  rw [h_pre, gaussianSmoothedPDF_def]
  calc (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(x ^ 2 + V) / (2 * σ ^ 2))
      ≤ (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
          ∫ θ : ℝ, Real.exp (-(x - θ) ^ 2 / (2 * σ ^ 2)) ∂G₁ :=
        mul_le_mul_of_nonneg_left h_exp_le (by positivity)
    _ = ∫ θ : ℝ, gaussianPDFReal θ (σ ^ 2).toNNReal x ∂G₁ := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all G₁ fun θ ↦
          (gaussianPDFReal_toNNReal_of_pos hσ2 θ x).symm)

/-- Reciprocal form of Jensen's marginal density bound: for any probability measure $G_1$ satisfying
`IsCenteredVarLe G₁ V`, any $\sigma > 0$, and any $x \in \mathbb{R}$,
$1 / f_{G_1, \sigma}(x) \le \sqrt{2\pi}\,\sigma \exp(\frac{x^2 + V}{2\sigma^2})$. -/
theorem inv_gaussianSmoothedPDF_le_of_isCenteredVarLe (G₁ : Measure ℝ) [IsProbabilityMeasure G₁]
    {V : ℝ} (hG₁ : IsCenteredVarLe G₁ V) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    1 / gaussianSmoothedPDF G₁ (σ ^ 2) x ≤
      Real.sqrt (2 * Real.pi) * σ * Real.exp ((x ^ 2 + V) / (2 * σ ^ 2)) := by
  have hge := gaussianSmoothedPDF_ge_of_isCenteredVarLe G₁ hG₁ hσ x
  have hpos_lhs : 0 < (1 / (Real.sqrt (2 * Real.pi) * σ)) *
      Real.exp (-(x ^ 2 + V) / (2 * σ ^ 2)) := by positivity
  have hinv := one_div_le_one_div_of_le hpos_lhs hge
  refine hinv.trans_eq ?_
  have hs : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
  rw [neg_div, Real.exp_neg]
  field_simp [hs, hσ.ne', (Real.exp_pos _).ne']

end JensenDenominatorBound

/-! ### 6. Jiang's score inequality, Tweedie residual bound, and small-noise second-moment bound -/

section SmallSigmaBound

/-- **Jiang's score-negentropy inequality**: for any probability measure $G$ on $\mathbb{R}$
(without any moment assumptions), any $\sigma > 0$, and any $x \in \mathbb{R}$,
$(f_{G, \sigma}'(x) / f_{G, \sigma}(x))^2 \le \frac{1}{\sigma^2}
\log(\frac{1}{2\pi \sigma^2 f_{G, \sigma}(x)^2})$. -/
theorem sq_deriv_div_gaussianSmoothedPDF_le (G : Measure ℝ) [IsProbabilityMeasure G] {σ : ℝ}
    (hσ : 0 < σ) (x : ℝ) :
    (deriv (gaussianSmoothedPDF G (σ ^ 2)) x / gaussianSmoothedPDF G (σ ^ 2) x) ^ 2 ≤
      (1 / σ ^ 2) *
        Real.log (1 / (2 * Real.pi * σ ^ 2 * (gaussianSmoothedPDF G (σ ^ 2) x) ^ 2)) := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  set f := gaussianSmoothedPDF G (σ ^ 2) x with hf_def
  have hf_pos : 0 < f := gaussianSmoothedPDF_pos G hσ2 x
  have h_dom := deriv_gaussianSmoothedPDF_sq_div_le G hσ2 x
  rw [← hf_def] at h_dom
  have h_step1 : (deriv (gaussianSmoothedPDF G (σ ^ 2)) x / f) ^ 2 ≤
      (1 / σ ^ 2) *
        ∫ θ, ((x - θ) ^ 2 / σ ^ 2) * (gaussianPDFReal θ (σ ^ 2).toNNReal x / f) ∂G := by
    have hdiv : (deriv (gaussianSmoothedPDF G (σ ^ 2)) x) ^ 2 / f ^ 2 ≤
        (∫ θ, (θ - x) ^ 2 / (σ ^ 2) ^ 2 * gaussianPDFReal θ (σ ^ 2).toNNReal x ∂G) / f := by
      have h := div_le_div_of_nonneg_right h_dom hf_pos.le
      rwa [div_div, ← sq] at h
    rw [div_pow]
    refine hdiv.trans_eq ?_
    rw [← integral_div, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all G fun θ ↦ ?_)
    field_simp [hσ.ne', hf_pos.ne']
    ring
  refine h_step1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  set L := Real.log (1 / (2 * Real.pi * σ ^ 2 * f ^ 2))
  have hφ_int : Integrable (fun θ ↦ gaussianPDFReal θ (σ ^ 2).toNNReal x / f) G :=
    (integrable_gaussianPDFReal_left G hσ2 x).div_const f
  have hφ_int_eq_one : (∫ θ, gaussianPDFReal θ (σ ^ 2).toNNReal x / f ∂G) = 1 := by
    rw [integral_div, ← gaussianSmoothedPDF_def, ← hf_def, div_self hf_pos.ne']
  have h_lhs_int : Integrable
      (fun θ ↦ ((x - θ) ^ 2 / σ ^ 2) * (gaussianPDFReal θ (σ ^ 2).toNNReal x / f)) G := by
    refine ((integrable_const (2 / (Real.sqrt (2 * Real.pi * σ ^ 2) * f)))).mono'
      (Continuous.measurable
        (by simp only [gaussianPDFReal_def]; fun_prop)).aestronglyMeasurable
      (ae_of_all G fun θ ↦ ?_)
    have hφ_nn := gaussianPDFReal_nonneg θ (σ ^ 2).toNNReal x
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (div_nonneg hφ_nn hf_pos.le)),
      gaussianPDFReal_toNNReal_of_pos hσ2 θ x]
    set u := (x - θ) ^ 2 / (2 * σ ^ 2)
    have hue : u * Real.exp (-u) ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_right
        ((by linarith : u ≤ u + 1).trans (Real.add_one_le_exp u)) (Real.exp_pos (-u)).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
    have h2πσ : 0 < 2 * Real.pi * σ ^ 2 := by positivity
    have hrew : ((x - θ) ^ 2 / σ ^ 2) *
        (((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(x - θ) ^ 2 / (2 * σ ^ 2))) / f) =
        (2 / (Real.sqrt (2 * Real.pi * σ ^ 2) * f)) * (u * Real.exp (-u)) := by
      dsimp only [u]
      rw [neg_div]
      field_simp [hσ.ne', hf_pos.ne', (Real.sqrt_pos.mpr h2πσ).ne']
    rw [hrew]
    exact (mul_le_mul_of_nonneg_left hue (by positivity)).trans_eq (mul_one _)
  have h1_sub : Integrable (fun θ ↦ 1 - gaussianPDFReal θ (σ ^ 2).toNNReal x / f) G :=
    (integrable_const (1 : ℝ)).sub hφ_int
  have h_rhs_int : Integrable
      (fun θ ↦ L * (gaussianPDFReal θ (σ ^ 2).toNNReal x / f) +
        2 * (1 - gaussianPDFReal θ (σ ^ 2).toNNReal x / f)) G :=
    (hφ_int.const_mul L).add (h1_sub.const_mul 2)
  have h_pt : ∀ θ : ℝ,
      ((x - θ) ^ 2 / σ ^ 2) * (gaussianPDFReal θ (σ ^ 2).toNNReal x / f) ≤
        L * (gaussianPDFReal θ (σ ^ 2).toNNReal x / f) +
          2 * (1 - gaussianPDFReal θ (σ ^ 2).toNNReal x / f) := by
    intro θ
    set φ := gaussianPDFReal θ (σ ^ 2).toNNReal x with hφ_def
    have hφ_pos : 0 < φ := gaussianPDFReal_pos θ (σ ^ 2).toNNReal x (Real.toNNReal_pos.mpr hσ2).ne'
    have h_ident : (x - θ) ^ 2 / σ ^ 2 = L + 2 * Real.log (f / φ) := by
      have hφ_eq :
          Real.sqrt (2 * Real.pi * σ ^ 2) * φ = Real.exp (-(x - θ) ^ 2 / (2 * σ ^ 2)) := by
        rw [hφ_def, gaussianPDFReal_toNNReal_of_pos hσ2 θ x,
          ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_mul]
      have hlog_φ :
          Real.log (Real.sqrt (2 * Real.pi * σ ^ 2) * φ) = -(x - θ) ^ 2 / (2 * σ ^ 2) := by
        rw [hφ_eq, Real.log_exp]
      have hL_eq : L = -2 * Real.log (Real.sqrt (2 * Real.pi * σ ^ 2) * f) := by
        dsimp only [L]
        have hsq : 2 * Real.pi * σ ^ 2 * f ^ 2 = (Real.sqrt (2 * Real.pi * σ ^ 2) * f) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
        rw [hsq, one_div, Real.log_inv, Real.log_pow]
        ring
      rw [hL_eq, Real.log_div hf_pos.ne' hφ_pos.ne',
        Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne' hf_pos.ne']
      rw [Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne' hφ_pos.ne'] at hlog_φ
      have h_alg : -(x - θ) ^ 2 / (2 * σ ^ 2) * (-2) = (x - θ) ^ 2 / σ ^ 2 := by
        field_simp [hσ.ne']
      linarith
    have hlog_le : Real.log (f / φ) ≤ f / φ - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hf_pos hφ_pos)
    have h_le1 : (x - θ) ^ 2 / σ ^ 2 ≤ L + 2 * (f / φ - 1) := by linarith
    have h_mul := mul_le_mul_of_nonneg_right h_le1 (div_pos hφ_pos hf_pos).le
    refine h_mul.trans_eq ?_
    field_simp [hφ_pos.ne', hf_pos.ne']
  refine (integral_mono h_lhs_int h_rhs_int h_pt).trans_eq ?_
  rw [integral_add (hφ_int.const_mul L) (h1_sub.const_mul 2),
    integral_const_mul, integral_const_mul, integral_sub (integrable_const (1 : ℝ)) hφ_int,
    integral_const, probReal_univ, one_smul, hφ_int_eq_one]
  ring

/-- **Pointwise Tweedie residual bound**: for any probability measure $G_1$ on $\mathbb{R}$ with
mean zero and variance at most $V$ (`IsCenteredVarLe G₁ V`) and all $\sigma, x \in \mathbb{R}$
(including $\sigma = 0$ and $\sigma < 0$),
$(\mathbb{E}_{G_1}[\theta \mid X = x] - x)^2 \le x^2 + V$. -/
theorem sq_normalPosteriorMean_sub_le (G₁ : Measure ℝ) [IsProbabilityMeasure G₁] {V : ℝ}
    (hG₁ : IsCenteredVarLe G₁ V) (σ x : ℝ) :
    (normalPosteriorMean G₁ σ x - x) ^ 2 ≤ x ^ 2 + V := by
  by_cases hσ : σ = 0
  · subst hσ
    simp only [normalPosteriorMean_zero_sigma, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    exact add_nonneg (sq_nonneg x) hG₁.nonneg
  · set s := |σ|
    have hs_pos : 0 < s := abs_pos.mpr hσ
    have hs_sq : s ^ 2 = σ ^ 2 := sq_abs σ
    have h_mean_eq : normalPosteriorMean G₁ σ x = tiltedPosteriorMean G₁ (s ^ 2)⁻¹ (x / s ^ 2) := by
      rw [normalPosteriorMean_of_ne_zero G₁ hσ x, hs_sq]
    have htweedie := deriv_gaussianSmoothedPDF_div_eq G₁ (sq_pos_of_pos hs_pos) x
    have hres_eq : normalPosteriorMean G₁ σ x - x =
        s ^ 2 * (deriv (gaussianSmoothedPDF G₁ (s ^ 2)) x / gaussianSmoothedPDF G₁ (s ^ 2) x) := by
      rw [h_mean_eq]
      have hsnz : s ^ 2 ≠ 0 := (sq_pos_of_pos hs_pos).ne'
      linarith [congrArg (fun u ↦ s ^ 2 * u) htweedie,
        mul_div_cancel₀ (tiltedPosteriorMean G₁ (s ^ 2)⁻¹ (x / s ^ 2) - x) hsnz]
    rw [hres_eq, mul_pow]
    have hjiang := sq_deriv_div_gaussianSmoothedPDF_le G₁ hs_pos x
    set f := gaussianSmoothedPDF G₁ (s ^ 2) x with hf_def
    have hf_pos : 0 < f := gaussianSmoothedPDF_pos G₁ (sq_pos_of_pos hs_pos) x
    have hjensen := inv_gaussianSmoothedPDF_le_of_isCenteredVarLe G₁ hG₁ hs_pos x
    rw [← hf_def] at hjensen
    have h_ratio_le : 1 / (2 * Real.pi * s ^ 2 * f ^ 2) ≤
        Real.exp ((x ^ 2 + V) / s ^ 2) := by
      have hsq_inv : (1 / f) ^ 2 ≤
          (Real.sqrt (2 * Real.pi) * s * Real.exp ((x ^ 2 + V) / (2 * s ^ 2))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hjensen 2
      have h1 : 1 / (2 * Real.pi * s ^ 2 * f ^ 2) = (1 / (2 * Real.pi * s ^ 2)) * (1 / f) ^ 2 := by
        field_simp [Real.pi_ne_zero, hs_pos.ne', hf_pos.ne']
      rw [h1]
      refine (mul_le_mul_of_nonneg_left hsq_inv (by positivity)).trans_eq ?_
      have h2π : (Real.sqrt (2 * Real.pi)) ^ 2 = 2 * Real.pi := Real.sq_sqrt Real.two_pi_pos.le
      have hexp2 : (Real.exp ((x ^ 2 + V) / (2 * s ^ 2))) ^ 2 = Real.exp ((x ^ 2 + V) / s ^ 2) := by
        rw [sq, ← Real.exp_add]
        congr 1
        field_simp [hs_pos.ne']
        ring
      rw [mul_pow, mul_pow, h2π, hexp2]
      field_simp [Real.pi_ne_zero, hs_pos.ne']
    have hlog_le : Real.log (1 / (2 * Real.pi * s ^ 2 * f ^ 2)) ≤ (x ^ 2 + V) / s ^ 2 :=
      (Real.log_le_log (by positivity) h_ratio_le).trans_eq (Real.log_exp _)
    calc (s ^ 2) ^ 2 * (deriv (gaussianSmoothedPDF G₁ (s ^ 2)) x / f) ^ 2
        ≤ (s ^ 2) ^ 2 * ((1 / s ^ 2) * Real.log (1 / (2 * Real.pi * s ^ 2 * f ^ 2))) :=
          mul_le_mul_of_nonneg_left hjiang (by positivity)
      _ ≤ (s ^ 2) ^ 2 * ((1 / s ^ 2) * ((x ^ 2 + V) / s ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le (by positivity))
            (by positivity)
      _ = x ^ 2 + V := by field_simp [hs_pos.ne']

/-- Pointwise quadratic growth bound $(\mathbb{E}_{G_1}[\theta \mid X = x])^2 \le 2 (2 x^2 + V)$
for any probability measure $G_1$ satisfying `IsCenteredVarLe G₁ V` and all $\sigma, x \in
\mathbb{R}$. -/
theorem sq_normalPosteriorMean_le (G₁ : Measure ℝ) [IsProbabilityMeasure G₁] {V : ℝ}
    (hG₁ : IsCenteredVarLe G₁ V) (σ x : ℝ) :
    (normalPosteriorMean G₁ σ x) ^ 2 ≤ 2 * (2 * x ^ 2 + V) := by
  have h1 := sq_normalPosteriorMean_sub_le G₁ hG₁ σ x
  have h2 : (normalPosteriorMean G₁ σ x) ^ 2 ≤
      2 * ((normalPosteriorMean G₁ σ x - x) ^ 2 + x ^ 2) := by
    nlinarith [sq_nonneg (normalPosteriorMean G₁ σ x - 2 * x)]
  linarith

/-- Square-integrability of `normalPosteriorMean G₁ σ` under `normalMarginalLaw G₀ σ` whenever $G_0$
has finite second moment (`MemLp id 2 G₀`) and $G_1$ satisfies `IsCenteredVarLe G₁ V`. -/
theorem integrable_sq_normalPosteriorMean (G₁ G₀ : Measure ℝ) [IsProbabilityMeasure G₁]
    [IsProbabilityMeasure G₀] {V : ℝ} (hG₁ : IsCenteredVarLe G₁ V) (hG₀ : MemLp id 2 G₀)
    (σ : ℝ) :
    Integrable (fun x ↦ (normalPosteriorMean G₁ σ x) ^ 2) (normalMarginalLaw G₀ σ) := by
  have hdom : Integrable (fun x : ℝ ↦ 2 * (2 * x ^ 2 + V)) (normalMarginalLaw G₀ σ) :=
    (((integrable_sq_normalMarginalLaw G₀ hG₀ σ).const_mul 2).add (integrable_const V)).const_mul 2
  refine hdom.mono' ((measurable_normalPosteriorMean G₁ σ).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_normalPosteriorMean_le G₁ hG₁ σ x

/-- General second-moment upper bound for `posteriorMeanSecondMoment` when $G_0$ has finite second
moment (`MemLp id 2 G₀`) and $G_1$ satisfies `IsCenteredVarLe G₁ V`:
$\mathbb{E}_{G_0}[\mathbb{E}_{G_1}[\theta \mid X]^2] \le
4 \int \theta^2\,\mathrm{d}G_0(\theta) + 2 V + 4 \sigma^2$. -/
theorem posteriorMeanSecondMoment_le_of_memLp (G₁ G₀ : Measure ℝ) [IsProbabilityMeasure G₁]
    [IsProbabilityMeasure G₀] {V : ℝ} (hG₁ : IsCenteredVarLe G₁ V) (hG₀ : MemLp id 2 G₀)
    (σ : ℝ) :
    posteriorMeanSecondMoment G₁ σ G₀ ≤ 4 * (∫ θ, θ ^ 2 ∂G₀) + 2 * V + 4 * σ ^ 2 := by
  rw [posteriorMeanSecondMoment_def]
  have hx2 := integrable_sq_normalMarginalLaw G₀ hG₀ σ
  have hdom : Integrable (fun x : ℝ ↦ 2 * (2 * x ^ 2 + V)) (normalMarginalLaw G₀ σ) :=
    ((hx2.const_mul 2).add (integrable_const V)).const_mul 2
  have hmono := integral_mono (integrable_sq_normalPosteriorMean G₁ G₀ hG₁ hG₀ σ) hdom
    (fun x ↦ sq_normalPosteriorMean_le G₁ hG₁ σ x)
  rw [integral_const_mul, integral_add (hx2.const_mul 2) (integrable_const V),
    integral_const_mul, integral_sq_normalMarginalLaw G₀ hG₀ σ, integral_const,
    probReal_univ, one_smul] at hmono
  linarith

/-- **Small-noise posterior-mean second-moment bound**: if $G_0$ and $G_1$ are probability measures
on $\mathbb{R}$ with mean zero and variances bounded by $V$ (`IsCenteredVarLe G₀ V` and
`IsCenteredVarLe G₁ V`), then uniformly over all $\sigma \in \mathbb{R}$,
$\mathbb{E}_{G_0}[\mathbb{E}_{G_1}[\theta \mid X]^2] \le 6 V + 4 \sigma^2$. -/
theorem posteriorMeanSecondMoment_le_six_mul_add_four_mul_sq (G₁ G₀ : Measure ℝ)
    [IsProbabilityMeasure G₁] [IsProbabilityMeasure G₀] {V : ℝ} (hG₀ : IsCenteredVarLe G₀ V)
    (hG₁ : IsCenteredVarLe G₁ V) (σ : ℝ) :
    posteriorMeanSecondMoment G₁ σ G₀ ≤ 6 * V + 4 * σ ^ 2 := by
  have h1 := posteriorMeanSecondMoment_le_of_memLp G₁ G₀ hG₁ hG₀.memLp_two σ
  have h2 := hG₀.integral_sq_le
  linarith

/-- Version-invariant `condDistrib` formulation of the small-noise posterior-mean second-moment
bound $6 V + 4 \sigma^2$ for $\sigma \neq 0$. -/
theorem posteriorMeanSecondMoment_condDistrib_le_six_mul_add_four_mul_sq (G₁ G₀ : Measure ℝ)
    [IsProbabilityMeasure G₁] [IsProbabilityMeasure G₀] {V : ℝ} (hG₀ : IsCenteredVarLe G₀ V)
    (hG₁ : IsCenteredVarLe G₁ V) {σ : ℝ} (hσ : σ ≠ 0) :
    (∫ x, (∫ θ, θ ∂condDistrib Prod.fst Prod.snd (G₁ ⊗ₘ normalLocationKernel σ) x) ^ 2
      ∂normalMarginalLaw G₀ σ) ≤ 6 * V + 4 * σ ^ 2 := by
  rw [← posteriorMeanSecondMoment_eq_condDistrib G₁ G₀ hσ]
  exact posteriorMeanSecondMoment_le_six_mul_add_four_mul_sq G₁ G₀ hG₀ hG₁ σ

/-- Small-noise Bayes risk corollary under prior disagreement: for any centered probability priors
$G_0, G_1$ with variances bounded by $V$ and any $\sigma \in \mathbb{R}$,
$R(G_1, \sigma; G_0) \le 14 V + 8 \sigma^2$. -/
theorem disagreementBayesRisk_le_fourteen_mul_add_eight_mul_sq (G₁ G₀ : Measure ℝ)
    [IsProbabilityMeasure G₁] [IsProbabilityMeasure G₀] {V : ℝ} (hG₀ : IsCenteredVarLe G₀ V)
    (hG₁ : IsCenteredVarLe G₁ V) (σ : ℝ) :
    disagreementBayesRisk G₁ σ G₀ ≤ 14 * V + 8 * σ ^ 2 := by
  have h_int := integrable_sq_normalPosteriorMean G₁ G₀ hG₁ hG₀.memLp_two σ
  have h_risk := disagreementBayesRisk_le_two_mul_var_add G₁ G₀ hG₀ σ h_int
  have h_sm := posteriorMeanSecondMoment_le_six_mul_add_four_mul_sq G₁ G₀ hG₀ hG₁ σ
  linarith

end SmallSigmaBound

end Papers.arxiv_2303_08653
