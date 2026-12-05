module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Wynne, "Bayes Hilbert Spaces for
   Posterior Approximation", arXiv:2304.09053, https://arxiv.org/abs/2304.09053. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_09053.Defs
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Probability.Moments.Covariance

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Kullback–Leibler Bayesian Coresets and Tangent Bayes Hilbert Space Geometry

Formalization of Section 7 (`KL_Coresets.tex`, Eqs. `eq:Barfoot_KL`–`eq:Barfoot_update`) of
George Wynne's *"Bayes Hilbert Spaces for Posterior Approximation"* (`arXiv:2304.09053`).

## Main declarations

* `variationalPartition`, `variationalExpProb`: normalized exponential-family variational
  measures $q_w$ relative to a reference measure $\mu$, with specialization to `coresetPosterior`
  and `bayesPosterior`.
* `toReal_klDiv_variationalExpProb_eq`: closed-form formula for the KL divergence
  $\mathrm{KL}(q_w \| q_\nu)$ via `InformationTheory.toReal_klDiv_of_measure_eq`.
* `localExpDom_of_bounded`, `hasDerivAt_toReal_klDiv_variationalExpProb`: exact coordinate KL
  gradient identity $\partial_{w_k} \mathrm{KL}(q_w \| q_\nu) = -\mathrm{Cov}_{q_w}(f_k, g - h_w)$
  under local exponential domination (automatically satisfied by bounded features).
* `counterexample_kl_literal_bhs_inner`: finite `Bool` counterexample documenting the literal
  $B^2(\nu_t)$ inner-product error in `KL_Coresets.tex:14–18, 32`.
* `tangentBHS`, `cov_eq_bhs_inner_tangent`, `tangentBHS_eq_add_bayesLinear`,
  `barfoot_projection_cancellation`: tangent-space $B^2(\nu_t)$ inner-product repair and
  Barfoot's projection identity
  $w + G^{-1}\mathrm{Cov}(f, g - h_w) = G^{-1}\mathrm{Cov}(f, g - f_0)$.
* `naikCoresetUpdate`, `klDiv_coresetPosterior_bayesPosterior_eq`: thresholded quasi-Newton
  KL coreset update and link to the constrained Barfoot objective when $\mu = \pi_0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_09053

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace BigOperators ProbabilityTheory Matrix Topology

/-! ### 1. Variational Exponential-Family Measures and Exact KL Closed Form -/

section VariationalExpFamily

variable {Θ : Type*} [MeasurableSpace Θ]

/-- Partition function
$Z_w = \int \exp(f_0(\theta) + \sum_{m=1}^M w_m f_m(\theta))\, d\mu(\theta)$
for the variational exponential family with base measure `μ` and prior log-offset `f₀`. -/
def variationalPartition {M : ℕ} (μ : Measure Θ) (f₀ : Θ → ℝ)
    (f : Fin M → Θ → ℝ) (w : Fin M → ℝ) : ℝ :=
  ∫ θ, Real.exp (f₀ θ + ∑ m : Fin M, w m * f m θ) ∂μ

private lemma variationalPartition_def_aux {M : ℕ} (μ : Measure Θ) (f₀ : Θ → ℝ)
    (f : Fin M → Θ → ℝ) (w : Fin M → ℝ) :
    variationalPartition μ f₀ f w =
      ∫ θ, Real.exp (f₀ θ + ∑ m : Fin M, w m * f m θ) ∂μ := rfl

/-- Definitional formula for `variationalPartition`. -/
theorem variationalPartition_def {M : ℕ} (μ : Measure Θ) (f₀ : Θ → ℝ)
    (f : Fin M → Θ → ℝ) (w : Fin M → ℝ) :
    variationalPartition μ f₀ f w =
      ∫ θ, Real.exp (f₀ θ + ∑ m : Fin M, w m * f m θ) ∂μ :=
  variationalPartition_def_aux μ f₀ f w

/-- Strict positivity of `variationalPartition` when `μ ≠ 0` and the tilted exponential density
is `μ`-integrable. -/
theorem variationalPartition_pos {M : ℕ} {μ : Measure Θ} [NeZero μ] {f₀ : Θ → ℝ}
    {f : Fin M → Θ → ℝ} {w : Fin M → ℝ}
    (hexp : Integrable (fun θ ↦ Real.exp (f₀ θ + ∑ m : Fin M, w m * f m θ)) μ) :
    0 < variationalPartition μ f₀ f w := by
  rw [variationalPartition_def]
  exact integral_exp_pos hexp

/-- Normalized variational exponential-family measure $q_w$ with base measure `μ`, prior
log-offset `f₀`, dictionary features `f`, and weights `w`. -/
def variationalExpProb {M : ℕ} (μ : Measure Θ) (f₀ : Θ → ℝ)
    (f : Fin M → Θ → ℝ) (w : Fin M → ℝ) : Measure Θ :=
  μ.tilted (fun θ ↦ f₀ θ + ∑ m : Fin M, w m * f m θ)

private lemma variationalExpProb_def_aux {M : ℕ} (μ : Measure Θ) (f₀ : Θ → ℝ)
    (f : Fin M → Θ → ℝ) (w : Fin M → ℝ) :
    variationalExpProb μ f₀ f w =
      μ.tilted (fun θ ↦ f₀ θ + ∑ m : Fin M, w m * f m θ) := rfl

/-- Definitional formula for `variationalExpProb`. -/
theorem variationalExpProb_def {M : ℕ} (μ : Measure Θ) (f₀ : Θ → ℝ)
    (f : Fin M → Θ → ℝ) (w : Fin M → ℝ) :
    variationalExpProb μ f₀ f w =
      μ.tilted (fun θ ↦ f₀ θ + ∑ m : Fin M, w m * f m θ) :=
  variationalExpProb_def_aux μ f₀ f w

/-- Explicit `withDensity` representation of `variationalExpProb` with normalizer
`(variationalPartition μ f₀ f w)⁻¹`. -/
theorem variationalExpProb_eq_withDensity {M : ℕ} (μ : Measure Θ) (f₀ : Θ → ℝ)
    (f : Fin M → Θ → ℝ) (w : Fin M → ℝ) :
    variationalExpProb μ f₀ f w =
      μ.withDensity (fun θ ↦ ENNReal.ofReal ((variationalPartition μ f₀ f w)⁻¹ *
        Real.exp (f₀ θ + ∑ m : Fin M, w m * f m θ))) := by
  rw [variationalExpProb_def, Measure.tilted]
  congr with θ
  rw [variationalPartition_def, div_eq_inv_mul, mul_comm]

/-- `variationalExpProb μ f₀ f w` is a probability measure whenever `μ ≠ 0` and the
unnormalized exponential density is `μ`-integrable. -/
theorem isProbabilityMeasure_variationalExpProb {M : ℕ} {μ : Measure Θ} [NeZero μ]
    {f₀ : Θ → ℝ} {f : Fin M → Θ → ℝ} {w : Fin M → ℝ}
    (hexp : Integrable (fun θ ↦ Real.exp (f₀ θ + ∑ m : Fin M, w m * f m θ)) μ) :
    IsProbabilityMeasure (variationalExpProb μ f₀ f w) := by
  rw [variationalExpProb_def]
  exact isProbabilityMeasure_tilted hexp

/-- With zero prior offset `f₀ = 0` and log-likelihood features `f m θ = log (l θ (z m))`,
`variationalPartition` equals `coresetEvidence`. -/
theorem variationalPartition_zero_offset_eq_coresetEvidence {M : ℕ} {𝒳 : Type*}
    (π₀ : Measure Θ) (l : Θ → 𝒳 → ℝ) (w : Fin M → ℝ) (z : Fin M → 𝒳)
    (hlpos : ∀ m : Fin M, ∀ᵐ θ ∂π₀, 0 < l θ (z m)) :
    variationalPartition π₀ 0 (fun m θ ↦ Real.log (l θ (z m))) w =
      coresetEvidence π₀ l w z := by
  rw [variationalPartition_def, coresetEvidence_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.mpr hlpos] with θ hθ
  simp only [Pi.zero_apply, zero_add, Real.exp_sum, coresetLikelihood_def]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  rw [Real.rpow_def_of_pos (hθ m), mul_comm]

/-- Specialization of `variationalExpProb` to `coresetPosterior` when `μ = π₀` (`f₀ = 0`). -/
theorem variationalExpProb_zero_offset_eq_coresetPosterior {M : ℕ} {𝒳 : Type*}
    (π₀ : Measure Θ) (l : Θ → 𝒳 → ℝ) (w : Fin M → ℝ) (z : Fin M → 𝒳)
    (hlpos : ∀ m : Fin M, ∀ᵐ θ ∂π₀, 0 < l θ (z m)) :
    variationalExpProb π₀ 0 (fun m θ ↦ Real.log (l θ (z m))) w =
      coresetPosterior π₀ l w z := by
  rw [variationalExpProb_eq_withDensity, coresetPosterior_def,
    variationalPartition_zero_offset_eq_coresetEvidence π₀ l w z hlpos]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_all_iff.mpr hlpos] with θ hθ
  congr 2
  simp only [Pi.zero_apply, zero_add, Real.exp_sum, coresetLikelihood_def]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  rw [Real.rpow_def_of_pos (hθ m), mul_comm]

/-- Specialization of `variationalExpProb` with nonzero prior log-density `f₀`
(`π₀ = μ.tilted f₀`) to `coresetPosterior π₀ l w z`. -/
theorem variationalExpProb_eq_coresetPosterior_of_tilted {M : ℕ} {𝒳 : Type*}
    {μ : Measure Θ} (f₀ : Θ → ℝ) (hf₀ : Integrable (fun θ ↦ Real.exp (f₀ θ)) μ)
    (l : Θ → 𝒳 → ℝ) (w : Fin M → ℝ) (z : Fin M → 𝒳)
    (hlpos : ∀ m : Fin M, ∀ᵐ θ ∂μ, 0 < l θ (z m)) :
    variationalExpProb μ f₀ (fun m θ ↦ Real.log (l θ (z m))) w =
      coresetPosterior (μ.tilted f₀) l w z := by
  have hlposπ : ∀ m : Fin M, ∀ᵐ θ ∂(μ.tilted f₀), 0 < l θ (z m) :=
    fun m ↦ (tilted_absolutelyContinuous μ f₀) (hlpos m)
  rw [← variationalExpProb_zero_offset_eq_coresetPosterior (μ.tilted f₀) l w z hlposπ,
    variationalExpProb_def, variationalExpProb_def, tilted_tilted hf₀]
  congr 1 with θ
  simp

/-- Representation of `bayesPosterior π₀ l x` as `π₀.tilted (logLikelihood l x)`. -/
theorem tilted_logLikelihood_eq_bayesPosterior {N : ℕ} {𝒳 : Type*}
    (π₀ : Measure Θ) (l : Θ → 𝒳 → ℝ) (x : Fin N → 𝒳)
    (hlpos : ∀ n : Fin N, ∀ᵐ θ ∂π₀, 0 < l θ (x n)) :
    π₀.tilted (logLikelihood l x) = bayesPosterior π₀ l x := by
  rw [Measure.tilted, bayesPosterior_def, evidence_eq_integral_exp_logLikelihood hlpos]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_all_iff.mpr hlpos] with θ hθ
  rw [div_eq_inv_mul, ← log_fullLikelihood_eq hθ, Real.exp_log (fullLikelihood_pos hθ)]

/-- Exact log-likelihood ratio between `variationalExpProb μ f₀ f w` and `μ.tilted g`. -/
private lemma llr_variationalExpProb_tilted_ae {M : ℕ} {μ : Measure Θ} [SigmaFinite μ]
    {f₀ g : Θ → ℝ} {f : Fin M → Θ → ℝ} {w : Fin M → ℝ}
    (hw_exp : Integrable (fun θ ↦ Real.exp (f₀ θ + ∑ m : Fin M, w m * f m θ)) μ)
    (hg_exp : Integrable (fun θ ↦ Real.exp (g θ)) μ) :
    llr (variationalExpProb μ f₀ f w) (μ.tilted g) =ᵐ[variationalExpProb μ f₀ f w]
      fun θ ↦ -Real.log (variationalPartition μ f₀ f w) +
        Real.log (∫ t, Real.exp (g t) ∂μ) + (f₀ θ + ∑ m : Fin M, w m * f m θ - g θ) := by
  rw [variationalExpProb_def, variationalPartition_def]
  let q_w := μ.tilted (fun θ ↦ f₀ θ + ∑ m : Fin M, w m * f m θ)
  have : IsFiniteMeasure q_w := inferInstance
  have hac : q_w ≪ μ := tilted_absolutelyContinuous μ _
  have h1 := llr_tilted_right (μ := q_w) (ν := μ) hac hg_exp
  have h2 : llr q_w μ =ᵐ[q_w] fun θ ↦
      (f₀ θ + ∑ m : Fin M, w m * f m θ) -
        Real.log (∫ t, Real.exp (f₀ t + ∑ m : Fin M, w m * f m t) ∂μ) := by
    refine hac ?_
    dsimp only [q_w]
    rw [llr_def]
    exact log_rnDeriv_tilted_left_self hw_exp
  filter_upwards [h1, h2] with θ hθ1 hθ2
  rw [hθ1, hθ2]
  ring

/-- Finiteness of `klDiv (variationalExpProb μ f₀ f w) (μ.tilted g)` when `f₀ + ∑ w_m f_m - g`
is integrable under `q_w`. -/
theorem klDiv_variationalExpProb_ne_top {M : ℕ} {μ : Measure Θ} [SigmaFinite μ] [NeZero μ]
    {f₀ g : Θ → ℝ} {f : Fin M → Θ → ℝ} {w : Fin M → ℝ}
    (hw_exp : Integrable (fun θ ↦ Real.exp (f₀ θ + ∑ m : Fin M, w m * f m θ)) μ)
    (hg_exp : Integrable (fun θ ↦ Real.exp (g θ)) μ)
    (hint : Integrable (fun θ ↦ f₀ θ + ∑ m : Fin M, w m * f m θ - g θ)
      (variationalExpProb μ f₀ f w)) :
    klDiv (variationalExpProb μ f₀ f w) (μ.tilted g) ≠ ∞ := by
  have : IsProbabilityMeasure (variationalExpProb μ f₀ f w) :=
    isProbabilityMeasure_variationalExpProb hw_exp
  have hac : variationalExpProb μ f₀ f w ≪ μ.tilted g := by
    rw [variationalExpProb_def]
    exact (tilted_absolutelyContinuous _ _).trans (absolutelyContinuous_tilted hg_exp)
  refine klDiv_ne_top hac ?_
  rw [integrable_congr (llr_variationalExpProb_tilted_ae hw_exp hg_exp)]
  exact (integrable_const _).add hint

/-- Exact closed form for the real-valued Kullback–Leibler divergence
`klDiv (variationalExpProb μ f₀ f w) (μ.tilted g)` via
`InformationTheory.toReal_klDiv_of_measure_eq`. -/
theorem toReal_klDiv_variationalExpProb_eq {M : ℕ} {μ : Measure Θ} [SigmaFinite μ] [NeZero μ]
    {f₀ g : Θ → ℝ} {f : Fin M → Θ → ℝ} {w : Fin M → ℝ}
    (hw_exp : Integrable (fun θ ↦ Real.exp (f₀ θ + ∑ m : Fin M, w m * f m θ)) μ)
    (hg_exp : Integrable (fun θ ↦ Real.exp (g θ)) μ)
    (hint : Integrable (fun θ ↦ f₀ θ + ∑ m : Fin M, w m * f m θ - g θ)
      (variationalExpProb μ f₀ f w)) :
    (klDiv (variationalExpProb μ f₀ f w) (μ.tilted g)).toReal =
      -Real.log (variationalPartition μ f₀ f w) + Real.log (∫ θ, Real.exp (g θ) ∂μ) +
        ∫ θ, (f₀ θ + ∑ m : Fin M, w m * f m θ - g θ) ∂(variationalExpProb μ f₀ f w) := by
  let q_w := variationalExpProb μ f₀ f w
  let q_ν := μ.tilted g
  have hqw_prob : IsProbabilityMeasure q_w := isProbabilityMeasure_variationalExpProb hw_exp
  have hqν_prob : IsProbabilityMeasure q_ν := isProbabilityMeasure_tilted hg_exp
  have hac : q_w ≪ q_ν := by
    change variationalExpProb μ f₀ f w ≪ μ.tilted g
    rw [variationalExpProb_def]
    exact (tilted_absolutelyContinuous μ _).trans (absolutelyContinuous_tilted hg_exp)
  have heq : q_w univ = q_ν univ := by simp
  rw [toReal_klDiv_of_measure_eq hac heq,
    integral_congr_ae (llr_variationalExpProb_tilted_ae hw_exp hg_exp),
    integral_add (integrable_const _) hint, integral_const, probReal_univ, one_smul]

end VariationalExpFamily

/-! ### 2. Exact Coordinate KL Gradient (`-Cov`) -/

section KLGradient

variable {Θ : Type*} [MeasurableSpace Θ]

/-- Boundedness of `(f₀, f, g)` on a finite measure space automatically implies the local
exponential domination hypothesis needed for differentiating the KL divergence. -/
theorem localExpDom_of_bounded {M : ℕ} {μ : Measure Θ} [IsFiniteMeasure μ]
    {f₀ g : Θ → ℝ} {f : Fin M → Θ → ℝ} (w : Fin M → ℝ) (k : Fin M)
    (hf₀m : AEMeasurable f₀ μ) (hfm : ∀ m : Fin M, AEMeasurable (f m) μ) (hgm : AEMeasurable g μ)
    {C₀ Cg : ℝ} {Cf : Fin M → ℝ}
    (hf₀b : ∀ᵐ θ ∂μ, |f₀ θ| ≤ C₀) (hgb : ∀ᵐ θ ∂μ, |g θ| ≤ Cg)
    (hfb : ∀ m : Fin M, ∀ᵐ θ ∂μ, |f m θ| ≤ Cf m) :
    ∃ r > 0, Integrable (fun θ ↦
      (1 + |f₀ θ| + |g θ| + ∑ m : Fin M, |f m θ|) * (|f k θ| + 1) *
        Real.exp (r * |f k θ| + |f₀ θ| + ∑ m : Fin M, (|w m| + 1) * |f m θ|)) μ := by
  refine ⟨1, one_pos, ?_⟩
  let B : ℝ := (1 + C₀ + Cg + ∑ m : Fin M, Cf m) * (Cf k + 1) *
    Real.exp (1 * Cf k + C₀ + ∑ m : Fin M, (|w m| + 1) * Cf m)
  refine Integrable.of_bound ?_ B ?_
  · have hm : AEMeasurable (fun θ ↦
        (1 + |f₀ θ| + |g θ| + ∑ m : Fin M, |f m θ|) * (|f k θ| + 1) *
          Real.exp (1 * |f k θ| + |f₀ θ| + ∑ m : Fin M, (|w m| + 1) * |f m θ|)) μ := by
      have ha₀ : AEMeasurable (fun θ ↦ |f₀ θ|) μ :=
        continuous_abs.measurable.comp_aemeasurable hf₀m
      have hag : AEMeasurable (fun θ ↦ |g θ|) μ :=
        continuous_abs.measurable.comp_aemeasurable hgm
      have haf : ∀ m, AEMeasurable (fun θ ↦ |f m θ|) μ :=
        fun m ↦ continuous_abs.measurable.comp_aemeasurable (hfm m)
      refine (((((aemeasurable_const.add ha₀).add hag).add ?_).mul
        ((haf k).add aemeasurable_const)).mul ?_)
      · exact Finset.aemeasurable_fun_sum Finset.univ fun m _ ↦ haf m
      · refine AEMeasurable.exp ((aemeasurable_const.mul (haf k)).add ha₀ |>.add ?_)
        exact Finset.aemeasurable_fun_sum Finset.univ fun m _ ↦
          aemeasurable_const.mul (haf m)
    exact hm.aestronglyMeasurable
  · filter_upwards [hf₀b, hgb, ae_all_iff.mpr hfb] with θ h0 hg hf
    have hnonneg : 0 ≤ (1 + |f₀ θ| + |g θ| + ∑ m : Fin M, |f m θ|) * (|f k θ| + 1) *
        Real.exp (1 * |f k θ| + |f₀ θ| + ∑ m : Fin M, (|w m| + 1) * |f m θ|) := by
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    have hsum1 : ∑ m : Fin M, |f m θ| ≤ ∑ m : Fin M, Cf m :=
      Finset.sum_le_sum fun m _ ↦ hf m
    have hsum2 : ∑ m : Fin M, (|w m| + 1) * |f m θ| ≤ ∑ m : Fin M, (|w m| + 1) * Cf m :=
      Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hf m) (by positivity)
    have hlin : 0 ≤ 1 + |f₀ θ| + |g θ| + ∑ m : Fin M, |f m θ| := by positivity
    have hfk : 0 ≤ |f k θ| + 1 := by positivity
    refine mul_le_mul (mul_le_mul ?_ ?_ hfk (by linarith)) (Real.exp_le_exp.mpr ?_)
      (Real.exp_pos _).le (mul_nonneg (by linarith) (by linarith [hf k]))
    · linarith
    · linarith [hf k]
    · linarith [hf k]

omit [MeasurableSpace Θ] in
private lemma sum_update_mul_eq {M : ℕ} (w : Fin M → ℝ) (k : Fin M) (u : ℝ)
    (f : Fin M → Θ → ℝ) (θ : Θ) :
    ∑ m : Fin M, Function.update w k u m * f m θ =
      (∑ m ∈ Finset.univ.erase k, w m * f m θ) + u * f k θ := by
  rw [← Finset.add_sum_erase Finset.univ (fun m ↦ Function.update w k u m * f m θ)
    (Finset.mem_univ k), Function.update_self, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]

omit [MeasurableSpace Θ] in
private lemma linear_diff_update_le_const_mul {M : ℕ} (f₀ g : Θ → ℝ)
    (f : Fin M → Θ → ℝ) (w : Fin M → ℝ) (k : Fin M) {u : ℝ} (hu : |u - w k| ≤ 1) (θ : Θ) :
    |f₀ θ + ∑ m : Fin M, Function.update w k u m * f m θ - g θ| ≤
      (1 + ∑ m : Fin M, (|w m| + 1)) * (1 + |f₀ θ| + |g θ| + ∑ m : Fin M, |f m θ|) := by
  let Cw : ℝ := 1 + ∑ m : Fin M, (|w m| + 1)
  have hCw_ge_one : 1 ≤ Cw := by
    dsimp only [Cw]
    linarith [Finset.sum_nonneg (fun m (_ : m ∈ Finset.univ) ↦ by positivity :
      ∀ m ∈ (Finset.univ : Finset (Fin M)), 0 ≤ |w m| + 1)]
  have hupd_le : ∀ m : Fin M, |Function.update w k u m| ≤ Cw := by
    intro m
    have hm_le : |w m| + 1 ≤ ∑ j : Fin M, (|w j| + 1) :=
      Finset.single_le_sum (f := fun j : Fin M ↦ |w j| + 1)
        (fun j _ ↦ by positivity) (Finset.mem_univ m)
    by_cases hmk : m = k
    · subst hmk
      rw [Function.update_self]
      calc |u| = |w m + (u - w m)| := by ring_nf
        _ ≤ |w m| + |u - w m| := abs_add_le _ _
        _ ≤ |w m| + 1 := add_le_add le_rfl hu
        _ ≤ Cw := by linarith
    · rw [Function.update_of_ne hmk]
      calc |w m| ≤ |w m| + 1 := by linarith
        _ ≤ Cw := by linarith
  have hsum_le : |∑ m : Fin M, Function.update w k u m * f m θ| ≤
      Cw * ∑ m : Fin M, |f m θ| := by
    calc |∑ m : Fin M, Function.update w k u m * f m θ|
        ≤ ∑ m : Fin M, |Function.update w k u m * f m θ| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ m : Fin M, |Function.update w k u m| * |f m θ| := by simp_rw [abs_mul]
      _ ≤ ∑ m : Fin M, Cw * |f m θ| :=
          Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right (hupd_le m) (abs_nonneg _)
      _ = Cw * ∑ m : Fin M, |f m θ| := (Finset.mul_sum _ _ _).symm
  have h1 : |f₀ θ + ∑ m : Fin M, Function.update w k u m * f m θ - g θ| ≤
      |f₀ θ| + |g θ| + |∑ m : Fin M, Function.update w k u m * f m θ| := by
    rw [sub_eq_add_neg]
    have h1a := abs_add_le (f₀ θ + ∑ m : Fin M, Function.update w k u m * f m θ) (-g θ)
    have h1b := abs_add_le (f₀ θ) (∑ m : Fin M, Function.update w k u m * f m θ)
    rw [abs_neg] at h1a
    linarith
  calc |f₀ θ + ∑ m : Fin M, Function.update w k u m * f m θ - g θ|
      ≤ Cw * 1 + Cw * |f₀ θ| + Cw * |g θ| + Cw * ∑ m : Fin M, |f m θ| := by
        refine (h1.trans ?_)
        have h0 : |f₀ θ| ≤ Cw * |f₀ θ| := le_mul_of_one_le_left (abs_nonneg _) hCw_ge_one
        have hg0 : |g θ| ≤ Cw * |g θ| := le_mul_of_one_le_left (abs_nonneg _) hCw_ge_one
        linarith
    _ = Cw * (1 + |f₀ θ| + |g θ| + ∑ m : Fin M, |f m θ|) := by ring

/-- Exact coordinate gradient of the Kullback–Leibler divergence along the variational weight
coordinate `w k`, under local exponential domination:
$$\frac{\partial}{\partial w_k}\mathrm{KL}(q_w \| q_\nu) =
-\mathrm{Cov}_{q_w}\bigl(f_k, g - (f_0 + \sum_m w_m f_m)\bigr).$$ -/
theorem hasDerivAt_toReal_klDiv_variationalExpProb {M : ℕ} {μ : Measure Θ}
    [SigmaFinite μ] [NeZero μ] {f₀ g : Θ → ℝ} {f : Fin M → Θ → ℝ} (w : Fin M → ℝ) (k : Fin M)
    (hf₀m : AEMeasurable f₀ μ) (hfm : ∀ m : Fin M, AEMeasurable (f m) μ) (hgm : AEMeasurable g μ)
    (hg_exp : Integrable (fun θ ↦ Real.exp (g θ)) μ)
    (hdom : ∃ r > 0, Integrable (fun θ ↦
      (1 + |f₀ θ| + |g θ| + ∑ m : Fin M, |f m θ|) * (|f k θ| + 1) *
        Real.exp (r * |f k θ| + |f₀ θ| + ∑ m : Fin M, (|w m| + 1) * |f m θ|)) μ) :
    HasDerivAt
      (fun t : ℝ ↦
        (klDiv (variationalExpProb μ f₀ f (Function.update w k t)) (μ.tilted g)).toReal)
      (-cov[f k, fun θ ↦ g θ - (f₀ θ + ∑ m : Fin M, w m * f m θ);
        variationalExpProb μ f₀ f w])
      (w k) := by
  rcases hdom with ⟨r, hr_pos, hD_int⟩
  set ρ : ℝ := min r 1
  have hρ_pos : 0 < ρ := lt_min hr_pos one_pos
  let D : Θ → ℝ := fun θ ↦
    (1 + |f₀ θ| + |g θ| + ∑ m : Fin M, |f m θ|) * (|f k θ| + 1) *
      Real.exp (r * |f k θ| + |f₀ θ| + ∑ m : Fin M, (|w m| + 1) * |f m θ|)
  let Cw : ℝ := 1 + ∑ m : Fin M, (|w m| + 1)
  have hCw_ge_one : 1 ≤ Cw := by
    dsimp only [Cw]
    linarith [Finset.sum_nonneg (fun m (_ : m ∈ Finset.univ) ↦ by positivity :
      ∀ m ∈ (Finset.univ : Finset (Fin M)), 0 ≤ |w m| + 1)]
  let c : Θ → ℝ := fun θ ↦ f₀ θ + ∑ m ∈ Finset.univ.erase k, w m * f m θ
  have hcm : AEMeasurable c μ :=
    hf₀m.add (Finset.aemeasurable_fun_sum _ fun m _ ↦ aemeasurable_const.mul (hfm m))
  let h : ℝ → Θ → ℝ := fun u θ ↦ c θ + u * f k θ
  have h_eq_update : ∀ u θ, h u θ = f₀ θ + ∑ m : Fin M, Function.update w k u m * f m θ := by
    intro u θ
    dsimp only [h, c]
    rw [sum_update_mul_eq w k u f θ]
    ring
  have h_w : ∀ θ, h (w k) θ = f₀ θ + ∑ m : Fin M, w m * f m θ := by
    intro θ
    rw [h_eq_update (w k) θ, Function.update_eq_self]
  have hhm : ∀ u : ℝ, AEMeasurable (h u) μ := fun u ↦ hcm.add (aemeasurable_const.mul (hfm k))
  have hexp_bound : ∀ u ∈ Metric.ball (w k) ρ, ∀ θ : Θ,
      Real.exp (h u θ) ≤
        Real.exp (r * |f k θ| + |f₀ θ| + ∑ m : Fin M, (|w m| + 1) * |f m θ|) := by
    intro u hu θ
    have hu_r : |u - w k| ≤ r := (le_of_lt (Metric.mem_ball.mp hu)).trans (min_le_left r 1)
    have h_diff : h u θ = h (w k) θ + (u - w k) * f k θ := by dsimp only [h]; ring
    refine Real.exp_le_exp.mpr ?_
    rw [h_diff, h_w]
    have h1 : (u - w k) * f k θ ≤ r * |f k θ| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hu_r (abs_nonneg _)
    have h2 : f₀ θ ≤ |f₀ θ| := le_abs_self _
    have h3 : ∑ m : Fin M, w m * f m θ ≤ ∑ m : Fin M, (|w m| + 1) * |f m θ| := by
      refine Finset.sum_le_sum fun m _ ↦ (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    linarith
  have hlin_ge_one : ∀ θ : Θ, (1 : ℝ) ≤ 1 + |f₀ θ| + |g θ| + ∑ m : Fin M, |f m θ| := fun θ ↦ by
    linarith [abs_nonneg (f₀ θ), abs_nonneg (g θ),
      Finset.sum_nonneg (fun m (_ : m ∈ Finset.univ) ↦ abs_nonneg (f m θ))]
  have hexp_le_D : ∀ u ∈ Metric.ball (w k) ρ, ∀ θ : Θ, Real.exp (h u θ) ≤ D θ := by
    intro u hu θ
    have hfac12 : (1 : ℝ) ≤ (1 + |f₀ θ| + |g θ| + ∑ m : Fin M, |f m θ|) * (|f k θ| + 1) := by
      nlinarith [hlin_ge_one θ, abs_nonneg (f k θ)]
    calc Real.exp (h u θ) = 1 * Real.exp (h u θ) := (one_mul _).symm
      _ ≤ ((1 + |f₀ θ| + |g θ| + ∑ m : Fin M, |f m θ|) * (|f k θ| + 1)) *
            Real.exp (r * |f k θ| + |f₀ θ| + ∑ m : Fin M, (|w m| + 1) * |f m θ|) :=
          mul_le_mul hfac12 (hexp_bound u hu θ) (Real.exp_pos _).le (by positivity)
      _ = D θ := by ring
  have hexp_int : ∀ u ∈ Metric.ball (w k) ρ, Integrable (fun θ ↦ Real.exp (h u θ)) μ := by
    intro u hu
    refine hD_int.mono' (hhm u).exp.aestronglyMeasurable (Filter.Eventually.of_forall fun θ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hexp_le_D u hu θ
  have hwk_ball : w k ∈ Metric.ball (w k) ρ := Metric.mem_ball_self hρ_pos
  have hw_exp : Integrable (fun θ ↦ Real.exp (f₀ θ + ∑ m : Fin M, w m * f m θ)) μ := by
    simpa only [← h_w] using hexp_int (w k) hwk_ball
  let Z : ℝ → ℝ := fun u ↦ ∫ θ, Real.exp (h u θ) ∂μ
  let N : ℝ → ℝ := fun u ↦ ∫ θ, (h u θ - g θ) * Real.exp (h u θ) ∂μ
  have hZ_deriv_bound : ∀ u ∈ Metric.ball (w k) ρ, ∀ θ : Θ,
      ‖f k θ * Real.exp (h u θ)‖ ≤ D θ := by
    intro u hu θ
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hfk_le : |f k θ| ≤ (1 + |f₀ θ| + |g θ| + ∑ m : Fin M, |f m θ|) * (|f k θ| + 1) := by
      nlinarith [hlin_ge_one θ, abs_nonneg (f k θ)]
    exact mul_le_mul hfk_le (hexp_bound u hu θ) (Real.exp_pos _).le (by positivity)
  have hZ_diff : Integrable (fun θ ↦ f k θ * Real.exp (h (w k) θ)) μ ∧
      HasDerivAt Z (∫ θ, f k θ * Real.exp (h (w k) θ) ∂μ) (w k) := by
    refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds _ hρ_pos)
      (Filter.Eventually.of_forall fun u ↦ (hhm u).exp.aestronglyMeasurable)
      (hexp_int (w k) hwk_ball)
      (((hfm k).mul (hhm (w k)).exp).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun θ u hu ↦ hZ_deriv_bound u hu θ)
      hD_int
      (Filter.Eventually.of_forall fun θ u _ ↦ ?_)
    have hd : HasDerivAt (fun t ↦ c θ + t * f k θ) (f k θ) u := by
      simpa using ((hasDerivAt_id u).mul_const (f k θ)).const_add (c θ)
    simpa [mul_comm] using hd.exp
  have hN_int : ∀ u ∈ Metric.ball (w k) ρ,
      Integrable (fun θ ↦ (h u θ - g θ) * Real.exp (h u θ)) μ := by
    intro u hu
    have hu_one : |u - w k| ≤ 1 := (le_of_lt (Metric.mem_ball.mp hu)).trans (min_le_right r 1)
    refine (hD_int.const_mul Cw).mono'
      ((((hhm u).sub hgm).mul (hhm u).exp).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun θ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h_lin : |h u θ - g θ| ≤ Cw * (1 + |f₀ θ| + |g θ| + ∑ m : Fin M, |f m θ|) := by
      rw [h_eq_update u θ]
      exact linear_diff_update_le_const_mul f₀ g f w k hu_one θ
    have h_lin' : |h u θ - g θ| ≤
        Cw * ((1 + |f₀ θ| + |g θ| + ∑ m : Fin M, |f m θ|) * (|f k θ| + 1)) := by
      have hnonneg : 0 ≤ 1 + |f₀ θ| + |g θ| + ∑ m : Fin M, |f m θ| := by positivity
      calc |h u θ - g θ| ≤ Cw * (1 + |f₀ θ| + |g θ| + ∑ m : Fin M, |f m θ|) := h_lin
        _ ≤ Cw * ((1 + |f₀ θ| + |g θ| + ∑ m : Fin M, |f m θ|) * (|f k θ| + 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            nlinarith [abs_nonneg (f k θ)]
    calc |h u θ - g θ| * Real.exp (h u θ)
        ≤ (Cw * ((1 + |f₀ θ| + |g θ| + ∑ m : Fin M, |f m θ|) * (|f k θ| + 1))) *
            Real.exp (r * |f k θ| + |f₀ θ| + ∑ m : Fin M, (|w m| + 1) * |f m θ|) :=
          mul_le_mul h_lin' (hexp_bound u hu θ) (Real.exp_pos _).le (by positivity)
      _ = Cw * D θ := by ring
  have hN_deriv_bound : ∀ u ∈ Metric.ball (w k) ρ, ∀ θ : Θ,
      ‖(1 + (h u θ - g θ)) * f k θ * Real.exp (h u θ)‖ ≤ (2 * Cw) * D θ := by
    intro u hu θ
    have hu_one : |u - w k| ≤ 1 := (le_of_lt (Metric.mem_ball.mp hu)).trans (min_le_right r 1)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h_lin : |h u θ - g θ| ≤ Cw * (1 + |f₀ θ| + |g θ| + ∑ m : Fin M, |f m θ|) := by
      rw [h_eq_update u θ]
      exact linear_diff_update_le_const_mul f₀ g f w k hu_one θ
    have h1lin :
        |1 + (h u θ - g θ)| ≤ (2 * Cw) * (1 + |f₀ θ| + |g θ| + ∑ m : Fin M, |f m θ|) := by
      have htri : |1 + (h u θ - g θ)| ≤ 1 + |h u θ - g θ| := by
        simpa [abs_one] using abs_add_le (1 : ℝ) (h u θ - g θ)
      have h1le : (1 : ℝ) ≤ Cw * (1 + |f₀ θ| + |g θ| + ∑ m : Fin M, |f m θ|) := by
        nlinarith [hlin_ge_one θ]
      linarith
    have hfk_le : |f k θ| ≤ |f k θ| + 1 := by linarith
    calc |1 + (h u θ - g θ)| * |f k θ| * Real.exp (h u θ)
        ≤ (2 * Cw * (1 + |f₀ θ| + |g θ| + ∑ m : Fin M, |f m θ|)) * (|f k θ| + 1) *
            Real.exp (r * |f k θ| + |f₀ θ| + ∑ m : Fin M, (|w m| + 1) * |f m θ|) :=
          mul_le_mul (mul_le_mul h1lin hfk_le (abs_nonneg _) (by positivity))
            (hexp_bound u hu θ) (Real.exp_pos _).le (by positivity)
      _ = 2 * Cw * D θ := by ring
  have hN_diff : Integrable (fun θ ↦ (1 + (h (w k) θ - g θ)) * f k θ * Real.exp (h (w k) θ)) μ ∧
      HasDerivAt N (∫ θ, (1 + (h (w k) θ - g θ)) * f k θ * Real.exp (h (w k) θ) ∂μ) (w k) := by
    refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds _ hρ_pos)
      (Filter.Eventually.of_forall fun u ↦
        (((hhm u).sub hgm).mul (hhm u).exp).aestronglyMeasurable)
      (hN_int (w k) hwk_ball)
      (((((aemeasurable_const.add ((hhm (w k)).sub hgm)).mul (hfm k))).mul
        (hhm (w k)).exp).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun θ u hu ↦ hN_deriv_bound u hu θ)
      (hD_int.const_mul (2 * Cw))
      (Filter.Eventually.of_forall fun θ u _ ↦ ?_)
    have hd1 : HasDerivAt (fun t ↦ c θ + t * f k θ - g θ) (f k θ) u := by
      simpa using (((hasDerivAt_id u).mul_const (f k θ)).const_add (c θ)).sub_const (g θ)
    have hd2 : HasDerivAt (fun t ↦ Real.exp (c θ + t * f k θ))
        (Real.exp (c θ + u * f k θ) * f k θ) u := by
      simpa using (((hasDerivAt_id u).mul_const (f k θ)).const_add (c θ)).exp
    convert hd1.mul hd2 using 1
    dsimp only [h]
    ring
  have hprod_int : Integrable (fun θ ↦ (h (w k) θ - g θ) * f k θ * Real.exp (h (w k) θ)) μ := by
    have hsub : (fun θ ↦ (h (w k) θ - g θ) * f k θ * Real.exp (h (w k) θ)) =
        (fun θ ↦ (1 + (h (w k) θ - g θ)) * f k θ * Real.exp (h (w k) θ)) -
          (fun θ ↦ f k θ * Real.exp (h (w k) θ)) := by
      ext θ; simp only [Pi.sub_apply]; ring
    rw [hsub]
    exact hN_diff.1.sub hZ_diff.1
  have h_ev : (fun t : ℝ ↦
      (klDiv (variationalExpProb μ f₀ f (Function.update w k t)) (μ.tilted g)).toReal) =ᶠ[𝓝 (w k)]
      fun t : ℝ ↦ -Real.log (Z t) + Real.log (∫ θ, Real.exp (g θ) ∂μ) + (Z t)⁻¹ * N t := by
    filter_upwards [Metric.ball_mem_nhds (w k) hρ_pos] with t ht
    have htexp :
        Integrable (fun θ ↦ Real.exp (f₀ θ + ∑ m, Function.update w k t m * f m θ)) μ := by
      simpa only [← h_eq_update t] using hexp_int t ht
    have ht_tilt : Integrable (fun θ ↦ f₀ θ + ∑ m, Function.update w k t m * f m θ - g θ)
        (variationalExpProb μ f₀ f (Function.update w k t)) := by
      rw [variationalExpProb_def, integrable_tilted_iff htexp]
      simpa only [smul_eq_mul, mul_comm (Real.exp _), ← h_eq_update t] using hN_int t ht
    rw [toReal_klDiv_variationalExpProb_eq htexp hg_exp ht_tilt,
      variationalExpProb_def, integral_tilted]
    have hZ_eq : variationalPartition μ f₀ f (Function.update w k t) = Z t := by
      simp only [variationalPartition_def, Z, h_eq_update t]
    have hN_eq : ∫ θ, (Real.exp (f₀ θ + ∑ m, Function.update w k t m * f m θ) /
        ∫ x, Real.exp (f₀ x + ∑ m, Function.update w k t m * f m x) ∂μ) •
          (f₀ θ + ∑ m, Function.update w k t m * f m θ - g θ) ∂μ = (Z t)⁻¹ * N t := by
      simp only [smul_eq_mul, div_eq_inv_mul, ← h_eq_update t, Z, N]
      have hfac : ∀ θ, ((∫ x, Real.exp (h t x) ∂μ)⁻¹ * Real.exp (h t θ)) * (h t θ - g θ) =
          (∫ x, Real.exp (h t x) ∂μ)⁻¹ * ((h t θ - g θ) * Real.exp (h t θ)) := by
        intro θ; ring
      simp_rw [hfac, integral_const_mul]
    rw [hZ_eq, hN_eq]
  have hZw_pos : 0 < Z (w k) := by
    simpa only [Z, h_w, ← variationalPartition_def] using variationalPartition_pos hw_exp
  have h_comb : HasDerivAt
      (fun t : ℝ ↦ -Real.log (Z t) + Real.log (∫ θ, Real.exp (g θ) ∂μ) + (Z t)⁻¹ * N t)
      (-((∫ θ, f k θ * Real.exp (h (w k) θ) ∂μ) / Z (w k)) + 0 +
        ((-(∫ θ, f k θ * Real.exp (h (w k) θ) ∂μ) / (Z (w k)) ^ 2) * N (w k) +
          (Z (w k))⁻¹ * ∫ θ, (1 + (h (w k) θ - g θ)) * f k θ * Real.exp (h (w k) θ) ∂μ))
      (w k) := by
    exact (((hZ_diff.2.log hZw_pos.ne').neg).add (hasDerivAt_const (w k) _)).add
      ((hZ_diff.2.inv hZw_pos.ne').mul hN_diff.2)
  refine (h_comb.congr_of_eventuallyEq h_ev).congr_deriv ?_
  have hN_split : ∫ θ, (1 + (h (w k) θ - g θ)) * f k θ * Real.exp (h (w k) θ) ∂μ =
      (∫ θ, f k θ * Real.exp (h (w k) θ) ∂μ) +
        ∫ θ, (h (w k) θ - g θ) * f k θ * Real.exp (h (w k) θ) ∂μ := by
    rw [← integral_add hZ_diff.1 hprod_int]
    congr 1 with θ
    ring
  let q_w := variationalExpProb μ f₀ f w
  have hq_def : q_w = μ.tilted (fun θ ↦ f₀ θ + ∑ m : Fin M, w m * f m θ) :=
    variationalExpProb_def μ f₀ f w
  have hqw_prob : IsProbabilityMeasure q_w := isProbabilityMeasure_variationalExpProb hw_exp
  have hX_int : Integrable (f k) q_w := by
    rw [hq_def, integrable_tilted_iff hw_exp]
    simpa only [smul_eq_mul, mul_comm (Real.exp _), ← h_w] using hZ_diff.1
  have hY_int : Integrable (fun θ ↦ h (w k) θ - g θ) q_w := by
    rw [hq_def, integrable_tilted_iff hw_exp]
    simpa only [smul_eq_mul, mul_comm (Real.exp _), ← h_w] using hN_int (w k) hwk_ball
  have hXY_int : Integrable (fun θ ↦ f k θ * (h (w k) θ - g θ)) q_w := by
    rw [hq_def, integrable_tilted_iff hw_exp]
    have heq : (fun θ ↦ Real.exp (f₀ θ + ∑ m : Fin M, w m * f m θ) •
        (f k θ * (h (w k) θ - g θ))) =
        fun θ ↦ (h (w k) θ - g θ) * f k θ * Real.exp (h (w k) θ) := by
      ext θ; simp only [smul_eq_mul, ← h_w]; ring
    rw [heq]
    exact hprod_int
  have hcov_eq : -cov[f k, fun θ ↦ g θ - (f₀ θ + ∑ m : Fin M, w m * f m θ); q_w] =
      (∫ θ, f k θ * (h (w k) θ - g θ) ∂q_w) -
        (∫ θ, f k θ ∂q_w) * (∫ θ, h (w k) θ - g θ ∂q_w) := by
    have hneg : (fun θ ↦ g θ - (f₀ θ + ∑ m : Fin M, w m * f m θ)) =
        fun θ ↦ -(h (w k) θ - g θ) := by
      ext θ; rw [h_w]; ring
    rw [hneg, covariance_fun_neg_right, neg_neg, covariance]
    let mx : ℝ := ∫ x, f k x ∂q_w
    let my : ℝ := ∫ x, (h (w k) x - g x) ∂q_w
    have hexpand :
        (fun θ ↦ (f k θ - q_w[f k]) * ((h (w k) θ - g θ) - q_w[fun θ ↦ h (w k) θ - g θ])) =
        (fun θ ↦ (f k θ * (h (w k) θ - g θ) - mx * (h (w k) θ - g θ)) -
          (f k θ * my - mx * my)) := by
      ext θ; dsimp only [mx, my]; ring
    have hint1 : Integrable (fun θ ↦ f k θ * (h (w k) θ - g θ) - mx * (h (w k) θ - g θ)) q_w :=
      hXY_int.sub (hY_int.const_mul mx)
    have hint2 : Integrable (fun θ ↦ f k θ * my - mx * my) q_w :=
      (hX_int.mul_const my).sub (integrable_const _)
    rw [integral_congr_ae (Filter.Eventually.of_forall (congrFun hexpand)),
      integral_sub hint1 hint2,
      integral_sub hXY_int (hY_int.const_mul mx),
      integral_sub (hX_int.mul_const my) (integrable_const _),
      integral_const_mul, integral_mul_const, integral_const, probReal_univ, one_smul]
    dsimp only [mx, my]
    ring
  have hqX : ∫ θ, f k θ ∂q_w = (Z (w k))⁻¹ * ∫ θ, f k θ * Real.exp (h (w k) θ) ∂μ := by
    rw [hq_def, integral_tilted]
    simp only [smul_eq_mul, div_eq_inv_mul, ← h_w, Z]
    have heq : ∀ θ, ((∫ x, Real.exp (h (w k) x) ∂μ)⁻¹ * Real.exp (h (w k) θ)) * f k θ =
        (∫ x, Real.exp (h (w k) x) ∂μ)⁻¹ * (f k θ * Real.exp (h (w k) θ)) := fun θ ↦ by ring
    simp_rw [heq, integral_const_mul]
  have hqY : ∫ θ, h (w k) θ - g θ ∂q_w = (Z (w k))⁻¹ * N (w k) := by
    rw [hq_def, integral_tilted]
    simp only [smul_eq_mul, div_eq_inv_mul, ← h_w, Z, N]
    have heq : ∀ θ,
        ((∫ x, Real.exp (h (w k) x) ∂μ)⁻¹ * Real.exp (h (w k) θ)) * (h (w k) θ - g θ) =
        (∫ x, Real.exp (h (w k) x) ∂μ)⁻¹ * ((h (w k) θ - g θ) * Real.exp (h (w k) θ)) :=
      fun θ ↦ by ring
    simp_rw [heq, integral_const_mul]
  have hqXY : ∫ θ, f k θ * (h (w k) θ - g θ) ∂q_w =
      (Z (w k))⁻¹ * ∫ θ, (h (w k) θ - g θ) * f k θ * Real.exp (h (w k) θ) ∂μ := by
    rw [hq_def, integral_tilted]
    simp only [smul_eq_mul, div_eq_inv_mul, ← h_w, Z]
    have heq : ∀ θ, ((∫ x, Real.exp (h (w k) x) ∂μ)⁻¹ * Real.exp (h (w k) θ)) *
        (f k θ * (h (w k) θ - g θ)) =
        (∫ x, Real.exp (h (w k) x) ∂μ)⁻¹ * ((h (w k) θ - g θ) * f k θ * Real.exp (h (w k) θ)) :=
      fun θ ↦ by ring
    simp_rw [heq, integral_const_mul]
  rw [hN_split, hcov_eq, hqX, hqY, hqXY]
  have hZne : Z (w k) ≠ 0 := hZw_pos.ne'
  field_simp
  ring

end KLGradient

/-! ### 3. Counterexample to Literal $B^2(\nu_t)$ Inner Product (`KL_Coresets.tex:14–18, 32`) -/

section Counterexample

private lemma bool_ae_iff_forall {μ : Measure Bool} (hμ : ∀ b : Bool, μ {b} ≠ 0)
    {P : Bool → Prop} : (∀ᵐ b ∂μ, P b) ↔ ∀ b : Bool, P b := by
  constructor
  · intro hae b
    by_contra hb
    have hnull : μ {b} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hb) (ae_iff.mp hae)
    exact hμ b hnull
  · intro h
    exact Filter.Eventually.of_forall h

private lemma integral_bool_eq {μ : Measure Bool} [IsFiniteMeasure μ] (φ : Bool → ℝ) :
    ∫ b, φ b ∂μ = μ.real {true} * φ true + μ.real {false} * φ false := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool, smul_eq_mul, smul_eq_mul]

/-- **Counterexample to literal $B^2(\nu_t)$ inner product (`KL_Coresets.tex:14–18, 32`)**: On
`Θ := Bool` with uniform
probability measure `μ`, `M = 1`, `b₁ : BayesMeasure μ` with density `(e⁻¹, e¹)` (`≠ μ`),
`ν : BayesMeasure μ` with density proportional to `(e⁻², e²)`, and `ν₀` the probability
representative of `b₁` (`w₀ = 1`), the literal $B^2(\nu_0)$ basis element collapses (`b₁' = 0`),
giving vanishing inner products (`⟪b₁', b₁'⟫ = 0`, `⟪b₁', ν' - ν₀'⟫ = 0`, `⟪b₁', ν'⟫ = 0`) and a
singular zero Gram matrix `G_lit = 0` (`¬ IsUnit G_lit.det`) despite `ν₀.toMeasure ≠ ν.toMeasure`.
Using tangent-space covariances instead gives positive Fisher information `4 / (e⁻¹ + e¹)² > 0`,
nonzero gradient covariance `4 / (e⁻¹ + e¹)² ≠ 0`, and sends `w₀ = 1` to `w₁ = 2` (matching `ν`)
in one step. -/
theorem counterexample_kl_literal_bhs_inner :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (b₁ ν₀ ν : BayesMeasure μ) (_ : IsProbabilityMeasure ν₀.toMeasure)
      (_ : IsProbabilityMeasure ν.toMeasure)
      (b₁' ν₀' ν' : BayesHilbertSpace ν₀.toMeasure),
      μ {true} = (1 / 2 : ℝ≥0) ∧ μ {false} = (1 / 2 : ℝ≥0) ∧
      (∀ b : Bool, (b₁.toMeasure.rnDeriv μ b).toReal =
        if b then Real.exp 1 else Real.exp (-1)) ∧
      (Quotient.mk (bayesSetoid μ) ν₀ : BayesLinearSpace μ) = Quotient.mk (bayesSetoid μ) b₁ ∧
      ν₀.toMeasure ≠ μ ∧
      ν₀.toMeasure ≠ ν.toMeasure ∧
      (Quotient.mk (bayesSetoid ν₀.toMeasure)
        { toMeasure := b₁.toMeasure, sigmaFinite := b₁.sigmaFinite,
          ac_base := b₁.ac_base.trans ν₀.base_ac,
          base_ac := ν₀.ac_base.trans b₁.base_ac } : BayesLinearSpace ν₀.toMeasure) =
        b₁'.toLinear ∧
      (Quotient.mk (bayesSetoid ν₀.toMeasure)
        (BayesMeasure.self ν₀.toMeasure) : BayesLinearSpace ν₀.toMeasure) = ν₀'.toLinear ∧
      (Quotient.mk (bayesSetoid ν₀.toMeasure)
        { toMeasure := ν.toMeasure, sigmaFinite := ν.sigmaFinite,
          ac_base := ν.ac_base.trans ν₀.base_ac,
          base_ac := ν₀.ac_base.trans ν.base_ac } : BayesLinearSpace ν₀.toMeasure) =
        ν'.toLinear ∧
      b₁' = 0 ∧
      ⟪b₁', b₁'⟫_ℝ = 0 ∧
      ⟪b₁', ν' - ν₀'⟫_ℝ = 0 ∧
      ⟪b₁', ν'⟫_ℝ = 0 ∧
      (let G_lit : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ ⟪b₁', b₁'⟫_ℝ
       G_lit = 0 ∧ ¬ IsUnit G_lit.det) ∧
      (let logP : Bool → ℝ := fun b ↦ Real.log (b₁.toMeasure.rnDeriv μ b).toReal
       let logRN : Bool → ℝ := fun b ↦ Real.log (ν.toMeasure.rnDeriv ν₀.toMeasure b).toReal
       let G_cov : Matrix (Fin 1) (Fin 1) ℝ :=
         Matrix.of fun _ _ ↦ cov[logP, logP; ν₀.toMeasure]
       let r_cov : Fin 1 → ℝ := fun _ ↦ cov[logP, logRN; ν₀.toMeasure]
       let w₀ : Fin 1 → ℝ := fun _ ↦ 1
       let w₁ : Fin 1 → ℝ := w₀ + G_cov⁻¹ *ᵥ r_cov
       cov[logP, logP; ν₀.toMeasure] = 4 / (Real.exp (-1) + Real.exp 1) ^ 2 ∧
       0 < cov[logP, logP; ν₀.toMeasure] ∧
       cov[logP, logRN; ν₀.toMeasure] = 4 / (Real.exp (-1) + Real.exp 1) ^ 2 ∧
       cov[logP, logRN; ν₀.toMeasure] ≠ 0 ∧
       w₁ 0 = 2 ∧
       variationalExpProb μ 0 (fun (_ : Fin 1) ↦ logP) w₁ = ν.toMeasure) := by
  let μ : Measure Bool :=
    (((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true) +
    (((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false)
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one, ← ENNReal.coe_add]
    norm_num⟩
  have hμ_true : μ {true} = (1 / 2 : ℝ≥0) := by simp [μ]
  have hμ_false : μ {false} = (1 / 2 : ℝ≥0) := by simp [μ]
  have hμ_pos : ∀ b : Bool, μ {b} ≠ 0 := by
    intro b; cases b <;> simp [hμ_true, hμ_false]
  let logP₀ : Bool → ℝ := fun b ↦ if b then 1 else -1
  let w₁ : Bool → ℝ := fun b ↦ Real.exp (logP₀ b)
  have hw₁_meas : AEMeasurable w₁ μ := (Measurable.of_discrete).aemeasurable
  have hw₁_pos : ∀ᵐ b ∂μ, 0 < w₁ b := Filter.Eventually.of_forall fun _ ↦ Real.exp_pos _
  let b₁ : BayesMeasure μ := BayesMeasure.ofWithDensityOfReal hw₁_meas hw₁_pos
  have hb₁_rn : ∀ b : Bool, (b₁.toMeasure.rnDeriv μ b).toReal =
      if b then Real.exp 1 else Real.exp (-1) := by
    have hae := Measure.rnDeriv_withDensity₀ μ hw₁_meas.ennreal_ofReal
    have hall := (bool_ae_iff_forall hμ_pos).mp hae
    intro b
    rw [BayesMeasure.ofWithDensityOfReal_toMeasure, hall b,
      ENNReal.toReal_ofReal (Real.exp_pos _).le]
    cases b <;> simp [logP₀]
  have hZ₁_pos : 0 < ∫ b, Real.exp (logP₀ b) ∂μ := integral_exp_pos Integrable.of_finite
  let ν₀_meas : Measure Bool := μ.tilted logP₀
  have hν₀_prob : IsProbabilityMeasure ν₀_meas := isProbabilityMeasure_tilted Integrable.of_finite
  let ν₀ : BayesMeasure μ :=
    { toMeasure := ν₀_meas
      sigmaFinite := inferInstance
      ac_base := tilted_absolutelyContinuous μ logP₀
      base_ac := absolutelyContinuous_tilted Integrable.of_finite }
  have hν₀_eq_b₁ : (Quotient.mk (bayesSetoid μ) ν₀ : BayesLinearSpace μ) =
      Quotient.mk (bayesSetoid μ) b₁ := by
    refine Quotient.sound ((bayesEquiv_def _ _ _).mpr ⟨(∫ b, Real.exp (logP₀ b) ∂μ)⁻¹,
      inv_pos.mpr hZ₁_pos, ?_⟩)
    change μ.tilted logP₀ = ENNReal.ofReal (∫ b, Real.exp (logP₀ b) ∂μ)⁻¹ •
      μ.withDensity (fun b ↦ ENNReal.ofReal (Real.exp (logP₀ b)))
    rw [Measure.tilted]
    ext s hs
    rw [withDensity_apply _ hs, smul_apply, withDensity_apply _ hs, smul_eq_mul,
      ← lintegral_const_mul _ (Measurable.of_discrete)]
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun b ↦ ?_)
    dsimp only
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_pos.mpr hZ₁_pos).le]
  have hZ₁_val : ∫ b, Real.exp (logP₀ b) ∂μ = (Real.exp 1 + Real.exp (-1)) / 2 := by
    rw [integral_bool_eq]
    have hrt : μ.real {true} = 1 / 2 := by simp [Measure.real, hμ_true]
    have hrf : μ.real {false} = 1 / 2 := by simp [Measure.real, hμ_false]
    rw [hrt, hrf]
    simp only [logP₀, ↓reduceIte, Bool.false_eq_true]
    ring
  have hν₀_true : ν₀.toMeasure.real {true} = Real.exp 1 / (Real.exp (-1) + Real.exp 1) := by
    change (μ.tilted logP₀).real {true} = _
    rw [measureReal_def, tilted_apply_eq_ofReal_integral _ _,
      integral_singleton, ENNReal.toReal_ofReal (by positivity)]
    have hrt : μ.real {true} = 1 / 2 := by simp [Measure.real, hμ_true]
    rw [hrt, hZ₁_val]
    simp only [smul_eq_mul, logP₀, ↓reduceIte]
    have hden : 0 < Real.exp (-1) + Real.exp 1 := by positivity
    field_simp
    ring
  have hν₀_false : ν₀.toMeasure.real {false} = Real.exp (-1) / (Real.exp (-1) + Real.exp 1) := by
    change (μ.tilted logP₀).real {false} = _
    rw [measureReal_def, tilted_apply_eq_ofReal_integral _ _,
      integral_singleton, ENNReal.toReal_ofReal (by positivity)]
    have hrf : μ.real {false} = 1 / 2 := by simp [Measure.real, hμ_false]
    rw [hrf, hZ₁_val]
    simp only [smul_eq_mul, logP₀, Bool.false_eq_true, ↓reduceIte]
    have hden : 0 < Real.exp (-1) + Real.exp 1 := by positivity
    field_simp
    ring
  have hν₀_ne : ν₀.toMeasure ≠ μ := by
    intro h
    have htr := congrArg (fun m : Measure Bool ↦ m.real {true}) h
    rw [hν₀_true, show μ.real {true} = 1 / 2 from by simp [Measure.real, hμ_true]] at htr
    have hden : 0 < Real.exp (-1) + Real.exp 1 := by positivity
    have heq : 2 * Real.exp 1 = Real.exp (-1) + Real.exp 1 := by
      have h1 := (div_eq_div_iff hden.ne' two_ne_zero).mp htr
      linarith
    have hlt : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
    linarith
  let ν_meas : Measure Bool := μ.tilted (fun b ↦ 2 * logP₀ b)
  have hν_prob : IsProbabilityMeasure ν_meas := isProbabilityMeasure_tilted Integrable.of_finite
  let ν : BayesMeasure μ :=
    { toMeasure := ν_meas
      sigmaFinite := inferInstance
      ac_base := tilted_absolutelyContinuous μ _
      base_ac := absolutelyContinuous_tilted Integrable.of_finite }
  let b₁BM : BayesMeasure ν₀.toMeasure :=
    { toMeasure := b₁.toMeasure
      sigmaFinite := b₁.sigmaFinite
      ac_base := b₁.ac_base.trans ν₀.base_ac
      base_ac := ν₀.ac_base.trans b₁.base_ac }
  let νBM : BayesMeasure ν₀.toMeasure :=
    { toMeasure := ν.toMeasure
      sigmaFinite := ν.sigmaFinite
      ac_base := ν.ac_base.trans ν₀.base_ac
      base_ac := ν₀.ac_base.trans ν.base_ac }
  have hmem_bool : ∀ (e : BayesMeasure ν₀.toMeasure),
      MemBayesL2 ν₀.toMeasure (Quotient.mk (bayesSetoid ν₀.toMeasure) e) := by
    intro e
    rw [memBayesL2_mk_iff]
    refine MemLp.of_bound (Measurable.of_discrete).aestronglyMeasurable
      (|Real.log (e.toMeasure.rnDeriv ν₀.toMeasure true).toReal| +
       |Real.log (e.toMeasure.rnDeriv ν₀.toMeasure false).toReal|)
      (Filter.Eventually.of_forall fun b ↦ ?_)
    cases b <;> simp only [Real.norm_eq_abs]
    · linarith [abs_nonneg (Real.log (e.toMeasure.rnDeriv ν₀.toMeasure true).toReal)]
    · linarith [abs_nonneg (Real.log (e.toMeasure.rnDeriv ν₀.toMeasure false).toReal)]
  let b₁' : BayesHilbertSpace ν₀.toMeasure :=
    ⟨Quotient.mk (bayesSetoid ν₀.toMeasure) b₁BM, hmem_bool b₁BM⟩
  let ν₀' : BayesHilbertSpace ν₀.toMeasure := 0
  let ν' : BayesHilbertSpace ν₀.toMeasure :=
    ⟨Quotient.mk (bayesSetoid ν₀.toMeasure) νBM, hmem_bool νBM⟩
  have hb₁'_zero : b₁' = 0 := by
    ext1
    change (Quotient.mk (bayesSetoid ν₀.toMeasure) b₁BM : BayesLinearSpace ν₀.toMeasure) = 0
    rw [BayesLinearSpace.zero_def, BayesLinearSpace.mk_eq_mk_iff, bayesEquiv_def]
    refine ⟨∫ b, Real.exp (logP₀ b) ∂μ, hZ₁_pos, ?_⟩
    change μ.withDensity (fun b ↦ ENNReal.ofReal (Real.exp (logP₀ b))) =
      ENNReal.ofReal (∫ b, Real.exp (logP₀ b) ∂μ) • μ.tilted logP₀
    rw [Measure.tilted]
    ext s hs
    rw [withDensity_apply _ hs, smul_apply, withDensity_apply _ hs, smul_eq_mul,
      ← lintegral_const_mul _ (Measurable.of_discrete)]
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun b ↦ ?_)
    dsimp only
    rw [← ENNReal.ofReal_mul hZ₁_pos.le, mul_div_cancel₀ _ hZ₁_pos.ne']
  have hν_eq_tilted : ν.toMeasure = ν₀.toMeasure.tilted logP₀ := by
    change μ.tilted (fun b ↦ 2 * logP₀ b) = (μ.tilted logP₀).tilted logP₀
    rw [tilted_tilted Integrable.of_finite]
    congr with b
    simp only [Pi.add_apply]
    ring
  have hν₀_pos : ∀ b : Bool, ν₀.toMeasure {b} ≠ 0 := by
    intro b h0
    have h0' : ν₀.toMeasure.real {b} = 0 := by simp [Measure.real, h0]
    cases b
    · rw [hν₀_false] at h0'
      have : 0 < Real.exp (-1) / (Real.exp (-1) + Real.exp 1) := by positivity
      linarith
    · rw [hν₀_true] at h0'
      have : 0 < Real.exp 1 / (Real.exp (-1) + Real.exp 1) := by positivity
      linarith
  let logP : Bool → ℝ := fun b ↦ Real.log (b₁.toMeasure.rnDeriv μ b).toReal
  have hlogP_eq : logP = logP₀ := by
    ext b
    dsimp only [logP]
    rw [hb₁_rn b]
    cases b <;> simp [logP₀]
  let logRN : Bool → ℝ := fun b ↦ Real.log (ν.toMeasure.rnDeriv ν₀.toMeasure b).toReal
  have hlogRN_eq : ∃ c : ℝ, logRN = fun b ↦ logP₀ b - c := by
    refine ⟨Real.log (∫ t, Real.exp (logP₀ t) ∂ν₀.toMeasure), ?_⟩
    have hae := log_rnDeriv_tilted_left_self
      (μ := ν₀.toMeasure) (f := logP₀) Integrable.of_finite
    rw [← hν_eq_tilted] at hae
    ext b
    exact (bool_ae_iff_forall hν₀_pos).mp hae b
  have hcov_pp : cov[logP, logP; ν₀.toMeasure] = 4 / (Real.exp (-1) + Real.exp 1) ^ 2 := by
    have hm_logP₀ : MemLp logP₀ 2 ν₀.toMeasure :=
      MemLp.of_bound (Measurable.of_discrete).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun b ↦ by cases b <;> simp [logP₀])
    rw [hlogP_eq, covariance_eq_sub hm_logP₀ hm_logP₀]
    change (∫ b, logP₀ b * logP₀ b ∂ν₀.toMeasure) - (∫ b, logP₀ b ∂ν₀.toMeasure) *
      (∫ b, logP₀ b ∂ν₀.toMeasure) = _
    rw [integral_bool_eq, integral_bool_eq, hν₀_true, hν₀_false]
    simp only [logP₀, ↓reduceIte, Bool.false_eq_true, mul_one]
    have hexp_prod : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hden : Real.exp (-1) + Real.exp 1 ≠ 0 := by positivity
    field_simp
    have hring : (Real.exp (-1) + Real.exp 1) * (Real.exp 1 + Real.exp (-1)) -
        (Real.exp 1 + -Real.exp (-1)) ^ 2 = 4 * (Real.exp 1 * Real.exp (-1)) := by ring
    rw [hring, hexp_prod, mul_one]
  have hcov_pr : cov[logP, logRN; ν₀.toMeasure] = 4 / (Real.exp (-1) + Real.exp 1) ^ 2 := by
    rcases hlogRN_eq with ⟨c, hc⟩
    rw [hc, covariance_sub_const_right Integrable.of_finite c, ← hlogP_eq, hcov_pp]
  have hν₀_ne_ν : ν₀.toMeasure ≠ ν.toMeasure := by
    intro h
    have hrn := (bool_ae_iff_forall hν₀_pos).mp (Measure.rnDeriv_self ν₀.toMeasure)
    have hlog0 : logRN = 0 := by
      ext b
      simp [logRN, ← h, hrn b]
    have hcov0 : cov[logP, logRN; ν₀.toMeasure] = 0 := by
      rw [hlog0]
      simp
    rw [hcov_pr] at hcov0
    have hpos : 0 < 4 / (Real.exp (-1) + Real.exp 1) ^ 2 := by positivity
    linarith
  have hcov_pos : 0 < cov[logP, logP; ν₀.toMeasure] := by
    rw [hcov_pp]
    positivity
  let v : ℝ := cov[logP, logP; ν₀.toMeasure]
  let G_cov : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ v
  have hG_det : G_cov.det = v := by simp [G_cov]
  have hG_unit : IsUnit G_cov.det := by rw [hG_det]; exact Ne.isUnit hcov_pos.ne'
  have hmul : G_cov *ᵥ (fun _ : Fin 1 ↦ (1 : ℝ)) = fun _ ↦ cov[logP, logRN; ν₀.toMeasure] := by
    ext i; fin_cases i; simp [G_cov, Matrix.mulVec, dotProduct, v, hcov_pp, hcov_pr]
  have hsol : G_cov⁻¹ *ᵥ (fun _ ↦ cov[logP, logRN; ν₀.toMeasure]) = fun _ ↦ 1 := by
    rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hG_unit, Matrix.one_mulVec]
  refine ⟨μ, hμ_prob, b₁, ν₀, ν, hν₀_prob, hν_prob, b₁', ν₀', ν',
    hμ_true, hμ_false, hb₁_rn, hν₀_eq_b₁, hν₀_ne, hν₀_ne_ν, rfl,
    BayesLinearSpace.zero_def.symm, rfl, hb₁'_zero, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hb₁'_zero]
  · simp [hb₁'_zero]
  · simp [hb₁'_zero]
  · refine ⟨?_, ?_⟩
    · ext i j; simp [hb₁'_zero]
    · simp [hb₁'_zero]
  · refine ⟨hcov_pp, hcov_pos, hcov_pr, ?_, ?_, ?_⟩
    · rw [hcov_pr]; positivity
    · change ((fun _ : Fin 1 ↦ (1 : ℝ)) + G_cov⁻¹ *ᵥ
        (fun _ ↦ cov[logP, logRN; ν₀.toMeasure])) 0 = 2
      rw [Pi.add_apply, hsol]
      norm_num
    · have hw₁_eq : (fun _ : Fin 1 ↦ (1 : ℝ)) +
          G_cov⁻¹ *ᵥ (fun _ ↦ cov[logP, logRN; ν₀.toMeasure]) = fun _ ↦ 2 := by
        ext i
        rw [Pi.add_apply, hsol]
        norm_num
      change variationalExpProb μ 0 (fun (_ : Fin 1) ↦ logP)
        ((fun _ : Fin 1 ↦ (1 : ℝ)) +
          G_cov⁻¹ *ᵥ (fun _ ↦ cov[logP, logRN; ν₀.toMeasure])) = ν.toMeasure
      rw [hw₁_eq, variationalExpProb_def, hlogP_eq]
      change μ.tilted (fun b ↦ 0 + ∑ m : Fin 1, (2 : ℝ) * logP₀ b) = ν.toMeasure
      simp only [zero_add, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      rfl

end Counterexample

/-! ### 4. Repaired Tangent BHS Inner Product, Projection Cancellation, and Naik Update -/

section TangentRepairAndNaik

variable {Θ : Type*} [MeasurableSpace Θ]

/-- Tangent-space element $b^{\mathrm{tan}} = \exp(f) \odot \nu_t \in B^2(\nu_t)$ associated to
a square-integrable log-density feature $f \in L^2(\nu_t)$. -/
def tangentBHS {ν_t : Measure Θ} [IsFiniteMeasure ν_t] {f : Θ → ℝ} (hf : MemLp f 2 ν_t) :
    BayesHilbertSpace ν_t :=
  bayesHilbertSpaceWithDensityPos
    hf.aestronglyMeasurable.aemeasurable.exp
    (Filter.Eventually.of_forall fun _ ↦ Real.exp_pos _)
    (hf.ae_eq (Filter.Eventually.of_forall fun θ ↦ (Real.log_exp (f θ)).symm))

private lemma tangentBHS_def_aux {ν_t : Measure Θ} [IsFiniteMeasure ν_t] {f : Θ → ℝ}
    (hf : MemLp f 2 ν_t) :
    tangentBHS hf = bayesHilbertSpaceWithDensityPos
      hf.aestronglyMeasurable.aemeasurable.exp
      (Filter.Eventually.of_forall fun _ ↦ Real.exp_pos _)
      (hf.ae_eq (Filter.Eventually.of_forall fun θ ↦ (Real.log_exp (f θ)).symm)) := rfl

/-- Definitional formula for `tangentBHS`. -/
theorem tangentBHS_def {ν_t : Measure Θ} [IsFiniteMeasure ν_t] {f : Θ → ℝ} (hf : MemLp f 2 ν_t) :
    tangentBHS hf = bayesHilbertSpaceWithDensityPos
      hf.aestronglyMeasurable.aemeasurable.exp
      (Filter.Eventually.of_forall fun _ ↦ Real.exp_pos _)
      (hf.ae_eq (Filter.Eventually.of_forall fun θ ↦ (Real.log_exp (f θ)).symm)) :=
  tangentBHS_def_aux hf

/-- Repaired tangent-space inner product identity: for any probability measure `ν_t` and
$f_m, f_k \in L^2(\nu_t)$, the covariance $\mathrm{Cov}_{\nu_t}(f_m, f_k)$ equals the inner
product $\langle b_m^{\mathrm{tan}}, b_k^{\mathrm{tan}} \rangle_{B^2(\nu_t)}$ where
$b_m^{\mathrm{tan}}$ has density $\exp(f_m)$ with respect to $\nu_t$. -/
theorem cov_eq_bhs_inner_tangent {ν_t : Measure Θ} [IsProbabilityMeasure ν_t]
    {f_m f_k : Θ → ℝ} (hm : MemLp f_m 2 ν_t) (hk : MemLp f_k 2 ν_t) :
    cov[f_m, f_k; ν_t] = ⟪tangentBHS hm, tangentBHS hk⟫_ℝ := by
  symm
  rw [covariance, ← (clrEquiv ν_t).inner_map_map (tangentBHS hm) (tangentBHS hk),
    Submodule.coe_inner, L2.inner_def, tangentBHS_def, tangentBHS_def]
  have hae_m := clrEquiv_withDensity_pos_ae
    hm.aestronglyMeasurable.aemeasurable.exp
    (Filter.Eventually.of_forall fun _ ↦ Real.exp_pos _)
    (hm.ae_eq (Filter.Eventually.of_forall fun θ ↦ (Real.log_exp (f_m θ)).symm))
  have hae_k := clrEquiv_withDensity_pos_ae
    hk.aestronglyMeasurable.aemeasurable.exp
    (Filter.Eventually.of_forall fun _ ↦ Real.exp_pos _)
    (hk.ae_eq (Filter.Eventually.of_forall fun θ ↦ (Real.log_exp (f_k θ)).symm))
  refine integral_congr_ae ?_
  filter_upwards [hae_m, hae_k] with θ hθm hθk
  rw [hθm, hθk, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
  simp_rw [Real.log_exp, average_eq_integral]

/-- Covariance against a log-Radon–Nikodym derivative in $B^2(\nu_t)$ equals the tangent-space
inner product $\langle b_m^{\mathrm{tan}}, \nu \rangle_{B^2(\nu_t)}$. -/
theorem cov_eq_bhs_inner_tangent_target {ν_t : Measure Θ} [IsProbabilityMeasure ν_t]
    {f_m : Θ → ℝ} (hm : MemLp f_m 2 ν_t) (ν : BayesMeasure ν_t)
    (hνL2 : MemBayesL2 ν_t (Quotient.mk (bayesSetoid ν_t) ν)) :
    cov[f_m, fun θ ↦ Real.log (ν.toMeasure.rnDeriv ν_t θ).toReal; ν_t] =
      ⟪tangentBHS hm, ⟨Quotient.mk (bayesSetoid ν_t) ν, hνL2⟩⟫_ℝ := by
  symm
  rw [covariance, ← (clrEquiv ν_t).inner_map_map (tangentBHS hm)
      ⟨Quotient.mk (bayesSetoid ν_t) ν, hνL2⟩,
    Submodule.coe_inner, L2.inner_def, tangentBHS_def]
  have hae_m := clrEquiv_withDensity_pos_ae
    hm.aestronglyMeasurable.aemeasurable.exp
    (Filter.Eventually.of_forall fun _ ↦ Real.exp_pos _)
    (hm.ae_eq (Filter.Eventually.of_forall fun θ ↦ (Real.log_exp (f_m θ)).symm))
  have hae_ν := clrEquiv_apply_ae ν hνL2
  refine integral_congr_ae ?_
  filter_upwards [hae_m, hae_ν] with θ hθm hθν
  rw [hθm, hθν, RCLike.inner_apply, RCLike.conj_to_real, mul_comm, clrRaw_def]
  simp_rw [Real.log_exp, average_eq_integral]

/-- In `BayesLinearSpace μ`, shifting a base measure `ν_t : BayesMeasure μ` (`μ ≪ ν_t ≪ μ`)
by adding the dictionary element $\exp(f)\,\mu$ produces $\exp(f)\,\nu_t$, confirming that
`tangentBHS` represents $b \oplus \nu_t$ shifted to base measure $\nu_t$. -/
theorem tangentBHS_eq_add_bayesLinear {μ : Measure Θ} [IsFiniteMeasure μ]
    (ν_t : BayesMeasure μ) {f : Θ → ℝ} (hf : AEMeasurable f μ) :
    (Quotient.mk (bayesSetoid μ) (BayesMeasure.ofWithDensityOfReal hf.exp
        (Filter.Eventually.of_forall fun _ ↦ Real.exp_pos _)) : BayesLinearSpace μ) +
      Quotient.mk (bayesSetoid μ) ν_t =
      Quotient.mk (bayesSetoid μ)
        { toMeasure := ν_t.toMeasure.withDensity (fun θ ↦ ENNReal.ofReal (Real.exp (f θ)))
          sigmaFinite := SigmaFinite.withDensity_of_ne_top' (fun _ ↦ ENNReal.ofReal_ne_top)
          ac_base := (withDensity_absolutelyContinuous _ _).trans ν_t.ac_base
          base_ac := ν_t.base_ac.trans (absolutelyContinuous_withDensity_ofReal
            (hf.mono_ac ν_t.ac_base).exp
            (Filter.Eventually.of_forall fun _ ↦ Real.exp_pos _)) } := by
  have hrn_pos : ∀ᵐ θ ∂μ, 0 < (ν_t.toMeasure.rnDeriv μ θ).toReal := by
    filter_upwards [Measure.rnDeriv_pos' ν_t.base_ac,
      Measure.rnDeriv_lt_top ν_t.toMeasure μ] with θ h0 ht
    exact ENNReal.toReal_pos h0.ne' ht.ne
  have hν_eq : (Quotient.mk (bayesSetoid μ) ν_t : BayesLinearSpace μ) =
      Quotient.mk (bayesSetoid μ) (BayesMeasure.ofWithDensityOfReal
        ((Measure.measurable_rnDeriv ν_t.toMeasure μ).ennreal_toReal.aemeasurable) hrn_pos) := by
    refine Quotient.sound ((bayesEquiv_def _ _ _).mpr ⟨1, one_pos, ?_⟩)
    rw [ENNReal.ofReal_one, one_smul, BayesMeasure.ofWithDensityOfReal_toMeasure]
    calc ν_t.toMeasure = μ.withDensity (ν_t.toMeasure.rnDeriv μ) :=
          (Measure.withDensity_rnDeriv_eq ν_t.toMeasure μ ν_t.ac_base).symm
      _ = μ.withDensity (fun θ ↦ ENNReal.ofReal (ν_t.toMeasure.rnDeriv μ θ).toReal) :=
          withDensity_congr_ae (by
            filter_upwards [Measure.rnDeriv_lt_top ν_t.toMeasure μ] with θ ht
            exact (ENNReal.ofReal_toReal ht.ne).symm)
  rw [hν_eq, BayesLinearSpace.add_withDensity_ofReal, BayesLinearSpace.mk_eq_mk_iff,
    bayesEquiv_def]
  refine ⟨1, one_pos, ?_⟩
  rw [ENNReal.ofReal_one, one_smul, BayesMeasure.ofWithDensityOfReal_toMeasure]
  have hwd : (μ.withDensity (ν_t.toMeasure.rnDeriv μ)).withDensity
      (fun θ ↦ ENNReal.ofReal (Real.exp (f θ))) =
      ν_t.toMeasure.withDensity (fun θ ↦ ENNReal.ofReal (Real.exp (f θ))) := by
    rw [Measure.withDensity_rnDeriv_eq ν_t.toMeasure μ ν_t.ac_base]
  dsimp only
  rw [← hwd, ← withDensity_mul₀ (Measure.measurable_rnDeriv _ _).aemeasurable
    hf.exp.ennreal_ofReal]
  refine withDensity_congr_ae ?_
  filter_upwards [Measure.rnDeriv_lt_top ν_t.toMeasure μ] with θ ht
  simp only [Pi.mul_apply]
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal ht.ne, mul_comm]

/-- **Barfoot projection cancellation (`KL_Coresets.tex:14–18`)**:
for an invertible covariance Gram matrix $G_{mk} = \mathrm{Cov}_{q_w}(f_m, f_k)$,
$$w + G^{-1}\mathrm{Cov}_{q_w}\bigl(f, g - (f_0 + \sum_k w_k f_k)\bigr) =
G^{-1}\mathrm{Cov}_{q_w}(f, g - f_0).$$ -/
theorem barfoot_projection_cancellation {M : ℕ} {q_w : Measure Θ} [IsFiniteMeasure q_w]
    {f₀ g : Θ → ℝ} {f : Fin M → Θ → ℝ} (w : Fin M → ℝ)
    (hfL2 : ∀ m : Fin M, MemLp (f m) 2 q_w) (hf₀L2 : MemLp f₀ 2 q_w) (hgL2 : MemLp g 2 q_w)
    (hG : (Matrix.of fun m k ↦ cov[f m, f k; q_w]).det ≠ 0) :
    let G : Matrix (Fin M) (Fin M) ℝ := Matrix.of fun m k ↦ cov[f m, f k; q_w]
    w + G⁻¹ *ᵥ (fun m ↦ cov[f m, fun θ ↦ g θ - (f₀ θ + ∑ k : Fin M, w k * f k θ); q_w]) =
      G⁻¹ *ᵥ (fun m ↦ cov[f m, fun θ ↦ g θ - f₀ θ; q_w]) := by
  intro G
  have hG_unit : IsUnit G.det := Ne.isUnit hG
  have hsum_mem : MemLp (fun θ ↦ ∑ k : Fin M, w k * f k θ) 2 q_w := by
    have hmem : MemLp (∑ k : Fin M, fun θ ↦ w k * f k θ) 2 q_w :=
      memLp_finsetSum' Finset.univ fun k _ ↦ (hfL2 k).const_mul (w k)
    have heq : (fun θ ↦ ∑ k : Fin M, w k * f k θ) = ∑ k : Fin M, fun θ ↦ w k * f k θ := by
      ext θ; simp only [Finset.sum_apply]
    rwa [heq]
  have hvec : (fun m ↦ cov[f m, fun θ ↦ g θ - (f₀ θ + ∑ k : Fin M, w k * f k θ); q_w]) =
      (fun m ↦ cov[f m, fun θ ↦ g θ - f₀ θ; q_w]) - G *ᵥ w := by
    ext m
    have hfun : (fun θ ↦ g θ - (f₀ θ + ∑ k : Fin M, w k * f k θ)) =
        fun θ ↦ (g θ - f₀ θ) - ∑ k : Fin M, w k * f k θ := by
      ext θ; ring
    have hgf₀L2 : MemLp (fun θ ↦ g θ - f₀ θ) 2 q_w := hgL2.sub hf₀L2
    rw [hfun, covariance_fun_sub_right (hfL2 m) hgf₀L2 hsum_mem, Pi.sub_apply]
    congr 1
    rw [covariance_fun_sum_right (fun k ↦ (hfL2 k).const_mul (w k)) (hfL2 m)]
    simp only [G, Matrix.mulVec, dotProduct, Matrix.of_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [covariance_const_mul_right, mul_comm]
  rw [hvec, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul G hG_unit, Matrix.one_mulVec]
  abel

/-- Quasi-Newton KL Bayesian coreset update of Naik et al. (`KL_Coresets.tex:32`) with step size
`η`, projecting each updated coordinate onto `[0, ∞)` by `max 0 _`. -/
def naikCoresetUpdate {M N : ℕ} {𝒳 : Type*} (π₀ : Measure Θ) (l : Θ → 𝒳 → ℝ)
    (z : Fin M → 𝒳) (x : Fin N → 𝒳) (η : ℝ) (w : Fin M → ℝ) (m : Fin M) : ℝ :=
  let f : Fin M → Θ → ℝ := fun j θ ↦ Real.log (l θ (z j))
  let q_w : Measure Θ := coresetPosterior π₀ l w z
  let G : Matrix (Fin M) (Fin M) ℝ := Matrix.of fun i j ↦ cov[f i, f j; q_w]
  let rhs : Fin M → ℝ := fun i ↦
    cov[f i, fun θ ↦ logLikelihood l x θ - coresetLogLikelihood l w z θ; q_w]
  max 0 ((w + η • (G⁻¹ *ᵥ rhs)) m)

private lemma naikCoresetUpdate_def_aux {M N : ℕ} {𝒳 : Type*} (π₀ : Measure Θ)
    (l : Θ → 𝒳 → ℝ) (z : Fin M → 𝒳) (x : Fin N → 𝒳) (η : ℝ) (w : Fin M → ℝ) (m : Fin M) :
    naikCoresetUpdate π₀ l z x η w m =
      max 0 ((w + η • ((Matrix.of fun i j ↦
        cov[fun θ ↦ Real.log (l θ (z i)), fun θ ↦ Real.log (l θ (z j));
          coresetPosterior π₀ l w z])⁻¹ *ᵥ
        (fun i ↦ cov[fun θ ↦ Real.log (l θ (z i)),
          fun θ ↦ logLikelihood l x θ - coresetLogLikelihood l w z θ;
          coresetPosterior π₀ l w z]))) m) := rfl

/-- Definitional formula for `naikCoresetUpdate`. -/
theorem naikCoresetUpdate_def {M N : ℕ} {𝒳 : Type*} (π₀ : Measure Θ) (l : Θ → 𝒳 → ℝ)
    (z : Fin M → 𝒳) (x : Fin N → 𝒳) (η : ℝ) (w : Fin M → ℝ) (m : Fin M) :
    naikCoresetUpdate π₀ l z x η w m =
      max 0 ((w + η • ((Matrix.of fun i j ↦
        cov[fun θ ↦ Real.log (l θ (z i)), fun θ ↦ Real.log (l θ (z j));
          coresetPosterior π₀ l w z])⁻¹ *ᵥ
        (fun i ↦ cov[fun θ ↦ Real.log (l θ (z i)),
          fun θ ↦ logLikelihood l x θ - coresetLogLikelihood l w z θ;
          coresetPosterior π₀ l w z]))) m) :=
  naikCoresetUpdate_def_aux π₀ l z x η w m

/-- Every weight produced by `naikCoresetUpdate` is non-negative (`w ∈ ℝ^M_{≥ 0}`). -/
@[simp]
theorem naikCoresetUpdate_nonneg {M N : ℕ} {𝒳 : Type*} (π₀ : Measure Θ) (l : Θ → 𝒳 → ℝ)
    (z : Fin M → 𝒳) (x : Fin N → 𝒳) (η : ℝ) (w : Fin M → ℝ) (m : Fin M) :
    0 ≤ naikCoresetUpdate π₀ l z x η w m := by
  rw [naikCoresetUpdate_def]
  exact le_max_left 0 _

/-- When `η = 1` and the unthresholded quasi-Newton step stays inside `[0, ∞)`,
`naikCoresetUpdate` matches the projected Barfoot update `G⁻¹ Cov(f, log L_x)`
(`KL_Coresets.tex:18, 32`). -/
theorem naikCoresetUpdate_eq_barfoot_of_nonneg {M N : ℕ} {𝒳 : Type*} (π₀ : Measure Θ)
    (l : Θ → 𝒳 → ℝ) (z : Fin M → 𝒳) (x : Fin N → 𝒳) (w : Fin M → ℝ) (m : Fin M)
    [IsFiniteMeasure (coresetPosterior π₀ l w z)]
    (hfL2 : ∀ j : Fin M, MemLp (fun θ ↦ Real.log (l θ (z j))) 2 (coresetPosterior π₀ l w z))
    (hgL2 : MemLp (logLikelihood l x) 2 (coresetPosterior π₀ l w z))
    (hG : (Matrix.of fun i j ↦ cov[fun θ ↦ Real.log (l θ (z i)),
      fun θ ↦ Real.log (l θ (z j)); coresetPosterior π₀ l w z]).det ≠ 0)
    (hnn : 0 ≤ (w + (Matrix.of fun i j ↦ cov[fun θ ↦ Real.log (l θ (z i)),
      fun θ ↦ Real.log (l θ (z j)); coresetPosterior π₀ l w z])⁻¹ *ᵥ
      (fun i ↦ cov[fun θ ↦ Real.log (l θ (z i)),
        fun θ ↦ logLikelihood l x θ - coresetLogLikelihood l w z θ;
        coresetPosterior π₀ l w z])) m) :
    naikCoresetUpdate π₀ l z x 1 w m =
      ((Matrix.of fun i j ↦ cov[fun θ ↦ Real.log (l θ (z i)),
        fun θ ↦ Real.log (l θ (z j)); coresetPosterior π₀ l w z])⁻¹ *ᵥ
        (fun i ↦ cov[fun θ ↦ Real.log (l θ (z i)), logLikelihood l x;
          coresetPosterior π₀ l w z])) m := by
  rw [naikCoresetUpdate_def, one_smul, max_eq_right hnn]
  have hcan := barfoot_projection_cancellation (q_w := coresetPosterior π₀ l w z)
    (f₀ := 0) (g := logLikelihood l x) (f := fun j θ ↦ Real.log (l θ (z j)))
    w hfL2 (MemLp.zero) hgL2 hG
  simpa only [Pi.zero_apply, zero_add, sub_zero, coresetLogLikelihood_def] using
    congrFun hcan m

/-- Link between the constrained Bayesian coreset KL objective (`KL_Coresets.tex:28`) and the
Barfoot variational objective `eq:Barfoot_KL` when $\mu = \pi_0$:
$$\mathrm{KL}(\pi_{w,z} \| \pi) = \mathrm{KL}\bigl(q_w \| \pi\bigr)$$
for all $w \in \mathbb{R}^M$ (in particular $w \ge 0$), where `coresetBHS` and `postBHS`
represent $\pi_{w,z}$ and $\pi$ in `BayesLinearSpace π₀`. -/
theorem klDiv_coresetPosterior_bayesPosterior_eq {M N : ℕ} {𝒳 : Type*}
    (π₀ : Measure Θ) [IsFiniteMeasure π₀] [NeZero π₀]
    (l : Θ → 𝒳 → ℝ) (w : Fin M → ℝ) (z : Fin M → 𝒳) (x : Fin N → 𝒳)
    (hzm : ∀ m : Fin M, AEMeasurable (fun θ ↦ l θ (z m)) π₀)
    (hzpos : ∀ m : Fin M, ∀ᵐ θ ∂π₀, 0 < l θ (z m))
    (hzL2 : ∀ m : Fin M, MemLp (fun θ ↦ Real.log (l θ (z m))) 2 π₀)
    (hzInt : Integrable (coresetLikelihood l w z) π₀)
    (hxm : ∀ n : Fin N, AEMeasurable (fun θ ↦ l θ (x n)) π₀)
    (hxpos : ∀ n : Fin N, ∀ᵐ θ ∂π₀, 0 < l θ (x n))
    (hxL2 : ∀ n : Fin N, MemLp (fun θ ↦ Real.log (l θ (x n))) 2 π₀)
    (hxInt : Integrable (fullLikelihood l x) π₀) :
    klDiv (coresetPosterior π₀ l w z) (bayesPosterior π₀ l x) =
      klDiv (variationalExpProb π₀ 0 (fun m θ ↦ Real.log (l θ (z m))) w)
        (π₀.tilted (logLikelihood l x)) ∧
      (Quotient.mk (bayesSetoid π₀)
        (coresetPosteriorBM (BayesMeasure.self π₀) w z hzm hzpos hzInt) :
        BayesLinearSpace π₀) =
        (coresetBHS 0 l w z hzm hzpos hzL2).toLinear ∧
      (Quotient.mk (bayesSetoid π₀)
        (bayesPosteriorBM (BayesMeasure.self π₀) hxm hxpos hxInt) :
        BayesLinearSpace π₀) =
        (postBHS 0 l x hxm hxpos hxL2).toLinear := by
  refine ⟨?_, ?_, ?_⟩
  · rw [variationalExpProb_zero_offset_eq_coresetPosterior π₀ l w z hzpos,
      tilted_logLikelihood_eq_bayesPosterior π₀ l x hxpos]
  · have h0 : (0 : BayesHilbertSpace π₀) =
        ⟨Quotient.mk (bayesSetoid π₀) (BayesMeasure.self π₀), memBayesL2_zero π₀⟩ :=
      BayesHilbertSpace.ext BayesLinearSpace.zero_def
    simpa only [← h0] using coresetBHS_represents_coresetPosterior
      (BayesMeasure.self π₀) (memBayesL2_zero π₀) w z hzm hzpos hzL2 hzInt
  · have h0 : (0 : BayesHilbertSpace π₀) =
        ⟨Quotient.mk (bayesSetoid π₀) (BayesMeasure.self π₀), memBayesL2_zero π₀⟩ :=
      BayesHilbertSpace.ext BayesLinearSpace.zero_def
    simpa only [← h0] using postBHS_represents_bayesPosterior
      (BayesMeasure.self π₀) (memBayesL2_zero π₀) hxm hxpos hxL2 hxInt

/-- Constrained non-negative KL minimization equality (`KL_Coresets.tex:28`):
$$\inf_{w \in \mathbb{R}^M_{\ge 0}} \mathrm{KL}(\pi_{w,z} \| \pi) =
\inf_{w \in \mathbb{R}^M_{\ge 0}} \mathrm{KL}(q_w \| \pi_0^{\text{tilted}}(\mathcal{L})).$$ -/
theorem iInf_nonneg_klDiv_coresetPosterior_eq {M N : ℕ} {𝒳 : Type*}
    (π₀ : Measure Θ) (l : Θ → 𝒳 → ℝ) (z : Fin M → 𝒳) (x : Fin N → 𝒳)
    (hzpos : ∀ m : Fin M, ∀ᵐ θ ∂π₀, 0 < l θ (z m))
    (hxpos : ∀ n : Fin N, ∀ᵐ θ ∂π₀, 0 < l θ (x n)) :
    (⨅ w ∈ {w : Fin M → ℝ | ∀ m : Fin M, 0 ≤ w m},
        klDiv (coresetPosterior π₀ l w z) (bayesPosterior π₀ l x)) =
      ⨅ w ∈ {w : Fin M → ℝ | ∀ m : Fin M, 0 ≤ w m},
        klDiv (variationalExpProb π₀ 0 (fun m θ ↦ Real.log (l θ (z m))) w)
          (π₀.tilted (logLikelihood l x)) := by
  refine iInf_congr fun w ↦ iInf_congr fun _ ↦ ?_
  rw [variationalExpProb_zero_offset_eq_coresetPosterior π₀ l w z hzpos,
    tilted_logLikelihood_eq_bayesPosterior π₀ l x hxpos]

end TangentRepairAndNaik

end Papers.arxiv_2304_09053

end
