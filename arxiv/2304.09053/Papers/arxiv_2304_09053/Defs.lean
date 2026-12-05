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

public import PaperLib.Statistics.Bayesian.BayesHilbertSpace
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Core Definitions for Bayes Hilbert Spaces and Posterior Approximation

Core Bayesian inference, coreset approximation, centered log-ratio feature map, and logistic
regression definitions for George Wynne's *"Bayes Hilbert Spaces for Posterior Approximation"*
(`arXiv:2304.09053`, Sections 2.2, 3, and 4).

## Main declarations

* `fullLikelihood`, `logLikelihood`, `evidence`, `bayesPosterior`, `postBHS`: Bayes' theorem
  density update (Eq. `eq:Bayes_rule`), posterior probability measure, coherence with
  `BayesLinearSpace` (Eq. `eq:post_in_BHS`), and `BayesHilbertSpace` CLR decomposition
  (Eq. `eq:CLR_post`).
* `coresetLikelihood`, `coresetLogLikelihood`, `coresetEvidence`, `coresetPosterior`,
  `coresetBHS`: Bayesian coreset likelihood and posterior approximation (Eq. `eq:coreset_aprx`),
  additive-linear Hilbert space form, and CLR decomposition (Eq. `eq:CLR_coreset`).
* `phiMu`, `phiMuLp`: centered log-likelihood feature map $\phi_\mu(x) \in L^2(\mu)$
  (Eq. `eq:BHS_kernel`), identified with `clrEquiv μ` of single-datum Bayes Hilbert elements.
* `logisticLikelihood`, `logisticPosterior`, `logisticBayesTheoremExample`: logistic regression
  likelihood, posterior under standard multivariate Gaussian prior, and CLR formula
  (Example `exp:log_reg_intro`).
-/

public section

noncomputable section

namespace Papers.arxiv_2304_09053

open MeasureTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace BigOperators

/-! ### 1. Bayes' Theorem and Bayes Hilbert Space Representation -/

section BayesTheorem

variable {Θ 𝒳 : Type*}

/-- Full i.i.d. data likelihood $L(\theta) = \prod_{n=1}^{N} l(\theta, x_n)$. -/
@[expose] def fullLikelihood {N : ℕ} (l : Θ → 𝒳 → ℝ) (x : Fin N → 𝒳) (θ : Θ) : ℝ :=
  ∏ n : Fin N, l θ (x n)

/-- Definitional formula for `fullLikelihood`. -/
theorem fullLikelihood_def {N : ℕ} (l : Θ → 𝒳 → ℝ) (x : Fin N → 𝒳) (θ : Θ) :
    fullLikelihood l x θ = ∏ n : Fin N, l θ (x n) := rfl

/-- Total log-likelihood $\mathcal{L}(\theta) = \sum_{n=1}^{N} \log l(\theta, x_n)$. -/
@[expose] def logLikelihood {N : ℕ} (l : Θ → 𝒳 → ℝ) (x : Fin N → 𝒳) (θ : Θ) : ℝ :=
  ∑ n : Fin N, Real.log (l θ (x n))

/-- Definitional formula for `logLikelihood`. -/
theorem logLikelihood_def {N : ℕ} (l : Θ → 𝒳 → ℝ) (x : Fin N → 𝒳) (θ : Θ) :
    logLikelihood l x θ = ∑ n : Fin N, Real.log (l θ (x n)) := rfl

/-- Positivity of `fullLikelihood` when every datum likelihood factor is positive. -/
theorem fullLikelihood_pos {N : ℕ} {l : Θ → 𝒳 → ℝ} {x : Fin N → 𝒳} {θ : Θ}
    (hl : ∀ n : Fin N, 0 < l θ (x n)) : 0 < fullLikelihood l x θ :=
  Finset.prod_pos fun n _ ↦ hl n

/-- Logarithm of `fullLikelihood` equals `logLikelihood` when each factor is positive. -/
theorem log_fullLikelihood_eq {N : ℕ} {l : Θ → 𝒳 → ℝ} {x : Fin N → 𝒳} {θ : Θ}
    (hl : ∀ n : Fin N, 0 < l θ (x n)) :
    Real.log (fullLikelihood l x θ) = logLikelihood l x θ := by
  simp only [fullLikelihood, logLikelihood]
  exact Real.log_prod (fun n _ ↦ (hl n).ne')

variable [MeasurableSpace Θ]

/-- A.e. positivity of `fullLikelihood` when each factor is a.e. positive. -/
theorem fullLikelihood_pos_ae {N : ℕ} {μ : Measure Θ} {l : Θ → 𝒳 → ℝ} {x : Fin N → 𝒳}
    (hlpos : ∀ n : Fin N, ∀ᵐ θ ∂μ, 0 < l θ (x n)) :
    ∀ᵐ θ ∂μ, 0 < fullLikelihood l x θ :=
  (ae_all_iff.mpr hlpos).mono fun _ hθ ↦ fullLikelihood_pos hθ

/-- A.e. measurability of `fullLikelihood` when each factor is a.e. measurable. -/
theorem aemeasurable_fullLikelihood {N : ℕ} {μ : Measure Θ} {l : Θ → 𝒳 → ℝ} {x : Fin N → 𝒳}
    (hlm : ∀ n : Fin N, AEMeasurable (fun θ ↦ l θ (x n)) μ) :
    AEMeasurable (fullLikelihood l x) μ := by
  change AEMeasurable (fun θ ↦ fullLikelihood l x θ) μ
  simpa only [fullLikelihood_def] using Finset.aemeasurable_fun_prod Finset.univ fun n _ ↦ hlm n

/-- Model evidence (normalizing constant) $Z = \mathbb{E}_{\pi_0}[L]$. -/
@[expose] def evidence {N : ℕ} (π₀ : Measure Θ) (l : Θ → 𝒳 → ℝ) (x : Fin N → 𝒳) : ℝ :=
  ∫ θ, fullLikelihood l x θ ∂π₀

/-- Definitional formula for `evidence`. -/
theorem evidence_def {N : ℕ} (π₀ : Measure Θ) (l : Θ → 𝒳 → ℝ) (x : Fin N → 𝒳) :
    evidence π₀ l x = ∫ θ, fullLikelihood l x θ ∂π₀ := rfl

/-- Evidence written via `exp (logLikelihood)` when likelihood factors are a.e. positive. -/
theorem evidence_eq_integral_exp_logLikelihood {N : ℕ} {π₀ : Measure Θ} {l : Θ → 𝒳 → ℝ}
    {x : Fin N → 𝒳} (hlpos : ∀ n : Fin N, ∀ᵐ θ ∂π₀, 0 < l θ (x n)) :
    evidence π₀ l x = ∫ θ, Real.exp (logLikelihood l x θ) ∂π₀ := by
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.mpr hlpos] with θ hθ
  rw [← log_fullLikelihood_eq hθ, Real.exp_log (fullLikelihood_pos hθ)]

/-- Strict positivity of `evidence` for a nontrivial prior, a.e. positive factors, and
integrable full likelihood. -/
theorem evidence_pos {N : ℕ} {π₀ : Measure Θ} [NeZero π₀] {l : Θ → 𝒳 → ℝ} {x : Fin N → 𝒳}
    (hlpos : ∀ n : Fin N, ∀ᵐ θ ∂π₀, 0 < l θ (x n))
    (hLint : Integrable (fullLikelihood l x) π₀) :
    0 < evidence π₀ l x := by
  have hpos := fullLikelihood_pos_ae hlpos
  have hnn : 0 ≤ᵐ[π₀] fullLikelihood l x := hpos.mono fun _ h ↦ h.le
  rw [evidence, integral_pos_iff_support_of_nonneg_ae hnn hLint]
  have hsupp : π₀ (Function.support (fullLikelihood l x)) = π₀ univ := by
    refine measure_congr ?_
    filter_upwards [hpos] with θ hθ
    exact ⟨fun _ ↦ mem_univ θ, fun _ ↦ Function.mem_support.mpr hθ.ne'⟩
  rw [hsupp]
  exact Measure.measure_univ_pos.mpr (NeZero.ne π₀)

/-- Posterior measure $\pi$ given by Bayes' rule
$\frac{d\pi}{d\pi_0} = Z^{-1} L$ (Eq. `eq:Bayes_rule`). -/
@[expose] def bayesPosterior {N : ℕ} (π₀ : Measure Θ) (l : Θ → 𝒳 → ℝ) (x : Fin N → 𝒳) :
    Measure Θ :=
  π₀.withDensity (fun θ ↦ ENNReal.ofReal ((evidence π₀ l x)⁻¹ * fullLikelihood l x θ))

/-- Definitional formula for `bayesPosterior`. -/
theorem bayesPosterior_def {N : ℕ} (π₀ : Measure Θ) (l : Θ → 𝒳 → ℝ) (x : Fin N → 𝒳) :
    bayesPosterior π₀ l x =
      π₀.withDensity (fun θ ↦ ENNReal.ofReal ((evidence π₀ l x)⁻¹ * fullLikelihood l x θ)) :=
  rfl

/-- Bayes' rule Radon–Nikodym identity $\frac{d\pi}{d\pi_0} =_{\pi_0\text{-a.e.}} Z^{-1} L$
(Eq. `eq:Bayes_rule`). -/
theorem bayesPosterior_rnDeriv_eq {N : ℕ} {π₀ : Measure Θ} [SigmaFinite π₀]
    {l : Θ → 𝒳 → ℝ} {x : Fin N → 𝒳} (hlm : ∀ n : Fin N, AEMeasurable (fun θ ↦ l θ (x n)) π₀) :
    (bayesPosterior π₀ l x).rnDeriv π₀ =ᵐ[π₀]
      fun θ ↦ ENNReal.ofReal ((evidence π₀ l x)⁻¹ * fullLikelihood l x θ) := by
  have hmeas : AEMeasurable
      (fun θ ↦ ENNReal.ofReal ((evidence π₀ l x)⁻¹ * fullLikelihood l x θ)) π₀ :=
    ((aemeasurable_fullLikelihood hlm).const_mul _).ennreal_ofReal
  exact Measure.rnDeriv_withDensity₀ π₀ hmeas

/-- `bayesPosterior π₀ l x` is a probability measure whenever `π₀ ≠ 0`, likelihood factors are
a.e. positive, and `fullLikelihood l x` is `π₀`-integrable. -/
theorem isProbabilityMeasure_bayesPosterior {N : ℕ} {π₀ : Measure Θ} [NeZero π₀]
    {l : Θ → 𝒳 → ℝ} {x : Fin N → 𝒳}
    (hlpos : ∀ n : Fin N, ∀ᵐ θ ∂π₀, 0 < l θ (x n))
    (hLint : Integrable (fullLikelihood l x) π₀) :
    IsProbabilityMeasure (bayesPosterior π₀ l x) := by
  constructor
  rw [bayesPosterior, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hZ : 0 < evidence π₀ l x := evidence_pos hlpos hLint
  have hnn : 0 ≤ᵐ[π₀] fun θ ↦ (evidence π₀ l x)⁻¹ * fullLikelihood l x θ := by
    filter_upwards [fullLikelihood_pos_ae hlpos] with θ hθ
    exact mul_nonneg (inv_pos.mpr hZ).le hθ.le
  have hint_mul : Integrable (fun θ ↦ (evidence π₀ l x)⁻¹ * fullLikelihood l x θ) π₀ :=
    hLint.const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint_mul hnn, integral_const_mul,
    ← evidence_def, inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]

private lemma bayesMeasure_neZero_of_neZero {μ : Measure Θ} [NeZero μ] (π₀ : BayesMeasure μ) :
    NeZero π₀.toMeasure :=
  ⟨fun h ↦ NeZero.ne μ (Measure.absolutelyContinuous_zero_iff.mp (h ▸ π₀.base_ac))⟩

/-- Posterior measure `bayesPosterior π₀.toMeasure l x` packaged as a `BayesMeasure μ` when
`π₀ : BayesMeasure μ` and `fullLikelihood l x` is `π₀`-integrable. -/
def bayesPosteriorBM {N : ℕ} {μ : Measure Θ} [NeZero μ] (π₀ : BayesMeasure μ)
    {l : Θ → 𝒳 → ℝ} {x : Fin N → 𝒳}
    (hlm : ∀ n : Fin N, AEMeasurable (fun θ ↦ l θ (x n)) μ)
    (hlpos : ∀ n : Fin N, ∀ᵐ θ ∂μ, 0 < l θ (x n))
    (hLint : Integrable (fullLikelihood l x) π₀.toMeasure) :
    BayesMeasure μ :=
  have : NeZero π₀.toMeasure := bayesMeasure_neZero_of_neZero π₀
  let hlposπ : ∀ n : Fin N, ∀ᵐ θ ∂π₀.toMeasure, 0 < l θ (x n) :=
    fun n ↦ π₀.ac_base (hlpos n)
  let hlmπ : ∀ n : Fin N, AEMeasurable (fun θ ↦ l θ (x n)) π₀.toMeasure :=
    fun n ↦ (hlm n).mono_ac π₀.ac_base
  have : IsProbabilityMeasure (bayesPosterior π₀.toMeasure l x) :=
    isProbabilityMeasure_bayesPosterior hlposπ hLint
  let hZ : 0 < evidence π₀.toMeasure l x := evidence_pos hlposπ hLint
  { toMeasure := bayesPosterior π₀.toMeasure l x
    sigmaFinite := inferInstance
    ac_base := (withDensity_absolutelyContinuous _ _).trans π₀.ac_base
    base_ac := π₀.base_ac.trans (absolutelyContinuous_withDensity_ofReal
      ((aemeasurable_fullLikelihood hlmπ).const_mul _)
      (by
        filter_upwards [fullLikelihood_pos_ae hlposπ] with θ hθ
        exact mul_pos (inv_pos.mpr hZ) hθ)) }

private lemma bayesPosteriorBM_toMeasure_aux {N : ℕ} {μ : Measure Θ} [NeZero μ]
    (π₀ : BayesMeasure μ) {l : Θ → 𝒳 → ℝ} {x : Fin N → 𝒳}
    (hlm : ∀ n : Fin N, AEMeasurable (fun θ ↦ l θ (x n)) μ)
    (hlpos : ∀ n : Fin N, ∀ᵐ θ ∂μ, 0 < l θ (x n))
    (hLint : Integrable (fullLikelihood l x) π₀.toMeasure) :
    (bayesPosteriorBM π₀ hlm hlpos hLint).toMeasure = bayesPosterior π₀.toMeasure l x := rfl

/-- Underlying measure of `bayesPosteriorBM` is `bayesPosterior π₀.toMeasure l x`. -/
@[simp]
theorem bayesPosteriorBM_toMeasure {N : ℕ} {μ : Measure Θ} [NeZero μ] (π₀ : BayesMeasure μ)
    {l : Θ → 𝒳 → ℝ} {x : Fin N → 𝒳}
    (hlm : ∀ n : Fin N, AEMeasurable (fun θ ↦ l θ (x n)) μ)
    (hlpos : ∀ n : Fin N, ∀ᵐ θ ∂μ, 0 < l θ (x n))
    (hLint : Integrable (fullLikelihood l x) π₀.toMeasure) :
    (bayesPosteriorBM π₀ hlm hlpos hLint).toMeasure = bayesPosterior π₀.toMeasure l x :=
  bayesPosteriorBM_toMeasure_aux π₀ hlm hlpos hLint

private lemma withDensity_mul_rnDeriv_eq_of_ac {μ ν : Measure Θ} [SigmaFinite μ] [SigmaFinite ν]
    (hνμ : ν ≪ μ) {g : Θ → ℝ} (hgm : AEMeasurable g μ) (hg_nn : ∀ᵐ θ ∂μ, 0 ≤ g θ) :
    ν.withDensity (fun θ ↦ ENNReal.ofReal (g θ)) =
      μ.withDensity (fun θ ↦ ENNReal.ofReal ((ν.rnDeriv μ θ).toReal * g θ)) := by
  have h1 : ν.withDensity (fun θ ↦ ENNReal.ofReal (g θ)) =
      (μ.withDensity (ν.rnDeriv μ)).withDensity (fun θ ↦ ENNReal.ofReal (g θ)) := by
    rw [Measure.withDensity_rnDeriv_eq ν μ hνμ]
  rw [h1, ← withDensity_mul₀ (Measure.measurable_rnDeriv ν μ).aemeasurable hgm.ennreal_ofReal]
  refine withDensity_congr_ae ?_
  filter_upwards [Measure.rnDeriv_lt_top ν μ, hg_nn] with θ htop _
  simp only [Pi.mul_apply]
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal htop.ne]

private lemma bayesEquiv_withDensity_scaled_rnDeriv {μ : Measure Θ} [SigmaFinite μ]
    (π₀ : BayesMeasure μ) {c : ℝ} (hc : 0 < c) {g : Θ → ℝ} (hgm : AEMeasurable g μ)
    (hgpos : ∀ᵐ θ ∂μ, 0 < g θ) :
    (π₀.toMeasure.withDensity (fun θ ↦ ENNReal.ofReal (c * g θ))) =
      ENNReal.ofReal c • μ.withDensity (fun θ ↦ ENNReal.ofReal
        ((π₀.toMeasure.rnDeriv μ θ).toReal * g θ)) := by
  have h1 : π₀.toMeasure.withDensity (fun θ ↦ ENNReal.ofReal (c * g θ)) =
      μ.withDensity (fun θ ↦ ENNReal.ofReal ((π₀.toMeasure.rnDeriv μ θ).toReal * (c * g θ))) := by
    refine withDensity_mul_rnDeriv_eq_of_ac π₀.ac_base (hgm.const_mul c) ?_
    exact hgpos.mono fun _ h ↦ mul_nonneg hc.le h.le
  rw [h1]
  have h2 : μ.withDensity (fun θ ↦ ENNReal.ofReal ((π₀.toMeasure.rnDeriv μ θ).toReal * (c * g θ))) =
      μ.withDensity (fun θ ↦ ENNReal.ofReal c *
        ENNReal.ofReal ((π₀.toMeasure.rnDeriv μ θ).toReal * g θ)) := by
    refine withDensity_congr_ae ?_
    filter_upwards [hgpos] with θ hθ
    rw [← ENNReal.ofReal_mul hc.le]
    congr 1
    ring
  rw [h2]
  ext s hs
  rw [withDensity_apply _ hs, smul_apply, withDensity_apply _ hs, smul_eq_mul,
    lintegral_const_mul' (ENNReal.ofReal c) _ ENNReal.ofReal_ne_top]

private lemma aemeasurable_finset_prod_rpow {μ : Measure Θ} {K : ℕ}
    (s : Finset (Fin K)) (w : Fin K → ℝ) (f : Fin K → Θ → ℝ)
    (hfm : ∀ k : Fin K, AEMeasurable (f k) μ) :
    AEMeasurable (fun θ ↦ ∏ k ∈ s, f k θ ^ w k) μ :=
  Finset.aemeasurable_fun_prod s fun k _ ↦ (hfm k).pow_const (w k)

private lemma finset_prod_rpow_pos_ae {μ : Measure Θ} {K : ℕ}
    (s : Finset (Fin K)) (w : Fin K → ℝ) (f : Fin K → Θ → ℝ)
    (hfpos : ∀ k : Fin K, ∀ᵐ θ ∂μ, 0 < f k θ) :
    ∀ᵐ θ ∂μ, 0 < ∏ k ∈ s, f k θ ^ w k := by
  have hae : ∀ᵐ θ ∂μ, ∀ k : Fin K, 0 < f k θ := ae_all_iff.mpr hfpos
  filter_upwards [hae] with θ hθ
  exact Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos (hθ k) (w k)

private lemma sum_ofWithDensityOfReal_eq {μ : Measure Θ} [SigmaFinite μ] {K : ℕ}
    (w : Fin K → ℝ) (f : Fin K → Θ → ℝ)
    (hfm : ∀ k : Fin K, AEMeasurable (f k) μ) (hfpos : ∀ k : Fin K, ∀ᵐ θ ∂μ, 0 < f k θ) :
    ∑ k : Fin K, w k •
        (Quotient.mk (bayesSetoid μ)
          (BayesMeasure.ofWithDensityOfReal (hfm k) (hfpos k)) : BayesLinearSpace μ) =
      Quotient.mk (bayesSetoid μ)
        (BayesMeasure.ofWithDensityOfReal
          (aemeasurable_finset_prod_rpow Finset.univ w f hfm)
          (finset_prod_rpow_pos_ae Finset.univ w f hfpos)) := by
  classical
  have hrec : ∀ s : Finset (Fin K),
      ∑ k ∈ s, w k •
          (Quotient.mk (bayesSetoid μ)
            (BayesMeasure.ofWithDensityOfReal (hfm k) (hfpos k)) : BayesLinearSpace μ) =
        Quotient.mk (bayesSetoid μ)
          (BayesMeasure.ofWithDensityOfReal
            (aemeasurable_finset_prod_rpow s w f hfm)
            (finset_prod_rpow_pos_ae s w f hfpos)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, BayesLinearSpace.zero_def, BayesLinearSpace.mk_eq_mk_iff,
        bayesEquiv_def]
      refine ⟨1, one_pos, ?_⟩
      rw [ENNReal.ofReal_one, one_smul, BayesMeasure.self_toMeasure,
        BayesMeasure.ofWithDensityOfReal_toMeasure]
      ext t ht
      simp [Finset.prod_empty]
    | @insert k s hks ih =>
      rw [Finset.sum_insert hks, ih, BayesLinearSpace.smul_withDensity_ofReal,
        BayesLinearSpace.add_withDensity_ofReal]
      congr 1
      refine BayesMeasure.ext (withDensity_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_))
      simp only [Pi.mul_apply, Finset.prod_insert hks]
  exact hrec Finset.univ

/-- Bayes' theorem in `BayesLinearSpace π₀`: the posterior class equals the sum of single-datum
likelihood classes $p_{\pi,\pi_0} =_B L =_B \bigoplus_{n=1}^{N} l_{x_n}$ (Eq. `eq:post_in_BHS`). -/
theorem bayesPosterior_eq_sum_bayesLinear {N : ℕ} {π₀ : Measure Θ} [SigmaFinite π₀] [NeZero π₀]
    {l : Θ → 𝒳 → ℝ} {x : Fin N → 𝒳}
    (hlm : ∀ n : Fin N, AEMeasurable (fun θ ↦ l θ (x n)) π₀)
    (hlpos : ∀ n : Fin N, ∀ᵐ θ ∂π₀, 0 < l θ (x n))
    (hLint : Integrable (fullLikelihood l x) π₀) :
    (Quotient.mk (bayesSetoid π₀)
        (bayesPosteriorBM (BayesMeasure.self π₀) hlm hlpos hLint) : BayesLinearSpace π₀) =
      ∑ n : Fin N, (Quotient.mk (bayesSetoid π₀)
        (BayesMeasure.ofWithDensityOfReal (hlm n) (hlpos n)) : BayesLinearSpace π₀) := by
  have hsum := sum_ofWithDensityOfReal_eq (μ := π₀) (fun _ : Fin N ↦ (1 : ℝ))
    (fun n θ ↦ l θ (x n)) hlm hlpos
  simp only [one_smul, Real.rpow_one] at hsum
  rw [hsum, BayesLinearSpace.mk_eq_mk_iff]
  have hZ : 0 < evidence π₀ l x := evidence_pos hlpos hLint
  refine bayesEquiv_iff_rnDeriv_ae.mpr ⟨(evidence π₀ l x)⁻¹, inv_pos.mpr hZ, ?_⟩
  have hrn1 := bayesPosterior_rnDeriv_eq (π₀ := π₀) hlm
  have hrn2 := Measure.rnDeriv_withDensity₀ π₀ (aemeasurable_fullLikelihood hlm).ennreal_ofReal
  have hbm : (bayesPosteriorBM (BayesMeasure.self π₀) hlm hlpos hLint).toMeasure =
      bayesPosterior π₀ l x :=
    (bayesPosteriorBM_toMeasure (BayesMeasure.self π₀) hlm hlpos hLint).trans
      (by rw [BayesMeasure.self_toMeasure])
  filter_upwards [hrn1, hrn2, fullLikelihood_pos_ae hlpos] with θ h1 h2 _
  rw [hbm, BayesMeasure.ofWithDensityOfReal_toMeasure, h1]
  have h2' : (π₀.withDensity (fun θ ↦ ENNReal.ofReal (∏ n : Fin N, l θ (x n)))).rnDeriv π₀ θ =
      ENNReal.ofReal (fullLikelihood l x θ) := h2
  rw [h2', ← ENNReal.ofReal_mul (inv_pos.mpr hZ).le]

/-- Single-datum likelihood element in `BayesHilbertSpace μ`. -/
def likelihoodBHS {μ : Measure Θ} [IsFiniteMeasure μ] (l : Θ → 𝒳 → ℝ) (z : 𝒳)
    (hlm : AEMeasurable (fun θ ↦ l θ z) μ) (hlpos : ∀ᵐ θ ∂μ, 0 < l θ z)
    (hlL2 : MemLp (fun θ ↦ Real.log (l θ z)) 2 μ) : BayesHilbertSpace μ :=
  bayesHilbertSpaceWithDensityPos hlm hlpos hlL2

private lemma likelihoodBHS_def_aux {μ : Measure Θ} [IsFiniteMeasure μ] (l : Θ → 𝒳 → ℝ)
    (z : 𝒳) (hlm : AEMeasurable (fun θ ↦ l θ z) μ) (hlpos : ∀ᵐ θ ∂μ, 0 < l θ z)
    (hlL2 : MemLp (fun θ ↦ Real.log (l θ z)) 2 μ) :
    likelihoodBHS l z hlm hlpos hlL2 = bayesHilbertSpaceWithDensityPos hlm hlpos hlL2 := rfl

/-- Definitional formula for `likelihoodBHS`. -/
theorem likelihoodBHS_def {μ : Measure Θ} [IsFiniteMeasure μ] (l : Θ → 𝒳 → ℝ) (z : 𝒳)
    (hlm : AEMeasurable (fun θ ↦ l θ z) μ) (hlpos : ∀ᵐ θ ∂μ, 0 < l θ z)
    (hlL2 : MemLp (fun θ ↦ Real.log (l θ z)) 2 μ) :
    likelihoodBHS l z hlm hlpos hlL2 = bayesHilbertSpaceWithDensityPos hlm hlpos hlL2 :=
  likelihoodBHS_def_aux l z hlm hlpos hlL2

/-- Posterior element $\pi = \pi_0 \oplus \bigoplus_{n=1}^{N} l_{x_n}$ in `BayesHilbertSpace μ`.
Defined algebraically from the prior element and datum likelihood factors;
`postBHS_represents_bayesPosterior` identifies it with `bayesPosterior π₀.toMeasure l x`
whenever the evidence is finite. -/
def postBHS {N : ℕ} {μ : Measure Θ} [IsFiniteMeasure μ]
    (π₀ : BayesHilbertSpace μ) (l : Θ → 𝒳 → ℝ) (x : Fin N → 𝒳)
    (hlm : ∀ n : Fin N, AEMeasurable (fun θ ↦ l θ (x n)) μ)
    (hlpos : ∀ n : Fin N, ∀ᵐ θ ∂μ, 0 < l θ (x n))
    (hlL2 : ∀ n : Fin N, MemLp (fun θ ↦ Real.log (l θ (x n))) 2 μ) :
    BayesHilbertSpace μ :=
  π₀ + ∑ n : Fin N, likelihoodBHS l (x n) (hlm n) (hlpos n) (hlL2 n)

private lemma postBHS_def_aux {N : ℕ} {μ : Measure Θ} [IsFiniteMeasure μ]
    (π₀ : BayesHilbertSpace μ) (l : Θ → 𝒳 → ℝ) (x : Fin N → 𝒳)
    (hlm : ∀ n : Fin N, AEMeasurable (fun θ ↦ l θ (x n)) μ)
    (hlpos : ∀ n : Fin N, ∀ᵐ θ ∂μ, 0 < l θ (x n))
    (hlL2 : ∀ n : Fin N, MemLp (fun θ ↦ Real.log (l θ (x n))) 2 μ) :
    postBHS π₀ l x hlm hlpos hlL2 =
      π₀ + ∑ n : Fin N, likelihoodBHS l (x n) (hlm n) (hlpos n) (hlL2 n) := rfl

/-- Definitional formula for `postBHS`. -/
theorem postBHS_def {N : ℕ} {μ : Measure Θ} [IsFiniteMeasure μ]
    (π₀ : BayesHilbertSpace μ) (l : Θ → 𝒳 → ℝ) (x : Fin N → 𝒳)
    (hlm : ∀ n : Fin N, AEMeasurable (fun θ ↦ l θ (x n)) μ)
    (hlpos : ∀ n : Fin N, ∀ᵐ θ ∂μ, 0 < l θ (x n))
    (hlL2 : ∀ n : Fin N, MemLp (fun θ ↦ Real.log (l θ (x n))) 2 μ) :
    postBHS π₀ l x hlm hlpos hlL2 =
      π₀ + ∑ n : Fin N, likelihoodBHS l (x n) (hlm n) (hlpos n) (hlL2 n) :=
  postBHS_def_aux π₀ l x hlm hlpos hlL2

private lemma rnDeriv_toReal_pos_ae_of_BM {μ : Measure Θ} [SigmaFinite μ] (π₀ : BayesMeasure μ) :
    ∀ᵐ θ ∂μ, 0 < (π₀.toMeasure.rnDeriv μ θ).toReal := by
  filter_upwards [Measure.rnDeriv_pos' π₀.base_ac, Measure.rnDeriv_lt_top π₀.toMeasure μ] with θ
    h0 ht
  exact ENNReal.toReal_pos h0.ne' ht.ne

private lemma mk_bayesMeasure_eq_ofWithDensityOfReal_rnDeriv {μ : Measure Θ} [SigmaFinite μ]
    (π₀ : BayesMeasure μ) :
    (Quotient.mk (bayesSetoid μ) π₀ : BayesLinearSpace μ) =
      Quotient.mk (bayesSetoid μ) (BayesMeasure.ofWithDensityOfReal
        ((Measure.measurable_rnDeriv π₀.toMeasure μ).ennreal_toReal.aemeasurable)
        (rnDeriv_toReal_pos_ae_of_BM π₀)) := by
  refine Quotient.sound ((bayesEquiv_def _ _ _).mpr ⟨1, one_pos, ?_⟩)
  rw [ENNReal.ofReal_one, one_smul, BayesMeasure.ofWithDensityOfReal_toMeasure]
  calc π₀.toMeasure = μ.withDensity (π₀.toMeasure.rnDeriv μ) :=
        (Measure.withDensity_rnDeriv_eq π₀.toMeasure μ π₀.ac_base).symm
    _ = μ.withDensity (fun θ ↦ ENNReal.ofReal (π₀.toMeasure.rnDeriv μ θ).toReal) :=
        withDensity_congr_ae (by
          filter_upwards [Measure.rnDeriv_lt_top π₀.toMeasure μ] with θ ht
          exact (ENNReal.ofReal_toReal ht.ne).symm)

private lemma sum_likelihoodBHS_toLinear {K : ℕ} {μ : Measure Θ} [IsFiniteMeasure μ]
    (l : Θ → 𝒳 → ℝ) (w : Fin K → ℝ) (z : Fin K → 𝒳)
    (hlm : ∀ k : Fin K, AEMeasurable (fun θ ↦ l θ (z k)) μ)
    (hlpos : ∀ k : Fin K, ∀ᵐ θ ∂μ, 0 < l θ (z k))
    (hlL2 : ∀ k : Fin K, MemLp (fun θ ↦ Real.log (l θ (z k))) 2 μ) :
    (∑ k : Fin K, w k • likelihoodBHS l (z k) (hlm k) (hlpos k) (hlL2 k)).toLinear =
      ∑ k : Fin K, w k • (Quotient.mk (bayesSetoid μ)
        (BayesMeasure.ofWithDensityOfReal (hlm k) (hlpos k)) : BayesLinearSpace μ) := by
  classical
  have hrec : ∀ s : Finset (Fin K),
      (∑ k ∈ s, w k • likelihoodBHS l (z k) (hlm k) (hlpos k) (hlL2 k)).toLinear =
        ∑ k ∈ s, w k • (Quotient.mk (bayesSetoid μ)
          (BayesMeasure.ofWithDensityOfReal (hlm k) (hlpos k)) : BayesLinearSpace μ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hks ih =>
      rw [Finset.sum_insert hks, Finset.sum_insert hks, BayesHilbertSpace.toLinear_add,
        BayesHilbertSpace.toLinear_smul, ih, likelihoodBHS_def,
        bayesHilbertSpaceWithDensityPos_toLinear]
  exact hrec Finset.univ

/-- When the evidence is finite (`Integrable (fullLikelihood l x) π₀.toMeasure`) and `μ ≠ 0`,
`postBHS` represents the normalized posterior measure `bayesPosterior π₀.toMeasure l x`. -/
theorem postBHS_represents_bayesPosterior {N : ℕ} {μ : Measure Θ} [IsFiniteMeasure μ] [NeZero μ]
    (π₀ : BayesMeasure μ) (hπ₀L2 : MemBayesL2 μ (Quotient.mk (bayesSetoid μ) π₀))
    {l : Θ → 𝒳 → ℝ} {x : Fin N → 𝒳}
    (hlm : ∀ n : Fin N, AEMeasurable (fun θ ↦ l θ (x n)) μ)
    (hlpos : ∀ n : Fin N, ∀ᵐ θ ∂μ, 0 < l θ (x n))
    (hlL2 : ∀ n : Fin N, MemLp (fun θ ↦ Real.log (l θ (x n))) 2 μ)
    (hLint : Integrable (fullLikelihood l x) π₀.toMeasure) :
    (Quotient.mk (bayesSetoid μ) (bayesPosteriorBM π₀ hlm hlpos hLint) : BayesLinearSpace μ) =
      (postBHS ⟨Quotient.mk (bayesSetoid μ) π₀, hπ₀L2⟩ l x hlm hlpos hlL2).toLinear := by
  have : NeZero π₀.toMeasure := bayesMeasure_neZero_of_neZero π₀
  have hsum := sum_ofWithDensityOfReal_eq (μ := μ) (fun _ : Fin N ↦ (1 : ℝ))
    (fun n θ ↦ l θ (x n)) hlm hlpos
  simp only [one_smul, Real.rpow_one] at hsum
  have hsum_lin := sum_likelihoodBHS_toLinear l (fun _ : Fin N ↦ (1 : ℝ)) x hlm hlpos hlL2
  simp only [one_smul] at hsum_lin
  have hpost_lin :
      (postBHS ⟨Quotient.mk (bayesSetoid μ) π₀, hπ₀L2⟩ l x hlm hlpos hlL2).toLinear =
        Quotient.mk (bayesSetoid μ) π₀ +
          Quotient.mk (bayesSetoid μ) (BayesMeasure.ofWithDensityOfReal
            (aemeasurable_fullLikelihood hlm) (fullLikelihood_pos_ae hlpos)) := by
    rw [postBHS_def, BayesHilbertSpace.toLinear_add, hsum_lin, hsum]
    congr 1
  have hbm_add := BayesLinearSpace.add_withDensity_ofReal
    ((Measure.measurable_rnDeriv π₀.toMeasure μ).ennreal_toReal.aemeasurable)
    (rnDeriv_toReal_pos_ae_of_BM π₀)
    (aemeasurable_fullLikelihood hlm)
    (fullLikelihood_pos_ae hlpos)
  rw [hpost_lin, mk_bayesMeasure_eq_ofWithDensityOfReal_rnDeriv π₀, hbm_add,
    BayesLinearSpace.mk_eq_mk_iff, bayesEquiv_def]
  have hZ : 0 < evidence π₀.toMeasure l x :=
    evidence_pos (fun n ↦ π₀.ac_base (hlpos n)) hLint
  refine ⟨(evidence π₀.toMeasure l x)⁻¹, inv_pos.mpr hZ, ?_⟩
  rw [bayesPosteriorBM_toMeasure, bayesPosterior, BayesMeasure.ofWithDensityOfReal_toMeasure]
  exact bayesEquiv_withDensity_scaled_rnDeriv π₀ (inv_pos.mpr hZ)
    (aemeasurable_fullLikelihood hlm) (fullLikelihood_pos_ae hlpos)

end BayesTheorem

/-! ### 2. Centered Log-Likelihood Feature Map and Bayesian Coresets -/

section CoresetsAndFeatureMap

variable {Θ 𝒳 : Type*} [MeasurableSpace Θ]

/-- Centered log-likelihood feature map
$\phi_\mu(x)(\theta) = \log l(\theta, x) - \mathbb{E}_\mu[\log l(\cdot, x)]$
(Section 5, Eq. `eq:BHS_kernel`). -/
@[expose] def phiMu (μ : Measure Θ) (l : Θ → 𝒳 → ℝ) (x : 𝒳) (θ : Θ) : ℝ :=
  Real.log (l θ x) - ⨍ t, Real.log (l t x) ∂μ

/-- Definitional formula for `phiMu`. -/
theorem phiMu_def (μ : Measure Θ) (l : Θ → 𝒳 → ℝ) (x : 𝒳) (θ : Θ) :
    phiMu μ l x θ = Real.log (l θ x) - ⨍ t, Real.log (l t x) ∂μ := rfl

/-- Square-integrability of `phiMu μ l x` when `log (l · x)` lies in $L^2(\mu)$. -/
theorem memLp_phiMu {μ : Measure Θ} [IsFiniteMeasure μ] {l : Θ → 𝒳 → ℝ} {x : 𝒳}
    (hlL2 : MemLp (fun θ ↦ Real.log (l θ x)) 2 μ) : MemLp (phiMu μ l x) 2 μ :=
  hlL2.sub (memLp_const _)

/-- Element of $L^2(\mu)$ representing $\phi_\mu(x)$. -/
def phiMuLp (μ : Measure Θ) [IsFiniteMeasure μ] (l : Θ → 𝒳 → ℝ) (x : 𝒳)
    (hlL2 : MemLp (fun θ ↦ Real.log (l θ x)) 2 μ) : Lp ℝ 2 μ :=
  (memLp_phiMu hlL2).toLp (phiMu μ l x)

/-- Almost-everywhere evaluation of `phiMuLp`. -/
theorem phiMuLp_coeFn (μ : Measure Θ) [IsFiniteMeasure μ] (l : Θ → 𝒳 → ℝ) (x : 𝒳)
    (hlL2 : MemLp (fun θ ↦ Real.log (l θ x)) 2 μ) :
    (phiMuLp μ l x hlL2 : Θ → ℝ) =ᵐ[μ] phiMu μ l x :=
  MemLp.coeFn_toLp (memLp_phiMu hlL2)

/-- `phiMuLp` has zero integral under the finite base measure `μ`. -/
theorem integral_phiMuLp (μ : Measure Θ) [IsFiniteMeasure μ] (l : Θ → 𝒳 → ℝ) (x : 𝒳)
    (hlL2 : MemLp (fun θ ↦ Real.log (l θ x)) 2 μ) :
    ∫ θ, (phiMuLp μ l x hlL2 : Θ → ℝ) θ ∂μ = 0 := by
  rw [integral_congr_ae (phiMuLp_coeFn μ l x hlL2)]
  exact integral_sub_average μ (fun θ ↦ Real.log (l θ x))

/-- Coincidence of `clrEquiv μ` on `likelihoodBHS` with `phiMuLp`. -/
theorem clrEquiv_likelihoodBHS {μ : Measure Θ} [IsFiniteMeasure μ] (l : Θ → 𝒳 → ℝ) (x : 𝒳)
    (hlm : AEMeasurable (fun θ ↦ l θ x) μ) (hlpos : ∀ᵐ θ ∂μ, 0 < l θ x)
    (hlL2 : MemLp (fun θ ↦ Real.log (l θ x)) 2 μ) :
    ((clrEquiv μ (likelihoodBHS l x hlm hlpos hlL2) : meanZeroLp ℝ μ) : Lp ℝ 2 μ) =
      phiMuLp μ l x hlL2 := by
  rw [Lp.ext_iff, likelihoodBHS_def]
  exact (clrEquiv_withDensity_pos_ae hlm hlpos hlL2).trans (phiMuLp_coeFn μ l x hlL2).symm

/-- Coreset weighted likelihood $L_{w,z}(\theta) = \prod_{m=1}^{M} l(\theta, z_m)^{w_m}$. -/
@[expose] def coresetLikelihood {M : ℕ} (l : Θ → 𝒳 → ℝ) (w : Fin M → ℝ) (z : Fin M → 𝒳)
    (θ : Θ) : ℝ :=
  ∏ m : Fin M, l θ (z m) ^ w m

omit [MeasurableSpace Θ] in
/-- Definitional formula for `coresetLikelihood`. -/
theorem coresetLikelihood_def {M : ℕ} (l : Θ → 𝒳 → ℝ) (w : Fin M → ℝ) (z : Fin M → 𝒳)
    (θ : Θ) : coresetLikelihood l w z θ = ∏ m : Fin M, l θ (z m) ^ w m := rfl

/-- Coreset weighted log-likelihood
$\mathcal{L}_{w,z}(\theta) = \sum_{m=1}^{M} w_m \log l(\theta, z_m)$. -/
@[expose] def coresetLogLikelihood {M : ℕ} (l : Θ → 𝒳 → ℝ) (w : Fin M → ℝ) (z : Fin M → 𝒳)
    (θ : Θ) : ℝ :=
  ∑ m : Fin M, w m * Real.log (l θ (z m))

omit [MeasurableSpace Θ] in
/-- Definitional formula for `coresetLogLikelihood`. -/
theorem coresetLogLikelihood_def {M : ℕ} (l : Θ → 𝒳 → ℝ) (w : Fin M → ℝ) (z : Fin M → 𝒳)
    (θ : Θ) : coresetLogLikelihood l w z θ = ∑ m : Fin M, w m * Real.log (l θ (z m)) := rfl

omit [MeasurableSpace Θ] in
/-- Positivity of `coresetLikelihood` when every coreset factor is positive. -/
theorem coresetLikelihood_pos {M : ℕ} {l : Θ → 𝒳 → ℝ} {w : Fin M → ℝ} {z : Fin M → 𝒳} {θ : Θ}
    (hl : ∀ m : Fin M, 0 < l θ (z m)) : 0 < coresetLikelihood l w z θ :=
  Finset.prod_pos fun m _ ↦ Real.rpow_pos_of_pos (hl m) (w m)

omit [MeasurableSpace Θ] in
/-- Logarithm of `coresetLikelihood` equals `coresetLogLikelihood` when factors are positive. -/
theorem log_coresetLikelihood_eq {M : ℕ} {l : Θ → 𝒳 → ℝ} {w : Fin M → ℝ} {z : Fin M → 𝒳} {θ : Θ}
    (hl : ∀ m : Fin M, 0 < l θ (z m)) :
    Real.log (coresetLikelihood l w z θ) = coresetLogLikelihood l w z θ := by
  simp only [coresetLikelihood, coresetLogLikelihood]
  rw [Real.log_prod (fun m _ ↦ (Real.rpow_pos_of_pos (hl m) (w m)).ne')]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  exact Real.log_rpow (hl m) (w m)

/-- A.e. positivity of `coresetLikelihood`. -/
theorem coresetLikelihood_pos_ae {M : ℕ} {μ : Measure Θ} {l : Θ → 𝒳 → ℝ} {w : Fin M → ℝ}
    {z : Fin M → 𝒳} (hlpos : ∀ m : Fin M, ∀ᵐ θ ∂μ, 0 < l θ (z m)) :
    ∀ᵐ θ ∂μ, 0 < coresetLikelihood l w z θ :=
  (ae_all_iff.mpr hlpos).mono fun _ hθ ↦ coresetLikelihood_pos hθ

/-- A.e. measurability of `coresetLikelihood`. -/
theorem aemeasurable_coresetLikelihood {M : ℕ} {μ : Measure Θ} {l : Θ → 𝒳 → ℝ} {w : Fin M → ℝ}
    {z : Fin M → 𝒳} (hlm : ∀ m : Fin M, AEMeasurable (fun θ ↦ l θ (z m)) μ) :
    AEMeasurable (coresetLikelihood l w z) μ := by
  change AEMeasurable (fun θ ↦ coresetLikelihood l w z θ) μ
  simpa only [coresetLikelihood_def] using
    Finset.aemeasurable_fun_prod Finset.univ fun m _ ↦ (hlm m).pow_const (w m)

/-- Coreset evidence $Z_{w,z} = \mathbb{E}_{\pi_0}[L_{w,z}]$. -/
@[expose] def coresetEvidence {M : ℕ} (π₀ : Measure Θ) (l : Θ → 𝒳 → ℝ) (w : Fin M → ℝ)
    (z : Fin M → 𝒳) : ℝ :=
  ∫ θ, coresetLikelihood l w z θ ∂π₀

/-- Definitional formula for `coresetEvidence`. -/
theorem coresetEvidence_def {M : ℕ} (π₀ : Measure Θ) (l : Θ → 𝒳 → ℝ) (w : Fin M → ℝ)
    (z : Fin M → 𝒳) : coresetEvidence π₀ l w z = ∫ θ, coresetLikelihood l w z θ ∂π₀ := rfl

/-- Strict positivity of `coresetEvidence` for nontrivial prior and integrable `L_{w,z}`. -/
theorem coresetEvidence_pos {M : ℕ} {π₀ : Measure Θ} [NeZero π₀] {l : Θ → 𝒳 → ℝ}
    {w : Fin M → ℝ} {z : Fin M → 𝒳}
    (hlpos : ∀ m : Fin M, ∀ᵐ θ ∂π₀, 0 < l θ (z m))
    (hLint : Integrable (coresetLikelihood l w z) π₀) :
    0 < coresetEvidence π₀ l w z := by
  have hpos := coresetLikelihood_pos_ae (w := w) hlpos
  have hnn : 0 ≤ᵐ[π₀] coresetLikelihood l w z := hpos.mono fun _ h ↦ h.le
  rw [coresetEvidence, integral_pos_iff_support_of_nonneg_ae hnn hLint]
  have hsupp : π₀ (Function.support (coresetLikelihood l w z)) = π₀ univ := by
    refine measure_congr ?_
    filter_upwards [hpos] with θ hθ
    exact ⟨fun _ ↦ mem_univ θ, fun _ ↦ Function.mem_support.mpr hθ.ne'⟩
  rw [hsupp]
  exact Measure.measure_univ_pos.mpr (NeZero.ne π₀)

/-- Coreset posterior approximation $\pi_{w,z}$ satisfying
$\frac{d\pi_{w,z}}{d\pi_0} = Z_{w,z}^{-1} L_{w,z}$ (Eq. `eq:coreset_aprx`). -/
@[expose] def coresetPosterior {M : ℕ} (π₀ : Measure Θ) (l : Θ → 𝒳 → ℝ) (w : Fin M → ℝ)
    (z : Fin M → 𝒳) : Measure Θ :=
  π₀.withDensity (fun θ ↦ ENNReal.ofReal ((coresetEvidence π₀ l w z)⁻¹ * coresetLikelihood l w z θ))

/-- Definitional formula for `coresetPosterior`. -/
theorem coresetPosterior_def {M : ℕ} (π₀ : Measure Θ) (l : Θ → 𝒳 → ℝ) (w : Fin M → ℝ)
    (z : Fin M → 𝒳) :
    coresetPosterior π₀ l w z =
      π₀.withDensity
        (fun θ ↦ ENNReal.ofReal ((coresetEvidence π₀ l w z)⁻¹ * coresetLikelihood l w z θ)) :=
  rfl

/-- Coreset Radon–Nikodym identity (Eq. `eq:coreset_aprx`). -/
theorem coresetPosterior_rnDeriv_eq {M : ℕ} {π₀ : Measure Θ} [SigmaFinite π₀]
    {l : Θ → 𝒳 → ℝ} {w : Fin M → ℝ} {z : Fin M → 𝒳}
    (hlm : ∀ m : Fin M, AEMeasurable (fun θ ↦ l θ (z m)) π₀) :
    (coresetPosterior π₀ l w z).rnDeriv π₀ =ᵐ[π₀]
      fun θ ↦ ENNReal.ofReal ((coresetEvidence π₀ l w z)⁻¹ * coresetLikelihood l w z θ) := by
  have hmeas : AEMeasurable
      (fun θ ↦ ENNReal.ofReal ((coresetEvidence π₀ l w z)⁻¹ * coresetLikelihood l w z θ)) π₀ :=
    ((aemeasurable_coresetLikelihood hlm).const_mul _).ennreal_ofReal
  exact Measure.rnDeriv_withDensity₀ π₀ hmeas

/-- `coresetPosterior π₀ l w z` is a probability measure whenever `π₀ ≠ 0`, coreset likelihood
factors are a.e. positive, and `coresetLikelihood l w z` is `π₀`-integrable. -/
theorem isProbabilityMeasure_coresetPosterior {M : ℕ} {π₀ : Measure Θ} [NeZero π₀]
    {l : Θ → 𝒳 → ℝ} {w : Fin M → ℝ} {z : Fin M → 𝒳}
    (hlpos : ∀ m : Fin M, ∀ᵐ θ ∂π₀, 0 < l θ (z m))
    (hLint : Integrable (coresetLikelihood l w z) π₀) :
    IsProbabilityMeasure (coresetPosterior π₀ l w z) := by
  constructor
  rw [coresetPosterior, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hZ : 0 < coresetEvidence π₀ l w z := coresetEvidence_pos hlpos hLint
  have hnn : 0 ≤ᵐ[π₀] fun θ ↦ (coresetEvidence π₀ l w z)⁻¹ * coresetLikelihood l w z θ := by
    filter_upwards [coresetLikelihood_pos_ae (w := w) hlpos] with θ hθ
    exact mul_nonneg (inv_pos.mpr hZ).le hθ.le
  have hint_mul :
      Integrable (fun θ ↦ (coresetEvidence π₀ l w z)⁻¹ * coresetLikelihood l w z θ) π₀ :=
    hLint.const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint_mul hnn, integral_const_mul,
    ← coresetEvidence_def, inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]

/-- Coreset posterior `coresetPosterior π₀.toMeasure l w z` packaged as a `BayesMeasure μ`. -/
def coresetPosteriorBM {M : ℕ} {μ : Measure Θ} [NeZero μ] (π₀ : BayesMeasure μ)
    {l : Θ → 𝒳 → ℝ} (w : Fin M → ℝ) (z : Fin M → 𝒳)
    (hlm : ∀ m : Fin M, AEMeasurable (fun θ ↦ l θ (z m)) μ)
    (hlpos : ∀ m : Fin M, ∀ᵐ θ ∂μ, 0 < l θ (z m))
    (hLint : Integrable (coresetLikelihood l w z) π₀.toMeasure) :
    BayesMeasure μ :=
  have : NeZero π₀.toMeasure := bayesMeasure_neZero_of_neZero π₀
  let hlposπ : ∀ m : Fin M, ∀ᵐ θ ∂π₀.toMeasure, 0 < l θ (z m) :=
    fun m ↦ π₀.ac_base (hlpos m)
  let hlmπ : ∀ m : Fin M, AEMeasurable (fun θ ↦ l θ (z m)) π₀.toMeasure :=
    fun m ↦ (hlm m).mono_ac π₀.ac_base
  have : IsProbabilityMeasure (coresetPosterior π₀.toMeasure l w z) :=
    isProbabilityMeasure_coresetPosterior hlposπ hLint
  let hZ : 0 < coresetEvidence π₀.toMeasure l w z := coresetEvidence_pos hlposπ hLint
  { toMeasure := coresetPosterior π₀.toMeasure l w z
    sigmaFinite := inferInstance
    ac_base := (withDensity_absolutelyContinuous _ _).trans π₀.ac_base
    base_ac := π₀.base_ac.trans (absolutelyContinuous_withDensity_ofReal
      ((aemeasurable_coresetLikelihood hlmπ).const_mul _)
      (by
        filter_upwards [coresetLikelihood_pos_ae (w := w) hlposπ] with θ hθ
        exact mul_pos (inv_pos.mpr hZ) hθ)) }

private lemma coresetPosteriorBM_toMeasure_aux {M : ℕ} {μ : Measure Θ} [NeZero μ]
    (π₀ : BayesMeasure μ) {l : Θ → 𝒳 → ℝ} (w : Fin M → ℝ) (z : Fin M → 𝒳)
    (hlm : ∀ m : Fin M, AEMeasurable (fun θ ↦ l θ (z m)) μ)
    (hlpos : ∀ m : Fin M, ∀ᵐ θ ∂μ, 0 < l θ (z m))
    (hLint : Integrable (coresetLikelihood l w z) π₀.toMeasure) :
    (coresetPosteriorBM π₀ w z hlm hlpos hLint).toMeasure = coresetPosterior π₀.toMeasure l w z :=
  rfl

/-- Underlying measure of `coresetPosteriorBM` is `coresetPosterior π₀.toMeasure l w z`. -/
@[simp]
theorem coresetPosteriorBM_toMeasure {M : ℕ} {μ : Measure Θ} [NeZero μ] (π₀ : BayesMeasure μ)
    {l : Θ → 𝒳 → ℝ} (w : Fin M → ℝ) (z : Fin M → 𝒳)
    (hlm : ∀ m : Fin M, AEMeasurable (fun θ ↦ l θ (z m)) μ)
    (hlpos : ∀ m : Fin M, ∀ᵐ θ ∂μ, 0 < l θ (z m))
    (hLint : Integrable (coresetLikelihood l w z) π₀.toMeasure) :
    (coresetPosteriorBM π₀ w z hlm hlpos hLint).toMeasure = coresetPosterior π₀.toMeasure l w z :=
  coresetPosteriorBM_toMeasure_aux π₀ w z hlm hlpos hLint

/-- Coreset element $\pi_{w,z} = \pi_0 \oplus \bigoplus_{m=1}^{M} w_m \odot l_{z_m}$ in
`BayesHilbertSpace μ`. Works for arbitrary real weights `w : Fin M → ℝ` (including signed
weights in Section 5, Theorem `thm:MMD_BHS`). -/
def coresetBHS {M : ℕ} {μ : Measure Θ} [IsFiniteMeasure μ]
    (π₀ : BayesHilbertSpace μ) (l : Θ → 𝒳 → ℝ) (w : Fin M → ℝ) (z : Fin M → 𝒳)
    (hlm : ∀ m : Fin M, AEMeasurable (fun θ ↦ l θ (z m)) μ)
    (hlpos : ∀ m : Fin M, ∀ᵐ θ ∂μ, 0 < l θ (z m))
    (hlL2 : ∀ m : Fin M, MemLp (fun θ ↦ Real.log (l θ (z m))) 2 μ) :
    BayesHilbertSpace μ :=
  π₀ + ∑ m : Fin M, w m • likelihoodBHS l (z m) (hlm m) (hlpos m) (hlL2 m)

private lemma coresetBHS_def_aux {M : ℕ} {μ : Measure Θ} [IsFiniteMeasure μ]
    (π₀ : BayesHilbertSpace μ) (l : Θ → 𝒳 → ℝ) (w : Fin M → ℝ) (z : Fin M → 𝒳)
    (hlm : ∀ m : Fin M, AEMeasurable (fun θ ↦ l θ (z m)) μ)
    (hlpos : ∀ m : Fin M, ∀ᵐ θ ∂μ, 0 < l θ (z m))
    (hlL2 : ∀ m : Fin M, MemLp (fun θ ↦ Real.log (l θ (z m))) 2 μ) :
    coresetBHS π₀ l w z hlm hlpos hlL2 =
      π₀ + ∑ m : Fin M, w m • likelihoodBHS l (z m) (hlm m) (hlpos m) (hlL2 m) := rfl

/-- Definitional formula for `coresetBHS`. -/
theorem coresetBHS_def {M : ℕ} {μ : Measure Θ} [IsFiniteMeasure μ]
    (π₀ : BayesHilbertSpace μ) (l : Θ → 𝒳 → ℝ) (w : Fin M → ℝ) (z : Fin M → 𝒳)
    (hlm : ∀ m : Fin M, AEMeasurable (fun θ ↦ l θ (z m)) μ)
    (hlpos : ∀ m : Fin M, ∀ᵐ θ ∂μ, 0 < l θ (z m))
    (hlL2 : ∀ m : Fin M, MemLp (fun θ ↦ Real.log (l θ (z m))) 2 μ) :
    coresetBHS π₀ l w z hlm hlpos hlL2 =
      π₀ + ∑ m : Fin M, w m • likelihoodBHS l (z m) (hlm m) (hlpos m) (hlL2 m) :=
  coresetBHS_def_aux π₀ l w z hlm hlpos hlL2

/-- When `coresetEvidence` is finite (`Integrable (coresetLikelihood l w z) π₀.toMeasure`) and
`μ ≠ 0`, `coresetBHS` represents the normalized probability measure `coresetPosterior`. -/
theorem coresetBHS_represents_coresetPosterior {M : ℕ} {μ : Measure Θ} [IsFiniteMeasure μ]
    [NeZero μ] (π₀ : BayesMeasure μ) (hπ₀L2 : MemBayesL2 μ (Quotient.mk (bayesSetoid μ) π₀))
    {l : Θ → 𝒳 → ℝ} (w : Fin M → ℝ) (z : Fin M → 𝒳)
    (hlm : ∀ m : Fin M, AEMeasurable (fun θ ↦ l θ (z m)) μ)
    (hlpos : ∀ m : Fin M, ∀ᵐ θ ∂μ, 0 < l θ (z m))
    (hlL2 : ∀ m : Fin M, MemLp (fun θ ↦ Real.log (l θ (z m))) 2 μ)
    (hLint : Integrable (coresetLikelihood l w z) π₀.toMeasure) :
    (Quotient.mk (bayesSetoid μ)
        (coresetPosteriorBM π₀ w z hlm hlpos hLint) : BayesLinearSpace μ) =
      (coresetBHS ⟨Quotient.mk (bayesSetoid μ) π₀, hπ₀L2⟩ l w z hlm hlpos hlL2).toLinear := by
  have : NeZero π₀.toMeasure := bayesMeasure_neZero_of_neZero π₀
  have hsum := sum_ofWithDensityOfReal_eq (μ := μ) w (fun m θ ↦ l θ (z m)) hlm hlpos
  have hsum_lin := sum_likelihoodBHS_toLinear l w z hlm hlpos hlL2
  have hcor_lin :
      (coresetBHS ⟨Quotient.mk (bayesSetoid μ) π₀, hπ₀L2⟩ l w z hlm hlpos hlL2).toLinear =
        Quotient.mk (bayesSetoid μ) π₀ +
          Quotient.mk (bayesSetoid μ) (BayesMeasure.ofWithDensityOfReal
            (aemeasurable_coresetLikelihood hlm) (coresetLikelihood_pos_ae (w := w) hlpos)) := by
    rw [coresetBHS_def, BayesHilbertSpace.toLinear_add, hsum_lin, hsum]
    rfl
  have hbm_add := BayesLinearSpace.add_withDensity_ofReal
    ((Measure.measurable_rnDeriv π₀.toMeasure μ).ennreal_toReal.aemeasurable)
    (rnDeriv_toReal_pos_ae_of_BM π₀)
    (aemeasurable_coresetLikelihood hlm)
    (coresetLikelihood_pos_ae (w := w) hlpos)
  rw [hcor_lin, mk_bayesMeasure_eq_ofWithDensityOfReal_rnDeriv π₀, hbm_add,
    BayesLinearSpace.mk_eq_mk_iff, bayesEquiv_def]
  have hZ : 0 < coresetEvidence π₀.toMeasure l w z :=
    coresetEvidence_pos (fun m ↦ π₀.ac_base (hlpos m)) hLint
  refine ⟨(coresetEvidence π₀.toMeasure l w z)⁻¹, inv_pos.mpr hZ, ?_⟩
  rw [coresetPosteriorBM_toMeasure, coresetPosterior, BayesMeasure.ofWithDensityOfReal_toMeasure]
  exact bayesEquiv_withDensity_scaled_rnDeriv π₀ (inv_pos.mpr hZ)
    (aemeasurable_coresetLikelihood hlm) (coresetLikelihood_pos_ae (w := w) hlpos)

omit [MeasurableSpace Θ] in
/-- Exact recovery of `fullLikelihood` by `coresetLikelihood` with uniform unit weights `w = 1`
and `z = x` (Section 4). -/
theorem coresetLikelihood_ones {N : ℕ} (l : Θ → 𝒳 → ℝ) (x : Fin N → 𝒳) :
    coresetLikelihood l (fun _ ↦ 1) x = fullLikelihood l x := by
  ext θ
  simp [coresetLikelihood, fullLikelihood]

/-- Exact recovery of `bayesPosterior` by `coresetPosterior` with `w = 1` and `z = x`. -/
theorem coresetPosterior_ones {N : ℕ} (π₀ : Measure Θ) (l : Θ → 𝒳 → ℝ) (x : Fin N → 𝒳) :
    coresetPosterior π₀ l (fun _ ↦ 1) x = bayesPosterior π₀ l x := by
  simp [coresetPosterior, coresetEvidence, bayesPosterior, evidence, coresetLikelihood_ones]

/-- Exact recovery of `postBHS` by `coresetBHS` with `w = 1` and `z = x`. -/
theorem coresetBHS_ones {N : ℕ} {μ : Measure Θ} [IsFiniteMeasure μ]
    (π₀ : BayesHilbertSpace μ) (l : Θ → 𝒳 → ℝ) (x : Fin N → 𝒳)
    (hlm : ∀ n : Fin N, AEMeasurable (fun θ ↦ l θ (x n)) μ)
    (hlpos : ∀ n : Fin N, ∀ᵐ θ ∂μ, 0 < l θ (x n))
    (hlL2 : ∀ n : Fin N, MemLp (fun θ ↦ Real.log (l θ (x n))) 2 μ) :
    coresetBHS π₀ l (fun _ ↦ 1) x hlm hlpos hlL2 = postBHS π₀ l x hlm hlpos hlL2 := by
  simp [coresetBHS, postBHS]

/-- CLR decomposition of `coresetBHS - π₀` as a weighted sum of `phiMuLp` in `Lp ℝ 2 μ`. -/
theorem clrEquiv_coresetBHS_sub_prior {M : ℕ} {μ : Measure Θ} [IsFiniteMeasure μ]
    (π₀ : BayesHilbertSpace μ) (l : Θ → 𝒳 → ℝ) (w : Fin M → ℝ) (z : Fin M → 𝒳)
    (hlm : ∀ m : Fin M, AEMeasurable (fun θ ↦ l θ (z m)) μ)
    (hlpos : ∀ m : Fin M, ∀ᵐ θ ∂μ, 0 < l θ (z m))
    (hlL2 : ∀ m : Fin M, MemLp (fun θ ↦ Real.log (l θ (z m))) 2 μ) :
    ((clrEquiv μ (coresetBHS π₀ l w z hlm hlpos hlL2 - π₀) : meanZeroLp ℝ μ) : Lp ℝ 2 μ) =
      ∑ m : Fin M, w m • phiMuLp μ l (z m) (hlL2 m) := by
  rw [coresetBHS_def, add_sub_cancel_left, map_sum]
  push_cast
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_smul, Submodule.coe_smul, clrEquiv_likelihoodBHS]

/-- CLR decomposition of `postBHS - π₀` as a sum of `phiMuLp` in `Lp ℝ 2 μ`. -/
theorem clrEquiv_postBHS_sub_prior {N : ℕ} {μ : Measure Θ} [IsFiniteMeasure μ]
    (π₀ : BayesHilbertSpace μ) (l : Θ → 𝒳 → ℝ) (x : Fin N → 𝒳)
    (hlm : ∀ n : Fin N, AEMeasurable (fun θ ↦ l θ (x n)) μ)
    (hlpos : ∀ n : Fin N, ∀ᵐ θ ∂μ, 0 < l θ (x n))
    (hlL2 : ∀ n : Fin N, MemLp (fun θ ↦ Real.log (l θ (x n))) 2 μ) :
    ((clrEquiv μ (postBHS π₀ l x hlm hlpos hlL2 - π₀) : meanZeroLp ℝ μ) : Lp ℝ 2 μ) =
      ∑ n : Fin N, phiMuLp μ l (x n) (hlL2 n) := by
  rw [← coresetBHS_ones π₀ l x hlm hlpos hlL2,
    clrEquiv_coresetBHS_sub_prior π₀ l (fun _ ↦ 1) x hlm hlpos hlL2]
  simp only [one_smul]

/-- Centered log-ratio transform of the coreset posterior approximation:
$\Psi_\mu(\pi_{w,z}) = \mathcal{L}_{w,z} - \mathbb{E}_\mu[\mathcal{L}_{w,z}] +
(\log p_{\pi_0,\mu} - \mathbb{E}_\mu[\log p_{\pi_0,\mu}])$ (Eq. `eq:CLR_coreset`). -/
theorem clrEquiv_coresetBHS_ae {M : ℕ} {μ : Measure Θ} [IsFiniteMeasure μ]
    (π₀ : BayesMeasure μ) (hπ₀L2 : MemBayesL2 μ (Quotient.mk (bayesSetoid μ) π₀))
    (l : Θ → 𝒳 → ℝ) (w : Fin M → ℝ) (z : Fin M → 𝒳)
    (hlm : ∀ m : Fin M, AEMeasurable (fun θ ↦ l θ (z m)) μ)
    (hlpos : ∀ m : Fin M, ∀ᵐ θ ∂μ, 0 < l θ (z m))
    (hlL2 : ∀ m : Fin M, MemLp (fun θ ↦ Real.log (l θ (z m))) 2 μ) :
    ((clrEquiv μ (coresetBHS ⟨Quotient.mk (bayesSetoid μ) π₀, hπ₀L2⟩ l w z hlm hlpos hlL2) :
        meanZeroLp ℝ μ) : Lp ℝ 2 μ) =ᵐ[μ]
      fun θ ↦ (coresetLogLikelihood l w z θ - ⨍ t, coresetLogLikelihood l w z t ∂μ) +
        clrRaw μ π₀.toMeasure θ := by
  let π₀BHS : BayesHilbertSpace μ := ⟨Quotient.mk (bayesSetoid μ) π₀, hπ₀L2⟩
  have hsum_clr :
      ((clrEquiv μ (coresetBHS π₀BHS l w z hlm hlpos hlL2) : meanZeroLp ℝ μ) : Lp ℝ 2 μ) =
        ((clrEquiv μ π₀BHS : meanZeroLp ℝ μ) : Lp ℝ 2 μ) +
          ∑ m : Fin M, w m • phiMuLp μ l (z m) (hlL2 m) := by
    rw [coresetBHS_def, map_add]
    have hs := clrEquiv_coresetBHS_sub_prior π₀BHS l w z hlm hlpos hlL2
    rw [coresetBHS_def, add_sub_cancel_left] at hs
    rw [Submodule.coe_add, hs]
  rw [hsum_clr]
  have hlp_add := Lp.coeFn_add ((clrEquiv μ π₀BHS : meanZeroLp ℝ μ) : Lp ℝ 2 μ)
    (∑ m : Fin M, w m • phiMuLp μ l (z m) (hlL2 m))
  have hsum_ae : ⇑(∑ m : Fin M, w m • phiMuLp μ l (z m) (hlL2 m)) =ᵐ[μ]
      fun θ ↦ ∑ m : Fin M, w m * phiMu μ l (z m) θ := by
    have hrec : ∀ s : Finset (Fin M),
        ⇑(∑ m ∈ s, w m • phiMuLp μ l (z m) (hlL2 m)) =ᵐ[μ]
          fun θ ↦ ∑ m ∈ s, w m * phiMu μ l (z m) θ := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        filter_upwards [Lp.coeFn_zero ℝ 2 μ] with θ hθ
        simpa using hθ
      | @insert m s hms ih =>
        rw [Finset.sum_insert hms]
        have hadd := Lp.coeFn_add (w m • phiMuLp μ l (z m) (hlL2 m))
          (∑ k ∈ s, w k • phiMuLp μ l (z k) (hlL2 k))
        have hsmul := Lp.coeFn_smul (w m) (phiMuLp μ l (z m) (hlL2 m))
        filter_upwards [hadd, hsmul, phiMuLp_coeFn μ l (z m) (hlL2 m), ih] with θ ha hs hp hi
        rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hp, hi, Finset.sum_insert hms]
    exact hrec Finset.univ
  have havg : ⨍ t, coresetLogLikelihood l w z t ∂μ =
      ∑ m : Fin M, w m * ⨍ t, Real.log (l t (z m)) ∂μ := by
    simp only [coresetLogLikelihood]
    rw [average_fun_finsetSum (fun m _ ↦ ((hlL2 m).integrable one_le_two).const_mul _)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    exact average_const_mul μ (w m) (fun t ↦ Real.log (l t (z m)))
  have hπ₀_ae := clrEquiv_apply_ae π₀ hπ₀L2
  filter_upwards [hlp_add, hπ₀_ae, hsum_ae] with θ h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]
  have hlog_eq : ∑ m : Fin M, w m * phiMu μ l (z m) θ =
      coresetLogLikelihood l w z θ - ⨍ t, coresetLogLikelihood l w z t ∂μ := by
    rw [havg]
    simp only [phiMu, coresetLogLikelihood, mul_sub, Finset.sum_sub_distrib]
  rw [hlog_eq, add_comm]

/-- Specialization of `clrEquiv_coresetBHS_ae` when $\mu = \pi_0$ (`BayesMeasure.self μ`). -/
theorem clrEquiv_coresetBHS_self_ae {M : ℕ} {μ : Measure Θ} [IsFiniteMeasure μ]
    (l : Θ → 𝒳 → ℝ) (w : Fin M → ℝ) (z : Fin M → 𝒳)
    (hlm : ∀ m : Fin M, AEMeasurable (fun θ ↦ l θ (z m)) μ)
    (hlpos : ∀ m : Fin M, ∀ᵐ θ ∂μ, 0 < l θ (z m))
    (hlL2 : ∀ m : Fin M, MemLp (fun θ ↦ Real.log (l θ (z m))) 2 μ) :
    ((clrEquiv μ (coresetBHS 0 l w z hlm hlpos hlL2) : meanZeroLp ℝ μ) : Lp ℝ 2 μ) =ᵐ[μ]
      fun θ ↦ coresetLogLikelihood l w z θ - ⨍ t, coresetLogLikelihood l w z t ∂μ := by
  have h0 : (0 : BayesHilbertSpace μ) =
      ⟨Quotient.mk (bayesSetoid μ) (BayesMeasure.self μ), memBayesL2_zero μ⟩ :=
    BayesHilbertSpace.ext BayesLinearSpace.zero_def
  have hae := clrEquiv_coresetBHS_ae (BayesMeasure.self μ) (memBayesL2_zero μ)
    l w z hlm hlpos hlL2
  have hrn0 : clrRaw μ (BayesMeasure.self μ).toMeasure =ᵐ[μ] 0 := by
    rw [BayesMeasure.self_toMeasure, clrRaw_def]
    have hrn := Measure.rnDeriv_self μ
    have hlog : (fun θ ↦ Real.log (μ.rnDeriv μ θ).toReal) =ᵐ[μ] 0 := by
      filter_upwards [hrn] with θ hθ
      simp [hθ]
    have havg : ⨍ t, Real.log (μ.rnDeriv μ t).toReal ∂μ = 0 := by
      rw [average_congr hlog, Pi.zero_def, average_zero]
    filter_upwards [hlog] with θ hθ
    rw [hθ, havg, sub_zero]
  rw [← h0] at hae
  filter_upwards [hae, hrn0] with θ h1 h2
  rw [h1, h2]
  simp

/-- Centered log-ratio transform of the full posterior:
$\Psi_\mu(\pi) = \mathcal{L} - \mathbb{E}_\mu[\mathcal{L}] +
(\log p_{\pi_0,\mu} - \mathbb{E}_\mu[\log p_{\pi_0,\mu}])$ (Eq. `eq:CLR_post`). -/
theorem clrEquiv_postBHS_ae {N : ℕ} {μ : Measure Θ} [IsFiniteMeasure μ]
    (π₀ : BayesMeasure μ) (hπ₀L2 : MemBayesL2 μ (Quotient.mk (bayesSetoid μ) π₀))
    (l : Θ → 𝒳 → ℝ) (x : Fin N → 𝒳)
    (hlm : ∀ n : Fin N, AEMeasurable (fun θ ↦ l θ (x n)) μ)
    (hlpos : ∀ n : Fin N, ∀ᵐ θ ∂μ, 0 < l θ (x n))
    (hlL2 : ∀ n : Fin N, MemLp (fun θ ↦ Real.log (l θ (x n))) 2 μ) :
    ((clrEquiv μ (postBHS ⟨Quotient.mk (bayesSetoid μ) π₀, hπ₀L2⟩ l x hlm hlpos hlL2) :
        meanZeroLp ℝ μ) : Lp ℝ 2 μ) =ᵐ[μ]
      fun θ ↦ (logLikelihood l x θ - ⨍ t, logLikelihood l x t ∂μ) +
        clrRaw μ π₀.toMeasure θ := by
  let π₀BHS : BayesHilbertSpace μ := ⟨Quotient.mk (bayesSetoid μ) π₀, hπ₀L2⟩
  rw [← coresetBHS_ones π₀BHS l x hlm hlpos hlL2]
  have hae := clrEquiv_coresetBHS_ae π₀ hπ₀L2 l (fun _ ↦ 1) x hlm hlpos hlL2
  have hlog : coresetLogLikelihood l (fun _ ↦ 1) x = logLikelihood l x := by
    ext θ
    simp [coresetLogLikelihood, logLikelihood]
  simpa only [hlog] using hae

/-- Specialization of `clrEquiv_postBHS_ae` when $\mu = \pi_0$ (`Bayes_Theorem.tex:38`). -/
theorem clrEquiv_postBHS_self_ae {N : ℕ} {μ : Measure Θ} [IsFiniteMeasure μ]
    (l : Θ → 𝒳 → ℝ) (x : Fin N → 𝒳)
    (hlm : ∀ n : Fin N, AEMeasurable (fun θ ↦ l θ (x n)) μ)
    (hlpos : ∀ n : Fin N, ∀ᵐ θ ∂μ, 0 < l θ (x n))
    (hlL2 : ∀ n : Fin N, MemLp (fun θ ↦ Real.log (l θ (x n))) 2 μ) :
    ((clrEquiv μ (postBHS 0 l x hlm hlpos hlL2) : meanZeroLp ℝ μ) : Lp ℝ 2 μ) =ᵐ[μ]
      fun θ ↦ logLikelihood l x θ - ⨍ t, logLikelihood l x t ∂μ := by
  rw [← coresetBHS_ones 0 l x hlm hlpos hlL2]
  have hae := clrEquiv_coresetBHS_self_ae l (fun _ ↦ 1) x hlm hlpos hlL2
  have hlog : coresetLogLikelihood l (fun _ ↦ 1) x = logLikelihood l x := by
    ext θ
    simp [coresetLogLikelihood, logLikelihood]
  simpa only [hlog] using hae

/-- Bayes Hilbert space norm identity for the coreset-to-posterior error:
$\|\pi_{w,z} - \pi\|_{B^2(\mu)} =
\|\sum_m w_m \phi_\mu(z_m) - \sum_n \phi_\mu(x_n)\|_{L^2(\mu)}$. -/
theorem norm_coresetBHS_sub_postBHS_eq {M N : ℕ} {μ : Measure Θ} [IsFiniteMeasure μ]
    (π₀ : BayesHilbertSpace μ) (l : Θ → 𝒳 → ℝ)
    (w : Fin M → ℝ) (z : Fin M → 𝒳) (x : Fin N → 𝒳)
    (hzm : ∀ m : Fin M, AEMeasurable (fun θ ↦ l θ (z m)) μ)
    (hzpos : ∀ m : Fin M, ∀ᵐ θ ∂μ, 0 < l θ (z m))
    (hzL2 : ∀ m : Fin M, MemLp (fun θ ↦ Real.log (l θ (z m))) 2 μ)
    (hxm : ∀ n : Fin N, AEMeasurable (fun θ ↦ l θ (x n)) μ)
    (hxpos : ∀ n : Fin N, ∀ᵐ θ ∂μ, 0 < l θ (x n))
    (hxL2 : ∀ n : Fin N, MemLp (fun θ ↦ Real.log (l θ (x n))) 2 μ) :
    ‖coresetBHS π₀ l w z hzm hzpos hzL2 - postBHS π₀ l x hxm hxpos hxL2‖ =
      ‖(∑ m : Fin M, w m • phiMuLp μ l (z m) (hzL2 m)) -
        (∑ n : Fin N, phiMuLp μ l (x n) (hxL2 n))‖ := by
  rw [← (clrEquiv μ).norm_map]
  change ‖((clrEquiv μ (coresetBHS π₀ l w z hzm hzpos hzL2 -
      postBHS π₀ l x hxm hxpos hxL2) : meanZeroLp ℝ μ) : Lp ℝ 2 μ)‖ = _
  have hsub : coresetBHS π₀ l w z hzm hzpos hzL2 - postBHS π₀ l x hxm hxpos hxL2 =
      (coresetBHS π₀ l w z hzm hzpos hzL2 - π₀) - (postBHS π₀ l x hxm hxpos hxL2 - π₀) := by
    abel
  rw [hsub, map_sub, Submodule.coe_sub, clrEquiv_coresetBHS_sub_prior,
    clrEquiv_postBHS_sub_prior]

/-- Bayes Hilbert space inner product identity between coreset residual and datum feature. -/
theorem inner_coresetBHS_sub_postBHS_eq {M N : ℕ} {μ : Measure Θ} [IsFiniteMeasure μ]
    (π₀ : BayesHilbertSpace μ) (l : Θ → 𝒳 → ℝ)
    (w : Fin M → ℝ) (z : Fin M → 𝒳) (x : Fin N → 𝒳) (q : 𝒳)
    (hzm : ∀ m : Fin M, AEMeasurable (fun θ ↦ l θ (z m)) μ)
    (hzpos : ∀ m : Fin M, ∀ᵐ θ ∂μ, 0 < l θ (z m))
    (hzL2 : ∀ m : Fin M, MemLp (fun θ ↦ Real.log (l θ (z m))) 2 μ)
    (hxm : ∀ n : Fin N, AEMeasurable (fun θ ↦ l θ (x n)) μ)
    (hxpos : ∀ n : Fin N, ∀ᵐ θ ∂μ, 0 < l θ (x n))
    (hxL2 : ∀ n : Fin N, MemLp (fun θ ↦ Real.log (l θ (x n))) 2 μ)
    (hqm : AEMeasurable (fun θ ↦ l θ q) μ) (hqpos : ∀ᵐ θ ∂μ, 0 < l θ q)
    (hqL2 : MemLp (fun θ ↦ Real.log (l θ q)) 2 μ) :
    ⟪coresetBHS π₀ l w z hzm hzpos hzL2 - postBHS π₀ l x hxm hxpos hxL2,
        likelihoodBHS l q hqm hqpos hqL2⟫_ℝ =
      ⟪(∑ m : Fin M, w m • phiMuLp μ l (z m) (hzL2 m)) -
          (∑ n : Fin N, phiMuLp μ l (x n) (hxL2 n)),
        phiMuLp μ l q hqL2⟫_ℝ := by
  rw [← (clrEquiv μ).inner_map_map]
  change ⟪((clrEquiv μ (coresetBHS π₀ l w z hzm hzpos hzL2 -
        postBHS π₀ l x hxm hxpos hxL2) : meanZeroLp ℝ μ) : Lp ℝ 2 μ),
      ((clrEquiv μ (likelihoodBHS l q hqm hqpos hqL2) : meanZeroLp ℝ μ) : Lp ℝ 2 μ)⟫_ℝ = _
  have hsub : coresetBHS π₀ l w z hzm hzpos hzL2 - postBHS π₀ l x hxm hxpos hxL2 =
      (coresetBHS π₀ l w z hzm hzpos hzL2 - π₀) - (postBHS π₀ l x hxm hxpos hxL2 - π₀) := by
    abel
  rw [hsub, map_sub, Submodule.coe_sub, clrEquiv_coresetBHS_sub_prior,
    clrEquiv_postBHS_sub_prior, clrEquiv_likelihoodBHS]

end CoresetsAndFeatureMap

/-! ### 3. Logistic Regression Example (`exp:log_reg_intro`) -/

section LogisticRegression

/-- Logistic regression single-datum likelihood
$l_{(u,y)}(\theta) = \frac{y}{1 + e^{-\langle \theta, u \rangle}} +
\frac{(1 - y) e^{-\langle \theta, u \rangle}}{1 + e^{-\langle \theta, u \rangle}}$
for $\theta, u \in \mathbb{R}^d$ and $y \in \{\text{false}, \text{true}\}$ representing $\{0, 1\}$
(Example `exp:log_reg_intro`). -/
@[expose] def logisticLikelihood {d : ℕ} (θ u : EuclideanSpace ℝ (Fin d)) (y : Bool) : ℝ :=
  (if y then (1 : ℝ) else 0) / (1 + Real.exp (-⟪θ, u⟫_ℝ)) +
    (1 - if y then (1 : ℝ) else 0) * Real.exp (-⟪θ, u⟫_ℝ) / (1 + Real.exp (-⟪θ, u⟫_ℝ))

/-- Definitional formula for `logisticLikelihood`. -/
theorem logisticLikelihood_def {d : ℕ} (θ u : EuclideanSpace ℝ (Fin d)) (y : Bool) :
    logisticLikelihood θ u y =
      (if y then (1 : ℝ) else 0) / (1 + Real.exp (-⟪θ, u⟫_ℝ)) +
        (1 - if y then (1 : ℝ) else 0) * Real.exp (-⟪θ, u⟫_ℝ) / (1 + Real.exp (-⟪θ, u⟫_ℝ)) :=
  rfl

/-- `logisticLikelihood` is strictly positive everywhere. -/
theorem logisticLikelihood_pos {d : ℕ} (θ u : EuclideanSpace ℝ (Fin d)) (y : Bool) :
    0 < logisticLikelihood θ u y := by
  have hden : 0 < 1 + Real.exp (-⟪θ, u⟫_ℝ) := by positivity
  cases y <;> simp [logisticLikelihood, Real.exp_pos, hden]

/-- `logisticLikelihood` is bounded above by `1` everywhere (`Example exp:log_reg_B`). -/
theorem logisticLikelihood_le_one {d : ℕ} (θ u : EuclideanSpace ℝ (Fin d)) (y : Bool) :
    logisticLikelihood θ u y ≤ 1 := by
  have hexp : 0 < Real.exp (-⟪θ, u⟫_ℝ) := Real.exp_pos _
  have hden : 0 < 1 + Real.exp (-⟪θ, u⟫_ℝ) := by positivity
  cases y
  · simp only [logisticLikelihood, Bool.false_eq_true, ↓reduceIte, zero_div, sub_zero, one_mul,
      zero_add]
    exact (div_le_one hden).mpr (by linarith)
  · simp only [logisticLikelihood, ↓reduceIte, sub_self, zero_mul, zero_div, add_zero]
    exact (div_le_one hden).mpr (by linarith)

/-- `log (logisticLikelihood θ u y) ≤ 0` everywhere. -/
theorem log_logisticLikelihood_nonpos {d : ℕ} (θ u : EuclideanSpace ℝ (Fin d)) (y : Bool) :
    Real.log (logisticLikelihood θ u y) ≤ 0 :=
  Real.log_nonpos (logisticLikelihood_pos θ u y).le (logisticLikelihood_le_one θ u y)

/-- Continuity of `θ ↦ logisticLikelihood θ u y`. -/
theorem continuous_logisticLikelihood {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (y : Bool) :
    Continuous (fun θ : EuclideanSpace ℝ (Fin d) ↦ logisticLikelihood θ u y) := by
  unfold logisticLikelihood
  fun_prop (disch := intro x; positivity)

/-- Linear growth bound `|log (logisticLikelihood θ u y)| ≤ log 2 + ‖θ‖ * ‖u‖`. -/
theorem abs_log_logisticLikelihood_le {d : ℕ} (θ u : EuclideanSpace ℝ (Fin d)) (y : Bool) :
    |Real.log (logisticLikelihood θ u y)| ≤ Real.log 2 + ‖θ‖ * ‖u‖ := by
  rw [abs_of_nonpos (log_logisticLikelihood_nonpos θ u y)]
  have hcs : |⟪θ, u⟫_ℝ| ≤ ‖θ‖ * ‖u‖ := abs_real_inner_le_norm θ u
  have hbound : ∀ t : ℝ, Real.log (1 + Real.exp t) ≤ Real.log 2 + |t| := by
    intro t
    have h1 : 1 + Real.exp t ≤ 2 * Real.exp |t| := by
      have ht1 : (1 : ℝ) ≤ Real.exp |t| := Real.one_le_exp (abs_nonneg t)
      have ht2 : Real.exp t ≤ Real.exp |t| := Real.exp_le_exp.mpr (le_abs_self t)
      linarith
    have hpos : 0 < 1 + Real.exp t := by positivity
    calc Real.log (1 + Real.exp t) ≤ Real.log (2 * Real.exp |t|) := Real.log_le_log hpos h1
      _ = Real.log 2 + |t| := by rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]
  cases y
  · simp only [logisticLikelihood, Bool.false_eq_true, ↓reduceIte, zero_div, sub_zero, one_mul,
      zero_add]
    have hden : 0 < 1 + Real.exp (-⟪θ, u⟫_ℝ) := by positivity
    rw [Real.log_div (Real.exp_pos _).ne' hden.ne', Real.log_exp]
    have : Real.log (1 + Real.exp (-⟪θ, u⟫_ℝ)) - (-⟪θ, u⟫_ℝ) =
        Real.log (1 + Real.exp ⟪θ, u⟫_ℝ) := by
      calc Real.log (1 + Real.exp (-⟪θ, u⟫_ℝ)) - (-⟪θ, u⟫_ℝ)
          = Real.log (1 + Real.exp (-⟪θ, u⟫_ℝ)) + ⟪θ, u⟫_ℝ := by ring
        _ = Real.log (1 + Real.exp (-⟪θ, u⟫_ℝ)) + Real.log (Real.exp ⟪θ, u⟫_ℝ) := by
            rw [Real.log_exp]
        _ = Real.log ((1 + Real.exp (-⟪θ, u⟫_ℝ)) * Real.exp ⟪θ, u⟫_ℝ) :=
            (Real.log_mul hden.ne' (Real.exp_pos _).ne').symm
        _ = Real.log (1 + Real.exp ⟪θ, u⟫_ℝ) := by
            congr 1
            rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, add_comm]
    rw [neg_sub, this]
    exact (hbound ⟪θ, u⟫_ℝ).trans (add_le_add_right hcs _)
  · simp only [logisticLikelihood, ↓reduceIte, sub_self, zero_mul, zero_div, add_zero]
    rw [one_div, Real.log_inv, neg_neg]
    calc Real.log (1 + Real.exp (-⟪θ, u⟫_ℝ)) ≤ Real.log 2 + |-⟪θ, u⟫_ℝ| := hbound (-⟪θ, u⟫_ℝ)
      _ = Real.log 2 + |⟪θ, u⟫_ℝ| := by rw [abs_neg]
      _ ≤ Real.log 2 + ‖θ‖ * ‖u‖ := add_le_add_right hcs _

/-- Square-integrability of `log (logisticLikelihood · u y)` under the standard multivariate
Gaussian prior $\mathcal{N}(0, I_d)$. -/
theorem memLp_log_logisticLikelihood_stdGaussian {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    (y : Bool) :
    MemLp (fun θ : EuclideanSpace ℝ (Fin d) ↦ Real.log (logisticLikelihood θ u y)) 2
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let μ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))
  have hid : MemLp (fun θ : EuclideanSpace ℝ (Fin d) ↦ ‖θ‖) 2 μ :=
    (ProbabilityTheory.IsGaussian.memLp_two_id (μ := μ)).norm
  have hmaj : MemLp (fun θ : EuclideanSpace ℝ (Fin d) ↦ Real.log 2 + ‖θ‖ * ‖u‖) 2 μ :=
    (memLp_const (Real.log 2)).add (hid.mul_const ‖u‖)
  refine hmaj.mono'
    (((continuous_logisticLikelihood u y).log
      (fun θ ↦ (logisticLikelihood_pos θ u y).ne')).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun θ ↦ ?_)
  simpa only [Real.norm_eq_abs] using abs_log_logisticLikelihood_le θ u y

/-- Integrability of the full logistic regression likelihood under the standard multivariate
Gaussian prior. -/
theorem integrable_fullLikelihood_logistic_stdGaussian {d N : ℕ}
    (u : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → Bool) :
    Integrable (fullLikelihood
      (fun θ (p : EuclideanSpace ℝ (Fin d) × Bool) ↦ logisticLikelihood θ p.1 p.2)
      (fun n ↦ (u n, y n)))
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun θ ↦ ?_)
  · change AEStronglyMeasurable (fun θ ↦ fullLikelihood
      (fun θ (p : EuclideanSpace ℝ (Fin d) × Bool) ↦ logisticLikelihood θ p.1 p.2)
      (fun n ↦ (u n, y n)) θ) (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)))
    have hc : Continuous (fun θ : EuclideanSpace ℝ (Fin d) ↦
        ∏ n : Fin N, logisticLikelihood θ (u n) (y n)) :=
      continuous_finsetProd Finset.univ fun n _ ↦ continuous_logisticLikelihood (u n) (y n)
    simpa only [fullLikelihood_def] using hc.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (fullLikelihood_pos fun n ↦
      logisticLikelihood_pos θ (u n) (y n)), fullLikelihood_def]
    exact Finset.prod_le_one₀
      (fun n _ ↦ (logisticLikelihood_pos θ (u n) (y n)).le)
      (fun n _ ↦ logisticLikelihood_le_one θ (u n) (y n))

/-- Standard multivariate Gaussian prior $\pi_0 = \mathcal{N}(0, I_d)$ for logistic regression. -/
abbrev logisticPrior (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))

/-- Logistic regression posterior measure $\pi$ under $\pi_0 = \mathcal{N}(0, I_d)$
(Example `exp:log_reg_intro`). -/
@[expose] def logisticPosterior {d N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin N → Bool) : Measure (EuclideanSpace ℝ (Fin d)) :=
  bayesPosterior (logisticPrior d)
    (fun θ (p : EuclideanSpace ℝ (Fin d) × Bool) ↦ logisticLikelihood θ p.1 p.2)
    (fun n ↦ (u n, y n))

/-- Definitional formula for `logisticPosterior`. -/
theorem logisticPosterior_def {d N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin N → Bool) :
    logisticPosterior u y = bayesPosterior (logisticPrior d)
      (fun θ (p : EuclideanSpace ℝ (Fin d) × Bool) ↦ logisticLikelihood θ p.1 p.2)
      (fun n ↦ (u n, y n)) := rfl

/-- Logistic regression Bayes' theorem and CLR computation (`Bayes_Theorem.tex:40-47`):
under $\pi_0 = \mathcal{N}(0, I_d)$, the logistic regression posterior `logisticPosterior u y`
is a probability measure represented in `BayesHilbertSpace (logisticPrior d)`, and its CLR
equals $\pi_0$-a.e.
$\sum_{n=1}^N \log l_{x_n}(\theta) - \sum_{n=1}^N \mathbb{E}_{\pi_0}[\log l_{x_n}]$. -/
theorem logisticBayesTheoremExample {d N : ℕ}
    (u : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → Bool) :
    IsProbabilityMeasure (logisticPosterior u y) ∧
      ∃ π : BayesHilbertSpace (logisticPrior d),
        (Quotient.mk (bayesSetoid (logisticPrior d))
          (bayesPosteriorBM (BayesMeasure.self (logisticPrior d))
            (l := fun θ (p : EuclideanSpace ℝ (Fin d) × Bool) ↦ logisticLikelihood θ p.1 p.2)
            (x := fun n ↦ (u n, y n))
            (fun n ↦ (continuous_logisticLikelihood (u n) (y n)).aemeasurable)
            (fun n ↦ Filter.Eventually.of_forall fun θ ↦ logisticLikelihood_pos θ (u n) (y n))
            (integrable_fullLikelihood_logistic_stdGaussian u y)) :
            BayesLinearSpace (logisticPrior d)) = π.toLinear ∧
        ((clrEquiv (logisticPrior d) π : meanZeroLp ℝ (logisticPrior d)) :
            Lp ℝ 2 (logisticPrior d)) =ᵐ[logisticPrior d]
          fun θ ↦ (∑ n : Fin N, Real.log (logisticLikelihood θ (u n) (y n))) -
            ∑ n : Fin N, ∫ t, Real.log (logisticLikelihood t (u n) (y n)) ∂(logisticPrior d) := by
  let μ := logisticPrior d
  let l : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) × Bool → ℝ :=
    fun θ p ↦ logisticLikelihood θ p.1 p.2
  let x : Fin N → EuclideanSpace ℝ (Fin d) × Bool := fun n ↦ (u n, y n)
  have hlm : ∀ n : Fin N, AEMeasurable (fun θ ↦ l θ (x n)) μ :=
    fun n ↦ (continuous_logisticLikelihood (u n) (y n)).aemeasurable
  have hlpos : ∀ n : Fin N, ∀ᵐ θ ∂μ, 0 < l θ (x n) :=
    fun n ↦ Filter.Eventually.of_forall fun θ ↦ logisticLikelihood_pos θ (u n) (y n)
  have hlL2 : ∀ n : Fin N, MemLp (fun θ ↦ Real.log (l θ (x n))) 2 μ :=
    fun n ↦ memLp_log_logisticLikelihood_stdGaussian (u n) (y n)
  have hLint : Integrable (fullLikelihood l x) μ :=
    integrable_fullLikelihood_logistic_stdGaussian u y
  have hprob : IsProbabilityMeasure (logisticPosterior u y) :=
    isProbabilityMeasure_bayesPosterior hlpos hLint
  refine ⟨hprob, postBHS 0 l x hlm hlpos hlL2, ?_, ?_⟩
  · have hrep := postBHS_represents_bayesPosterior (BayesMeasure.self μ) (memBayesL2_zero μ)
      hlm hlpos hlL2 hLint
    have h0 : (⟨Quotient.mk (bayesSetoid μ) (BayesMeasure.self μ), memBayesL2_zero μ⟩ :
        BayesHilbertSpace μ) = 0 :=
      (BayesHilbertSpace.ext BayesLinearSpace.zero_def).symm
    simpa only [h0] using hrep
  · have hae := clrEquiv_postBHS_self_ae l x hlm hlpos hlL2
    have havg : ⨍ t, logLikelihood l x t ∂μ =
        ∑ n : Fin N, ∫ t, Real.log (logisticLikelihood t (u n) (y n)) ∂μ := by
      rw [average_eq_integral]
      exact integral_finsetSum Finset.univ (fun n _ ↦ (hlL2 n).integrable one_le_two)
    filter_upwards [hae] with θ hθ
    dsimp only [μ, l, x] at hθ havg ⊢
    rw [havg] at hθ
    simpa only [logLikelihood_def] using hθ

end LogisticRegression

end Papers.arxiv_2304_09053

end

end
