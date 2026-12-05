module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikki Sonenberg, Victoria Volodina, Peter
   G. Challenor, Jim Q. Smith, "Using infinite server queues with partial information for
   occupancy prediction", arXiv:2302.11395 (v1), https://arxiv.org/abs/2302.11395v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2302_11395.ConditionalQueue
public import Papers.arxiv_2302_11395.LastDeparture
public import Papers.arxiv_2302_11395.QueueConditioning
public import TauCeti.Probability.Distributions.Pareto.Basic
public import TauCeti.Probability.Distributions.Pareto.Quantile
public import TauCeti.Probability.Distributions.Pareto.Scaling

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Type II (Lomax) Pareto Service Times in Observed $M_t/G/\infty$ Queues

This module formalizes the Type II (Lomax) Pareto distribution $Pa(\theta, \alpha)$ on
$\mathbb{R}_{\ge 0}$ and all Pareto service-time formulas in Sonenberg et al.:
- Example 3.2: CCDF, mean, variance, moment and CCDF non-integrability
  thresholds, stationary excess CCDF, squared coefficient of variation, and stationary excess mean.
- Example 3.7 (`\label{ex:pareto_quartile}`, Eqs. 15--16): conditional
  remaining intensity, conditional remaining service-time distribution $Pa(\theta, \alpha - 1)$
  and CCDF, `Measure.quantile` inversion, last-departure quantile substitution, direct
  `lastDepartureTime` quantile formulas under constant arrivals, and explicit PRM witness.
- Section 4.1 (`\label{subsec:Bayes}`, Eqs. 17--19): closed-form remaining intensity $\nu_\tau$,
  survival probability $p_\tau(\delta)$, future-arrival mean occupancy $\check{m}(\tau + \delta)$,
  and Poisson arrival-count mean and `HasLaw` under linear arrival rates
  $\lambda(t) = \beta_0 + \beta_1 t$.
- Section 4.2, Example 4.3 (`\label{ex:policymod}`, line 405): mean-to-scale parameterization
  $\theta = \mathbb{E}[S^\nu](\alpha - 1)$.
- Section 4.3 (Duffield--Whitt 1997 Theorem 8): conditional residual service-time law $Y_x$ and
  distributional/`HasLaw`/mean scaling
  $Y_x(\theta, \alpha) \stackrel{d}{=} (1 + x/\theta) Y(\theta, \alpha)$ under known elapsed
  service time $x$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2302_11395.lomaxMeasure`: Type II (Lomax) Pareto probability measure
  $Pa(\theta, \alpha)$ on $\mathbb{R}_{\ge 0}$.
- `Papers.arxiv_2302_11395.lomax_serviceCcdf`, `lomax_serviceMean`, `lomax_not_integrable_id`,
  `lomax_not_integrableOn_serviceCcdf`, `lomax_secondMoment`, `lomax_variance`,
  `lomax_not_integrable_sq`, `lomax_excessCcdf`, `lomax_scv`, `lomax_excessMean`: Example 3.2
  identities and integrability thresholds.
- `Papers.arxiv_2302_11395.lomax_remainingIntensity_const`,
  `lomax_remainingServiceCcdf_const`, `arrivalServiceIntensity_lomax_busyRegion_pos`,
  `arrivalServiceIntensity_lomax_busyRegion_lt_top`, `remainingServiceLaw_lomaxMeasure_const`,
  `quantile_lomaxMeasure_pred`, `lomax_remainingServiceCdf_eq_iff`,
  `lomax_lastDeparture_quantile_subst`, `quantile_lastDepartureTime_eq_remainingServiceLaw`,
  `quantile_lastDepartureTime_lomaxMeasure_const`,
  `quantile_lastDepartureTime_lomaxMeasure_nonvacuity_witness`: Example 3.7 conditional tail,
  remaining-service law, and last-departure quantile formulas.
- `Papers.arxiv_2302_11395.lomax_remainingIntensity_linear`, `lomax_survivalProb_linear`,
  `lomax_futureMeanOccupancy_linear`, `linear_arrival_integral`,
  `linear_arrivalCount_hasLaw_poissonMeasure`, `lomax_linear_nonvacuity_witness`: Section 4.1
  Eqs. 17--19, arrival-count `HasLaw`, and non-vacuity witness.
- `Papers.arxiv_2302_11395.lomax_serviceMean_of_scale`: Section 4.2 mean-to-scale identity.
- `Papers.arxiv_2302_11395.residualServiceLaw`, `residualServiceLaw_lomaxMeasure`,
  `residualServiceLaw_lomaxMeasure_eq`, `hasLaw_const_mul_eq_residualServiceLaw_lomaxMeasure`,
  `serviceMean_residualServiceLaw_lomaxMeasure`, `integral_residualServiceLaw_lomaxMeasure`:
  Section 4.3 Duffield--Whitt conditional residual service-time law and scaling identities.

## Source correspondence

- `main.tex`, Example 3.2 (`\label{ex:pareto}`, lines 183--192),
  Example 3.7 (`\label{ex:pareto_quartile}`, Eqs. 15--16,
  lines 308--320), Section 4.1 (`\label{subsec:Bayes}`, Eqs. 17--19, lines 346--354),
  Section 4.2 Example 4.3 (`\label{ex:policymod}`, line 405), and Section 4.3
  (`\label{subsec:assumptions}`, lines 427--430).

## Source notes

None.
-/

public section

namespace Papers.arxiv_2302_11395

open MeasureTheory Set ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Interval

/-! ### 1. Type II (Lomax) Pareto Distribution on $\mathbb{R}_{\ge 0}$ -/

/-- Type II (Lomax) Pareto distribution $Pa(\theta, \alpha)$ on $\mathbb{R}_{\ge 0}$ with scale
parameter $\theta > 0$ and shape parameter $\alpha > 0$, defined by shifting the Type I Pareto
law `paretoMeasure θ α` on $[\theta, \infty)$ by $-\theta$. -/
@[expose] noncomputable def lomaxMeasure (θ α : ℝ) : Measure ℝ≥0 :=
  (paretoMeasure θ α).map (fun x : ℝ => (x - θ).toNNReal)

/-- Definition lemma for `lomaxMeasure`. -/
theorem lomaxMeasure_def (θ α : ℝ) :
    lomaxMeasure θ α = (paretoMeasure θ α).map (fun x : ℝ => (x - θ).toNNReal) := rfl

/-- For $\theta > 0$ and $\alpha > 0$, `lomaxMeasure θ α` is a probability measure on
$\mathbb{R}_{\ge 0}$. -/
theorem isProbabilityMeasure_lomaxMeasure {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α) :
    IsProbabilityMeasure (lomaxMeasure θ α) := by
  let _ : IsProbabilityMeasure (paretoMeasure θ α) := isProbabilityMeasure_paretoMeasure hθ hα
  rw [lomaxMeasure_def]
  exact ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]⟩

private theorem integrable_lomaxMeasure_iff (θ α : ℝ) {f : ℝ≥0 → ℝ} (hf : Measurable f) :
    Integrable f (lomaxMeasure θ α) ↔
      Integrable (fun y : ℝ => f (y - θ).toNNReal) (paretoMeasure θ α) := by
  rw [lomaxMeasure_def]
  exact integrable_map_measure hf.aestronglyMeasurable (by fun_prop)

private theorem integral_lomaxMeasure_eq (θ α : ℝ) {f : ℝ≥0 → ℝ} (hf : Measurable f) :
    ∫ u : ℝ≥0, f u ∂(lomaxMeasure θ α) =
      ∫ y : ℝ, f (y - θ).toNNReal ∂(paretoMeasure θ α) := by
  rw [lomaxMeasure_def]
  exact integral_map (by fun_prop) hf.aestronglyMeasurable

/-! ### 2. Example 3.2: CCDF, Moments, Excess Tail, SCV, and Excess Mean -/

/-- Example 3.2: for $\theta > 0$, $\alpha > 0$, and $x \ge 0$, the CCDF of
$Pa(\theta, \alpha)$ is $G^c(x) = \theta^\alpha (x + \theta)^{-\alpha}$. -/
theorem lomax_serviceCcdf {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α) {x : ℝ} (hx : 0 ≤ x) :
    serviceCcdf (lomaxMeasure θ α) x = θ ^ α * (x + θ) ^ (-α) := by
  let _ : IsProbabilityMeasure (paretoMeasure θ α) := isProbabilityMeasure_paretoMeasure hθ hα
  rw [serviceCcdf_of_nonneg _ hx, measureReal_def, lomaxMeasure_def,
    Measure.map_apply (by fun_prop) measurableSet_Ioi]
  have hpre : (fun y : ℝ => (y - θ).toNNReal) ⁻¹' Ioi x.toNNReal = Ioi (x + θ) := by
    ext y
    simp only [mem_preimage, mem_Ioi, ← NNReal.coe_lt_coe, Real.coe_toNNReal x hx]
    constructor
    · intro hy
      have hpos : 0 < ((y - θ).toNNReal : ℝ) := lt_of_le_of_lt hx hy
      have hyθ : 0 < y - θ := Real.toNNReal_pos.mp hpos
      rw [Real.coe_toNNReal _ hyθ.le] at hy
      linarith
    · intro hy
      rw [Real.coe_toNNReal _ (by linarith)]
      linarith
  have hcompl : (paretoMeasure θ α).real (Ioi (x + θ)) = 1 - cdf (paretoMeasure θ α) (x + θ) := by
    have hsum := probReal_add_probReal_compl (μ := paretoMeasure θ α)
      (s := Iic (x + θ)) measurableSet_Iic
    rw [compl_Iic, ← cdf_eq_real] at hsum
    linarith
  rw [hpre, ← measureReal_def, hcompl, cdf_paretoMeasure_eq hθ hα (x + θ),
    ite_eq_right (by linarith), Real.div_rpow hθ.le (by linarith),
    Real.rpow_neg (by linarith), div_eq_mul_inv]
  ring

/-- Example 3.2: for $\theta > 0$ and $\alpha > 1$, the expected service time
is $\mathbb{E}[S] = \theta / (\alpha - 1)$. -/
theorem lomax_serviceMean {θ α : ℝ} (hθ : 0 < θ) (hα : 1 < α) :
    serviceMean (lomaxMeasure θ α) = θ / (α - 1) := by
  have hα0 : 0 < α := by linarith
  let _ : IsProbabilityMeasure (paretoMeasure θ α) := isProbabilityMeasure_paretoMeasure hθ hα0
  rw [serviceMean_def, integral_lomaxMeasure_eq θ α measurable_coe_nnreal_real]
  have hae : (fun y : ℝ => ((y - θ).toNNReal : ℝ)) =ᵐ[paretoMeasure θ α] fun y : ℝ => y - θ := by
    filter_upwards [ae_paretoMeasure_mem_Ici θ α] with y hy
    exact Real.coe_toNNReal _ (sub_nonneg.mpr hy)
  have hint_id : Integrable (fun y : ℝ => y) (paretoMeasure θ α) :=
    (integrable_id_paretoMeasure_iff hθ hα0).mpr hα
  rw [integral_congr_ae hae, integral_sub hint_id (integrable_const θ),
    integral_id_paretoMeasure hθ hα, integral_const, probReal_univ, one_smul]
  have hα1 : α - 1 ≠ 0 := by linarith
  field_simp [hα1]
  ring

/-- Example 3.2: for $0 < \alpha \le 1$, $Pa(\theta, \alpha)$ has infinite
mean (the service time is not integrable). -/
theorem lomax_not_integrable_id {θ α : ℝ} (hθ : 0 < θ) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ¬ Integrable (fun u : ℝ≥0 => (u : ℝ)) (lomaxMeasure θ α) := by
  let _ : IsProbabilityMeasure (paretoMeasure θ α) := isProbabilityMeasure_paretoMeasure hθ hα0
  rw [integrable_lomaxMeasure_iff θ α measurable_coe_nnreal_real]
  intro hint
  have hae : (fun y : ℝ => ((y - θ).toNNReal : ℝ)) =ᵐ[paretoMeasure θ α] fun y : ℝ => y - θ := by
    filter_upwards [ae_paretoMeasure_mem_Ici θ α] with y hy
    exact Real.coe_toNNReal _ (sub_nonneg.mpr hy)
  have hint_sub : Integrable (fun y : ℝ => y - θ) (paretoMeasure θ α) := hint.congr hae
  have hid : (id : ℝ → ℝ) = fun y : ℝ => (y - θ) + θ := funext fun y => (sub_add_cancel y θ).symm
  have hint_id : Integrable id (paretoMeasure θ α) := by
    rw [hid]
    exact hint_sub.add (integrable_const θ)
  exact not_integrable_id_paretoMeasure hθ hα0 hα1 hint_id

/-- Example 3.2 (`\label{ex:pareto}`, line 187): for $0 < \alpha \le 1$, the complementary CDF
$G^c(x) = \theta^\alpha (x + \theta)^{-\alpha}$ is not integrable on $(0, \infty)$. -/
theorem lomax_not_integrableOn_serviceCcdf {θ α : ℝ} (hθ : 0 < θ) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ¬ IntegrableOn (serviceCcdf (lomaxMeasure θ α)) (Ioi (0 : ℝ)) := by
  intro hint
  have hθ_ne : θ ^ α ≠ 0 := (Real.rpow_pos_of_pos hθ α).ne'
  have hcongr : EqOn (fun u : ℝ => (u + θ) ^ (-α))
      (fun u : ℝ => (θ ^ α)⁻¹ * serviceCcdf (lomaxMeasure θ α) u) (Ioi (0 : ℝ)) := by
    intro u hu
    dsimp only
    rw [lomax_serviceCcdf hθ hα0 (le_of_lt hu), ← mul_assoc, inv_mul_cancel₀ hθ_ne, one_mul]
  have hint_shift : IntegrableOn (fun u : ℝ => (u + θ) ^ (-α)) (Ioi (0 : ℝ)) :=
    IntegrableOn.congr_fun (hint.const_mul (θ ^ α)⁻¹) hcongr.symm measurableSet_Ioi
  have hshift := (measurePreserving_add_right (volume : Measure ℝ) θ).integrableOn_comp_preimage
    (measurableEmbedding_addRight θ) (f := fun w : ℝ => w ^ (-α)) (s := Ioi θ)
  have hpre : (fun u : ℝ => u + θ) ⁻¹' Ioi θ = Ioi (0 : ℝ) := by
    ext u; simp
  rw [hpre] at hshift
  have hrpow := (integrableOn_Ioi_rpow_iff hθ).mp (hshift.mp hint_shift)
  linarith

/-- Example 3.2: for $\theta > 0$ and $\alpha > 2$, the second raw moment is
$\mathbb{E}[S^2] = 2\theta^2 / ((\alpha - 1)(\alpha - 2))$. -/
theorem lomax_secondMoment {θ α : ℝ} (hθ : 0 < θ) (hα : 2 < α) :
    ∫ u : ℝ≥0, (u : ℝ) ^ 2 ∂(lomaxMeasure θ α) = 2 * θ ^ 2 / ((α - 1) * (α - 2)) := by
  have hα0 : 0 < α := by linarith
  have hα1 : 1 < α := by linarith
  let _ : IsProbabilityMeasure (paretoMeasure θ α) := isProbabilityMeasure_paretoMeasure hθ hα0
  rw [integral_lomaxMeasure_eq θ α (measurable_coe_nnreal_real.pow_const 2)]
  have hae : (fun y : ℝ => ((y - θ).toNNReal : ℝ) ^ 2) =ᵐ[paretoMeasure θ α]
      fun y : ℝ => (y ^ 2 - 2 * θ * y) + θ ^ 2 := by
    filter_upwards [ae_paretoMeasure_mem_Ici θ α] with y hy
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hy)]
    ring
  have hint_sq : Integrable (fun y : ℝ => y ^ 2) (paretoMeasure θ α) :=
    (integrable_sq_paretoMeasure_iff hθ hα0).mpr hα
  have hint_id : Integrable (fun y : ℝ => y) (paretoMeasure θ α) :=
    (integrable_id_paretoMeasure_iff hθ hα0).mpr hα1
  have hint12 : Integrable (fun y : ℝ => y ^ 2 - 2 * θ * y) (paretoMeasure θ α) :=
    hint_sq.sub (hint_id.const_mul (2 * θ))
  rw [integral_congr_ae hae, integral_add hint12 (integrable_const (θ ^ 2)),
    integral_sub hint_sq (hint_id.const_mul (2 * θ)), integral_const_mul,
    integral_sq_paretoMeasure hθ hα, integral_id_paretoMeasure hθ hα1,
    integral_const, probReal_univ, one_smul]
  have h1 : α - 1 ≠ 0 := by linarith
  have h2 : α - 2 ≠ 0 := by linarith
  field_simp [h1, h2]
  ring

/-- Example 3.2: for $\theta > 0$ and $\alpha > 2$, the variance is
$\mathrm{Var}[S] = \theta^2 \alpha / ((\alpha - 1)^2 (\alpha - 2))$. -/
theorem lomax_variance {θ α : ℝ} (hθ : 0 < θ) (hα : 2 < α) :
    variance (fun u : ℝ≥0 => (u : ℝ)) (lomaxMeasure θ α) =
      θ ^ 2 * α / ((α - 1) ^ 2 * (α - 2)) := by
  have hα0 : 0 < α := by linarith
  let _ : IsProbabilityMeasure (paretoMeasure θ α) := isProbabilityMeasure_paretoMeasure hθ hα0
  let _ : IsProbabilityMeasure (lomaxMeasure θ α) := isProbabilityMeasure_lomaxMeasure hθ hα0
  have hint_sq : Integrable (fun u : ℝ≥0 => (u : ℝ) ^ 2) (lomaxMeasure θ α) := by
    rw [integrable_lomaxMeasure_iff θ α (measurable_coe_nnreal_real.pow_const 2)]
    have hae : (fun y : ℝ => (y ^ 2 - 2 * θ * y) + θ ^ 2) =ᵐ[paretoMeasure θ α]
        fun y : ℝ => ((y - θ).toNNReal : ℝ) ^ 2 := by
      filter_upwards [ae_paretoMeasure_mem_Ici θ α] with y hy
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr hy)]
      ring
    have hsq := (integrable_sq_paretoMeasure_iff hθ hα0).mpr hα
    have hid := (integrable_id_paretoMeasure_iff hθ hα0).mpr (by linarith : 1 < α)
    exact ((hsq.sub (hid.const_mul (2 * θ))).add (integrable_const (θ ^ 2))).congr hae
  have hmem : MemLp (fun u : ℝ≥0 => (u : ℝ)) 2 (lomaxMeasure θ α) :=
    (memLp_two_iff_integrable_sq measurable_coe_nnreal_real.aestronglyMeasurable).mpr hint_sq
  rw [variance_eq_sub hmem]
  simp only [Pi.pow_apply]
  rw [← serviceMean_def, lomax_secondMoment hθ hα, lomax_serviceMean hθ (by linarith)]
  have h1 : α - 1 ≠ 0 := by linarith
  have h2 : α - 2 ≠ 0 := by linarith
  field_simp [h1, h2]
  ring

/-- Example 3.2: for $0 < \alpha \le 2$, $Pa(\theta, \alpha)$ has infinite
variance (the squared service time is not integrable). -/
theorem lomax_not_integrable_sq {θ α : ℝ} (hθ : 0 < θ) (hα0 : 0 < α) (hα2 : α ≤ 2) :
    ¬ Integrable (fun u : ℝ≥0 => (u : ℝ) ^ 2) (lomaxMeasure θ α) := by
  let _ : IsProbabilityMeasure (paretoMeasure θ α) := isProbabilityMeasure_paretoMeasure hθ hα0
  rw [integrable_lomaxMeasure_iff θ α (measurable_coe_nnreal_real.pow_const 2)]
  intro hint
  have hae : (fun y : ℝ => ((y - θ).toNNReal : ℝ) ^ 2) =ᵐ[paretoMeasure θ α]
      fun y : ℝ => (y - θ) ^ 2 := by
    filter_upwards [ae_paretoMeasure_mem_Ici θ α] with y hy
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hy)]
  have hint_sub : Integrable (fun y : ℝ => (y - θ) ^ 2) (paretoMeasure θ α) := hint.congr hae
  have hint_bound : Integrable (fun y : ℝ => 2 * (y - θ) ^ 2 + 2 * θ ^ 2) (paretoMeasure θ α) :=
    (hint_sub.const_mul 2).add (integrable_const (2 * θ ^ 2))
  have hint_sq : Integrable (fun y : ℝ => y ^ 2) (paretoMeasure θ α) := by
    refine hint_bound.mono' (measurable_id.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg y)]
    nlinarith [sq_nonneg (y - 2 * θ)]
  exact not_integrable_sq_paretoMeasure hθ hα0 hα2 hint_sq

private theorem integral_Ioi_add_rpow_neg {θ p x : ℝ} (hθ : 0 < θ) (hp : 1 < p) (hx : 0 ≤ x) :
    ∫ u in Ioi x, (u + θ) ^ (-p) = (x + θ) ^ (1 - p) / (p - 1) := by
  have hshift := MeasurePreserving.setIntegral_preimage_emb
    (measurePreserving_add_right (volume : Measure ℝ) θ)
    (measurableEmbedding_addRight θ) (fun w : ℝ => w ^ (-p)) (Ioi (x + θ))
  have hpre : (fun u : ℝ => u + θ) ⁻¹' Ioi (x + θ) = Ioi x := by
    ext u; simp
  rw [hpre] at hshift
  refine hshift.trans ?_
  rw [integral_Ioi_rpow_of_lt (by linarith) (by linarith)]
  have hexp : -p + 1 = 1 - p := by ring
  rw [hexp]
  have hp1 : p - 1 ≠ 0 := by linarith
  have h1p : 1 - p ≠ 0 := by linarith
  field_simp [hp1, h1p]
  ring

private theorem integrableOn_Ioi_add_rpow_neg {θ p x : ℝ} (hθ : 0 < θ) (hp : 1 < p) (hx : 0 ≤ x) :
    IntegrableOn (fun u : ℝ => (u + θ) ^ (-p)) (Ioi x) := by
  have hshift := (measurePreserving_add_right (volume : Measure ℝ) θ).integrableOn_comp_preimage
    (measurableEmbedding_addRight θ) (f := fun w : ℝ => w ^ (-p)) (s := Ioi (x + θ))
  have hpre : (fun u : ℝ => u + θ) ⁻¹' Ioi (x + θ) = Ioi x := by
    ext u; simp
  rw [hpre] at hshift
  exact hshift.mpr ((integrableOn_Ioi_rpow_iff (by linarith)).mpr (by linarith))

private theorem integral_Ioi_mul_add_rpow_neg {θ α x : ℝ} (hθ : 0 < θ) (hα : 2 < α) (hx : 0 ≤ x) :
    ∫ u in Ioi x, u * (u + θ) ^ (-α) =
      (x + θ) ^ (2 - α) / (α - 2) - θ * ((x + θ) ^ (1 - α) / (α - 1)) := by
  have hrew1 : (fun u : ℝ => (u + θ) ^ (1 - α)) = fun u : ℝ => (u + θ) ^ (-(α - 1)) := by
    ext u; congr 1; ring
  have hint1 : IntegrableOn (fun u : ℝ => (u + θ) ^ (1 - α)) (Ioi x) := by
    rw [hrew1]
    exact integrableOn_Ioi_add_rpow_neg hθ (by linarith) hx
  have hint2 : IntegrableOn (fun u : ℝ => θ * (u + θ) ^ (-α)) (Ioi x) :=
    (integrableOn_Ioi_add_rpow_neg hθ (by linarith) hx).const_mul θ
  have hcongr : EqOn (fun u : ℝ => u * (u + θ) ^ (-α))
      (fun u : ℝ => (u + θ) ^ (1 - α) - θ * (u + θ) ^ (-α)) (Ioi x) := by
    intro u hu
    dsimp only
    have huθ : 0 < u + θ := by linarith [show x < u from hu]
    have h1 : (1 - α : ℝ) = 1 + (-α) := by ring
    rw [h1, Real.rpow_add huθ, Real.rpow_one]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_sub hint1 hint2, integral_const_mul]
  have h1 : ∫ u in Ioi x, (u + θ) ^ (1 - α) = (x + θ) ^ (2 - α) / (α - 2) := by
    have hexp : 1 - (α - 1) = 2 - α := by ring
    have hden : (α - 1) - 1 = α - 2 := by ring
    rw [hrew1, integral_Ioi_add_rpow_neg hθ (by linarith) hx, hexp, hden]
  rw [h1, integral_Ioi_add_rpow_neg hθ (by linarith) hx]

/-- Example 3.2: for $\theta > 0$, $\alpha > 1$, and $x \ge 0$, the stationary
excess CCDF is $G_e^c(x) = \theta^{\alpha - 1} (x + \theta)^{1 - \alpha}$. -/
theorem lomax_excessCcdf {θ α : ℝ} (hθ : 0 < θ) (hα : 1 < α) {x : ℝ} (hx : 0 ≤ x) :
    excessCcdf (lomaxMeasure θ α) x = θ ^ (α - 1) * (x + θ) ^ (1 - α) := by
  have hα0 : 0 < α := by linarith
  rw [excessCcdf_eq_integral_Ioi (lomaxMeasure θ α) hx, lomax_serviceMean hθ hα]
  have hcongr : EqOn (serviceCcdf (lomaxMeasure θ α))
      (fun u : ℝ => θ ^ α * (u + θ) ^ (-α)) (Ioi x) := fun u hu =>
    lomax_serviceCcdf hθ hα0 (hx.trans (le_of_lt hu))
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_Ioi_add_rpow_neg hθ hα hx, Real.rpow_sub_one hθ.ne']
  have h1 : α - 1 ≠ 0 := by linarith
  field_simp [hθ.ne', h1]

/-- Example 3.2: for $\theta > 0$ and $\alpha > 2$, the squared coefficient
of variation is $c_s^2 = \alpha / (\alpha - 2)$. -/
theorem lomax_scv {θ α : ℝ} (hθ : 0 < θ) (hα : 2 < α) :
    variance (fun u : ℝ≥0 => (u : ℝ)) (lomaxMeasure θ α) /
      (serviceMean (lomaxMeasure θ α)) ^ 2 = α / (α - 2) := by
  rw [lomax_variance hθ hα, lomax_serviceMean hθ (by linarith)]
  have h1 : α - 1 ≠ 0 := by linarith
  have h2 : α - 2 ≠ 0 := by linarith
  field_simp [hθ.ne', h1, h2]

/-- Example 3.2: for $\theta > 0$ and $\alpha > 2$, the stationary excess
mean is $\mathbb{E}[S_e] = \theta / (\alpha - 2)$. -/
theorem lomax_excessMean {θ α : ℝ} (hθ : 0 < θ) (hα : 2 < α) :
    ∫ x : ℝ, x ∂(lomaxMeasure θ α).equilibriumExcessLaw = θ / (α - 2) := by
  let _ : IsProbabilityMeasure (lomaxMeasure θ α) :=
    isProbabilityMeasure_lomaxMeasure hθ (by linarith)
  have hmean : 0 < serviceMean (lomaxMeasure θ α) := by
    rw [lomax_serviceMean hθ (by linarith)]
    exact div_pos hθ (by linarith)
  rw [integral_equilibriumExcessLaw_eq (lomaxMeasure θ α) hmean,
    lomax_secondMoment hθ hα, lomax_serviceMean hθ (by linarith)]
  have h1 : α - 1 ≠ 0 := by linarith
  have h2 : α - 2 ≠ 0 := by linarith
  field_simp [hθ.ne', h1, h2]

/-! ### 3. Example 3.7: Constant-Arrival Conditional Tail and Last-Departure Quantiles -/

private theorem measurePreserving_sub_left_here (c : ℝ) :
    MeasurePreserving (fun u : ℝ => c - u) (volume : Measure ℝ) (volume : Measure ℝ) := by
  have hneg : MeasurePreserving (Neg.neg : ℝ → ℝ) (volume : Measure ℝ) (volume : Measure ℝ) := by
    have : IsLocallyFiniteMeasure ((volume : Measure ℝ).map Neg.neg) :=
      ⟨fun x => ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), by
        rw [Measure.map_apply measurable_neg measurableSet_Ioo]
        have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioo (x - 1) (x + 1) = Ioo (-(x + 1)) (-(x - 1)) := by
          ext y; simp [neg_lt]
        rw [hpre, Real.volume_Ioo]
        exact ENNReal.ofReal_lt_top⟩⟩
    exact ⟨measurable_neg, Measure.ext_of_Ioc _ _ fun a b _ => by
      rw [Measure.map_apply measurable_neg measurableSet_Ioc]
      have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioc a b = Ico (-b) (-a) := by
        ext y; simp
      rw [hpre, Real.volume_Ioc, Real.volume_Ico]
      ring_nf⟩
  have h1 : (fun u : ℝ => c - u) = (fun u : ℝ => c + u) ∘ Neg.neg := by
    ext u; simp [sub_eq_add_neg]
  rw [h1]
  exact (measurePreserving_add_left (volume : Measure ℝ) c).comp hneg

private theorem measurableEmbedding_sub_left_here (c : ℝ) :
    MeasurableEmbedding (fun u : ℝ => c - u) := by
  have h1 : (fun u : ℝ => c - u) = (fun u : ℝ => c + u) ∘ Neg.neg := by
    ext u; simp [sub_eq_add_neg]
  rw [h1]
  exact (measurableEmbedding_addLeft c).comp measurableEmbedding_neg

/-- Example 3.7: for constant arrival rate $\lambda(t) = \lambda_0$ and $G = Pa(\theta, \alpha)$
($\theta > 0$, $\alpha > 1$), the remaining intensity at time $\tau$ is
$\nu_\tau = \lambda_0 \theta / (\alpha - 1)$. -/
theorem lomax_remainingIntensity_const (lam0 : ℝ≥0) {θ α : ℝ} (hθ : 0 < θ) (hα : 1 < α)
    (τ : ℝ) :
    remainingIntensity (fun _ => lam0) (lomaxMeasure θ α) τ = (lam0 : ℝ) * θ / (α - 1) := by
  have hα0 : 0 < α := by linarith
  rw [remainingIntensity_eq_integral_Ioi]
  have hcongr : EqOn (fun u : ℝ => (lam0 : ℝ) * serviceCcdf (lomaxMeasure θ α) u)
      (fun u : ℝ => ((lam0 : ℝ) * θ ^ α) * (u + θ) ^ (-α)) (Ioi 0) := by
    intro u hu
    dsimp only
    rw [lomax_serviceCcdf hθ hα0 (le_of_lt hu)]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_Ioi_add_rpow_neg hθ hα le_rfl, zero_add]
  have hpow : θ ^ α * θ ^ (1 - α) = θ := by
    rw [← Real.rpow_add hθ]
    have hexp : α + (1 - α) = 1 := by ring
    rw [hexp, Real.rpow_one]
  calc
    (lam0 : ℝ) * θ ^ α * (θ ^ (1 - α) / (α - 1))
      = (lam0 : ℝ) * (θ ^ α * θ ^ (1 - α)) / (α - 1) := by ring
    _ = (lam0 : ℝ) * θ / (α - 1) := by rw [hpow]

/-- Example 3.7: for constant arrival rate $\lambda(t) = \lambda_0 > 0$ and
$G = Pa(\theta, \alpha)$ ($\theta > 0$, $\alpha > 1$), the conditional remaining service-time CCDF
for $x \ge 0$ is $G_\tau^c(x) = \theta^{\alpha - 1} (x + \theta)^{1 - \alpha}$. -/
theorem lomax_remainingServiceCcdf_const {lam0 : ℝ≥0} (hlam0 : 0 < lam0) {θ α : ℝ}
    (hθ : 0 < θ) (hα : 1 < α) (τ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    remainingServiceCcdf (fun _ => lam0) (lomaxMeasure θ α) τ x =
      θ ^ (α - 1) * (x + θ) ^ (1 - α) := by
  have hα0 : 0 < α := by linarith
  rw [remainingServiceCcdf_def, lomax_remainingIntensity_const lam0 hθ hα τ]
  have hshift := (measurePreserving_sub_left_here (τ + x)).setIntegral_preimage_emb
    (measurableEmbedding_sub_left_here (τ + x))
    (fun w : ℝ => (lam0 : ℝ) * serviceCcdf (lomaxMeasure θ α) w) (Ici x)
  have hpre : (fun u : ℝ => τ + x - u) ⁻¹' Ici x = Iic τ := by
    ext u
    simp only [mem_preimage, mem_Ici, mem_Iic]
    constructor <;> intro h <;> linarith
  rw [hpre] at hshift
  rw [hshift, integral_Ici_eq_integral_Ioi]
  have hcongr : EqOn (fun w : ℝ => (lam0 : ℝ) * serviceCcdf (lomaxMeasure θ α) w)
      (fun w : ℝ => ((lam0 : ℝ) * θ ^ α) * (w + θ) ^ (-α)) (Ioi x) := by
    intro w hw
    dsimp only
    rw [lomax_serviceCcdf hθ hα0 (hx.trans (le_of_lt hw))]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_Ioi_add_rpow_neg hθ hα hx, Real.rpow_sub_one hθ.ne']
  have hlam_ne : (lam0 : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hlam0.ne'
  have h1 : α - 1 ≠ 0 := by linarith
  field_simp [hlam_ne, hθ.ne', h1]

/-- Example 3.7, Eq. 16: closed-form remaining service-time quantile
$q_{X_\tau}(u) = (\theta^{\alpha - 1} / (1 - u))^{1 / (\alpha - 1)} - \theta$. -/
@[expose] noncomputable def lomaxRemainingQuantile (θ α u : ℝ) : ℝ :=
  (θ ^ (α - 1) / (1 - u)) ^ (1 / (α - 1)) - θ

/-- Definition lemma for `lomaxRemainingQuantile`. -/
theorem lomaxRemainingQuantile_def (θ α u : ℝ) :
    lomaxRemainingQuantile θ α u = (θ ^ (α - 1) / (1 - u)) ^ (1 / (α - 1)) - θ := rfl

/-- Connection between `lomaxRemainingQuantile` and `TauCeti.Probability.quantile_paretoMeasure`
for shape $\alpha - 1$. -/
theorem lomaxRemainingQuantile_eq_quantile_paretoMeasure {θ α u : ℝ}
    (hθ : 0 < θ) (hα : 1 < α) (hu : u ∈ Ioo 0 1) :
    lomaxRemainingQuantile θ α u = ((paretoMeasure θ (α - 1)).quantile u : ℝ) - θ := by
  have hβ : 0 < α - 1 := sub_pos.mpr hα
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hneg : -1 / (α - 1) = -(1 / (α - 1)) := neg_div _ _
  rw [lomaxRemainingQuantile_def, quantile_paretoMeasure hθ hβ hu]
  congr 1
  rw [Real.div_rpow (Real.rpow_nonneg hθ.le _) h1u.le,
    ← Real.rpow_mul hθ.le, mul_one_div_cancel hβ.ne', Real.rpow_one,
    hneg, Real.rpow_neg h1u.le, div_eq_mul_inv]

private theorem cdf_lomaxMeasure_map_coe {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α) (x : ℝ) :
    cdf ((lomaxMeasure θ α).map (fun v : ℝ≥0 => (v : ℝ))) x =
      cdf (paretoMeasure θ α) (x + θ) := by
  let _ : IsProbabilityMeasure (paretoMeasure θ α) := isProbabilityMeasure_paretoMeasure hθ hα
  let _ : IsProbabilityMeasure (lomaxMeasure θ α) := isProbabilityMeasure_lomaxMeasure hθ hα
  let _ : IsProbabilityMeasure ((lomaxMeasure θ α).map (fun v : ℝ≥0 => (v : ℝ))) :=
    ⟨by rw [Measure.map_apply measurable_coe_nnreal_real MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def,
    Measure.map_apply measurable_coe_nnreal_real measurableSet_Iic,
    lomaxMeasure_def,
      Measure.map_apply (by fun_prop) (measurable_coe_nnreal_real measurableSet_Iic)]
  by_cases hx : x < 0
  · have hpre : (fun y : ℝ => (y - θ).toNNReal) ⁻¹'
        ((fun v : ℝ≥0 => (v : ℝ)) ⁻¹' Iic x) = ∅ := by
      ext y
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact hx.trans_le (NNReal.coe_nonneg _)
    rw [hpre, measure_empty, ENNReal.toReal_zero, ← measureReal_def, ← cdf_eq_real,
      cdf_paretoMeasure_eq hθ hα (x + θ), ite_eq_left_iff.mpr fun _ => by linarith]
  · push Not at hx
    have hpre : (fun y : ℝ => (y - θ).toNNReal) ⁻¹'
        ((fun v : ℝ≥0 => (v : ℝ)) ⁻¹' Iic x) = Iic (x + θ) := by
      ext y
      simp only [mem_preimage, mem_Iic]
      rw [← Real.coe_toNNReal x hx, NNReal.coe_le_coe, Real.toNNReal_le_iff_le_coe,
        Real.coe_toNNReal x hx]
      constructor <;> intro h <;> linarith
    rw [hpre]

/-- Example 3.7 (`\label{ex:pareto_quartile}`, Eq. 16 `\label{ex:pareto_quartT}`): for
$\theta > 0$, $\alpha > 1$, and $u \in (0, 1)$, the `Measure.quantile` of the remaining
service-time distribution $Pa(\theta, \alpha - 1)$ pushed forward to $\mathbb{R}$ equals
`lomaxRemainingQuantile θ α u`. -/
theorem quantile_lomaxMeasure_pred {θ α u : ℝ} (hθ : 0 < θ) (hα : 1 < α) (hu : u ∈ Ioo 0 1) :
    ((lomaxMeasure θ (α - 1)).map (fun v : ℝ≥0 => (v : ℝ))).quantile u =
      lomaxRemainingQuantile θ α u := by
  have hβ : 0 < α - 1 := sub_pos.mpr hα
  rw [lomaxRemainingQuantile_eq_quantile_paretoMeasure hθ hα hu]
  refine eq_of_forall_ge_iff fun x => ?_
  rw [Measure.quantile_le_iff _ hu.1 hu.2, cdf_lomaxMeasure_map_coe hθ hβ x,
    ← Measure.quantile_le_iff (paretoMeasure θ (α - 1)) hu.1 hu.2, sub_le_iff_le_add]

/-- Example 3.7, Eq. 16: for $\theta > 0$, $\alpha > 1$, $x \ge 0$,
and $u \in (0, 1)$, $1 - \theta^{\alpha - 1}(x + \theta)^{1 - \alpha} = u$ holds if and only if
$x = (\theta^{\alpha - 1} / (1 - u))^{1 / (\alpha - 1)} - \theta$. -/
theorem lomax_cdf_eq_iff {θ α u x : ℝ} (hθ : 0 < θ) (hα : 1 < α) (hu : u ∈ Ioo 0 1) (hx : 0 ≤ x) :
    1 - θ ^ (α - 1) * (x + θ) ^ (1 - α) = u ↔
      x = (θ ^ (α - 1) / (1 - u)) ^ (1 / (α - 1)) - θ := by
  have hβ : 0 < α - 1 := sub_pos.mpr hα
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hxθ : 0 < x + θ := by linarith
  have hθβ : 0 < θ ^ (α - 1) := Real.rpow_pos_of_pos hθ _
  have hneg : (x + θ) ^ (1 - α) = ((x + θ) ^ (α - 1))⁻¹ := by
    have h1 : (1 - α : ℝ) = -(α - 1) := by ring
    rw [h1, Real.rpow_neg hxθ.le]
  rw [hneg, ← div_eq_mul_inv]
  constructor
  · intro h
    have hdiv : θ ^ (α - 1) / (x + θ) ^ (α - 1) = 1 - u := by linarith
    have hpow : (x + θ) ^ (α - 1) = θ ^ (α - 1) / (1 - u) := by
      rw [eq_div_iff h1u.ne']
      rw [div_eq_iff (Real.rpow_pos_of_pos hxθ _).ne'] at hdiv
      linarith
    have hsum : x + θ = (θ ^ (α - 1) / (1 - u)) ^ (1 / (α - 1)) := by
      calc
        x + θ = ((x + θ) ^ (α - 1)) ^ (1 / (α - 1)) := by
          rw [← Real.rpow_mul hxθ.le, mul_one_div_cancel hβ.ne', Real.rpow_one]
        _ = (θ ^ (α - 1) / (1 - u)) ^ (1 / (α - 1)) := by rw [hpow]
    linarith
  · intro h
    have hsum : x + θ = (θ ^ (α - 1) / (1 - u)) ^ (1 / (α - 1)) := by linarith
    have hpow : (x + θ) ^ (α - 1) = θ ^ (α - 1) / (1 - u) := by
      rw [hsum, ← Real.rpow_mul (div_nonneg hθβ.le h1u.le),
        one_div_mul_cancel hβ.ne', Real.rpow_one]
    rw [hpow]
    field_simp [hθβ.ne', h1u.ne']
    ring

/-- Example 3.7, Eq. 16: inversion of `remainingServiceCdf` for
$G = Pa(\theta, \alpha)$ ($\theta > 0$, $\alpha > 1$) and constant arrival rate $\lambda_0 > 0$. -/
theorem lomax_remainingServiceCdf_eq_iff {lam0 : ℝ≥0} (hlam0 : 0 < lam0) {θ α u x : ℝ}
    (hθ : 0 < θ) (hα : 1 < α) (τ : ℝ) (hu : u ∈ Ioo 0 1) (hx : 0 ≤ x) :
    remainingServiceCdf (fun _ => lam0) (lomaxMeasure θ α) τ x = u ↔
      x = lomaxRemainingQuantile θ α u := by
  rw [remainingServiceCdf_def, lomax_remainingServiceCcdf_const hlam0 hθ hα τ hx,
    lomaxRemainingQuantile_def]
  exact lomax_cdf_eq_iff hθ hα hu hx

/-- Example 3.7, Eq. 15: for
$x \in (e^{-\nu_\tau}, 1)$, substituting $\nu_\tau = \lambda_0 \theta / (\alpha - 1)$ into the
Goldberg--Whitt last-departure quantile level $1 - \log(1 / x) / \nu_\tau$ yields the interior
level $1 + (\alpha - 1)\log(x) / (\lambda_0 \theta) \in (0, 1)$ and the explicit quantile
formula. -/
theorem lomax_lastDeparture_quantile_subst {lam0 : ℝ≥0} (hlam0 : 0 < lam0) {θ α x : ℝ}
    (hθ : 0 < θ) (hα : 1 < α) (τ : ℝ)
    (hx : x ∈ Ioo (Real.exp (-remainingIntensity (fun _ => lam0) (lomaxMeasure θ α) τ)) 1) :
    1 - Real.log (1 / x) / remainingIntensity (fun _ => lam0) (lomaxMeasure θ α) τ =
      1 + (α - 1) * Real.log x / ((lam0 : ℝ) * θ) ∧
    1 + (α - 1) * Real.log x / ((lam0 : ℝ) * θ) ∈ Ioo 0 1 ∧
    lomaxRemainingQuantile θ α
        (1 - Real.log (1 / x) / remainingIntensity (fun _ => lam0) (lomaxMeasure θ α) τ) =
      (θ ^ (α - 1) / (1 - (1 + (α - 1) * Real.log x / ((lam0 : ℝ) * θ)))) ^
        (1 / (α - 1)) - θ := by
  have hx0 : 0 < x := (Real.exp_pos _).trans hx.1
  have hlam_ne : (lam0 : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hlam0.ne'
  have h1 : α - 1 ≠ 0 := by linarith
  have hnu : remainingIntensity (fun _ => lam0) (lomaxMeasure θ α) τ =
      (lam0 : ℝ) * θ / (α - 1) := lomax_remainingIntensity_const lam0 hθ hα τ
  have hnu_pos : 0 < remainingIntensity (fun _ => lam0) (lomaxMeasure θ α) τ := by
    rw [hnu]
    exact div_pos (mul_pos (NNReal.coe_pos.mpr hlam0) hθ) (by linarith)
  have harg : 1 - Real.log (1 / x) / remainingIntensity (fun _ => lam0) (lomaxMeasure θ α) τ =
      1 + (α - 1) * Real.log x / ((lam0 : ℝ) * θ) := by
    rw [hnu, one_div, Real.log_inv]
    field_simp [hlam_ne, hθ.ne', h1]
    ring
  have hlog_neg : Real.log x < 0 := Real.log_neg hx0 hx.2
  have hlog_gt : -remainingIntensity (fun _ => lam0) (lomaxMeasure θ α) τ < Real.log x := by
    have hlt := (Real.log_lt_log_iff (Real.exp_pos _) hx0).mpr hx.1
    rwa [Real.log_exp] at hlt
  have hmem : 1 + (α - 1) * Real.log x / ((lam0 : ℝ) * θ) ∈ Ioo 0 1 := by
    rw [← harg]
    refine ⟨?_, ?_⟩
    · rw [one_div, Real.log_inv, neg_div]
      have hdiv : Real.log x / remainingIntensity (fun _ => lam0) (lomaxMeasure θ α) τ > -1 := by
        rw [gt_iff_lt, lt_div_iff₀ hnu_pos]
        linarith
      linarith
    · rw [one_div, Real.log_inv, neg_div]
      have hdiv : Real.log x / remainingIntensity (fun _ => lam0) (lomaxMeasure θ α) τ < 0 :=
        div_neg_of_neg_of_pos hlog_neg hnu_pos
      linarith
  refine ⟨harg, hmem, ?_⟩
  rw [harg, lomaxRemainingQuantile_def]

private theorem integrable_id_lomaxMeasure {θ α : ℝ} (hθ : 0 < θ) (hα : 1 < α) :
    Integrable (fun u : ℝ≥0 => (u : ℝ)) (lomaxMeasure θ α) := by
  by_contra hnot
  have hmean : serviceMean (lomaxMeasure θ α) = 0 := by
    rw [serviceMean_def, integral_undef hnot]
  rw [lomax_serviceMean hθ hα] at hmean
  have hpos : 0 < θ / (α - 1) := div_pos hθ (sub_pos.mpr hα)
  linarith

/-- Example 3.7: for constant arrival rate $\lambda(t) = \lambda_0$ and $G = Pa(\theta, \alpha)$
($\theta > 0$, $\alpha > 1$), the intensity on `busyRegion τ` is finite. -/
theorem arrivalServiceIntensity_lomax_busyRegion_lt_top (lam0 : ℝ≥0) {θ α : ℝ} (hθ : 0 < θ)
    (hα : 1 < α) (τ : ℝ) :
    arrivalServiceIntensity (fun _ => lam0) (lomaxMeasure θ α) (busyRegion τ) < ∞ := by
  let _ : IsProbabilityMeasure (lomaxMeasure θ α) :=
    isProbabilityMeasure_lomaxMeasure hθ (by linarith)
  exact arrivalServiceIntensity_busyRegion_lt_top_of_bounded (fun _ => lam0) measurable_const
    ⟨(lam0 : ℝ), fun _ => le_rfl⟩ (lomaxMeasure θ α) (integrable_id_lomaxMeasure hθ hα) τ

/-- Example 3.7: for constant arrival rate $\lambda(t) = \lambda_0 > 0$ and
$G = Pa(\theta, \alpha)$ ($\theta > 0$, $\alpha > 1$), the intensity on `busyRegion τ` is
strictly positive. -/
theorem arrivalServiceIntensity_lomax_busyRegion_pos {lam0 : ℝ≥0} (hlam0 : 0 < lam0) {θ α : ℝ}
    (hθ : 0 < θ) (hα : 1 < α) (τ : ℝ) :
    0 < arrivalServiceIntensity (fun _ => lam0) (lomaxMeasure θ α) (busyRegion τ) := by
  let _ : IsProbabilityMeasure (lomaxMeasure θ α) :=
    isProbabilityMeasure_lomaxMeasure hθ (by linarith)
  have hfin : arrivalServiceIntensity (fun _ => lam0) (lomaxMeasure θ α) (busyRegion τ) < ∞ :=
    arrivalServiceIntensity_lomax_busyRegion_lt_top lam0 hθ hα τ
  have htoReal :
      (arrivalServiceIntensity (fun _ => lam0) (lomaxMeasure θ α) (busyRegion τ)).toReal =
        (lam0 : ℝ) * θ / (α - 1) := by
    rw [arrivalServiceIntensity_busyRegion_toReal (fun _ => lam0) measurable_const
        (lomaxMeasure θ α) τ hfin,
      ← remainingIntensity_eq_meanOccupancy, lomax_remainingIntensity_const lam0 hθ hα τ]
  have hpos_real :
      0 < (arrivalServiceIntensity (fun _ => lam0) (lomaxMeasure θ α) (busyRegion τ)).toReal := by
    rw [htoReal]
    exact div_pos (mul_pos (NNReal.coe_pos.mpr hlam0) hθ) (sub_pos.mpr hα)
  by_contra hle
  simp only [not_lt, nonpos_iff_eq_zero] at hle
  simp [hle] at hpos_real

/-- Example 3.7: for constant arrival rate
$\lambda(t) = \lambda_0 > 0$ and $G = Pa(\theta, \alpha)$ ($\theta > 0$, $\alpha > 1$), the
conditional remaining service-time distribution `remainingServiceLaw` at time $\tau$ is the
pushforward of $Pa(\theta, \alpha - 1)$ to $\mathbb{R}$. -/
theorem remainingServiceLaw_lomaxMeasure_const {lam0 : ℝ≥0} (hlam0 : 0 < lam0) {θ α : ℝ}
    (hθ : 0 < θ) (hα : 1 < α) (τ : ℝ) :
    remainingServiceLaw (fun _ => lam0) (lomaxMeasure θ α) τ =
      (lomaxMeasure θ (α - 1)).map (fun v : ℝ≥0 => (v : ℝ)) := by
  have hβ : 0 < α - 1 := sub_pos.mpr hα
  let _ : IsProbabilityMeasure (lomaxMeasure θ α) :=
    isProbabilityMeasure_lomaxMeasure hθ (by linarith)
  let _ : IsProbabilityMeasure (lomaxMeasure θ (α - 1)) :=
    isProbabilityMeasure_lomaxMeasure hθ hβ
  have hpos := arrivalServiceIntensity_lomax_busyRegion_pos hlam0 hθ hα τ
  have hfin := arrivalServiceIntensity_lomax_busyRegion_lt_top lam0 hθ hα τ
  let _ : IsProbabilityMeasure (remainingServiceLaw (fun _ => lam0) (lomaxMeasure θ α) τ) :=
    isProbabilityMeasure_remainingServiceLaw (fun _ => lam0) (lomaxMeasure θ α) τ hpos hfin
  let _ : IsProbabilityMeasure ((lomaxMeasure θ (α - 1)).map (fun v : ℝ≥0 => (v : ℝ))) :=
    ⟨by rw [Measure.map_apply measurable_coe_nnreal_real MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  refine Measure.ext_of_Iic _ _ fun x => ?_
  by_cases hx : 0 ≤ x
  · have hcompl (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
        ρ.real (Iic x) = 1 - ρ.real (Ioi x) := by
      have h : ρ.real (Ioi x) + ρ.real (Ioi x)ᶜ = 1 :=
        probReal_add_probReal_compl measurableSet_Ioi
      rw [compl_Ioi] at h
      linarith
    have hrhs_ioi :
        ((lomaxMeasure θ (α - 1)).map (fun v : ℝ≥0 => (v : ℝ))).real (Ioi x) =
          θ ^ (α - 1) * (x + θ) ^ (1 - α) := by
      rw [measureReal_def, Measure.map_apply measurable_coe_nnreal_real measurableSet_Ioi]
      have hpre : (fun v : ℝ≥0 => (v : ℝ)) ⁻¹' Ioi x = Ioi x.toNNReal := by
        ext v
        simp only [mem_preimage, mem_Ioi, ← NNReal.coe_lt_coe, Real.coe_toNNReal x hx]
      rw [hpre, ← measureReal_def, ← serviceCcdf_of_nonneg (lomaxMeasure θ (α - 1)) hx,
        lomax_serviceCcdf hθ hβ hx, show -(α - 1) = 1 - α by ring]
    have hreal :
        (remainingServiceLaw (fun _ => lam0) (lomaxMeasure θ α) τ).real (Iic x) =
          ((lomaxMeasure θ (α - 1)).map (fun v : ℝ≥0 => (v : ℝ))).real (Iic x) := by
      rw [hcompl, hcompl,
        remainingServiceLaw_real_Ioi (fun _ => lam0) measurable_const
          (lomaxMeasure θ α) τ hpos hfin hx,
        lomax_remainingServiceCcdf_const hlam0 hθ hα τ hx, hrhs_ioi]
    rw [← ENNReal.ofReal_toReal
        (measure_ne_top (remainingServiceLaw (fun _ => lam0) (lomaxMeasure θ α) τ) (Iic x)),
      ← ENNReal.ofReal_toReal
        (measure_ne_top ((lomaxMeasure θ (α - 1)).map (fun v : ℝ≥0 => (v : ℝ))) (Iic x)),
      ← measureReal_def, ← measureReal_def, hreal]
  · push Not at hx
    have hmean : 0 < serviceMean (lomaxMeasure θ α) := by
      rw [lomax_serviceMean hθ hα]
      exact div_pos hθ hβ
    have hlhs : remainingServiceLaw (fun _ => lam0) (lomaxMeasure θ α) τ (Iic x) = 0 := by
      rw [remainingServiceLaw_eq_equilibriumExcessLaw_of_const lam0 hlam0
        (lomaxMeasure θ α) (integrable_id_lomaxMeasure hθ hα) hmean τ]
      exact measure_mono_null (Iic_subset_Iic.mpr hx.le)
        (Measure.equilibriumExcessLaw_Iic_zero (lomaxMeasure θ α))
    have hpre : (fun v : ℝ≥0 => (v : ℝ)) ⁻¹' Iic x = ∅ := by
      ext v
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact hx.trans_le v.coe_nonneg
    have hrhs : ((lomaxMeasure θ (α - 1)).map (fun v : ℝ≥0 => (v : ℝ))) (Iic x) = 0 := by
      rw [Measure.map_apply measurable_coe_nnreal_real measurableSet_Iic, hpre, measure_empty]
    rw [hlhs, hrhs]

/-- Goldberg--Whitt Theorem 2.2 quantile inversion (Eq. 14 `\label{goldberg3}`) wired directly to
`lastDepartureTime N γ` and `remainingServiceLaw lam G γ`: for $e^{-\nu_\gamma} < u < 1$,
$q_T(u) = q_{G_\gamma}(1 - \log(1 / u) / \nu_\gamma)$. -/
theorem quantile_lastDepartureTime_eq_remainingServiceLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (ℝ × ℝ≥0)} {lam : ℝ → ℝ≥0} (hlam : Measurable lam)
    {G : Measure ℝ≥0} [IsProbabilityMeasure G]
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (arrivalServiceIntensity lam G))
    (γ u : ℝ)
    (hpos : 0 < arrivalServiceIntensity lam G (busyRegion γ))
    (hfin : arrivalServiceIntensity lam G (busyRegion γ) < ∞)
    (hu_lo : Real.exp (-remainingIntensity lam G γ) < u) (hu_hi : u < 1) :
    (P.map (lastDepartureTime N γ)).quantile u =
      (remainingServiceLaw lam G γ).quantile
        (1 - Real.log (1 / u) / remainingIntensity lam G γ) := by
  have hnu : 0 < remainingIntensity lam G γ := by
    rw [remainingIntensity_eq_meanOccupancy,
      ← arrivalServiceIntensity_busyRegion_toReal lam hlam G γ hfin]
    exact ENNReal.toReal_pos hpos.ne' hfin.ne
  let _ : IsProbabilityMeasure (remainingServiceLaw lam G γ) :=
    isProbabilityMeasure_remainingServiceLaw lam G γ hpos hfin
  refine quantile_lastDepartureTime_eq hlam hN γ u hfin hnu hu_lo hu_hi
    (remainingServiceLaw lam G γ) ?_ ?_
  · intro x hx
    have hsum := probReal_add_probReal_compl (μ := remainingServiceLaw lam G γ)
      (s := Ioi x) measurableSet_Ioi
    rw [compl_Ioi, ← cdf_eq_real] at hsum
    rw [remainingServiceLaw_real_Ioi lam hlam G γ hpos hfin hx] at hsum
    linarith
  · intro x hx
    let f : ℝ × ℝ≥0 → ℝ := fun p => p.1 + (p.2 : ℝ) - γ
    have hf : Measurable f :=
      (measurable_fst.add (measurable_coe_nnreal_real.comp measurable_snd)).sub measurable_const
    have hinter : f ⁻¹' Iic x ∩ busyRegion γ = ∅ := by
      ext p
      simp only [f, mem_inter_iff, mem_preimage, mem_Iic, mem_busyRegion, mem_empty_iff_false,
        iff_false, not_and]
      intro hfx _ hp2
      linarith
    have hmeas0 : remainingServiceLaw lam G γ (Iic x) = 0 := by
      rw [remainingServiceLaw_def, Measure.map_apply hf measurableSet_Iic, smul_apply,
        smul_eq_mul, Measure.restrict_apply (hf measurableSet_Iic), hinter, measure_empty, mul_zero]
    rw [cdf_eq_real, measureReal_def, hmeas0, ENNReal.toReal_zero]

/-- Example 3.7 (`\label{ex:pareto_quartile}`, Eqs. 15--16):
for constant arrival rate $\lambda(t) = \lambda_0 > 0$, service distribution
$G = Pa(\theta, \alpha)$ ($\theta > 0$, $\alpha > 1$), and
$x \in (e^{-\lambda_0 \theta / (\alpha - 1)}, 1)$, the $x$-quantile of `lastDepartureTime N τ`
equals both the `remainingServiceLaw` quantile at
$1 + (\alpha - 1)\log(x) / (\lambda_0 \theta)$ and the closed-form Pareto quantile
$(\theta^{\alpha - 1} / (1 - (1 +
  (\alpha - 1)\log(x) / (\lambda_0 \theta))))^{1 / (\alpha - 1)} - \theta$. -/
theorem quantile_lastDepartureTime_lomaxMeasure_const {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (ℝ × ℝ≥0)} {lam0 : ℝ≥0} (hlam0 : 0 < lam0)
    {θ α : ℝ} (hθ : 0 < θ) (hα : 1 < α) (τ x : ℝ)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N
      (arrivalServiceIntensity (fun _ => lam0) (lomaxMeasure θ α)))
    (hx : x ∈ Ioo (Real.exp (-((lam0 : ℝ) * θ / (α - 1)))) 1) :
    (P.map (lastDepartureTime N τ)).quantile x =
        (remainingServiceLaw (fun _ => lam0) (lomaxMeasure θ α) τ).quantile
          (1 + (α - 1) * Real.log x / ((lam0 : ℝ) * θ)) ∧
      (P.map (lastDepartureTime N τ)).quantile x =
        (θ ^ (α - 1) / (1 - (1 + (α - 1) * Real.log x / ((lam0 : ℝ) * θ)))) ^
          (1 / (α - 1)) - θ := by
  let _ : IsProbabilityMeasure (lomaxMeasure θ α) :=
    isProbabilityMeasure_lomaxMeasure hθ (by linarith)
  have hnu : remainingIntensity (fun _ => lam0) (lomaxMeasure θ α) τ =
      (lam0 : ℝ) * θ / (α - 1) := lomax_remainingIntensity_const lam0 hθ hα τ
  have hx' : x ∈ Ioo (Real.exp (-remainingIntensity (fun _ => lam0) (lomaxMeasure θ α) τ)) 1 := by
    rw [hnu]
    exact hx
  obtain ⟨harg, hmem, hquant⟩ := lomax_lastDeparture_quantile_subst hlam0 hθ hα τ hx'
  have hpos := arrivalServiceIntensity_lomax_busyRegion_pos hlam0 hθ hα τ
  have hfin := arrivalServiceIntensity_lomax_busyRegion_lt_top lam0 hθ hα τ
  have hq := quantile_lastDepartureTime_eq_remainingServiceLaw measurable_const hN τ x
    hpos hfin hx'.1 hx'.2
  refine ⟨?_, ?_⟩
  · rw [hq, harg]
  · rw [hq, remainingServiceLaw_lomaxMeasure_const hlam0 hθ hα τ,
      quantile_lomaxMeasure_pred hθ hα (harg ▸ hmem), hquant]

/-- Explicit non-vacuity witness for Example 3.7 (`quantile_lastDepartureTime_lomaxMeasure_const`)
with $\lambda_0 = 1$, $\theta = 1$, $\alpha = 2$, $\tau = 0$, and median level $x = 1 / 2$
(satisfying $e^{-1} < 1 / 2 < 1$). -/
theorem quantile_lastDepartureTime_lomaxMeasure_nonvacuity_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : Ω → Measure (ℝ × ℝ≥0)),
      TauCeti.Probability.IsPoissonRandomMeasure P N
        (arrivalServiceIntensity (fun _ => (1 : ℝ≥0)) (lomaxMeasure 1 2)) ∧
      (1 / 2 : ℝ) ∈ Ioo (Real.exp (-(((1 : ℝ≥0) : ℝ) * 1 / (2 - 1)))) 1 ∧
      (P.map (lastDepartureTime N 0)).quantile (1 / 2) =
        (remainingServiceLaw (fun _ => (1 : ℝ≥0)) (lomaxMeasure 1 2) 0).quantile
          (1 + (2 - 1) * Real.log (1 / 2) / (((1 : ℝ≥0) : ℝ) * 1)) ∧
      (P.map (lastDepartureTime N 0)).quantile (1 / 2) =
        ((1 : ℝ) ^ ((2 : ℝ) - 1) /
          (1 - (1 + (2 - 1) * Real.log (1 / 2) / (((1 : ℝ≥0) : ℝ) * 1)))) ^
          ((1 : ℝ) / ((2 : ℝ) - 1)) - 1 := by
  let Λ : Measure (ℝ × ℝ≥0) :=
    arrivalServiceIntensity (fun _ => (1 : ℝ≥0)) (lomaxMeasure 1 2)
  have hsigma_arr : SigmaFinite (arrivalIntensityMeasure (fun _ => (1 : ℝ≥0))) :=
    sigmaFinite_arrivalIntensityMeasure (fun _ => (1 : ℝ≥0))
  let _ : IsProbabilityMeasure (lomaxMeasure 1 2) :=
    isProbabilityMeasure_lomaxMeasure zero_lt_one zero_lt_two
  have hsigma : SigmaFinite Λ := by
    change SigmaFinite (arrivalServiceIntensity (fun _ => (1 : ℝ≥0)) (lomaxMeasure 1 2))
    rw [arrivalServiceIntensity_def]
    infer_instance
  let P : Measure (Measure (ℝ × ℝ≥0)) := Λ.poissonLaw
  let N : Measure (ℝ × ℝ≥0) → Measure (ℝ × ℝ≥0) := id
  have hN : TauCeti.Probability.IsPoissonRandomMeasure P N Λ :=
    TauCeti.Probability.isPoissonRandomMeasure_poissonLaw Λ
  have hx : (1 / 2 : ℝ) ∈ Ioo (Real.exp (-(((1 : ℝ≥0) : ℝ) * 1 / (2 - 1)))) 1 := by
    have hexp : -(((1 : ℝ≥0) : ℝ) * 1 / (2 - 1)) = -1 := by norm_num
    rw [hexp]
    exact ⟨Real.exp_neg_one_lt_half, by norm_num⟩
  obtain ⟨hq1, hq2⟩ := quantile_lastDepartureTime_lomaxMeasure_const
    zero_lt_one zero_lt_one one_lt_two 0 (1 / 2) hN hx
  exact ⟨Measure (ℝ × ℝ≥0), inferInstance, P, N, hN, hx, hq1, hq2⟩

/-! ### 4. Section 4.1: Linear-Arrival Pareto Closed Forms (Eqs. 17--19) -/

private theorem lomax_linear_tail_integral {θ α c b δ : ℝ} (hθ : 0 < θ) (hα : 2 < α) (hδ : 0 ≤ δ) :
    ∫ u in Ioi δ, (c - b * u) * serviceCcdf (lomaxMeasure θ α) u =
      θ ^ α * (c * ((δ + θ) ^ (1 - α) / (α - 1)) -
        b * ((δ + θ) ^ (2 - α) / (α - 2) - θ * ((δ + θ) ^ (1 - α) / (α - 1)))) := by
  have hα0 : 0 < α := by linarith
  have hint1 : IntegrableOn (fun u : ℝ => (c * θ ^ α) * (u + θ) ^ (-α)) (Ioi δ) :=
    (integrableOn_Ioi_add_rpow_neg hθ (by linarith) hδ).const_mul _
  have hint2 : IntegrableOn (fun u : ℝ => (b * θ ^ α) * (u * (u + θ) ^ (-α))) (Ioi δ) := by
    have hrew1 : (fun u : ℝ => (u + θ) ^ (1 - α)) = fun u : ℝ => (u + θ) ^ (-(α - 1)) := by
      ext u; congr 1; ring
    have hint_a : IntegrableOn (fun u : ℝ => (u + θ) ^ (1 - α)) (Ioi δ) := by
      rw [hrew1]
      exact integrableOn_Ioi_add_rpow_neg hθ (by linarith) hδ
    have hint_b : IntegrableOn (fun u : ℝ => θ * (u + θ) ^ (-α)) (Ioi δ) :=
      (integrableOn_Ioi_add_rpow_neg hθ (by linarith) hδ).const_mul θ
    have hcongr : EqOn (fun u : ℝ => u * (u + θ) ^ (-α))
        (fun u : ℝ => (u + θ) ^ (1 - α) - θ * (u + θ) ^ (-α)) (Ioi δ) := by
      intro u hu
      dsimp only
      have huθ : 0 < u + θ := by linarith [show δ < u from hu]
      have h1 : (1 - α : ℝ) = 1 + (-α) := by ring
      rw [h1, Real.rpow_add huθ, Real.rpow_one]
      ring
    exact ((hint_a.sub hint_b).congr_fun hcongr.symm measurableSet_Ioi).const_mul _
  have hcongr : EqOn (fun u : ℝ => (c - b * u) * serviceCcdf (lomaxMeasure θ α) u)
      (fun u : ℝ => (c * θ ^ α) * (u + θ) ^ (-α) -
        (b * θ ^ α) * (u * (u + θ) ^ (-α))) (Ioi δ) := by
    intro u hu
    dsimp only
    rw [lomax_serviceCcdf hθ hα0 (hδ.trans (le_of_lt hu))]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_sub hint1 hint2,
    integral_const_mul, integral_const_mul,
    integral_Ioi_add_rpow_neg hθ (by linarith) hδ, integral_Ioi_mul_add_rpow_neg hθ hα hδ]
  ring

/-- Section 4.1 (`\label{subsec:Bayes}`, Eq. 17): for $G = Pa(\theta, \alpha)$ ($\theta > 0$,
$\alpha > 2$) and linear arrival rate $\lambda(t) = \beta_0 + \beta_1 t$ for $t \le \tau$, the
remaining intensity at time $\tau$ is
$\nu_\tau = (\beta_0 + \beta_1 \tau)\theta / (\alpha - 1) -
\beta_1 \theta^2 / ((\alpha - 1)(\alpha - 2))$. -/
theorem lomax_remainingIntensity_linear (lam : ℝ → ℝ≥0) {β₀ β₁ θ α : ℝ}
    (hθ : 0 < θ) (hα : 2 < α) (τ : ℝ) (hlam : ∀ t ≤ τ, (lam t : ℝ) = β₀ + β₁ * t) :
    remainingIntensity lam (lomaxMeasure θ α) τ =
      (β₀ + β₁ * τ) * θ / (α - 1) - β₁ * θ ^ 2 / ((α - 1) * (α - 2)) := by
  rw [remainingIntensity_eq_integral_Ioi]
  have hcongr : EqOn (fun u : ℝ => (lam (τ - u) : ℝ) * serviceCcdf (lomaxMeasure θ α) u)
      (fun u : ℝ => ((β₀ + β₁ * τ) - β₁ * u) * serviceCcdf (lomaxMeasure θ α) u) (Ioi 0) := by
    intro u hu
    dsimp only
    rw [hlam (τ - u) (by linarith [show (0 : ℝ) < u from hu])]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    lomax_linear_tail_integral hθ hα le_rfl, zero_add]
  have hpow1 : θ ^ α * θ ^ (1 - α) = θ := by
    rw [← Real.rpow_add hθ]
    have hexp : α + (1 - α) = 1 := by ring
    rw [hexp, Real.rpow_one]
  have hpow2 : θ ^ α * θ ^ (2 - α) = θ ^ 2 := by
    rw [← Real.rpow_add hθ]
    have hexp : α + (2 - α) = 2 := by ring
    rw [hexp, Real.rpow_two]
  have h1 : α - 1 ≠ 0 := by linarith
  have h2 : α - 2 ≠ 0 := by linarith
  calc
    θ ^ α * ((β₀ + β₁ * τ) * (θ ^ (1 - α) / (α - 1)) -
        β₁ * (θ ^ (2 - α) / (α - 2) - θ * (θ ^ (1 - α) / (α - 1))))
      = (β₀ + β₁ * τ) * (θ ^ α * θ ^ (1 - α)) / (α - 1) -
          β₁ * (θ ^ α * θ ^ (2 - α) / (α - 2) - θ * (θ ^ α * θ ^ (1 - α)) / (α - 1)) := by ring
    _ = (β₀ + β₁ * τ) * θ / (α - 1) - β₁ * (θ ^ 2 / (α - 2) - θ * θ / (α - 1)) := by
          rw [hpow1, hpow2]
    _ = (β₀ + β₁ * τ) * θ / (α - 1) - β₁ * θ ^ 2 / ((α - 1) * (α - 2)) := by
          field_simp [h1, h2]
          ring

/-- Section 4.1 (`\label{subsec:Bayes}`, Eq. 18): for $G = Pa(\theta, \alpha)$ ($\theta > 0$,
$\alpha > 2$), linear arrival rate $\lambda(t) = \beta_0 + \beta_1 t$ for $t \le \tau$, and
$\delta \ge 0$, the survival probability is
$p_\tau(\delta) = \theta^{\alpha - 1}(\delta + \theta)^{1 - \alpha}
(1 + \beta_1 \delta / ((\beta_0 + \beta_1 \tau)(2 - \alpha) + \beta_1 \theta))$. -/
theorem lomax_survivalProb_linear (lam : ℝ → ℝ≥0) {β₀ β₁ θ α : ℝ}
    (hθ : 0 < θ) (hα : 2 < α) (τ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hlam : ∀ t ≤ τ, (lam t : ℝ) = β₀ + β₁ * t)
    (hden : (β₀ + β₁ * τ) * (2 - α) + β₁ * θ ≠ 0) :
    survivalProb lam (lomaxMeasure θ α) τ δ =
      θ ^ (α - 1) * (δ + θ) ^ (1 - α) *
        (1 + β₁ * δ / ((β₀ + β₁ * τ) * (2 - α) + β₁ * θ)) := by
  rw [survivalProb_def, remainingServiceCcdf_def, lomax_remainingIntensity_linear lam hθ hα τ hlam]
  have hshift := (measurePreserving_sub_left_here (τ + δ)).setIntegral_preimage_emb
    (measurableEmbedding_sub_left_here (τ + δ))
    (fun w : ℝ => (lam (τ + δ - w) : ℝ) * serviceCcdf (lomaxMeasure θ α) w) (Ici δ)
  have hpre : (fun u : ℝ => τ + δ - u) ⁻¹' Ici δ = Iic τ := by
    ext u
    simp only [mem_preimage, mem_Ici, mem_Iic]
    constructor <;> intro h <;> linarith
  have hrew_sub : ∀ u : ℝ, (lam (τ + δ - (τ + δ - u)) : ℝ) *
      serviceCcdf (lomaxMeasure θ α) (τ + δ - u) =
      (lam u : ℝ) * serviceCcdf (lomaxMeasure θ α) (τ + δ - u) := by
    intro u; ring_nf
  simp_rw [hrew_sub] at hshift
  rw [hpre] at hshift
  rw [hshift, integral_Ici_eq_integral_Ioi]
  have hcongr : EqOn (fun w : ℝ => (lam (τ + δ - w) : ℝ) * serviceCcdf (lomaxMeasure θ α) w)
      (fun w : ℝ => ((β₀ + β₁ * τ + β₁ * δ) - β₁ * w) * serviceCcdf (lomaxMeasure θ α) w)
      (Ioi δ) := by
    intro w hw
    dsimp only
    rw [hlam (τ + δ - w) (by linarith [show δ < w from hw])]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, lomax_linear_tail_integral hθ hα hδ,
    Real.rpow_sub_one hθ.ne']
  have hδθ : 0 < δ + θ := by linarith
  have hpow : (δ + θ) ^ (2 - α) = (δ + θ) * (δ + θ) ^ (1 - α) := by
    have h1 : (2 - α : ℝ) = 1 + (1 - α) := by ring
    rw [h1, Real.rpow_add hδθ, Real.rpow_one]
  rw [hpow]
  have h1 : α - 1 ≠ 0 := by linarith
  have h2 : α - 2 ≠ 0 := by linarith
  set D : ℝ := (β₀ + β₁ * τ) * (2 - α) + β₁ * θ
  have hD : D ≠ 0 := hden
  have hnu_eq : (β₀ + β₁ * τ) * θ / (α - 1) - β₁ * θ ^ 2 / ((α - 1) * (α - 2)) =
      -(θ * D) / ((α - 1) * (α - 2)) := by
    dsimp only [D]
    field_simp [h1, h2]
    ring
  rw [hnu_eq]
  have hnum_eq : (β₀ + β₁ * τ + β₁ * δ) * ((δ + θ) ^ (1 - α) / (α - 1)) -
      β₁ * ((δ + θ) * (δ + θ) ^ (1 - α) / (α - 2) -
        θ * ((δ + θ) ^ (1 - α) / (α - 1))) =
      -((δ + θ) ^ (1 - α) * (D + β₁ * δ)) / ((α - 1) * (α - 2)) := by
    dsimp only [D]
    field_simp [h1, h2]
    ring
  rw [hnum_eq]
  field_simp [hθ.ne', h1, h2, hD]

/-- Section 4.1 (`\label{subsec:Bayes}`, Eq. 19): for $G = Pa(\theta, \alpha)$ ($\theta > 0$,
$\alpha > 2$), linear arrival rate $\lambda(t) = \beta_0 + \beta_1 t$ on $[\tau, \tau + \delta]$,
and $\delta \ge 0$, the future-arrival mean occupancy is
$\check{m}(\tau + \delta) = \frac{\beta_0 + \beta_1 \tau}{1 - \alpha}
[\theta^\alpha (\delta + \theta)^{1 - \alpha} - \theta] + \frac{\beta_1}{(1 - \alpha)(2 - \alpha)}
[\theta^\alpha (\delta + \theta)^{2 - \alpha} - \theta^2 - \delta\theta(2 - \alpha)]$. -/
theorem lomax_futureMeanOccupancy_linear (lam : ℝ → ℝ≥0) {β₀ β₁ θ α : ℝ}
    (hθ : 0 < θ) (hα : 2 < α) (τ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hlam : ∀ t ∈ Icc τ (τ + δ), (lam t : ℝ) = β₀ + β₁ * t) :
    futureMeanOccupancy lam (lomaxMeasure θ α) τ δ =
      (β₀ + β₁ * τ) / (1 - α) * (θ ^ α * (δ + θ) ^ (1 - α) - θ) +
        β₁ / ((1 - α) * (2 - α)) *
          (θ ^ α * (δ + θ) ^ (2 - α) - θ ^ 2 - δ * θ * (2 - α)) := by
  have hα0 : 0 < α := by linarith
  rw [futureMeanOccupancy_eq_integral_Ioc, ← intervalIntegral.integral_of_le hδ]
  have hcongr : EqOn (fun u : ℝ => (lam (τ + δ - u) : ℝ) * serviceCcdf (lomaxMeasure θ α) u)
      (fun u : ℝ => (((β₀ + β₁ * τ + β₁ * (δ + θ)) * θ ^ α) * (u + θ) ^ (-α)) -
        ((β₁ * θ ^ α) * (u + θ) ^ (1 - α))) (uIcc 0 δ) := by
    intro u hu
    dsimp only
    rw [uIcc_of_le hδ] at hu
    rw [hlam (τ + δ - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩,
      lomax_serviceCcdf hθ hα0 hu.1]
    have huθ : 0 < u + θ := by linarith [hu.1]
    have hpow : (u + θ) ^ (1 - α) = (u + θ) * (u + θ) ^ (-α) := by
      have h1 : (1 - α : ℝ) = 1 + (-α) := by ring
      rw [h1, Real.rpow_add huθ, Real.rpow_one]
    rw [hpow]
    ring
  have hint1 : IntervalIntegrable
      (fun u : ℝ => ((β₀ + β₁ * τ + β₁ * (δ + θ)) * θ ^ α) * (u + θ) ^ (-α)) volume 0 δ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hδ]
    refine continuousOn_const.mul
      (ContinuousOn.rpow_const ?_ (fun u hu => Or.inl (by linarith [hu.1])))
    exact continuous_id.continuousOn.add continuousOn_const
  have hint2 : IntervalIntegrable
      (fun u : ℝ => (β₁ * θ ^ α) * (u + θ) ^ (1 - α)) volume 0 δ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hδ]
    refine continuousOn_const.mul
      (ContinuousOn.rpow_const ?_ (fun u hu => Or.inl (by linarith [hu.1])))
    exact continuous_id.continuousOn.add continuousOn_const
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub hint1 hint2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_right (fun w : ℝ => w ^ (-α)) θ,
    intervalIntegral.integral_comp_add_right (fun w : ℝ => w ^ (1 - α)) θ, zero_add]
  have hzero : (0 : ℝ) ∉ uIcc θ (δ + θ) := by
    rw [uIcc_of_le (by linarith)]
    exact fun h => (hθ.trans_le h.1).ne' rfl
  rw [integral_rpow (Or.inr ⟨by linarith, hzero⟩),
    integral_rpow (Or.inr ⟨by linarith, hzero⟩)]
  have hexp1 : -α + 1 = 1 - α := by ring
  have hexp2 : 1 - α + 1 = 2 - α := by ring
  rw [hexp1, hexp2]
  have hpow1 : θ ^ α * θ ^ (1 - α) = θ := by
    rw [← Real.rpow_add hθ]
    have h : α + (1 - α) = 1 := by ring
    rw [h, Real.rpow_one]
  have hpow2 : θ ^ α * θ ^ (2 - α) = θ ^ 2 := by
    rw [← Real.rpow_add hθ]
    have h : α + (2 - α) = 2 := by ring
    rw [h, Real.rpow_two]
  have hδθ : 0 < δ + θ := by linarith
  have hpow3 : (δ + θ) * (δ + θ) ^ (1 - α) = (δ + θ) ^ (2 - α) := by
    have h : (2 - α : ℝ) = 1 + (1 - α) := by ring
    rw [h, Real.rpow_add hδθ, Real.rpow_one]
  have h1 : 1 - α ≠ 0 := by linarith
  have h2 : 2 - α ≠ 0 := by linarith
  calc
    (β₀ + β₁ * τ + β₁ * (δ + θ)) * θ ^ α *
        (((δ + θ) ^ (1 - α) - θ ^ (1 - α)) / (1 - α)) -
      β₁ * θ ^ α * (((δ + θ) ^ (2 - α) - θ ^ (2 - α)) / (2 - α))
      = (β₀ + β₁ * τ) / (1 - α) * (θ ^ α * (δ + θ) ^ (1 - α) - θ ^ α * θ ^ (1 - α)) +
          β₁ / (1 - α) * (θ ^ α * ((δ + θ) * (δ + θ) ^ (1 - α)) -
            (δ + θ) * (θ ^ α * θ ^ (1 - α))) -
          β₁ / (2 - α) * (θ ^ α * (δ + θ) ^ (2 - α) - θ ^ α * θ ^ (2 - α)) := by ring
    _ = (β₀ + β₁ * τ) / (1 - α) * (θ ^ α * (δ + θ) ^ (1 - α) - θ) +
          β₁ / (1 - α) * (θ ^ α * (δ + θ) ^ (2 - α) - (δ + θ) * θ) -
          β₁ / (2 - α) * (θ ^ α * (δ + θ) ^ (2 - α) - θ ^ 2) := by
          rw [hpow1, hpow2, hpow3]
    _ = (β₀ + β₁ * τ) / (1 - α) * (θ ^ α * (δ + θ) ^ (1 - α) - θ) +
          β₁ / ((1 - α) * (2 - α)) *
            (θ ^ α * (δ + θ) ^ (2 - α) - θ ^ 2 - δ * θ * (2 - α)) := by
          field_simp [h1, h2]
          ring

/-- Section 4.1 (`\label{subsec:Bayes}`, line 354): for $\delta \ge 0$, the Poisson mean number
of arrivals in $[\tau, \tau + \delta)$ under linear arrival rate $\lambda(u) = \beta_0 + \beta_1 u$
is $\int_\tau^{\tau + \delta} (\beta_0 + \beta_1 u)\,du =
\beta_0 \delta + \beta_1 \delta (2\tau + \delta) / 2$. -/
theorem linear_arrival_integral {β₀ β₁ τ δ : ℝ} (hδ : 0 ≤ δ) :
    ∫ u in Ico τ (τ + δ), (β₀ + β₁ * u) = β₀ * δ + β₁ * δ * (2 * τ + δ) / 2 := by
  have h1 : IntervalIntegrable (fun _ : ℝ => β₀) volume τ (τ + δ) := intervalIntegrable_const
  have h2 : IntervalIntegrable (fun u : ℝ => β₁ * u) volume τ (τ + δ) :=
    Continuous.intervalIntegrable (by fun_prop) τ (τ + δ)
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (le_add_of_nonneg_right hδ),
    intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul, integral_id]
  ring

/-- Section 4.1 (`\label{subsec:Bayes}`, line 354): for a measurable arrival rate $\lambda$ with
$\lambda(u) = \beta_0 + \beta_1 u$ on $[\tau, \tau + \delta)$ ($\delta \ge 0$), probability
service distribution $G$, and marked Poisson random measure $N$, the arrival count on
$[\tau, \tau + \delta)$ has law $\mathrm{Po}(\beta_0 \delta + \beta_1 \delta (2\tau +
  \delta) / 2)$. -/
theorem linear_arrivalCount_hasLaw_poissonMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ × ℝ≥0)} {lam : ℝ → ℝ≥0} (hlam : Measurable lam)
    {β₀ β₁ τ δ : ℝ} (hδ : 0 ≤ δ)
    (hlin : ∀ u ∈ Ico τ (τ + δ), (lam u : ℝ) = β₀ + β₁ * u)
    {G : Measure ℝ≥0} [IsProbabilityMeasure G]
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (arrivalServiceIntensity lam G)) :
    HasLaw (fun ω => ⌊(N ω (Ico τ (τ + δ) ×ˢ univ)).toNNReal⌋₊)
      (poissonMeasure (β₀ * δ + β₁ * δ * (2 * τ + δ) / 2).toNNReal) P := by
  have hbdd : ∃ C : ℝ, ∀ u ∈ Ico τ (τ + δ), (lam u : ℝ) ≤ C := by
    refine ⟨β₀ + max (β₁ * τ) (β₁ * (τ + δ)), fun u hu => ?_⟩
    rw [hlin u hu]
    have hmul : β₁ * u ≤ max (β₁ * τ) (β₁ * (τ + δ)) := by
      rcases le_total 0 β₁ with hβ | hβ
      · exact le_trans (mul_le_mul_of_nonneg_left hu.2.le hβ) (le_max_right _ _)
      · exact le_trans (mul_le_mul_of_nonpos_left hu.1 hβ) (le_max_left _ _)
    linarith
  have hfin : arrivalServiceIntensity lam G (Ico τ (τ + δ) ×ˢ univ) < ∞ :=
    arrivalServiceIntensity_Ico_prod_univ_lt_top_of_bounded lam hlam hbdd G
  have hlaw := arrivalCount_hasLaw_poissonMeasure hlam hN τ δ hfin
  have hint :
      ∫ u in Ico τ (τ + δ), (lam u : ℝ) = β₀ * δ + β₁ * δ * (2 * τ + δ) / 2 := by
    rw [setIntegral_congr_fun measurableSet_Ico fun u hu => hlin u hu,
      linear_arrival_integral hδ]
  rwa [hint] at hlaw

/-- Non-vacuity witness for Section 4.1 linear-arrival Pareto formulas (Eqs. 17--19) with
$\beta_0 = 10$, $\beta_1 = -1$, $\tau = 0$, $\delta = 1$, $\theta = 1$, and $\alpha = 3$. -/
theorem lomax_linear_nonvacuity_witness :
    ∃ lam : ℝ → ℝ≥0,
      Measurable lam ∧
      (∀ t ≤ (0 : ℝ), (lam t : ℝ) = 10 + (-1) * t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (lam t : ℝ) = 10 + (-1) * t) ∧
      ((10 + (-1) * (0 : ℝ)) * (2 - 3) + (-1) * 1 ≠ 0) ∧
      remainingIntensity lam (lomaxMeasure 1 3) 0 = 11 / 2 ∧
      survivalProb lam (lomaxMeasure 1 3) 0 1 = 3 / 11 ∧
      futureMeanOccupancy lam (lomaxMeasure 1 3) 0 1 = 7 / 2 := by
  let lam : ℝ → ℝ≥0 := fun t => (10 - t).toNNReal
  have hlam1 : ∀ t ≤ (0 : ℝ), (lam t : ℝ) = 10 + (-1 : ℝ) * t := by
    intro t ht
    rw [Real.coe_toNNReal _ (by linarith)]
    ring
  have hlam2 : ∀ t ∈ Icc (0 : ℝ) 1, (lam t : ℝ) = 10 + (-1 : ℝ) * t := by
    intro t ht
    rw [Real.coe_toNNReal _ (by linarith [ht.2])]
    ring
  have hden : (10 + (-1 : ℝ) * (0 : ℝ)) * (2 - 3) + (-1 : ℝ) * 1 ≠ 0 := by norm_num
  refine ⟨lam, by fun_prop, hlam1, hlam2, hden, ?_, ?_, ?_⟩
  · rw [lomax_remainingIntensity_linear lam (by norm_num) (by norm_num) 0 hlam1]
    norm_num
  · rw [lomax_survivalProb_linear lam (by norm_num) (by norm_num) 0 (by norm_num) hlam1 hden]
    have hp : (1 + 1 : ℝ) ^ (1 - 3 : ℝ) = 1 / 4 := by
      rw [show (1 - 3 : ℝ) = -2 by norm_num, Real.rpow_neg (by norm_num)]
      norm_num
    rw [hp]
    norm_num
  · have hlam2' : ∀ t ∈ Icc (0 : ℝ) (0 + 1), (lam t : ℝ) = 10 + (-1 : ℝ) * t := by
      simpa using hlam2
    rw [lomax_futureMeanOccupancy_linear lam (by norm_num) (by norm_num) 0 (by norm_num) hlam2']
    have hp1 : (1 + 1 : ℝ) ^ (1 - 3 : ℝ) = 1 / 4 := by
      rw [show (1 - 3 : ℝ) = -2 by norm_num, Real.rpow_neg (by norm_num)]
      norm_num
    have hp2 : (1 + 1 : ℝ) ^ (2 - 3 : ℝ) = 1 / 2 := by
      rw [show (2 - 3 : ℝ) = -1 by norm_num, Real.rpow_neg (by norm_num)]
      norm_num
    rw [hp1, hp2]
    norm_num

/-! ### 5. Section 4.2: Mean-to-Scale Parameterization (Example 4.3) -/

/-- Section 4.2, Example 4.3 (`\label{ex:policymod}`, line 405): setting $\theta = m(\alpha - 1)$
for $m > 0$ and $\alpha > 1$ yields $\mathbb{E}[S] = m$. -/
theorem lomax_serviceMean_of_scale {m α : ℝ} (hm : 0 < m) (hα : 1 < α) :
    serviceMean (lomaxMeasure (m * (α - 1)) α) = m := by
  have hβ : 0 < α - 1 := sub_pos.mpr hα
  rw [lomax_serviceMean (mul_pos hm hβ) hα]
  exact mul_div_cancel_right₀ m hβ.ne'

/-! ### 6. Section 4.3: Duffield--Whitt (1997) Theorem 8 Pareto Scaling -/

/-- Conditional residual service-time distribution $Y_x \stackrel{d}{=} (S - x \mid S > x)$ on
$\mathbb{R}_{\ge 0}$ given elapsed service time $x \ge 0$ (Section 4.3, line 428). -/
@[expose] noncomputable def residualServiceLaw (G : Measure ℝ≥0) (x : ℝ≥0) : Measure ℝ≥0 :=
  (G[|Ioi x]).map (fun s : ℝ≥0 => s - x)

/-- Definition lemma for `residualServiceLaw`. -/
theorem residualServiceLaw_def (G : Measure ℝ≥0) (x : ℝ≥0) :
    residualServiceLaw G x = (G[|Ioi x]).map (fun s : ℝ≥0 => s - x) := rfl

/-- When $G$ is a probability measure with $G((x, \infty)) \ne 0$, `residualServiceLaw G x` is a
probability measure on $\mathbb{R}_{\ge 0}$. -/
theorem isProbabilityMeasure_residualServiceLaw (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    {x : ℝ≥0} (hx : G (Ioi x) ≠ 0) :
    IsProbabilityMeasure (residualServiceLaw G x) := by
  let _ : IsProbabilityMeasure G[|Ioi x] := cond_isProbabilityMeasure hx
  rw [residualServiceLaw_def]
  exact ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- For a probability measure $G$ with $G((x, \infty)) \ne 0$, the CCDF of `residualServiceLaw G x`
at $t \ge 0$ is $H_x^c(t) = G^c(t + x) / G^c(x)$ (Section 4.3, line 420). -/
theorem serviceCcdf_residualServiceLaw (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    {x : ℝ≥0} (hx : G (Ioi x) ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    serviceCcdf (residualServiceLaw G x) t =
      serviceCcdf G (t + (x : ℝ)) / serviceCcdf G (x : ℝ) := by
  have htx : 0 ≤ t + (x : ℝ) := add_nonneg ht x.coe_nonneg
  have hpos : 0 < (G (Ioi x)).toReal := ENNReal.toReal_pos hx (measure_ne_top G _)
  rw [serviceCcdf_of_nonneg _ ht, serviceCcdf_of_nonneg _ htx,
    serviceCcdf_of_nonneg _ x.coe_nonneg, residualServiceLaw_def,
    measureReal_def, measureReal_def, measureReal_def,
    Measure.map_apply (by fun_prop) measurableSet_Ioi,
    cond_apply measurableSet_Ioi G ((fun s : ℝ≥0 => s - x) ⁻¹' Ioi t.toNNReal)]
  have hinter : Ioi x ∩ (fun s : ℝ≥0 => s - x) ⁻¹' Ioi t.toNNReal =
      Ioi (t + (x : ℝ)).toNNReal := by
    ext s
    simp only [mem_inter_iff, mem_Ioi, mem_preimage, Real.toNNReal_add ht x.coe_nonneg,
      Real.toNNReal_coe]
    constructor
    · rintro ⟨_, hs⟩
      exact lt_tsub_iff_right.mp hs
    · intro hs
      exact ⟨lt_of_le_of_lt le_add_self hs, lt_tsub_iff_right.mpr hs⟩
  rw [hinter, Real.toNNReal_coe, ENNReal.toReal_mul, ENNReal.toReal_inv]
  field_simp [hpos.ne']

/-- Positive scaling of the Type II (Lomax) Pareto distribution: multiplying by $b > 0$ scales
the threshold $\theta$ to $b\theta$ and preserves the shape $\alpha$. -/
theorem lomaxMeasure_map_const_mul {θ α b : ℝ} (hθ : 0 < θ) (hα : 0 < α) (hb : 0 < b) :
    (lomaxMeasure θ α).map (fun u : ℝ≥0 => b.toNNReal * u) = lomaxMeasure (b * θ) α := by
  rw [lomaxMeasure_def, lomaxMeasure_def, ← paretoMeasure_map_const_mul hθ hα hb,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (measurable_const_mul b)]
  refine Measure.map_congr ?_
  filter_upwards [ae_paretoMeasure_mem_Ici θ α] with y hy
  ext
  simp only [Function.comp_apply]
  rw [NNReal.coe_mul, Real.coe_toNNReal b hb.le, Real.coe_toNNReal _ (sub_nonneg.mpr hy),
    Real.coe_toNNReal _ (show 0 ≤ b * y - b * θ by nlinarith)]
  ring

/-- Section 4.3 (Duffield--Whitt 1997 Theorem 8, line 427): for $G = Pa(\theta, \alpha)$
($\theta > 0$, $\alpha > 0$) and elapsed service time $x \ge 0$, the conditional residual
service-time CCDF satisfies $H_x^c(t) = G^c(t + x) / G^c(x) = G^c(t (x / \theta + 1)^{-1})$
for all $t \ge 0$. -/
theorem lomax_residualCcdf_scaling {θ α x t : ℝ} (hθ : 0 < θ) (hα : 0 < α)
    (hx : 0 ≤ x) (ht : 0 ≤ t) :
    serviceCcdf (lomaxMeasure θ α) (t + x) / serviceCcdf (lomaxMeasure θ α) x =
      serviceCcdf (lomaxMeasure θ α) (t * (x / θ + 1)⁻¹) := by
  have h1 : 0 < x / θ + 1 := by positivity
  have hscaled : 0 ≤ t * (x / θ + 1)⁻¹ := mul_nonneg ht (inv_nonneg.mpr h1.le)
  rw [lomax_serviceCcdf hθ hα (by linarith), lomax_serviceCcdf hθ hα hx,
    lomax_serviceCcdf hθ hα hscaled]
  have hxθ : 0 < x + θ := by linarith
  have htxθ : 0 < t + x + θ := by linarith
  have harg : t * (x / θ + 1)⁻¹ + θ = θ * ((t + x + θ) / (x + θ)) := by
    have hden : x / θ + 1 = (x + θ) / θ := by
      field_simp [hθ.ne']
    rw [hden, inv_div]
    field_simp [hxθ.ne']
    ring
  rw [harg, Real.mul_rpow hθ.le (div_nonneg htxθ.le hxθ.le),
    Real.div_rpow htxθ.le hxθ.le]
  have hcancel : θ ^ α * θ ^ (-α) = 1 := by
    rw [← Real.rpow_add hθ, add_neg_cancel, Real.rpow_zero]
  have hθ_ne : θ ^ α ≠ 0 := (Real.rpow_pos_of_pos hθ α).ne'
  calc
    θ ^ α * (t + x + θ) ^ (-α) / (θ ^ α * (x + θ) ^ (-α))
      = (t + x + θ) ^ (-α) / (x + θ) ^ (-α) := mul_div_mul_left _ _ hθ_ne
    _ = 1 * ((t + x + θ) ^ (-α) / (x + θ) ^ (-α)) := (one_mul _).symm
    _ = (θ ^ α * θ ^ (-α)) * ((t + x + θ) ^ (-α) / (x + θ) ^ (-α)) := by rw [hcancel]
    _ = θ ^ α * (θ ^ (-α) * ((t + x + θ) ^ (-α) / (x + θ) ^ (-α))) := by ring

private theorem lomaxMeasure_Ioi_ne_zero {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α) (x : ℝ≥0) :
    lomaxMeasure θ α (Ioi x) ≠ 0 := by
  intro hz
  have hpos : 0 < serviceCcdf (lomaxMeasure θ α) (x : ℝ) := by
    rw [lomax_serviceCcdf hθ hα x.coe_nonneg]
    exact mul_pos (Real.rpow_pos_of_pos hθ α)
      (Real.rpow_pos_of_pos (by linarith [x.coe_nonneg]) _)
  have hzero : serviceCcdf (lomaxMeasure θ α) (x : ℝ) = 0 := by
    rw [serviceCcdf_of_nonneg _ x.coe_nonneg, Real.toNNReal_coe, measureReal_def, hz,
      ENNReal.toReal_zero]
  linarith

/-- Section 4.3 (Duffield--Whitt 1997 Theorem 8, line 428): for $G = Pa(\theta, \alpha)$
($\theta > 0$, $\alpha > 0$) and elapsed service time $x \ge 0$, the conditional residual
service-time distribution equals $Pa((1 + x / \theta)\theta, \alpha)$. -/
theorem residualServiceLaw_lomaxMeasure_eq {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α) (x : ℝ≥0) :
    residualServiceLaw (lomaxMeasure θ α) x = lomaxMeasure ((1 + (x : ℝ) / θ) * θ) α := by
  let b : ℝ := 1 + (x : ℝ) / θ
  have hb : 0 < b := by positivity
  let _ : IsProbabilityMeasure (lomaxMeasure θ α) := isProbabilityMeasure_lomaxMeasure hθ hα
  have hx_ne : lomaxMeasure θ α (Ioi x) ≠ 0 := lomaxMeasure_Ioi_ne_zero hθ hα x
  let _ : IsProbabilityMeasure (residualServiceLaw (lomaxMeasure θ α) x) :=
    isProbabilityMeasure_residualServiceLaw (lomaxMeasure θ α) hx_ne
  let _ : IsProbabilityMeasure (lomaxMeasure (b * θ) α) :=
    isProbabilityMeasure_lomaxMeasure (mul_pos hb hθ) hα
  refine Measure.ext_of_Iic _ _ fun a => ?_
  have htail : (residualServiceLaw (lomaxMeasure θ α) x).real (Ioi a) =
      (lomaxMeasure (b * θ) α).real (Ioi a) := by
    have h1 : (residualServiceLaw (lomaxMeasure θ α) x).real (Ioi a) =
        serviceCcdf (residualServiceLaw (lomaxMeasure θ α) x) (a : ℝ) := by
      rw [serviceCcdf_of_nonneg _ a.coe_nonneg, Real.toNNReal_coe]
    have h2 : (lomaxMeasure (b * θ) α).real (Ioi a) =
        serviceCcdf (lomaxMeasure (b * θ) α) (a : ℝ) := by
      rw [serviceCcdf_of_nonneg _ a.coe_nonneg, Real.toNNReal_coe]
    rw [h1, h2, serviceCcdf_residualServiceLaw (lomaxMeasure θ α) hx_ne a.coe_nonneg,
      lomax_residualCcdf_scaling hθ hα x.coe_nonneg a.coe_nonneg,
      lomax_serviceCcdf hθ hα (mul_nonneg a.coe_nonneg (inv_nonneg.mpr (by positivity))),
      lomax_serviceCcdf (mul_pos hb hθ) hα a.coe_nonneg]
    have hsum1 : 0 < (a : ℝ) * ((x : ℝ) / θ + 1)⁻¹ + θ := by positivity
    have harg : (a : ℝ) + b * θ = b * ((a : ℝ) * ((x : ℝ) / θ + 1)⁻¹ + θ) := by
      have hb_eq : b = (x : ℝ) / θ + 1 := by ring
      rw [hb_eq]
      field_simp [hb.ne']
    rw [harg, Real.mul_rpow hb.le hsum1.le, Real.mul_rpow hb.le hθ.le]
    have hcancel : b ^ α * b ^ (-α) = 1 := by
      rw [← Real.rpow_add hb, add_neg_cancel, Real.rpow_zero]
    calc
      θ ^ α * ((a : ℝ) * ((x : ℝ) / θ + 1)⁻¹ + θ) ^ (-α)
        = (b ^ α * b ^ (-α)) * (θ ^ α * ((a : ℝ) * ((x : ℝ) / θ + 1)⁻¹ + θ) ^ (-α)) := by
            rw [hcancel, one_mul]
      _ = b ^ α * θ ^ α * (b ^ (-α) * ((a : ℝ) * ((x : ℝ) / θ + 1)⁻¹ + θ) ^ (-α)) := by ring
  have hreal : (residualServiceLaw (lomaxMeasure θ α) x).real (Iic a) =
      (lomaxMeasure (b * θ) α).real (Iic a) := by
    have hs1 := probReal_add_probReal_compl (μ := residualServiceLaw (lomaxMeasure θ α) x)
      (s := Iic a) measurableSet_Iic
    have hs2 := probReal_add_probReal_compl (μ := lomaxMeasure (b * θ) α)
      (s := Iic a) measurableSet_Iic
    rw [compl_Iic] at hs1 hs2
    linarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top (residualServiceLaw (lomaxMeasure θ α) x) (Iic a)),
    ← ENNReal.ofReal_toReal (measure_ne_top (lomaxMeasure (b * θ) α) (Iic a)),
    ← measureReal_def, ← measureReal_def, hreal]

/-- Section 4.3 (Duffield--Whitt 1997 Theorem 8, line 428): distributional scaling
$Y_x(\theta, \alpha) \stackrel{d}{=} (1 + x / \theta) Y(\theta, \alpha)$. -/
theorem residualServiceLaw_lomaxMeasure {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α) (x : ℝ≥0) :
    residualServiceLaw (lomaxMeasure θ α) x =
      (lomaxMeasure θ α).map (fun u : ℝ≥0 => (1 + (x : ℝ) / θ).toNNReal * u) := by
  rw [residualServiceLaw_lomaxMeasure_eq hθ hα x,
    lomaxMeasure_map_const_mul hθ hα (by positivity : 0 < 1 + (x : ℝ) / θ)]

/-- Section 4.3 (Duffield--Whitt 1997 Theorem 8, line 429): for $G = Pa(\theta, \alpha)$
($\theta > 0$, $\alpha > 1$) and elapsed service time $x \ge 0$, the scaled mean remaining
service time is $(1 + x / \theta)\,\mathbb{E}[S] = (1 + x / \theta)\frac{\theta}{\alpha - 1}$
(matching $\mathbb{E}[Y_x(\theta, \alpha)]$). -/
theorem lomax_residualMean_scaling {θ α : ℝ} (hθ : 0 < θ) (hα : 1 < α) (x : ℝ) :
    (1 + x / θ) * serviceMean (lomaxMeasure θ α) = (1 + x / θ) * (θ / (α - 1)) := by
  rw [lomax_serviceMean hθ hα]

/-- Section 4.3 (Duffield--Whitt 1997 Theorem 8, lines 428--429): scaling $\theta$ by
$1 + x / \theta$ for $x \ge 0$ scales the expected service time by $1 + x / \theta$, so
$\mathbb{E}[Y_x(\theta, \alpha)] = (1 + x / \theta)\,\mathbb{E}[Y(\theta, \alpha)]$. -/
theorem serviceMean_lomaxMeasure_scale {θ α x : ℝ} (hθ : 0 < θ) (hα : 1 < α) (hx : 0 ≤ x) :
    serviceMean (lomaxMeasure ((1 + x / θ) * θ) α) =
      (1 + x / θ) * serviceMean (lomaxMeasure θ α) := by
  have hb : 0 < 1 + x / θ := by positivity
  rw [lomax_serviceMean (mul_pos hb hθ) hα, lomax_serviceMean hθ hα]
  ring

/-- Section 4.3 (Duffield--Whitt 1997 Theorem 8, line 429): mean equality
$\mathbb{E}[Y_x(\theta, \alpha)] = (1 + x / \theta)\,\mathbb{E}[Y(\theta, \alpha)]$. -/
theorem serviceMean_residualServiceLaw_lomaxMeasure {θ α : ℝ} (hθ : 0 < θ) (hα : 1 < α)
    (x : ℝ≥0) :
    serviceMean (residualServiceLaw (lomaxMeasure θ α) x) =
      (1 + (x : ℝ) / θ) * serviceMean (lomaxMeasure θ α) := by
  rw [residualServiceLaw_lomaxMeasure_eq hθ (by linarith) x,
    serviceMean_lomaxMeasure_scale hθ hα x.coe_nonneg]

/-- Section 4.3 (Duffield--Whitt 1997 Theorem 8, line 428): `HasLaw` scaling form
$Y_x(\theta, \alpha) \stackrel{d}{=} (1 + x / \theta) Y(\theta, \alpha)$ when
$Y \sim Pa(\theta, \alpha)$. -/
theorem hasLaw_const_mul_eq_residualServiceLaw_lomaxMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ≥0} {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α) (x : ℝ≥0)
    (hY : HasLaw Y (lomaxMeasure θ α) P) :
    HasLaw (fun ω => (1 + (x : ℝ) / θ).toNNReal * Y ω)
      (residualServiceLaw (lomaxMeasure θ α) x) P := by
  have hm : Measurable (fun u : ℝ≥0 => (1 + (x : ℝ) / θ).toNNReal * u) := by fun_prop
  have hlaw : HasLaw (fun ω => (1 + (x : ℝ) / θ).toNNReal * Y ω)
      ((lomaxMeasure θ α).map (fun u : ℝ≥0 => (1 + (x : ℝ) / θ).toNNReal * u)) P :=
    (hasLaw_map (P := lomaxMeasure θ α) hm.aemeasurable).fun_comp hY
  rwa [← residualServiceLaw_lomaxMeasure hθ hα x] at hlaw

/-- Section 4.3 (Duffield--Whitt 1997 Theorem 8, line 429): closed-form expectation
$\mathbb{E}[Y_x(\theta, \alpha)] = (1 + x / \theta) \frac{\theta}{\alpha - 1}$ for $\theta > 0$
and $\alpha > 1$. -/
theorem integral_residualServiceLaw_lomaxMeasure {θ α : ℝ} (hθ : 0 < θ) (hα : 1 < α) (x : ℝ≥0) :
    serviceMean (residualServiceLaw (lomaxMeasure θ α) x) =
      (1 + (x : ℝ) / θ) * (θ / (α - 1)) := by
  rw [serviceMean_residualServiceLaw_lomaxMeasure hθ hα x, lomax_serviceMean hθ hα]

end Papers.arxiv_2302_11395

end
