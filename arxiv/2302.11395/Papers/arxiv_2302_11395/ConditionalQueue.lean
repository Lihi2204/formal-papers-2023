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

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2302_11395.QueueModel
public import TauCeti.Probability.Distributions.Binomial.Basic

import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Independence

/-!
# Conditional Occupancy Distribution of an Observed $M_t/G/\infty$ Queue

This module formalizes Section 3.2 of Sonenberg et al.: past and
future cut functions, Goldberg--Whitt's conditional remaining service-time distribution $G_\tau^c$
(Theorem 3.3, Eqs. 5--7), Weber--Weiss's binomial-plus-Poisson decomposition of $Q(\tau + \delta)$
(Theorem 3.4, Eq. 9), the conditional PMF, mean, and variance (Proposition 3.5, Eq. 10), the
departure-process superposition, and the high-load Poisson initial-state approximation (Eq. 11).

## Main declarations

- `Papers.arxiv_2302_11395.pastCut`, `Papers.arxiv_2302_11395.futureCut`: past and future cut
  functions $\hat{f}(t)$ and $\check{f}(t)$ at observation time $\tau$.
- `Papers.arxiv_2302_11395.remainingIntensity`, `remainingServiceCcdf`, `remainingServiceCdf`,
  `survivalProb`, `futureMeanOccupancy`: $\nu_\tau$, $G_\tau^c(x)$, $G_\tau(x)$, $p_\tau(\delta)$,
  and $\check{m}(\tau + \delta)$ (Eqs. 5--6, 9).
- `Papers.arxiv_2302_11395.poisson_cond_add_eq_binomial`: conditional binomial law of the
  surviving initial cohort given $Q(\tau) = n$ (Theorem 3.3).
- `Papers.arxiv_2302_11395.excessCdf_pos` and `remainingServiceCcdf_step`: strict positivity
  of $G_e(\tau)$ and step-arrival excess ratio formula
  $G_\tau^c(x) = (G_e(\tau + x) - G_e(x)) / G_e(\tau)$ (Eq. 7).
- `Papers.arxiv_2302_11395.futureMeanOccupancy_eq_integral_Ioc` and
  `weber_weiss_conditional_decomp`: Weber--Weiss decomposition
  $Q(\tau + \delta) = N_{(3)} + N_{(5)}$ (Theorem 3.4).
- `Papers.arxiv_2302_11395.binomial_add_poisson_pmf`, `binomial_add_poisson_mean`,
  `binomial_add_poisson_variance`: conditional PMF, mean, and variance (Proposition 3.5, Eq. 10).
- `Papers.arxiv_2302_11395.poisson_binomial_thinning_add_poisson` and
  `hasSum_poisson_binomial_add_poisson`: high-load Poisson initial-state law
  $\mathrm{Po}(n p_\tau(\delta) + \check{m}(\tau + \delta))$
  (Eq. 11).

## Source correspondence

- `main.tex`, Section 3.2,
  Theorem 3.3 (`\label{remainingtheogoldberg}`, Eqs. 5--7), Theorem 3.4 (`\label{rvQtaudelta}`,
  Eq. 9 `\label{poisonweberintegral}`), Proposition 3.5 (`\label{transient_dist_thm}`, Eq. 10),
  departure superposition (line 264), and Eq. 11.

## Source notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_11395

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal unitInterval

/-- Past cut function $\hat{f}(t) = f(t)$ for $t < \tau$ and $0$ for $t \ge \tau$
(Section 3.2, line 201). -/
noncomputable def pastCut (τ : ℝ) (f : ℝ → ℝ≥0) (t : ℝ) : ℝ≥0 :=
  if t < τ then f t else 0

/-- Future cut function $\check{f}(t) = 0$ for $t < \tau$ and $f(t)$ for $t \ge \tau$
(Section 3.2, line 201). -/
noncomputable def futureCut (τ : ℝ) (f : ℝ → ℝ≥0) (t : ℝ) : ℝ≥0 :=
  if τ ≤ t then f t else 0

@[simp]
theorem pastCut_of_lt {τ t : ℝ} (f : ℝ → ℝ≥0) (ht : t < τ) :
    pastCut τ f t = f t := by
  simp [pastCut, ht]

@[simp]
theorem pastCut_of_ge {τ t : ℝ} (f : ℝ → ℝ≥0) (ht : τ ≤ t) :
    pastCut τ f t = 0 := by
  simp [pastCut, not_lt.mpr ht]

@[simp]
theorem futureCut_of_lt {τ t : ℝ} (f : ℝ → ℝ≥0) (ht : t < τ) :
    futureCut τ f t = 0 := by
  simp [futureCut, not_le.mpr ht]

@[simp]
theorem futureCut_of_ge {τ t : ℝ} (f : ℝ → ℝ≥0) (ht : τ ≤ t) :
    futureCut τ f t = f t := by
  simp [futureCut, ht]

/-- Decomposition $f(t) = \hat{f}(t) + \check{f}(t)$ into past and future cut functions. -/
theorem pastCut_add_futureCut (τ : ℝ) (f : ℝ → ℝ≥0) (t : ℝ) :
    pastCut τ f t + futureCut τ f t = f t := by
  by_cases ht : t < τ
  · simp [ht]
  · have hge : τ ≤ t := le_of_not_gt ht
    simp [hge]

theorem measurable_pastCut (τ : ℝ) {f : ℝ → ℝ≥0} (hf : Measurable f) :
    Measurable (pastCut τ f) :=
  Measurable.ite measurableSet_Iio hf measurable_const

theorem measurable_futureCut (τ : ℝ) {f : ℝ → ℝ≥0} (hf : Measurable f) :
    Measurable (futureCut τ f) :=
  Measurable.ite measurableSet_Ici hf measurable_const

private theorem measurePreserving_sub_left (c : ℝ) :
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

private theorem measurableEmbedding_sub_left (c : ℝ) :
    MeasurableEmbedding (fun u : ℝ => c - u) := by
  have h1 : (fun u : ℝ => c - u) = (fun u : ℝ => c + u) ∘ Neg.neg := by
    ext u; simp [sub_eq_add_neg]
  rw [h1]
  exact (measurableEmbedding_addLeft c).comp measurableEmbedding_neg

/-- Expected number of individuals $\nu_\tau = \int_{-\infty}^\tau \lambda(u) G^c(\tau - u)\,du$
present at observation time $\tau$ (`\label{meannumbertau}`, Eq. 6). -/
noncomputable def remainingIntensity (lam : ℝ → ℝ≥0) (G : Measure ℝ≥0) (τ : ℝ) : ℝ :=
  ∫ u in Iic τ, (lam u : ℝ) * serviceCcdf G (τ - u)

/-- Definition lemma for `remainingIntensity`. -/
theorem remainingIntensity_def (lam : ℝ → ℝ≥0) (G : Measure ℝ≥0) (τ : ℝ) :
    remainingIntensity lam G τ = ∫ u in Iic τ, (lam u : ℝ) * serviceCcdf G (τ - u) := rfl

/-- `remainingIntensity` coincides with `meanOccupancy`. -/
theorem remainingIntensity_eq_meanOccupancy (lam : ℝ → ℝ≥0) (G : Measure ℝ≥0) (τ : ℝ) :
    remainingIntensity lam G τ = meanOccupancy lam G τ := rfl

/-- Change-of-variables identity $\nu_\tau = \int_0^\infty \lambda(\tau - u) G^c(u)\,du$
(second equality in Eq. 6 `\label{meannumbertau}`). -/
theorem remainingIntensity_eq_integral_Ioi (lam : ℝ → ℝ≥0) (G : Measure ℝ≥0) (τ : ℝ) :
    remainingIntensity lam G τ = ∫ u in Ioi (0 : ℝ), (lam (τ - u) : ℝ) * serviceCcdf G u := by
  have hshift := (measurePreserving_sub_left τ).setIntegral_preimage_emb
    (measurableEmbedding_sub_left τ)
    (fun s : ℝ => (lam s : ℝ) * serviceCcdf G (τ - s)) (Iic τ)
  have hpre : (fun u : ℝ => τ - u) ⁻¹' Iic τ = Ici 0 := by
    ext u; simp
  rw [hpre] at hshift
  rw [remainingIntensity_def, ← hshift, integral_Ici_eq_integral_Ioi]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  ring_nf

/-- Conditional remaining service-time CCDF $G_\tau^c(x) = \frac{1}{\nu_\tau}
\int_{-\infty}^\tau \lambda(u) G^c(\tau + x - u)\,du$ (`\label{ccdfremain}`, Eq. 5). -/
noncomputable def remainingServiceCcdf (lam : ℝ → ℝ≥0) (G : Measure ℝ≥0) (τ x : ℝ) : ℝ :=
  (remainingIntensity lam G τ)⁻¹ * ∫ u in Iic τ, (lam u : ℝ) * serviceCcdf G (τ + x - u)

/-- Definition lemma for `remainingServiceCcdf`. -/
theorem remainingServiceCcdf_def (lam : ℝ → ℝ≥0) (G : Measure ℝ≥0) (τ x : ℝ) :
    remainingServiceCcdf lam G τ x =
      (remainingIntensity lam G τ)⁻¹ * ∫ u in Iic τ, (lam u : ℝ) * serviceCcdf G (τ + x - u) := rfl

/-- Conditional remaining service-time CDF $G_\tau(x) = 1 - G_\tau^c(x)$. -/
noncomputable def remainingServiceCdf (lam : ℝ → ℝ≥0) (G : Measure ℝ≥0) (τ x : ℝ) : ℝ :=
  1 - remainingServiceCcdf lam G τ x

/-- Definition lemma for `remainingServiceCdf`. -/
theorem remainingServiceCdf_def (lam : ℝ → ℝ≥0) (G : Measure ℝ≥0) (τ x : ℝ) :
    remainingServiceCdf lam G τ x = 1 - remainingServiceCcdf lam G τ x := rfl

/-- Retention probability $p_\tau(\delta) = G_\tau^c(\delta)$ for individuals observed at $\tau$
to remain in service at $\tau + \delta$ (Theorem 3.4, line 241). -/
noncomputable def survivalProb (lam : ℝ → ℝ≥0) (G : Measure ℝ≥0) (τ δ : ℝ) : ℝ :=
  remainingServiceCcdf lam G τ δ

/-- Definition lemma for `survivalProb`. -/
theorem survivalProb_def (lam : ℝ → ℝ≥0) (G : Measure ℝ≥0) (τ δ : ℝ) :
    survivalProb lam G τ δ = remainingServiceCcdf lam G τ δ := rfl

/-- Future-arrival expected occupancy $\check{m}(\tau + \delta) =
m_{\check{\lambda}}(\tau + \delta)$ (Eq. 9). -/
noncomputable def futureMeanOccupancy (lam : ℝ → ℝ≥0) (G : Measure ℝ≥0) (τ δ : ℝ) : ℝ :=
  meanOccupancy (futureCut τ lam) G (τ + δ)

/-- Definition lemma for `futureMeanOccupancy`. -/
theorem futureMeanOccupancy_def (lam : ℝ → ℝ≥0) (G : Measure ℝ≥0) (τ δ : ℝ) :
    futureMeanOccupancy lam G τ δ = meanOccupancy (futureCut τ lam) G (τ + δ) := rfl

/-- At $x = 0$, $G_\tau^c(0) = 1$ whenever $\nu_\tau \ne 0$. -/
theorem remainingServiceCcdf_zero (lam : ℝ → ℝ≥0) (G : Measure ℝ≥0) (τ : ℝ)
    (hnu : remainingIntensity lam G τ ≠ 0) :
    remainingServiceCcdf lam G τ 0 = 1 := by
  simp only [remainingServiceCcdf_def, add_zero]
  exact inv_mul_cancel₀ hnu

/-- Nonnegativity of `remainingServiceCcdf`. -/
theorem remainingServiceCcdf_nonneg (lam : ℝ → ℝ≥0) (G : Measure ℝ≥0) (τ x : ℝ) :
    0 ≤ remainingServiceCcdf lam G τ x := by
  have hnu : 0 ≤ remainingIntensity lam G τ :=
    setIntegral_nonneg measurableSet_Iic fun u _ =>
      mul_nonneg (lam u).coe_nonneg (serviceCcdf_nonneg G _)
  have hnum : 0 ≤ ∫ u in Iic τ, (lam u : ℝ) * serviceCcdf G (τ + x - u) :=
    setIntegral_nonneg measurableSet_Iic fun u _ =>
      mul_nonneg (lam u).coe_nonneg (serviceCcdf_nonneg G _)
  exact mul_nonneg (inv_nonneg.mpr hnu) hnum

/-- Upper bound $G_\tau^c(x) \le 1$ for $x \ge 0$ when $\nu_\tau > 0$. -/
theorem remainingServiceCcdf_le_one (lam : ℝ → ℝ≥0) (hlam : Measurable lam)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    (τ : ℝ) (hnu : 0 < remainingIntensity lam G τ)
    (hint : IntegrableOn (fun u : ℝ => (lam u : ℝ) * serviceCcdf G (τ - u)) (Iic τ))
    {x : ℝ} (hx : 0 ≤ x) :
    remainingServiceCcdf lam G τ x ≤ 1 := by
  rw [remainingServiceCcdf_def, inv_mul_le_iff₀ hnu, mul_one]
  refine setIntegral_mono_on ?_ hint measurableSet_Iic fun u _ => ?_
  · refine hint.mono' ?_ (ae_of_all _ fun u => ?_)
    · exact ((measurable_coe_nnreal_real.comp hlam).mul
        ((measurable_serviceCcdf G).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (lam u).coe_nonneg (serviceCcdf_nonneg G _))]
      exact mul_le_mul_of_nonneg_left
        (antitone_serviceCcdf G (by linarith)) (lam u).coe_nonneg
  · exact mul_le_mul_of_nonneg_left
      (antitone_serviceCcdf G (by linarith)) (lam u).coe_nonneg

/-- Monotonicity: $x \mapsto G_\tau^c(x)$ is antitone on $\mathbb{R}$. -/
theorem antitone_remainingServiceCcdf (lam : ℝ → ℝ≥0) (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    (τ : ℝ)
    (hint : ∀ x : ℝ, IntegrableOn (fun u : ℝ => (lam u : ℝ) * serviceCcdf G (τ + x - u)) (Iic τ)) :
    Antitone (remainingServiceCcdf lam G τ) := by
  intro a b hab
  have hnu : 0 ≤ remainingIntensity lam G τ :=
    setIntegral_nonneg measurableSet_Iic fun u _ =>
      mul_nonneg (lam u).coe_nonneg (serviceCcdf_nonneg G _)
  rw [remainingServiceCcdf_def, remainingServiceCcdf_def]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hnu)
  refine setIntegral_mono_on (hint b) (hint a) measurableSet_Iic fun u _ => ?_
  exact mul_le_mul_of_nonneg_left (antitone_serviceCcdf G (by linarith)) (lam u).coe_nonneg

/-- Change-of-variables identity
$G_\tau^c(x) = \frac{1}{\nu_\tau} \int_0^\infty \lambda(\tau - u) G^c(x + u)\,du$
(`main.tex`, Eq. 5 `\label{ccdfremain}`). -/
theorem remainingServiceCcdf_eq_integral_Ioi (lam : ℝ → ℝ≥0) (G : Measure ℝ≥0) (τ x : ℝ) :
    remainingServiceCcdf lam G τ x =
      (remainingIntensity lam G τ)⁻¹ *
        ∫ u in Ioi (0 : ℝ), (lam (τ - u) : ℝ) * serviceCcdf G (x + u) := by
  have hshift := (measurePreserving_sub_left τ).setIntegral_preimage_emb
    (measurableEmbedding_sub_left τ)
    (fun s : ℝ => (lam s : ℝ) * serviceCcdf G (τ + x - s)) (Iic τ)
  have hpre : (fun u : ℝ => τ - u) ⁻¹' Iic τ = Ici 0 := by
    ext u; simp
  rw [hpre] at hshift
  rw [remainingServiceCcdf_def, ← hshift, integral_Ici_eq_integral_Ioi]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  ring_nf

/-- For constant arrival rate $\lambda(t) = \lambda_0 > 0$, finite mean service time
$\mathbb{E}[S] \in (0, \infty)$, and $x \ge 0$, the conditional remaining service-time CCDF
coincides with the stationary excess CCDF: $G_\tau^c(x) = G_e^c(x)$. -/
theorem remainingServiceCcdf_const (lam0 : ℝ≥0) (hlam0 : 0 < lam0) (G : Measure ℝ≥0)
    [IsProbabilityMeasure G] (hint : Integrable (fun u : ℝ≥0 => (u : ℝ)) G)
    (hmean : 0 < serviceMean G) (τ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    remainingServiceCcdf (fun _ => lam0) G τ x = excessCcdf G x := by
  have hnu : remainingIntensity (fun _ => lam0) G τ = (lam0 : ℝ) * serviceMean G := by
    rw [remainingIntensity_eq_meanOccupancy]
    exact meanOccupancy_const lam0 G hint hmean τ
  have hshift := (measurePreserving_sub_left (τ + x)).setIntegral_preimage_emb
    (measurableEmbedding_sub_left (τ + x))
    (fun y : ℝ => serviceCcdf G (τ + x - y)) (Iic τ)
  have hpre : (fun u : ℝ => τ + x - u) ⁻¹' Iic τ = Ici x := by
    ext u; simp
  rw [hpre] at hshift
  have hshift' : ∫ y in Ici x, serviceCcdf G y = ∫ u in Iic τ, serviceCcdf G (τ + x - u) := by
    simpa [sub_sub_cancel] using hshift
  have hint_eq : (∫ u in Iic τ, (lam0 : ℝ) * serviceCcdf G (τ + x - u)) =
      (lam0 : ℝ) * serviceMean G * excessCcdf G x := by
    rw [integral_const_mul, ← hshift', integral_Ici_eq_integral_Ioi,
      excessCcdf_eq_integral_Ioi G hx]
    field_simp [hmean.ne']
  rw [remainingServiceCcdf_def, hnu, hint_eq]
  have hlam_ne : ((lam0 : ℝ)) ≠ 0 := NNReal.coe_ne_zero.mpr hlam0.ne'
  field_simp [hlam_ne, hmean.ne']

/-- Strict positivity of the stationary excess CDF $G_e(\tau) > 0$ for $\tau > 0$ whenever
$\mathbb{E}[S] > 0$. -/
theorem excessCdf_pos (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    (hmean : 0 < serviceMean G) {τ : ℝ} (hτ : 0 < τ) :
    0 < excessCdf G τ := by
  have hIoi_ne : G (Ioi (0 : ℝ≥0)) ≠ 0 := by
    intro h0
    have hae : ∀ᵐ u : ℝ≥0 ∂G, (u : ℝ) = 0 := by
      have hnull : ∀ᵐ u ∂G, u ∉ Ioi (0 : ℝ≥0) := by
        rw [ae_iff]
        have hset : {a : ℝ≥0 | ¬a ∉ Ioi (0 : ℝ≥0)} = Ioi (0 : ℝ≥0) := by
          ext a
          simp
        rw [hset]
        exact h0
      filter_upwards [hnull] with u hu
      have hu0 : u = 0 := le_antisymm (not_lt.mp hu) bot_le
      simp [hu0]
    have hmean0 : serviceMean G = 0 := by
      rw [serviceMean_def, integral_eq_zero_of_ae hae]
    linarith
  have hUnion : Ioi (0 : ℝ≥0) = ⋃ n : ℕ, Ioi (1 / ((n : ℝ≥0) + 1)) := by
    ext u
    simp only [mem_Ioi, mem_iUnion]
    constructor
    · intro hu
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (NNReal.coe_pos.mpr hu)
      refine ⟨n, ?_⟩
      exact_mod_cast hn
    · rintro ⟨n, hn⟩
      exact lt_trans (by positivity) hn
  have hex : ∃ n : ℕ, G (Ioi (1 / ((n : ℝ≥0) + 1))) ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hIoi_ne (by rw [hUnion, measure_iUnion_null hnone])
  obtain ⟨n, hn⟩ := hex
  let a : ℝ≥0 := 1 / ((n : ℝ≥0) + 1)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  let m : ℝ := G.real (Ioi a)
  have hm_pos : 0 < m := ENNReal.toReal_pos hn (measure_ne_top G _)
  let c : ℝ := min τ (a : ℝ)
  have hc_pos : 0 < c := lt_min hτ ha_pos
  have hc_le_τ : c ≤ τ := min_le_left _ _
  have hc_le_a : c ≤ (a : ℝ) := min_le_right _ _
  have hm_le : ∀ u ∈ Ioc 0 c, m ≤ serviceCcdf G u := by
    intro u hu
    rw [serviceCcdf_of_nonneg G hu.1.le]
    refine measureReal_mono ?_ (measure_ne_top G _)
    intro v hv
    have huv : u.toNNReal ≤ a := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal u hu.1.le]
      exact hu.2.trans hc_le_a
    exact huv.trans_lt hv
  have hint_const : IntegrableOn (fun _ : ℝ => m) (Ioc 0 c) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hint_ccdf_τ : IntegrableOn (serviceCcdf G) (Ioc 0 τ) :=
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
      (measurable_serviceCcdf G).aestronglyMeasurable
      (ae_of_all _ fun w => by
        rw [Real.norm_of_nonneg (serviceCcdf_nonneg G w)]
        exact serviceCcdf_le_one G w)
  have hint_ccdf_c : IntegrableOn (serviceCcdf G) (Ioc 0 c) :=
    hint_ccdf_τ.mono_set (Ioc_subset_Ioc_right hc_le_τ)
  have h1 : c * m ≤ ∫ u in Ioc 0 c, serviceCcdf G u := by
    have hconst : ∫ _ in Ioc 0 c, m = c * m := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc, sub_zero, max_eq_left hc_pos.le]
    rw [← hconst]
    exact setIntegral_mono_on hint_const hint_ccdf_c measurableSet_Ioc hm_le
  have h2 : ∫ u in Ioc 0 c, serviceCcdf G u ≤ ∫ u in Ioc 0 τ, serviceCcdf G u :=
    setIntegral_mono_set hint_ccdf_τ (ae_of_all _ fun u => serviceCcdf_nonneg G u)
      (Filter.Eventually.of_forall fun _ h => Ioc_subset_Ioc_right hc_le_τ h)
  rw [excessCdf_eq_integral G τ]
  exact mul_pos (inv_pos.mpr hmean) (lt_of_lt_of_le (mul_pos hc_pos hm_pos) (h1.trans h2))

/-- Step-arrival excess ratio formula $G_\tau^c(x) = \frac{G_e(\tau + x) - G_e(x)}{G_e(\tau)}$
for $\lambda(t) = \lambda \mathbf{1}_{t \ge 0}$ and $\tau > 0, x \ge 0$ (Section 3.2, Eq. 7). -/
theorem remainingServiceCcdf_step (lam0 : ℝ≥0) (hlam0 : 0 < lam0)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    (hint : Integrable (fun u : ℝ≥0 => (u : ℝ)) G) (hmean : 0 < serviceMean G)
    {τ x : ℝ} (hτ : 0 < τ) (hx : 0 ≤ x) :
    remainingServiceCcdf (fun u => if 0 ≤ u then lam0 else 0) G τ x =
      (excessCdf G (τ + x) - excessCdf G x) / excessCdf G τ := by
  have hnu_step : remainingIntensity (fun u => if 0 ≤ u then lam0 else 0) G τ =
      (lam0 : ℝ) * excessCdf G τ * serviceMean G :=
    meanOccupancy_step lam0 G hint hmean τ
  have hnum :
      (∫ u in Iic τ, ((if 0 ≤ u then lam0 else 0 : ℝ≥0) : ℝ) * serviceCcdf G (τ + x - u)) =
        (lam0 : ℝ) * serviceMean G * (excessCdf G (τ + x) - excessCdf G x) := by
    have h1 : (∫ u in Iic τ, ((if 0 ≤ u then lam0 else 0 : ℝ≥0) : ℝ) * serviceCcdf G (τ + x - u)) =
        (lam0 : ℝ) * ∫ u in Ioc 0 τ, serviceCcdf G (τ + x - u) := by
      have hind : (Iic τ).indicator
          (fun u : ℝ => ((if 0 ≤ u then lam0 else 0 : ℝ≥0) : ℝ) * serviceCcdf G (τ + x - u)) =
          (Icc 0 τ).indicator (fun u : ℝ => (lam0 : ℝ) * serviceCcdf G (τ + x - u)) := by
        ext u
        by_cases hu0 : 0 ≤ u <;> by_cases hut : u ≤ τ <;> simp [hu0, hut]
      rw [← integral_indicator measurableSet_Iic, hind, integral_indicator measurableSet_Icc,
        integral_Icc_eq_integral_Ioc, integral_const_mul]
    rw [h1]
    have hshift : ∫ u in Ioc 0 τ, serviceCcdf G (τ + x - u) =
        ∫ w in Ioc x (τ + x), serviceCcdf G w := by
      have hs := (measurePreserving_sub_left (τ + x)).setIntegral_preimage_emb
        (measurableEmbedding_sub_left (τ + x)) (serviceCcdf G) (Ico x (τ + x))
      have hpre : (fun u : ℝ => τ + x - u) ⁻¹' Ico x (τ + x) = Ioc 0 τ := by
        ext u
        simp only [mem_preimage, mem_Ico, mem_Ioc]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
        · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
      rw [hpre] at hs
      rw [hs, integral_Ico_eq_integral_Ioc]
    rw [hshift]
    have hsplit : ∫ w in Ioc 0 (τ + x), serviceCcdf G w =
        (∫ w in Ioc 0 x, serviceCcdf G w) + ∫ w in Ioc x (τ + x), serviceCcdf G w := by
      have hunion : Ioc 0 (τ + x) = Ioc 0 x ∪ Ioc x (τ + x) :=
        (Ioc_union_Ioc_eq_Ioc hx (by linarith)).symm
      have hdisj : Disjoint (Ioc 0 x) (Ioc x (τ + x)) := by
        rw [Set.disjoint_left]
        intro w hw1 hw2
        exact not_lt.mpr hw1.2 hw2.1
      rw [hunion, setIntegral_union hdisj measurableSet_Ioc]
      · exact IntegrableOn.mono_set
          ((integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
            (measurable_serviceCcdf G).aestronglyMeasurable
            (ae_of_all _ fun w => by
              rw [Real.norm_of_nonneg (serviceCcdf_nonneg G w)]
              exact serviceCcdf_le_one G w))
          (Ioc_subset_Ioc_right (le_add_of_nonneg_left (le_of_lt hτ)))
      · exact IntegrableOn.mono_set
          ((integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
            (measurable_serviceCcdf G).aestronglyMeasurable
            (ae_of_all _ fun w => by
              rw [Real.norm_of_nonneg (serviceCcdf_nonneg G w)]
              exact serviceCcdf_le_one G w))
          (Ioc_subset_Ioc_left hx)
    have hsub : ∫ w in Ioc x (τ + x), serviceCcdf G w =
        (∫ w in Ioc 0 (τ + x), serviceCcdf G w) - ∫ w in Ioc 0 x, serviceCcdf G w := by
      linarith
    rw [hsub, excessCdf_eq_integral G (τ + x), excessCdf_eq_integral G x]
    field_simp [hmean.ne']
  rw [remainingServiceCcdf_def, hnu_step, hnum]
  have hlam_ne : ((lam0 : ℝ)) ≠ 0 := NNReal.coe_ne_zero.mpr hlam0.ne'
  have hGe : excessCdf G τ ≠ 0 := (excessCdf_pos G hmean hτ).ne'
  field_simp [hlam_ne, hmean.ne', hGe]

/-- Exact Poisson-Binomial conditioning identity (Goldberg--Whitt 2008 Theorem 2.1): for
independent $X \sim \mathrm{Po}(r_1)$ and
$Y \sim \mathrm{Po}(r_2)$ with $r = r_1 + r_2 > 0$ and $p = r_1 / r$,
$\mathbb{P}[X = k, X + Y = n] =
\mathbb{P}[\mathrm{Po}(r) = n]\,\mathbb{P}[\mathrm{Bi}(n, p) = k]$. -/
theorem poisson_cond_add_eq_binomial {r₁ r₂ : ℝ≥0} (hr : 0 < r₁ + r₂)
    (p : I) (hp : (p : ℝ) = (r₁ : ℝ) / ((r₁ : ℝ) + (r₂ : ℝ)))
    {n k : ℕ} (hkn : k ≤ n) :
    (poissonMeasure r₁).real {k} * (poissonMeasure r₂).real {n - k} =
      (poissonMeasure (r₁ + r₂)).real {n} * (binomial n p).real {k} := by
  rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton,
    poissonMeasure_real_singleton, binomial_real_singleton]
  have hr_pos : (0 : ℝ) < (r₁ : ℝ) + (r₂ : ℝ) := by exact_mod_cast hr
  have h1p : 1 - (p : ℝ) = (r₂ : ℝ) / ((r₁ : ℝ) + (r₂ : ℝ)) := by
    rw [hp]
    field_simp [hr_pos.ne']
    ring
  rw [h1p, hp, Nat.choose_eq_factorial_div_factorial hkn]
  have hfact_mul : ((n.factorial / (k.factorial * (n - k).factorial) : ℕ) : ℝ) *
      ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) = (n.factorial : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.factorial_mul_factorial_dvd_factorial hkn)
  have hexp : Real.exp (-(r₁ : ℝ)) * Real.exp (-(r₂ : ℝ)) =
      Real.exp (-((r₁ + r₂ : ℝ≥0) : ℝ)) := by
    rw [← Real.exp_add]
    push_cast
    ring_nf
  have hpow : ((r₁ : ℝ) / ((r₁ : ℝ) + (r₂ : ℝ))) ^ k *
      ((r₂ : ℝ) / ((r₁ : ℝ) + (r₂ : ℝ))) ^ (n - k) *
      (((r₁ + r₂ : ℝ≥0) : ℝ) ^ n) = (r₁ : ℝ) ^ k * (r₂ : ℝ) ^ (n - k) := by
    rw [div_pow, div_pow]
    push_cast
    have hsplit_pow : ((r₁ : ℝ) + (r₂ : ℝ)) ^ n =
        ((r₁ : ℝ) + (r₂ : ℝ)) ^ k * ((r₁ : ℝ) + (r₂ : ℝ)) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkn]
    rw [hsplit_pow]
    field_simp [hr_pos.ne']
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk_ne : ((n - k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hch_ne : ((n.factorial / (k.factorial * (n - k).factorial) : ℕ) : ℝ) ≠ 0 := by
    rw [← Nat.choose_eq_factorial_div_factorial hkn]
    exact Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
  calc
    Real.exp (-(r₁ : ℝ)) * (r₁ : ℝ) ^ k / (k.factorial : ℝ) *
        (Real.exp (-(r₂ : ℝ)) * (r₂ : ℝ) ^ (n - k) / ((n - k).factorial : ℝ))
      = (Real.exp (-(r₁ : ℝ)) * Real.exp (-(r₂ : ℝ))) *
          ((r₁ : ℝ) ^ k * (r₂ : ℝ) ^ (n - k)) /
          ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by ring
    _ = Real.exp (-((r₁ + r₂ : ℝ≥0) : ℝ)) *
          (((r₁ : ℝ) / ((r₁ : ℝ) + (r₂ : ℝ))) ^ k *
            ((r₂ : ℝ) / ((r₁ : ℝ) + (r₂ : ℝ))) ^ (n - k) *
            (((r₁ + r₂ : ℝ≥0) : ℝ) ^ n)) /
          ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by rw [hexp, hpow]
    _ = Real.exp (-((r₁ + r₂ : ℝ≥0) : ℝ)) * (((r₁ + r₂ : ℝ≥0) : ℝ) ^ n) / (n.factorial : ℝ) *
          (((n.factorial / (k.factorial * (n - k).factorial) : ℕ) : ℝ) *
            ((r₁ : ℝ) / ((r₁ : ℝ) + (r₂ : ℝ))) ^ k *
            ((r₂ : ℝ) / ((r₁ : ℝ) + (r₂ : ℝ))) ^ (n - k)) := by
          rw [← hfact_mul]
          field_simp [hk_ne, hnk_ne, hn_ne, hch_ne]

/-- Expected future-arrival occupancy $\check{m}(\tau + \delta) =
\mathbb{E}[\check{\lambda}(\tau + \delta - S_e)]\,\mathbb{E}[S]$ (Eq. 9, first equality). -/
theorem futureMeanOccupancy_eq_integral_excess (lam : ℝ → ℝ≥0)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G] (hmean : 0 < serviceMean G) (τ δ : ℝ) :
    futureMeanOccupancy lam G τ δ =
      (∫ s : ℝ, (futureCut τ lam (τ + δ - s) : ℝ) ∂G.equilibriumExcessLaw) * serviceMean G :=
  meanOccupancy_eq_integral_excess (futureCut τ lam) G hmean (τ + δ)

/-- Integral formula $\check{m}(\tau + \delta) =
\int_0^\delta \lambda(\tau + \delta - u) G^c(u)\,du$ (`\label{poisonweberintegral}`, Eq. 9). -/
theorem futureMeanOccupancy_eq_integral_Ioc (lam : ℝ → ℝ≥0) (G : Measure ℝ≥0) (τ δ : ℝ) :
    futureMeanOccupancy lam G τ δ =
      ∫ u in Ioc 0 δ, (lam (τ + δ - u) : ℝ) * serviceCcdf G u := by
  rw [futureMeanOccupancy_def, meanOccupancy_def]
  have hshift := (measurePreserving_sub_left (τ + δ)).setIntegral_preimage_emb
    (measurableEmbedding_sub_left (τ + δ))
    (fun s : ℝ => (futureCut τ lam s : ℝ) * serviceCcdf G (τ + δ - s)) (Iic (τ + δ))
  have hpre : (fun u : ℝ => τ + δ - u) ⁻¹' Iic (τ + δ) = Ici 0 := by
    ext u; simp
  rw [hpre] at hshift
  rw [← hshift, integral_Ici_eq_integral_Ioi]
  have hind : (Ioi (0 : ℝ)).indicator
      (fun u : ℝ => (futureCut τ lam (τ + δ - u) : ℝ) * serviceCcdf G (τ + δ - (τ + δ - u))) =
      (Ioc 0 δ).indicator (fun u : ℝ => (lam (τ + δ - u) : ℝ) * serviceCcdf G u) := by
    ext u
    by_cases hu0 : 0 < u
    · by_cases hud : u ≤ δ
      · have hcut : τ ≤ τ + δ - u := by linarith
        simp [hu0, hud, hcut]
      · have hcut : τ + δ - u < τ := by linarith
        simp [hu0, hud, hcut]
    · simp [hu0]
  rw [← integral_indicator measurableSet_Ioi, hind, integral_indicator measurableSet_Ioc]

/-- Weber--Weiss (2005) Theorem 6: at time $\tau + \delta$ ($\delta \ge 0$),
the queue occupancy decomposes almost surely as $Q(\tau + \delta) = N_{(3)} + N_{(5)}$ where
$N_{(3)}$ and $N_{(5)}$ are independent, $N_{(5)} \sim \mathrm{Po}(\Lambda(\mathrm{region5}))$,
and $Q(\tau) =_{\mathrm{a.s.}} N_{(2)} + N_{(3)}$ is independent of $N_{(5)}$. -/
theorem weber_weiss_conditional_decomp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ × ℝ≥0)} {lam : ℝ → ℝ≥0} {G : Measure ℝ≥0}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (arrivalServiceIntensity lam G))
    {τ δ : ℝ} (hδ : 0 ≤ δ)
    (hfin2 : arrivalServiceIntensity lam G (region2 τ δ) < ∞)
    (hfin3 : arrivalServiceIntensity lam G (region3 τ δ) < ∞)
    (hfin5 : arrivalServiceIntensity lam G (region5 τ δ) < ∞) :
    (∀ᵐ ω ∂P,
      queueCount N (τ + δ) ω =
        ⌊(N ω (region3 τ δ)).toNNReal⌋₊ + ⌊(N ω (region5 τ δ)).toNNReal⌋₊) ∧
    (∀ᵐ ω ∂P,
      queueCount N τ ω =
        ⌊(N ω (region2 τ δ)).toNNReal⌋₊ + ⌊(N ω (region3 τ δ)).toNNReal⌋₊) ∧
    HasLaw (fun ω => ⌊(N ω (region3 τ δ)).toNNReal⌋₊)
      (poissonMeasure (arrivalServiceIntensity lam G (region3 τ δ)).toNNReal) P ∧
    HasLaw (fun ω => ⌊(N ω (region5 τ δ)).toNNReal⌋₊)
      (poissonMeasure (arrivalServiceIntensity lam G (region5 τ δ)).toNNReal) P ∧
    IndepFun (fun ω => ⌊(N ω (region3 τ δ)).toNNReal⌋₊)
      (fun ω => ⌊(N ω (region5 τ δ)).toNNReal⌋₊) P ∧
    IndepFun (fun ω => ⌊(N ω (region2 τ δ)).toNNReal⌋₊)
      (fun ω => ⌊(N ω (region3 τ δ)).toNNReal⌋₊) P := by
  have h23 : Disjoint (region2 τ δ) (region3 τ δ) := disjoint_region2_region3 τ δ
  have h35 : Disjoint (region3 τ δ) (region5 τ δ) := disjoint_region3_region5 τ δ
  have hfl : Measurable (fun x : ℝ≥0∞ => ⌊x.toNNReal⌋₊) := by fun_prop
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hN.ae_exists_eq_natCast (measurableSet_region3 τ δ) hfin3,
      hN.ae_exists_eq_natCast (measurableSet_region5 τ δ) hfin5] with ω ⟨k, hk⟩ ⟨m, hm⟩
    rw [queueCount_apply, busyRegion_add_eq_union_region3_region5 hδ,
      measure_union h35 (measurableSet_region5 τ δ), hk, hm,
      ← Nat.cast_add, ENNReal.toNNReal_natCast, Nat.floor_natCast,
      ENNReal.toNNReal_natCast, Nat.floor_natCast,
      ENNReal.toNNReal_natCast, Nat.floor_natCast]
  · filter_upwards [hN.ae_exists_eq_natCast (measurableSet_region2 τ δ) hfin2,
      hN.ae_exists_eq_natCast (measurableSet_region3 τ δ) hfin3] with ω ⟨k, hk⟩ ⟨m, hm⟩
    rw [queueCount_apply, busyRegion_eq_union_region2_region3 hδ,
      measure_union h23 (measurableSet_region3 τ δ), hk, hm,
      ← Nat.cast_add, ENNReal.toNNReal_natCast, Nat.floor_natCast,
      ENNReal.toNNReal_natCast, Nat.floor_natCast,
      ENNReal.toNNReal_natCast, Nat.floor_natCast]
  · exact hN.hasLaw_natFloor (measurableSet_region3 τ δ) hfin3
  · exact hN.hasLaw_natFloor (measurableSet_region5 τ δ) hfin5
  · have hind := hN.iIndepFun (A := ![region3 τ δ, region5 τ δ])
      (fun i => by
        fin_cases i
        · exact measurableSet_region3 τ δ
        · exact measurableSet_region5 τ δ)
      (fun i => by fin_cases i <;> [exact hfin3; exact hfin5])
      (fun i j hij => by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact h35
        · exact h35.symm
        · exact absurd rfl hij)
    exact (hind.indepFun (i := 0) (j := 1) (by decide)).comp hfl hfl
  · have hind := hN.iIndepFun (A := ![region2 τ δ, region3 τ δ])
      (fun i => by
        fin_cases i
        · exact measurableSet_region2 τ δ
        · exact measurableSet_region3 τ δ)
      (fun i => by fin_cases i <;> [exact hfin2; exact hfin3])
      (fun i j hij => by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact h23
        · exact h23.symm
        · exact absurd rfl hij)
    exact (hind.indepFun (i := 0) (j := 1) (by decide)).comp hfl hfl

private theorem lintegral_finset_sum_measure {α : Type*} [MeasurableSpace α]
    {ι : Type*} (s : Finset ι) (μ : ι → Measure α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫⁻ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, lintegral_add_measure, ih, Finset.sum_insert ha]

/-- Proposition 3.5, Eq. 10, PMF formula: for independent
$B \sim \mathrm{Bi}(n, p)$ and $Y \sim \mathrm{Po}(\mu)$,
$\mathbb{P}[B + Y = y] = \sum_{k = 0}^{\min(n, y)} \mathbb{P}[\mathrm{Bi}(n, p) = k]\,
\mathbb{P}[\mathrm{Po}(\mu) = y - k]$. -/
theorem binomial_add_poisson_pmf (n y : ℕ) (p : I) (μ : ℝ≥0) :
    ((binomial n p) ∗ (poissonMeasure μ)).real {y} =
      ∑ k ∈ Finset.Iic (min n y),
        (binomial n p).real {k} * (poissonMeasure μ).real {y - k} := by
  rw [measureReal_def, Measure.conv,
    Measure.map_apply measurable_add (measurableSet_singleton y),
    Measure.prod_apply (measurable_add (measurableSet_singleton y))]
  conv_lhs => rw [binomial_eq_sum_dirac, lintegral_finset_sum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top _ _))]
  have hterm : ∀ k ∈ Finset.Iic n,
      (ENNReal.ofReal ((n.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k)) *
        poissonMeasure μ (Prod.mk k ⁻¹' ((fun z : ℕ × ℕ => z.1 + z.2) ⁻¹' {y}))).toReal =
      if k ≤ y then (binomial n p).real {k} * (poissonMeasure μ).real {y - k} else 0 := by
    intro k _
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal binomial_nonneg,
      ← binomial_real_singleton, ← measureReal_def]
    by_cases hky : k ≤ y
    · have hpre : Prod.mk k ⁻¹' ((fun z : ℕ × ℕ => z.1 + z.2) ⁻¹' {y}) = {y - k} := by
        ext z
        simp only [mem_preimage, mem_singleton_iff]
        omega
      simp [hky, hpre]
    · have hpre : Prod.mk k ⁻¹' ((fun z : ℕ × ℕ => z.1 + z.2) ⁻¹' {y}) = ∅ := by
        ext z
        simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        omega
      simp [hky, hpre]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_Iic, le_min_iff]

/-- Proposition 3.5, conditional mean: for independent
$B \sim \mathrm{Bi}(n, p)$ and $Y \sim \mathrm{Po}(\mu)$,
$\mathbb{E}[B + Y] = n p + \mu$. -/
theorem binomial_add_poisson_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B Y : Ω → ℕ} {n : ℕ} {p : I} {μ : ℝ≥0}
    (hB : HasLaw B (binomial n p) P) (hY : HasLaw Y (poissonMeasure μ) P) :
    ∫ ω, ((B ω + Y ω : ℕ) : ℝ) ∂P = (n : ℝ) * (p : ℝ) + (μ : ℝ) := by
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_top
  have hBR : HasLaw (fun ω => (B ω : ℝ)) (Bin(ℝ, n, p)) P :=
    (hasLaw_map (P := binomial n p) hcast.aemeasurable).comp hB
  have hYR : HasLaw (fun ω => (Y ω : ℝ)) (Po(ℝ, μ)) P :=
    (hasLaw_map (P := poissonMeasure μ) hcast.aemeasurable).comp hY
  have hintB : Integrable (fun ω => (B ω : ℝ)) P :=
    hBR.integrable (integrable_map_cast_binomial id)
  have hintY : Integrable (fun ω => (Y ω : ℝ)) P :=
    hYR.integrable ((TauCeti.Probability.memLp_id_map_cast_poissonMeasure μ 1).integrable le_rfl)
  simp_rw [Nat.cast_add]
  rw [integral_add hintB hintY]
  have hEB : ∫ ω, (B ω : ℝ) ∂P = (n : ℝ) * (p : ℝ) := by
    simpa [mul_comm] using integral_of_hasLaw_binomial hBR
  have hEY : ∫ ω, (Y ω : ℝ) ∂P = (μ : ℝ) := by
    simpa using TauCeti.Probability.integral_of_hasLaw_map_cast_poissonMeasure hYR
  rw [hEB, hEY]

/-- Proposition 3.5, conditional variance: for independent
$B \sim \mathrm{Bi}(n, p)$ and $Y \sim \mathrm{Po}(\mu)$,
$\mathrm{Var}(B + Y) = n p (1 - p) + \mu$. -/
theorem binomial_add_poisson_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B Y : Ω → ℕ} {n : ℕ} {p : I} {μ : ℝ≥0}
    (hBY : IndepFun B Y P) (hB : HasLaw B (binomial n p) P) (hY : HasLaw Y (poissonMeasure μ) P) :
    variance (fun ω => ((B ω + Y ω : ℕ) : ℝ)) P =
      (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) + (μ : ℝ) := by
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_top
  have hBR : HasLaw (fun ω => (B ω : ℝ)) (Bin(ℝ, n, p)) P :=
    (hasLaw_map (P := binomial n p) hcast.aemeasurable).comp hB
  have hYR : HasLaw (fun ω => (Y ω : ℝ)) (Po(ℝ, μ)) P :=
    (hasLaw_map (P := poissonMeasure μ) hcast.aemeasurable).comp hY
  have hmemB : MemLp (fun ω => (B ω : ℝ)) 2 P :=
    (memLp_top_of_bound hBR.aemeasurable.aestronglyMeasurable n
      (by
        filter_upwards [ae_le_of_hasLaw_binomial hB] with ω hω
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact Nat.cast_le.mpr hω)).mono_exponent (by norm_num)
  have hmemY : MemLp (fun ω => (Y ω : ℝ)) 2 P :=
    hYR.memLp (TauCeti.Probability.memLp_id_map_cast_poissonMeasure μ 2)
  have hadd : (fun ω => ((B ω + Y ω : ℕ) : ℝ)) =
      (fun ω => (B ω : ℝ)) + (fun ω => (Y ω : ℝ)) := funext fun ω => Nat.cast_add _ _
  rw [hadd, (hBY.comp hcast hcast).variance_add hmemB hmemY,
    TauCeti.Probability.variance_of_hasLaw_binomial hBR,
    TauCeti.Probability.variance_of_hasLaw_map_cast_poissonMeasure hYR]
  ring

/-- Poisson thinning identity: if $\tilde{Q}(\tau) \sim \mathrm{Po}(r)$ and conditional on
$\tilde{Q}(\tau) = n$ the surviving initial cohort has law $\mathrm{Bi}(n, p)$, then the marginal
law of the surviving cohort is $\mathrm{Po}(r p)$. -/
theorem hasSum_poisson_binomial_thinning (r : ℝ≥0) (p : I) (y : ℕ) :
    HasSum (fun n : ℕ => (poissonMeasure r).real {n} * (binomial n p).real {y})
      ((poissonMeasure (r * ⟨(p : ℝ), (mem_Icc.mp p.2).1⟩)).real {y}) := by
  have hp0 : 0 ≤ (p : ℝ) := (mem_Icc.mp p.2).1
  have hp1 : (p : ℝ) ≤ 1 := (mem_Icc.mp p.2).2
  set pnn : ℝ≥0 := ⟨(p : ℝ), hp0⟩
  set qnn : ℝ≥0 := ⟨1 - (p : ℝ), sub_nonneg.mpr hp1⟩
  have hpq : (pnn : ℝ) + (qnn : ℝ) = 1 := by
    change (p : ℝ) + (1 - (p : ℝ)) = 1
    ring
  have hzero : ∑ i ∈ Finset.range y, (poissonMeasure r).real {i} * (binomial i p).real {y} = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi)]
    simp
  rw [← add_zero ((poissonMeasure (r * pnn)).real {y}), ← hzero, ← hasSum_nat_add_iff y]
  have hterm : (fun m : ℕ => (poissonMeasure r).real {m + y} * (binomial (m + y) p).real {y}) =
      (fun m : ℕ =>
        ((poissonMeasure (r * pnn)).real {y}) *
          (Real.exp (-(r * qnn : ℝ≥0)) * ((r * qnn : ℝ≥0) : ℝ) ^ m / (m.factorial : ℝ))) := by
    ext m
    rw [Nat.add_comm m y, poissonMeasure_real_singleton, binomial_real_singleton,
      poissonMeasure_real_singleton, Nat.add_sub_cancel_left,
      Nat.choose_eq_factorial_div_factorial (Nat.le_add_right y m), Nat.add_sub_cancel_left]
    have hfact_mul :
        (((y + m).factorial / (y.factorial * m.factorial) : ℕ) : ℝ) *
          ((y.factorial : ℝ) * (m.factorial : ℝ)) = ((y + m).factorial : ℝ) := by
      have h1 := Nat.div_mul_cancel
        (Nat.factorial_mul_factorial_dvd_factorial (Nat.le_add_right y m))
      rw [Nat.add_sub_cancel_left] at h1
      exact_mod_cast h1
    have hy_ne : (y.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero y)
    have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hym_ne : ((y + m).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (y + m))
    have hch_ne : (((y + m).factorial / (y.factorial * m.factorial) : ℕ) : ℝ) ≠ 0 := by
      have h1 : (y + m).choose y = (y + m).factorial / (y.factorial * m.factorial) := by
        simpa [Nat.add_sub_cancel_left] using
          Nat.choose_eq_factorial_div_factorial (Nat.le_add_right y m)
      rw [← h1]
      exact Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right y m)).ne'
    have hexp : Real.exp (-(r : ℝ)) =
        Real.exp (-((r * pnn : ℝ≥0) : ℝ)) * Real.exp (-((r * qnn : ℝ≥0) : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      have h1 : -(r : ℝ) = -(r : ℝ) * ((pnn : ℝ) + (qnn : ℝ)) := by rw [hpq, mul_one]
      rw [h1]
      ring
    have hpnn : (pnn : ℝ) = (p : ℝ) := rfl
    have hqnn : (qnn : ℝ) = 1 - (p : ℝ) := rfl
    have hpow : (r : ℝ) ^ (y + m) * (p : ℝ) ^ y * (1 - (p : ℝ)) ^ m =
        (((r * pnn : ℝ≥0) : ℝ) ^ y) * (((r * qnn : ℝ≥0) : ℝ) ^ m) := by
      rw [pow_add]
      push_cast
      rw [hpnn, hqnn, mul_pow, mul_pow]
      ring
    calc
      Real.exp (-(r : ℝ)) * (r : ℝ) ^ (y + m) / ((y + m).factorial : ℝ) *
          ((((y + m).factorial / (y.factorial * m.factorial) : ℕ) : ℝ) *
            (p : ℝ) ^ y * (1 - (p : ℝ)) ^ m)
        = (Real.exp (-(r : ℝ)) * ((r : ℝ) ^ (y + m) * (p : ℝ) ^ y * (1 - (p : ℝ)) ^ m)) *
            (((y + m).factorial / (y.factorial * m.factorial) : ℕ) : ℝ) /
            ((y + m).factorial : ℝ) := by ring
      _ = (Real.exp (-((r * pnn : ℝ≥0) : ℝ)) * Real.exp (-((r * qnn : ℝ≥0) : ℝ)) *
            ((((r * pnn : ℝ≥0) : ℝ) ^ y) * (((r * qnn : ℝ≥0) : ℝ) ^ m))) *
            (((y + m).factorial / (y.factorial * m.factorial) : ℕ) : ℝ) /
            ((y + m).factorial : ℝ) := by rw [hexp, hpow]
      _ = (Real.exp (-((r * pnn : ℝ≥0) : ℝ)) * (((r * pnn : ℝ≥0) : ℝ) ^ y) / (y.factorial : ℝ)) *
            (Real.exp (-((r * qnn : ℝ≥0) : ℝ)) * (((r * qnn : ℝ≥0) : ℝ) ^ m) /
              (m.factorial : ℝ)) := by
          rw [← hfact_mul]
          field_simp [hy_ne, hm_ne, hym_ne, hch_ne]
  rw [hterm]
  simpa using (hasSum_one_poissonMeasure (r * qnn)).mul_left ((poissonMeasure (r * pnn)).real {y})

/-- High-load Poisson initial-state approximation (Section 3.2, Eq. 11
`\label{eq:approxhighloadpo}`): when $\tilde{Q}(\tau) \sim \mathrm{Po}(r)$ is thinned by retention
probability $p$ and added to an independent new-arrival count $\mathrm{Po}(\mu)$, the resulting
occupancy $\tilde{Q}(\tau + \delta)$ has law $\mathrm{Po}(r p + \mu)$. -/
theorem poisson_binomial_thinning_add_poisson (r μ : ℝ≥0) (p : I) :
    (poissonMeasure (r * ⟨(p : ℝ), (mem_Icc.mp p.2).1⟩)) ∗ (poissonMeasure μ) =
      poissonMeasure (r * ⟨(p : ℝ), (mem_Icc.mp p.2).1⟩ + μ) :=
  poissonMeasure_conv_poissonMeasure _ _

/-- Marginal law of the high-load Poisson-initial-state approximation (Section 3.2, Eq. 11
`\label{eq:approxhighloadpo}`): mixing $\mathrm{Bi}(n, p) * \mathrm{Po}(\mu)$ over
$n \sim \mathrm{Po}(r)$ yields the PMF of $\mathrm{Po}(r p + \mu)$ at every $y \in \mathbb{N}$. -/
theorem hasSum_poisson_binomial_add_poisson (r μ : ℝ≥0) (p : I) (y : ℕ) :
    HasSum (fun n : ℕ =>
        (poissonMeasure r).real {n} * ((binomial n p) ∗ (poissonMeasure μ)).real {y})
      ((poissonMeasure (r * ⟨(p : ℝ), (mem_Icc.mp p.2).1⟩ + μ)).real {y}) := by
  set pnn : ℝ≥0 := ⟨(p : ℝ), (mem_Icc.mp p.2).1⟩
  have hrewrite : ∀ n : ℕ,
      (poissonMeasure r).real {n} * ((binomial n p) ∗ (poissonMeasure μ)).real {y} =
        ∑ k ∈ Finset.Iic y,
          ((poissonMeasure r).real {n} * (binomial n p).real {k}) *
            (poissonMeasure μ).real {y - k} := by
    intro n
    rw [binomial_add_poisson_pmf]
    have hsum_ext :
        ∑ k ∈ Finset.Iic (min n y),
          (binomial n p).real {k} * (poissonMeasure μ).real {y - k} =
        ∑ k ∈ Finset.Iic y,
          (binomial n p).real {k} * (poissonMeasure μ).real {y - k} := by
      refine Finset.sum_subset (Finset.Iic_subset_Iic.mpr (min_le_right n y)) fun k hk hnot => ?_
      rw [Finset.mem_Iic] at hk hnot
      have hnk : n < k := by omega
      rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt hnk]
      simp
    rw [hsum_ext, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp_rw [hrewrite]
  have hterm : ∀ k ∈ Finset.Iic y,
      HasSum (fun n : ℕ =>
          ((poissonMeasure r).real {n} * (binomial n p).real {k}) *
            (poissonMeasure μ).real {y - k})
        ((poissonMeasure (r * pnn)).real {k} * (poissonMeasure μ).real {y - k}) :=
    fun k _ => (hasSum_poisson_binomial_thinning r p k).mul_right _
  have hsum := hasSum_sum hterm
  have hconv :
      (∑ k ∈ Finset.Iic y,
          (poissonMeasure (r * pnn)).real {k} * (poissonMeasure μ).real {y - k}) =
        (poissonMeasure (r * pnn + μ)).real {y} := by
    rw [poissonMeasure_real_singleton]
    have hexp : Real.exp (-((r * pnn + μ : ℝ≥0) : ℝ)) =
        Real.exp (-((r * pnn : ℝ≥0) : ℝ)) * Real.exp (-(μ : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    have hpow : (((r * pnn + μ : ℝ≥0) : ℝ)) ^ y =
        ∑ k ∈ Finset.Iic y,
          ((r * pnn : ℝ≥0) : ℝ) ^ k * (μ : ℝ) ^ (y - k) * (y.choose k : ℝ) := by
      push_cast
      rw [add_pow]
      refine Finset.sum_congr (by ext k; simp) fun _ _ => rfl
    have hterm_eq : ∀ k ∈ Finset.Iic y,
        (poissonMeasure (r * pnn)).real {k} * (poissonMeasure μ).real {y - k} =
          Real.exp (-((r * pnn + μ : ℝ≥0) : ℝ)) *
            (((r * pnn : ℝ≥0) : ℝ) ^ k * (μ : ℝ) ^ (y - k) * (y.choose k : ℝ)) /
            (y.factorial : ℝ) := by
      intro k hk
      have hky : k ≤ y := Finset.mem_Iic.mp hk
      rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton, hexp]
      have hfact_eq :
          (y.choose k : ℝ) * ((k.factorial : ℝ) * ((y - k).factorial : ℝ)) =
            (y.factorial : ℝ) := by
        exact_mod_cast by
          simpa [mul_assoc] using Nat.choose_mul_factorial_mul_factorial hky
      have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hyk_ne : ((y - k).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (y - k))
      have hch_ne : (y.choose k : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos hky).ne'
      rw [← hfact_eq]
      field_simp [hk_ne, hyk_ne, hch_ne]
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_div, ← Finset.mul_sum, ← hpow]
  rw [hconv] at hsum
  exact hsum

/-- Measurability of `region4 τ δ`. -/
theorem measurableSet_region4 (τ δ : ℝ) : MeasurableSet (region4 τ δ) :=
  (measurableSet_Ioi.preimage measurable_fst).inter
    ((measurableSet_Iic.preimage measurable_fst).inter
      (measurableSet_Iic.preimage
        (measurable_fst.add (measurable_coe_nnreal_real.comp measurable_snd))))

/-- Disjointness of `region2 τ δ` and `region4 τ δ`. -/
theorem disjoint_region2_region4 (τ δ : ℝ) :
    Disjoint (region2 τ δ) (region4 τ δ) := by
  rw [Set.disjoint_left]
  intro p hp2 hp4
  exact not_lt.mpr hp2.1 hp4.1

/-- Partition of `departureRegion (Ioc τ (τ + δ))` into `region2 τ δ` (departures from the
initial cohort) and `region4 τ δ` (departures from post-$\tau$ arrivals). -/
theorem departureRegion_Ioc_eq_union_region2_region4 (τ δ : ℝ) :
    departureRegion (Ioc τ (τ + δ)) = region2 τ δ ∪ region4 τ δ := by
  ext p
  simp only [mem_departureRegion, mem_region2, mem_region4, mem_Ioc, mem_union]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hu : p.1 ≤ τ
    · exact Or.inl ⟨hu, h1, h2⟩
    · exact Or.inr ⟨lt_of_not_ge hu, le_trans (le_add_of_nonneg_right p.2.coe_nonneg) h2, h2⟩
  · rintro (⟨_, h1, h2⟩ | ⟨hu, _, h2⟩)
    · exact ⟨h1, h2⟩
    · exact ⟨lt_of_lt_of_le hu (le_add_of_nonneg_right p.2.coe_nonneg), h2⟩

/-- Departure-process superposition for post-$\tau$ arrivals (Section 3.2, line 264): for a bounded
measurable arrival rate $\lambda$, the departure point process of post-$\tau$ arrivals is a
Poisson random measure with rate $\check{\lambda}^-(t) = \mathbb{E}[\check{\lambda}(t - S)]$. -/
theorem futureDepartureProcess_isPoissonRandomMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (ℝ × ℝ≥0)} {lam : ℝ → ℝ≥0} (hlam : Measurable lam)
    (hlam_bdd : ∃ C : ℝ, ∀ t, (lam t : ℝ) ≤ C)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G] (τ : ℝ)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N
      (arrivalServiceIntensity (futureCut τ lam) G)) :
    TauCeti.Probability.IsPoissonRandomMeasure P
      (fun ω => (N ω).map (fun p : ℝ × ℝ≥0 => p.1 + (p.2 : ℝ)))
      (volume.withDensity fun t : ℝ =>
        ENNReal.ofReal (departureRate (futureCut τ lam) G t)) := by
  refine departureProcess_isPoissonRandomMeasure (measurable_futureCut τ hlam) ?_ G hN
  obtain ⟨C, hC⟩ := hlam_bdd
  refine ⟨max C 0, fun t => ?_⟩
  by_cases ht : τ ≤ t
  · simp only [futureCut_of_ge _ ht]
    exact (hC t).trans (le_max_left C 0)
  · simp only [futureCut_of_lt _ (lt_of_not_ge ht), NNReal.coe_zero, le_max_iff, le_refl, or_true]

/-- Departure count decomposition on $(\tau, \tau + \delta]$ (Section 3.2, line 264): total
departures split almost surely into initial-cohort departures $N_{(2)}$ and independent
Poisson post-$\tau$ departures $N_{(4)}$. -/
theorem observed_departure_decomp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ × ℝ≥0)} {lam : ℝ → ℝ≥0} {G : Measure ℝ≥0}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (arrivalServiceIntensity lam G))
    (τ δ : ℝ)
    (hfin2 : arrivalServiceIntensity lam G (region2 τ δ) < ∞)
    (hfin4 : arrivalServiceIntensity lam G (region4 τ δ) < ∞) :
    (∀ᵐ ω ∂P,
      ⌊(N ω (departureRegion (Ioc τ (τ + δ)))).toNNReal⌋₊ =
        ⌊(N ω (region2 τ δ)).toNNReal⌋₊ + ⌊(N ω (region4 τ δ)).toNNReal⌋₊) ∧
    HasLaw (fun ω => ⌊(N ω (region2 τ δ)).toNNReal⌋₊)
      (poissonMeasure (arrivalServiceIntensity lam G (region2 τ δ)).toNNReal) P ∧
    HasLaw (fun ω => ⌊(N ω (region4 τ δ)).toNNReal⌋₊)
      (poissonMeasure (arrivalServiceIntensity lam G (region4 τ δ)).toNNReal) P ∧
    IndepFun (fun ω => ⌊(N ω (region2 τ δ)).toNNReal⌋₊)
      (fun ω => ⌊(N ω (region4 τ δ)).toNNReal⌋₊) P := by
  have h24 : Disjoint (region2 τ δ) (region4 τ δ) := disjoint_region2_region4 τ δ
  have hfl : Measurable (fun x : ℝ≥0∞ => ⌊x.toNNReal⌋₊) := by fun_prop
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [hN.ae_exists_eq_natCast (measurableSet_region2 τ δ) hfin2,
      hN.ae_exists_eq_natCast (measurableSet_region4 τ δ) hfin4] with ω ⟨k, hk⟩ ⟨m, hm⟩
    rw [departureRegion_Ioc_eq_union_region2_region4 τ δ,
      measure_union h24 (measurableSet_region4 τ δ), hk, hm,
      ← Nat.cast_add, ENNReal.toNNReal_natCast, Nat.floor_natCast,
      ENNReal.toNNReal_natCast, Nat.floor_natCast,
      ENNReal.toNNReal_natCast, Nat.floor_natCast]
  · exact hN.hasLaw_natFloor (measurableSet_region2 τ δ) hfin2
  · exact hN.hasLaw_natFloor (measurableSet_region4 τ δ) hfin4
  · have hind := hN.iIndepFun (A := ![region2 τ δ, region4 τ δ])
      (fun i => by
        fin_cases i
        · exact measurableSet_region2 τ δ
        · exact measurableSet_region4 τ δ)
      (fun i => by fin_cases i <;> [exact hfin2; exact hfin4])
      (fun i j hij => by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact h24
        · exact h24.symm
        · exact absurd rfl hij)
    exact (hind.indepFun (i := 0) (j := 1) (by decide)).comp hfl hfl

end Papers.arxiv_2302_11395

end
