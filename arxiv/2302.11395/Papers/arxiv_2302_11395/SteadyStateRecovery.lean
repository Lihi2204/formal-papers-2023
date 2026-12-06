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

public import Papers.arxiv_2302_11395.ConditionalQueue
public import Papers.arxiv_2302_11395.ParetoQueue
public import Papers.arxiv_2302_11395.QueueConditioning
public import TauCeti.Probability.Distributions.Poisson.Basic

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.PointProcess.Poisson.Independence

/-!
# Steady-State Congestion Recovery, Change-Point Policy, and Predictive Statistics

This module formalizes the analytical recovery, policy-switch, and predictive accuracy results of
Sonenberg et al.:
1. **Steady-state congestion recovery** (Appendix B): stationary
   specialization of $\nu_\tau$, $\check{m}(\tau + \delta)$, $p_\tau(\delta)$, and conditional
   mean occupancy (Eq. 20, wired directly to the marked PRM), rare-event
   Poisson tail probability and series, mean recovery time $\beta_{n,k}$ (Eq. 21, including the
   direct PRM conditional expectation characterization and
   Lomax witness), unique root and unrestricted supremum of $G_e^c(t) = (k - \nu)/(n - \nu)$
   (Theorem B.1, Eq. 22), arrival-rate
   reduction and terminated/restarted recovery corollaries, and Pareto recovery time
   (Example B.2).
2. **Service-distribution change-point model** (Section 4.2, Example 4.3):
   mean occupancy factorization, non-constant pre-$\tau$ counterexample, two-PRM and single-PRM
   Poisson queue-length laws for switching service distributions at $\tau$, and witness.
3. **Predictive sample statistics and RMSE** (Sections 4.1--4.2, lines 362--364, 385): sample
   mean, sample standard deviation, and root mean square error.

## Main declarations

- `Papers.arxiv_2302_11395.steadyState_remainingIntensity`, `steadyState_futureMeanOccupancy`,
  `steadyState_survivalProb`, `steadyState_conditionalMean`, `steadyState_observed_cond_mean`:
  stationary specialization (Eq. 20) and Poisson random measure conditional expectation.
- `Papers.arxiv_2302_11395.poissonMeasure_real_Ici`, `hasSum_poissonMeasure_Ici`: rare-event
  Poisson tail probability and infinite series.
- `Papers.arxiv_2302_11395.recoveryTime`, `recoveryTime_observed_cond_eq`,
  `antitone_excessCcdf`, `continuous_excessCcdf`, `strictAntiOn_excessCcdf_pos`,
  `recoveryTime_eq_unique_root`, `recoveryTime_eq_sSup_unrestricted`, `recoveryTime_mono_nu`,
  `recoveryTime_terminated_le`, `recoveryTime_restarted_spec`: mean recovery time, PRM
  conditional-expectation form, unique root, unrestricted supremum, and arrival-reduction
  corollaries (Eqs. 21--22, Theorem B.1).
- `Papers.arxiv_2302_11395.pareto_recovery_time_pos`, `pareto_recovery_time_spec`,
  `recoveryTime_lomaxMeasure`, `recoveryTime_steadyState_nonvacuity_witness`: explicit Pareto
  recovery time (Example B.2) and steady-state PRM recovery non-vacuity witness.
- `Papers.arxiv_2302_11395.changePointMean`, `changePointMean_eq_of_const_past`,
  `changePointMean_eq_general`, `changePointMean_ne_const_formula_of_linear`,
  `changePoint_hasLaw_poissonMeasure`, `changePoint_hasLaw_poissonMeasure_single`,
  `changePoint_nonvacuity_witness`: $M_t/G^o, G^\nu/\infty$ change-point occupancy mean,
  non-constant arrival counterexample, two-PRM and single-PRM Poisson laws, and witness
  (Example 4.3).
- `Papers.arxiv_2302_11395.sampleMean`, `sampleStd`, `rmse`, `sampleStd_sq`,
  `rmse_eq_zero_iff`: Monte Carlo predictive summary statistics and RMSE.

## Source correspondence

- `main.tex`, Section 4.1 (lines 362--364), Section 4.2 (line 385,
  Example 4.3 `\label{ex:policymod}`), and Appendix B (`\label{app:steadystate}`, Eqs. 20--22,
  Theorem B.1 `\label{th:recovery}`, Example B.2 `\label{ex:pareto_recovery}`, lines 506--543).

## Source notes

- In Appendix B (`main.tex:528`), Theorem B.1 states that if there is no $t$ such that
  $G^c(t^-) > 0 = G^c(t)$, then $G_e^c(t)$ is "continuous and strictly increasing". Since
  $G_e^c(t) = G_e((t, \infty))$ is a complementary cumulative distribution function, it is antitone
  on $\mathbb{R}$ (`antitone_excessCcdf`) and strictly decreasing where $G_e^c(t) > 0$
  (`strictAntiOn_excessCcdf_pos`), as demonstrated by `excessCcdf_not_strictMono_lomax` on
  $G = Pa(1, 2)$ (where $G^c(t) > 0$ everywhere) and
  `excessCcdf_continuous_const_tail_uniform` on $\mathrm{Uniform}[0, 1]$ (where $G^c$ is
  continuous everywhere yet $G_e^c = 0$ on $[1, \infty)$).
- In Appendix B (`main.tex:538`), the text states that $(k - \nu)/(n - \nu)$ is "increasing in
  $\nu$" for $\nu < k < n$. In fact, $(k - \nu)/(n - \nu) = 1 - (n - k)/(n - \nu)$ is strictly
  decreasing in $\nu$ (`recovery_ratio_strictAnti_nu`), which is precisely why decreasing $\nu$
  raises the threshold $(k - \nu)/(n - \nu)$ and reduces the recovery time
  (`recoveryTime_mono_nu`).
- In Section 4.2, Example 4.3 (`main.tex:403`) writes the change-point mean as
  $\hat{m}(\tau) G_e^{o,c}(\delta) + \check{m}(\tau + \delta)$, which holds when the
  pre-$\tau$ arrival rate is constant (`changePointMean_eq_of_const_past`), whereas for
  non-constant pre-$\tau$ arrival rates the general factorization replaces $G_e^{o,c}(\delta)$
  with $G_{\tau,\hat{\lambda}}^c(\delta)$ (`changePointMean_eq_general`,
  `changePointMean_ne_const_formula_of_linear`).
-/

@[expose] public section

namespace Papers.arxiv_2302_11395

open MeasureTheory Set ProbabilityTheory Filter Topology TauCeti.Probability
open scoped ENNReal NNReal BigOperators

/-! ### Auxiliary Lemmas on Stationary Excess and Change of Variables -/

private theorem lintegral_coe_ne_top_of_integrable (G : Measure ℝ≥0)
    (hint : Integrable (fun u : ℝ≥0 => (u : ℝ)) G) :
    (∫⁻ u : ℝ≥0, (u : ℝ≥0∞) ∂G) ≠ ∞ := by
  have h1 := hint.2
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun u => u.coe_nonneg)] at h1
  have h2 : (∫⁻ u : ℝ≥0, ENNReal.ofReal (u : ℝ) ∂G) = ∫⁻ u : ℝ≥0, (u : ℝ≥0∞) ∂G :=
    lintegral_congr fun u => ENNReal.ofReal_coe_nnreal
  rw [h2] at h1
  exact h1.ne

private theorem lintegral_coe_ne_zero_of_pos (G : Measure ℝ≥0) (hmean : 0 < serviceMean G) :
    (∫⁻ u : ℝ≥0, (u : ℝ≥0∞) ∂G) ≠ 0 := by
  intro hz
  have h0 : serviceMean G = 0 := by
    rw [serviceMean_def, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun u => u.coe_nonneg) measurable_coe_nnreal_real.aestronglyMeasurable]
    have hcongr : (∫⁻ u : ℝ≥0, ENNReal.ofReal (u : ℝ) ∂G) = ∫⁻ u : ℝ≥0, (u : ℝ≥0∞) ∂G :=
      lintegral_congr fun u => ENNReal.ofReal_coe_nnreal
    rw [hcongr, hz, ENNReal.toReal_zero]
  linarith

private theorem isProbabilityMeasure_equilibriumExcessLaw (G : Measure ℝ≥0)
    (hint : Integrable (fun u : ℝ≥0 => (u : ℝ)) G) (hmean : 0 < serviceMean G) :
    IsProbabilityMeasure G.equilibriumExcessLaw :=
  (Measure.isProbabilityMeasure_equilibriumExcessLaw_iff G).mpr
    ⟨lintegral_coe_ne_zero_of_pos G hmean, lintegral_coe_ne_top_of_integrable G hint⟩

private theorem measurePreserving_sub_left' (c : ℝ) :
    MeasurePreserving (fun u : ℝ => c - u) (volume : Measure ℝ) (volume : Measure ℝ) := by
  have : IsLocallyFiniteMeasure ((volume : Measure ℝ).map Neg.neg) :=
    ⟨fun x => ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), by
      rw [Measure.map_apply measurable_neg measurableSet_Ioo,
        show (Neg.neg : ℝ → ℝ) ⁻¹' Ioo (x - 1) (x + 1) = Ioo (-(x + 1)) (-(x - 1)) by
          ext y; simp [neg_lt], Real.volume_Ioo]
      exact ENNReal.ofReal_lt_top⟩⟩
  have hneg : MeasurePreserving (Neg.neg : ℝ → ℝ) (volume : Measure ℝ) (volume : Measure ℝ) :=
    ⟨measurable_neg, Measure.ext_of_Ioc _ _ fun a b _ => by
      rw [Measure.map_apply measurable_neg measurableSet_Ioc,
        show (Neg.neg : ℝ → ℝ) ⁻¹' Ioc a b = Ico (-b) (-a) by ext y; simp,
        Real.volume_Ioc, Real.volume_Ico]
      ring_nf⟩
  rw [show (fun u : ℝ => c - u) = (fun u : ℝ => c + u) ∘ Neg.neg by ext u; simp [sub_eq_add_neg]]
  exact (measurePreserving_add_left (volume : Measure ℝ) c).comp hneg

private theorem measurableEmbedding_sub_left' (c : ℝ) :
    MeasurableEmbedding (fun u : ℝ => c - u) := by
  rw [show (fun u : ℝ => c - u) = (fun u : ℝ => c + u) ∘ Neg.neg by ext u; simp [sub_eq_add_neg]]
  exact (measurableEmbedding_addLeft c).comp measurableEmbedding_neg

private theorem isFiniteMeasure_equilibriumExcessLaw (G : Measure ℝ≥0) :
    IsFiniteMeasure G.equilibriumExcessLaw := by
  refine ⟨?_⟩
  rw [Measure.equilibriumExcessLaw_univ]
  exact lt_of_le_of_lt (ENNReal.inv_mul_le_one _) ENNReal.one_lt_top

/-! ### 1. Steady-State Specialization and Congestion Recovery (Appendix B) -/

/-- Steady-state remaining intensity $\nu_\tau = \lambda \mathbb{E}[S]$ when $\lambda(t) = \lambda$
is constant (Appendix B, line 512). -/
theorem steadyState_remainingIntensity (lam0 : ℝ≥0) (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    (hint : Integrable (fun u : ℝ≥0 => (u : ℝ)) G) (hmean : 0 < serviceMean G) (τ : ℝ) :
    remainingIntensity (fun _ => lam0) G τ = (lam0 : ℝ) * serviceMean G := by
  have : IsProbabilityMeasure G.equilibriumExcessLaw :=
    isProbabilityMeasure_equilibriumExcessLaw G hint hmean
  rw [remainingIntensity_eq_meanOccupancy, meanOccupancy_eq_integral_excess _ G hmean τ,
    integral_const, probReal_univ, one_smul]

/-- Steady-state future-arrival expected occupancy
$\check{m}(\tau + \delta) = \lambda \mathbb{E}[S] G_e(\delta)$ when $\lambda(t) = \lambda$
(Appendix B, line 512). -/
theorem steadyState_futureMeanOccupancy (lam0 : ℝ≥0) (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    (hmean : 0 < serviceMean G) (τ δ : ℝ) :
    futureMeanOccupancy (fun _ => lam0) G τ δ = (lam0 : ℝ) * serviceMean G * excessCdf G δ := by
  rw [futureMeanOccupancy_eq_integral_Ioc, integral_const_mul, excessCdf_eq_integral G δ]
  field_simp [hmean.ne']

/-- Steady-state retention probability $p_\tau(\delta) = G_\tau^c(\delta) = G_e^c(\delta)$ for
$\delta \ge 0$ when $\lambda(t) = \lambda > 0$ (Appendix B, line 512). -/
theorem steadyState_survivalProb (lam0 : ℝ≥0) (hlam0 : 0 < lam0) (G : Measure ℝ≥0)
    [IsProbabilityMeasure G] (hint : Integrable (fun u : ℝ≥0 => (u : ℝ)) G)
    (hmean : 0 < serviceMean G) (τ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    survivalProb (fun _ => lam0) G τ δ = excessCcdf G δ := by
  have hnu : remainingIntensity (fun _ => lam0) G τ = (lam0 : ℝ) * serviceMean G :=
    steadyState_remainingIntensity lam0 G hint hmean τ
  have hshift := (measurePreserving_sub_left' (τ + δ)).setIntegral_preimage_emb
    (measurableEmbedding_sub_left' (τ + δ))
    (fun y : ℝ => serviceCcdf G (τ + δ - y)) (Iic τ)
  have hpre : (fun u : ℝ => τ + δ - u) ⁻¹' Iic τ = Ici δ := by
    ext u; simp
  rw [hpre] at hshift
  have hshift' : ∫ x in Ici δ, serviceCcdf G x = ∫ y in Iic τ, serviceCcdf G (τ + δ - y) := by
    simpa [sub_sub_cancel] using hshift
  have hint_eq : (∫ u in Iic τ, (lam0 : ℝ) * serviceCcdf G (τ + δ - u)) =
      (lam0 : ℝ) * serviceMean G * excessCcdf G δ := by
    rw [integral_const_mul, ← hshift', integral_Ici_eq_integral_Ioi,
      excessCcdf_eq_integral_Ioi G hδ]
    field_simp [hmean.ne']
  rw [survivalProb_def, remainingServiceCcdf_def, hnu, hint_eq]
  have hlam_ne : ((lam0 : ℝ)) ≠ 0 := NNReal.coe_ne_zero.mpr hlam0.ne'
  field_simp [hlam_ne, hmean.ne']

/-- Steady-state conditional expected occupancy (Appendix B, Eq. 20 `\label{constant_mean}`):
$\mathbb{E}[Q(\tau + \delta) \mid Q(\tau) = n] =
\lambda \mathbb{E}[S] G_e(\delta) + n G_e^c(\delta)$ for $\delta \ge 0$. -/
theorem steadyState_conditionalMean (lam0 : ℝ≥0) (hlam0 : 0 < lam0) (G : Measure ℝ≥0)
    [IsProbabilityMeasure G] (hint : Integrable (fun u : ℝ≥0 => (u : ℝ)) G)
    (hmean : 0 < serviceMean G) (n : ℕ) (τ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (n : ℝ) * survivalProb (fun _ => lam0) G τ δ +
        futureMeanOccupancy (fun _ => lam0) G τ δ =
      (lam0 : ℝ) * serviceMean G * excessCdf G δ + (n : ℝ) * excessCcdf G δ := by
  rw [steadyState_survivalProb lam0 hlam0 G hint hmean τ hδ,
    steadyState_futureMeanOccupancy lam0 G hmean τ δ, add_comm]

/-- Steady-state conditional expected occupancy wired directly to the marked Poisson random
measure (Appendix B, Eq. 20 `\label{constant_mean}`): for constant arrival rate $\lambda_0 > 0$,
$\mathbb{E}[Q(\tau + \delta) \mid Q(\tau) = n] =
\lambda_0 \mathbb{E}[S] G_e(\delta) + n G_e^c(\delta)$ for $\delta \ge 0$. -/
theorem steadyState_observed_cond_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ × ℝ≥0)} {lam0 : ℝ≥0} (hlam0 : 0 < lam0)
    {G : Measure ℝ≥0} [IsProbabilityMeasure G]
    (hint : Integrable (fun u : ℝ≥0 => (u : ℝ)) G) (hmean : 0 < serviceMean G)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N
      (arrivalServiceIntensity (fun _ => lam0) G))
    (τ δ : ℝ) (hδ : 0 ≤ δ)
    (hfin_busy : arrivalServiceIntensity (fun _ => lam0) G (busyRegion τ) < ∞)
    (hfin_fut : arrivalServiceIntensity (fun _ => lam0) G (region5 τ δ) < ∞)
    (n : ℕ) :
    ∫ ω, (queueCount N (τ + δ) ω : ℝ) ∂(P[|{ω | queueCount N τ ω = n}]) =
      (lam0 : ℝ) * serviceMean G * excessCdf G δ + (n : ℝ) * excessCcdf G δ := by
  have hpos : 0 < arrivalServiceIntensity (fun _ => lam0) G (busyRegion τ) := by
    rw [pos_iff_ne_zero]
    intro hz
    have h1 := arrivalServiceIntensity_busyRegion_toReal (fun _ => lam0) measurable_const G τ
      hfin_busy
    rw [hz, ENNReal.toReal_zero, ← remainingIntensity_eq_meanOccupancy,
      steadyState_remainingIntensity lam0 G hint hmean τ] at h1
    have hmul : 0 < (lam0 : ℝ) * serviceMean G := mul_pos (NNReal.coe_pos.mpr hlam0) hmean
    linarith
  rw [observed_queue_cond_mean measurable_const hN τ δ hδ hpos hfin_busy hfin_fut n,
    steadyState_conditionalMean lam0 hlam0 G hint hmean n τ hδ]

/-- Steady-state rare-event tail probability $\mathbb{P}[\mathrm{Po}(\nu) \ge n] =
1 - \sum_{k=0}^{n-1} \mathbb{P}[\mathrm{Po}(\nu) = k]$ (Appendix B, line 519). -/
theorem poissonMeasure_real_Ici (nu : ℝ≥0) (n : ℕ) :
    (poissonMeasure nu).real (Ici n) =
      1 - ∑ k ∈ Finset.range n, (poissonMeasure nu).real {k} := by
  have hsum : ∀ m : ℕ, (poissonMeasure nu).real (Finset.range m : Set ℕ) =
      ∑ k ∈ Finset.range m, (poissonMeasure nu).real {k} := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.range_add_one, Finset.coe_insert, insert_eq,
        measureReal_union (by simp) (Finset.measurableSet _),
        Finset.sum_insert Finset.notMem_range_self, ih]
  have hcompl : (Ici n)ᶜ = (Finset.range n : Set ℕ) := by ext k; simp
  have htot :=
    probReal_add_probReal_compl (μ := poissonMeasure nu) (s := Ici n) measurableSet_Ici
  rw [hcompl, hsum] at htot; linarith

/-- Steady-state rare-event infinite series $\sum_{m=0}^\infty \mathbb{P}[\mathrm{Po}(\nu) = n + m]
= \mathbb{P}[\mathrm{Po}(\nu) \ge n]$ (Appendix B, `main.tex:519`). -/
theorem hasSum_poissonMeasure_Ici (nu : ℝ≥0) (n : ℕ) :
    HasSum (fun m : ℕ => (poissonMeasure nu).real {n + m})
      ((poissonMeasure nu).real (Ici n)) := by
  have h1 : HasSum (fun k : ℕ => (poissonMeasure nu).real {k})
      ((poissonMeasure nu).real (Ici n) +
        ∑ k ∈ Finset.range n, (poissonMeasure nu).real {k}) := by
    rw [poissonMeasure_real_Ici nu n, sub_add_cancel]
    simpa [poissonMeasure_real_singleton] using hasSum_one_poissonMeasure nu
  simpa [Nat.add_comm] using (hasSum_nat_add_iff n).mpr h1

/-- Mean recovery time $\beta_{n,k} = \inf \{t \ge 0 : \nu G_e(t) + n G_e^c(t) \le k\}$ from an
observed congestion level $n$ to recovery level $k$ (Appendix B, Eq. 21
`\label{meanrecoverydefn}`). -/
noncomputable def recoveryTime (G : Measure ℝ≥0) (nu k n : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ nu * excessCdf G t + n * excessCcdf G t ≤ k}

/-- Definition lemma for `recoveryTime`. -/
theorem recoveryTime_def (G : Measure ℝ≥0) (nu k n : ℝ) :
    recoveryTime G nu k n =
      sInf {t : ℝ | 0 ≤ t ∧ nu * excessCdf G t + n * excessCcdf G t ≤ k} := rfl

/-- The stationary excess CCDF $G_e^c(t)$ is antitone on $\mathbb{R}$. -/
theorem antitone_excessCcdf (G : Measure ℝ≥0) : Antitone (excessCcdf G) := by
  have : IsFiniteMeasure G.equilibriumExcessLaw := isFiniteMeasure_equilibriumExcessLaw G
  intro a b hab
  rw [excessCcdf_def, excessCcdf_def]
  exact measureReal_mono (Ioi_subset_Ioi hab) (measure_ne_top _ _)

/-- At $t = 0$, $G_e^c(0) = 1$ whenever $G_e$ is a probability measure. -/
theorem excessCcdf_zero (G : Measure ℝ≥0)
    (hint : Integrable (fun u : ℝ≥0 => (u : ℝ)) G) (hmean : 0 < serviceMean G) :
    excessCcdf G 0 = 1 := by
  have : IsProbabilityMeasure G.equilibriumExcessLaw :=
    isProbabilityMeasure_equilibriumExcessLaw G hint hmean
  have h0 : excessCdf G 0 = 0 := by
    rw [excessCdf_def, measureReal_def, Measure.equilibriumExcessLaw_Iic_zero]
    simp
  linarith [excessCdf_add_excessCcdf G 0]

private theorem integrableOn_serviceCcdf_Ioc (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    (a b : ℝ) : IntegrableOn (serviceCcdf G) (Ioc a b) :=
  (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
    (measurable_serviceCcdf G).aestronglyMeasurable
    (ae_of_all _ fun u => by
      rw [Real.norm_of_nonneg (serviceCcdf_nonneg G u)]
      exact serviceCcdf_le_one G u)

private theorem lipschitzWith_integral_serviceCcdf (G : Measure ℝ≥0) [IsProbabilityMeasure G] :
    LipschitzWith 1 (fun t : ℝ => ∫ u in Ioc 0 t, serviceCcdf G u) := by
  refine LipschitzWith.of_le_add_mul 1 fun a b => ?_
  have hmono : ∀ x y : ℝ, x ≤ y →
      (∫ u in Ioc 0 y, serviceCcdf G u) - (∫ u in Ioc 0 x, serviceCcdf G u) ≤ y - x := by
    intro x y hxy
    have hle_ioc : ∀ p q : ℝ, p ≤ q → ∫ u in Ioc p q, serviceCcdf G u ≤ q - p := fun p q hpq => by
      have h := setIntegral_mono_on (integrableOn_serviceCcdf_Ioc G p q)
        (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
        fun u _ => serviceCcdf_le_one G u
      rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hpq)] at h
      exact h
    by_cases hy : y ≤ 0
    · simp [Ioc_eq_empty_of_le (hxy.trans hy), Ioc_eq_empty_of_le hy]; linarith
    · push Not at hy
      by_cases hx : x ≤ 0
      · simp only [Ioc_eq_empty_of_le hx, setIntegral_empty, sub_zero]
        linarith [hle_ioc 0 y hy.le]
      · push Not at hx
        have hdisj : Disjoint (Ioc 0 x) (Ioc x y) :=
          Set.disjoint_left.mpr fun u h1 h2 => not_lt.mpr h1.2 h2.1
        rw [← Ioc_union_Ioc_eq_Ioc hx.le hxy, setIntegral_union hdisj measurableSet_Ioc
          (integrableOn_serviceCcdf_Ioc G 0 x) (integrableOn_serviceCcdf_Ioc G x y)]
        linarith [hle_ioc x y hxy]
  by_cases hab : a ≤ b
  · have h1 : (∫ u in Ioc 0 a, serviceCcdf G u) ≤ ∫ u in Ioc 0 b, serviceCcdf G u :=
      setIntegral_mono_set (integrableOn_serviceCcdf_Ioc G 0 b)
        (ae_of_all _ fun u => serviceCcdf_nonneg G u)
        (Eventually.of_forall fun u hu => ⟨hu.1, hu.2.trans hab⟩)
    have hdist_nonneg : 0 ≤ ((1 : ℝ≥0) : ℝ) * dist a b := by positivity
    linarith
  · push Not at hab
    have hdist : ((1 : ℝ≥0) : ℝ) * dist a b = a - b := by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_of_pos (sub_pos.mpr hab)]
    linarith [hmono b a hab.le]

/-- Continuity of $G_e^c$ on $\mathbb{R}$ when $\mathbb{E}[S] \in (0, \infty)$. -/
theorem continuous_excessCcdf (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    (hint : Integrable (fun u : ℝ≥0 => (u : ℝ)) G) (hmean : 0 < serviceMean G) :
    Continuous (excessCcdf G) := by
  have : IsProbabilityMeasure G.equilibriumExcessLaw :=
    isProbabilityMeasure_equilibriumExcessLaw G hint hmean
  have hcdf : Continuous (excessCdf G) := by
    have heq : excessCdf G = fun t => (serviceMean G)⁻¹ * ∫ u in Ioc 0 t, serviceCcdf G u := by
      ext t; exact excessCdf_eq_integral G t
    rw [heq]
    exact continuous_const.mul (lipschitzWith_integral_serviceCcdf G).continuous
  have heq : excessCcdf G = fun t => 1 - excessCdf G t := by
    ext t; linarith [excessCdf_add_excessCcdf G t]
  rw [heq]
  exact continuous_const.sub hcdf

/-- Continuity of $G_e^c$ on $[0, \infty)$. -/
theorem continuousOn_excessCcdf (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    (hint : Integrable (fun u : ℝ≥0 => (u : ℝ)) G) (hmean : 0 < serviceMean G) :
    ContinuousOn (excessCcdf G) (Ici 0) :=
  (continuous_excessCcdf G hint hmean).continuousOn

/-- As $t \to \infty$, $G_e^c(t) \to 0$. -/
theorem tendsto_excessCcdf_atTop (G : Measure ℝ≥0)
    (hint : Integrable (fun u : ℝ≥0 => (u : ℝ)) G) (hmean : 0 < serviceMean G) :
    Tendsto (excessCcdf G) atTop (nhds 0) := by
  have : IsProbabilityMeasure G.equilibriumExcessLaw :=
    isProbabilityMeasure_equilibriumExcessLaw G hint hmean
  have hinter : (⋂ n : ℕ, Ioi (n : ℝ)) = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
    let ⟨n, hn⟩ := exists_nat_ge x
    not_lt.mpr hn (mem_iInter.mp hx n)
  have hseq := tendsto_measure_iInter_atTop (μ := G.equilibriumExcessLaw)
    (fun _ => measurableSet_Ioi.nullMeasurableSet)
    (fun _ _ h => Ioi_subset_Ioi (Nat.cast_le.mpr h)) ⟨0, measure_ne_top _ _⟩
  rw [hinter, measure_empty] at hseq
  have hseq_real : Tendsto (fun n : ℕ => excessCcdf G (n : ℝ)) atTop (nhds 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero, excessCcdf_def, measureReal_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hseq
  rw [Metric.tendsto_atTop] at hseq_real ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hseq_real ε hε
  refine ⟨(N : ℝ), fun t ht => ?_⟩
  have hnonneg : 0 ≤ excessCcdf G t := by rw [excessCcdf_def]; exact measureReal_nonneg
  have hN1 := hN N le_rfl
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (by rw [excessCcdf_def]; exact measureReal_nonneg)] at hN1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact (antitone_excessCcdf G ht).trans_lt hN1

private theorem integrableOn_serviceCcdf_Ioi (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    (hint : Integrable (fun u : ℝ≥0 => (u : ℝ)) G) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (serviceCcdf G) (Ioi t) := by
  refine ⟨(measurable_serviceCcdf G).aestronglyMeasurable, ?_⟩
  have hfin_eq : G.equilibriumExcessLaw (Ioi t) =
      (∫⁻ u : ℝ≥0, (u : ℝ≥0∞) ∂G)⁻¹ * ∫⁻ u in Ioi t, ENNReal.ofReal (serviceCcdf G u) := by
    rw [Measure.equilibriumExcessLaw_apply G measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi ht)]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu0 : 0 ≤ u := ht.trans (le_of_lt hu)
    rw [serviceCcdf_of_nonneg G hu0, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top G _)]
    congr 1; ext v; simp [← NNReal.coe_lt_coe, Real.coe_toNNReal u hu0]
  have : IsFiniteMeasure G.equilibriumExcessLaw := isFiniteMeasure_equilibriumExcessLaw G
  have hinv_ne : (∫⁻ u : ℝ≥0, (u : ℝ≥0∞) ∂G)⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr (lintegral_coe_ne_top_of_integrable G hint)
  have hlt : (∫⁻ u in Ioi t, ENNReal.ofReal (serviceCcdf G u)) < ∞ :=
    lt_top_iff_ne_top.mpr fun htop =>
      measure_ne_top G.equilibriumExcessLaw (Ioi t) (by rw [hfin_eq, htop, ENNReal.mul_top hinv_ne])
  have hnnorm : (∫⁻ u in Ioi t, ‖serviceCcdf G u‖ₑ) =
      ∫⁻ u in Ioi t, ENNReal.ofReal (serviceCcdf G u) := setLIntegral_congr_fun measurableSet_Ioi
    fun u _ => by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (serviceCcdf_nonneg G u)]
  rw [HasFiniteIntegral, hnnorm]
  exact hlt

/-- Strict antitonicity of $G_e^c$ on $\{t \ge 0 : G_e^c(t) > 0\}$: if $0 \le t_1 < t_2$ and
$G_e^c(t_2) > 0$, then $G_e^c(t_2) < G_e^c(t_1)$. -/
theorem strictAntiOn_excessCcdf_pos (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    (hint : Integrable (fun u : ℝ≥0 => (u : ℝ)) G) (hmean : 0 < serviceMean G) :
    StrictAntiOn (excessCcdf G) {t : ℝ | 0 ≤ t ∧ 0 < excessCcdf G t} := by
  rintro t₁ ⟨ht₁, _⟩ t₂ ⟨ht₂, hpos₂⟩ hlt
  refine lt_of_le_of_ne (antitone_excessCcdf G hlt.le) fun heq => ?_
  have hdisj : Disjoint (Ioc t₁ t₂) (Ioi t₂) :=
    Set.disjoint_left.mpr fun u h1 h2 => not_lt.mpr h1.2 h2
  have hsub : excessCcdf G t₁ - excessCcdf G t₂ =
      (serviceMean G)⁻¹ * ∫ u in Ioc t₁ t₂, serviceCcdf G u := by
    rw [excessCcdf_eq_integral_Ioi G ht₁, excessCcdf_eq_integral_Ioi G ht₂, ← mul_sub,
      ← Ioc_union_Ioi_eq_Ioi hlt.le, setIntegral_union hdisj measurableSet_Ioi
        (integrableOn_serviceCcdf_Ioc G t₁ t₂) (integrableOn_serviceCcdf_Ioi G hint ht₂)]
    ring
  have hzero_ioc : (∫ u in Ioc t₁ t₂, serviceCcdf G u) = 0 := by
    rcases mul_eq_zero.mp (by linarith : (serviceMean G)⁻¹ *
        ∫ u in Ioc t₁ t₂, serviceCcdf G u = 0) with hinv | hval
    · exact absurd hinv (inv_ne_zero hmean.ne')
    · exact hval
  set u₀ : ℝ := (t₁ + t₂) / 2
  have hu₀_gt : t₁ < u₀ := by dsimp [u₀]; linarith
  have hu₀_lt : u₀ < t₂ := by dsimp [u₀]; linarith
  have hu₀_zero : serviceCcdf G u₀ = 0 := by
    refine le_antisymm ?_ (serviceCcdf_nonneg G u₀)
    by_contra hpos
    push Not at hpos
    have hsub_int : ∫ u in Ioc t₁ u₀, serviceCcdf G u ≤ ∫ u in Ioc t₁ t₂, serviceCcdf G u :=
      setIntegral_mono_set (integrableOn_serviceCcdf_Ioc G t₁ t₂)
        (ae_of_all _ fun u => serviceCcdf_nonneg G u)
        (Eventually.of_forall fun u hu => ⟨hu.1, hu.2.trans hu₀_lt.le⟩)
    have hlow := setIntegral_mono_on
      (integrableOn_const (C := serviceCcdf G u₀) (hs := measure_Ioc_lt_top.ne))
      (integrableOn_serviceCcdf_Ioc G t₁ u₀) measurableSet_Ioc
      fun u hu => antitone_serviceCcdf G hu.2
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hu₀_gt.le)] at hlow
    have hprod_pos : 0 < (u₀ - t₁) * serviceCcdf G u₀ := mul_pos (sub_pos.mpr hu₀_gt) hpos
    linarith
  have hzero_tail : (∫ u in Ioi t₂, serviceCcdf G u) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun u hu =>
      le_antisymm ((antitone_serviceCcdf G (hu₀_lt.le.trans (le_of_lt hu))).trans_eq hu₀_zero)
        (serviceCcdf_nonneg G u)
  rw [excessCcdf_eq_integral_Ioi G ht₂, hzero_tail, mul_zero] at hpos₂
  exact lt_irrefl 0 hpos₂

private theorem recovery_le_iff (G : Measure ℝ≥0)
    (hint : Integrable (fun u : ℝ≥0 => (u : ℝ)) G) (hmean : 0 < serviceMean G)
    {nu k n : ℝ} (hnun : nu < n) (t : ℝ) :
    nu * excessCdf G t + n * excessCcdf G t ≤ k ↔ excessCcdf G t ≤ (k - nu) / (n - nu) := by
  have : IsProbabilityMeasure G.equilibriumExcessLaw :=
    isProbabilityMeasure_equilibriumExcessLaw G hint hmean
  have hcomp : excessCdf G t = 1 - excessCcdf G t := by
    linarith [excessCdf_add_excessCcdf G t]
  rw [hcomp, le_div_iff₀ (sub_pos.mpr hnun)]
  constructor <;> intro h <;> nlinarith

/-- Theorem B.1 (`\label{th:recovery}`, Eq. 22 `\label{recoveryequation}`): for $\nu < k < n$,
the recovery equation $G_e^c(t) = (k - \nu)/(n - \nu)$ has a unique root $t^* > 0$ on
$\{t \ge 0 : G_e^c(t) > 0\}$, and the mean recovery time $\beta_{n,k}$ equals both $t^*$ and
$\sup \{t \ge 0 : G_e^c(t) > (k - \nu)/(n - \nu)\}$. -/
theorem recoveryTime_eq_unique_root (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    (hint : Integrable (fun u : ℝ≥0 => (u : ℝ)) G) (hmean : 0 < serviceMean G)
    {nu k n : ℝ} (hnuk : nu < k) (hkn : k < n) :
    ∃! t : ℝ, t ∈ {t : ℝ | 0 ≤ t ∧ 0 < excessCcdf G t} ∧
      excessCcdf G t = (k - nu) / (n - nu) ∧
      recoveryTime G nu k n = t ∧
      sSup {s : ℝ | 0 ≤ s ∧ (k - nu) / (n - nu) < excessCcdf G s} = t := by
  set r : ℝ := (k - nu) / (n - nu)
  have hnun : nu < n := hnuk.trans hkn
  have hr_pos : 0 < r := div_pos (sub_pos.mpr hnuk) (sub_pos.mpr hnun)
  have hr_lt_one : r < 1 := (div_lt_one (sub_pos.mpr hnun)).mpr (by linarith)
  have h0 : excessCcdf G 0 = 1 := excessCcdf_zero G hint hmean
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp (tendsto_excessCcdf_atTop G hint hmean) r hr_pos
  set M : ℝ := max 1 T
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 T)
  have hM_lt : excessCcdf G M < r := by
    have hdist := hT M (le_max_right 1 T)
    have hnonneg : 0 ≤ excessCcdf G M := by rw [excessCcdf_def]; exact measureReal_nonneg
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hdist
    exact hdist
  obtain ⟨tstar, htstar_Icc, htstar_eq⟩ := intermediate_value_Icc' hM_pos.le
    (continuous_excessCcdf G hint hmean).continuousOn ⟨hM_lt.le, by linarith⟩
  have htstar_pos_val : 0 < excessCcdf G tstar := by linarith
  have htstar_mem : tstar ∈ {t : ℝ | 0 ≤ t ∧ 0 < excessCcdf G t} :=
    ⟨htstar_Icc.1, htstar_pos_val⟩
  have htstar_pos : 0 < tstar := lt_of_le_of_ne htstar_Icc.1 fun hzero => by
    rw [← hzero, h0] at htstar_eq; linarith
  have hrec_eq : recoveryTime G nu k n = tstar := by
    rw [recoveryTime_def]
    set S_le := {t : ℝ | 0 ≤ t ∧ nu * excessCdf G t + n * excessCcdf G t ≤ k}
    have htstar_in : tstar ∈ S_le :=
      ⟨htstar_Icc.1, (recovery_le_iff G hint hmean hnun tstar).mpr htstar_eq.le⟩
    have hlb : ∀ t ∈ S_le, tstar ≤ t := fun t ht => by
      have hle_r : excessCcdf G t ≤ excessCcdf G tstar :=
        htstar_eq ▸ (recovery_le_iff G hint hmean hnun t).mp ht.2
      by_contra hlt
      push Not at hlt
      have hstrict := strictAntiOn_excessCcdf_pos G hint hmean
        ⟨ht.1, lt_of_lt_of_le htstar_pos_val (antitone_excessCcdf G hlt.le)⟩ htstar_mem hlt
      linarith
    exact le_antisymm (csInf_le ⟨0, fun _ ht => ht.1⟩ htstar_in) (le_csInf ⟨tstar, htstar_in⟩ hlb)
  have hsup_eq : sSup {s : ℝ | 0 ≤ s ∧ r < excessCcdf G s} = tstar := by
    set S_lt := {s : ℝ | 0 ≤ s ∧ r < excessCcdf G s}
    have h0_in : (0 : ℝ) ∈ S_lt := ⟨le_rfl, by linarith⟩
    have hub : ∀ s ∈ S_lt, s ≤ tstar := fun s hs => by
      by_contra hgt
      push Not at hgt
      have hant : excessCcdf G s ≤ excessCcdf G tstar := antitone_excessCcdf G hgt.le
      linarith [hs.2]
    have hub_bdd : BddAbove S_lt := ⟨tstar, hub⟩
    have hle2 : tstar ≤ sSup S_lt := le_of_forall_pos_lt_add fun ε hε => by
      set s : ℝ := max 0 (tstar - ε / 2)
      have hs_nonneg : 0 ≤ s := le_max_left 0 _
      have hs_lt : s < tstar := max_lt htstar_pos (by linarith)
      have hs_gt_r : r < excessCcdf G s := htstar_eq ▸ strictAntiOn_excessCcdf_pos G hint hmean
        ⟨hs_nonneg, lt_of_lt_of_le htstar_pos_val (antitone_excessCcdf G hs_lt.le)⟩
        htstar_mem hs_lt
      have hs_le_sup : s ≤ sSup S_lt := le_csSup hub_bdd ⟨hs_nonneg, hs_gt_r⟩
      have hsub_le : tstar - ε / 2 ≤ s := le_max_right 0 _
      linarith
    exact le_antisymm (csSup_le ⟨0, h0_in⟩ hub) hle2
  refine ⟨tstar, ⟨htstar_mem, htstar_eq, hrec_eq, hsup_eq⟩, ?_⟩
  rintro t ⟨ht_mem, ht_eq, _, _⟩
  exact (strictAntiOn_excessCcdf_pos G hint hmean).injOn
    ht_mem htstar_mem (ht_eq.trans htstar_eq.symm)

/-- Theorem B.1 (`\label{th:recovery}`, `main.tex:532`), unrestricted supremum: for
$\nu < k < n$,
$\beta_{n,k} = \sup \{s \in \mathbb{R} : G_e^c(s) > (k - \nu)/(n - \nu)\}$. -/
theorem recoveryTime_eq_sSup_unrestricted (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    (hint : Integrable (fun u : ℝ≥0 => (u : ℝ)) G) (hmean : 0 < serviceMean G)
    {nu k n : ℝ} (hnuk : nu < k) (hkn : k < n) :
    sSup {s : ℝ | (k - nu) / (n - nu) < excessCcdf G s} = recoveryTime G nu k n := by
  obtain ⟨tstar, ⟨_, htstar_eq, hrec, hsup⟩, _⟩ :=
    recoveryTime_eq_unique_root G hint hmean hnuk hkn
  have hr_lt_one : (k - nu) / (n - nu) < 1 :=
    (div_lt_one (sub_pos.mpr (hnuk.trans hkn))).mpr (by linarith)
  set S : Set ℝ := {s : ℝ | (k - nu) / (n - nu) < excessCcdf G s}
  have h0_in : (0 : ℝ) ∈ S := by dsimp [S]; rw [excessCcdf_zero G hint hmean]; exact hr_lt_one
  have hub : ∀ s ∈ S, s ≤ tstar := fun s hs => by
    by_contra hgt
    exact absurd (htstar_eq ▸ antitone_excessCcdf G (not_le.mp hgt).le) (not_le.mpr hs)
  have hub_bdd : BddAbove S := ⟨tstar, hub⟩
  rw [hrec]
  exact le_antisymm (csSup_le ⟨0, h0_in⟩ hub)
    (hsup ▸ csSup_le_csSup hub_bdd ⟨0, le_rfl, h0_in⟩ fun _ hs => hs.2)

/-- Non-monotonicity of $G_e^c$ (`main.tex:528`): for the Type II Pareto distribution
$G = Pa(1, 2)$ ($\theta = 1, \alpha = 2$), $G$ is a probability measure with finite mean
$\mathbb{E}[S] = 1 > 0$ and strictly positive CCDF $G^c(t) > 0$ for all $t \in \mathbb{R}$ (so
Theorem B.1's hypothesis that there is no $t$ with $G^c(t^-) > 0 = G^c(t)$ holds everywhere), yet
$G_e^c(0) = 1 > 1/2 = G_e^c(1)$, so $G_e^c$ is not strictly increasing on $[0, \infty)$. -/
theorem excessCcdf_not_strictMono_lomax :
    let G : Measure ℝ≥0 := lomaxMeasure 1 2
    IsProbabilityMeasure G ∧ Integrable (fun u : ℝ≥0 => (u : ℝ)) G ∧
    serviceMean G = 1 ∧ (∀ t : ℝ, 0 < serviceCcdf G t) ∧
    excessCcdf G 0 = 1 ∧ excessCcdf G 1 = 1 / 2 ∧
    excessCcdf G 1 < excessCcdf G 0 ∧ ¬ StrictMonoOn (excessCcdf G) (Ici 0) := by
  dsimp only
  set G : Measure ℝ≥0 := lomaxMeasure 1 2
  have hprob : IsProbabilityMeasure G :=
    isProbabilityMeasure_lomaxMeasure (by norm_num) (by norm_num)
  have hmean : serviceMean G = 1 := by
    rw [lomax_serviceMean (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)]
    norm_num
  have hint : Integrable (fun u : ℝ≥0 => (u : ℝ)) G := by
    by_contra h; rw [serviceMean_def, integral_undef h] at hmean; norm_num at hmean
  have hpos_ccdf : ∀ t : ℝ, 0 < serviceCcdf G t := fun t => by
    by_cases ht : 0 ≤ t
    · rw [lomax_serviceCcdf (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2) ht]
      exact mul_pos (Real.rpow_pos_of_pos zero_lt_one _) (Real.rpow_pos_of_pos (by linarith) _)
    · rw [serviceCcdf_eq_one_of_neg G (not_le.mp ht)]; exact zero_lt_one
  have h0 : excessCcdf G 0 = 1 := excessCcdf_zero G hint (by linarith)
  have h1 : excessCcdf G 1 = 1 / 2 := by
    rw [lomax_excessCcdf (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2) zero_le_one]
    norm_num
  have hnot_mono : ¬ StrictMonoOn (excessCcdf G) (Ici 0) := fun hmono => by
    have := hmono (by norm_num : (0 : ℝ) ∈ Ici 0) (by norm_num : (1 : ℝ) ∈ Ici 0)
      (by norm_num : (0 : ℝ) < 1)
    linarith
  exact ⟨hprob, hint, hmean, hpos_ccdf, h0, h1, by linarith, hnot_mono⟩

/-- Vanishing tail of $G_e^c$ despite continuous $G^c$ (`main.tex:528`): for the continuous uniform
distribution $G = \mathrm{Uniform}[0, 1]$ on $\mathbb{R}_{\ge 0}$, $G^c$ is continuous everywhere
(so there is no $t$ with $G^c(t^-) > 0 = G^c(t)$) and $\mathbb{E}[S] = 1/2 > 0$, yet
$G_e^c(1) = G_e^c(2) = 0$, showing $G_e^c$ is only strictly decreasing on
$\{t \ge 0 : G_e^c(t) > 0\}$. -/
theorem excessCcdf_continuous_const_tail_uniform :
    let G : Measure ℝ≥0 := (volume.restrict (Icc (0 : ℝ) 1)).map Real.toNNReal
    IsProbabilityMeasure G ∧ Continuous (serviceCcdf G) ∧ 0 < serviceMean G ∧
    excessCcdf G 1 = 0 ∧ excessCcdf G 2 = 0 ∧ ¬ StrictAntiOn (excessCcdf G) (Ici 0) := by
  dsimp only
  set G : Measure ℝ≥0 := (volume.restrict (Icc (0 : ℝ) 1)).map Real.toNNReal
  have hprob : IsProbabilityMeasure G := ⟨by
    rw [Measure.map_apply measurable_real_toNNReal MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]
    norm_num⟩
  have hccdf : serviceCcdf G = fun u : ℝ => 1 - max 0 (min 1 u) := by
    ext u
    by_cases hu0 : u < 0
    · rw [serviceCcdf_eq_one_of_neg G hu0, min_eq_right (by linarith), max_eq_left hu0.le, sub_zero]
    · push Not at hu0
      rw [serviceCcdf_of_nonneg G hu0, measureReal_def,
        Measure.map_apply measurable_real_toNNReal measurableSet_Ioi,
        Measure.restrict_apply (measurable_real_toNNReal measurableSet_Ioi)]
      by_cases hu1 : u ≤ 1
      · have hinter : (Real.toNNReal ⁻¹' Ioi u.toNNReal) ∩ Icc (0 : ℝ) 1 = Ioc u 1 := by
          ext x
          simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Icc, mem_Ioc, ← NNReal.coe_lt_coe,
            Real.coe_toNNReal u hu0]
          exact ⟨fun ⟨h, hx0, hx1⟩ => ⟨(Real.coe_toNNReal x hx0) ▸ h, hx1⟩,
            fun ⟨hux, hx1⟩ => ⟨(Real.coe_toNNReal x (hu0.trans hux.le)).symm ▸ hux,
              hu0.trans hux.le, hx1⟩⟩
        rw [hinter, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hu1),
          min_eq_right hu1, max_eq_right hu0]
      · push Not at hu1
        have hinter : (Real.toNNReal ⁻¹' Ioi u.toNNReal) ∩ Icc (0 : ℝ) 1 = ∅ := by
          ext x
          simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Icc, mem_empty_iff_false,
            iff_false, not_and, ← NNReal.coe_lt_coe, Real.coe_toNNReal u hu0]
          intro h hx0 hx1
          rw [Real.coe_toNNReal x hx0] at h
          linarith
        rw [hinter, measure_empty, ENNReal.toReal_zero, min_eq_left hu1.le,
          max_eq_right zero_le_one, sub_self]
  have hcont : Continuous (serviceCcdf G) := by
    rw [hccdf]
    exact continuous_const.sub (continuous_const.max (continuous_const.min continuous_id))
  have hmean : 0 < serviceMean G := by
    rw [serviceMean_def, integral_map measurable_real_toNNReal.aemeasurable
      measurable_coe_nnreal_real.aestronglyMeasurable,
      setIntegral_congr_fun measurableSet_Icc (fun x (hx : x ∈ Icc (0 : ℝ) 1) =>
        Real.coe_toNNReal x hx.1),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
    norm_num
  have htail : ∀ x : ℝ, 1 ≤ x → excessCcdf G x = 0 := fun x hx => by
    rw [excessCcdf_eq_integral_Ioi G (by linarith)]
    have hzero : EqOn (serviceCcdf G) (fun _ => (0 : ℝ)) (Ioi x) := fun u hu => by
      rw [hccdf]; dsimp only
      rw [min_eq_left (lt_of_le_of_lt hx hu).le, max_eq_right zero_le_one, sub_self]
    rw [setIntegral_congr_fun measurableSet_Ioi hzero, integral_zero, mul_zero]
  have hnot_anti : ¬ StrictAntiOn (excessCcdf G) (Ici 0) := fun hanti => by
    have := hanti (by norm_num : (1 : ℝ) ∈ Ici 0) (by norm_num : (2 : ℝ) ∈ Ici 0)
      (by norm_num : (1 : ℝ) < 2)
    linarith [htail 1 le_rfl, htail 2 (by norm_num)]
  exact ⟨hprob, hcont, hmean, htail 1 le_rfl, htail 2 (by norm_num), hnot_anti⟩

/-- Strict antitonicity of the recovery threshold ratio in $\nu$ (`main.tex:538`): for
$\nu_1 < \nu_2 < k < n$, $(k - \nu)/(n - \nu)$ is strictly decreasing in $\nu$ (rather than
increasing as stated in the text). -/
theorem recovery_ratio_strictAnti_nu {nu₁ nu₂ k n : ℝ}
    (hnu : nu₁ < nu₂) (hnuk : nu₂ < k) (hkn : k < n) :
    (k - nu₂) / (n - nu₂) < (k - nu₁) / (n - nu₁) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Monotonicity of recovery time with respect to the arrival rate (Appendix B, line 538):
decreasing the steady-state mean $\nu = \lambda \mathbb{E}[S]$ reduces the recovery time
$\beta_{n,k}$. -/
theorem recoveryTime_mono_nu (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    (hint : Integrable (fun u : ℝ≥0 => (u : ℝ)) G) (hmean : 0 < serviceMean G)
    {nu₁ nu₂ k n : ℝ} (hnu : nu₁ ≤ nu₂) (hnuk : nu₂ < k) (hkn : k < n) :
    recoveryTime G nu₁ k n ≤ recoveryTime G nu₂ k n := by
  rw [recoveryTime_def, recoveryTime_def]
  set S₁ := {t : ℝ | 0 ≤ t ∧ nu₁ * excessCdf G t + n * excessCcdf G t ≤ k}
  set S₂ := {t : ℝ | 0 ≤ t ∧ nu₂ * excessCdf G t + n * excessCcdf G t ≤ k}
  have hne₂ : S₂.Nonempty := by
    obtain ⟨t₂, ⟨ht₂_mem, ht₂_eq, _, _⟩, _⟩ :=
      recoveryTime_eq_unique_root G hint hmean hnuk hkn
    exact ⟨t₂, ht₂_mem.1, (recovery_le_iff G hint hmean (hnuk.trans hkn) t₂).mpr ht₂_eq.le⟩
  have hsub : S₂ ⊆ S₁ := by
    intro t ht
    refine ⟨ht.1, (recovery_le_iff G hint hmean (hnu.trans_lt (hnuk.trans hkn)) t).mpr ?_⟩
    have hle₂ : excessCcdf G t ≤ (k - nu₂) / (n - nu₂) :=
      (recovery_le_iff G hint hmean (hnuk.trans hkn) t).mp ht.2
    have hratio : (k - nu₂) / (n - nu₂) ≤ (k - nu₁) / (n - nu₁) := by
      rcases eq_or_lt_of_le hnu with rfl | hlt
      · exact le_rfl
      · exact (recovery_ratio_strictAnti_nu hlt hnuk hkn).le
    exact hle₂.trans hratio
  exact csInf_le_csInf ⟨0, fun _ ht => ht.1⟩ hne₂ hsub

/-- Terminated-arrival recovery corollary (Appendix B, `main.tex:539`): pausing arrivals ($\nu = 0$)
reduces recovery time ($\beta_{n,k}(0) \le \beta_{n,k}(\nu)$) and satisfies
$G_e^c(\beta_{n,k}(0)) = k / n$. -/
theorem recoveryTime_terminated_le (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    (hint : Integrable (fun u : ℝ≥0 => (u : ℝ)) G) (hmean : 0 < serviceMean G)
    {nu k n : ℝ} (hnu : 0 ≤ nu) (hnuk : nu < k) (hkn : k < n) :
    recoveryTime G 0 k n ≤ recoveryTime G nu k n ∧
      excessCcdf G (recoveryTime G 0 k n) = k / n := by
  refine ⟨recoveryTime_mono_nu G hint hmean hnu hnuk hkn, ?_⟩
  obtain ⟨t₀, ⟨_, ht₀_eq, hrec₀, _⟩, _⟩ :=
    recoveryTime_eq_unique_root G hint hmean (hnu.trans_lt hnuk) hkn
  rw [hrec₀, ht₀_eq, sub_zero, sub_zero]

/-- Restarted-arrival recovery equation (Appendix B, `main.tex:538-539`): after turning arrivals
back on at level $k$ with target level $j$ satisfying $\nu < j < k$, the subsequent recovery
time `recoveryTime G nu j k` is the unique positive root of
$G_e^c(t) = (j - \nu)/(k - \nu)$. -/
theorem recoveryTime_restarted_spec (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    (hint : Integrable (fun u : ℝ≥0 => (u : ℝ)) G) (hmean : 0 < serviceMean G)
    {nu j k : ℝ} (hnuj : nu < j) (hjk : j < k) :
    0 < recoveryTime G nu j k ∧
      excessCcdf G (recoveryTime G nu j k) = (j - nu) / (k - nu) ∧
      ∃! t : ℝ, 0 < t ∧ excessCcdf G t = (j - nu) / (k - nu) := by
  obtain ⟨tstar, ⟨htstar_mem, htstar_eq, hrec, _⟩, _⟩ :=
    recoveryTime_eq_unique_root G hint hmean hnuj hjk
  have hr_pos : 0 < (j - nu) / (k - nu) :=
    div_pos (sub_pos.mpr hnuj) (sub_pos.mpr (hnuj.trans hjk))
  have htstar_pos : 0 < tstar := lt_of_le_of_ne htstar_mem.1 fun h0 => by
    rw [← h0, excessCcdf_zero G hint hmean] at htstar_eq
    exact ((div_lt_one (sub_pos.mpr (hnuj.trans hjk))).mpr (sub_lt_sub_right hjk nu)).ne'
      htstar_eq
  refine ⟨?_, ?_, tstar, ⟨htstar_pos, htstar_eq⟩, fun t ⟨ht, heq⟩ => ?_⟩
  · rw [hrec]; exact htstar_pos
  · rw [hrec, htstar_eq]
  · exact (strictAntiOn_excessCcdf_pos G hint hmean).injOn
      ⟨ht.le, heq ▸ hr_pos⟩ htstar_mem (heq.trans htstar_eq.symm)

/-- Example B.2 (`\label{ex:pareto_recovery}`, line 542), positivity: for
$G \sim Pa(\theta, \alpha)$ with $\theta > 0$, $\alpha > 1$, and $\nu < k < n$, the explicit
recovery time $t = (\theta^{\alpha - 1}(n - \nu)/(k - \nu))^{1/(\alpha - 1)} - \theta$ is
strictly positive. -/
theorem pareto_recovery_time_pos {θ α nu k n : ℝ}
    (hθ : 0 < θ) (hα : 1 < α) (hnuk : nu < k) (hkn : k < n) :
    0 < (θ ^ (α - 1) * (n - nu) / (k - nu)) ^ (1 / (α - 1)) - θ := by
  have ha : 0 < α - 1 := sub_pos.mpr hα
  have hpow_pos : 0 < θ ^ (α - 1) := Real.rpow_pos_of_pos hθ (α - 1)
  have hbase : θ ^ (α - 1) < θ ^ (α - 1) * (n - nu) / (k - nu) := by
    rw [mul_div_assoc]
    exact lt_mul_of_one_lt_right hpow_pos ((one_lt_div (sub_pos.mpr hnuk)).mpr (by linarith))
  have hrpow := Real.rpow_lt_rpow hpow_pos.le hbase (one_div_pos.mpr ha)
  rw [one_div, Real.rpow_rpow_inv hθ.le ha.ne', ← one_div] at hrpow
  linarith

/-- Example B.2 (`\label{ex:pareto_recovery}`, line 542), recovery equation: for
$t = (\theta^{\alpha - 1}(n - \nu)/(k - \nu))^{1/(\alpha - 1)} - \theta$,
$G_e^c(t) = \theta^{\alpha - 1}(t + \theta)^{1 - \alpha} = (k - \nu)/(n - \nu)$. -/
theorem pareto_recovery_time_spec {θ α nu k n : ℝ}
    (hθ : 0 < θ) (hα : 1 < α) (hnuk : nu < k) (hkn : k < n) :
    let t := (θ ^ (α - 1) * (n - nu) / (k - nu)) ^ (1 / (α - 1)) - θ
    θ ^ (α - 1) * (t + θ) ^ (1 - α) = (k - nu) / (n - nu) := by
  dsimp only
  have ha : 0 < α - 1 := sub_pos.mpr hα
  have hpow_pos : 0 < θ ^ (α - 1) := Real.rpow_pos_of_pos hθ (α - 1)
  have hbase_pos : 0 < θ ^ (α - 1) * (n - nu) / (k - nu) :=
    div_pos (mul_pos hpow_pos (sub_pos.mpr (hnuk.trans hkn))) (sub_pos.mpr hnuk)
  rw [show (θ ^ (α - 1) * (n - nu) / (k - nu)) ^ (1 / (α - 1)) - θ + θ =
      (θ ^ (α - 1) * (n - nu) / (k - nu)) ^ (1 / (α - 1)) by ring,
    ← Real.rpow_mul hbase_pos.le,
    show (1 / (α - 1)) * (1 - α) = -1 by field_simp [ha.ne']; ring,
    Real.rpow_neg_one]
  field_simp [hpow_pos.ne', (sub_pos.mpr hnuk).ne', (sub_pos.mpr (hnuk.trans hkn)).ne']

/-- Example B.2 (`\label{ex:pareto_recovery}`, line 542): for $G = Pa(\theta, \alpha)$ with
$\theta > 0$, $\alpha > 1$, and $\nu < k < n$, the recovery time is
$\beta_{n,k} = (\theta^{\alpha - 1}(n - \nu)/(k - \nu))^{1/(\alpha - 1)} - \theta$. -/
theorem recoveryTime_lomaxMeasure {θ α nu k n : ℝ}
    (hθ : 0 < θ) (hα : 1 < α) (hnuk : nu < k) (hkn : k < n) :
    recoveryTime (lomaxMeasure θ α) nu k n =
      (θ ^ (α - 1) * (n - nu) / (k - nu)) ^ (1 / (α - 1)) - θ := by
  have hα0 : 0 < α := by linarith
  let _ : IsProbabilityMeasure (lomaxMeasure θ α) := isProbabilityMeasure_lomaxMeasure hθ hα0
  have hmean_eq : serviceMean (lomaxMeasure θ α) = θ / (α - 1) := lomax_serviceMean hθ hα
  have hmean : 0 < serviceMean (lomaxMeasure θ α) := by
    rw [hmean_eq]; exact div_pos hθ (sub_pos.mpr hα)
  have hint : Integrable (fun u : ℝ≥0 => (u : ℝ)) (lomaxMeasure θ α) := by
    by_contra h
    rw [serviceMean_def, integral_undef h] at hmean_eq
    exact (div_pos hθ (sub_pos.mpr hα)).ne' hmean_eq.symm
  set t : ℝ := (θ ^ (α - 1) * (n - nu) / (k - nu)) ^ (1 / (α - 1)) - θ
  have ht_pos : 0 < t := pareto_recovery_time_pos hθ hα hnuk hkn
  have ht_ccdf : excessCcdf (lomaxMeasure θ α) t = (k - nu) / (n - nu) :=
    (lomax_excessCcdf hθ hα ht_pos.le).trans (pareto_recovery_time_spec hθ hα hnuk hkn)
  have ht_ccdf_pos : 0 < excessCcdf (lomaxMeasure θ α) t :=
    ht_ccdf ▸ div_pos (sub_pos.mpr hnuk) (sub_pos.mpr (hnuk.trans hkn))
  obtain ⟨tstar, ⟨htstar_mem, htstar_eq, hrec, _⟩, _⟩ :=
    recoveryTime_eq_unique_root (lomaxMeasure θ α) hint hmean hnuk hkn
  have ht_eq : t = tstar :=
    (strictAntiOn_excessCcdf_pos (lomaxMeasure θ α) hint hmean).injOn
      ⟨ht_pos.le, ht_ccdf_pos⟩ htstar_mem (ht_ccdf.trans htstar_eq.symm)
  exact hrec.trans ht_eq.symm

/-- Mean recovery time wired directly to the marked PRM conditional expectation (Appendix B,
Eq. 21 `\label{meanrecoverydefn}`): for $\lambda_0 > 0$,
$\beta_{n,k} = \inf \{t \ge 0 : \mathbb{E}[Q(\tau + t) \mid Q(\tau) = n] \le k\}$. -/
theorem recoveryTime_observed_cond_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ × ℝ≥0)} {lam0 : ℝ≥0} (hlam0 : 0 < lam0)
    {G : Measure ℝ≥0} [IsProbabilityMeasure G]
    (hint : Integrable (fun u : ℝ≥0 => (u : ℝ)) G) (hmean : 0 < serviceMean G)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N
      (arrivalServiceIntensity (fun _ => lam0) G)) (τ : ℝ) (n : ℕ) (k : ℝ) :
    recoveryTime G ((lam0 : ℝ) * serviceMean G) k n =
      sInf {t : ℝ | 0 ≤ t ∧
        ∫ ω, (queueCount N (τ + t) ω : ℝ) ∂(P[|{ω | queueCount N τ ω = n}]) ≤ k} := by
  rw [recoveryTime_def]; congr 1; ext t
  refine and_congr_right fun ht => ?_
  rw [steadyState_observed_cond_mean hlam0 hint hmean hN τ t ht
    (arrivalServiceIntensity_busyRegion_lt_top_of_bounded
      (fun _ => lam0) measurable_const ⟨(lam0 : ℝ), fun _ => le_rfl⟩ G hint τ)
    (arrivalServiceIntensity_region5_lt_top_of_bounded
      (fun _ => lam0) measurable_const G τ t ⟨(lam0 : ℝ), fun _ _ => le_rfl⟩) n]

/-- Non-vacuity witness for steady-state congestion recovery wired to a marked PRM (Appendix B,
Eqs. 20--22, Example B.2): for $G = Pa(3, 2)$, $\lambda_0 = 1$ ($\nu = 3$), $k = 5$, and
$Q(0) = 11$, we have $\beta_{11,5} = 9$, $\mathbb{P}[Q(0) = 11] > 0$, and
$\mathbb{E}[Q(0 + 9) \mid Q(0) = 11] = 5$. -/
theorem recoveryTime_steadyState_nonvacuity_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : Ω → Measure (ℝ × ℝ≥0)),
      let G : Measure ℝ≥0 := lomaxMeasure 3 2
      let lam0 : ℝ≥0 := 1
      IsProbabilityMeasure P ∧ IsProbabilityMeasure G ∧
      Integrable (fun u : ℝ≥0 => (u : ℝ)) G ∧ serviceMean G = 3 ∧
      TauCeti.Probability.IsPoissonRandomMeasure P N
        (arrivalServiceIntensity (fun _ => lam0) G) ∧
      recoveryTime G 3 5 11 = 9 ∧ 0 < P {ω | queueCount N 0 ω = 11} ∧
      ∫ ω, (queueCount N (0 + 9) ω : ℝ) ∂(P[|{ω | queueCount N 0 ω = 11}]) = 5 := by
  let G : Measure ℝ≥0 := lomaxMeasure 3 2; let lam0 : ℝ≥0 := 1
  have hprobG : IsProbabilityMeasure G :=
    isProbabilityMeasure_lomaxMeasure (by norm_num) (by norm_num)
  have hmean_eq : serviceMean G = 3 := by
    rw [lomax_serviceMean (by norm_num : (0 : ℝ) < 3) (by norm_num : (1 : ℝ) < 2)]; norm_num
  have hint : Integrable (fun u : ℝ≥0 => (u : ℝ)) G := by
    by_contra h; rw [serviceMean_def, integral_undef h] at hmean_eq; norm_num at hmean_eq
  have : SigmaFinite (arrivalServiceIntensity (fun _ : ℝ => lam0) G) := by
    have := sigmaFinite_arrivalIntensityMeasure (fun _ : ℝ => lam0)
    rw [arrivalServiceIntensity_def]; infer_instance
  let P := (arrivalServiceIntensity (fun _ : ℝ => lam0) G).poissonLaw
  let N : Measure (ℝ × ℝ≥0) → Measure (ℝ × ℝ≥0) := id
  have hN := isPoissonRandomMeasure_poissonLaw (arrivalServiceIntensity (fun _ : ℝ => lam0) G)
  have hrec : recoveryTime G 3 5 11 = 9 := by
    rw [recoveryTime_lomaxMeasure (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
  have hfin : arrivalServiceIntensity (fun _ => lam0) G (busyRegion 0) < ∞ :=
    arrivalServiceIntensity_lomax_busyRegion_lt_top lam0 (by norm_num) (by norm_num) 0
  have hpos : 0 < arrivalServiceIntensity (fun _ => lam0) G (busyRegion 0) :=
    arrivalServiceIntensity_lomax_busyRegion_pos zero_lt_one (by norm_num) (by norm_num) 0
  have hPpos : 0 < P {ω | queueCount N 0 ω = 11} := by
    have hlaw : HasLaw (queueCount N 0)
        (poissonMeasure (arrivalServiceIntensity (fun _ => lam0) G (busyRegion 0)).toNNReal) P :=
      hN.hasLaw_natFloor (measurableSet_busyRegion 0) hfin
    have hqm : Measurable (queueCount N 0) := Nat.measurable_floor.comp
      (ENNReal.measurable_toNNReal.comp
        ((Measure.measurable_coe (measurableSet_busyRegion 0)).comp hN.measurable))
    rw [pos_iff_ne_zero, ← show (queueCount N 0) ⁻¹' {11} = {ω | queueCount N 0 ω = 11} from rfl,
      ← Measure.map_apply hqm (measurableSet_singleton 11), hlaw.map_eq,
      poissonMeasure_singleton_ne_zero_iff]
    exact Or.inl (ENNReal.toNNReal_pos hpos.ne' hfin.ne).ne'
  have hcond :
      ∫ ω, (queueCount N (0 + 9) ω : ℝ) ∂(P[|{ω | queueCount N 0 ω = 11}]) = 5 := by
    have hprobGe := isProbabilityMeasure_equilibriumExcessLaw G hint (by linarith)
    have hccdf9 : excessCcdf G 9 = 1 / 4 := by
      rw [lomax_excessCcdf (by norm_num : (0 : ℝ) < 3) (by norm_num : (1 : ℝ) < 2) (by norm_num)]
      norm_num
    rw [steadyState_observed_cond_mean zero_lt_one hint (by linarith) hN 0 9 (by norm_num) hfin
      (arrivalServiceIntensity_region5_lt_top_of_bounded (fun _ => lam0) measurable_const G 0 9
        ⟨1, fun _ _ => le_rfl⟩) 11, hmean_eq,
      show excessCdf G 9 = 3 / 4 by linarith [excessCdf_add_excessCcdf G 9], hccdf9]; norm_num
  exact ⟨_, inferInstance, P, N, hN.isProbabilityMeasure, hprobG, hint,
    hmean_eq, hN, hrec, hPpos, hcond⟩

/-! ### 2. Service-Distribution Change-Point Policy Model (Section 4.2, Example 4.3) -/

/-- Expected occupancy $m(\tau + \delta)$ at time $\tau + \delta$ of an
$M_t/G^o, G^\nu/\infty$ change-point queue that switches service distribution from $G^o$ to
$G^\nu$ at time $\tau$ (Section 4.2, Example 4.3). -/
noncomputable def changePointMean (lam : ℝ → ℝ≥0) (Go Gnu : Measure ℝ≥0) (τ δ : ℝ) : ℝ :=
  meanOccupancy (pastCut τ lam) Go (τ + δ) + meanOccupancy (futureCut τ lam) Gnu (τ + δ)

/-- Definition lemma for `changePointMean`. -/
theorem changePointMean_def (lam : ℝ → ℝ≥0) (Go Gnu : Measure ℝ≥0) (τ δ : ℝ) :
    changePointMean lam Go Gnu τ δ =
      meanOccupancy (pastCut τ lam) Go (τ + δ) + meanOccupancy (futureCut τ lam) Gnu (τ + δ) := rfl

/-- Change-point mean occupancy formula (Section 4.2, Example 4.3, line 403): when the arrival
rate prior to $\tau$ is constant ($\lambda(t) = \lambda_0$ for $t < \tau$),
$m(\tau + \delta) = \lambda_0 \mathbb{E}[S^o] G_e^{o,c}(\delta) + \check{m}_\nu(\tau + \delta)$. -/
theorem changePointMean_eq_of_const_past (lam : ℝ → ℝ≥0) (lam0 : ℝ≥0) (τ : ℝ)
    (hpast : ∀ t : ℝ, t < τ → lam t = lam0) (Go Gnu : Measure ℝ≥0) [IsProbabilityMeasure Go]
    (hintGo : Integrable (fun u : ℝ≥0 => (u : ℝ)) Go) (hmeanGo : 0 < serviceMean Go)
    (δ : ℝ) :
    changePointMean lam Go Gnu τ δ =
      ((lam0 : ℝ) * serviceMean Go) * excessCcdf Go δ + futureMeanOccupancy lam Gnu τ δ := by
  have : IsProbabilityMeasure Go.equilibriumExcessLaw :=
    isProbabilityMeasure_equilibriumExcessLaw Go hintGo hmeanGo
  rw [changePointMean_def, meanOccupancy_eq_integral_excess _ Go hmeanGo (τ + δ),
    futureMeanOccupancy_def]
  congr 1
  have hfn : (fun s : ℝ => (pastCut τ lam (τ + δ - s) : ℝ)) =
      (Ioi δ).indicator (fun _ : ℝ => (lam0 : ℝ)) := by
    ext s
    by_cases hs : δ < s
    · have hlt : τ + δ - s < τ := by linarith
      simp [hs, hlt, hpast _ hlt]
    · simp [hs, show τ ≤ τ + δ - s by linarith]
  rw [hfn, integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_comm,
    excessCcdf_def]
  ring

private theorem meanOccupancy_nonneg (lam : ℝ → ℝ≥0) (G : Measure ℝ≥0) (t : ℝ) :
    0 ≤ meanOccupancy lam G t :=
  setIntegral_nonneg measurableSet_Iic fun u _ =>
    mul_nonneg (lam u).coe_nonneg (serviceCcdf_nonneg G _)

/-- General change-point mean occupancy factorization (Section 4.2, Example 4.3, line 403): for
$\delta \ge 0$ and $\nu_{\tau,\hat{\lambda}} > 0$,
$m(\tau + \delta) = \nu_{\tau,\hat{\lambda}} G_{\tau,\hat{\lambda}}^c(\delta) +
\check{m}_\nu(\tau + \delta)$. -/
theorem changePointMean_eq_general (lam : ℝ → ℝ≥0) (Go Gnu : Measure ℝ≥0) (τ : ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hnu : 0 < remainingIntensity (pastCut τ lam) Go τ) :
    changePointMean lam Go Gnu τ δ =
      remainingIntensity (pastCut τ lam) Go τ *
          remainingServiceCcdf (pastCut τ lam) Go τ δ +
        futureMeanOccupancy lam Gnu τ δ := by
  rw [changePointMean_def, futureMeanOccupancy_def, remainingServiceCcdf_def,
    mul_inv_cancel_left₀ hnu.ne', meanOccupancy_def]
  congr 1
  have hind : (Iic (τ + δ)).indicator
      (fun u : ℝ => (pastCut τ lam u : ℝ) * serviceCcdf Go (τ + δ - u)) =
      (Iic τ).indicator (fun u : ℝ => (pastCut τ lam u : ℝ) * serviceCcdf Go (τ + δ - u)) := by
    ext u
    by_cases hut : u ≤ τ
    · simp [hut, show u ≤ τ + δ by linarith]
    · simp [hut, le_of_not_ge hut]
  rw [← integral_indicator measurableSet_Iic, hind, integral_indicator measurableSet_Iic]

/-- Change-point Poisson queue-length distribution (Section 4.2, Example 4.3, line 403): when
the pre-$\tau$ process $N_o$ and post-$\tau$ process $N_\nu$ are independent Poisson random
measures with intensities $\hat{\lambda}(u)\,du \otimes G^o(dv)$ and
$\check{\lambda}(u)\,du \otimes G^\nu(dv)$ having finite occupancy means at $\tau + \delta$, the
total occupancy $Q_o(\tau + \delta) + Q_\nu(\tau + \delta)$ has law
$\mathrm{Po}(m(\tau + \delta))$. -/
theorem changePoint_hasLaw_poissonMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N_o N_nu : Ω → Measure (ℝ × ℝ≥0)} {lam : ℝ → ℝ≥0} (hlam : Measurable lam)
    {Go Gnu : Measure ℝ≥0} [IsProbabilityMeasure Go] [IsProbabilityMeasure Gnu]
    (τ δ : ℝ) (hIndep : IndepFun N_o N_nu P)
    (hNo : TauCeti.Probability.IsPoissonRandomMeasure P N_o
      (arrivalServiceIntensity (pastCut τ lam) Go))
    (hNnu : TauCeti.Probability.IsPoissonRandomMeasure P N_nu
      (arrivalServiceIntensity (futureCut τ lam) Gnu))
    (hfino : arrivalServiceIntensity (pastCut τ lam) Go (busyRegion (τ + δ)) < ∞)
    (hfinnu : arrivalServiceIntensity (futureCut τ lam) Gnu (busyRegion (τ + δ)) < ∞) :
    HasLaw (fun ω => queueCount N_o (τ + δ) ω + queueCount N_nu (τ + δ) ω)
      (poissonMeasure (changePointMean lam Go Gnu τ δ).toNNReal) P := by
  have hLo := queueCount_hasLaw_poissonMeasure_meanOccupancy
    (measurable_pastCut τ hlam) hNo (τ + δ) hfino
  have hLnu := queueCount_hasLaw_poissonMeasure_meanOccupancy
    (measurable_futureCut τ hlam) hNnu (τ + δ) hfinnu
  have hφ : Measurable (fun μ : Measure (ℝ × ℝ≥0) => ⌊(μ (busyRegion (τ + δ))).toNNReal⌋₊) :=
    Measurable.comp Nat.measurable_floor
      (ENNReal.measurable_toNNReal.comp (Measure.measurable_coe (measurableSet_busyRegion (τ + δ))))
  have hind_q : IndepFun (queueCount N_o (τ + δ)) (queueCount N_nu (τ + δ)) P :=
    hIndep.comp hφ hφ
  have hadd := hind_q.hasLaw_add hLo hLnu
  rw [poissonMeasure_conv_poissonMeasure,
    ← Real.toNNReal_add (meanOccupancy_nonneg _ _ _) (meanOccupancy_nonneg _ _ _),
    ← changePointMean_def] at hadd
  exact hadd

private theorem restrict_arrivalServiceIntensity_add_left
    (f₁ f₂ : ℝ → ℝ≥0) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (G₁ G₂ : Measure ℝ≥0) [IsProbabilityMeasure G₁] [IsProbabilityMeasure G₂]
    {s : Set ℝ} (hs : MeasurableSet s) (h1 : ∀ u ∉ s, f₁ u = 0) (h2 : ∀ u ∈ s, f₂ u = 0) :
    (arrivalServiceIntensity f₁ G₁ + arrivalServiceIntensity f₂ G₂).restrict (s ×ˢ univ) =
      arrivalServiceIntensity f₁ G₁ := by
  have hμ : ∀ (f : ℝ → ℝ≥0) (hf : Measurable f) (G : Measure ℝ≥0) [IsProbabilityMeasure G]
      (B : Set (ℝ × ℝ≥0)) (hB : MeasurableSet B),
      arrivalServiceIntensity f G B = ∫⁻ u : ℝ, (f u : ℝ≥0∞) * G (Prod.mk u ⁻¹' B) :=
    fun f hf G _ B hB => by
      have := sigmaFinite_arrivalIntensityMeasure f
      rw [arrivalServiceIntensity_def, Measure.prod_apply hB, arrivalIntensityMeasure_def,
        lintegral_withDensity_eq_lintegral_mul₀ (f := fun u : ℝ => (f u : ℝ≥0∞))
          (measurable_coe_nnreal_ennreal.comp hf).aemeasurable
          (measurable_measure_prodMk_left hB).aemeasurable]; rfl
  ext A hA
  have hA' := hA.inter (hs.prod MeasurableSet.univ)
  have hm1 : Measurable (fun u : ℝ => (f₁ u : ℝ≥0∞) * G₁ (Prod.mk u ⁻¹' (A ∩ (s ×ˢ univ)))) :=
    (measurable_coe_nnreal_ennreal.comp hf₁).mul (measurable_measure_prodMk_left hA')
  rw [Measure.restrict_apply hA, add_apply, hμ f₁ hf₁ G₁ _ hA', hμ f₂ hf₂ G₂ _ hA',
    hμ f₁ hf₁ G₁ A hA, ← lintegral_add_left hm1]
  refine lintegral_congr fun u => ?_
  by_cases hu : u ∈ s
  · rw [show Prod.mk u ⁻¹' (A ∩ (s ×ˢ (univ : Set ℝ≥0))) = Prod.mk u ⁻¹' A by ext v; simp [hu],
      h2 u hu, ENNReal.coe_zero, zero_mul, add_zero]
  · simp [show Prod.mk u ⁻¹' (A ∩ (s ×ˢ (univ : Set ℝ≥0))) = ∅ by ext v; simp [hu], h1 u hu]

/-- Single marked PRM formulation of the change-point policy model (Section 4.2, Example 4.3
`\label{ex:policymod}`, line 403): a single PRM $N$ with combined intensity
$\hat{\lambda}(u)\,du \otimes G^o(dv) + \check{\lambda}(u)\,du \otimes G^\nu(dv)$ finite on
`busyRegion (τ + δ)` satisfies $Q(\tau + \delta) \sim \mathrm{Po}(m(\tau + \delta))$. -/
theorem changePoint_hasLaw_poissonMeasure_single {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ × ℝ≥0)} {lam : ℝ → ℝ≥0} (hlam : Measurable lam)
    {Go Gnu : Measure ℝ≥0} [IsProbabilityMeasure Go] [IsProbabilityMeasure Gnu]
    (τ δ : ℝ)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N
      (arrivalServiceIntensity (pastCut τ lam) Go +
        arrivalServiceIntensity (futureCut τ lam) Gnu))
    (hfin : (arrivalServiceIntensity (pastCut τ lam) Go +
      arrivalServiceIntensity (futureCut τ lam) Gnu) (busyRegion (τ + δ)) < ∞) :
    HasLaw (queueCount N (τ + δ))
      (poissonMeasure (changePointMean lam Go Gnu τ δ).toNNReal) P := by
  let So : Set (ℝ × ℝ≥0) := Iio τ ×ˢ univ; let Snu : Set (ℝ × ℝ≥0) := Ici τ ×ˢ univ
  have hSo : MeasurableSet So := measurableSet_Iio.prod MeasurableSet.univ
  have hSnu : MeasurableSet Snu := measurableSet_Ici.prod MeasurableSet.univ
  have hDisj : Disjoint So Snu := Set.disjoint_left.mpr fun p h1 h2 => not_le.mpr h1.1 h2.1
  let No := fun ω => (N ω).restrict So; let Nnu := fun ω => (N ω).restrict Snu
  have hNo : IsPoissonRandomMeasure P No (arrivalServiceIntensity (pastCut τ lam) Go) :=
    (restrict_arrivalServiceIntensity_add_left (pastCut τ lam) (futureCut τ lam)
      (measurable_pastCut τ hlam) (measurable_futureCut τ hlam) Go Gnu measurableSet_Iio
      (fun u hu => pastCut_of_ge _ (le_of_not_gt hu)) (fun u hu => futureCut_of_lt _ hu)) ▸
      hN.restrict hSo
  have hNnu : IsPoissonRandomMeasure P Nnu (arrivalServiceIntensity (futureCut τ lam) Gnu) :=
    (add_comm (arrivalServiceIntensity (pastCut τ lam) Go) _ ▸
      restrict_arrivalServiceIntensity_add_left (futureCut τ lam) (pastCut τ lam)
        (measurable_futureCut τ hlam) (measurable_pastCut τ hlam) Gnu Go measurableSet_Ici
        (fun u hu => futureCut_of_lt _ (lt_of_not_ge hu)) (fun u hu => pastCut_of_ge _ hu)) ▸
      hN.restrict hSnu
  have hfino : arrivalServiceIntensity (pastCut τ lam) Go (busyRegion (τ + δ)) < ∞ :=
    lt_of_le_of_lt le_self_add hfin
  have hfinnu : arrivalServiceIntensity (futureCut τ lam) Gnu (busyRegion (τ + δ)) < ∞ :=
    lt_of_le_of_lt le_add_self hfin
  have hB := measurableSet_busyRegion (τ + δ)
  have hae : queueCount N (τ + δ) =ᵐ[P]
      fun ω => queueCount No (τ + δ) ω + queueCount Nnu (τ + δ) ω := by
    filter_upwards [hNo.ae_natCast_natFloor_eq hB hfino,
      hNnu.ae_natCast_natFloor_eq hB hfinnu] with ω ho hnu
    have hpart : busyRegion (τ + δ) =
        (busyRegion (τ + δ) ∩ So) ∪ (busyRegion (τ + δ) ∩ Snu) := by
      rw [← inter_union_distrib_left,
        show So ∪ Snu = univ by ext p; simp [So, Snu, lt_or_ge], inter_univ]
    have hsum : N ω (busyRegion (τ + δ)) =
        ((queueCount No (τ + δ) ω + queueCount Nnu (τ + δ) ω : ℕ) : ℝ≥0∞) := by
      rw [hpart, measure_union (Disjoint.mono inter_subset_right inter_subset_right hDisj)
        (hB.inter hSnu), ← Measure.restrict_apply hB, ← Measure.restrict_apply hB,
        ← ho, ← hnu, Nat.cast_add]; rfl
    rw [queueCount_apply, hsum, ENNReal.toNNReal_natCast, Nat.floor_natCast]
  exact (changePoint_hasLaw_poissonMeasure hlam τ δ
    (hN.indepFun_restrict hSo hSnu hDisj) hNo hNnu hfino hfinnu).congr hae

private theorem serviceCcdf_dirac (c : ℝ≥0) (x : ℝ) :
    serviceCcdf (Measure.dirac c) x = if x < (c : ℝ) then 1 else 0 := by
  by_cases hx0 : 0 ≤ x
  · rw [serviceCcdf_of_nonneg _ hx0, measureReal_def, Measure.dirac_apply' _ measurableSet_Ioi]
    by_cases hxc : x < (c : ℝ)
    · have hm : c ∈ Ioi x.toNNReal := by
        rw [mem_Ioi, ← NNReal.coe_lt_coe, Real.coe_toNNReal x hx0]; exact hxc
      simp [hxc, hm]
    · have hm : c ∉ Ioi x.toNNReal := by
        rw [mem_Ioi, ← NNReal.coe_lt_coe, Real.coe_toNNReal x hx0]; exact hxc
      simp [hxc, hm]
  · push Not at hx0
    rw [serviceCcdf_eq_one_of_neg _ hx0,
      ite_eq_left_iff.mpr fun h => absurd (lt_of_lt_of_le hx0 c.coe_nonneg) h]

private theorem setIntegral_Ioo_one_sub {a b : ℝ} (hab : a ≤ b) :
    ∫ u in Ioo a b, (1 - u : ℝ) = (b - a) - (b ^ 2 - a ^ 2) / 2 := by
  have h2 : IntervalIntegrable (fun u : ℝ => u) volume a b :=
    continuous_id.intervalIntegrable a b
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable a b) h2,
    intervalIntegral.integral_const, integral_id, smul_eq_mul, mul_one]

private theorem meanOccupancy_pastCut_dirac_one (lam : ℝ → ℝ≥0) (g : ℝ → ℝ)
    {c : ℝ} (hc0 : 0 ≤ c) (hg : ∀ u, u < 0 → (lam u : ℝ) = g u) :
    meanOccupancy (pastCut 0 lam) (Measure.dirac 1) c = ∫ u in Ioo (c - 1) 0, g u := by
  rw [meanOccupancy_def]
  have heq : EqOn (fun u : ℝ => (pastCut 0 lam u : ℝ) * serviceCcdf (Measure.dirac 1) (c - u))
      ((Ioo (c - 1) 0).indicator g) (Iic c) := by
    intro u _
    dsimp only
    by_cases hu0 : u < 0
    · rw [pastCut_of_lt _ hu0, hg u hu0, serviceCcdf_dirac, NNReal.coe_one]
      by_cases hu1 : c - 1 < u
      · rw [ite_eq_left_iff.mpr (fun h => absurd (by linarith) h),
          mul_one, indicator_of_mem (show u ∈ Ioo (c - 1) 0 from ⟨hu1, hu0⟩)]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h (by linarith)),
          mul_zero, indicator_of_notMem (show u ∉ Ioo (c - 1) 0 from fun h => hu1 h.1)]
    · rw [pastCut_of_ge _ (le_of_not_gt hu0), NNReal.coe_zero, zero_mul,
        indicator_of_notMem (show u ∉ Ioo (c - 1) 0 from fun h => hu0 h.2)]
  have hinter : Iic c ∩ Ioo (c - 1) 0 = Ioo (c - 1) 0 :=
    inter_eq_right.mpr fun _ h => h.2.le.trans hc0
  rw [setIntegral_congr_fun measurableSet_Iic heq, setIntegral_indicator measurableSet_Ioo,
    hinter]

/-- Non-constant pre-$\tau$ arrival counterexample to the constant-past formula in Example 4.3
(`main.tex:403`): for linear arrival rate $\lambda(t) = (1 - t)^+$ and $G^o = G^\nu = \delta_1$
at $\tau = 0$, $\delta = 1/2$, we have $\hat{m}(0) = 3/2$, $G_e^{o,c}(1/2) = 1/2$,
$\check{m}(1/2) = 3/8$, and
$m(1/2) = 1 \ne 9/8 = \hat{m}(0) G_e^{o,c}(1/2) + \check{m}(1/2)$. -/
theorem changePointMean_ne_const_formula_of_linear :
    let lam : ℝ → ℝ≥0 := fun t => (1 - t).toNNReal
    let Go : Measure ℝ≥0 := Measure.dirac 1
    let Gnu : Measure ℝ≥0 := Measure.dirac 1
    IsProbabilityMeasure Go ∧ IsProbabilityMeasure Gnu ∧ Measurable lam ∧
    Integrable (fun u : ℝ≥0 => (u : ℝ)) Go ∧ 0 < serviceMean Go ∧
    meanOccupancy (pastCut 0 lam) Go 0 = 3 / 2 ∧
    excessCcdf Go (1 / 2) = 1 / 2 ∧
    futureMeanOccupancy lam Gnu 0 (1 / 2) = 3 / 8 ∧
    changePointMean lam Go Gnu 0 (1 / 2) = 1 ∧
    changePointMean lam Go Gnu 0 (1 / 2) ≠
      meanOccupancy (pastCut 0 lam) Go 0 * excessCcdf Go (1 / 2) +
        futureMeanOccupancy lam Gnu 0 (1 / 2) := by
  dsimp only
  set lam : ℝ → ℝ≥0 := fun t => (1 - t).toNNReal
  set Go : Measure ℝ≥0 := Measure.dirac 1
  have hprob : IsProbabilityMeasure Go := Measure.dirac.isProbabilityMeasure
  have hlam : Measurable lam := (measurable_const.sub measurable_id).real_toNNReal
  have hint : Integrable (fun u : ℝ≥0 => (u : ℝ)) Go := integrable_dirac (by simp)
  have hmean1 : serviceMean Go = 1 := by
    rw [serviceMean_def, integral_dirac (fun u : ℝ≥0 => (u : ℝ)) 1, NNReal.coe_one]
  have hpast0 : meanOccupancy (pastCut 0 lam) Go 0 = 3 / 2 := by
    rw [meanOccupancy_pastCut_dirac_one lam (fun u => 1 - u) le_rfl
      (fun u hu => Real.coe_toNNReal _ (by linarith)), zero_sub,
      setIntegral_Ioo_one_sub (by norm_num)]; norm_num
  have hexcess : excessCcdf Go (1 / 2) = 1 / 2 := by
    rw [excessCcdf_eq_integral_Ioi _ (by norm_num : (0 : ℝ) ≤ 1 / 2), hmean1, inv_one, one_mul]
    have heq : EqOn (serviceCcdf Go)
        ((Ioo (1 / 2 : ℝ) 1).indicator (fun _ : ℝ => (1 : ℝ))) (Ioi (1 / 2)) := by
      intro u hu
      rw [serviceCcdf_dirac, NNReal.coe_one]
      by_cases hu1 : u < 1
      · rw [ite_eq_left_iff.mpr (fun h => absurd hu1 h),
          indicator_of_mem (show u ∈ Ioo (1 / 2 : ℝ) 1 from ⟨hu, hu1⟩)]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hu1),
          indicator_of_notMem (show u ∉ Ioo (1 / 2 : ℝ) 1 from fun h => hu1 h.2)]
    have hinter : Ioi (1 / 2 : ℝ) ∩ Ioo (1 / 2 : ℝ) 1 = Ioo (1 / 2 : ℝ) 1 :=
      inter_eq_right.mpr fun _ h => h.1
    rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioo,
      hinter, setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioo]
    norm_num
  have hpast_half : meanOccupancy (pastCut 0 lam) Go (1 / 2) = 5 / 8 := by
    rw [meanOccupancy_pastCut_dirac_one lam (fun u => 1 - u) (by norm_num)
      (fun u hu => Real.coe_toNNReal _ (by linarith)), setIntegral_Ioo_one_sub (by norm_num)]
    norm_num
  have hfut_half : futureMeanOccupancy lam Go 0 (1 / 2) = 3 / 8 := by
    rw [futureMeanOccupancy_eq_integral_Ioc]
    have heq : EqOn (fun u : ℝ => (lam (0 + 1 / 2 - u) : ℝ) * serviceCcdf Go u)
        (fun u : ℝ => 1 / 2 + u) (Ioc 0 (1 / 2)) := by
      rintro u ⟨hu0, hu2⟩
      dsimp only [lam]
      rw [Real.coe_toNNReal _ (by linarith), serviceCcdf_dirac, NNReal.coe_one,
        ite_eq_left_iff.mpr (fun h => absurd (by linarith) h), mul_one]; ring
    have h1 : IntervalIntegrable (fun _ : ℝ => (1 / 2 : ℝ)) volume 0 (1 / 2) :=
      continuous_const.intervalIntegrable 0 (1 / 2)
    have h2 : IntervalIntegrable (fun u : ℝ => u) volume 0 (1 / 2) :=
      continuous_id.intervalIntegrable 0 (1 / 2)
    rw [setIntegral_congr_fun measurableSet_Ioc heq,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
      intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const, integral_id,
      smul_eq_mul]; norm_num
  have hcp : changePointMean lam Go Go 0 (1 / 2) = 1 := by
    rw [changePointMean_def, zero_add, hpast_half, ← zero_add (1 / 2 : ℝ),
      ← futureMeanOccupancy_def, hfut_half]; norm_num
  refine ⟨hprob, hprob, hlam, hint, by linarith, hpast0, hexcess, hfut_half, hcp, ?_⟩
  rw [hcp, hpast0, hexcess, hfut_half]; norm_num

/-- Non-vacuity witness for the change-point policy model (Section 4.2, Example 4.3):
inhabits all hypotheses of `changePoint_hasLaw_poissonMeasure` on a product Poisson space with
`lam _ = 1`, `Go = dirac 1`, `Gnu = dirac 2`, `τ = 0`, and `δ = 1 / 2`, yielding law `Po(1)`. -/
theorem changePoint_nonvacuity_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (N_o N_nu : Ω → Measure (ℝ × ℝ≥0)),
      let lam : ℝ → ℝ≥0 := fun _ => 1
      let Go : Measure ℝ≥0 := Measure.dirac 1
      let Gnu : Measure ℝ≥0 := Measure.dirac 2
      IsProbabilityMeasure P ∧ IndepFun N_o N_nu P ∧
      IsPoissonRandomMeasure P N_o (arrivalServiceIntensity (pastCut 0 lam) Go) ∧
      IsPoissonRandomMeasure P N_nu (arrivalServiceIntensity (futureCut 0 lam) Gnu) ∧
      arrivalServiceIntensity (pastCut 0 lam) Go (busyRegion (0 + 1 / 2)) < ∞ ∧
      arrivalServiceIntensity (futureCut 0 lam) Gnu (busyRegion (0 + 1 / 2)) < ∞ ∧
      changePointMean lam Go Gnu 0 (1 / 2) = 1 ∧
      HasLaw (fun ω => queueCount N_o (0 + 1 / 2) ω + queueCount N_nu (0 + 1 / 2) ω)
        (poissonMeasure 1) P := by
  let lam : ℝ → ℝ≥0 := fun _ => 1
  let Go : Measure ℝ≥0 := Measure.dirac 1
  let Gnu : Measure ℝ≥0 := Measure.dirac 2
  let Λo := arrivalServiceIntensity (pastCut 0 lam) Go
  let Λnu := arrivalServiceIntensity (futureCut 0 lam) Gnu
  have hSig_o : SigmaFinite Λo := by
    have := sigmaFinite_arrivalIntensityMeasure (pastCut 0 lam)
    dsimp [Λo]; rw [arrivalServiceIntensity_def]; infer_instance
  have hSig_nu : SigmaFinite Λnu := by
    have := sigmaFinite_arrivalIntensityMeasure (futureCut 0 lam)
    dsimp [Λnu]; rw [arrivalServiceIntensity_def]; infer_instance
  have : IsProbabilityMeasure Λo.poissonLaw :=
    (isPoissonRandomMeasure_poissonLaw Λo).isProbabilityMeasure
  have : IsProbabilityMeasure Λnu.poissonLaw :=
    (isPoissonRandomMeasure_poissonLaw Λnu).isProbabilityMeasure
  let P := Λo.poissonLaw.prod Λnu.poissonLaw
  have hProb_P : IsProbabilityMeasure P := inferInstance
  have hIndep : IndepFun (Prod.fst : Measure (ℝ × ℝ≥0) × Measure (ℝ × ℝ≥0) → _) Prod.snd P := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t _ _
    have h1 : (Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' t :
        Set (Measure (ℝ × ℝ≥0) × Measure (ℝ × ℝ≥0))) = s ×ˢ t := by ext ⟨x, y⟩; simp
    have h2 : (Prod.fst ⁻¹' s : Set (Measure (ℝ × ℝ≥0) × Measure (ℝ × ℝ≥0))) =
        s ×ˢ univ := by ext ⟨x, y⟩; simp
    have h3 : (Prod.snd ⁻¹' t : Set (Measure (ℝ × ℝ≥0) × Measure (ℝ × ℝ≥0))) =
        univ ×ˢ t := by ext ⟨x, y⟩; simp
    rw [h1, h2, h3]
    simp only [P, Measure.prod_prod, measure_univ, mul_one, one_mul]
  have hNo : IsPoissonRandomMeasure P Prod.fst Λo :=
    (isPoissonRandomMeasure_poissonLaw Λo).of_identDistrib
      measurable_fst ⟨aemeasurable_id, measurable_fst.aemeasurable, by simp [P]⟩
  have hNnu : IsPoissonRandomMeasure P Prod.snd Λnu :=
    (isPoissonRandomMeasure_poissonLaw Λnu).of_identDistrib
      measurable_snd ⟨aemeasurable_id, measurable_snd.aemeasurable, by simp [P]⟩
  have hfino : Λo (busyRegion (0 + 1 / 2)) < ∞ :=
    arrivalServiceIntensity_busyRegion_lt_top_of_bounded (pastCut 0 lam)
      (measurable_pastCut 0 measurable_const)
      ⟨1, fun u => by
        by_cases hu : u < 0
        · rw [pastCut_of_lt _ hu]; exact le_rfl
        · rw [pastCut_of_ge _ (le_of_not_gt hu)]; exact zero_le_one⟩
      Go (integrable_dirac (by simp)) (0 + 1 / 2)
  have hfinnu : Λnu (busyRegion (0 + 1 / 2)) < ∞ :=
    arrivalServiceIntensity_busyRegion_lt_top_of_bounded (futureCut 0 lam)
      (measurable_futureCut 0 measurable_const)
      ⟨1, fun u => by
        by_cases hu : 0 ≤ u
        · rw [futureCut_of_ge _ hu]; exact le_rfl
        · rw [futureCut_of_lt _ (lt_of_not_ge hu)]; exact zero_le_one⟩
      Gnu (integrable_dirac (by simp)) (0 + 1 / 2)
  have hpast : meanOccupancy (pastCut 0 lam) Go (0 + 1 / 2) = 1 / 2 := by
    rw [meanOccupancy_pastCut_dirac_one lam (fun _ => 1) (by norm_num) (fun _ _ => rfl),
      setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioo]
    norm_num
  have hfut : meanOccupancy (futureCut 0 lam) Gnu (0 + 1 / 2) = 1 / 2 := by
    rw [meanOccupancy_def, integral_Iic_eq_integral_Iio]
    have heq : EqOn (fun u : ℝ => (futureCut 0 lam u : ℝ) * serviceCcdf Gnu (0 + 1 / 2 - u))
        ((Ico (0 : ℝ) (1 / 2)).indicator (fun _ : ℝ => (1 : ℝ))) (Iio (0 + 1 / 2)) := by
      intro u hu
      rw [mem_Iio, zero_add] at hu
      dsimp only
      by_cases hu0 : 0 ≤ u
      · rw [futureCut_of_ge _ hu0, NNReal.coe_one, one_mul, serviceCcdf_dirac,
          ite_eq_left_iff.mpr (fun h => absurd (by norm_num; linarith) h),
          indicator_of_mem (show u ∈ Ico (0 : ℝ) (1 / 2) from ⟨hu0, by linarith⟩)]
      · rw [futureCut_of_lt _ (lt_of_not_ge hu0), NNReal.coe_zero, zero_mul,
          indicator_of_notMem (show u ∉ Ico (0 : ℝ) (1 / 2) from fun h => hu0 h.1)]
    have hinter : Iio (0 + 1 / 2) ∩ Ico (0 : ℝ) (1 / 2) = Ico (0 : ℝ) (1 / 2) :=
      inter_eq_right.mpr fun _ h => lt_of_lt_of_eq h.2 (zero_add (1 / 2 : ℝ)).symm
    rw [setIntegral_congr_fun measurableSet_Iio heq, setIntegral_indicator measurableSet_Ico,
      hinter, setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ico]
    norm_num
  have hmean_eq : changePointMean lam Go Gnu 0 (1 / 2) = 1 := by
    rw [changePointMean_def, hpast, hfut]; norm_num
  have hLaw := changePoint_hasLaw_poissonMeasure measurable_const 0 (1 / 2) hIndep hNo hNnu
    hfino hfinnu
  rw [hmean_eq, Real.toNNReal_one] at hLaw
  exact ⟨_, _, P, Prod.fst, Prod.snd, hProb_P, hIndep, hNo, hNnu, hfino, hfinnu, hmean_eq, hLaw⟩

/-! ### 3. Predictive Sample Statistics and RMSE (Sections 4.1--4.2) -/

/-- Monte Carlo predictive sample mean $\mu_{\tilde{Q}} = \frac{1}{N} \sum_{k=1}^N x_k$
(Section 4.1, line 362). -/
noncomputable def sampleMean {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k, x k

/-- Definition lemma for `sampleMean`. -/
theorem sampleMean_def {N : ℕ} (x : Fin N → ℝ) :
    sampleMean x = (N : ℝ)⁻¹ * ∑ k, x k := rfl

/-- Monte Carlo predictive sample standard deviation
$\sigma_{\tilde{Q}} = \sqrt{\frac{1}{N} \sum_{k=1}^N (x_k - \mu_{\tilde{Q}})^2}$
(Section 4.1, line 364). -/
noncomputable def sampleStd {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  Real.sqrt ((N : ℝ)⁻¹ * ∑ k, (x k - sampleMean x) ^ 2)

/-- Definition lemma for `sampleStd`. -/
theorem sampleStd_def {N : ℕ} (x : Fin N → ℝ) :
    sampleStd x = Real.sqrt ((N : ℝ)⁻¹ * ∑ k, (x k - sampleMean x) ^ 2) := rfl

/-- Root mean square error
$\mathrm{RMSE} = \sqrt{q^{-1} \sum_{\delta=1}^q (n_\delta - \mu_\delta)^2}$
(Section 4.2, line 385). -/
noncomputable def rmse {q : ℕ} (obs pred : Fin q → ℝ) : ℝ :=
  Real.sqrt ((q : ℝ)⁻¹ * ∑ δ, (obs δ - pred δ) ^ 2)

/-- Definition lemma for `rmse`. -/
theorem rmse_def {q : ℕ} (obs pred : Fin q → ℝ) :
    rmse obs pred = Real.sqrt ((q : ℝ)⁻¹ * ∑ δ, (obs δ - pred δ) ^ 2) := rfl

/-- Nonnegativity of `sampleStd`. -/
theorem sampleStd_nonneg {N : ℕ} (x : Fin N → ℝ) : 0 ≤ sampleStd x :=
  Real.sqrt_nonneg _

/-- Computational variance identity $\sigma_{\tilde{Q}}^2 = \frac{1}{N}\sum_{k=1}^N x_k^2 -
\mu_{\tilde{Q}}^2$ for $N > 0$. -/
theorem sampleStd_sq {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) :
    (sampleStd x) ^ 2 = (N : ℝ)⁻¹ * ∑ k, (x k) ^ 2 - (sampleMean x) ^ 2 := by
  have hnonneg : 0 ≤ (N : ℝ)⁻¹ * ∑ k, (x k - sampleMean x) ^ 2 := by positivity
  rw [sampleStd_def, Real.sq_sqrt hnonneg]
  have hsum : ∑ k : Fin N, (x k - sampleMean x) ^ 2 =
      (∑ k : Fin N, (x k) ^ 2) - 2 * sampleMean x * (∑ k : Fin N, x k) +
        (N : ℝ) * (sampleMean x) ^ 2 := by
    have hexp : ∀ k : Fin N, (x k - sampleMean x) ^ 2 =
        (x k) ^ 2 - 2 * sampleMean x * x k + (sampleMean x) ^ 2 := fun _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hmean_sum : ∑ k : Fin N, x k = (N : ℝ) * sampleMean x := by
    rw [sampleMean_def]; field_simp [hN_ne]
  rw [hsum, hmean_sum]; field_simp [hN_ne]; ring

/-- Nonnegativity of `rmse`. -/
theorem rmse_nonneg {q : ℕ} (obs pred : Fin q → ℝ) : 0 ≤ rmse obs pred :=
  Real.sqrt_nonneg _

/-- Zero-RMSE characterization: $\mathrm{RMSE}(\mathrm{obs}, \mathrm{pred}) = 0 \iff
\mathrm{obs} = \mathrm{pred}$ for $q > 0$. -/
theorem rmse_eq_zero_iff {q : ℕ} (hq : 0 < q) (obs pred : Fin q → ℝ) :
    rmse obs pred = 0 ↔ obs = pred := by
  have hnonneg : 0 ≤ (q : ℝ)⁻¹ * ∑ δ, (obs δ - pred δ) ^ 2 := by positivity
  rw [rmse_def, Real.sqrt_eq_zero hnonneg, mul_eq_zero]
  have hq_ne : ((q : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hq.ne')
  simp only [hq_ne, false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun δ _ => sq_nonneg _)]
  simp [sub_eq_zero, funext_iff]

end Papers.arxiv_2302_11395

end
