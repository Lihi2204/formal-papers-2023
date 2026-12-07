module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sergio Palomo and Jamol Pender,
"The Maximum Overlap Time in the M/M/1 Queue", arXiv:2311.04387 (v2),
https://arxiv.org/abs/2311.04387v1. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.Queueing.MM1Waiting
public import Papers.arxiv_2311_04387.OverlapModel

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Steady-State Maximum Overlap Time in the $M/M/1$ Queue

Lean 4 formalization under standard Lean axioms of the steady-state maximum-overlap law,
tail distribution, integer raw moments, variance, Laplace transform, moment-generating function,
and stationary and transient $M/M/1$ queue bridges from Section 3 of Sergio Palomo and Jamol
Pender, *The Maximum Overlap Time in the M/M/1 Queue* (`arXiv:2311.04387v2`,
<https://arxiv.org/abs/2311.04387v2>).

## Mathematical scope

1. **Steady-state maximum-overlap measure**: zero-overlap atom weight `mm1MaxOverlapZeroWeight`
   equal to $(\mu - \lambda) / (\mu + \lambda)$ on $0 < \lambda < \mu$, atom-exponential mixture
   `mm1MaxOverlapMeasure`, probability-measure normalization, support on $[0, \infty)$, atom at
   zero, cumulative distribution function, and upper-tail survival formula
   $\frac{2\lambda}{\mu + \lambda} e^{-(\mu - \lambda)t}$ on $t \ge 0$.
2. **One-step coupling, stationary $M/M/1$ law, and transient $n \to \infty$ convergence**:
   exact law derivation of `maxOverlapFunc` and the waiting-time indicator representation when
   $W \sim \text{`mm1WaitingMeasure`}\;\lambda\;\mu$ is coupled independently with independent
   service $S \sim \mathrm{Exp}(\mu)$ and inter-arrival $A \sim \mathrm{Exp}(\lambda)$;
   stationary all-customer `maxOverlap` and `maxAdjOverlap` laws in an underloaded `IsMM1Queue`;
   and transient convergence of $\mathbb{P}(M_n > t)$ as $n \to \infty$ from any measurable,
   almost surely nonnegative independent initial waiting time $W_0$ (including $W_0 = 0$).
3. **Raw moments and variance**: $L^p$ integrability, positive integer raw moments
   $\mathbb{E}[M_\infty^p] = \frac{2\lambda}{\mu + \lambda} \frac{p!}{(\mu - \lambda)^p}$, mean,
   $L^2$ membership, and variance
   $\mathrm{Var}[M_\infty] = \frac{4\lambda\mu}{(\lambda + \mu)^2 (\mu - \lambda)^2}$, together
   with stationary `IsMM1Queue` specializations.
4. **Laplace transform, moment-generating function, and product-space witness**: exact exponential
   integrability threshold $\mu + \theta - \lambda > 0$, corrected Laplace transform
   $\mathbb{E}[e^{-\theta M_\infty}] = \frac{\mu - \lambda}{\mu + \lambda} +
   \frac{2\lambda(\mu - \lambda)}{(\mu + \lambda)(\mu + \theta - \lambda)}$, moment-generating
   function `mgf` on $t < \mu - \lambda$, stationary queue specializations, and concrete evaluation
   on `mm1StationaryPathMeasure (1 / 2) 1`.

## Main declarations

- `Papers.arxiv_2311_04387.mm1MaxOverlapZeroWeight`, `Papers.arxiv_2311_04387.mm1MaxOverlapMeasure`,
  `Papers.arxiv_2311_04387.isProbabilityMeasure_mm1MaxOverlapMeasure`,
  `Papers.arxiv_2311_04387.mm1MaxOverlapMeasure_real_singleton_zero`,
  `Papers.arxiv_2311_04387.cdf_mm1MaxOverlapMeasure`,
  `Papers.arxiv_2311_04387.measureReal_Ioi_mm1MaxOverlapMeasure_of_nonneg`.
- `Papers.arxiv_2311_04387.hasLaw_maxOverlapFunc_mm1`,
  `Papers.arxiv_2311_04387.hasLaw_maxOverlap_indicator_mm1`,
  `Papers.arxiv_2311_04387.probReal_mm1MaxOverlap_gt`,
  `Papers.arxiv_2311_04387.probReal_maxOverlap_indicator_gt`.
- `Papers.arxiv_2311_04387.IsMM1Queue.hasLaw_maxAdjOverlap_mm1MaxOverlapMeasure`,
  `Papers.arxiv_2311_04387.IsMM1Queue.hasLaw_maxOverlap_mm1MaxOverlapMeasure`,
  `Papers.arxiv_2311_04387.IsMM1Queue.probReal_stationary_maxOverlap_gt`,
  `Papers.arxiv_2311_04387.IsMM1Queue.tendsto_measureReal_Ioi_maxOverlap`,
  `Papers.arxiv_2311_04387.IsMM1Queue.tendsto_measureReal_Ioi_maxOverlap_zero`.
- `Papers.arxiv_2311_04387.integrable_pow_mm1MaxOverlap`,
  `integral_pow_mm1MaxOverlap`, `moment_mm1MaxOverlap`,
  `Papers.arxiv_2311_04387.memLp_mm1MaxOverlap`, `Papers.arxiv_2311_04387.variance_mm1MaxOverlap`.
- `Papers.arxiv_2311_04387.integrable_exp_neg_mul_mm1MaxOverlap_iff`,
  `Papers.arxiv_2311_04387.laplace_mm1MaxOverlap`, `Papers.arxiv_2311_04387.mgf_mm1MaxOverlap`,
  `Papers.arxiv_2311_04387.mm1MaxOverlap_stationaryPath_half_one_stats`.

## Source correspondence

All line references below refer to `Maximum_Overlap.tex` (`arXiv:2311.04387v2`), Section 3
(`\label{Max_overlap}`, lines 210–288):
- `\label{thm_dist_max}` (lines 212–235): `mm1MaxOverlapZeroWeight`, `mm1MaxOverlapMeasure`,
  `cdf_mm1MaxOverlapMeasure`, `measureReal_Ioi_mm1MaxOverlapMeasure`,
  `measureReal_Ioi_mm1MaxOverlapMeasure_of_nonneg`, `hasLaw_maxOverlapFunc_mm1`,
  `hasLaw_maxOverlap_indicator_mm1`, `probReal_mm1MaxOverlap_gt`,
  `probReal_maxOverlap_indicator_gt`, `IsMM1Queue.hasLaw_maxAdjOverlap_mm1MaxOverlapMeasure`,
  `IsMM1Queue.hasLaw_maxOverlap_mm1MaxOverlapMeasure`,
  `IsMM1Queue.probReal_stationary_maxOverlap_gt`,
  `IsMM1Queue.tendsto_measureReal_Ioi_maxOverlap`,
  `IsMM1Queue.tendsto_measureReal_Ioi_maxOverlap_zero`.
- `\label{thm_moment}` (lines 246–265): `integrable_pow_mm1MaxOverlapMeasure`,
  `integral_pow_mm1MaxOverlapMeasure`, `integral_id_mm1MaxOverlapMeasure`,
  `integrable_pow_mm1MaxOverlap`, `integral_pow_mm1MaxOverlap`, `moment_mm1MaxOverlap`,
  `IsMM1Queue.integrable_pow_stationary_maxOverlap`,
  `IsMM1Queue.integral_pow_stationary_maxOverlap`, `IsMM1Queue.moment_stationary_maxOverlap`.
- Variance equation (lines 266–269, displayed equation at line 268):
  `memLp_id_mm1MaxOverlapMeasure`, `variance_id_mm1MaxOverlapMeasure`, `memLp_mm1MaxOverlap`,
  `variance_mm1MaxOverlap`, `IsMM1Queue.memLp_stationary_maxOverlap`,
  `IsMM1Queue.variance_stationary_maxOverlap`.
- Laplace transform / moment-generating function theorem (lines 271–285):
  `integrable_exp_mul_mm1MaxOverlapMeasure_iff`, `mgf_id_mm1MaxOverlapMeasure`,
  `integrable_exp_neg_mul_mm1MaxOverlap_iff`, `laplace_mm1MaxOverlap`, `mgf_mm1MaxOverlap`,
  `IsMM1Queue.integrable_exp_neg_mul_stationary_maxOverlap_iff`,
  `IsMM1Queue.laplace_stationary_maxOverlap`, `IsMM1Queue.mgf_stationary_maxOverlap`.

-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti.Probability
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2311_04387

/-! ### 1. Steady-State Maximum-Overlap Measure and Tail Function -/

section MeasureAndTail

/-- Clamped zero-overlap probability $(\mu - \lambda) / (\mu + \lambda) \in [0, 1]$ of the
steady-state maximum overlap time in an $M/M/1$ queue with arrival rate `lam` and service rate
`mu`. -/
def mm1MaxOverlapZeroWeight (lam mu : ℝ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one ((mu - lam) / (mu + lam))

/-- Definitional formula for `ProbabilityTheory.mm1MaxOverlapZeroWeight`. -/
theorem mm1MaxOverlapZeroWeight_def (lam mu : ℝ) :
    mm1MaxOverlapZeroWeight lam mu =
      Set.projIcc 0 1 zero_le_one ((mu - lam) / (mu + lam)) := rfl

@[simp, grind =]
theorem coe_mm1MaxOverlapZeroWeight_of_pos_of_lt {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu) :
    (mm1MaxOverlapZeroWeight lam mu : ℝ) = (mu - lam) / (mu + lam) := by
  rw [mm1MaxOverlapZeroWeight_def]
  have hsum : 0 < mu + lam := add_pos (hlam.trans hmu) hlam
  have hmem : (mu - lam) / (mu + lam) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hmu.le) hsum.le, (div_le_one hsum).mpr (by linarith)⟩
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hmem)

/-- Complementary continuous-tail weight of `mm1MaxOverlapZeroWeight` in the subcritical regime
`0 < lam < mu`: `1 - mm1MaxOverlapZeroWeight lam mu = 2 * lam / (mu + lam)`. -/
theorem one_sub_coe_mm1MaxOverlapZeroWeight {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu) :
    1 - (mm1MaxOverlapZeroWeight lam mu : ℝ) = 2 * lam / (mu + lam) := by
  have hsum : 0 < mu + lam := add_pos (hlam.trans hmu) hlam
  rw [coe_mm1MaxOverlapZeroWeight_of_pos_of_lt hlam hmu]
  field_simp [hsum.ne']; ring

/-- In the subcritical regime `0 < lam < mu`, `mm1MaxOverlapZeroWeight lam mu ≠ 1`. -/
theorem mm1MaxOverlapZeroWeight_ne_one_of_pos_of_lt {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : lam < mu) : mm1MaxOverlapZeroWeight lam mu ≠ 1 := fun h ↦ by
  have hval := congrArg (Subtype.val : unitInterval → ℝ) h
  have hsub := one_sub_coe_mm1MaxOverlapZeroWeight hlam hmu
  rw [hval, Icc.coe_one, sub_self] at hsub
  linarith [div_pos (mul_pos two_pos hlam) (add_pos (hlam.trans hmu) hlam)]

/-- Steady-state maximum-overlap law of an $M/M/1$ queue with arrival rate `lam` and service rate
`mu`: for `0 < lam < mu`, the mixture placing atom weight `(mu - lam) / (mu + lam)` at `0` and
weight `2 * lam / (mu + lam)` on `expMeasure (mu - lam)`, and `0` otherwise. -/
def mm1MaxOverlapMeasure (lam mu : ℝ) : Measure ℝ :=
  if 0 < lam ∧ lam < mu then
    (expMeasure (mu - lam)).atomMixture 0 (mm1MaxOverlapZeroWeight lam mu)
  else 0

/-- Definitional unfolding of `ProbabilityTheory.mm1MaxOverlapMeasure`. -/
theorem mm1MaxOverlapMeasure_def (lam mu : ℝ) :
    mm1MaxOverlapMeasure lam mu = if 0 < lam ∧ lam < mu then
      (expMeasure (mu - lam)).atomMixture 0 (mm1MaxOverlapZeroWeight lam mu) else 0 := rfl

/-- Evaluation of `mm1MaxOverlapMeasure` in the subcritical regime `0 < lam < mu`. -/
theorem mm1MaxOverlapMeasure_of_pos_of_lt {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu) :
    mm1MaxOverlapMeasure lam mu =
      (expMeasure (mu - lam)).atomMixture 0 (mm1MaxOverlapZeroWeight lam mu) := by
  rw [mm1MaxOverlapMeasure_def, ite_eq_left ⟨hlam, hmu⟩]

@[simp]
theorem mm1MaxOverlapMeasure_of_nonpos {lam : ℝ} (hlam : lam ≤ 0) (mu : ℝ) :
    mm1MaxOverlapMeasure lam mu = 0 := by
  rw [mm1MaxOverlapMeasure_def, ite_eq_right (fun h ↦ not_lt_of_ge hlam h.1)]

@[simp]
theorem mm1MaxOverlapMeasure_of_le {lam mu : ℝ} (hmu : mu ≤ lam) :
    mm1MaxOverlapMeasure lam mu = 0 := by
  rw [mm1MaxOverlapMeasure_def, ite_eq_right (fun h ↦ not_lt_of_ge hmu h.2)]

/-- For `0 < lam < mu`, `mm1MaxOverlapMeasure lam mu` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_mm1MaxOverlapMeasure {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : lam < mu) : IsProbabilityMeasure (mm1MaxOverlapMeasure lam mu) := by
  have _ : IsProbabilityMeasure (expMeasure (mu - lam)) :=
    isProbabilityMeasure_expMeasure (sub_pos.mpr hmu)
  rw [mm1MaxOverlapMeasure_of_pos_of_lt hlam hmu]; infer_instance

/-- `mm1MaxOverlapMeasure lam mu` assigns zero mass to `(-∞, 0)` for all `lam, mu : ℝ`. -/
@[simp]
theorem mm1MaxOverlapMeasure_Iio_zero (lam mu : ℝ) :
    mm1MaxOverlapMeasure lam mu (Iio 0) = 0 := by
  rw [mm1MaxOverlapMeasure_def]
  split_ifs with h
  · rw [Measure.atomMixture_apply _ _ _ measurableSet_Iio]
    have hexp : expMeasure (mu - lam) (Iio 0) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      exact (ae_pos_expMeasure (mu - lam)).mono fun x hx hmem ↦ not_lt.mpr hx.le hmem
    simp [hexp]
  · simp

/-- Real mass of `mm1MaxOverlapMeasure lam mu` at `{0}` for `0 < lam < mu`:
`(mm1MaxOverlapMeasure lam mu).real {0} = (mu - lam) / (mu + lam)`. -/
@[simp]
theorem mm1MaxOverlapMeasure_real_singleton_zero {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : lam < mu) :
    (mm1MaxOverlapMeasure lam mu).real {0} = (mu - lam) / (mu + lam) := by
  have _ : IsProbabilityMeasure (expMeasure (mu - lam)) :=
    isProbabilityMeasure_expMeasure (sub_pos.mpr hmu)
  rw [mm1MaxOverlapMeasure_of_pos_of_lt hlam hmu, Measure.atomMixture_real_singleton,
    coe_mm1MaxOverlapZeroWeight_of_pos_of_lt hlam hmu, measureReal_def, measure_singleton]
  simp

/-- Closed-form cumulative distribution function of `mm1MaxOverlapMeasure lam mu` for
`0 < lam < mu`. -/
theorem cdf_mm1MaxOverlapMeasure {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu) (t : ℝ) :
    cdf (mm1MaxOverlapMeasure lam mu) t =
      if 0 ≤ t then 1 - (2 * lam / (mu + lam)) * Real.exp (-(mu - lam) * t) else 0 := by
  have hsub : 0 < mu - lam := sub_pos.mpr hmu
  have hsum : 0 < mu + lam := add_pos (hlam.trans hmu) hlam
  have _ : IsProbabilityMeasure (expMeasure (mu - lam)) := isProbabilityMeasure_expMeasure hsub
  rw [mm1MaxOverlapMeasure_of_pos_of_lt hlam hmu, Measure.cdf_atomMixture,
    one_sub_coe_mm1MaxOverlapZeroWeight hlam hmu,
    coe_mm1MaxOverlapZeroWeight_of_pos_of_lt hlam hmu, cdf_expMeasure_eq hsub]
  split_ifs with ht
  · rw [show -((mu - lam) * t) = -(mu - lam) * t by ring]; field_simp [hsum.ne']; ring
  · ring

/-- Real-valued upper-tail probability `(mm1MaxOverlapMeasure lam mu).real (Ioi t)` for
`0 < lam < mu`. -/
theorem measureReal_Ioi_mm1MaxOverlapMeasure {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu)
    (t : ℝ) :
    (mm1MaxOverlapMeasure lam mu).real (Ioi t) =
      if 0 ≤ t then (2 * lam / (mu + lam)) * Real.exp (-(mu - lam) * t) else 1 := by
  have _ : IsProbabilityMeasure (mm1MaxOverlapMeasure lam mu) :=
    isProbabilityMeasure_mm1MaxOverlapMeasure hlam hmu
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
    cdf_mm1MaxOverlapMeasure hlam hmu t]
  split_ifs <;> ring

/-- Real-valued upper-tail probability of `mm1MaxOverlapMeasure lam mu` on `t ≥ 0`:
`(mm1MaxOverlapMeasure lam mu).real (Ioi t) = (2 * lam / (mu + lam)) * exp (-(mu - lam) * t)`. -/
theorem measureReal_Ioi_mm1MaxOverlapMeasure_of_nonneg {lam mu t : ℝ} (hlam : 0 < lam)
    (hmu : lam < mu) (ht : 0 ≤ t) :
    (mm1MaxOverlapMeasure lam mu).real (Ioi t) =
      (2 * lam / (mu + lam)) * Real.exp (-(mu - lam) * t) := by
  rw [measureReal_Ioi_mm1MaxOverlapMeasure hlam hmu t, ite_eq_left ht]

end MeasureAndTail

/-! ### 2. End-to-End Law Derivation and $M/M/1$ Queue Bridges -/

section LawDerivationAndQueueBridges

private lemma maxOverlapFunc_eq_add_posPart {w : ℝ} (hw : 0 ≤ w) (s a : ℝ) :
    maxOverlapFunc w s a = w + max 0 (s - a) := by
  rw [maxOverlapFunc_eq_max_add_sub hw]
  rcases le_total 0 (s - a) with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]
    ring
  · rw [max_eq_left h, max_eq_left (by linarith), add_zero]

private lemma ae_nonneg_of_hasLaw_mm1WaitingMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Ω → ℝ} {lam mu : ℝ}
    (hW : HasLaw W (mm1WaitingMeasure lam mu) P) : 0 ≤ᵐ[P] W := by
  have hae : ∀ᵐ x ∂mm1WaitingMeasure lam mu, 0 ≤ x := by
    rw [ae_iff, show {x : ℝ | ¬0 ≤ x} = Iio 0 by ext x; simp]
    exact mm1WaitingMeasure_Iio_zero lam mu
  exact (hW.ae_iff measurableSet_Ici.mem).mpr hae

private lemma intervalIntegral_exp_mul_real {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    (∫ z in a..b, Real.exp (c * z)) = (Real.exp (c * b) - Real.exp (c * a)) / c := by
  have hd : ∀ z : ℝ, HasDerivAt (fun y ↦ Real.exp (c * y) / c) (Real.exp (c * z)) z := fun z ↦ by
    have h1 : HasDerivAt (fun y ↦ c * y) c z := by
      simpa using (hasDerivAt_id z).const_mul c
    convert h1.exp.div_const c using 1
    field_simp [hc]
  rw [intervalIntegral.integral_deriv_eq_sub' _ (funext fun z ↦ (hd z).deriv)
    (fun z _ ↦ (hd z).differentiableAt) (by fun_prop)]
  ring

private lemma measurable_measureReal_Ioi_sub_posPart (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (t : ℝ) : Measurable (fun z : ℝ ↦ ν.real (Ioi (t - max 0 z))) := by
  have hcdf : (fun z : ℝ ↦ ν.real (Ioi (t - max 0 z))) =
      fun z ↦ 1 - cdf ν (t - max 0 z) := by
    ext z
    rw [cdf_eq_real, ← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]
  rw [hcdf]
  exact measurable_const.sub
    ((monotone_cdf ν).measurable.comp (measurable_const.sub (measurable_const.max measurable_id)))

private lemma integrable_measureReal_Ioi_sub_posPart (ν μZ : Measure ℝ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μZ] (t : ℝ) :
    Integrable (fun z : ℝ ↦ ν.real (Ioi (t - max 0 z))) μZ := by
  refine (integrable_const (1 : ℝ)).mono
    (measurable_measureReal_Ioi_sub_posPart ν t).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, Real.norm_eq_abs, abs_one]
  exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ

private lemma map_add_posPart_prod_measureReal_Ioi (ν μZ : Measure ℝ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μZ] (t : ℝ) :
    ((ν.prod μZ).map (fun p : ℝ × ℝ ↦ p.1 + max 0 p.2)).real (Ioi t) =
      ∫ z, ν.real (Ioi (t - max 0 z)) ∂μZ := by
  let φ : ℝ × ℝ → ℝ := fun p ↦ p.1 + max 0 p.2
  have hφ : Measurable φ := by fun_prop
  let E : Set (ℝ × ℝ) := φ ⁻¹' Ioi t
  have hE : MeasurableSet E := measurableSet_Ioi.preimage hφ
  have hslice_meas : Measurable (fun z : ℝ ↦ ν ((fun w ↦ (w, z)) ⁻¹' E)) :=
    measurable_measure_prodMk_right hE
  have hslice_fin : ∀ᵐ z ∂μZ, ν ((fun w ↦ (w, z)) ⁻¹' E) < ⊤ :=
    ae_of_all _ fun z ↦ measure_lt_top ν _
  rw [map_measureReal_apply hφ measurableSet_Ioi, measureReal_def, Measure.prod_apply_symm hE,
    ← integral_toReal hslice_meas.aemeasurable hslice_fin]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  have hpre : (fun w : ℝ ↦ (w, z)) ⁻¹' E = Ioi (t - max 0 z) := by
    ext w
    simp only [E, φ, mem_preimage, mem_Ioi]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [← measureReal_def, hpre]

private lemma integral_mm1Waiting_Ioi_asymmetricLaplace {lam mu t : ℝ}
    (hlam : 0 < lam) (hmu : lam < mu) (ht : 0 ≤ t) :
    ∫ z, (mm1WaitingMeasure lam mu).real (Ioi (t - max 0 z))
        ∂asymmetricLaplaceMeasure 0 lam mu =
      (2 * lam / (mu + lam)) * Real.exp (-(mu - lam) * t) := by
  have hmu_pos : 0 < mu := hlam.trans hmu
  have hsum : 0 < lam + mu := add_pos hlam hmu_pos
  have hsum' : 0 < mu + lam := add_pos hmu_pos hlam
  let π := mm1WaitingMeasure lam mu
  let μZ := asymmetricLaplaceMeasure 0 lam mu
  have _ : IsProbabilityMeasure π := isProbabilityMeasure_mm1WaitingMeasure hlam.le hmu
  have _ : IsProbabilityMeasure μZ := isProbabilityMeasure_asymmetricLaplaceMeasure hlam hmu_pos 0
  have hint_full : Integrable (fun z ↦ asymmetricLaplacePDFReal 0 lam mu z *
      π.real (Ioi (t - max 0 z))) := by
    simpa only [smul_eq_mul] using (integrable_asymmetricLaplaceMeasure_iff 0 lam mu).mp
      (integrable_measureReal_Ioi_sub_posPart π μZ t)
  rw [integral_asymmetricLaplaceMeasure_eq 0 lam mu]
  simp only [smul_eq_mul]
  rw [← integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic hint_full, compl_Iic]
  have hIic : (∫ z in Iic (0 : ℝ), asymmetricLaplacePDFReal 0 lam mu z *
        π.real (Ioi (t - max 0 z))) =
      (lam / (mu + lam)) * Real.exp (-(mu - lam) * t) := by
    have hcongr : EqOn
        (fun z ↦ asymmetricLaplacePDFReal 0 lam mu z * π.real (Ioi (t - max 0 z)))
        (fun z ↦ π.real (Ioi t) * asymmetricLaplacePDFReal 0 lam mu z) (Iic 0) :=
      fun z (hz : z ≤ 0) ↦ by
        dsimp only
        rw [max_eq_left hz, sub_zero, mul_comm]
    rw [setIntegral_congr_fun measurableSet_Iic hcongr, integral_const_mul,
      integral_asymmetricLaplacePDFReal_Iic hlam hmu_pos le_rfl,
      measureReal_Ioi_mm1WaitingMeasure_of_nonneg hlam.le hmu ht]
    simp only [sub_zero, mul_zero, Real.exp_zero, mul_one]
    field_simp [hmu_pos.ne', hsum.ne', hsum'.ne']
    ring
  have hint_Ioi : IntegrableOn (fun z ↦ asymmetricLaplacePDFReal 0 lam mu z *
      π.real (Ioi (t - max 0 z))) (Ioi 0) := hint_full.integrableOn
  rw [← Ioc_union_Ioi_eq_Ioi ht, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint_Ioi.mono_set Ioc_subset_Ioi_self) (hint_Ioi.mono_set (Ioi_subset_Ioi ht))]
  have hIoc : (∫ z in Ioc 0 t, asymmetricLaplacePDFReal 0 lam mu z *
        π.real (Ioi (t - max 0 z))) =
      (lam / (lam + mu)) * Real.exp (-(mu - lam) * t) -
        (lam / (lam + mu)) * Real.exp (-mu * t) := by
    have hcongr : EqOn
        (fun z ↦ asymmetricLaplacePDFReal 0 lam mu z * π.real (Ioi (t - max 0 z)))
        (fun z ↦ (lam ^ 2 / (lam + mu) * Real.exp (-(mu - lam) * t)) * Real.exp (-lam * z))
        (Ioc 0 t) := fun z hz ↦ by
      dsimp only
      rw [asymmetricLaplacePDFReal_of_lt hlam hmu_pos hz.1, max_eq_right hz.1.le,
        measureReal_Ioi_mm1WaitingMeasure_of_nonneg hlam.le hmu (sub_nonneg.mpr hz.2), sub_zero]
      have hexp : Real.exp (-(mu * z)) * Real.exp (-(mu - lam) * (t - z)) =
          Real.exp (-(mu - lam) * t) * Real.exp (-lam * z) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hcoef : (lam * mu / (lam + mu)) * (lam / mu) = lam ^ 2 / (lam + mu) := by
        field_simp [hmu_pos.ne', hsum.ne']
      calc
        lam * mu / (lam + mu) * Real.exp (-(mu * z)) *
            (lam / mu * Real.exp (-(mu - lam) * (t - z))) =
            ((lam * mu / (lam + mu)) * (lam / mu)) *
              (Real.exp (-(mu * z)) * Real.exp (-(mu - lam) * (t - z))) := by ring
        _ = (lam ^ 2 / (lam + mu) * Real.exp (-(mu - lam) * t)) * Real.exp (-lam * z) := by
            rw [hcoef, hexp]; ring
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, ← intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_const_mul,
      intervalIntegral_exp_mul_real (neg_ne_zero.mpr hlam.ne') 0 t]
    have hprod : Real.exp (-((mu - lam) * t)) * Real.exp (-(lam * t)) = Real.exp (-(mu * t)) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [mul_zero, Real.exp_zero, neg_mul]
    rw [← hprod]; field_simp [hlam.ne', hsum.ne']; ring
  have hIoi : (∫ z in Ioi t, asymmetricLaplacePDFReal 0 lam mu z *
        π.real (Ioi (t - max 0 z))) =
      (lam / (lam + mu)) * Real.exp (-mu * t) := by
    have hcongr : EqOn
        (fun z ↦ asymmetricLaplacePDFReal 0 lam mu z * π.real (Ioi (t - max 0 z)))
        (asymmetricLaplacePDFReal 0 lam mu) (Ioi t) := fun z (hz : t < z) ↦ by
      dsimp only
      rw [max_eq_right (ht.trans hz.le), measureReal_Ioi_mm1WaitingMeasure hlam.le hmu (t - z),
        ite_eq_right (not_le.mpr (sub_neg.mpr hz)), mul_one]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_asymmetricLaplacePDFReal_Ioi hlam hmu_pos ht]
    simp only [sub_zero, neg_mul]
  rw [hIic, hIoc, hIoi]; field_simp [hsum.ne', hsum'.ne']; ring

private lemma map_add_posPart_mm1WaitingMeasure_prod_asymmetricLaplaceMeasure
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu) :
    ((mm1WaitingMeasure lam mu).prod (asymmetricLaplaceMeasure 0 lam mu)).map
      (fun p : ℝ × ℝ ↦ p.1 + max 0 p.2) = mm1MaxOverlapMeasure lam mu := by
  have hmu_pos : 0 < mu := hlam.trans hmu
  let π := mm1WaitingMeasure lam mu
  let μZ := asymmetricLaplaceMeasure 0 lam mu
  have _ : IsProbabilityMeasure π := isProbabilityMeasure_mm1WaitingMeasure hlam.le hmu
  have _ : IsProbabilityMeasure μZ := isProbabilityMeasure_asymmetricLaplaceMeasure hlam hmu_pos 0
  have _ : IsProbabilityMeasure (mm1MaxOverlapMeasure lam mu) :=
    isProbabilityMeasure_mm1MaxOverlapMeasure hlam hmu
  let φ : ℝ × ℝ → ℝ := fun p ↦ p.1 + max 0 p.2
  have hφ : Measurable φ := by fun_prop
  have _ : IsProbabilityMeasure ((π.prod μZ).map φ) :=
    (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr inferInstance
  apply Measure.eq_of_cdf
  ext t
  by_cases ht : 0 ≤ t
  · rw [cdf_eq_real, ← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ,
      map_add_posPart_prod_measureReal_Ioi π μZ t,
      integral_mm1Waiting_Ioi_asymmetricLaplace hlam hmu ht,
      cdf_mm1MaxOverlapMeasure hlam hmu t, ite_eq_left ht]
  · have hzero : ((π.prod μZ).map φ) (Iic t) = 0 := by
      rw [Measure.map_apply hφ measurableSet_Iic]
      have hsub : φ ⁻¹' Iic t ⊆ Iio (0 : ℝ) ×ˢ univ := fun p hp ↦ by
        simp only [φ, mem_preimage, mem_Iic, mem_prod, mem_Iio, mem_univ, and_true] at hp ⊢
        linarith [le_max_left 0 p.2, lt_of_not_ge ht]
      refine measure_mono_null hsub ?_
      rw [Measure.prod_prod, mm1WaitingMeasure_Iio_zero, zero_mul]
    rw [cdf_eq_real, measureReal_def, hzero, ENNReal.toReal_zero,
      cdf_mm1MaxOverlapMeasure hlam hmu t, ite_eq_right ht]

/-- **Steady-State One-Step Maximum-Overlap Law**: if `0 < lam < mu`, `W` has law
`mm1WaitingMeasure lam mu`, `S` has law `expMeasure mu`, `A` has law `expMeasure lam`, `S` and `A`
are independent, and `W` is independent of `(S, A)`, then `ω ↦ maxOverlapFunc (W ω) (S ω) (A ω)`
has law `mm1MaxOverlapMeasure lam mu`. -/
theorem hasLaw_maxOverlapFunc_mm1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W S A : Ω → ℝ} {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu)
    (hW : HasLaw W (mm1WaitingMeasure lam mu) P) (hS : HasLaw S (expMeasure mu) P)
    (hA : HasLaw A (expMeasure lam) P) (hSA : IndepFun S A P)
    (hWSA : IndepFun W (fun ω ↦ (S ω, A ω)) P) :
    HasLaw (fun ω ↦ maxOverlapFunc (W ω) (S ω) (A ω)) (mm1MaxOverlapMeasure lam mu) P := by
  have _ : IsProbabilityMeasure (mm1WaitingMeasure lam mu) :=
    isProbabilityMeasure_mm1WaitingMeasure hlam.le hmu
  have _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let Z : Ω → ℝ := fun ω ↦ S ω - A ω
  have hZ : HasLaw Z (asymmetricLaplaceMeasure 0 lam mu) P := hasLaw_sub_expMeasure hSA hS hA
  have hWZ : IndepFun W Z P :=
    hWSA.comp measurable_id (measurable_fst.sub measurable_snd)
  have hpair : HasLaw (fun ω ↦ (W ω, Z ω))
      ((mm1WaitingMeasure lam mu).prod (asymmetricLaplaceMeasure 0 lam mu)) P :=
    hWZ.hasLaw_prod hW hZ
  have hsum : HasLaw (fun ω ↦ W ω + max 0 (Z ω)) (mm1MaxOverlapMeasure lam mu) P := by
    rw [← map_add_posPart_mm1WaitingMeasure_prod_asymmetricLaplaceMeasure hlam hmu]
    exact (hasLaw_map (X := fun p : ℝ × ℝ ↦ p.1 + max 0 p.2) (by fun_prop)).fun_comp hpair
  refine hsum.congr ?_
  filter_upwards [ae_nonneg_of_hasLaw_mm1WaitingMeasure hW] with ω hWω
  exact maxOverlapFunc_eq_add_posPart hWω (S ω) (A ω)

/-- **Steady-State Indicator Maximum-Overlap Law**: under the independent steady-state coupling of
`W` (`mm1WaitingMeasure lam mu`), `S` (`expMeasure mu`), and `A` (`expMeasure lam`) for
`0 < lam < mu`, the indicator representation
`W * 1_{S < A} + (W + S - A) * 1_{A ≤ S}` has law `mm1MaxOverlapMeasure lam mu`. -/
theorem hasLaw_maxOverlap_indicator_mm1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W S A : Ω → ℝ} {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu)
    (hW : HasLaw W (mm1WaitingMeasure lam mu) P) (hS : HasLaw S (expMeasure mu) P)
    (hA : HasLaw A (expMeasure lam) P) (hSA : IndepFun S A P)
    (hWSA : IndepFun W (fun ω ↦ (S ω, A ω)) P) :
    HasLaw
      (fun ω ↦ W ω * ({ω' : Ω | S ω' < A ω'}.indicator 1 ω) +
        (W ω + S ω - A ω) * ({ω' : Ω | A ω' ≤ S ω'}.indicator 1 ω))
      (mm1MaxOverlapMeasure lam mu) P := by
  refine (hasLaw_maxOverlapFunc_mm1 hlam hmu hW hS hA hSA hWSA).congr ?_
  filter_upwards [ae_nonneg_of_hasLaw_mm1WaitingMeasure hW] with ω hWω
  exact (maxOverlapFunc_rv_eq_indicator W S A hWω).symm

/-- **Steady-State Maximum-Overlap Tail Formula**: for `0 < lam < mu`, any random variable `M` with
law `mm1MaxOverlapMeasure lam mu`, and `0 ≤ t`,
`P.real {ω | t < M ω} = (2 * lam / (mu + lam)) * exp (-(mu - lam) * t)`. -/
theorem probReal_mm1MaxOverlap_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → ℝ} {lam mu t : ℝ} (hlam : 0 < lam) (hmu : lam < mu)
    (hM : HasLaw M (mm1MaxOverlapMeasure lam mu) P) (ht : 0 ≤ t) :
    P.real {ω | t < M ω} = (2 * lam / (mu + lam)) * Real.exp (-(mu - lam) * t) := by
  rw [hM.measureReal_eq measurableSet_Ioi]
  exact measureReal_Ioi_mm1MaxOverlapMeasure_of_nonneg hlam hmu ht

/-- Direct one-step coupling tail distribution formula for
`W * 1_{S < A} + (W + S - A) * 1_{A ≤ S}` on `0 ≤ t` (`0 < lam < mu`). -/
theorem probReal_maxOverlap_indicator_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W S A : Ω → ℝ} {lam mu t : ℝ} (hlam : 0 < lam) (hmu : lam < mu)
    (hW : HasLaw W (mm1WaitingMeasure lam mu) P) (hS : HasLaw S (expMeasure mu) P)
    (hA : HasLaw A (expMeasure lam) P) (hSA : IndepFun S A P)
    (hWSA : IndepFun W (fun ω ↦ (S ω, A ω)) P) (ht : 0 ≤ t) :
    P.real {ω | t < W ω * ({ω' : Ω | S ω' < A ω'}.indicator 1 ω) +
        (W ω + S ω - A ω) * ({ω' : Ω | A ω' ≤ S ω'}.indicator 1 ω)} =
      (2 * lam / (mu + lam)) * Real.exp (-(mu - lam) * t) :=
  probReal_mm1MaxOverlap_gt hlam hmu
    (hasLaw_maxOverlap_indicator_mm1 hlam hmu hW hS hA hSA hWSA) ht

namespace IsMM1Queue

variable {Ω : Type*} [MeasurableSpace Ω] {lam mu : ℝ} {S A : ℕ → Ω → ℝ} {P : Measure Ω}

private lemma ae_forall_service_nonneg (hQ : IsMM1Queue lam mu S A P) :
    ∀ᵐ ω ∂P, ∀ k, 0 ≤ S k ω :=
  ae_all_iff.mpr fun k ↦ (ae_pos_of_hasLaw_expMeasure (hQ.hasLaw_service k)).mono fun _ h ↦ h.le

private lemma ae_forall_arrival_nonneg (hQ : IsMM1Queue lam mu S A P) :
    ∀ᵐ ω ∂P, ∀ k, 0 ≤ A k ω :=
  ae_all_iff.mpr fun k ↦ (ae_pos_of_hasLaw_expMeasure (hQ.hasLaw_arrival k)).mono fun _ h ↦ h.le

section StationaryAndTransientQueue

variable [IsProbabilityMeasure P]

/-- **Stationary Adjacent Maximum-Overlap Law**: in an underloaded $M/M/1$ queue (`lam < mu`), if
`W₀` is measurable, independent of `(S, A)`, and distributed as `mm1WaitingMeasure lam mu`, then
for every `n : ℕ` the adjacent maximum overlap `maxAdjOverlap` has law
`mm1MaxOverlapMeasure lam mu`. -/
theorem hasLaw_maxAdjOverlap_mm1MaxOverlapMeasure (hQ : IsMM1Queue lam mu S A P) (hmu : lam < mu)
    {W₀ : Ω → ℝ} (hW₀_meas : Measurable W₀) (hW₀_law : HasLaw W₀ (mm1WaitingMeasure lam mu) P)
    (hW₀_indep : IndepFun W₀ (fun ω n ↦ (S n ω, A n ω)) P) (n : ℕ) :
    HasLaw (fun ω ↦ maxAdjOverlap (W₀ ω) (fun k ↦ S k ω) (fun k ↦ A k ω) n)
      (mm1MaxOverlapMeasure lam mu) P := by
  have hWn_law := hQ.hasLaw_lindleyWait_mm1WaitingMeasure hmu hW₀_meas hW₀_law hW₀_indep n
  have hWn_indep := hQ.indepFun_lindleyWait_pair hW₀_meas hW₀_indep n
  have hfunc := hasLaw_maxOverlapFunc_mm1 hQ.lam_pos hmu hWn_law (hQ.hasLaw_service n)
    (hQ.hasLaw_arrival n) (hQ.indepFun_step n) hWn_indep
  refine hfunc.congr ?_
  filter_upwards [ae_nonneg_of_hasLaw_mm1WaitingMeasure hW₀_law, ae_forall_service_nonneg hQ,
    ae_forall_arrival_nonneg hQ] with ω hW₀ω hSω hAω
  exact maxAdjOverlap_eq_maxOverlapFunc hW₀ω hSω hAω n

/-- **Stationary All-Customer Maximum-Overlap Law**: in an underloaded $M/M/1$ queue (`lam < mu`)
with stationary independent initial waiting time `W₀`, for every customer `1 ≤ n` the all-customer
supremum `maxOverlap (W₀ ω) (S · ω) (A · ω) n` has law `mm1MaxOverlapMeasure lam mu`. -/
theorem hasLaw_maxOverlap_mm1MaxOverlapMeasure (hQ : IsMM1Queue lam mu S A P) (hmu : lam < mu)
    {W₀ : Ω → ℝ} (hW₀_meas : Measurable W₀) (hW₀_law : HasLaw W₀ (mm1WaitingMeasure lam mu) P)
    (hW₀_indep : IndepFun W₀ (fun ω n ↦ (S n ω, A n ω)) P) {n : ℕ} (hn : 1 ≤ n) :
    HasLaw (fun ω ↦ maxOverlap (W₀ ω) (fun k ↦ S k ω) (fun k ↦ A k ω) n)
      (mm1MaxOverlapMeasure lam mu) P := by
  refine (hasLaw_maxAdjOverlap_mm1MaxOverlapMeasure hQ hmu hW₀_meas hW₀_law hW₀_indep n).congr ?_
  filter_upwards [ae_forall_service_nonneg hQ, ae_forall_arrival_nonneg hQ] with ω hSω hAω
  exact maxOverlap_eq_maxAdjOverlap (W₀ ω) hSω hAω hn

/-- **Stationary All-Customer Maximum-Overlap Tail Formula**: in a stationary underloaded $M/M/1$
queue (`lam < mu`), for every customer `1 ≤ n` and threshold `0 ≤ t`, customer `n`'s upper-tail
maximum-overlap probability equals `(2 * lam / (mu + lam)) * exp (-(mu - lam) * t)`. -/
theorem probReal_stationary_maxOverlap_gt (hQ : IsMM1Queue lam mu S A P) (hmu : lam < mu)
    {W₀ : Ω → ℝ} (hW₀_meas : Measurable W₀) (hW₀_law : HasLaw W₀ (mm1WaitingMeasure lam mu) P)
    (hW₀_indep : IndepFun W₀ (fun ω n ↦ (S n ω, A n ω)) P) {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < maxOverlap (W₀ ω) (fun k ↦ S k ω) (fun k ↦ A k ω) n} =
      (2 * lam / (mu + lam)) * Real.exp (-(mu - lam) * t) :=
  probReal_mm1MaxOverlap_gt hQ.lam_pos hmu
    (hasLaw_maxOverlap_mm1MaxOverlapMeasure hQ hmu hW₀_meas hW₀_law hW₀_indep hn) ht

/-- **Transient Maximum-Overlap Tail Convergence**: in an underloaded $M/M/1$ queue (`lam < mu`),
for any measurable, almost surely nonnegative initial waiting time `W₀` independent of `(S, A)` and
any `0 ≤ t`, customer `n`'s all-customer maximum-overlap tail probability converges as `n → ∞` to
`(2 * lam / (mu + lam)) * exp (-(mu - lam) * t)`. -/
theorem tendsto_measureReal_Ioi_maxOverlap (hQ : IsMM1Queue lam mu S A P) (hmu : lam < mu)
    {W₀ : Ω → ℝ} (hW₀_meas : Measurable W₀) (hW₀_nonneg : 0 ≤ᵐ[P] W₀)
    (hW₀_indep : IndepFun W₀ (fun ω n ↦ (S n ω, A n ω)) P) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto
      (fun n ↦ P.real {ω | t < maxOverlap (W₀ ω) (fun k ↦ S k ω) (fun k ↦ A k ω) n})
      atTop (𝓝 ((2 * lam / (mu + lam)) * Real.exp (-(mu - lam) * t))) := by
  have hlam : 0 < lam := hQ.lam_pos
  have hmu_pos : 0 < mu := hQ.mu_pos
  let μZ := asymmetricLaplaceMeasure 0 lam mu
  have _ : IsProbabilityMeasure μZ := isProbabilityMeasure_asymmetricLaplaceMeasure hlam hmu_pos 0
  let Wn : ℕ → Ω → ℝ := fun n ω ↦ lindleyWait (W₀ ω) (fun k ↦ S k ω) (fun k ↦ A k ω) n
  have hWn_meas (n : ℕ) : Measurable (Wn n) :=
    measurable_lindleyWait hW₀_meas (fun k _ ↦ hQ.measurable_service k)
      (fun k _ ↦ hQ.measurable_arrival k)
  have hstep_eq (n : ℕ) :
      P.real {ω | t < Wn n ω + max 0 (S n ω - A n ω)} =
        ∫ z, P.real {ω | t - max 0 z < Wn n ω} ∂μZ := by
    let πn := P.map (Wn n)
    have _ : IsProbabilityMeasure πn :=
      (Measure.isProbabilityMeasure_map_iff (hWn_meas n).aemeasurable).mpr inferInstance
    have hWn_law : HasLaw (Wn n) πn P := hasLaw_map (hWn_meas n).aemeasurable
    have hZn_law : HasLaw (fun ω ↦ S n ω - A n ω) μZ P :=
      hQ.hasLaw_sub_asymmetricLaplaceMeasure n
    have hWn_indep : IndepFun (Wn n) (fun ω ↦ S n ω - A n ω) P :=
      (hQ.indepFun_lindleyWait_pair hW₀_meas hW₀_indep n).comp
        measurable_id (measurable_fst.sub measurable_snd)
    have hpair : HasLaw (fun ω ↦ (Wn n ω, S n ω - A n ω)) (πn.prod μZ) P :=
      hWn_indep.hasLaw_prod hWn_law hZn_law
    have hsum : HasLaw (fun ω ↦ Wn n ω + max 0 (S n ω - A n ω))
        ((πn.prod μZ).map (fun p : ℝ × ℝ ↦ p.1 + max 0 p.2)) P :=
      (hasLaw_map (X := fun p : ℝ × ℝ ↦ p.1 + max 0 p.2) (by fun_prop)).fun_comp hpair
    refine (hsum.measureReal_eq measurableSet_Ioi).trans
      ((map_add_posPart_prod_measureReal_Ioi πn μZ t).trans ?_)
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    exact (hWn_law.measureReal_eq measurableSet_Ioi).symm
  have htend_step : Tendsto (fun n ↦ P.real {ω | t < Wn n ω + max 0 (S n ω - A n ω)}) atTop
      (𝓝 ((2 * lam / (mu + lam)) * Real.exp (-(mu - lam) * t))) := by
    simp_rw [hstep_eq]
    rw [← integral_mm1Waiting_Ioi_asymmetricLaplace hlam hmu ht]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ ?_) (integrable_const 1) (fun n ↦ ae_of_all _ fun z ↦ ?_) (ae_of_all _ fun z ↦ ?_)
    · have _ : IsProbabilityMeasure (P.map (Wn n)) :=
        (Measure.isProbabilityMeasure_map_iff (hWn_meas n).aemeasurable).mpr inferInstance
      have hfn : (fun z : ℝ ↦ P.real {ω | t - max 0 z < Wn n ω}) =
          fun z ↦ (P.map (Wn n)).real (Ioi (t - max 0 z)) := by
        ext z
        exact (hasLaw_map (hWn_meas n).aemeasurable).measureReal_eq measurableSet_Ioi
      rw [hfn]
      exact (measurable_measureReal_Ioi_sub_posPart (P.map (Wn n)) t).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    · exact hQ.tendsto_measureReal_Ioi_lindleyWait hmu hW₀_meas hW₀_nonneg hW₀_indep
        (t - max 0 z)
  refine htend_step.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [measureReal_def]
  congr 1
  refine measure_congr ?_
  filter_upwards [hW₀_nonneg, ae_forall_service_nonneg hQ, ae_forall_arrival_nonneg hQ]
    with ω hW₀ω hSω hAω
  have hWnω : 0 ≤ Wn n ω := lindleyWait_nonneg hW₀ω (fun k ↦ S k ω) (fun k ↦ A k ω) n
  have heq : maxOverlap (W₀ ω) (fun k ↦ S k ω) (fun k ↦ A k ω) n =
      Wn n ω + max 0 (S n ω - A n ω) := by
    rw [maxOverlap_eq_maxOverlapFunc hW₀ω hSω hAω hn, maxOverlapFunc_eq_add_posPart hWnω]
  exact iff_of_eq (congrArg (t < ·) heq.symm)

/-- Specialization of `tendsto_measureReal_Ioi_maxOverlap` to an initially empty $M/M/1$ queue
(`W₀ = 0`). -/
theorem tendsto_measureReal_Ioi_maxOverlap_zero (hQ : IsMM1Queue lam mu S A P)
    (hmu : lam < mu) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto
      (fun n ↦ P.real {ω | t < maxOverlap 0 (fun k ↦ S k ω) (fun k ↦ A k ω) n})
      atTop (𝓝 ((2 * lam / (mu + lam)) * Real.exp (-(mu - lam) * t))) :=
  tendsto_measureReal_Ioi_maxOverlap hQ hmu measurable_const (ae_of_all _ fun _ ↦ le_rfl)
    (indepFun_const_left 0 _) ht

end StationaryAndTransientQueue

end IsMM1Queue

end LawDerivationAndQueueBridges

/-! ### 3. Raw Moments and Variance -/

section MomentsAndVariance

/-- Every integer power `x ↦ x ^ p` is integrable under `mm1MaxOverlapMeasure lam mu` for all
`lam, mu : ℝ`. -/
theorem integrable_pow_mm1MaxOverlapMeasure (lam mu : ℝ) (p : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ p) (mm1MaxOverlapMeasure lam mu) := by
  rw [mm1MaxOverlapMeasure_def]
  split_ifs with h
  · exact _root_.Integrable.atomMixture (integrable_pow_expMeasure (sub_pos.mpr h.2) p) 0
      (mm1MaxOverlapZeroWeight lam mu)
  · exact integrable_zero_measure

/-- Positive integer raw moments of `mm1MaxOverlapMeasure lam mu` for `0 < lam < mu` and `1 ≤ p`:
`∫ x, x ^ p ∂mm1MaxOverlapMeasure lam mu = (2 * lam / (mu + lam)) * (p! / (mu - lam) ^ p)`. -/
theorem integral_pow_mm1MaxOverlapMeasure {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu)
    {p : ℕ} (hp : 1 ≤ p) :
    ∫ x, x ^ p ∂mm1MaxOverlapMeasure lam mu =
      (2 * lam / (mu + lam)) * ((Nat.factorial p : ℝ) / (mu - lam) ^ p) := by
  have hsub : 0 < mu - lam := sub_pos.mpr hmu
  have hp0 : p ≠ 0 := Nat.one_le_iff_ne_zero.mp hp
  rw [mm1MaxOverlapMeasure_of_pos_of_lt hlam hmu,
    Measure.integral_atomMixture _ _ _ _ (integrable_pow_expMeasure hsub p),
    one_sub_coe_mm1MaxOverlapZeroWeight hlam hmu, integral_pow_expMeasure hsub p,
    zero_pow hp0, smul_zero, zero_add, smul_eq_mul]

/-- Mean of `mm1MaxOverlapMeasure lam mu` for `0 < lam < mu`:
`∫ x, x ∂mm1MaxOverlapMeasure lam mu = 2 * lam / ((mu + lam) * (mu - lam))`. -/
theorem integral_id_mm1MaxOverlapMeasure {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu) :
    ∫ x, x ∂mm1MaxOverlapMeasure lam mu = 2 * lam / ((mu + lam) * (mu - lam)) := by
  have hsub : 0 < mu - lam := sub_pos.mpr hmu
  have hsum : 0 < mu + lam := add_pos (hlam.trans hmu) hlam
  have h := integral_pow_mm1MaxOverlapMeasure hlam hmu le_rfl
  simp only [pow_one, Nat.factorial_one, Nat.cast_one] at h
  rw [h]
  field_simp [hsum.ne', hsub.ne']

/-- The identity belongs to `L²(mm1MaxOverlapMeasure lam mu)` for all `lam, mu : ℝ`. -/
theorem memLp_id_mm1MaxOverlapMeasure (lam mu : ℝ) :
    MemLp id 2 (mm1MaxOverlapMeasure lam mu) := by
  rw [mm1MaxOverlapMeasure_def]
  split_ifs with h
  · rw [Measure.atomMixture_def]
    have hdirac : MemLp id 2 (Measure.dirac (0 : ℝ)) := memLp_dirac (by simp)
    exact (hdirac.smul_measure (by simp)).add_measure
      ((memLp_id_expMeasure (sub_pos.mpr h.2)).smul_measure (by simp))
  · simp

/-- Variance of `mm1MaxOverlapMeasure lam mu` for `0 < lam < mu`:
`Var[id; mm1MaxOverlapMeasure lam mu] = 4 * lam * mu / ((lam + mu) ^ 2 * (mu - lam) ^ 2)`. -/
theorem variance_id_mm1MaxOverlapMeasure {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu) :
    variance id (mm1MaxOverlapMeasure lam mu) =
      4 * lam * mu / ((lam + mu) ^ 2 * (mu - lam) ^ 2) := by
  have hsub : 0 < mu - lam := sub_pos.mpr hmu
  have hsum : 0 < mu + lam := add_pos (hlam.trans hmu) hlam
  have hsum' : 0 < lam + mu := add_pos hlam (hlam.trans hmu)
  have _ : IsProbabilityMeasure (expMeasure (mu - lam)) := isProbabilityMeasure_expMeasure hsub
  rw [mm1MaxOverlapMeasure_of_pos_of_lt hlam hmu,
    Measure.variance_id_atomMixture _ 0 _ (memLp_id_expMeasure hsub),
    one_sub_coe_mm1MaxOverlapZeroWeight hlam hmu,
    coe_mm1MaxOverlapZeroWeight_of_pos_of_lt hlam hmu,
    variance_id_expMeasure hsub, integral_id_expMeasure hsub]
  field_simp [hsum.ne', hsum'.ne', hsub.ne']
  ring

/-- Every integer power `ω ↦ M ω ^ p` of a random variable `M` with law
`mm1MaxOverlapMeasure lam mu` is integrable. -/
theorem integrable_pow_mm1MaxOverlap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → ℝ} {lam mu : ℝ} (hM : HasLaw M (mm1MaxOverlapMeasure lam mu) P) (p : ℕ) :
    Integrable (fun ω ↦ M ω ^ p) P :=
  hM.integrable_fun_comp (integrable_pow_mm1MaxOverlapMeasure lam mu p)

/-- Raw integral moment formula `∫ ω, M ω ^ p ∂P` for `0 < lam < mu`, `1 ≤ p`, and any random
variable `M` with law `mm1MaxOverlapMeasure lam mu`. -/
theorem integral_pow_mm1MaxOverlap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → ℝ} {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu)
    (hM : HasLaw M (mm1MaxOverlapMeasure lam mu) P) {p : ℕ} (hp : 1 ≤ p) :
    ∫ ω, M ω ^ p ∂P = (2 * lam / (mu + lam)) * ((Nat.factorial p : ℝ) / (mu - lam) ^ p) := by
  rw [← Function.comp_def (fun x : ℝ ↦ x ^ p) M, hM.integral_comp (by fun_prop),
    integral_pow_mm1MaxOverlapMeasure hlam hmu hp]

/-- **Steady-State Maximum-Overlap Moments**: for `0 < lam < mu`, `1 ≤ p`, and any random variable
`M` with law `mm1MaxOverlapMeasure lam mu`,
`moment M p P = (2 * lam / (mu + lam)) * (p! / (mu - lam) ^ p)`. -/
theorem moment_mm1MaxOverlap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → ℝ} {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu)
    (hM : HasLaw M (mm1MaxOverlapMeasure lam mu) P) {p : ℕ} (hp : 1 ≤ p) :
    moment M p P = (2 * lam / (mu + lam)) * ((Nat.factorial p : ℝ) / (mu - lam) ^ p) := by
  rw [moment_def]
  exact integral_pow_mm1MaxOverlap hlam hmu hM hp

/-- Square-integrability `MemLp M 2 P` for any random variable `M` with law
`mm1MaxOverlapMeasure lam mu`. -/
theorem memLp_mm1MaxOverlap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → ℝ} {lam mu : ℝ} (hM : HasLaw M (mm1MaxOverlapMeasure lam mu) P) :
    MemLp M 2 P :=
  hM.memLp (memLp_id_mm1MaxOverlapMeasure lam mu)

/-- **Steady-State Maximum-Overlap Variance**: for `0 < lam < mu` and any random variable `M` with
law `mm1MaxOverlapMeasure lam mu`,
`variance M P = 4 * lam * mu / ((lam + mu) ^ 2 * (mu - lam) ^ 2)`. -/
theorem variance_mm1MaxOverlap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → ℝ} {lam mu : ℝ} (hlam : 0 < lam) (hmu : lam < mu)
    (hM : HasLaw M (mm1MaxOverlapMeasure lam mu) P) :
    variance M P = 4 * lam * mu / ((lam + mu) ^ 2 * (mu - lam) ^ 2) := by
  rw [hM.variance_eq, variance_id_mm1MaxOverlapMeasure hlam hmu]

end MomentsAndVariance

/-! ### 4. Laplace Transform and Moment-Generating Function -/

section LaplaceAndMGF

/-- Exact exponential-moment integrability domain of `mm1MaxOverlapMeasure lam mu` for
`0 < lam < mu`: `x ↦ exp (t * x)` is integrable iff `t < mu - lam`. -/
theorem integrable_exp_mul_mm1MaxOverlapMeasure_iff {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : lam < mu) (t : ℝ) :
    Integrable (fun x ↦ Real.exp (t * x)) (mm1MaxOverlapMeasure lam mu) ↔ t < mu - lam := by
  rw [mm1MaxOverlapMeasure_of_pos_of_lt hlam hmu]
  change t ∈ integrableExpSet id
    ((expMeasure (mu - lam)).atomMixture 0 (mm1MaxOverlapZeroWeight lam mu)) ↔ t < mu - lam
  rw [Measure.integrableExpSet_id_atomMixture,
    ite_eq_right (mm1MaxOverlapZeroWeight_ne_one_of_pos_of_lt hlam hmu),
    integrableExpSet_id_expMeasure (sub_pos.mpr hmu), mem_Iio]

/-- Moment-generating function of `mm1MaxOverlapMeasure lam mu` for `0 < lam < mu` and
`t < mu - lam`:
`(mu - lam) / (mu + lam) + 2 * lam * (mu - lam) / ((mu + lam) * (mu - lam - t))`. -/
theorem mgf_id_mm1MaxOverlapMeasure {lam mu t : ℝ} (hlam : 0 < lam) (hmu : lam < mu)
    (ht : t < mu - lam) :
    mgf id (mm1MaxOverlapMeasure lam mu) t =
      (mu - lam) / (mu + lam) + 2 * lam * (mu - lam) / ((mu + lam) * (mu - lam - t)) := by
  have hsub : 0 < mu - lam := sub_pos.mpr hmu
  have hexp_mem : t ∈ integrableExpSet id
      ((expMeasure (mu - lam)).atomMixture 0 (mm1MaxOverlapZeroWeight lam mu)) := by
    rw [Measure.integrableExpSet_id_atomMixture]
    split_ifs
    · exact mem_univ t
    · rwa [integrableExpSet_id_expMeasure hsub, mem_Iio]
  rw [mm1MaxOverlapMeasure_of_pos_of_lt hlam hmu,
    Measure.mgf_id_atomMixture _ 0 _ t hexp_mem,
    one_sub_coe_mm1MaxOverlapZeroWeight hlam hmu,
    coe_mm1MaxOverlapZeroWeight_of_pos_of_lt hlam hmu, mgf_id_expMeasure hsub ht]
  simp only [mul_zero, Real.exp_zero, mul_one]
  rw [div_mul_div_comm]

/-- Exact Laplace-transform integrability domain for `0 < lam < mu` and any random variable `M`
with law `mm1MaxOverlapMeasure lam mu`: `ω ↦ exp (-θ * M ω)` is `P`-integrable iff
`0 < mu + θ - lam`. -/
theorem integrable_exp_neg_mul_mm1MaxOverlap_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → ℝ} {lam mu θ : ℝ} (hlam : 0 < lam) (hmu : lam < mu)
    (hM : HasLaw M (mm1MaxOverlapMeasure lam mu) P) :
    Integrable (fun ω ↦ Real.exp (-θ * M ω)) P ↔ 0 < mu + θ - lam := by
  have hmap : Integrable (fun ω ↦ Real.exp (-θ * M ω)) P ↔
      Integrable (fun x : ℝ ↦ Real.exp (-θ * x)) (mm1MaxOverlapMeasure lam mu) := by
    rw [← Function.comp_def (fun x : ℝ ↦ Real.exp (-θ * x)) M,
      ← integrable_map_measure (by fun_prop) hM.aemeasurable, hM.map_eq]
  rw [hmap, integrable_exp_mul_mm1MaxOverlapMeasure_iff hlam hmu (-θ)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Steady-State Maximum-Overlap Laplace Transform**: for `0 < lam < mu`, `0 < mu + θ - lam`, and
any random variable `M` with law `mm1MaxOverlapMeasure lam mu`, `∫ ω, exp (-θ * M ω) ∂P` equals
`(mu - lam) / (mu + lam) + 2 * lam * (mu - lam) / ((mu + lam) * (mu + θ - lam))`. -/
theorem laplace_mm1MaxOverlap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → ℝ} {lam mu θ : ℝ} (hlam : 0 < lam) (hmu : lam < mu)
    (hM : HasLaw M (mm1MaxOverlapMeasure lam mu) P) (hθ : 0 < mu + θ - lam) :
    ∫ ω, Real.exp (-θ * M ω) ∂P =
      (mu - lam) / (mu + lam) + 2 * lam * (mu - lam) / ((mu + lam) * (mu + θ - lam)) := by
  have hsub : 0 < mu - lam := sub_pos.mpr hmu
  have ht : -θ < mu - lam := by linarith
  have hint : Integrable (fun x : ℝ ↦ Real.exp (-θ * x)) (expMeasure (mu - lam)) :=
    (integrable_exp_mul_expMeasure_iff hsub).mpr ht
  rw [← Function.comp_def (fun x : ℝ ↦ Real.exp (-θ * x)) M, hM.integral_comp (by fun_prop),
    mm1MaxOverlapMeasure_of_pos_of_lt hlam hmu, Measure.integral_atomMixture _ 0 _ _ hint,
    one_sub_coe_mm1MaxOverlapZeroWeight hlam hmu,
    coe_mm1MaxOverlapZeroWeight_of_pos_of_lt hlam hmu, integral_expMeasure_eq_integral_Ioi hsub]
  simp only [mul_zero, Real.exp_zero, smul_eq_mul, mul_one]
  have hcongr : EqOn
      (fun x : ℝ ↦ (mu - lam) * Real.exp (-((mu - lam) * x)) * Real.exp (-θ * x))
      (fun x : ℝ ↦ (mu - lam) * Real.exp (-(mu + θ - lam) * x)) (Ioi 0) := fun x _ ↦ by
    dsimp only; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_exp_mul_Ioi (neg_lt_zero.mpr hθ) 0]
  simp only [mul_zero, Real.exp_zero]; field_simp [hθ.ne']

/-- **Steady-State Maximum-Overlap Moment-Generating Function**: for `0 < lam < mu`, `t < mu - lam`,
and any random variable `M` with law `mm1MaxOverlapMeasure lam mu`,
`mgf M P t = (mu - lam) / (mu + lam) + 2 * lam * (mu - lam) / ((mu + lam) * (mu - lam - t))`. -/
theorem mgf_mm1MaxOverlap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → ℝ} {lam mu t : ℝ} (hlam : 0 < lam) (hmu : lam < mu)
    (hM : HasLaw M (mm1MaxOverlapMeasure lam mu) P) (ht : t < mu - lam) :
    mgf M P t =
      (mu - lam) / (mu + lam) + 2 * lam * (mu - lam) / ((mu + lam) * (mu - lam - t)) := by
  rw [← congrFun (mgf_id_map hM.aemeasurable) t, hM.map_eq,
    mgf_id_mm1MaxOverlapMeasure hlam hmu ht]

end LaplaceAndMGF

/-! ### 5. Stationary $M/M/1$ Queue Specializations and Product-Space Witness -/

section StationarySpecializationsAndWitness

namespace IsMM1Queue

variable {Ω : Type*} [MeasurableSpace Ω] {lam mu : ℝ} {S A : ℕ → Ω → ℝ} {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- Every integer power of customer `n`'s all-customer maximum overlap (`1 ≤ n`) is integrable in a
stationary underloaded $M/M/1$ queue (`lam < mu`). -/
theorem integrable_pow_stationary_maxOverlap (hQ : IsMM1Queue lam mu S A P) (hmu : lam < mu)
    {W₀ : Ω → ℝ} (hW₀_meas : Measurable W₀) (hW₀_law : HasLaw W₀ (mm1WaitingMeasure lam mu) P)
    (hW₀_indep : IndepFun W₀ (fun ω n ↦ (S n ω, A n ω)) P) {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    Integrable (fun ω ↦ maxOverlap (W₀ ω) (fun k ↦ S k ω) (fun k ↦ A k ω) n ^ p) P :=
  integrable_pow_mm1MaxOverlap
    (hasLaw_maxOverlap_mm1MaxOverlapMeasure hQ hmu hW₀_meas hW₀_law hW₀_indep hn) p

/-- Raw integral `p`-th moment (`1 ≤ p`) of customer `n`'s all-customer maximum overlap (`1 ≤ n`) in
a stationary underloaded $M/M/1$ queue (`lam < mu`). -/
theorem integral_pow_stationary_maxOverlap (hQ : IsMM1Queue lam mu S A P) (hmu : lam < mu)
    {W₀ : Ω → ℝ} (hW₀_meas : Measurable W₀) (hW₀_law : HasLaw W₀ (mm1WaitingMeasure lam mu) P)
    (hW₀_indep : IndepFun W₀ (fun ω n ↦ (S n ω, A n ω)) P) {n : ℕ} (hn : 1 ≤ n)
    {p : ℕ} (hp : 1 ≤ p) :
    ∫ ω, maxOverlap (W₀ ω) (fun k ↦ S k ω) (fun k ↦ A k ω) n ^ p ∂P =
      (2 * lam / (mu + lam)) * ((Nat.factorial p : ℝ) / (mu - lam) ^ p) :=
  integral_pow_mm1MaxOverlap hQ.lam_pos hmu
    (hasLaw_maxOverlap_mm1MaxOverlapMeasure hQ hmu hW₀_meas hW₀_law hW₀_indep hn) hp

/-- `moment` formula (`1 ≤ p`) for customer `n`'s all-customer maximum overlap (`1 ≤ n`) in a
stationary underloaded $M/M/1$ queue (`lam < mu`). -/
theorem moment_stationary_maxOverlap (hQ : IsMM1Queue lam mu S A P) (hmu : lam < mu)
    {W₀ : Ω → ℝ} (hW₀_meas : Measurable W₀) (hW₀_law : HasLaw W₀ (mm1WaitingMeasure lam mu) P)
    (hW₀_indep : IndepFun W₀ (fun ω n ↦ (S n ω, A n ω)) P) {n : ℕ} (hn : 1 ≤ n)
    {p : ℕ} (hp : 1 ≤ p) :
    moment (fun ω ↦ maxOverlap (W₀ ω) (fun k ↦ S k ω) (fun k ↦ A k ω) n) p P =
      (2 * lam / (mu + lam)) * ((Nat.factorial p : ℝ) / (mu - lam) ^ p) :=
  moment_mm1MaxOverlap hQ.lam_pos hmu
    (hasLaw_maxOverlap_mm1MaxOverlapMeasure hQ hmu hW₀_meas hW₀_law hW₀_indep hn) hp

/-- Square-integrability of customer `n`'s all-customer maximum overlap (`1 ≤ n`) in a stationary
underloaded $M/M/1$ queue (`lam < mu`). -/
theorem memLp_stationary_maxOverlap (hQ : IsMM1Queue lam mu S A P) (hmu : lam < mu)
    {W₀ : Ω → ℝ} (hW₀_meas : Measurable W₀) (hW₀_law : HasLaw W₀ (mm1WaitingMeasure lam mu) P)
    (hW₀_indep : IndepFun W₀ (fun ω n ↦ (S n ω, A n ω)) P) {n : ℕ} (hn : 1 ≤ n) :
    MemLp (fun ω ↦ maxOverlap (W₀ ω) (fun k ↦ S k ω) (fun k ↦ A k ω) n) 2 P :=
  memLp_mm1MaxOverlap
    (hasLaw_maxOverlap_mm1MaxOverlapMeasure hQ hmu hW₀_meas hW₀_law hW₀_indep hn)

/-- Variance of customer `n`'s all-customer maximum overlap (`1 ≤ n`) in a stationary underloaded
$M/M/1$ queue (`lam < mu`). -/
theorem variance_stationary_maxOverlap (hQ : IsMM1Queue lam mu S A P) (hmu : lam < mu)
    {W₀ : Ω → ℝ} (hW₀_meas : Measurable W₀) (hW₀_law : HasLaw W₀ (mm1WaitingMeasure lam mu) P)
    (hW₀_indep : IndepFun W₀ (fun ω n ↦ (S n ω, A n ω)) P) {n : ℕ} (hn : 1 ≤ n) :
    variance (fun ω ↦ maxOverlap (W₀ ω) (fun k ↦ S k ω) (fun k ↦ A k ω) n) P =
      4 * lam * mu / ((lam + mu) ^ 2 * (mu - lam) ^ 2) :=
  variance_mm1MaxOverlap hQ.lam_pos hmu
    (hasLaw_maxOverlap_mm1MaxOverlapMeasure hQ hmu hW₀_meas hW₀_law hW₀_indep hn)

/-- Exact Laplace-transform integrability threshold for customer `n`'s all-customer maximum overlap
(`1 ≤ n`) in a stationary underloaded $M/M/1$ queue (`lam < mu`). -/
theorem integrable_exp_neg_mul_stationary_maxOverlap_iff (hQ : IsMM1Queue lam mu S A P)
    (hmu : lam < mu) {W₀ : Ω → ℝ} (hW₀_meas : Measurable W₀)
    (hW₀_law : HasLaw W₀ (mm1WaitingMeasure lam mu) P)
    (hW₀_indep : IndepFun W₀ (fun ω n ↦ (S n ω, A n ω)) P) {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} :
    Integrable
        (fun ω ↦ Real.exp (-θ * maxOverlap (W₀ ω) (fun k ↦ S k ω) (fun k ↦ A k ω) n)) P ↔
      0 < mu + θ - lam :=
  integrable_exp_neg_mul_mm1MaxOverlap_iff hQ.lam_pos hmu
    (hasLaw_maxOverlap_mm1MaxOverlapMeasure hQ hmu hW₀_meas hW₀_law hW₀_indep hn)

/-- Laplace transform of customer `n`'s all-customer maximum overlap (`1 ≤ n`) in a stationary
underloaded $M/M/1$ queue (`lam < mu`, `0 < mu + θ - lam`). -/
theorem laplace_stationary_maxOverlap (hQ : IsMM1Queue lam mu S A P) (hmu : lam < mu)
    {W₀ : Ω → ℝ} (hW₀_meas : Measurable W₀) (hW₀_law : HasLaw W₀ (mm1WaitingMeasure lam mu) P)
    (hW₀_indep : IndepFun W₀ (fun ω n ↦ (S n ω, A n ω)) P) {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ : 0 < mu + θ - lam) :
    ∫ ω, Real.exp (-θ * maxOverlap (W₀ ω) (fun k ↦ S k ω) (fun k ↦ A k ω) n) ∂P =
      (mu - lam) / (mu + lam) + 2 * lam * (mu - lam) / ((mu + lam) * (mu + θ - lam)) :=
  laplace_mm1MaxOverlap hQ.lam_pos hmu
    (hasLaw_maxOverlap_mm1MaxOverlapMeasure hQ hmu hW₀_meas hW₀_law hW₀_indep hn) hθ

/-- Moment-generating function of customer `n`'s all-customer maximum overlap (`1 ≤ n`) in a
stationary underloaded $M/M/1$ queue (`lam < mu`, `t < mu - lam`). -/
theorem mgf_stationary_maxOverlap (hQ : IsMM1Queue lam mu S A P) (hmu : lam < mu)
    {W₀ : Ω → ℝ} (hW₀_meas : Measurable W₀) (hW₀_law : HasLaw W₀ (mm1WaitingMeasure lam mu) P)
    (hW₀_indep : IndepFun W₀ (fun ω n ↦ (S n ω, A n ω)) P) {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : t < mu - lam) :
    mgf (fun ω ↦ maxOverlap (W₀ ω) (fun k ↦ S k ω) (fun k ↦ A k ω) n) P t =
      (mu - lam) / (mu + lam) + 2 * lam * (mu - lam) / ((mu + lam) * (mu - lam - t)) :=
  mgf_mm1MaxOverlap hQ.lam_pos hmu
    (hasLaw_maxOverlap_mm1MaxOverlapMeasure hQ hmu hW₀_meas hW₀_law hW₀_indep hn) ht

end IsMM1Queue

/-- Concrete product-space benchmark on `mm1StationaryPathMeasure (1 / 2) 1` (`lam = 1 / 2`,
`mu = 1`): customer `1`'s all-customer maximum overlap has law `mm1MaxOverlapMeasure (1 / 2) 1`
with zero-overlap atom `1 / 3`, positive-overlap probability `2 / 3`, mean `4 / 3`, variance
`32 / 9`, and Laplace transform `2 / 3` at `θ = 1 / 2`. -/
theorem mm1MaxOverlap_stationaryPath_half_one_stats :
    let P := mm1StationaryPathMeasure (1 / 2) 1
    let M₁ : ℝ × (ℕ → ℝ × ℝ) → ℝ :=
      fun p ↦ maxOverlap p.1 (fun k ↦ (p.2 k).1) (fun k ↦ (p.2 k).2) 1
    HasLaw M₁ (mm1MaxOverlapMeasure (1 / 2) 1) P ∧
      (mm1MaxOverlapMeasure (1 / 2) 1).real {0} = 1 / 3 ∧
      P.real {p | 0 < M₁ p} = 2 / 3 ∧
      moment M₁ 1 P = 4 / 3 ∧
      variance M₁ P = 32 / 9 ∧
      (∫ p, Real.exp (-(1 / 2 : ℝ) * M₁ p) ∂P) = 2 / 3 := by
  have hlam : (0 : ℝ) < 1 / 2 := by norm_num
  have hmu : (1 / 2 : ℝ) < 1 := by norm_num
  let P := mm1StationaryPathMeasure (1 / 2) 1
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_mm1StationaryPathMeasure hlam hmu
  have hQ := isMM1Queue_mm1StationaryPathMeasure hlam hmu
  have hW₀_law := hasLaw_fst_mm1StationaryPathMeasure hlam hmu
  have hW₀_indep := indepFun_fst_snd_mm1StationaryPathMeasure hlam hmu
  have hlaw : HasLaw
      (fun p : ℝ × (ℕ → ℝ × ℝ) ↦ maxOverlap p.1 (fun k ↦ (p.2 k).1) (fun k ↦ (p.2 k).2) 1)
      (mm1MaxOverlapMeasure (1 / 2) 1) P :=
    IsMM1Queue.hasLaw_maxOverlap_mm1MaxOverlapMeasure hQ hmu measurable_fst hW₀_law hW₀_indep
      le_rfl
  refine ⟨hlaw, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mm1MaxOverlapMeasure_real_singleton_zero hlam hmu]; norm_num
  · rw [probReal_mm1MaxOverlap_gt hlam hmu hlaw le_rfl]; norm_num
  · rw [moment_mm1MaxOverlap hlam hmu hlaw le_rfl]; norm_num
  · rw [variance_mm1MaxOverlap hlam hmu hlaw]; norm_num
  · rw [laplace_mm1MaxOverlap hlam hmu hlaw (by norm_num : (0 : ℝ) < 1 + 1 / 2 - 1 / 2)]; norm_num

end StationarySpecializationsAndWitness

end Papers.arxiv_2311_04387

end
