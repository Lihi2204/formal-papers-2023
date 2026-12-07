module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Dobson, "Models, metrics, and their
   formulas for typical electric power system resilience events", arXiv:2303.07930 (v2),
   https://arxiv.org/abs/2303.07930, DOI: https://doi.org/10.1109/TPWRS.2023.3300125. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2303_07930.ProcessDefs
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

import «Papers».arxiv_2303_07930.GeneralMetrics
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lognormal Rate Restore Process and Typical Resilience Event Example

Formalizes Section III-B (`Lognormal rate restore process`) and Section V (`Typical resilience
event example`) of Dobson (`arXiv:2303.07930v2`): the shifted lognormal restoration density and
cumulative curve, mean restoration time, area metric $\overline{A}$, inflection point
$t_{\mathrm{inflect}} = r_a + e^{\mu - \sigma^2}$, second-derivative convexity/concavity
analysis, local minimum time $t_*$ via the quadratic log-equation, exact nadir metric
$\overline{N} = -\min\{\overline{P}(t_*), \overline{P}(o_b)\}$, restoration durations
$\overline{D}_{\mathrm{GM}}$ and $\overline{D}_{95\%}^{\mathrm{ln}}$, and the median North
American NERC TADS transmission event parameters.

## Main definitions

* `Papers.«arxiv-2303.07930».stdNormalCDF`: standard normal CDF $\Phi(z)$.
* `Papers.«arxiv-2303.07930».lognormalRestoreDensity`: shifted lognormal density $f_r(t)$.
* `Papers.«arxiv-2303.07930».lognormalRestoreRate`: restore rate $\lambda_R(t) = n_c f_r(t)$.
* `Papers.«arxiv-2303.07930».lognormalInflectTime`: mode/inflection time
  $t_{\mathrm{inflect}} = r_a + e^{\mu - \sigma^2}$.
* `Papers.«arxiv-2303.07930».lognormalCriticalTime`: critical time $t_*$ in the convex regime.
* `Papers.«arxiv-2303.07930».lognormalRestoreDurationGM`: geometric mean / median duration
  $\overline{D}_{\mathrm{GM}} = e^{\mu}$.
* `Papers.«arxiv-2303.07930».lognormalRestoreDuration95`: 95% restoration duration
  $\overline{D}_{95\%}^{\mathrm{ln}} = \exp(\mu + \sigma q_{95})$.

## Source correspondence

* `relatemetricsARXIV2.tex` (`arXiv:2303.07930v2`), Section III-B,
  Equations `(averageRlognormal)`, `(areaRlognormal)`, `(202)`, `(210)`, `(tNlognormal0)`,
  `(tNlognormal)`, `(238)`, `(242)`, and Section V, lines 314–341.
-/

public section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2303_07930

section LognormalDefinitions

/-- Cumulative distribution function $\Phi(z)$ of the standard normal distribution
$\mathcal{N}(0, 1)$. -/
noncomputable def stdNormalCDF (z : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z

/-- Shifted lognormal probability density $f_r(t)$ on $(r_a, \infty)$ with log-location $\mu$ and
log-scale $\sigma$, vanishing for $t \le r_a$ (Equation `(averageRlognormal)`). -/
noncomputable def lognormalRestoreDensity (ra μ σ t : ℝ) : ℝ :=
  if ra < t then
    ((t - ra) * σ * Real.sqrt (2 * Real.pi))⁻¹ *
      Real.exp (-(Real.log (t - ra) - μ) ^ 2 / (2 * σ ^ 2))
  else 0

/-- Lognormal restoration rate $\lambda_R(t) = n_c f_r(t)$ (Section III-B, line 182). -/
noncomputable def lognormalRestoreRate (nc ra μ σ t : ℝ) : ℝ :=
  nc * lognormalRestoreDensity ra μ σ t

/-- Mode of the shifted lognormal density and inflection point of $\overline{R}(t)$ and
$\overline{P}(t)$, $t_{\mathrm{inflect}} = r_a + e^{\mu - \sigma^2}$ (line 200). -/
noncomputable def lognormalInflectTime (ra μ σ : ℝ) : ℝ :=
  ra + Real.exp (μ - σ ^ 2)

/-- Local minimum candidate time $t_*$ of $\overline{P}(t)$ in the convex regime
(Equation `(tNlognormal0)`). -/
noncomputable def lognormalCriticalTime (ra ob μ σ : ℝ) : ℝ :=
  ra + Real.exp (μ - σ ^ 2 -
    σ * Real.sqrt (σ ^ 2 - 2 * μ - 2 * Real.log (σ * Real.sqrt (2 * Real.pi) / ob)))

/-- Geometric mean and median restoration duration relative to $r_a$,
$\overline{D}_{\mathrm{GM}} = e^{\mu}$ (Equation `(242)`). -/
noncomputable def lognormalRestoreDurationGM (μ : ℝ) : ℝ :=
  Real.exp μ

/-- Duration relative to $r_a$ required to reach 95% restoration,
$\overline{D}_{95\%}^{\mathrm{ln}} = \exp(\mu + \sigma q_{95})$ where $\Phi(q_{95}) = 0.95$
(Equation `(242)`). -/
noncomputable def lognormalRestoreDuration95 (μ σ q95 : ℝ) : ℝ :=
  Real.exp (μ + σ * q95)

lemma stdNormalCDF_def :
    stdNormalCDF = fun z ↦ ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z := by
  unfold stdNormalCDF; rfl

@[simp]
lemma stdNormalCDF_apply (z : ℝ) :
    stdNormalCDF z = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z := by
  unfold stdNormalCDF; rfl

lemma lognormalRestoreDensity_def (ra μ σ : ℝ) :
    lognormalRestoreDensity ra μ σ = fun t ↦
      if ra < t then
        ((t - ra) * σ * Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-(Real.log (t - ra) - μ) ^ 2 / (2 * σ ^ 2))
      else 0 := by
  unfold lognormalRestoreDensity; rfl

@[simp]
lemma lognormalRestoreDensity_apply (ra μ σ t : ℝ) :
    lognormalRestoreDensity ra μ σ t =
      if ra < t then
        ((t - ra) * σ * Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-(Real.log (t - ra) - μ) ^ 2 / (2 * σ ^ 2))
      else 0 := by
  unfold lognormalRestoreDensity; rfl

lemma lognormalRestoreRate_def (nc ra μ σ : ℝ) :
    lognormalRestoreRate nc ra μ σ = fun t ↦ nc * lognormalRestoreDensity ra μ σ t := by
  unfold lognormalRestoreRate; rfl

@[simp]
lemma lognormalRestoreRate_apply (nc ra μ σ t : ℝ) :
    lognormalRestoreRate nc ra μ σ t = nc * lognormalRestoreDensity ra μ σ t := by
  unfold lognormalRestoreRate; rfl

lemma lognormalInflectTime_def (ra μ σ : ℝ) :
    lognormalInflectTime ra μ σ = ra + Real.exp (μ - σ ^ 2) := by
  unfold lognormalInflectTime; rfl

lemma lognormalCriticalTime_def (ra ob μ σ : ℝ) :
    lognormalCriticalTime ra ob μ σ =
      ra + Real.exp (μ - σ ^ 2 -
        σ * Real.sqrt (σ ^ 2 - 2 * μ - 2 * Real.log (σ * Real.sqrt (2 * Real.pi) / ob))) := by
  unfold lognormalCriticalTime; rfl

lemma lognormalRestoreDurationGM_def (μ : ℝ) :
    lognormalRestoreDurationGM μ = Real.exp μ := by
  unfold lognormalRestoreDurationGM; rfl

lemma lognormalRestoreDuration95_def (μ σ q95 : ℝ) :
    lognormalRestoreDuration95 μ σ q95 = Real.exp (μ + σ * q95) := by
  unfold lognormalRestoreDuration95; rfl

end LognormalDefinitions

section LognormalDensityAndMoments

private lemma disjoint_Ioc_Ioc (a b c : ℝ) : Disjoint (Ioc a b) (Ioc b c) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1

lemma lognormalRestoreDensity_of_lt {ra μ σ t : ℝ} (ht : ra < t) :
    lognormalRestoreDensity ra μ σ t =
      ((t - ra) * σ * Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-(Real.log (t - ra) - μ) ^ 2 / (2 * σ ^ 2)) := by
  rw [lognormalRestoreDensity_apply]
  exact ite_eq_left_iff.mpr fun h ↦ (h ht).elim

lemma lognormalRestoreDensity_of_le {ra μ σ t : ℝ} (ht : t ≤ ra) :
    lognormalRestoreDensity ra μ σ t = 0 := by
  rw [lognormalRestoreDensity_apply]
  exact ite_eq_right_iff.mpr fun h ↦ (not_lt_of_ge ht h).elim

lemma lognormalRestoreRate_of_le {nc ra μ σ t : ℝ} (ht : t ≤ ra) :
    lognormalRestoreRate nc ra μ σ t = 0 := by
  simp [ht]

lemma lognormalRestoreDensity_pos {ra μ σ t : ℝ} (hσ : 0 < σ) (ht : ra < t) :
    0 < lognormalRestoreDensity ra μ σ t := by
  rw [lognormalRestoreDensity_of_lt ht]
  refine mul_pos (inv_pos.mpr ?_) (Real.exp_pos _)
  exact mul_pos (mul_pos (sub_pos.mpr ht) hσ) (Real.sqrt_pos.mpr Real.two_pi_pos)

lemma lognormalRestoreDensity_nonneg (ra μ σ : ℝ) (hσ : 0 ≤ σ) (t : ℝ) :
    0 ≤ lognormalRestoreDensity ra μ σ t := by
  rw [lognormalRestoreDensity_apply]
  split_ifs with ht
  · refine mul_nonneg (inv_nonneg.mpr ?_) (Real.exp_nonneg _)
    exact mul_nonneg (mul_nonneg (sub_pos.mpr ht).le hσ) (Real.sqrt_nonneg _)
  · exact le_rfl

lemma lognormalRestoreRate_nonneg (nc ra μ σ : ℝ) (hnc : 0 ≤ nc) (hσ : 0 ≤ σ) (t : ℝ) :
    0 ≤ lognormalRestoreRate nc ra μ σ t :=
  mul_nonneg hnc (lognormalRestoreDensity_nonneg ra μ σ hσ t)

private noncomputable def lognormalTransform (ra μ σ x : ℝ) : ℝ :=
  ra + Real.exp (μ + σ * x)

private lemma hasDerivAt_lognormalTransform (ra μ σ x : ℝ) :
    HasDerivAt (lognormalTransform ra μ σ) (σ * Real.exp (μ + σ * x)) x := by
  unfold lognormalTransform
  have hlin : HasDerivAt (fun y : ℝ ↦ μ + σ * y) σ x := by
    simpa using ((hasDerivAt_id x).const_mul σ).const_add μ
  simpa [mul_comm] using hlin.exp.const_add ra

private lemma strictMono_lognormalTransform (ra μ σ : ℝ) (hσ : 0 < σ) :
    StrictMono (lognormalTransform ra μ σ) := by
  intro x y hxy
  unfold lognormalTransform
  linarith [Real.exp_lt_exp.mpr (show μ + σ * x < μ + σ * y by nlinarith)]

private lemma image_univ_lognormalTransform {ra μ σ : ℝ} (hσ : 0 < σ) :
    lognormalTransform ra μ σ '' univ = Ioi ra := by
  ext t
  simp only [mem_image, mem_univ, true_and, mem_Ioi, lognormalTransform]
  constructor
  · rintro ⟨x, rfl⟩
    exact lt_add_of_pos_right ra (Real.exp_pos _)
  · intro ht
    refine ⟨(Real.log (t - ra) - μ) / σ, ?_⟩
    have hpos : 0 < t - ra := sub_pos.mpr ht
    have heq : μ + σ * ((Real.log (t - ra) - μ) / σ) = Real.log (t - ra) := by
      field_simp [hσ.ne']
      ring
    rw [heq, Real.exp_log hpos, add_sub_cancel]

private lemma image_Iic_lognormalTransform {ra μ σ z : ℝ} (hσ : 0 < σ) :
    lognormalTransform ra μ σ '' Iic z = Ioc ra (lognormalTransform ra μ σ z) := by
  ext t
  simp only [mem_image, mem_Iic, mem_Ioc]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨lt_add_of_pos_right ra (Real.exp_pos _),
      (strictMono_lognormalTransform ra μ σ hσ).monotone hx⟩
  · rintro ⟨ht1, ht2⟩
    have hpos : 0 < t - ra := sub_pos.mpr ht1
    let x := (Real.log (t - ra) - μ) / σ
    have hφx : lognormalTransform ra μ σ x = t := by
      unfold lognormalTransform
      have heq : μ + σ * x = Real.log (t - ra) := by
        dsimp [x]
        field_simp [hσ.ne']
        ring
      rw [heq, Real.exp_log hpos, add_sub_cancel]
    refine ⟨x, ?_, hφx⟩
    by_contra hnot
    push Not at hnot
    have hlt := strictMono_lognormalTransform ra μ σ hσ hnot
    rw [hφx] at hlt
    exact not_lt_of_ge ht2 hlt

private lemma lognormalTransform_density_jacobian (ra μ σ : ℝ) (hσ : 0 < σ) (x : ℝ) :
    (σ * Real.exp (μ + σ * x)) *
      lognormalRestoreDensity ra μ σ (lognormalTransform ra μ σ x) =
      gaussianPDFReal 0 1 x := by
  have hgt : ra < lognormalTransform ra μ σ x :=
    lt_add_of_pos_right ra (Real.exp_pos _)
  have hsub : lognormalTransform ra μ σ x - ra = Real.exp (μ + σ * x) := by
    simp [lognormalTransform]
  rw [lognormalRestoreDensity_of_lt hgt, hsub, Real.log_exp, gaussianPDFReal_def]
  have hexp_ne : Real.exp (μ + σ * x) ≠ 0 := Real.exp_ne_zero _
  have hsq : -((μ + σ * x - μ) ^ 2) / (2 * σ ^ 2) = -(x - 0) ^ 2 / (2 * (1 : ℝ≥0)) := by
    have h1 : μ + σ * x - μ = σ * x := by ring
    rw [h1]
    push_cast
    field_simp [hσ.ne']
    ring
  rw [hsq]
  have hpref : (σ * Real.exp (μ + σ * x)) *
      ((Real.exp (μ + σ * x) * σ * Real.sqrt (2 * Real.pi))⁻¹) =
      (Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹ := by
    push_cast
    rw [mul_one]
    have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 :=
      (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
    field_simp [hσ.ne', hexp_ne, hsqrt_ne]
  calc
    (σ * Real.exp (μ + σ * x)) *
        (((Real.exp (μ + σ * x) * σ * Real.sqrt (2 * Real.pi))⁻¹) *
          Real.exp (-(x - 0) ^ 2 / (2 * (1 : ℝ≥0)))) =
      ((σ * Real.exp (μ + σ * x)) *
        ((Real.exp (μ + σ * x) * σ * Real.sqrt (2 * Real.pi))⁻¹)) *
        Real.exp (-(x - 0) ^ 2 / (2 * (1 : ℝ≥0))) := by ring
    _ = (Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹ *
        Real.exp (-(x - 0) ^ 2 / (2 * (1 : ℝ≥0))) := by rw [hpref]

lemma stdNormalCDF_eq_setIntegral (z : ℝ) :
    stdNormalCDF z = ∫ x in Iic z, gaussianPDFReal 0 1 x := by
  rw [stdNormalCDF_apply, cdf_eq_real, Measure.real,
    gaussianReal_apply_eq_integral 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0) (Iic z),
    ENNReal.toReal_ofReal]
  exact setIntegral_nonneg measurableSet_Iic fun x _ ↦ gaussianPDFReal_nonneg 0 1 x

private lemma integrableOn_lognormalRestoreDensity_Ioi_ra (ra μ σ : ℝ) (hσ : 0 < σ) :
    IntegrableOn (lognormalRestoreDensity ra μ σ) (Ioi ra) := by
  rw [← image_univ_lognormalTransform hσ,
    integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn MeasurableSet.univ
      (fun x _ ↦ (hasDerivAt_lognormalTransform ra μ σ x).hasDerivWithinAt)
      ((strictMono_lognormalTransform ra μ σ hσ).monotone.monotoneOn _)]
  refine (integrable_gaussianPDFReal 0 1).integrableOn.congr_fun
    (fun x _ ↦ ?_) MeasurableSet.univ
  rw [smul_eq_mul, lognormalTransform_density_jacobian ra μ σ hσ x]

private lemma integrableOn_lognormalRestoreDensity_Ioc_ra (ra μ σ : ℝ) :
    IntegrableOn (lognormalRestoreDensity ra μ σ) (Ioc 0 ra) :=
  (integrableOn_zero (μ := volume)).congr_fun
    (fun τ (hτ : τ ∈ Ioc 0 ra) ↦ (lognormalRestoreDensity_of_le hτ.2).symm) measurableSet_Ioc

/-- Equation `(averageRlognormal)`: the cumulative mean restore process for a shifted lognormal
restore rate $\lambda_R(t) = n_c f_r(t)$ is
$\overline{R}(t) = n_c \Phi((\ln(t - r_a) - \mu)/\sigma)$ for $t > r_a$ and $0$ for $t \le r_a$. -/
theorem lognormalRestoreCumulative_eq (nc ra μ σ t : ℝ) (hra : 0 ≤ ra) (hσ : 0 < σ) :
    restoreCumulative (lognormalRestoreRate nc ra μ σ) t =
      if ra < t then nc * stdNormalCDF ((Real.log (t - ra) - μ) / σ) else 0 := by
  by_cases ht : ra < t
  · rw [ite_eq_left_iff.mpr fun h ↦ (h ht).elim]
    have hpos : 0 < t - ra := sub_pos.mpr ht
    let z := (Real.log (t - ra) - μ) / σ
    have hφz : lognormalTransform ra μ σ z = t := by
      unfold lognormalTransform
      have heq : μ + σ * z = Real.log (t - ra) := by
        dsimp [z]
        field_simp [hσ.ne']
        ring
      rw [heq, Real.exp_log hpos, add_sub_cancel]
    have himg : lognormalTransform ra μ σ '' Iic z = Ioc ra t := by
      rw [image_Iic_lognormalTransform hσ, hφz]
    have hchg : ∫ τ in Ioc ra t, lognormalRestoreDensity ra μ σ τ =
        ∫ x in Iic z, gaussianPDFReal 0 1 x := by
      rw [← himg, integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Iic
        (fun x _ ↦ (hasDerivAt_lognormalTransform ra μ σ x).hasDerivWithinAt)
        ((strictMono_lognormalTransform ra μ σ hσ).monotone.monotoneOn _)]
      refine setIntegral_congr_fun measurableSet_Iic fun x _ ↦ ?_
      rw [smul_eq_mul, lognormalTransform_density_jacobian ra μ σ hσ x]
    have hzero_le : ∫ τ in Ioc 0 ra, lognormalRestoreDensity ra μ σ τ = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun τ (hτ : τ ∈ Ioc 0 ra) ↦
        lognormalRestoreDensity_of_le hτ.2
    have h_int_Ioc : IntegrableOn (lognormalRestoreDensity ra μ σ) (Ioc ra t) :=
      (integrableOn_lognormalRestoreDensity_Ioi_ra ra μ σ hσ).mono_set Ioc_subset_Ioi_self
    have hsplit : ∫ τ in Ioc 0 t, lognormalRestoreDensity ra μ σ τ =
        ∫ τ in Ioc ra t, lognormalRestoreDensity ra μ σ τ := by
      rw [← Ioc_union_Ioc_eq_Ioc hra ht.le,
        setIntegral_union (disjoint_Ioc_Ioc 0 ra t) measurableSet_Ioc
          (integrableOn_lognormalRestoreDensity_Ioc_ra ra μ σ) h_int_Ioc,
        hzero_le, zero_add]
    rw [restoreCumulative_def]; dsimp only
    simp only [lognormalRestoreRate_apply]
    rw [integral_const_mul, hsplit, hchg, stdNormalCDF_eq_setIntegral]
  · rw [ite_eq_right_iff.mpr fun h ↦ (ht h).elim]
    push Not at ht
    exact restoreCumulative_eq_zero_of_support
      (fun s hs ↦ lognormalRestoreRate_of_le hs.le) ht

lemma integrableOn_lognormalRestoreDensity (ra μ σ : ℝ) (hra : 0 ≤ ra) (hσ : 0 < σ) :
    IntegrableOn (lognormalRestoreDensity ra μ σ) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi hra]
  exact (integrableOn_lognormalRestoreDensity_Ioc_ra ra μ σ).union
    (integrableOn_lognormalRestoreDensity_Ioi_ra ra μ σ hσ)

lemma integral_lognormalRestoreDensity_eq_one (ra μ σ : ℝ) (hra : 0 ≤ ra) (hσ : 0 < σ) :
    ∫ τ in Ioi 0, lognormalRestoreDensity ra μ σ τ = 1 := by
  have hzero_le : ∫ τ in Ioc 0 ra, lognormalRestoreDensity ra μ σ τ = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun τ (hτ : τ ∈ Ioc 0 ra) ↦
      lognormalRestoreDensity_of_le hτ.2
  rw [← Ioc_union_Ioi_eq_Ioi hra,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (integrableOn_lognormalRestoreDensity_Ioc_ra ra μ σ)
      (integrableOn_lognormalRestoreDensity_Ioi_ra ra μ σ hσ),
    hzero_le, zero_add, ← image_univ_lognormalTransform hσ,
    integral_image_eq_integral_deriv_smul_of_monotoneOn MeasurableSet.univ
      (fun x _ ↦ (hasDerivAt_lognormalTransform ra μ σ x).hasDerivWithinAt)
      ((strictMono_lognormalTransform ra μ σ hσ).monotone.monotoneOn _),
    setIntegral_univ]
  have hcongr : ∫ x, (σ * Real.exp (μ + σ * x)) •
      lognormalRestoreDensity ra μ σ (lognormalTransform ra μ σ x) =
      ∫ x, gaussianPDFReal 0 1 x := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [smul_eq_mul, lognormalTransform_density_jacobian ra μ σ hσ x]
  rw [hcongr, integral_gaussianPDFReal_eq_one 0 one_ne_zero]

lemma integrableOn_lognormalRestoreRate (nc ra μ σ : ℝ) (hra : 0 ≤ ra) (hσ : 0 < σ) :
    IntegrableOn (lognormalRestoreRate nc ra μ σ) (Ioi 0) :=
  (integrableOn_lognormalRestoreDensity ra μ σ hra hσ).const_mul nc

lemma integral_lognormalRestoreRate_eq (nc ra μ σ : ℝ) (hra : 0 ≤ ra) (hσ : 0 < σ) :
    ∫ τ in Ioi 0, lognormalRestoreRate nc ra μ σ τ = nc := by
  simp only [lognormalRestoreRate_apply]
  rw [integral_const_mul, integral_lognormalRestoreDensity_eq_one ra μ σ hra hσ, mul_one]

private lemma integrable_gaussianPDFReal_mul_exp (μ σ : ℝ) :
    Integrable (fun x ↦ Real.exp (μ + σ * x) * gaussianPDFReal 0 1 x) := by
  have hint : Integrable (fun x ↦ Real.exp (σ * x)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal σ
  rw [gaussianReal_of_var_ne_zero 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0),
    integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hint
  refine (hint.const_mul (Real.exp μ)).congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [toReal_gaussianPDF, Real.exp_add]
  ring

private lemma integral_gaussianPDFReal_mul_exp (μ σ : ℝ) :
    ∫ x, Real.exp (μ + σ * x) * gaussianPDFReal 0 1 x = Real.exp (μ + σ ^ 2 / 2) := by
  have hfn : (fun x ↦ Real.exp (μ + σ * x) * gaussianPDFReal 0 1 x) =
      fun x ↦ Real.exp μ * (gaussianPDFReal 0 1 x • Real.exp (σ * x)) := by
    ext x
    rw [smul_eq_mul, Real.exp_add]
    ring
  rw [hfn, integral_const_mul,
    ← integral_gaussianReal_eq_integral_smul (one_ne_zero : (1 : ℝ≥0) ≠ 0)]
  have hmgf : ∫ x, Real.exp (σ * x) ∂(gaussianReal 0 1) = Real.exp (σ ^ 2 / 2) := by
    have h := congr_fun (mgf_id_gaussianReal (μ := 0) (v := 1)) σ
    simpa [mgf] using h
  rw [hmgf, ← Real.exp_add]

lemma integrableOn_mul_lognormalRestoreDensity (ra μ σ : ℝ) (hra : 0 ≤ ra) (hσ : 0 < σ) :
    IntegrableOn (fun τ ↦ τ * lognormalRestoreDensity ra μ σ τ) (Ioi 0) := by
  have h_univ : Integrable (fun x ↦
      (ra + Real.exp (μ + σ * x)) * gaussianPDFReal 0 1 x) := by
    refine (((integrable_gaussianPDFReal 0 1).const_mul ra).add
      (integrable_gaussianPDFReal_mul_exp μ σ)).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    ring
  have h_int_Ioi : IntegrableOn (fun τ ↦ τ * lognormalRestoreDensity ra μ σ τ) (Ioi ra) := by
    rw [← image_univ_lognormalTransform hσ,
      integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn MeasurableSet.univ
        (fun x _ ↦ (hasDerivAt_lognormalTransform ra μ σ x).hasDerivWithinAt)
        ((strictMono_lognormalTransform ra μ σ hσ).monotone.monotoneOn _)]
    refine h_univ.integrableOn.congr_fun (fun x _ ↦ ?_) MeasurableSet.univ
    rw [smul_eq_mul]
    calc
      (ra + Real.exp (μ + σ * x)) * gaussianPDFReal 0 1 x =
        lognormalTransform ra μ σ x *
          ((σ * Real.exp (μ + σ * x)) *
            lognormalRestoreDensity ra μ σ (lognormalTransform ra μ σ x)) := by
        rw [lognormalTransform_density_jacobian ra μ σ hσ x, lognormalTransform]
      _ = (σ * Real.exp (μ + σ * x)) *
          (lognormalTransform ra μ σ x *
            lognormalRestoreDensity ra μ σ (lognormalTransform ra μ σ x)) := by ring
  have h_int_0ra : IntegrableOn (fun τ ↦ τ * lognormalRestoreDensity ra μ σ τ) (Ioc 0 ra) := by
    refine (integrableOn_zero (μ := volume)).congr_fun
      (fun τ (hτ : τ ∈ Ioc 0 ra) ↦ ?_) measurableSet_Ioc
    rw [lognormalRestoreDensity_of_le hτ.2, mul_zero]
  rw [← Ioc_union_Ioi_eq_Ioi hra]
  exact h_int_0ra.union h_int_Ioi

lemma integrableOn_mul_lognormalRestoreRate (nc ra μ σ : ℝ) (hra : 0 ≤ ra) (hσ : 0 < σ) :
    IntegrableOn (fun τ ↦ τ * lognormalRestoreRate nc ra μ σ τ) (Ioi 0) := by
  have hfn : (fun τ ↦ τ * lognormalRestoreRate nc ra μ σ τ) =
      fun τ ↦ nc * (τ * lognormalRestoreDensity ra μ σ τ) := by
    ext τ; rw [lognormalRestoreRate_apply]; ring
  rw [hfn]
  exact (integrableOn_mul_lognormalRestoreDensity ra μ σ hra hσ).const_mul nc

/-- Section III-B, line 192: the mean restore time of the shifted lognormal restore process is
$\overline{r} = r_a + \exp(\mu + \sigma^2 / 2)$. -/
theorem lognormalRestore_meanTime (nc ra μ σ : ℝ) (hra : 0 ≤ ra) (hσ : 0 < σ) (hnc : 0 < nc) :
    meanEventTime (lognormalRestoreRate nc ra μ σ) nc = ra + Real.exp (μ + σ ^ 2 / 2) := by
  have hnorm : normalizedDensity (lognormalRestoreRate nc ra μ σ) nc =
      lognormalRestoreDensity ra μ σ := by
    ext τ
    rw [normalizedDensity_apply, lognormalRestoreRate_apply, mul_div_cancel_left₀ _ hnc.ne']
  rw [meanEventTime_def, hnorm]
  have h_int_Ioi : IntegrableOn (fun τ ↦ τ * lognormalRestoreDensity ra μ σ τ) (Ioi ra) :=
    (integrableOn_mul_lognormalRestoreDensity ra μ σ hra hσ).mono_set (Ioi_subset_Ioi hra)
  have h_int_0ra : IntegrableOn (fun τ ↦ τ * lognormalRestoreDensity ra μ σ τ) (Ioc 0 ra) :=
    (integrableOn_mul_lognormalRestoreDensity ra μ σ hra hσ).mono_set Ioc_subset_Ioi_self
  have hzero_le : ∫ τ in Ioc 0 ra, τ * lognormalRestoreDensity ra μ σ τ = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun τ (hτ : τ ∈ Ioc 0 ra) ↦ by
      rw [lognormalRestoreDensity_of_le hτ.2, mul_zero]
  rw [← Ioc_union_Ioi_eq_Ioi hra,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h_int_0ra h_int_Ioi,
    hzero_le, zero_add, ← image_univ_lognormalTransform hσ,
    integral_image_eq_integral_deriv_smul_of_monotoneOn MeasurableSet.univ
      (fun x _ ↦ (hasDerivAt_lognormalTransform ra μ σ x).hasDerivWithinAt)
      ((strictMono_lognormalTransform ra μ σ hσ).monotone.monotoneOn _),
    setIntegral_univ]
  have hcongr : ∫ x, (σ * Real.exp (μ + σ * x)) •
      (lognormalTransform ra μ σ x *
        lognormalRestoreDensity ra μ σ (lognormalTransform ra μ σ x)) =
      ∫ x, (ra * gaussianPDFReal 0 1 x + Real.exp (μ + σ * x) * gaussianPDFReal 0 1 x) := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [smul_eq_mul]
    calc
      (σ * Real.exp (μ + σ * x)) *
          (lognormalTransform ra μ σ x *
            lognormalRestoreDensity ra μ σ (lognormalTransform ra μ σ x)) =
        lognormalTransform ra μ σ x *
          ((σ * Real.exp (μ + σ * x)) *
            lognormalRestoreDensity ra μ σ (lognormalTransform ra μ σ x)) := by ring
      _ = (ra + Real.exp (μ + σ * x)) * gaussianPDFReal 0 1 x := by
        rw [lognormalTransform_density_jacobian ra μ σ hσ x, lognormalTransform]
      _ = ra * gaussianPDFReal 0 1 x + Real.exp (μ + σ * x) * gaussianPDFReal 0 1 x := by ring
  rw [hcongr,
    integral_add ((integrable_gaussianPDFReal 0 1).const_mul ra)
      (integrable_gaussianPDFReal_mul_exp μ σ),
    integral_const_mul, integral_gaussianPDFReal_eq_one 0 one_ne_zero, mul_one,
    integral_gaussianPDFReal_mul_exp μ σ]

private lemma constOutage_indicator_Ioi (nc ob : ℝ) :
    (Ioi (0 : ℝ)).indicator (fun t ↦ if 0 ≤ t ∧ t ≤ ob then nc / ob else 0) =
      (Ioc 0 ob).indicator (fun _ ↦ nc / ob) := by
  ext t
  by_cases ht0 : 0 < t
  · by_cases htob : t ≤ ob <;> simp [ht0, ht0.le, htob]
  · simp [ht0]

private lemma integrableOn_constOutage (nc ob : ℝ) :
    IntegrableOn (fun t ↦ if 0 ≤ t ∧ t ≤ ob then nc / ob else 0) (Ioi 0) := by
  rw [← integrable_indicator_iff measurableSet_Ioi, constOutage_indicator_Ioi,
    integrable_indicator_iff measurableSet_Ioc]
  refine integrableOn_const ?_
  rw [Real.volume_Ioc, sub_zero]
  exact ENNReal.ofReal_ne_top

private lemma integral_constOutage_eq (nc ob : ℝ) (hob : 0 < ob) :
    ∫ τ in Ioi 0, (if 0 ≤ τ ∧ τ ≤ ob then nc / ob else 0) = nc := by
  rw [← integral_indicator measurableSet_Ioi, constOutage_indicator_Ioi,
    integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioc_of_le hob.le, sub_zero]
  exact mul_div_cancel₀ nc hob.ne'

private lemma constOutage_nonneg {nc ob : ℝ} (hnc : 0 ≤ nc) (hob : 0 ≤ ob) (t : ℝ) :
    0 ≤ if 0 ≤ t ∧ t ≤ ob then nc / ob else 0 := by
  split_ifs
  · exact div_nonneg hnc hob
  · exact le_rfl

/-- Equation `(areaRlognormal)`: for a constant-rate outage process on $[0, o_b]$ and a shifted
lognormal restore rate $\lambda_R(t) = n_c f_r(t)$, the performance curve area is
$\overline{A} = n_c (r_a + e^{\mu + \sigma^2 / 2} - o_b / 2)$. -/
theorem lognormalModel_area (nc ra ob μ σ : ℝ) (hra : 0 ≤ ra) (hraob : ra < ob)
    (hσ : 0 < σ) (hnc : 0 < nc) :
    meanPerformanceArea (fun t ↦ if 0 ≤ t ∧ t ≤ ob then nc / ob else 0)
        (lognormalRestoreRate nc ra μ σ) =
      nc * (ra + Real.exp (μ + σ ^ 2 / 2) - ob / 2) := by
  let lamO : ℝ → ℝ := fun t ↦ if 0 ≤ t ∧ t ≤ ob then nc / ob else 0
  have hob : 0 < ob := hra.trans_lt hraob
  have h_ind : (Ioi (0 : ℝ)).indicator (fun τ ↦ τ * lamO τ) =
      (Ioc 0 ob).indicator (fun τ ↦ τ * (nc / ob)) := by
    ext t
    by_cases ht0 : 0 < t
    · by_cases htob : t ≤ ob <;> simp [lamO, ht0, ht0.le, htob]
    · simp [ht0]
  have hmomO : IntegrableOn (fun τ ↦ τ * lamO τ) (Ioi 0) := by
    rw [← integrable_indicator_iff measurableSet_Ioi, h_ind,
      integrable_indicator_iff measurableSet_Ioc]
    exact ((continuous_id.mul continuous_const).continuousOn).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hmeanO : meanEventTime lamO nc = ob / 2 := by
    rw [meanEventTime_eq_div, ← integral_indicator measurableSet_Ioi, h_ind,
      integral_indicator measurableSet_Ioc, integral_mul_const,
      ← intervalIntegral.integral_of_le hob.le, integral_id]
    field_simp [hob.ne', hnc.ne']
    ring
  have harea := (meanPerformanceArea_eq_mul_mean_time_diff (constOutage_nonneg hnc.le hob.le)
    (lognormalRestoreRate_nonneg nc ra μ σ hnc.le hσ.le)
    (integrableOn_constOutage nc ob) (integrableOn_lognormalRestoreRate nc ra μ σ hra hσ)
    hmomO (integrableOn_mul_lognormalRestoreRate nc ra μ σ hra hσ)
    (integral_constOutage_eq nc ob hob) (integral_lognormalRestoreRate_eq nc ra μ σ hra hσ)).2
  rw [harea, lognormalRestore_meanTime nc ra μ σ hra hσ hnc, hmeanO]

end LognormalDensityAndMoments

section DerivativesAndCriticalTime

private lemma continuousAt_lognormalRestoreDensity {ra μ σ t : ℝ} (hσ : 0 < σ) (ht : ra < t) :
    ContinuousAt (lognormalRestoreDensity ra μ σ) t := by
  let g : ℝ → ℝ := fun s ↦
    ((s - ra) * σ * Real.sqrt (2 * Real.pi))⁻¹ *
      Real.exp (-(Real.log (s - ra) - μ) ^ 2 / (2 * σ ^ 2))
  have hcont_g : ContinuousAt g t := by
    have hsub : ContinuousAt (fun s : ℝ ↦ s - ra) t := continuousAt_id.sub continuousAt_const
    have hpos : t - ra ≠ 0 := (sub_pos.mpr ht).ne'
    have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
    have hden_ne : (t - ra) * σ * Real.sqrt (2 * Real.pi) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hpos hσ.ne') hsqrt_ne
    have hinv : ContinuousAt (fun s : ℝ ↦ ((s - ra) * σ * Real.sqrt (2 * Real.pi))⁻¹) t :=
      ((hsub.mul continuousAt_const).mul continuousAt_const).inv₀ hden_ne
    have hlog : ContinuousAt (fun s : ℝ ↦ Real.log (s - ra)) t := hsub.log hpos
    have hexp : ContinuousAt (fun s : ℝ ↦
        Real.exp (-(Real.log (s - ra) - μ) ^ 2 / (2 * σ ^ 2))) t :=
      Real.continuous_exp.continuousAt.comp
        ((((hlog.sub continuousAt_const).pow 2).neg).div_const (2 * σ ^ 2))
    exact hinv.mul hexp
  refine hcont_g.congr ?_
  filter_upwards [eventually_gt_nhds ht] with s hs
  exact (lognormalRestoreDensity_of_lt hs).symm

/-- First derivative of $\overline{P}(t)$ on $(r_a, o_b)$:
$\overline{P}'(t) = n_c f_r(t) - n_c / o_b$. -/
theorem lognormalPerf_hasDerivAt (nc ra ob μ σ t : ℝ)
    (hra : 0 ≤ ra) (hσ : 0 < σ) (ht : t ∈ Ioo ra ob) :
    HasDerivAt
      (meanPerformanceCurve (fun s ↦ if 0 ≤ s ∧ s ≤ ob then nc / ob else 0)
        (lognormalRestoreRate nc ra μ σ))
      (nc * lognormalRestoreDensity ra μ σ t - nc / ob) t := by
  let lamR := lognormalRestoreRate nc ra μ σ
  let g : ℝ → ℝ := (Ioi (0 : ℝ)).indicator lamR
  have ht0 : 0 < t := hra.trans_lt ht.1
  have hint_all : Integrable g :=
    (integrableOn_lognormalRestoreRate nc ra μ σ hra hσ).integrable_indicator measurableSet_Ioi
  have hcont_g : ContinuousAt g t := by
    have hcont_R : ContinuousAt lamR t :=
      continuousAt_const.mul (continuousAt_lognormalRestoreDensity hσ ht.1)
    refine hcont_R.congr ?_
    filter_upwards [eventually_gt_nhds ht0] with s hs
    exact (indicator_of_mem hs lamR).symm
  have hFTC : HasDerivAt (fun u ↦ ∫ τ in (0 : ℝ)..u, g τ) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right hint_all.intervalIntegrable
      hint_all.aestronglyMeasurable.stronglyMeasurableAtFilter hcont_g
  dsimp [g] at hFTC
  rw [indicator_of_mem ht0 lamR] at hFTC
  have hderivR : HasDerivAt (restoreCumulative lamR) (lamR t) t := by
    refine hFTC.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds ht0] with u hu
    rw [restoreCumulative_def]; dsimp only
    rw [intervalIntegral.integral_of_le hu.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    exact (indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx.1) lamR).symm
  have hderivO : HasDerivAt
      (outageCumulative (fun s ↦ if 0 ≤ s ∧ s ≤ ob then nc / ob else 0)) (nc / ob) t := by
    have hlin : HasDerivAt (fun u : ℝ ↦ (nc / ob) * u) (nc / ob) t := by
      simpa using (hasDerivAt_id t).const_mul (nc / ob)
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds ht0, eventually_lt_nhds ht.2] with u hu0 huob
    rw [outageCumulative_def]; dsimp only
    have hcongr_u : ∫ τ in Ioc 0 u, (if 0 ≤ τ ∧ τ ≤ ob then nc / ob else 0) =
        ∫ _ in Ioc 0 u, (nc / ob) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      exact ite_eq_left_iff.mpr fun h ↦ (h ⟨hx.1.le, hx.2.trans huob.le⟩).elim
    rw [hcongr_u, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hu0.le, sub_zero,
      mul_comm]
  have hsub := hderivR.sub hderivO
  refine hsub.congr_of_eventuallyEq ?_
  filter_upwards with u
  exact meanPerformanceCurve_apply _ _ u

/-- Second derivative of $\overline{P}(t)$ for $t > r_a$:
$\overline{P}''(t) = -n_c f_r(t) \frac{\ln(t - r_a) - (\mu - \sigma^2)}{\sigma^2 (t - r_a)}$. -/
theorem lognormalPerf_hasSecondDerivAt (nc ra ob μ σ t : ℝ)
    (hσ : 0 < σ) (hrt : ra < t) :
    HasDerivAt (fun s ↦ nc * lognormalRestoreDensity ra μ σ s - nc / ob)
      (-nc * lognormalRestoreDensity ra μ σ t *
        (Real.log (t - ra) - (μ - σ ^ 2)) / (σ ^ 2 * (t - ra))) t := by
  have hpos : 0 < t - ra := sub_pos.mpr hrt
  have hsub : HasDerivAt (fun s : ℝ ↦ s - ra) 1 t := (hasDerivAt_id t).sub_const ra
  have hinv : HasDerivAt (fun s : ℝ ↦ (s - ra)⁻¹) (-1 / (t - ra) ^ 2) t := by
    simpa [Pi.inv_def] using hsub.inv hpos.ne'
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (s - ra)) (t - ra)⁻¹ t := by
    simpa using hsub.log hpos.ne'
  let u := Real.log (t - ra)
  have hquad : HasDerivAt (fun s : ℝ ↦ -(Real.log (s - ra) - μ) ^ 2 / (2 * σ ^ 2))
      (-(2 * (u - μ) ^ 1 * (t - ra)⁻¹) / (2 * σ ^ 2)) t :=
    (((hlog.sub_const μ).pow 2).neg).div_const (2 * σ ^ 2)
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(Real.log (s - ra) - μ) ^ 2 / (2 * σ ^ 2)))
      (Real.exp (-(u - μ) ^ 2 / (2 * σ ^ 2)) *
        (-(2 * (u - μ) ^ 1 * (t - ra)⁻¹) / (2 * σ ^ 2))) t :=
    (Real.hasDerivAt_exp _).comp t hquad
  let C := (σ * Real.sqrt (2 * Real.pi))⁻¹
  have hprod : HasDerivAt (fun s : ℝ ↦
      nc * C * ((s - ra)⁻¹ * Real.exp (-(Real.log (s - ra) - μ) ^ 2 / (2 * σ ^ 2))))
      (nc * C * ((-1 / (t - ra) ^ 2) * Real.exp (-(u - μ) ^ 2 / (2 * σ ^ 2)) +
        (t - ra)⁻¹ * (Real.exp (-(u - μ) ^ 2 / (2 * σ ^ 2)) *
          (-(2 * (u - μ) ^ 1 * (t - ra)⁻¹) / (2 * σ ^ 2))))) t :=
    (hinv.mul hexp).const_mul (nc * C)
  have hsub_c := hprod.sub_const (nc / ob)
  have hval : nc * C * ((-1 / (t - ra) ^ 2) * Real.exp (-(u - μ) ^ 2 / (2 * σ ^ 2)) +
      (t - ra)⁻¹ * (Real.exp (-(u - μ) ^ 2 / (2 * σ ^ 2)) *
        (-(2 * (u - μ) ^ 1 * (t - ra)⁻¹) / (2 * σ ^ 2)))) =
      -nc * lognormalRestoreDensity ra μ σ t *
        (Real.log (t - ra) - (μ - σ ^ 2)) / (σ ^ 2 * (t - ra)) := by
    rw [lognormalRestoreDensity_of_lt hrt]
    dsimp [C, u]
    have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
    field_simp [hpos.ne', hσ.ne', hsqrt_ne]
    ring
  rw [hval] at hsub_c
  refine hsub_c.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hrt] with s hs
  rw [lognormalRestoreDensity_of_lt hs]
  dsimp [C]
  have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
  have hspos : s - ra ≠ 0 := (sub_pos.mpr hs).ne'
  field_simp [hspos, hσ.ne', hsqrt_ne]

lemma lognormalInflectTime_gt_ra (ra μ σ : ℝ) :
    ra < lognormalInflectTime ra μ σ := by
  rw [lognormalInflectTime_def]
  exact lt_add_of_pos_right ra (Real.exp_pos _)

/-- At $t = t_{\mathrm{inflect}}$, $\overline{P}''(t_{\mathrm{inflect}}) = 0$ (line 200). -/
theorem lognormalPerf_secondDeriv_inflect_eq_zero (nc ra μ σ : ℝ) :
    let tInf := lognormalInflectTime ra μ σ;
    -nc * lognormalRestoreDensity ra μ σ tInf *
      (Real.log (tInf - ra) - (μ - σ ^ 2)) / (σ ^ 2 * (tInf - ra)) = 0 := by
  dsimp only
  have hsub : lognormalInflectTime ra μ σ - ra = Real.exp (μ - σ ^ 2) := by
    simp [lognormalInflectTime_def]
  rw [hsub, Real.log_exp]
  ring

/-- For $r_a < t < t_{\mathrm{inflect}}$ and $n_c, \sigma > 0$, $\overline{P}''(t) > 0$
(strict convexity of $\overline{P}(t)$ on $[r_a, t_{\mathrm{inflect}}]$). -/
theorem lognormalPerf_secondDeriv_pos_of_lt_inflect {nc ra μ σ t : ℝ}
    (hnc : 0 < nc) (hσ : 0 < σ) (hrt : ra < t) (htinf : t < lognormalInflectTime ra μ σ) :
    0 < -nc * lognormalRestoreDensity ra μ σ t *
      (Real.log (t - ra) - (μ - σ ^ 2)) / (σ ^ 2 * (t - ra)) := by
  have hpos : 0 < t - ra := sub_pos.mpr hrt
  have hlt_exp : t - ra < Real.exp (μ - σ ^ 2) := by
    rw [lognormalInflectTime_def] at htinf
    linarith
  have hlog_lt : Real.log (t - ra) < μ - σ ^ 2 := by
    rw [← Real.log_exp (μ - σ ^ 2)]
    exact Real.log_lt_log hpos hlt_exp
  have hf_pos : 0 < lognormalRestoreDensity ra μ σ t := lognormalRestoreDensity_pos hσ hrt
  have hnum_pos : 0 < -nc * lognormalRestoreDensity ra μ σ t *
      (Real.log (t - ra) - (μ - σ ^ 2)) := by
    have h1 : 0 < nc * lognormalRestoreDensity ra μ σ t := mul_pos hnc hf_pos
    have h2 : 0 < -(Real.log (t - ra) - (μ - σ ^ 2)) := by linarith
    nlinarith
  exact div_pos hnum_pos (mul_pos (sq_pos_of_pos hσ) hpos)

/-- For $t > t_{\mathrm{inflect}}$ and $n_c, \sigma > 0$, $\overline{P}''(t) < 0$
(strict concavity of $\overline{P}(t)$ on $[t_{\mathrm{inflect}}, \infty)$). -/
theorem lognormalPerf_secondDeriv_neg_of_gt_inflect {nc ra μ σ t : ℝ}
    (hnc : 0 < nc) (hσ : 0 < σ) (htinf : lognormalInflectTime ra μ σ < t) :
    -nc * lognormalRestoreDensity ra μ σ t *
      (Real.log (t - ra) - (μ - σ ^ 2)) / (σ ^ 2 * (t - ra)) < 0 := by
  have hrt : ra < t := (lognormalInflectTime_gt_ra ra μ σ).trans htinf
  have hpos : 0 < t - ra := sub_pos.mpr hrt
  have hgt_exp : Real.exp (μ - σ ^ 2) < t - ra := by
    rw [lognormalInflectTime_def] at htinf
    linarith
  have hlog_gt : μ - σ ^ 2 < Real.log (t - ra) := by
    rw [← Real.log_exp (μ - σ ^ 2)]
    exact Real.log_lt_log (Real.exp_pos _) hgt_exp
  have hf_pos : 0 < lognormalRestoreDensity ra μ σ t := lognormalRestoreDensity_pos hσ hrt
  have hnum_neg : -nc * lognormalRestoreDensity ra μ σ t *
      (Real.log (t - ra) - (μ - σ ^ 2)) < 0 := by
    have h1 : 0 < nc * lognormalRestoreDensity ra μ σ t := mul_pos hnc hf_pos
    have h2 : 0 < Real.log (t - ra) - (μ - σ ^ 2) := by linarith
    nlinarith
  exact div_neg_of_neg_of_pos hnum_neg (mul_pos (sq_pos_of_pos hσ) hpos)

lemma lognormalPerf_deriv_strictMonoOn_Icc_inflect (nc ra ob μ σ : ℝ)
    (hnc : 0 < nc) (hσ : 0 < σ) :
    StrictMonoOn (fun t ↦ nc * lognormalRestoreDensity ra μ σ t - nc / ob)
      (Icc ra (lognormalInflectTime ra μ σ)) := by
  let tInf := lognormalInflectTime ra μ σ
  have h_Ioc : StrictMonoOn (fun t ↦ nc * lognormalRestoreDensity ra μ σ t - nc / ob)
      (Ioc ra tInf) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioc ra tInf)
      (f' := fun x ↦ -nc * lognormalRestoreDensity ra μ σ x *
        (Real.log (x - ra) - (μ - σ ^ 2)) / (σ ^ 2 * (x - ra))) ?_ ?_ ?_
    · intro x hx
      exact ((continuousAt_const.mul (continuousAt_lognormalRestoreDensity hσ hx.1)).sub
        continuousAt_const).continuousWithinAt
    · rw [interior_Ioc]
      intro x hx
      exact (lognormalPerf_hasSecondDerivAt nc ra ob μ σ x hσ hx.1).hasDerivWithinAt
    · rw [interior_Ioc]
      intro x hx
      exact lognormalPerf_secondDeriv_pos_of_lt_inflect hnc hσ hx.1 hx.2
  intro x hx y hy hxy
  by_cases hxra : x = ra
  · dsimp only
    rw [hxra, lognormalRestoreDensity_of_le le_rfl, mul_zero, zero_sub]
    have hy_gt : ra < y := hxra ▸ hxy
    have hf_pos : 0 < lognormalRestoreDensity ra μ σ y := lognormalRestoreDensity_pos hσ hy_gt
    nlinarith
  · have hx_gt : ra < x := lt_of_le_of_ne hx.1 (Ne.symm hxra)
    exact h_Ioc ⟨hx_gt, hx.2⟩ ⟨hx_gt.trans hxy, hy.2⟩ hxy

lemma lognormalPerf_deriv_strictAntiOn_Ici_inflect (nc ra ob μ σ : ℝ)
    (hnc : 0 < nc) (hσ : 0 < σ) :
    StrictAntiOn (fun t ↦ nc * lognormalRestoreDensity ra μ σ t - nc / ob)
      (Ici (lognormalInflectTime ra μ σ)) := by
  let tInf := lognormalInflectTime ra μ σ
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici tInf)
    (f' := fun x ↦ -nc * lognormalRestoreDensity ra μ σ x *
      (Real.log (x - ra) - (μ - σ ^ 2)) / (σ ^ 2 * (x - ra))) ?_ ?_ ?_
  · intro x hx
    have hrt : ra < x := (lognormalInflectTime_gt_ra ra μ σ).trans_le hx
    exact ((continuousAt_const.mul (continuousAt_lognormalRestoreDensity hσ hrt)).sub
      continuousAt_const).continuousWithinAt
  · rw [interior_Ici]
    intro x hx
    have hrt : ra < x := (lognormalInflectTime_gt_ra ra μ σ).trans hx
    exact (lognormalPerf_hasSecondDerivAt nc ra ob μ σ x hσ hrt).hasDerivWithinAt
  · rw [interior_Ici]
    intro x hx
    exact lognormalPerf_secondDeriv_neg_of_gt_inflect hnc hσ hx

/-- Equation `(202)`: first derivative of the mean performance curve at the inflection point,
$\overline{P}'(t_{\mathrm{inflect}}) = n_c (\sigma \sqrt{2\pi})^{-1} e^{-\mu + \sigma^2 / 2} -
n_c / o_b$. -/
theorem lognormalPerf_deriv_inflect (nc ra ob μ σ : ℝ) (hσ : 0 < σ) :
    nc * lognormalRestoreDensity ra μ σ (lognormalInflectTime ra μ σ) - nc / ob =
      nc * (σ * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-μ + σ ^ 2 / 2) - nc / ob := by
  have hgt : ra < lognormalInflectTime ra μ σ := lognormalInflectTime_gt_ra ra μ σ
  have hsub : lognormalInflectTime ra μ σ - ra = Real.exp (μ - σ ^ 2) := by
    simp [lognormalInflectTime_def]
  rw [lognormalRestoreDensity_of_lt hgt, hsub, Real.log_exp]
  have hsq : -((μ - σ ^ 2 - μ) ^ 2) / (2 * σ ^ 2) = -σ ^ 2 / 2 := by
    have h1 : μ - σ ^ 2 - μ = -σ ^ 2 := by ring
    rw [h1]
    field_simp [hσ.ne']
  rw [hsq, mul_inv, mul_inv, ← Real.exp_neg]
  calc
    nc * ((Real.exp (-(μ - σ ^ 2)) * σ⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
        Real.exp (-σ ^ 2 / 2)) - nc / ob =
      nc * (σ⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
        (Real.exp (-(μ - σ ^ 2)) * Real.exp (-σ ^ 2 / 2)) - nc / ob := by ring
    _ = nc * (σ * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-μ + σ ^ 2 / 2) - nc / ob := by
      rw [← Real.exp_add, mul_inv]
      congr 3
      ring

lemma lognormalPerf_deriv_inflect_nonneg_iff_disc {nc ra ob μ σ : ℝ}
    (hob : 0 < ob) (hσ : 0 < σ) (hnc : 0 < nc) :
    0 ≤ nc * lognormalRestoreDensity ra μ σ (lognormalInflectTime ra μ σ) - nc / ob ↔
      0 ≤ σ ^ 2 - 2 * μ - 2 * Real.log (σ * Real.sqrt (2 * Real.pi) / ob) := by
  rw [lognormalPerf_deriv_inflect nc ra ob μ σ hσ]
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr Real.two_pi_pos
  have hc_pos : 0 < σ * Real.sqrt (2 * Real.pi) / ob :=
    div_pos (mul_pos hσ hsqrt_pos) hob
  constructor
  · intro h
    have h1 : nc / ob ≤ nc * (σ * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-μ + σ ^ 2 / 2) := by
      linarith
    have h2 : 1 ≤ Real.exp (-μ + σ ^ 2 / 2) / (σ * Real.sqrt (2 * Real.pi) / ob) := by
      have hdiv : nc / ob = nc * (σ * Real.sqrt (2 * Real.pi))⁻¹ *
          (σ * Real.sqrt (2 * Real.pi) / ob) := by
        field_simp [hob.ne', hσ.ne', hsqrt_pos.ne']
      rw [hdiv] at h1
      have hfactor : 0 < nc * (σ * Real.sqrt (2 * Real.pi))⁻¹ :=
        mul_pos hnc (inv_pos.mpr (mul_pos hσ hsqrt_pos))
      have h3 : σ * Real.sqrt (2 * Real.pi) / ob ≤ Real.exp (-μ + σ ^ 2 / 2) :=
        le_of_mul_le_mul_left h1 hfactor
      exact (one_le_div hc_pos).mpr h3
    have hlog := Real.log_le_log zero_lt_one h2
    rw [Real.log_one, Real.log_div (Real.exp_ne_zero _) hc_pos.ne', Real.log_exp] at hlog
    linarith
  · intro h
    have hlog : Real.log (σ * Real.sqrt (2 * Real.pi) / ob) ≤ -μ + σ ^ 2 / 2 := by linarith
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log hc_pos] at hexp
    have hfactor : 0 < nc * (σ * Real.sqrt (2 * Real.pi))⁻¹ :=
      mul_pos hnc (inv_pos.mpr (mul_pos hσ hsqrt_pos))
    have hmul := mul_le_mul_of_nonneg_left hexp hfactor.le
    have hdiv : nc * (σ * Real.sqrt (2 * Real.pi))⁻¹ *
        (σ * Real.sqrt (2 * Real.pi) / ob) = nc / ob := by
      field_simp [hob.ne', hσ.ne', hsqrt_pos.ne']
    linarith

/-- Equivalence of Equations `(tNlognormal0)` and `(tNlognormal)`: when
$\overline{P}'(t_{\mathrm{inflect}}) \ge 0$, the critical time $t_*$ can be written in terms of
$\overline{P}'(t_{\mathrm{inflect}})$. -/
theorem lognormalCriticalTime_eq_deriv_form (nc ra ob μ σ : ℝ)
    (hob : 0 < ob) (hσ : 0 < σ) (hnc : 0 < nc)
    (hinf : 0 ≤ nc * lognormalRestoreDensity ra μ σ (lognormalInflectTime ra μ σ) - nc / ob) :
    lognormalCriticalTime ra ob μ σ =
      ra + Real.exp (μ - σ ^ 2 -
        σ * Real.sqrt (2 * Real.log (1 + (ob / nc) *
          (nc * lognormalRestoreDensity ra μ σ (lognormalInflectTime ra μ σ) - nc / ob)))) := by
  have hpos_arg : 0 < 1 + (ob / nc) *
      (nc * lognormalRestoreDensity ra μ σ (lognormalInflectTime ra μ σ) - nc / ob) := by
    positivity
  rw [lognormalCriticalTime_def, lognormalPerf_deriv_inflect nc ra ob μ σ hσ]
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr Real.two_pi_pos
  have hc_pos : 0 < σ * Real.sqrt (2 * Real.pi) / ob :=
    div_pos (mul_pos hσ hsqrt_pos) hob
  have hinside : 1 + (ob / nc) *
      (nc * (σ * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-μ + σ ^ 2 / 2) - nc / ob) =
      Real.exp (-μ + σ ^ 2 / 2) / (σ * Real.sqrt (2 * Real.pi) / ob) := by
    field_simp [hob.ne', hnc.ne', hσ.ne', hsqrt_pos.ne']
    ring
  rw [hinside, Real.log_div (Real.exp_ne_zero _) hc_pos.ne', Real.log_exp]
  have hsqrt_arg :
      2 * (-μ + σ ^ 2 / 2 - Real.log (σ * Real.sqrt (2 * Real.pi) / ob)) =
        σ ^ 2 - 2 * μ - 2 * Real.log (σ * Real.sqrt (2 * Real.pi) / ob) := by
    ring
  rw [hsqrt_arg]

/-- Equation `(210)`: $u = \ln(t_* - r_a)$ solves the quadratic equation
$u^2 + 2(\sigma^2 - \mu) u + \mu^2 + 2\sigma^2 \ln(\sigma\sqrt{2\pi}/o_b) = 0$. -/
theorem lognormalCriticalTime_quadratic (ra ob μ σ : ℝ)
    (hdisc : 0 ≤ σ ^ 2 - 2 * μ - 2 * Real.log (σ * Real.sqrt (2 * Real.pi) / ob)) :
    let u := Real.log (lognormalCriticalTime ra ob μ σ - ra)
    u ^ 2 + 2 * (σ ^ 2 - μ) * u + μ ^ 2 +
      2 * σ ^ 2 * Real.log (σ * Real.sqrt (2 * Real.pi) / ob) = 0 := by
  dsimp only
  have hsub : lognormalCriticalTime ra ob μ σ - ra =
      Real.exp (μ - σ ^ 2 -
        σ * Real.sqrt (σ ^ 2 - 2 * μ - 2 * Real.log (σ * Real.sqrt (2 * Real.pi) / ob))) := by
    simp [lognormalCriticalTime_def]
  rw [hsub, Real.log_exp]
  set s := Real.sqrt (σ ^ 2 - 2 * μ - 2 * Real.log (σ * Real.sqrt (2 * Real.pi) / ob))
  have hsq : s ^ 2 = σ ^ 2 - 2 * μ - 2 * Real.log (σ * Real.sqrt (2 * Real.pi) / ob) :=
    Real.sq_sqrt hdisc
  clear_value s
  calc
    (μ - σ ^ 2 - σ * s) ^ 2 + 2 * (σ ^ 2 - μ) * (μ - σ ^ 2 - σ * s) +
        μ ^ 2 + 2 * σ ^ 2 * Real.log (σ * Real.sqrt (2 * Real.pi) / ob) =
      σ ^ 2 * (s ^ 2 - (σ ^ 2 - 2 * μ - 2 * Real.log (σ * Real.sqrt (2 * Real.pi) / ob))) := by
        ring
    _ = 0 := by rw [hsq, sub_self, mul_zero]

/-- Section III-B, line 207: $t_*$ is a critical point of $\overline{P}(t)$, satisfying
$\overline{P}'(t_*) = n_c f_r(t_*) - n_c / o_b = 0$. -/
theorem lognormalCriticalTime_deriv_eq_zero (nc ra ob μ σ : ℝ)
    (hob : 0 < ob) (hσ : 0 < σ)
    (hdisc : 0 ≤ σ ^ 2 - 2 * μ - 2 * Real.log (σ * Real.sqrt (2 * Real.pi) / ob)) :
    nc * lognormalRestoreDensity ra μ σ (lognormalCriticalTime ra ob μ σ) - nc / ob = 0 := by
  have hgt : ra < lognormalCriticalTime ra ob μ σ := by
    rw [lognormalCriticalTime_def]
    exact lt_add_of_pos_right ra (Real.exp_pos _)
  have hpos : 0 < lognormalCriticalTime ra ob μ σ - ra := sub_pos.mpr hgt
  set u := Real.log (lognormalCriticalTime ra ob μ σ - ra)
  have hquad := lognormalCriticalTime_quadratic ra ob μ σ hdisc
  dsimp only at hquad
  change u ^ 2 + 2 * (σ ^ 2 - μ) * u + μ ^ 2 +
    2 * σ ^ 2 * Real.log (σ * Real.sqrt (2 * Real.pi) / ob) = 0 at hquad
  have hlog_eq : -(u - μ) ^ 2 / (2 * σ ^ 2) - u =
      Real.log (σ * Real.sqrt (2 * Real.pi) / ob) := by
    have h1 : u ^ 2 + 2 * (σ ^ 2 - μ) * u + μ ^ 2 =
        (u - μ) ^ 2 + 2 * σ ^ 2 * u := by ring
    rw [h1] at hquad
    field_simp [hσ.ne']
    linarith
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr Real.two_pi_pos
  have hc_pos : 0 < σ * Real.sqrt (2 * Real.pi) / ob :=
    div_pos (mul_pos hσ hsqrt_pos) hob
  have hexp_eq := congr_arg Real.exp hlog_eq
  rw [Real.exp_log hc_pos, Real.exp_sub, Real.exp_log hpos] at hexp_eq
  rw [lognormalRestoreDensity_of_lt hgt]
  dsimp [u] at hexp_eq
  have hdens : ((lognormalCriticalTime ra ob μ σ - ra) * σ * Real.sqrt (2 * Real.pi))⁻¹ *
      Real.exp (-(Real.log (lognormalCriticalTime ra ob μ σ - ra) - μ) ^ 2 / (2 * σ ^ 2)) =
      ob⁻¹ := by
    have h1 : Real.exp (-(Real.log (lognormalCriticalTime ra ob μ σ - ra) - μ) ^ 2 / (2 * σ ^ 2)) =
        (σ * Real.sqrt (2 * Real.pi) / ob) * (lognormalCriticalTime ra ob μ σ - ra) := by
      rw [← hexp_eq]
      field_simp [hpos.ne']
    rw [h1]
    field_simp [hob.ne', hpos.ne', hσ.ne', hsqrt_pos.ne']
  rw [hdens, div_eq_mul_inv, sub_self]

lemma lognormalCriticalTime_mem_Ioc_inflect (ra ob μ σ : ℝ) (hσ : 0 < σ) :
    lognormalCriticalTime ra ob μ σ ∈ Ioc ra (lognormalInflectTime ra μ σ) := by
  refine ⟨?_, ?_⟩
  · rw [lognormalCriticalTime_def]
    exact lt_add_of_pos_right ra (Real.exp_pos _)
  · rw [lognormalCriticalTime_def, lognormalInflectTime_def]
    have hnonneg :
        0 ≤ σ * Real.sqrt (σ ^ 2 - 2 * μ - 2 * Real.log (σ * Real.sqrt (2 * Real.pi) / ob)) :=
      mul_nonneg hσ.le (Real.sqrt_nonneg _)
    linarith [Real.exp_le_exp.mpr (show μ - σ ^ 2 -
      σ * Real.sqrt (σ ^ 2 - 2 * μ - 2 * Real.log (σ * Real.sqrt (2 * Real.pi) / ob)) ≤
      μ - σ ^ 2 by linarith)]

end DerivativesAndCriticalTime

section NadirAnalysis

private lemma lognormalPerf_antitoneOn_Icc {nc ra ob μ σ a b : ℝ}
    (hra : 0 ≤ ra) (hσ : 0 < σ)
    (ha : ra ≤ a) (hb : b ≤ ob)
    (hderiv : ∀ t ∈ Ioo a b, nc * lognormalRestoreDensity ra μ σ t - nc / ob ≤ 0) :
    AntitoneOn
      (meanPerformanceCurve (fun s ↦ if 0 ≤ s ∧ s ≤ ob then nc / ob else 0)
        (lognormalRestoreRate nc ra μ σ))
      (Icc a b) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (f' := fun t ↦ nc * lognormalRestoreDensity ra μ σ t - nc / ob) ?_ ?_ ?_
  · exact (continuous_meanPerformanceCurve (integrableOn_constOutage nc ob)
      (integrableOn_lognormalRestoreRate nc ra μ σ hra hσ)).continuousOn
  · rw [interior_Icc]
    intro t ht
    exact (lognormalPerf_hasDerivAt nc ra ob μ σ t hra hσ
      ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩).hasDerivWithinAt
  · rw [interior_Icc]
    exact hderiv

private lemma lognormalPerf_monotoneOn_Icc {nc ra ob μ σ a b : ℝ}
    (hra : 0 ≤ ra) (hσ : 0 < σ)
    (ha : ra ≤ a) (hb : b ≤ ob)
    (hderiv : ∀ t ∈ Ioo a b, 0 ≤ nc * lognormalRestoreDensity ra μ σ t - nc / ob) :
    MonotoneOn
      (meanPerformanceCurve (fun s ↦ if 0 ≤ s ∧ s ≤ ob then nc / ob else 0)
        (lognormalRestoreRate nc ra μ σ))
      (Icc a b) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (f' := fun t ↦ nc * lognormalRestoreDensity ra μ σ t - nc / ob) ?_ ?_ ?_
  · exact (continuous_meanPerformanceCurve (integrableOn_constOutage nc ob)
      (integrableOn_lognormalRestoreRate nc ra μ σ hra hσ)).continuousOn
  · rw [interior_Icc]
    intro t ht
    exact (lognormalPerf_hasDerivAt nc ra ob μ σ t hra hσ
      ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩).hasDerivWithinAt
  · rw [interior_Icc]
    exact hderiv

private lemma lognormalModel_nadir_eq_neg_sInf_Icc {nc ra ob μ σ : ℝ}
    (hra : 0 ≤ ra) (hraob : ra < ob) (hσ : 0 < σ) (hnc : 0 < nc) :
    meanPerformanceNadir (fun t ↦ if 0 ≤ t ∧ t ≤ ob then nc / ob else 0)
        (lognormalRestoreRate nc ra μ σ) =
      -sInf (meanPerformanceCurve (fun t ↦ if 0 ≤ t ∧ t ≤ ob then nc / ob else 0)
        (lognormalRestoreRate nc ra μ σ) '' Icc ra ob) := by
  have hob : 0 < ob := hra.trans_lt hraob
  refine (meanPerformanceNadir_eq_neg_sInf_Icc hra hraob
    (constOutage_nonneg hnc.le hob.le)
    (lognormalRestoreRate_nonneg nc ra μ σ hnc.le hσ.le)
    (integrableOn_constOutage nc ob) (integrableOn_lognormalRestoreRate nc ra μ σ hra hσ)
    (fun t ht ↦ by simp [not_le.mpr ht])
    (fun t ht ↦ lognormalRestoreRate_of_le (μ := μ) ht.le)).1

private lemma sInf_image_Icc_eq_of_le {f : ℝ → ℝ} {a b m : ℝ}
    (hm_mem : ∃ t₀ ∈ Icc a b, f t₀ = m) (hm_le : ∀ t ∈ Icc a b, m ≤ f t) :
    sInf (f '' Icc a b) = m := by
  rcases hm_mem with ⟨t₀, ht₀, rfl⟩
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨f t₀, by rintro y ⟨t, ht, rfl⟩; exact hm_le t ht⟩ ⟨t₀, ht₀, rfl⟩
  · refine le_csInf ⟨f t₀, ⟨t₀, ht₀, rfl⟩⟩ ?_
    rintro y ⟨t, ht, rfl⟩; exact hm_le t ht

/-- Section III-B, lines 224–226: when $t_{\mathrm{inflect}} \le o_b$ and
$\overline{P}'(t_{\mathrm{inflect}}) \le 0$, $\overline{P}$ is non-increasing on $[r_a, o_b]$ and
the nadir occurs at $o_b$. -/
theorem lognormalModel_nadir_of_deriv_inflect_nonpos (nc ra ob μ σ : ℝ)
    (hra : 0 ≤ ra) (hraob : ra < ob) (hσ : 0 < σ) (hnc : 0 < nc)
    (htinf_ob : lognormalInflectTime ra μ σ ≤ ob)
    (hinf : nc * lognormalRestoreDensity ra μ σ (lognormalInflectTime ra μ σ) - nc / ob ≤ 0) :
    meanPerformanceNadir (fun t ↦ if 0 ≤ t ∧ t ≤ ob then nc / ob else 0)
        (lognormalRestoreRate nc ra μ σ) =
      -meanPerformanceCurve (fun t ↦ if 0 ≤ t ∧ t ≤ ob then nc / ob else 0)
        (lognormalRestoreRate nc ra μ σ) ob := by
  let tInf := lognormalInflectTime ra μ σ
  have hanti1 : AntitoneOn
      (meanPerformanceCurve (fun t ↦ if 0 ≤ t ∧ t ≤ ob then nc / ob else 0)
        (lognormalRestoreRate nc ra μ σ))
      (Icc ra tInf) := by
    refine lognormalPerf_antitoneOn_Icc hra hσ le_rfl htinf_ob fun t ht ↦ ?_
    exact ((lognormalPerf_deriv_strictMonoOn_Icc_inflect nc ra ob μ σ hnc hσ).monotoneOn
      ⟨ht.1.le, ht.2.le⟩ ⟨(lognormalInflectTime_gt_ra ra μ σ).le, le_rfl⟩ ht.2.le).trans hinf
  have hanti2 : AntitoneOn
      (meanPerformanceCurve (fun t ↦ if 0 ≤ t ∧ t ≤ ob then nc / ob else 0)
        (lognormalRestoreRate nc ra μ σ))
      (Icc tInf ob) := by
    refine lognormalPerf_antitoneOn_Icc hra hσ
      (lognormalInflectTime_gt_ra ra μ σ).le le_rfl fun t ht ↦ ?_
    exact ((lognormalPerf_deriv_strictAntiOn_Ici_inflect nc ra ob μ σ hnc hσ).antitoneOn
      le_rfl ht.1.le ht.1.le).trans hinf
  rw [lognormalModel_nadir_eq_neg_sInf_Icc hra hraob hσ hnc,
    sInf_image_Icc_eq_of_le ⟨ob, ⟨hraob.le, le_rfl⟩, rfl⟩ ?_]
  intro t ht
  by_cases hle : t ≤ tInf
  · exact (hanti2 ⟨le_rfl, htinf_ob⟩ ⟨htinf_ob, le_rfl⟩ htinf_ob).trans
      (hanti1 ⟨ht.1, hle⟩ ⟨(lognormalInflectTime_gt_ra ra μ σ).le, le_rfl⟩ hle)
  · push Not at hle
    exact hanti2 ⟨hle.le, ht.2⟩ ⟨htinf_ob, le_rfl⟩ ht.2

/-- Section III-B, lines 232–233: when $t_{\mathrm{inflect}} > o_b$ and
$\overline{P}'(o_b) \le 0$, $\overline{P}$ is non-increasing on $[r_a, o_b]$ and the nadir occurs
at $o_b$. -/
theorem lognormalModel_nadir_of_deriv_ob_nonpos (nc ra ob μ σ : ℝ)
    (hra : 0 ≤ ra) (hraob : ra < ob) (hσ : 0 < σ) (hnc : 0 < nc)
    (hob_tinf : ob < lognormalInflectTime ra μ σ)
    (hob_deriv : nc * lognormalRestoreDensity ra μ σ ob - nc / ob ≤ 0) :
    meanPerformanceNadir (fun t ↦ if 0 ≤ t ∧ t ≤ ob then nc / ob else 0)
        (lognormalRestoreRate nc ra μ σ) =
      -meanPerformanceCurve (fun t ↦ if 0 ≤ t ∧ t ≤ ob then nc / ob else 0)
        (lognormalRestoreRate nc ra μ σ) ob := by
  have hanti : AntitoneOn
      (meanPerformanceCurve (fun t ↦ if 0 ≤ t ∧ t ≤ ob then nc / ob else 0)
        (lognormalRestoreRate nc ra μ σ))
      (Icc ra ob) := by
    refine lognormalPerf_antitoneOn_Icc hra hσ le_rfl le_rfl fun t ht ↦ ?_
    exact ((lognormalPerf_deriv_strictMonoOn_Icc_inflect nc ra ob μ σ hnc hσ).monotoneOn
      ⟨ht.1.le, (ht.2.trans hob_tinf).le⟩ ⟨hraob.le, hob_tinf.le⟩ ht.2.le).trans hob_deriv
  rw [lognormalModel_nadir_eq_neg_sInf_Icc hra hraob hσ hnc,
    sInf_image_Icc_eq_of_le ⟨ob, ⟨hraob.le, le_rfl⟩, rfl⟩
      (fun t ht ↦ hanti ht ⟨hraob.le, le_rfl⟩ ht.2)]

/-- Section III-B, lines 232–234: when $t_{\mathrm{inflect}} > o_b$ and
$\overline{P}'(o_b) > 0$, $t_* \in (r_a, o_b)$ and the nadir occurs at $t_*$. -/
theorem lognormalModel_nadir_of_deriv_ob_pos (nc ra ob μ σ : ℝ)
    (hra : 0 ≤ ra) (hraob : ra < ob) (hσ : 0 < σ) (hnc : 0 < nc)
    (hob_tinf : ob < lognormalInflectTime ra μ σ)
    (hob_deriv : 0 < nc * lognormalRestoreDensity ra μ σ ob - nc / ob) :
    meanPerformanceNadir (fun t ↦ if 0 ≤ t ∧ t ≤ ob then nc / ob else 0)
        (lognormalRestoreRate nc ra μ σ) =
      -meanPerformanceCurve (fun t ↦ if 0 ≤ t ∧ t ≤ ob then nc / ob else 0)
        (lognormalRestoreRate nc ra μ σ) (lognormalCriticalTime ra ob μ σ) := by
  have hob : 0 < ob := hra.trans_lt hraob
  let tInf := lognormalInflectTime ra μ σ
  let tStar := lognormalCriticalTime ra ob μ σ
  have hinf_pos : 0 < nc * lognormalRestoreDensity ra μ σ tInf - nc / ob :=
    hob_deriv.trans ((lognormalPerf_deriv_strictMonoOn_Icc_inflect nc ra ob μ σ hnc hσ)
      ⟨hraob.le, hob_tinf.le⟩ ⟨(lognormalInflectTime_gt_ra ra μ σ).le, le_rfl⟩ hob_tinf)
  have hdisc := (lognormalPerf_deriv_inflect_nonneg_iff_disc hob hσ hnc).mp hinf_pos.le
  have htStar_mem := lognormalCriticalTime_mem_Ioc_inflect ra ob μ σ hσ
  have htStar_deriv := lognormalCriticalTime_deriv_eq_zero nc ra ob μ σ hob hσ hdisc
  have htStar_lt_ob : tStar < ob := by
    by_contra hnot
    push Not at hnot
    have hle := (lognormalPerf_deriv_strictMonoOn_Icc_inflect nc ra ob μ σ hnc hσ).monotoneOn
      ⟨hraob.le, hob_tinf.le⟩ ⟨htStar_mem.1.le, htStar_mem.2⟩ hnot
    linarith
  have hanti : AntitoneOn
      (meanPerformanceCurve (fun t ↦ if 0 ≤ t ∧ t ≤ ob then nc / ob else 0)
        (lognormalRestoreRate nc ra μ σ))
      (Icc ra tStar) := by
    refine lognormalPerf_antitoneOn_Icc hra hσ le_rfl htStar_lt_ob.le fun t ht ↦ ?_
    have hle := (lognormalPerf_deriv_strictMonoOn_Icc_inflect nc ra ob μ σ hnc hσ).monotoneOn
      ⟨ht.1.le, ht.2.le.trans htStar_mem.2⟩ ⟨htStar_mem.1.le, htStar_mem.2⟩ ht.2.le
    linarith
  have hmono : MonotoneOn
      (meanPerformanceCurve (fun t ↦ if 0 ≤ t ∧ t ≤ ob then nc / ob else 0)
        (lognormalRestoreRate nc ra μ σ))
      (Icc tStar ob) := by
    refine lognormalPerf_monotoneOn_Icc hra hσ htStar_mem.1.le le_rfl fun t ht ↦ ?_
    have hle := (lognormalPerf_deriv_strictMonoOn_Icc_inflect nc ra ob μ σ hnc hσ).monotoneOn
      ⟨htStar_mem.1.le, htStar_mem.2⟩
      ⟨htStar_mem.1.le.trans ht.1.le, (ht.2.trans hob_tinf).le⟩ ht.1.le
    linarith
  have hm_le : ∀ t ∈ Icc ra ob,
      meanPerformanceCurve (fun s ↦ if 0 ≤ s ∧ s ≤ ob then nc / ob else 0)
        (lognormalRestoreRate nc ra μ σ) tStar ≤
      meanPerformanceCurve (fun s ↦ if 0 ≤ s ∧ s ≤ ob then nc / ob else 0)
        (lognormalRestoreRate nc ra μ σ) t := by
    intro t ht
    by_cases hle : t ≤ tStar
    · exact hanti ⟨ht.1, hle⟩ ⟨htStar_mem.1.le, le_rfl⟩ hle
    · push Not at hle
      exact hmono ⟨le_rfl, htStar_lt_ob.le⟩ ⟨hle.le, ht.2⟩ hle.le
  rw [lognormalModel_nadir_eq_neg_sInf_Icc hra hraob hσ hnc,
    sInf_image_Icc_eq_of_le ⟨tStar, ⟨htStar_mem.1.le, htStar_lt_ob.le⟩, rfl⟩ hm_le]

/-- Section III-B, lines 224–229: when $t_{\mathrm{inflect}} \le o_b$ and
$\overline{P}'(t_{\mathrm{inflect}}) \ge 0$, the nadir occurs at $t_*$ or $o_b$ and
$\overline{N} = -\min\{\overline{P}(t_*), \overline{P}(o_b)\}$. -/
theorem lognormalModel_nadir_of_inflect_le_ob_and_deriv_nonneg (nc ra ob μ σ : ℝ)
    (hra : 0 ≤ ra) (hraob : ra < ob) (hσ : 0 < σ) (hnc : 0 < nc)
    (htinf_ob : lognormalInflectTime ra μ σ ≤ ob)
    (hinf : 0 ≤ nc * lognormalRestoreDensity ra μ σ (lognormalInflectTime ra μ σ) - nc / ob) :
    meanPerformanceNadir (fun t ↦ if 0 ≤ t ∧ t ≤ ob then nc / ob else 0)
        (lognormalRestoreRate nc ra μ σ) =
      -min
        (meanPerformanceCurve (fun t ↦ if 0 ≤ t ∧ t ≤ ob then nc / ob else 0)
          (lognormalRestoreRate nc ra μ σ) (lognormalCriticalTime ra ob μ σ))
        (meanPerformanceCurve (fun t ↦ if 0 ≤ t ∧ t ≤ ob then nc / ob else 0)
          (lognormalRestoreRate nc ra μ σ) ob) := by
  have hob : 0 < ob := hra.trans_lt hraob
  let P := meanPerformanceCurve (fun t ↦ if 0 ≤ t ∧ t ≤ ob then nc / ob else 0)
    (lognormalRestoreRate nc ra μ σ)
  let P' := fun t ↦ nc * lognormalRestoreDensity ra μ σ t - nc / ob
  let tInf := lognormalInflectTime ra μ σ
  let tStar := lognormalCriticalTime ra ob μ σ
  have hdisc := (lognormalPerf_deriv_inflect_nonneg_iff_disc hob hσ hnc).mp hinf
  have htStar_mem := lognormalCriticalTime_mem_Ioc_inflect ra ob μ σ hσ
  have htStar_deriv : P' tStar = 0 := lognormalCriticalTime_deriv_eq_zero nc ra ob μ σ hob hσ hdisc
  have htStar_le_ob : tStar ≤ ob := htStar_mem.2.trans htinf_ob
  have hanti_1 : AntitoneOn P (Icc ra tStar) := by
    refine lognormalPerf_antitoneOn_Icc hra hσ le_rfl htStar_le_ob fun t ht ↦ ?_
    have hle := (lognormalPerf_deriv_strictMonoOn_Icc_inflect nc ra ob μ σ hnc hσ).monotoneOn
      ⟨ht.1.le, ht.2.le.trans htStar_mem.2⟩ ⟨htStar_mem.1.le, htStar_mem.2⟩ ht.2.le
    linarith
  have hmono_2 : MonotoneOn P (Icc tStar tInf) := by
    refine lognormalPerf_monotoneOn_Icc hra hσ htStar_mem.1.le htinf_ob fun t ht ↦ ?_
    have hle := (lognormalPerf_deriv_strictMonoOn_Icc_inflect nc ra ob μ σ hnc hσ).monotoneOn
      ⟨htStar_mem.1.le, htStar_mem.2⟩ ⟨htStar_mem.1.le.trans ht.1.le, ht.2.le⟩ ht.1.le
    linarith
  have htStar_le_tInf_val : P tStar ≤ P tInf :=
    hmono_2 ⟨le_rfl, htStar_mem.2⟩ ⟨htStar_mem.2, le_rfl⟩ htStar_mem.2
  have h_Icc_tInf_ob : ∀ t ∈ Icc tInf ob, min (P tInf) (P ob) ≤ P t := by
    by_cases hob_deriv : 0 ≤ P' ob
    · have hmono_3 : MonotoneOn P (Icc tInf ob) := by
        refine lognormalPerf_monotoneOn_Icc hra hσ
          (lognormalInflectTime_gt_ra ra μ σ).le le_rfl fun t ht ↦ ?_
        have hle := (lognormalPerf_deriv_strictAntiOn_Ici_inflect nc ra ob μ σ hnc hσ).antitoneOn
          ht.1.le htinf_ob ht.2.le
        exact hob_deriv.trans hle
      intro t ht
      exact (min_le_left _ _).trans (hmono_3 ⟨le_rfl, htinf_ob⟩ ht ht.1)
    · push Not at hob_deriv
      have h_iv : ∃ tMax ∈ Icc tInf ob, P' tMax = 0 := by
        have hcont_P' : ContinuousOn P' (Icc tInf ob) := by
          intro x hx
          have hrt : ra < x := (lognormalInflectTime_gt_ra ra μ σ).trans_le hx.1
          exact ((continuousAt_const.mul (continuousAt_lognormalRestoreDensity hσ hrt)).sub
            continuousAt_const).continuousWithinAt
        exact intermediate_value_Icc' htinf_ob hcont_P' ⟨hob_deriv.le, hinf⟩
      rcases h_iv with ⟨tMax, htMax_mem, htMax_deriv⟩
      have hmono_3a : MonotoneOn P (Icc tInf tMax) := by
        refine lognormalPerf_monotoneOn_Icc hra hσ
          (lognormalInflectTime_gt_ra ra μ σ).le htMax_mem.2 fun t ht ↦ ?_
        have hle := (lognormalPerf_deriv_strictAntiOn_Ici_inflect nc ra ob μ σ hnc hσ).antitoneOn
          ht.1.le htMax_mem.1 ht.2.le
        linarith
      have hanti_3b : AntitoneOn P (Icc tMax ob) := by
        refine lognormalPerf_antitoneOn_Icc hra hσ
          ((lognormalInflectTime_gt_ra ra μ σ).le.trans htMax_mem.1) le_rfl fun t ht ↦ ?_
        have hle := (lognormalPerf_deriv_strictAntiOn_Ici_inflect nc ra ob μ σ hnc hσ).antitoneOn
          htMax_mem.1 (htMax_mem.1.trans ht.1.le) ht.1.le
        linarith
      intro t ht
      by_cases hle : t ≤ tMax
      · exact (min_le_left _ _).trans (hmono_3a ⟨le_rfl, htMax_mem.1⟩ ⟨ht.1, hle⟩ ht.1)
      · push Not at hle
        exact (min_le_right _ _).trans (hanti_3b ⟨hle.le, ht.2⟩ ⟨htMax_mem.2, le_rfl⟩ ht.2)
  have hm_le : ∀ t ∈ Icc ra ob, min (P tStar) (P ob) ≤ P t := by
    intro t ht
    by_cases h1 : t ≤ tStar
    · exact (min_le_left _ _).trans (hanti_1 ⟨ht.1, h1⟩ ⟨htStar_mem.1.le, le_rfl⟩ h1)
    · push Not at h1
      by_cases h2 : t ≤ tInf
      · exact (min_le_left _ _).trans (hmono_2 ⟨le_rfl, htStar_mem.2⟩ ⟨h1.le, h2⟩ h1.le)
      · push Not at h2
        calc
          min (P tStar) (P ob) ≤ min (P tInf) (P ob) := min_le_min_right _ htStar_le_tInf_val
          _ ≤ P t := h_Icc_tInf_ob t ⟨h2.le, ht.2⟩
  have hm_mem : ∃ t₀ ∈ Icc ra ob, P t₀ = min (P tStar) (P ob) := by
    rcases le_total (P tStar) (P ob) with hle | hle
    · exact ⟨tStar, ⟨htStar_mem.1.le, htStar_le_ob⟩, (min_eq_left hle).symm⟩
    · exact ⟨ob, ⟨hraob.le, le_rfl⟩, (min_eq_right hle).symm⟩
  rw [lognormalModel_nadir_eq_neg_sInf_Icc hra hraob hσ hnc,
    sInf_image_Icc_eq_of_le hm_mem hm_le]

/-- Equation `(238)`: whenever $\overline{P}'(t_{\mathrm{inflect}}) \ge 0$, the nadir of the
lognormal restore model is $\overline{N} = -\min\{\overline{P}(t_*), \overline{P}(o_b)\}$.
This holds across both $t_{\mathrm{inflect}} \le o_b$ and $t_{\mathrm{inflect}} > o_b$: when
$t_{\mathrm{inflect}} > o_b$ and $\overline{P}'(o_b) \le 0$, $t_* \ge o_b$ so
$\overline{P}(o_b) \le \overline{P}(t_*)$ and $\min\{\overline{P}(t_*), \overline{P}(o_b)\} =
\overline{P}(o_b)$. -/
theorem lognormalModel_nadir (nc ra ob μ σ : ℝ)
    (hra : 0 ≤ ra) (hraob : ra < ob) (hσ : 0 < σ) (hnc : 0 < nc)
    (hinf : 0 ≤ nc * lognormalRestoreDensity ra μ σ (lognormalInflectTime ra μ σ) - nc / ob) :
    meanPerformanceNadir (fun t ↦ if 0 ≤ t ∧ t ≤ ob then nc / ob else 0)
        (lognormalRestoreRate nc ra μ σ) =
      -min
        (meanPerformanceCurve (fun t ↦ if 0 ≤ t ∧ t ≤ ob then nc / ob else 0)
          (lognormalRestoreRate nc ra μ σ) (lognormalCriticalTime ra ob μ σ))
        (meanPerformanceCurve (fun t ↦ if 0 ≤ t ∧ t ≤ ob then nc / ob else 0)
          (lognormalRestoreRate nc ra μ σ) ob) := by
  by_cases htinf_ob : lognormalInflectTime ra μ σ ≤ ob
  · exact lognormalModel_nadir_of_inflect_le_ob_and_deriv_nonneg nc ra ob μ σ
      hra hraob hσ hnc htinf_ob hinf
  · push Not at htinf_ob
    have hob : 0 < ob := hra.trans_lt hraob
    have hdisc := (lognormalPerf_deriv_inflect_nonneg_iff_disc hob hσ hnc).mp hinf
    have htStar_mem := lognormalCriticalTime_mem_Ioc_inflect ra ob μ σ hσ
    have htStar_deriv := lognormalCriticalTime_deriv_eq_zero nc ra ob μ σ hob hσ hdisc
    by_cases hob_deriv : 0 < nc * lognormalRestoreDensity ra μ σ ob - nc / ob
    · have h_nadir := lognormalModel_nadir_of_deriv_ob_pos nc ra ob μ σ
        hra hraob hσ hnc htinf_ob hob_deriv
      have htStar_lt_ob : lognormalCriticalTime ra ob μ σ < ob := by
        by_contra hnot
        push Not at hnot
        have hle := (lognormalPerf_deriv_strictMonoOn_Icc_inflect nc ra ob μ σ hnc hσ).monotoneOn
          ⟨hraob.le, htinf_ob.le⟩ ⟨htStar_mem.1.le, htStar_mem.2⟩ hnot
        linarith
      have hmono : MonotoneOn
          (meanPerformanceCurve (fun t ↦ if 0 ≤ t ∧ t ≤ ob then nc / ob else 0)
            (lognormalRestoreRate nc ra μ σ))
          (Icc (lognormalCriticalTime ra ob μ σ) ob) := by
        refine lognormalPerf_monotoneOn_Icc hra hσ htStar_mem.1.le le_rfl fun t ht ↦ ?_
        have hle := (lognormalPerf_deriv_strictMonoOn_Icc_inflect nc ra ob μ σ hnc hσ).monotoneOn
          ⟨htStar_mem.1.le, htStar_mem.2⟩
          ⟨htStar_mem.1.le.trans ht.1.le, (ht.2.trans htinf_ob).le⟩ ht.1.le
        linarith
      have hp_le : meanPerformanceCurve (fun t ↦ if 0 ≤ t ∧ t ≤ ob then nc / ob else 0)
          (lognormalRestoreRate nc ra μ σ) (lognormalCriticalTime ra ob μ σ) ≤
          meanPerformanceCurve (fun t ↦ if 0 ≤ t ∧ t ≤ ob then nc / ob else 0)
            (lognormalRestoreRate nc ra μ σ) ob :=
        hmono ⟨le_rfl, htStar_lt_ob.le⟩ ⟨htStar_lt_ob.le, le_rfl⟩ htStar_lt_ob.le
      rw [h_nadir, min_eq_left hp_le]
    · push Not at hob_deriv
      have h_nadir := lognormalModel_nadir_of_deriv_ob_nonpos nc ra ob μ σ
        hra hraob hσ hnc htinf_ob hob_deriv
      have hob_le_tStar : ob ≤ lognormalCriticalTime ra ob μ σ := by
        by_contra hnot
        push Not at hnot
        have hlt := (lognormalPerf_deriv_strictMonoOn_Icc_inflect nc ra ob μ σ hnc hσ)
          ⟨htStar_mem.1.le, htStar_mem.2⟩ ⟨hraob.le, htinf_ob.le⟩ hnot
        linarith
      let lamO : ℝ → ℝ := fun t ↦ if 0 ≤ t ∧ t ≤ ob then nc / ob else 0
      let lamR : ℝ → ℝ := lognormalRestoreRate nc ra μ σ
      have hO_ob : outageCumulative lamO ob = ∫ τ in Ioi 0, lamO τ :=
        outageCumulative_eq_total_of_support hob.le (integrableOn_constOutage nc ob)
          (fun t ht ↦ by simp [not_le.mpr ht]) le_rfl
      have hO_tStar : outageCumulative lamO (lognormalCriticalTime ra ob μ σ) =
          ∫ τ in Ioi 0, lamO τ :=
        outageCumulative_eq_total_of_support hob.le (integrableOn_constOutage nc ob)
          (fun t ht ↦ by simp [not_le.mpr ht]) hob_le_tStar
      have hR_mono : restoreCumulative lamR ob ≤
          restoreCumulative lamR (lognormalCriticalTime ra ob μ σ) :=
        restoreCumulative_mono (lognormalRestoreRate_nonneg nc ra μ σ hnc.le hσ.le)
          (integrableOn_lognormalRestoreRate nc ra μ σ hra hσ) hob_le_tStar
      have hp_le : meanPerformanceCurve lamO lamR ob ≤
          meanPerformanceCurve lamO lamR (lognormalCriticalTime ra ob μ σ) := by
        rw [meanPerformanceCurve_apply, meanPerformanceCurve_apply, hO_ob, hO_tStar]
        linarith
      rw [h_nadir, min_eq_right hp_le]

/-- Complete four-case classification of the nadir for the lognormal restore model
(Section III-B, lines 224–238). -/
theorem lognormalModel_nadir_cases (nc ra ob μ σ : ℝ)
    (hra : 0 ≤ ra) (hraob : ra < ob) (hσ : 0 < σ) (hnc : 0 < nc) :
    (lognormalInflectTime ra μ σ ≤ ob ∧
        nc * lognormalRestoreDensity ra μ σ (lognormalInflectTime ra μ σ) - nc / ob ≤ 0 →
      meanPerformanceNadir (fun t ↦ if 0 ≤ t ∧ t ≤ ob then nc / ob else 0)
          (lognormalRestoreRate nc ra μ σ) =
        -meanPerformanceCurve (fun t ↦ if 0 ≤ t ∧ t ≤ ob then nc / ob else 0)
          (lognormalRestoreRate nc ra μ σ) ob) ∧
    (lognormalInflectTime ra μ σ ≤ ob ∧
        0 < nc * lognormalRestoreDensity ra μ σ (lognormalInflectTime ra μ σ) - nc / ob →
      meanPerformanceNadir (fun t ↦ if 0 ≤ t ∧ t ≤ ob then nc / ob else 0)
          (lognormalRestoreRate nc ra μ σ) =
        -min
          (meanPerformanceCurve (fun t ↦ if 0 ≤ t ∧ t ≤ ob then nc / ob else 0)
            (lognormalRestoreRate nc ra μ σ) (lognormalCriticalTime ra ob μ σ))
          (meanPerformanceCurve (fun t ↦ if 0 ≤ t ∧ t ≤ ob then nc / ob else 0)
            (lognormalRestoreRate nc ra μ σ) ob)) ∧
    (ob < lognormalInflectTime ra μ σ ∧
        nc * lognormalRestoreDensity ra μ σ ob - nc / ob ≤ 0 →
      meanPerformanceNadir (fun t ↦ if 0 ≤ t ∧ t ≤ ob then nc / ob else 0)
          (lognormalRestoreRate nc ra μ σ) =
        -meanPerformanceCurve (fun t ↦ if 0 ≤ t ∧ t ≤ ob then nc / ob else 0)
          (lognormalRestoreRate nc ra μ σ) ob) ∧
    (ob < lognormalInflectTime ra μ σ ∧
        0 < nc * lognormalRestoreDensity ra μ σ ob - nc / ob →
      meanPerformanceNadir (fun t ↦ if 0 ≤ t ∧ t ≤ ob then nc / ob else 0)
          (lognormalRestoreRate nc ra μ σ) =
        -meanPerformanceCurve (fun t ↦ if 0 ≤ t ∧ t ≤ ob then nc / ob else 0)
          (lognormalRestoreRate nc ra μ σ) (lognormalCriticalTime ra ob μ σ)) :=
  ⟨fun h ↦ lognormalModel_nadir_of_deriv_inflect_nonpos nc ra ob μ σ hra hraob hσ hnc h.1 h.2,
   fun h ↦ lognormalModel_nadir_of_inflect_le_ob_and_deriv_nonneg nc ra ob μ σ
     hra hraob hσ hnc h.1 h.2.le,
   fun h ↦ lognormalModel_nadir_of_deriv_ob_nonpos nc ra ob μ σ hra hraob hσ hnc h.1 h.2,
   fun h ↦ lognormalModel_nadir_of_deriv_ob_pos nc ra ob μ σ hra hraob hσ hnc h.1 h.2⟩

end NadirAnalysis

section RestorationDurations

lemma stdNormalCDF_zero : stdNormalCDF 0 = 1 / 2 := by
  let γ : Measure ℝ := gaussianReal 0 1
  have hsymm : γ (Iic 0) = γ (Ici 0) := by
    have hmap : γ.map (fun x : ℝ ↦ -x) = γ := by
      simpa [γ] using gaussianReal_map_neg (μ := 0) (v := 1)
    calc
      γ (Iic 0) = (γ.map (fun x : ℝ ↦ -x)) (Iic 0) := by rw [hmap]
      _ = γ ((fun x : ℝ ↦ -x) ⁻¹' Iic 0) :=
        Measure.map_apply measurable_neg measurableSet_Iic
      _ = γ (Ici 0) := by
        congr 1; ext x; simp
  have hunion : Iic (0 : ℝ) ∪ Ici 0 = univ := Iic_union_Ici
  have hinter : Iic (0 : ℝ) ∩ Ici 0 = ({0} : Set ℝ) := Iic_inter_Ici.trans (Icc_self 0)
  have hnull : γ {0} = 0 :=
    @measure_singleton _ _ γ
      (nullSingletonClass_gaussianReal (μ := 0) (one_ne_zero : (1 : ℝ≥0) ≠ 0)) 0
  have hadd := measure_union_add_inter (μ := γ) (Iic (0 : ℝ)) (measurableSet_Ici (a := (0 : ℝ)))
  rw [hunion, hinter, hnull, add_zero, ← hsymm, measure_univ, ← two_mul] at hadd
  have hreal : γ.real (Iic 0) = 1 / 2 := by
    have hto := congr_arg ENNReal.toReal hadd
    rw [ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hto
    rw [Measure.real]
    linarith
  rw [stdNormalCDF_apply, cdf_eq_real]
  exact hreal

/-- Equation `(242)`: at time $r_a + \overline{D}_{\mathrm{GM}} = r_a + e^{\mu}$, half of the
expected restorations have occurred: $\overline{R}(r_a + \overline{D}_{\mathrm{GM}}) = n_c / 2$. -/
theorem lognormalRestoreCumulative_durationGM (nc ra μ σ : ℝ) (hra : 0 ≤ ra) (hσ : 0 < σ) :
    restoreCumulative (lognormalRestoreRate nc ra μ σ)
      (ra + lognormalRestoreDurationGM μ) = nc / 2 := by
  have hgt : ra < ra + lognormalRestoreDurationGM μ := by
    rw [lognormalRestoreDurationGM_def]
    exact lt_add_of_pos_right ra (Real.exp_pos _)
  rw [lognormalRestoreCumulative_eq nc ra μ σ _ hra hσ,
    ite_eq_left_iff.mpr fun h ↦ (h hgt).elim,
    lognormalRestoreDurationGM_def, add_sub_cancel_left, Real.log_exp, sub_self, zero_div,
    stdNormalCDF_zero]
  ring

/-- Equation `(242)`: at time $r_a + \overline{D}_{95\%}^{\mathrm{ln}} =
r_a + \exp(\mu + \sigma q_{95})$ with $\Phi(q_{95}) = 19/20$, 95% of the expected restorations have
occurred: $\overline{R}(r_a + \overline{D}_{95\%}^{\mathrm{ln}}) = (19/20) n_c$. -/
theorem lognormalRestoreCumulative_duration95 (nc ra μ σ q95 : ℝ)
    (hra : 0 ≤ ra) (hσ : 0 < σ) (hq95 : stdNormalCDF q95 = 19 / 20) :
    restoreCumulative (lognormalRestoreRate nc ra μ σ)
      (ra + lognormalRestoreDuration95 μ σ q95) = (19 / 20) * nc := by
  have hgt : ra < ra + lognormalRestoreDuration95 μ σ q95 := by
    rw [lognormalRestoreDuration95_def]
    exact lt_add_of_pos_right ra (Real.exp_pos _)
  have harg : (Real.log (Real.exp (μ + σ * q95)) - μ) / σ = q95 := by
    rw [Real.log_exp]
    field_simp [hσ.ne']
    ring
  rw [lognormalRestoreCumulative_eq nc ra μ σ _ hra hσ,
    ite_eq_left_iff.mpr fun h ↦ (h hgt).elim,
    lognormalRestoreDuration95_def, add_sub_cancel_left, harg, hq95]
  ring

end RestorationDurations

section TypicalTransmissionExample

/-- Median expected number of outages $n = 14$ (rounded from $13.5$) for typical North American
NERC TADS transmission resilience events with at least 10 outages (Section V, line 326). -/
def typicalTransmissionNc : ℝ := 14

/-- Median outage duration $o_b = 2.69\text{ h}$ for typical North American transmission resilience
events (Section V, line 327). -/
noncomputable def typicalTransmissionOb : ℝ := 269 / 100

/-- Median time to first restore $r_a = 0.52\text{ h}$ for typical North American transmission
resilience events (Section V, line 328). -/
noncomputable def typicalTransmissionRa : ℝ := 52 / 100

/-- Median lognormal log-location parameter $\mu = 1.64$ for typical North American transmission
resilience events (Section V, line 329). -/
noncomputable def typicalTransmissionMu : ℝ := 164 / 100

/-- Median lognormal log-scale parameter $\sigma = 1.56$ for typical North American transmission
resilience events (Section V, line 330). -/
noncomputable def typicalTransmissionSigma : ℝ := 156 / 100

/-- Joint parameter validity ($0 \le r_a < o_b$, $\sigma > 0$, $n_c > 0$) for the typical North
American NERC TADS transmission resilience event parameters (Section V, lines 325–331). -/
theorem typicalTransmission_valid :
    0 ≤ typicalTransmissionRa ∧ typicalTransmissionRa < typicalTransmissionOb ∧
    0 < typicalTransmissionSigma ∧ 0 < typicalTransmissionNc := by
  dsimp [typicalTransmissionRa, typicalTransmissionOb, typicalTransmissionSigma,
    typicalTransmissionNc]
  norm_num

/-- Closed-form performance curve area $\overline{A}$ evaluated at the typical North American
transmission resilience event parameters (Section V, lines 325–331). -/
theorem typicalTransmission_area :
    meanPerformanceArea
        (fun t ↦ if 0 ≤ t ∧ t ≤ typicalTransmissionOb then
          typicalTransmissionNc / typicalTransmissionOb else 0)
        (lognormalRestoreRate typicalTransmissionNc typicalTransmissionRa
          typicalTransmissionMu typicalTransmissionSigma) =
      14 * (52 / 100 + Real.exp (164 / 100 + (156 / 100) ^ 2 / 2) - (269 / 100) / 2) := by
  obtain ⟨hra, hraob, hσ, hnc⟩ := typicalTransmission_valid
  rw [lognormalModel_area typicalTransmissionNc typicalTransmissionRa typicalTransmissionOb
    typicalTransmissionMu typicalTransmissionSigma hra hraob hσ hnc]
  dsimp [typicalTransmissionNc, typicalTransmissionRa, typicalTransmissionOb,
    typicalTransmissionMu, typicalTransmissionSigma]

/-- Inflection time $t_{\mathrm{inflect}}$, geometric mean restoration duration
$\overline{D}_{\mathrm{GM}}$, and half-restoration cumulative count $\overline{R}(r_a +
\overline{D}_{\mathrm{GM}}) = 7$ at the typical North American transmission resilience event
parameters (Section V, lines 325–331). -/
theorem typicalTransmission_inflect_and_gm :
    lognormalInflectTime typicalTransmissionRa typicalTransmissionMu
        typicalTransmissionSigma =
      52 / 100 + Real.exp (164 / 100 - (156 / 100) ^ 2) ∧
    lognormalRestoreDurationGM typicalTransmissionMu = Real.exp (164 / 100) ∧
    restoreCumulative
      (lognormalRestoreRate typicalTransmissionNc typicalTransmissionRa
        typicalTransmissionMu typicalTransmissionSigma)
      (typicalTransmissionRa + lognormalRestoreDurationGM typicalTransmissionMu) = 7 := by
  obtain ⟨hra, _, hσ, _⟩ := typicalTransmission_valid
  refine ⟨?_, ?_, ?_⟩
  · dsimp [lognormalInflectTime, typicalTransmissionRa, typicalTransmissionMu,
      typicalTransmissionSigma]
  · dsimp [lognormalRestoreDurationGM, typicalTransmissionMu]
  · rw [lognormalRestoreCumulative_durationGM typicalTransmissionNc typicalTransmissionRa
      typicalTransmissionMu typicalTransmissionSigma hra hσ]
    dsimp [typicalTransmissionNc]
    norm_num

end TypicalTransmissionExample

end Papers.arxiv_2303_07930
