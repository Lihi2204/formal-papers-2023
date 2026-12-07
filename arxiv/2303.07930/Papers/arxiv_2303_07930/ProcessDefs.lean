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

public import Mathlib.Data.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.Basic

/-!
# Resilience Process Definitions and Basic Calculus API

Core definitions for Poisson-rate outage and restore models of electric power system resilience
events: mean cumulative outage and restore processes, the mean performance curve, normalized event
time densities, conditional event time distributions, and the area and nadir metrics.

## Main definitions

* `Papers.«arxiv-2303.07930».outageCumulative`: mean cumulative outages $\overline{O}(t)$.
* `Papers.«arxiv-2303.07930».restoreCumulative`: mean cumulative restores $\overline{R}(t)$.
* `Papers.«arxiv-2303.07930».meanPerformanceCurve`: mean performance curve
  $\overline{P}(t) = \overline{R}(t) - \overline{O}(t)$.
* `Papers.«arxiv-2303.07930».normalizedDensity`: normalized density $f(t) = \lambda(t)/n_c$.
* `Papers.«arxiv-2303.07930».meanEventTime`: mean event time $\int_0^\infty \tau f(\tau)\,d\tau$.
* `Papers.«arxiv-2303.07930».normalizedDensityMeasure`: probability measure on $\mathbb{R}$ with
  density $\lambda(t)/n$ on $(0, \infty)$.
* `Papers.«arxiv-2303.07930».meanPerformanceArea`: area
  $\overline{A} = -\int_0^\infty \overline{P}(t)\,dt$.
* `Papers.«arxiv-2303.07930».meanPerformanceNadir`: nadir
  $\overline{N} = -\inf_{t \ge 0} \overline{P}(t)$.

## Source correspondence

* `relatemetricsARXIV2.tex` (`arXiv:2303.07930v2`), Section I,
  Equations `(Ot)` and `(Pt)`, and Section II, Equations `(A)` and `(126)`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Papers.arxiv_2303_07930

/-- Mean cumulative number (or tracked quantity) of outages up to time `t`,
$\overline{O}(t) = \int_0^t \lambda_O(\tau)\,d\tau$. -/
noncomputable def outageCumulative (lamO : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in Ioc 0 t, lamO τ

/-- Mean cumulative number (or tracked quantity) of restores up to time `t`,
$\overline{R}(t) = \int_0^t \lambda_R(\tau)\,d\tau$. -/
noncomputable def restoreCumulative (lamR : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in Ioc 0 t, lamR τ

/-- Mean performance curve $\overline{P}(t) = \overline{R}(t) - \overline{O}(t)$, the negative of
the mean unrestored quantity at time `t`. -/
noncomputable def meanPerformanceCurve (lamO lamR : ℝ → ℝ) (t : ℝ) : ℝ :=
  restoreCumulative lamR t - outageCumulative lamO t

/-- Normalized probability density $f(t) = \lambda(t) / n_c$ of outage or restore times. -/
noncomputable def normalizedDensity (lam : ℝ → ℝ) (nc t : ℝ) : ℝ :=
  lam t / nc

/-- Mean outage or restore time $\int_0^\infty \tau f(\tau)\,d\tau$. -/
noncomputable def meanEventTime (lam : ℝ → ℝ) (nc : ℝ) : ℝ :=
  ∫ τ in Ioi 0, τ * normalizedDensity lam nc τ

/-- Conditional distribution of event times on `(0, ∞)` given total expected count `n > 0`,
with density $\lambda(t) / n$ with respect to Lebesgue measure restricted to `(0, ∞)`. -/
noncomputable def normalizedDensityMeasure (lam : ℝ → ℝ) (n : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun t ↦ ENNReal.ofReal (normalizedDensity lam n t))

/-- Area metric $\overline{A} = -\int_0^\infty \overline{P}(t)\,dt$ of the mean performance
curve. -/
noncomputable def meanPerformanceArea (lamO lamR : ℝ → ℝ) : ℝ :=
  -∫ t in Ioi 0, meanPerformanceCurve lamO lamR t

/-- Nadir metric $\overline{N} = -\inf_{t \ge 0} \overline{P}(t)$, the maximum mean unrestored
quantity during the event. -/
noncomputable def meanPerformanceNadir (lamO lamR : ℝ → ℝ) : ℝ :=
  -sInf (meanPerformanceCurve lamO lamR '' Ici 0)

section BasicAPI

lemma outageCumulative_def (lamO : ℝ → ℝ) :
    outageCumulative lamO = fun t ↦ ∫ τ in Ioc 0 t, lamO τ := by
  unfold outageCumulative; rfl

lemma restoreCumulative_def (lamR : ℝ → ℝ) :
    restoreCumulative lamR = fun t ↦ ∫ τ in Ioc 0 t, lamR τ := by
  unfold restoreCumulative; rfl

lemma meanPerformanceCurve_def (lamO lamR : ℝ → ℝ) :
    meanPerformanceCurve lamO lamR =
      fun t ↦ restoreCumulative lamR t - outageCumulative lamO t := by
  unfold meanPerformanceCurve; rfl

@[simp]
lemma meanPerformanceCurve_apply (lamO lamR : ℝ → ℝ) (t : ℝ) :
    meanPerformanceCurve lamO lamR t = restoreCumulative lamR t - outageCumulative lamO t := by
  unfold meanPerformanceCurve; rfl

@[simp]
lemma normalizedDensity_apply (lam : ℝ → ℝ) (nc t : ℝ) :
    normalizedDensity lam nc t = lam t / nc := by
  unfold normalizedDensity; rfl

lemma meanEventTime_def (lam : ℝ → ℝ) (nc : ℝ) :
    meanEventTime lam nc = ∫ τ in Ioi 0, τ * normalizedDensity lam nc τ := by
  unfold meanEventTime; rfl

lemma meanPerformanceArea_def (lamO lamR : ℝ → ℝ) :
    meanPerformanceArea lamO lamR = -∫ t in Ioi 0, meanPerformanceCurve lamO lamR t := by
  unfold meanPerformanceArea; rfl

lemma meanPerformanceNadir_def (lamO lamR : ℝ → ℝ) :
    meanPerformanceNadir lamO lamR = -sInf (meanPerformanceCurve lamO lamR '' Ici 0) := by
  unfold meanPerformanceNadir; rfl

@[simp]
lemma outageCumulative_of_nonpos (lamO : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    outageCumulative lamO t = 0 := by
  simp [outageCumulative_def, Ioc_eq_empty_of_le ht]

@[simp]
lemma restoreCumulative_of_nonpos (lamR : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    restoreCumulative lamR t = 0 := by
  simp [restoreCumulative_def, Ioc_eq_empty_of_le ht]

lemma meanPerformanceCurve_of_nonpos (lamO lamR : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    meanPerformanceCurve lamO lamR t = 0 := by
  simp [ht]

lemma outageCumulative_nonneg {lamO : ℝ → ℝ} (hnonneg : ∀ t, 0 ≤ lamO t) (t : ℝ) :
    0 ≤ outageCumulative lamO t := by
  rw [outageCumulative_def]
  exact setIntegral_nonneg measurableSet_Ioc fun x _ ↦ hnonneg x

lemma restoreCumulative_nonneg {lamR : ℝ → ℝ} (hnonneg : ∀ t, 0 ≤ lamR t) (t : ℝ) :
    0 ≤ restoreCumulative lamR t := by
  rw [restoreCumulative_def]
  exact setIntegral_nonneg measurableSet_Ioc fun x _ ↦ hnonneg x

lemma outageCumulative_mono {lamO : ℝ → ℝ} (hnonneg : ∀ t, 0 ≤ lamO t)
    (hint : IntegrableOn lamO (Ioi 0)) :
    Monotone (outageCumulative lamO) := by
  intro a b hab
  by_cases ha : a ≤ 0
  · rw [outageCumulative_of_nonpos lamO ha]
    exact outageCumulative_nonneg hnonneg b
  · push Not at ha
    rw [outageCumulative_def]
    exact setIntegral_mono_set (hint.mono_set Ioc_subset_Ioi_self)
      (ae_of_all _ fun x ↦ hnonneg x) (ae_of_all _ fun x hx ↦ ⟨hx.1, hx.2.trans hab⟩)

lemma restoreCumulative_mono {lamR : ℝ → ℝ} (hnonneg : ∀ t, 0 ≤ lamR t)
    (hint : IntegrableOn lamR (Ioi 0)) :
    Monotone (restoreCumulative lamR) :=
  outageCumulative_mono hnonneg hint

lemma outageCumulative_le_total {lamO : ℝ → ℝ} (hnonneg : ∀ t, 0 ≤ lamO t)
    (hint : IntegrableOn lamO (Ioi 0)) (t : ℝ) :
    outageCumulative lamO t ≤ ∫ τ in Ioi 0, lamO τ := by
  rw [outageCumulative_def]
  exact setIntegral_mono_set hint (ae_of_all _ fun x ↦ hnonneg x)
    (ae_of_all _ fun _ hx ↦ hx.1)

lemma restoreCumulative_le_total {lamR : ℝ → ℝ} (hnonneg : ∀ t, 0 ≤ lamR t)
    (hint : IntegrableOn lamR (Ioi 0)) (t : ℝ) :
    restoreCumulative lamR t ≤ ∫ τ in Ioi 0, lamR τ :=
  outageCumulative_le_total hnonneg hint t

lemma restoreCumulative_eq_zero_of_support {lamR : ℝ → ℝ} {ra : ℝ}
    (hsupp : ∀ t, t < ra → lamR t = 0) {t : ℝ} (ht : t ≤ ra) :
    restoreCumulative lamR t = 0 := by
  rw [restoreCumulative_def]; dsimp only
  rw [integral_Ioc_eq_integral_Ioo]
  exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ hsupp x (hx.2.trans_le ht)

lemma outageCumulative_eq_total_of_support {lamO : ℝ → ℝ} {ob : ℝ} (hob : 0 ≤ ob)
    (hint : IntegrableOn lamO (Ioi 0)) (hsupp : ∀ t, ob < t → lamO t = 0)
    {t : ℝ} (ht : ob ≤ t) :
    outageCumulative lamO t = ∫ τ in Ioi 0, lamO τ := by
  have hdisj1 : Disjoint (Ioc 0 ob) (Ioc ob t) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
  have hsub2 : Ioc ob t ⊆ Ioi 0 := fun _ hx ↦ hob.trans_lt hx.1
  have h1 : outageCumulative lamO t = ∫ τ in Ioc 0 ob, lamO τ := by
    rw [outageCumulative_def]; dsimp only
    rw [← Ioc_union_Ioc_eq_Ioc hob ht,
      setIntegral_union hdisj1 measurableSet_Ioc
        (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set hsub2)]
    have hzero : ∫ τ in Ioc ob t, lamO τ = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ hsupp x hx.1
    rw [hzero, add_zero]
  have h2 : ∫ τ in Ioi 0, lamO τ = ∫ τ in Ioc 0 ob, lamO τ := by
    rw [← Ioc_union_Ioi_eq_Ioi hob,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hob))]
    have hzero : ∫ τ in Ioi ob, lamO τ = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ hsupp x hx
    rw [hzero, add_zero]
  rw [h1, h2]

lemma restoreCumulative_eq_total_of_support {lamR : ℝ → ℝ} {rb : ℝ} (hrb : 0 ≤ rb)
    (hint : IntegrableOn lamR (Ioi 0)) (hsupp : ∀ t, rb < t → lamR t = 0)
    {t : ℝ} (ht : rb ≤ t) :
    restoreCumulative lamR t = ∫ τ in Ioi 0, lamR τ :=
  outageCumulative_eq_total_of_support hrb hint hsupp ht

/-- As `t → ∞`, the mean cumulative outages $\overline{O}(t)$ converge to the total
$\int_0^\infty \lambda_O(\tau)\,d\tau$. -/
lemma tendsto_outageCumulative_atTop {lamO : ℝ → ℝ} (hint : IntegrableOn lamO (Ioi 0)) :
    Tendsto (outageCumulative lamO) atTop (𝓝 (∫ τ in Ioi 0, lamO τ)) := by
  have hdom : Tendsto (fun t : ℝ ↦ ∫ τ in Ioi 0, (Ioc 0 t).indicator lamO τ)
      atTop (𝓝 (∫ τ in Ioi 0, lamO τ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun τ ↦ ‖lamO τ‖) ?_ ?_ hint.norm ?_
    · exact Eventually.of_forall fun t ↦ hint.aestronglyMeasurable.indicator measurableSet_Ioc
    · exact Eventually.of_forall fun t ↦ ae_of_all _ fun τ ↦ norm_indicator_le_norm_self lamO τ
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine ae_of_all _ fun τ (hτ : 0 < τ) ↦ ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop τ] with t ht
      rw [indicator_of_mem (show τ ∈ Ioc 0 t from ⟨hτ, ht⟩)]
  refine hdom.congr fun t ↦ ?_
  rw [outageCumulative_def]; dsimp only
  rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi,
    indicator_indicator, inter_eq_right.mpr Ioc_subset_Ioi_self]

/-- As `t → ∞`, the mean cumulative restores $\overline{R}(t)$ converge to the total
$\int_0^\infty \lambda_R(\tau)\,d\tau$. -/
lemma tendsto_restoreCumulative_atTop {lamR : ℝ → ℝ} (hint : IntegrableOn lamR (Ioi 0)) :
    Tendsto (restoreCumulative lamR) atTop (𝓝 (∫ τ in Ioi 0, lamR τ)) :=
  tendsto_outageCumulative_atTop hint

/-- When total expected outages equal total expected restores,
$\lim_{t \to \infty} \overline{P}(t) = 0$. -/
lemma tendsto_meanPerformanceCurve_atTop {lamO lamR : ℝ → ℝ}
    (hintO : IntegrableOn lamO (Ioi 0)) (hintR : IntegrableOn lamR (Ioi 0))
    (htot : ∫ τ in Ioi 0, lamO τ = ∫ τ in Ioi 0, lamR τ) :
    Tendsto (meanPerformanceCurve lamO lamR) atTop (𝓝 0) := by
  have h := (tendsto_restoreCumulative_atTop hintR).sub (tendsto_outageCumulative_atTop hintO)
  simpa [meanPerformanceCurve_def, htot] using h

/-- Continuity of the mean cumulative outage curve for integrable outage rates on `(0, ∞)`. -/
lemma continuous_outageCumulative {lamO : ℝ → ℝ} (hint : IntegrableOn lamO (Ioi 0)) :
    Continuous (outageCumulative lamO) := by
  have hint_all : Integrable ((Ioi 0).indicator lamO) :=
    hint.integrable_indicator measurableSet_Ioi
  have hcont : Continuous (fun t : ℝ ↦ ∫ τ in (0 : ℝ)..t, (Ioi 0).indicator lamO τ) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hint_all.intervalIntegrable) 0
  refine hcont.congr fun t ↦ ?_
  by_cases ht : t ≤ 0
  · rw [outageCumulative_of_nonpos lamO ht, intervalIntegral.integral_of_ge ht, neg_eq_zero]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    simp [not_lt.mpr hx.2]
  · push Not at ht
    rw [outageCumulative_def]; dsimp only
    rw [intervalIntegral.integral_of_le ht.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    exact indicator_of_mem hx.1 lamO

/-- Continuity of the mean cumulative restore curve for integrable restore rates on `(0, ∞)`. -/
lemma continuous_restoreCumulative {lamR : ℝ → ℝ} (hint : IntegrableOn lamR (Ioi 0)) :
    Continuous (restoreCumulative lamR) :=
  continuous_outageCumulative hint

/-- Continuity of the mean performance curve $\overline{P}(t)$. -/
lemma continuous_meanPerformanceCurve {lamO lamR : ℝ → ℝ}
    (hintO : IntegrableOn lamO (Ioi 0)) (hintR : IntegrableOn lamR (Ioi 0)) :
    Continuous (meanPerformanceCurve lamO lamR) :=
  (continuous_restoreCumulative hintR).sub (continuous_outageCumulative hintO)

/-- The normalized density $f(t) = \lambda(t) / n_c$ integrates to `1` over `(0, ∞)`. -/
lemma integral_normalizedDensity_eq_one {lam : ℝ → ℝ} {nc : ℝ} (hnc : nc ≠ 0)
    (htot : ∫ τ in Ioi 0, lam τ = nc) :
    ∫ τ in Ioi 0, normalizedDensity lam nc τ = 1 := by
  simp only [normalizedDensity_apply, div_eq_mul_inv]
  rw [integral_mul_const, htot, mul_inv_cancel₀ hnc]

/-- Mean event time expressed as normalized first moment
$(\int_0^\infty \tau \lambda(\tau)\,d\tau)/n_c$. -/
lemma meanEventTime_eq_div {lam : ℝ → ℝ} (nc : ℝ) :
    meanEventTime lam nc = (∫ τ in Ioi 0, τ * lam τ) / nc := by
  simp only [meanEventTime_def, normalizedDensity_apply]
  have hfn : (fun τ ↦ τ * (lam τ / nc)) = fun τ ↦ (τ * lam τ) * nc⁻¹ := by
    ext τ; ring
  rw [hfn, integral_mul_const, div_eq_mul_inv]

/-- Given `n > 0` and $\int_0^\infty \lambda(\tau)\,d\tau = n$, `normalizedDensityMeasure lam n`
is a probability measure on `ℝ`. -/
lemma isProbabilityMeasure_normalizedDensityMeasure {lam : ℝ → ℝ} {n : ℝ}
    (hn : 0 < n) (hnonneg : ∀ t, 0 ≤ lam t) (hint : IntegrableOn lam (Ioi 0))
    (htot : ∫ τ in Ioi 0, lam τ = n) :
    IsProbabilityMeasure (normalizedDensityMeasure lam n) where
  measure_univ := by
    unfold normalizedDensityMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hint' : IntegrableOn (normalizedDensity lam n) (Ioi 0) :=
      hint.div_const n
    have hnonneg' : 0 ≤ᶠ[ae (volume.restrict (Ioi 0))] normalizedDensity lam n :=
      ae_of_all _ fun t ↦ div_nonneg (hnonneg t) hn.le
    rw [← ofReal_integral_eq_lintegral_ofReal hint' hnonneg',
      integral_normalizedDensity_eq_one hn.ne' htot, ENNReal.ofReal_one]

end BasicAPI

end Papers.arxiv_2303_07930
