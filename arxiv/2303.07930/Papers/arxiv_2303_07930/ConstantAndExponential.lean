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

public import «Papers».arxiv_2303_07930.GeneralMetrics
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Exponential

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Constant-Rate and Exponential-Rate Resilience Process Models

Formalizes Sections III-A and III-C (and the corresponding event duration relations in Section VI)
of Dobson (`arXiv:2303.07930v2`): closed-form cumulative curves, mean event times, area metrics,
nadir formulas, and restore/event durations for constant-rate outage and restore processes and for
constant-rate outage paired with exponential-rate restore processes.

## Main definitions

* `Papers.«arxiv-2303.07930».constOutageRate`: constant outage rate $\lambda_O(t) = n_c / o_b$ on
  $[0, o_b]$.
* `Papers.«arxiv-2303.07930».constRestoreRate`: constant restore rate
  $\lambda_R(t) = n_c / (r_b - r_a)$ on $[r_a, r_b]$.
* `Papers.«arxiv-2303.07930».constRestoreDuration`: restore duration $\overline{D}_n = r_b - r_a$.
* `Papers.«arxiv-2303.07930».expRestoreDensity`: shifted exponential restore density
  $f_r(t) = \tau^{-1} e^{-(t - r_a)/\tau}$ for $t \ge r_a$.
* `Papers.«arxiv-2303.07930».expRestoreRate`: exponential restore rate
  $\lambda_R(t) = n_c f_r(t)$.
* `Papers.«arxiv-2303.07930».expRestoreDuration95`: 95% exponential restore duration
  $\overline{D}_{95\%}^{\exp} = \tau \ln 20$.

## Main results

* `Papers.«arxiv-2303.07930».constOutageCumulative_eq`: Equation `(averageO)`.
* `Papers.«arxiv-2303.07930».constRestoreCumulative_eq`: Equation `(averageR)`.
* `Papers.«arxiv-2303.07930».constModel_area`: Equation `(areaRconstant)`.
* `Papers.«arxiv-2303.07930».constModel_nadir_of_restore_gt_outage`,
  `Papers.«arxiv-2303.07930».constModel_nadir_of_restore_lt_outage`,
  `Papers.«arxiv-2303.07930».constModel_nadir`: Section III-A nadir formulas.
* `Papers.«arxiv-2303.07930».expRestoreCumulative_eq`: Equation `(averageRexponential)`.
* `Papers.«arxiv-2303.07930».expModel_area`: Equation `(areaRexp)`.
* `Papers.«arxiv-2303.07930».expModel_nadir`: Equations `(260)`–`(261)`.
* `Papers.«arxiv-2303.07930».expRestoreCumulative_duration95`: 95% restoration at
  $r_a + \tau \ln 20$.

## Source correspondence

* `relatemetricsARXIV2.tex` (`arXiv:2303.07930v2`), Section III-A
  (lines 146–174), Section III-C (lines 244–264), and Section VI (line 354).
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Papers.arxiv_2303_07930

section ConstantModel

/-- Constant outage rate $\lambda_O(t) = n_c / o_b$ for $0 \le t \le o_b$ and $0$ otherwise. -/
noncomputable def constOutageRate (nc ob t : ℝ) : ℝ :=
  if 0 ≤ t ∧ t ≤ ob then nc / ob else 0

/-- Constant restore rate $\lambda_R(t) = n_c / (r_b - r_a)$ for $r_a \le t \le r_b$ and $0$
otherwise. -/
noncomputable def constRestoreRate (nc ra rb t : ℝ) : ℝ :=
  if ra ≤ t ∧ t ≤ rb then nc / (rb - ra) else 0

/-- Restore duration $\overline{D}_n = r_b - r_a$ for the constant-rate restore process. -/
def constRestoreDuration (ra rb : ℝ) : ℝ :=
  rb - ra

lemma constOutageRate_def (nc ob : ℝ) :
    constOutageRate nc ob = fun t ↦ if 0 ≤ t ∧ t ≤ ob then nc / ob else 0 := by
  unfold constOutageRate; rfl

@[simp]
lemma constOutageRate_apply (nc ob t : ℝ) :
    constOutageRate nc ob t = if 0 ≤ t ∧ t ≤ ob then nc / ob else 0 := by
  unfold constOutageRate; rfl

lemma constRestoreRate_def (nc ra rb : ℝ) :
    constRestoreRate nc ra rb = fun t ↦ if ra ≤ t ∧ t ≤ rb then nc / (rb - ra) else 0 := by
  unfold constRestoreRate; rfl

@[simp]
lemma constRestoreRate_apply (nc ra rb t : ℝ) :
    constRestoreRate nc ra rb t = if ra ≤ t ∧ t ≤ rb then nc / (rb - ra) else 0 := by
  unfold constRestoreRate; rfl

lemma constRestoreDuration_def :
    constRestoreDuration = fun ra rb ↦ rb - ra := by
  unfold constRestoreDuration; rfl

@[simp]
lemma constRestoreDuration_apply (ra rb : ℝ) :
    constRestoreDuration ra rb = rb - ra := by
  unfold constRestoreDuration; rfl

/-- Section VI, line 354: event duration equals time to first restore $r_a$ plus restore
duration $\overline{D}_n = r_b - r_a$. -/
theorem constEventDuration_eq (ra rb : ℝ) :
    ra + constRestoreDuration ra rb = rb := by
  simp [sub_eq_add_neg]

private lemma constOutageRate_nonneg {nc ob : ℝ} (hnc : 0 ≤ nc) (hob : 0 ≤ ob) (t : ℝ) :
    0 ≤ constOutageRate nc ob t := by
  simp only [constOutageRate_apply]
  split_ifs
  · exact div_nonneg hnc hob
  · exact le_rfl

private lemma constRestoreRate_nonneg {nc ra rb : ℝ} (hnc : 0 ≤ nc) (hrarb : ra ≤ rb) (t : ℝ) :
    0 ≤ constRestoreRate nc ra rb t := by
  simp only [constRestoreRate_apply]
  split_ifs
  · exact div_nonneg hnc (sub_nonneg.mpr hrarb)
  · exact le_rfl

private lemma integrableOn_constOutageRate_Ioi (nc ob : ℝ) :
    IntegrableOn (constOutageRate nc ob) (Ioi 0) := by
  have heq : (Ioi (0 : ℝ)).indicator (constOutageRate nc ob) =
      (Ioc (0 : ℝ) ob).indicator (fun _ ↦ nc / ob) := by
    ext t
    by_cases ht : t ∈ Ioc (0 : ℝ) ob
    · simp [ht.1, ht.1.le, ht.2]
    · simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with ht1 | ht2
      · have hnot0 : ¬ 0 < t := not_lt.mpr ht1
        simp [hnot0]
      · by_cases ht0 : 0 < t <;> simp [ht0, ht2]
  rw [← integrable_indicator_iff measurableSet_Ioi, heq,
    integrable_indicator_iff measurableSet_Ioc]
  exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

private lemma integrableOn_constRestoreRate_Ioi (nc ra rb : ℝ) :
    IntegrableOn (constRestoreRate nc ra rb) (Ioi 0) := by
  have heq : (Ioi (0 : ℝ)).indicator (constRestoreRate nc ra rb) =
      (Ioi (0 : ℝ) ∩ Icc ra rb).indicator (fun _ ↦ nc / (rb - ra)) := by
    ext t
    by_cases ht0 : 0 < t
    · by_cases ht : ra ≤ t ∧ t ≤ rb <;> simp [ht0, ht]
    · simp [ht0]
  rw [← integrable_indicator_iff measurableSet_Ioi, heq,
    integrable_indicator_iff (measurableSet_Ioi.inter measurableSet_Icc)]
  refine integrableOn_const ?_
  exact ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_right)
    (by rw [Real.volume_Icc (a := ra) (b := rb)]; exact ENNReal.ofReal_lt_top))

private lemma integrableOn_mul_constOutageRate_Ioi (nc ob : ℝ) :
    IntegrableOn (fun τ ↦ τ * constOutageRate nc ob τ) (Ioi 0) := by
  have heq : (Ioi (0 : ℝ)).indicator (fun τ ↦ τ * constOutageRate nc ob τ) =
      (Ioc (0 : ℝ) ob).indicator (fun τ ↦ τ * (nc / ob)) := by
    ext t
    by_cases ht : t ∈ Ioc (0 : ℝ) ob
    · simp [ht.1, ht.1.le, ht.2]
    · simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with ht1 | ht2
      · have hnot0 : ¬ 0 < t := not_lt.mpr ht1
        simp [hnot0]
      · by_cases ht0 : 0 < t <;> simp [ht0, ht2]
  rw [← integrable_indicator_iff measurableSet_Ioi, heq,
    integrable_indicator_iff measurableSet_Ioc]
  have hg : Continuous (fun τ : ℝ ↦ τ * (nc / ob)) := continuous_id.mul continuous_const
  exact (hg.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

private lemma integrableOn_mul_constRestoreRate_Ioi (nc ra rb : ℝ) :
    IntegrableOn (fun τ ↦ τ * constRestoreRate nc ra rb τ) (Ioi 0) := by
  have heq : (Ioi (0 : ℝ)).indicator (fun τ ↦ τ * constRestoreRate nc ra rb τ) =
      (Ioi (0 : ℝ) ∩ Icc ra rb).indicator (fun τ ↦ τ * (nc / (rb - ra))) := by
    ext t
    by_cases ht0 : 0 < t
    · by_cases ht : ra ≤ t ∧ t ≤ rb <;> simp [ht0, ht]
    · simp [ht0]
  rw [← integrable_indicator_iff measurableSet_Ioi, heq,
    integrable_indicator_iff (measurableSet_Ioi.inter measurableSet_Icc)]
  have hg : Continuous (fun τ : ℝ ↦ τ * (nc / (rb - ra))) := continuous_id.mul continuous_const
  exact (hg.continuousOn.integrableOn_compact isCompact_Icc).mono_set inter_subset_right

/-- Equation `(averageO)`: closed-form mean cumulative outage curve $\overline{O}(t)$ for a
constant-rate outage process $\lambda_O = n_c / o_b$ on $[0, o_b]$. -/
theorem constOutageCumulative_eq (nc : ℝ) {ob : ℝ} (hob : 0 < ob) (t : ℝ) :
    (t ≤ 0 → outageCumulative (constOutageRate nc ob) t = 0) ∧
    (0 ≤ t ∧ t ≤ ob → outageCumulative (constOutageRate nc ob) t = (nc / ob) * t) ∧
    (ob ≤ t → outageCumulative (constOutageRate nc ob) t = nc) := by
  have hmid : ∀ s : ℝ, 0 ≤ s ∧ s ≤ ob →
      outageCumulative (constOutageRate nc ob) s = (nc / ob) * s := by
    intro s hs
    rw [outageCumulative_def]; dsimp only
    have hcongr : ∫ τ in Ioc 0 s, constOutageRate nc ob τ = ∫ _ in Ioc 0 s, (nc / ob) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
      simp [hτ.1.le, hτ.2.trans hs.2]
    rw [hcongr, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hs.1, sub_zero,
      mul_comm]
  have hob_val : outageCumulative (constOutageRate nc ob) ob = nc := by
    rw [hmid ob ⟨hob.le, le_rfl⟩, div_mul_cancel₀ _ hob.ne']
  refine ⟨fun ht ↦ outageCumulative_of_nonpos _ ht, fun ht ↦ hmid t ht, fun ht ↦ ?_⟩
  have htot : ∀ {s : ℝ}, ob ≤ s → outageCumulative (constOutageRate nc ob) s =
      ∫ τ in Ioi 0, constOutageRate nc ob τ := fun hs ↦
    outageCumulative_eq_total_of_support hob.le (integrableOn_constOutageRate_Ioi nc ob)
      (fun τ hτ ↦ by simp [not_le.mpr hτ]) hs
  rw [htot ht, ← htot le_rfl, hob_val]

/-- Equation `(averageR)`: closed-form mean cumulative restore curve $\overline{R}(t)$ for a
constant-rate restore process $\lambda_R = n_c / (r_b - r_a)$ on $[r_a, r_b]$. -/
theorem constRestoreCumulative_eq (nc : ℝ) {ra rb : ℝ} (hra : 0 ≤ ra) (hrarb : ra < rb) (t : ℝ) :
    (t ≤ ra → restoreCumulative (constRestoreRate nc ra rb) t = 0) ∧
    (ra ≤ t ∧ t ≤ rb → restoreCumulative (constRestoreRate nc ra rb) t =
      (nc / (rb - ra)) * (t - ra)) ∧
    (rb ≤ t → restoreCumulative (constRestoreRate nc ra rb) t = nc) := by
  have hzero : ∀ s : ℝ, s ≤ ra → restoreCumulative (constRestoreRate nc ra rb) s = 0 := by
    intro s hs
    exact restoreCumulative_eq_zero_of_support (fun τ hτ ↦ by simp [not_le.mpr hτ]) hs
  have hmid : ∀ s : ℝ, ra ≤ s ∧ s ≤ rb →
      restoreCumulative (constRestoreRate nc ra rb) s = (nc / (rb - ra)) * (s - ra) := by
    intro s hs
    have hint := integrableOn_constRestoreRate_Ioi nc ra rb
    have hdisj : Disjoint (Ioc 0 ra) (Ioc ra s) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
    have hsub1 : Ioc 0 ra ⊆ Ioi 0 := Ioc_subset_Ioi_self
    have hsub2 : Ioc ra s ⊆ Ioi 0 := fun _ hx ↦ hra.trans_lt hx.1
    rw [restoreCumulative_def]; dsimp only
    rw [← Ioc_union_Ioc_eq_Ioc hra hs.1,
      setIntegral_union hdisj measurableSet_Ioc (hint.mono_set hsub1) (hint.mono_set hsub2)]
    have h1 : ∫ τ in Ioc 0 ra, constRestoreRate nc ra rb τ = 0 := by
      rw [integral_Ioc_eq_integral_Ioo]
      exact setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ by simp [not_le.mpr hτ.2]
    have h2 : ∫ τ in Ioc ra s, constRestoreRate nc ra rb τ = (nc / (rb - ra)) * (s - ra) := by
      have hcongr : ∫ τ in Ioc ra s, constRestoreRate nc ra rb τ =
          ∫ _ in Ioc ra s, (nc / (rb - ra)) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
        simp [hτ.1.le, hτ.2.trans hs.2]
      rw [hcongr, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hs.1, mul_comm]
    rw [h1, h2, zero_add]
  have hrb_pos : 0 < rb := hra.trans_lt hrarb
  have hrb_ne : rb - ra ≠ 0 := sub_ne_zero.mpr hrarb.ne'
  have hrb_val : restoreCumulative (constRestoreRate nc ra rb) rb = nc := by
    rw [hmid rb ⟨hrarb.le, le_rfl⟩, div_mul_cancel₀ _ hrb_ne]
  refine ⟨fun ht ↦ hzero t ht, fun ht ↦ hmid t ht, fun ht ↦ ?_⟩
  have htot : ∀ {s : ℝ}, rb ≤ s → restoreCumulative (constRestoreRate nc ra rb) s =
      ∫ τ in Ioi 0, constRestoreRate nc ra rb τ := fun hs ↦
    restoreCumulative_eq_total_of_support hrb_pos.le
      (integrableOn_constRestoreRate_Ioi nc ra rb) (fun τ hτ ↦ by simp [not_le.mpr hτ]) hs
  rw [htot ht, ← htot le_rfl, hrb_val]

private lemma integral_constOutageRate_Ioi (nc : ℝ) {ob : ℝ} (hob : 0 < ob) :
    ∫ τ in Ioi 0, constOutageRate nc ob τ = nc := by
  have h := outageCumulative_eq_total_of_support hob.le (integrableOn_constOutageRate_Ioi nc ob)
    (fun τ hτ ↦ by simp [not_le.mpr hτ]) le_rfl
  rw [← h, (constOutageCumulative_eq nc hob ob).2.2 le_rfl]

private lemma integral_constRestoreRate_Ioi (nc : ℝ) {ra rb : ℝ} (hra : 0 ≤ ra) (hrarb : ra < rb) :
    ∫ τ in Ioi 0, constRestoreRate nc ra rb τ = nc := by
  have h := restoreCumulative_eq_total_of_support (hra.trans_lt hrarb).le
    (integrableOn_constRestoreRate_Ioi nc ra rb) (fun τ hτ ↦ by simp [not_le.mpr hτ]) le_rfl
  rw [← h, (constRestoreCumulative_eq nc hra hrarb rb).2.2 le_rfl]

/-- Section III-A, line 161: mean outage time $\overline{o} = o_b / 2$ for a constant-rate outage
process on $[0, o_b]$. -/
theorem constModel_meanOutageTime {ob nc : ℝ} (hob : 0 < ob) (hnc : 0 < nc) :
    meanEventTime (constOutageRate nc ob) nc = ob / 2 := by
  rw [meanEventTime_eq_div]
  have hint := integrableOn_mul_constOutageRate_Ioi nc ob
  rw [← Ioc_union_Ioi_eq_Ioi hob.le,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hob.le))]
  have htail : ∫ τ in Ioi ob, τ * constOutageRate nc ob τ = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ by simp [not_le.mpr hτ]
  have hhead : ∫ τ in Ioc 0 ob, τ * constOutageRate nc ob τ = (nc / ob) * (ob ^ 2 / 2) := by
    have hcongr : ∫ τ in Ioc 0 ob, τ * constOutageRate nc ob τ =
        ∫ τ in Ioc 0 ob, (nc / ob) * τ := by
      refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
      simp [hτ.1.le, hτ.2, mul_comm]
    rw [hcongr, integral_const_mul, ← intervalIntegral.integral_of_le hob.le, integral_id]
    ring
  rw [htail, add_zero, hhead]
  field_simp [hob.ne', hnc.ne']

/-- Section III-A, line 161: mean restore time $\overline{r} = (r_a + r_b) / 2$ for a
constant-rate restore process on $[r_a, r_b]$. -/
theorem constModel_meanRestoreTime {ra rb nc : ℝ} (hra : 0 ≤ ra) (hrarb : ra < rb) (hnc : 0 < nc) :
    meanEventTime (constRestoreRate nc ra rb) nc = (ra + rb) / 2 := by
  rw [meanEventTime_eq_div]
  have hint := integrableOn_mul_constRestoreRate_Ioi nc ra rb
  have hrb_pos : 0 < rb := hra.trans_lt hrarb
  have hdisj1 : Disjoint (Ioc 0 rb) (Ioi rb) := Ioc_disjoint_Ioi_same
  have hdisj2 : Disjoint (Ioc 0 ra) (Ioc ra rb) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
  rw [← Ioc_union_Ioi_eq_Ioi hrb_pos.le,
    setIntegral_union hdisj1 measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hrb_pos.le)),
    ← Ioc_union_Ioc_eq_Ioc hra hrarb.le,
    setIntegral_union hdisj2 measurableSet_Ioc
      (hint.mono_set Ioc_subset_Ioi_self)
      (hint.mono_set fun _ hx ↦ hra.trans_lt hx.1)]
  have h1 : ∫ τ in Ioc 0 ra, τ * constRestoreRate nc ra rb τ = 0 := by
    rw [integral_Ioc_eq_integral_Ioo]
    exact setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ by simp [not_le.mpr hτ.2]
  have h3 : ∫ τ in Ioi rb, τ * constRestoreRate nc ra rb τ = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ by simp [not_le.mpr hτ]
  have h2 : ∫ τ in Ioc ra rb, τ * constRestoreRate nc ra rb τ =
      (nc / (rb - ra)) * ((rb ^ 2 - ra ^ 2) / 2) := by
    have hcongr : ∫ τ in Ioc ra rb, τ * constRestoreRate nc ra rb τ =
        ∫ τ in Ioc ra rb, (nc / (rb - ra)) * τ := by
      refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
      simp [hτ.1.le, hτ.2, mul_comm]
    rw [hcongr, integral_const_mul, ← intervalIntegral.integral_of_le hrarb.le, integral_id]
  rw [h1, h2, h3, zero_add, add_zero]
  have hne : rb - ra ≠ 0 := sub_ne_zero.mpr hrarb.ne'
  field_simp [hne, hnc.ne']
  ring

/-- Equation `(areaRconstant)`: area metric $\overline{A} = n_c (\frac{1}{2}(r_a + r_b) -
\frac{1}{2} o_b)$ for constant-rate outage and restore processes. -/
theorem constModel_area {ra ob rb nc : ℝ} (hra : 0 ≤ ra) (hraob : ra < ob) (hrarb : ra < rb)
    (hnc : 0 < nc) :
    meanPerformanceArea (constOutageRate nc ob) (constRestoreRate nc ra rb) =
      nc * ((ra + rb) / 2 - ob / 2) := by
  have hob : 0 < ob := hra.trans_lt hraob
  have harea := (meanPerformanceArea_eq_mul_mean_time_diff
    (constOutageRate_nonneg hnc.le hob.le) (constRestoreRate_nonneg hnc.le hrarb.le)
    (integrableOn_constOutageRate_Ioi nc ob) (integrableOn_constRestoreRate_Ioi nc ra rb)
    (integrableOn_mul_constOutageRate_Ioi nc ob) (integrableOn_mul_constRestoreRate_Ioi nc ra rb)
    (integral_constOutageRate_Ioi nc hob) (integral_constRestoreRate_Ioi nc hra hrarb)).2
  rw [harea, constModel_meanRestoreTime hra hrarb hnc, constModel_meanOutageTime hob hnc]

private lemma constModel_curve_at_ra {ra ob rb nc : ℝ} (hra : 0 ≤ ra) (hraob : ra < ob)
    (hrarb : ra < rb) :
    meanPerformanceCurve (constOutageRate nc ob) (constRestoreRate nc ra rb) ra =
      -(nc / ob) * ra := by
  have hob : 0 < ob := hra.trans_lt hraob
  rw [meanPerformanceCurve_apply,
    (constRestoreCumulative_eq nc hra hrarb ra).1 le_rfl,
    (constOutageCumulative_eq nc hob ra).2.1 ⟨hra, hraob.le⟩]
  ring

private lemma constModel_curve_at_ob_of_lt {ra ob rb nc : ℝ} (hra : 0 ≤ ra) (hraob : ra < ob)
    (hrarb : ra < rb) (hnc : 0 < nc) (hlt : nc / (rb - ra) < nc / ob) :
    meanPerformanceCurve (constOutageRate nc ob) (constRestoreRate nc ra rb) ob =
      -(nc - (nc / (rb - ra)) * (ob - ra)) := by
  have hob : 0 < ob := hra.trans_lt hraob
  have hob_lt_sub : ob < rb - ra := by
    rw [div_lt_div_iff₀ (sub_pos.mpr hrarb) hob] at hlt
    nlinarith
  have hob_le_rb : ob ≤ rb := by linarith
  rw [meanPerformanceCurve_apply,
    (constRestoreCumulative_eq nc hra hrarb ob).2.1 ⟨hraob.le, hob_le_rb⟩,
    (constOutageCumulative_eq nc hob ob).2.2 le_rfl]
  ring

/-- Section III-A, line 169: when $\lambda_R > \lambda_O$ ($n_c / o_b < n_c / (r_b - r_a)$), the
mean performance curve increases on $[r_a, o_b]$ and the nadir $\overline{N} = n_c r_a / o_b$ is
attained at $t = r_a$. -/
theorem constModel_nadir_of_restore_gt_outage {ra ob rb nc : ℝ} (hra : 0 ≤ ra) (hraob : ra < ob)
    (hrarb : ra < rb) (hnc : 0 < nc) (hgt : nc / ob < nc / (rb - ra)) :
    meanPerformanceNadir (constOutageRate nc ob) (constRestoreRate nc ra rb) = nc * ra / ob ∧
    ∀ t ∈ Ici (0 : ℝ),
      meanPerformanceCurve (constOutageRate nc ob) (constRestoreRate nc ra rb) ra ≤
        meanPerformanceCurve (constOutageRate nc ob) (constRestoreRate nc ra rb) t := by
  have hob : 0 < ob := hra.trans_lt hraob
  have hmin_Icc : ∀ t ∈ Icc ra ob,
      meanPerformanceCurve (constOutageRate nc ob) (constRestoreRate nc ra rb) ra ≤
        meanPerformanceCurve (constOutageRate nc ob) (constRestoreRate nc ra rb) t := by
    intro t ht
    rw [constModel_curve_at_ra hra hraob hrarb, meanPerformanceCurve_apply,
      (constOutageCumulative_eq nc hob t).2.1 ⟨hra.trans ht.1, ht.2⟩]
    by_cases htrb : t ≤ rb
    · rw [(constRestoreCumulative_eq nc hra hrarb t).2.1 ⟨ht.1, htrb⟩]
      have hdiff_nonneg : 0 ≤ (nc / (rb - ra) - nc / ob) * (t - ra) :=
        mul_nonneg (sub_nonneg.mpr hgt.le) (sub_nonneg.mpr ht.1)
      linarith
    · push Not at htrb
      rw [(constRestoreCumulative_eq nc hra hrarb t).2.2 htrb.le]
      have hO_le : (nc / ob) * t ≤ nc := by
        calc (nc / ob) * t ≤ (nc / ob) * ob :=
              mul_le_mul_of_nonneg_left ht.2 (div_nonneg hnc.le hob.le)
          _ = nc := div_mul_cancel₀ _ hob.ne'
      have hO_ra_nonneg : 0 ≤ (nc / ob) * ra :=
        mul_nonneg (div_nonneg hnc.le hob.le) hra
      linarith
  have hnadir := meanPerformanceNadir_eq_neg_sInf_Icc hra hraob
    (constOutageRate_nonneg hnc.le hob.le) (constRestoreRate_nonneg hnc.le hrarb.le)
    (integrableOn_constOutageRate_Ioi nc ob) (integrableOn_constRestoreRate_Ioi nc ra rb)
    (fun τ hτ ↦ by simp [not_le.mpr hτ]) (fun τ hτ ↦ by simp [not_le.mpr hτ])
  rcases hnadir with ⟨hnadir_eq, tMin, htMin_mem, htMin_glob⟩
  have hglob_ra : ∀ t ∈ Ici (0 : ℝ),
      meanPerformanceCurve (constOutageRate nc ob) (constRestoreRate nc ra rb) ra ≤
        meanPerformanceCurve (constOutageRate nc ob) (constRestoreRate nc ra rb) t :=
    fun t ht ↦ (hmin_Icc tMin htMin_mem).trans (htMin_glob t ht)
  have hsInf_eq : sInf (meanPerformanceCurve (constOutageRate nc ob)
      (constRestoreRate nc ra rb) '' Icc ra ob) =
      meanPerformanceCurve (constOutageRate nc ob) (constRestoreRate nc ra rb) ra := by
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨meanPerformanceCurve (constOutageRate nc ob)
        (constRestoreRate nc ra rb) ra, by rintro y ⟨t, ht, rfl⟩; exact hmin_Icc t ht⟩
        ⟨ra, ⟨le_rfl, hraob.le⟩, rfl⟩
    · refine le_csInf ⟨meanPerformanceCurve (constOutageRate nc ob)
        (constRestoreRate nc ra rb) ra, ⟨ra, ⟨le_rfl, hraob.le⟩, rfl⟩⟩ ?_
      rintro y ⟨t, ht, rfl⟩; exact hmin_Icc t ht
  refine ⟨?_, hglob_ra⟩
  rw [hnadir_eq, hsInf_eq, constModel_curve_at_ra hra hraob hrarb]
  ring

/-- Section III-A, line 170: when $\lambda_R < \lambda_O$ ($n_c / (r_b - r_a) < n_c / o_b$), the
mean performance curve decreases on $[r_a, o_b]$ and the nadir
$\overline{N} = n_c - \lambda_R(o_b - r_a) = n_c (r_b - o_b)/(r_b - r_a)$ is attained at
$t = o_b$. -/
theorem constModel_nadir_of_restore_lt_outage {ra ob rb nc : ℝ} (hra : 0 ≤ ra) (hraob : ra < ob)
    (hrarb : ra < rb) (hnc : 0 < nc) (hlt : nc / (rb - ra) < nc / ob) :
    meanPerformanceNadir (constOutageRate nc ob) (constRestoreRate nc ra rb) =
      nc - (nc / (rb - ra)) * (ob - ra) ∧
    meanPerformanceNadir (constOutageRate nc ob) (constRestoreRate nc ra rb) =
      nc * (rb - ob) / (rb - ra) ∧
    ∀ t ∈ Ici (0 : ℝ),
      meanPerformanceCurve (constOutageRate nc ob) (constRestoreRate nc ra rb) ob ≤
        meanPerformanceCurve (constOutageRate nc ob) (constRestoreRate nc ra rb) t := by
  have hob : 0 < ob := hra.trans_lt hraob
  have hob_lt_sub : ob < rb - ra := by
    rw [div_lt_div_iff₀ (sub_pos.mpr hrarb) hob] at hlt
    nlinarith
  have hob_le_rb : ob ≤ rb := by linarith
  have hmin_Icc : ∀ t ∈ Icc ra ob,
      meanPerformanceCurve (constOutageRate nc ob) (constRestoreRate nc ra rb) ob ≤
        meanPerformanceCurve (constOutageRate nc ob) (constRestoreRate nc ra rb) t := by
    intro t ht
    rw [constModel_curve_at_ob_of_lt hra hraob hrarb hnc hlt, meanPerformanceCurve_apply,
      (constOutageCumulative_eq nc hob t).2.1 ⟨hra.trans ht.1, ht.2⟩,
      (constRestoreCumulative_eq nc hra hrarb t).2.1 ⟨ht.1, ht.2.trans hob_le_rb⟩]
    have hdiff_nonneg : 0 ≤ (nc / ob - nc / (rb - ra)) * (ob - t) :=
      mul_nonneg (sub_nonneg.mpr hlt.le) (sub_nonneg.mpr ht.2)
    have hob_eq : (nc / ob) * ob = nc := div_mul_cancel₀ _ hob.ne'
    linarith
  have hnadir := meanPerformanceNadir_eq_neg_sInf_Icc hra hraob
    (constOutageRate_nonneg hnc.le hob.le) (constRestoreRate_nonneg hnc.le hrarb.le)
    (integrableOn_constOutageRate_Ioi nc ob) (integrableOn_constRestoreRate_Ioi nc ra rb)
    (fun τ hτ ↦ by simp [not_le.mpr hτ]) (fun τ hτ ↦ by simp [not_le.mpr hτ])
  rcases hnadir with ⟨hnadir_eq, tMin, htMin_mem, htMin_glob⟩
  have hglob_ob : ∀ t ∈ Ici (0 : ℝ),
      meanPerformanceCurve (constOutageRate nc ob) (constRestoreRate nc ra rb) ob ≤
        meanPerformanceCurve (constOutageRate nc ob) (constRestoreRate nc ra rb) t :=
    fun t ht ↦ (hmin_Icc tMin htMin_mem).trans (htMin_glob t ht)
  have hsInf_eq : sInf (meanPerformanceCurve (constOutageRate nc ob)
      (constRestoreRate nc ra rb) '' Icc ra ob) =
      meanPerformanceCurve (constOutageRate nc ob) (constRestoreRate nc ra rb) ob := by
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨meanPerformanceCurve (constOutageRate nc ob)
        (constRestoreRate nc ra rb) ob, by rintro y ⟨t, ht, rfl⟩; exact hmin_Icc t ht⟩
        ⟨ob, ⟨hraob.le, le_rfl⟩, rfl⟩
    · refine le_csInf ⟨meanPerformanceCurve (constOutageRate nc ob)
        (constRestoreRate nc ra rb) ob, ⟨ob, ⟨hraob.le, le_rfl⟩, rfl⟩⟩ ?_
      rintro y ⟨t, ht, rfl⟩; exact hmin_Icc t ht
  have hval1 : meanPerformanceNadir (constOutageRate nc ob) (constRestoreRate nc ra rb) =
      nc - (nc / (rb - ra)) * (ob - ra) := by
    rw [hnadir_eq, hsInf_eq, constModel_curve_at_ob_of_lt hra hraob hrarb hnc hlt, neg_neg]
  have hne : rb - ra ≠ 0 := sub_ne_zero.mpr hrarb.ne'
  have hval2 : nc - (nc / (rb - ra)) * (ob - ra) = nc * (rb - ob) / (rb - ra) := by
    field_simp [hne]
    ring
  exact ⟨hval1, hval1.trans hval2, hglob_ob⟩

/-- Section III-A, lines 167–171: unified nadir formula for constant-rate outage and restore
processes across all relative slope regimes. -/
theorem constModel_nadir {ra ob rb nc : ℝ} (hra : 0 ≤ ra) (hraob : ra < ob) (hrarb : ra < rb)
    (hnc : 0 < nc) :
    meanPerformanceNadir (constOutageRate nc ob) (constRestoreRate nc ra rb) =
      max (nc * ra / ob) (nc * (rb - ob) / (rb - ra)) := by
  have hob : 0 < ob := hra.trans_lt hraob
  have hsub : 0 < rb - ra := sub_pos.mpr hrarb
  rcases lt_trichotomy (nc / ob) (nc / (rb - ra)) with hgt | heq | hlt
  · rw [(constModel_nadir_of_restore_gt_outage hra hraob hrarb hnc hgt).1, max_eq_left]
    rw [div_lt_div_iff₀ hob hsub] at hgt
    rw [div_le_div_iff₀ hsub hob]
    nlinarith
  · have hsub_eq_ob : rb - ra = ob := by
      have := congrArg (fun x ↦ x * (ob * (rb - ra))) heq
      field_simp [hob.ne', hsub.ne'] at this
      exact this
    have hcurve_const : ∀ t ∈ Icc ra ob,
        meanPerformanceCurve (constOutageRate nc ob) (constRestoreRate nc ra rb) t =
          -(nc * ra / ob) := by
      intro t ht
      have htrb : t ≤ rb := by linarith [ht.2]
      rw [meanPerformanceCurve_apply,
        (constRestoreCumulative_eq nc hra hrarb t).2.1 ⟨ht.1, htrb⟩,
        (constOutageCumulative_eq nc hob t).2.1 ⟨hra.trans ht.1, ht.2⟩, hsub_eq_ob]
      ring
    have hnadir := (meanPerformanceNadir_eq_neg_sInf_Icc hra hraob
      (constOutageRate_nonneg hnc.le hob.le) (constRestoreRate_nonneg hnc.le hrarb.le)
      (integrableOn_constOutageRate_Ioi nc ob) (integrableOn_constRestoreRate_Ioi nc ra rb)
      (fun τ hτ ↦ by simp [not_le.mpr hτ]) (fun τ hτ ↦ by simp [not_le.mpr hτ])).1
    have hsInf : sInf (meanPerformanceCurve (constOutageRate nc ob)
        (constRestoreRate nc ra rb) '' Icc ra ob) = -(nc * ra / ob) := by
      refine le_antisymm ?_ ?_
      · exact csInf_le ⟨-(nc * ra / ob), by rintro y ⟨t, ht, rfl⟩; exact (hcurve_const t ht).ge⟩
          ⟨ra, ⟨le_rfl, hraob.le⟩, hcurve_const ra ⟨le_rfl, hraob.le⟩⟩
      · refine le_csInf ⟨-(nc * ra / ob), ⟨ra, ⟨le_rfl, hraob.le⟩,
          hcurve_const ra ⟨le_rfl, hraob.le⟩⟩⟩ ?_
        rintro y ⟨t, ht, rfl⟩; exact (hcurve_const t ht).ge
    have hbranch_eq : nc * (rb - ob) / (rb - ra) = nc * ra / ob := by
      have hrb_ob : rb - ob = ra := by linarith
      rw [hrb_ob, hsub_eq_ob]
    rw [hnadir, hsInf, neg_neg, hbranch_eq, max_self]
  · rw [(constModel_nadir_of_restore_lt_outage hra hraob hrarb hnc hlt).2.1, max_eq_right]
    rw [div_lt_div_iff₀ hsub hob] at hlt
    rw [div_le_div_iff₀ hob hsub]
    nlinarith

end ConstantModel

section ExponentialModel

/-- Shifted exponential restore time density $f_r(t) = \tau^{-1} e^{-(t - r_a)/\tau}$ for
$t \ge r_a$ and $0$ otherwise. -/
noncomputable def expRestoreDensity (ra τ t : ℝ) : ℝ :=
  if ra ≤ t then τ⁻¹ * Real.exp (-(t - ra) / τ) else 0

/-- Exponential restore rate $\lambda_R(t) = n_c f_r(t)$ with time constant $\tau$. -/
noncomputable def expRestoreRate (nc ra τ t : ℝ) : ℝ :=
  nc * expRestoreDensity ra τ t

/-- Duration to reach 95% restoration $\overline{D}_{95\%}^{\exp} = \tau \ln 20$ for an
exponential-rate restore process. -/
noncomputable def expRestoreDuration95 (τ : ℝ) : ℝ :=
  τ * Real.log 20

lemma expRestoreDensity_def (ra τ : ℝ) :
    expRestoreDensity ra τ = fun t ↦ if ra ≤ t then τ⁻¹ * Real.exp (-(t - ra) / τ) else 0 := by
  unfold expRestoreDensity; rfl

@[simp]
lemma expRestoreDensity_apply (ra τ t : ℝ) :
    expRestoreDensity ra τ t = if ra ≤ t then τ⁻¹ * Real.exp (-(t - ra) / τ) else 0 := by
  unfold expRestoreDensity; rfl

lemma expRestoreRate_def (nc ra τ : ℝ) :
    expRestoreRate nc ra τ = fun t ↦ nc * expRestoreDensity ra τ t := by
  unfold expRestoreRate; rfl

@[simp]
lemma expRestoreRate_apply (nc ra τ t : ℝ) :
    expRestoreRate nc ra τ t = nc * expRestoreDensity ra τ t := by
  unfold expRestoreRate; rfl

lemma expRestoreDuration95_def :
    expRestoreDuration95 = fun τ ↦ τ * Real.log 20 := by
  unfold expRestoreDuration95; rfl

@[simp]
lemma expRestoreDuration95_apply (τ : ℝ) :
    expRestoreDuration95 τ = τ * Real.log 20 := by
  unfold expRestoreDuration95; rfl

/-- Shifted exponential restore density expressed via Mathlib's `exponentialPDFReal`. -/
theorem expRestoreDensity_eq_exponentialPDFReal (ra τ t : ℝ) :
    expRestoreDensity ra τ t = ProbabilityTheory.exponentialPDFReal τ⁻¹ (t - ra) := by
  rw [expRestoreDensity_apply, ProbabilityTheory.exponentialPDFReal,
    ProbabilityTheory.gammaPDFReal]
  simp only [sub_nonneg, Real.rpow_one, Real.Gamma_one, inv_one, sub_self,
    Real.rpow_zero, mul_one, div_eq_mul_inv]
  by_cases ht : ra ≤ t
  · simp only [ht, ↓reduceIte]
    exact congrArg (fun x ↦ τ⁻¹ * Real.exp x) (by ring)
  · simp [ht]

private lemma expRestoreRate_nonneg {nc ra τ : ℝ} (hnc : 0 ≤ nc) (hτ : 0 < τ) (t : ℝ) :
    0 ≤ expRestoreRate nc ra τ t := by
  simp only [expRestoreRate_apply, expRestoreDensity_apply]
  by_cases h : ra ≤ t
  · simp only [h, ↓reduceIte]
    exact mul_nonneg hnc (mul_nonneg (inv_nonneg.mpr hτ.le) (Real.exp_nonneg _))
  · simp [h]

private lemma hasDerivAt_neg_exp_shifted {ra τ : ℝ} (t : ℝ) :
    HasDerivAt (fun s ↦ -Real.exp (-(s - ra) / τ)) (τ⁻¹ * Real.exp (-(t - ra) / τ)) t := by
  have hlin : HasDerivAt (fun s ↦ -(s - ra) / τ) (-τ⁻¹) t := by
    have h1 : HasDerivAt (fun s ↦ s - ra) 1 t := (hasDerivAt_id t).sub_const ra
    simpa [div_eq_mul_inv] using (h1.neg).mul_const τ⁻¹
  convert hlin.exp.neg using 1
  ring

private lemma tendsto_neg_exp_shifted_atTop {ra τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun s ↦ -Real.exp (-(s - ra) / τ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun s ↦ -(s - ra) / τ) atTop atBot := by
    have hsub : Tendsto (fun s ↦ s - ra) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-ra) tendsto_id
    have hneg : Tendsto (fun s ↦ -(s - ra)) atTop atBot := tendsto_neg_atTop_atBot.comp hsub
    simpa [div_eq_mul_inv] using hneg.atBot_mul_const (inv_pos.mpr hτ)
  simpa using (Real.tendsto_exp_atBot.comp h1).neg

private lemma integrableOn_expRestoreRate_Ioi (nc : ℝ) {ra τ : ℝ} (hra : 0 ≤ ra) (hτ : 0 < τ) :
    IntegrableOn (expRestoreRate nc ra τ) (Ioi 0) := by
  have hbase : IntegrableOn (fun t ↦ τ⁻¹ * Real.exp (-(t - ra) / τ)) (Ioi ra) := by
    refine integrableOn_Ioi_deriv_of_nonneg'
      (fun t _ ↦ hasDerivAt_neg_exp_shifted t)
      (fun t _ ↦ mul_nonneg (inv_nonneg.mpr hτ.le) (Real.exp_nonneg _))
      (tendsto_neg_exp_shifted_atTop hτ)
  rw [← Ioc_union_Ioi_eq_Ioi hra]
  refine IntegrableOn.union ?_ ?_
  · exact ((integrableOn_zero (μ := volume) (s := Ioo 0 ra)).congr_fun
      (fun t ht ↦ by simp [not_le.mpr ht.2]) measurableSet_Ioo).congr_set_ae
      Ioo_ae_eq_Ioc.symm
  · refine IntegrableOn.congr_fun (hbase.const_mul nc) (fun t ht ↦ ?_) measurableSet_Ioi
    simp [le_of_lt ht]

private lemma hasDerivAt_shifted_firstMoment {ra τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    HasDerivAt (fun s ↦ -(s + τ) * Real.exp (-(s - ra) / τ))
      (t * (τ⁻¹ * Real.exp (-(t - ra) / τ))) t := by
  have h1 : HasDerivAt (fun s ↦ -(s + τ)) (-1) t := ((hasDerivAt_id t).add_const τ).neg
  have hlin : HasDerivAt (fun s ↦ -(s - ra) / τ) (-τ⁻¹) t := by
    have hs : HasDerivAt (fun s ↦ s - ra) 1 t := (hasDerivAt_id t).sub_const ra
    simpa [div_eq_mul_inv] using (hs.neg).mul_const τ⁻¹
  convert h1.mul hlin.exp using 1
  field_simp [hτ.ne']
  ring

private lemma tendsto_shifted_firstMoment_atTop {ra τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun s ↦ -(s + τ) * Real.exp (-(s - ra) / τ)) atTop (𝓝 0) := by
  have hu : Tendsto (fun s : ℝ ↦ (s - ra) / τ) atTop atTop := by
    have hsub : Tendsto (fun s : ℝ ↦ s - ra) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-ra) tendsto_id
    simpa [div_eq_mul_inv] using hsub.atTop_mul_const (inv_pos.mpr hτ)
  have hlim1 : Tendsto (fun u : ℝ ↦ u ^ (1 : ℝ) * Real.exp (-1 * u)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 zero_lt_one
  have hlim0 : Tendsto (fun u : ℝ ↦ u ^ (0 : ℝ) * Real.exp (-1 * u)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 1 zero_lt_one
  have hcomb : Tendsto (fun u : ℝ ↦ -(τ * (u ^ (1 : ℝ) * Real.exp (-1 * u)) +
      (ra + τ) * (u ^ (0 : ℝ) * Real.exp (-1 * u)))) atTop (𝓝 0) := by
    simpa using ((hlim1.const_mul τ).add (hlim0.const_mul (ra + τ))).neg
  refine (hcomb.comp hu).congr' ?_
  filter_upwards [eventually_gt_atTop ra] with s _
  dsimp only [Function.comp_apply]
  rw [Real.rpow_one, Real.rpow_zero]
  have hexp_eq : -1 * ((s - ra) / τ) = -(s - ra) / τ := by ring
  rw [hexp_eq]
  have hs_eq : τ * ((s - ra) / τ) + (ra + τ) = s + τ := by
    rw [mul_div_cancel₀ _ hτ.ne']
    ring
  linarith [show -(τ * (((s - ra) / τ) * Real.exp (-(s - ra) / τ)) +
      (ra + τ) * (1 * Real.exp (-(s - ra) / τ))) =
      -(τ * ((s - ra) / τ) + (ra + τ)) * Real.exp (-(s - ra) / τ) by ring,
    congrArg (fun x ↦ -x * Real.exp (-(s - ra) / τ)) hs_eq]

private lemma integrableOn_and_integral_shifted_firstMoment {ra τ : ℝ} (hra : 0 ≤ ra) (hτ : 0 < τ) :
    IntegrableOn (fun t ↦ t * (τ⁻¹ * Real.exp (-(t - ra) / τ))) (Ioi ra) ∧
    ∫ t in Ioi ra, t * (τ⁻¹ * Real.exp (-(t - ra) / τ)) = ra + τ := by
  have hnonneg : ∀ t ∈ Ioi ra, 0 ≤ t * (τ⁻¹ * Real.exp (-(t - ra) / τ)) := by
    intro t ht
    exact mul_nonneg (hra.trans ht.le)
      (mul_nonneg (inv_nonneg.mpr hτ.le) (Real.exp_nonneg _))
  refine ⟨integrableOn_Ioi_deriv_of_nonneg'
    (fun t _ ↦ hasDerivAt_shifted_firstMoment hτ t) hnonneg
    (tendsto_shifted_firstMoment_atTop hτ), ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun t _ ↦ hasDerivAt_shifted_firstMoment hτ t) hnonneg
    (tendsto_shifted_firstMoment_atTop hτ)]
  simp

private lemma integrableOn_mul_expRestoreRate_Ioi (nc : ℝ) {ra τ : ℝ} (hra : 0 ≤ ra) (hτ : 0 < τ) :
    IntegrableOn (fun t ↦ t * expRestoreRate nc ra τ t) (Ioi 0) := by
  rcases integrableOn_and_integral_shifted_firstMoment hra hτ with ⟨hbase, _⟩
  rw [← Ioc_union_Ioi_eq_Ioi hra]
  refine IntegrableOn.union ?_ ?_
  · exact ((integrableOn_zero (μ := volume) (s := Ioo 0 ra)).congr_fun
      (fun t ht ↦ by simp [not_le.mpr ht.2]) measurableSet_Ioo).congr_set_ae
      Ioo_ae_eq_Ioc.symm
  · refine IntegrableOn.congr_fun (hbase.const_mul nc) (fun t ht ↦ ?_) measurableSet_Ioi
    simp only [expRestoreRate_apply, expRestoreDensity_apply, le_of_lt ht, ↓reduceIte]
    ring

/-- Equation `(averageRexponential)`: closed-form mean cumulative restore curve
$\overline{R}(t) = n_c [1 - e^{-(t - r_a)/\tau}]$ for $t \ge r_a$ and $0$ for $t < r_a$. -/
theorem expRestoreCumulative_eq (nc : ℝ) {ra τ : ℝ} (hra : 0 ≤ ra) (hτ : 0 < τ) (t : ℝ) :
    restoreCumulative (expRestoreRate nc ra τ) t =
      if ra ≤ t then nc * (1 - Real.exp (-(t - ra) / τ)) else 0 := by
  by_cases ht : ra ≤ t
  · simp only [ht, ↓reduceIte]
    have hint := integrableOn_expRestoreRate_Ioi nc hra hτ
    have hdisj : Disjoint (Ioc 0 ra) (Ioc ra t) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
    have hsub1 : Ioc 0 ra ⊆ Ioi 0 := Ioc_subset_Ioi_self
    have hsub2 : Ioc ra t ⊆ Ioi 0 := fun _ hx ↦ hra.trans_lt hx.1
    rw [restoreCumulative_def]; dsimp only
    rw [← Ioc_union_Ioc_eq_Ioc hra ht,
      setIntegral_union hdisj measurableSet_Ioc (hint.mono_set hsub1) (hint.mono_set hsub2)]
    have h1 : ∫ s in Ioc 0 ra, expRestoreRate nc ra τ s = 0 := by
      rw [integral_Ioc_eq_integral_Ioo]
      exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by simp [not_le.mpr hs.2]
    have h2 : ∫ s in Ioc ra t, expRestoreRate nc ra τ s =
        nc * (1 - Real.exp (-(t - ra) / τ)) := by
      have hcongr : ∫ s in Ioc ra t, expRestoreRate nc ra τ s =
          ∫ s in Ioc ra t, nc * (τ⁻¹ * Real.exp (-(s - ra) / τ)) := by
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        simp [hs.1.le]
      have hcont : Continuous (fun s : ℝ ↦ τ⁻¹ * Real.exp (-(s - ra) / τ)) :=
        continuous_const.mul (Real.continuous_exp.comp
          ((continuous_id.sub continuous_const).neg.div_const τ))
      rw [hcongr, integral_const_mul, ← intervalIntegral.integral_of_le ht,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ ↦ hasDerivAt_neg_exp_shifted s) (hcont.intervalIntegrable ra t)]
      simp only [sub_self, neg_zero, zero_div, Real.exp_zero]
      ring
    rw [h1, h2, zero_add]
  · simp only [ht, ↓reduceIte]
    exact restoreCumulative_eq_zero_of_support
      (fun s hs ↦ by simp [not_le.mpr hs]) (le_of_not_ge ht)

/-- Mean cumulative exponential restore curve expressed in terms of Mathlib's `expMeasure`
cumulative distribution function. -/
theorem expRestoreCumulative_eq_mul_cdf (nc : ℝ) {ra τ : ℝ} (hra : 0 ≤ ra) (hτ : 0 < τ) (t : ℝ) :
    restoreCumulative (expRestoreRate nc ra τ) t =
      nc * ProbabilityTheory.cdf (ProbabilityTheory.expMeasure τ⁻¹) (t - ra) := by
  rw [expRestoreCumulative_eq nc hra hτ t,
    ProbabilityTheory.cdf_expMeasure_eq (inv_pos.mpr hτ) (t - ra)]
  by_cases ht : ra ≤ t
  · have hsub : 0 ≤ t - ra := sub_nonneg.mpr ht
    simp only [ht, hsub, ↓reduceIte]
    congr 3
    rw [div_eq_mul_inv]
    ring
  · have hsub : ¬ 0 ≤ t - ra := by linarith
    simp [ht, hsub]

private lemma integral_expRestoreRate_Ioi (nc : ℝ) {ra τ : ℝ} (hra : 0 ≤ ra) (hτ : 0 < τ) :
    ∫ t in Ioi 0, expRestoreRate nc ra τ t = nc := by
  have ht := tendsto_restoreCumulative_atTop (integrableOn_expRestoreRate_Ioi nc hra hτ)
  have ht2 : Tendsto (restoreCumulative (expRestoreRate nc ra τ)) atTop (𝓝 nc) := by
    have hlim : Tendsto (fun t : ℝ ↦ nc * (1 - Real.exp (-(t - ra) / τ))) atTop (𝓝 nc) := by
      have h0 := tendsto_neg_exp_shifted_atTop (ra := ra) hτ
      have h1 : Tendsto (fun t : ℝ ↦ 1 + (-Real.exp (-(t - ra) / τ))) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add h0
      simpa [sub_eq_add_neg] using h1.const_mul nc
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop ra] with t htra
    rw [expRestoreCumulative_eq nc hra hτ t, ite_eq_left_iff.mpr fun h ↦ absurd htra h]
  exact tendsto_nhds_unique ht ht2

/-- Section III-C, line 246: mean restore time $\overline{r} = r_a + \tau$ for the shifted
exponential restore process with time constant $\tau$. -/
theorem expRestore_meanTime {ra τ nc : ℝ} (hra : 0 ≤ ra) (hτ : 0 < τ) (hnc : 0 < nc) :
    meanEventTime (expRestoreRate nc ra τ) nc = ra + τ := by
  rw [meanEventTime_def]
  have hint : IntegrableOn (fun t ↦ t * normalizedDensity (expRestoreRate nc ra τ) nc t)
      (Ioi 0) := by
    have hfn : (fun t ↦ t * normalizedDensity (expRestoreRate nc ra τ) nc t) =
        fun t ↦ nc⁻¹ * (t * expRestoreRate nc ra τ t) := by
      ext t
      simp only [normalizedDensity_apply, div_eq_mul_inv]
      ring
    rw [hfn]
    exact (integrableOn_mul_expRestoreRate_Ioi nc hra hτ).const_mul nc⁻¹
  rw [← Ioc_union_Ioi_eq_Ioi hra,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hra))]
  have h1 : ∫ t in Ioc 0 ra, t * normalizedDensity (expRestoreRate nc ra τ) nc t = 0 := by
    rw [integral_Ioc_eq_integral_Ioo]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by simp [not_le.mpr ht.2]
  have h2 : ∫ t in Ioi ra, t * normalizedDensity (expRestoreRate nc ra τ) nc t = ra + τ := by
    have hcongr : ∫ t in Ioi ra, t * normalizedDensity (expRestoreRate nc ra τ) nc t =
        ∫ t in Ioi ra, t * (τ⁻¹ * Real.exp (-(t - ra) / τ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      simp only [normalizedDensity_apply, expRestoreRate_apply, expRestoreDensity_apply,
        le_of_lt ht, ↓reduceIte]
      rw [mul_div_cancel_left₀ _ hnc.ne']
    rw [hcongr, (integrableOn_and_integral_shifted_firstMoment hra hτ).2]
  rw [h1, h2, zero_add]

/-- Equation `(areaRexp)`: area metric $\overline{A} = n_c (r_a + \tau - o_b / 2)$ for a
constant-rate outage process and an exponential-rate restore process. -/
theorem expModel_area {ra ob τ nc : ℝ} (hra : 0 ≤ ra) (hraob : ra < ob) (hτ : 0 < τ)
    (hnc : 0 < nc) :
    meanPerformanceArea (constOutageRate nc ob) (expRestoreRate nc ra τ) =
      nc * (ra + τ - ob / 2) := by
  have hob : 0 < ob := hra.trans_lt hraob
  have harea := (meanPerformanceArea_eq_mul_mean_time_diff
    (constOutageRate_nonneg hnc.le hob.le) (expRestoreRate_nonneg hnc.le hτ)
    (integrableOn_constOutageRate_Ioi nc ob) (integrableOn_expRestoreRate_Ioi nc hra hτ)
    (integrableOn_mul_constOutageRate_Ioi nc ob) (integrableOn_mul_expRestoreRate_Ioi nc hra hτ)
    (integral_constOutageRate_Ioi nc hob) (integral_expRestoreRate_Ioi nc hra hτ)).2
  rw [harea, expRestore_meanTime hra hτ hnc, constModel_meanOutageTime hob hnc]

/-- Equations `(260)`–`(261)`: nadir metric
$\overline{N} = -\min\{-\lambda_O r_a, n_c[1 - e^{-(o_b - r_a)/\tau}] - \lambda_O o_b\} =
n_c \max\{r_a / o_b, e^{-(o_b - r_a)/\tau}\}$ for a constant-rate outage process and an
exponential-rate restore process. -/
theorem expModel_nadir {ra ob τ nc : ℝ} (hra : 0 ≤ ra) (hraob : ra < ob) (hτ : 0 < τ)
    (hnc : 0 < nc) :
    meanPerformanceNadir (constOutageRate nc ob) (expRestoreRate nc ra τ) =
      -min (-(nc / ob) * ra) (nc * (1 - Real.exp (-(ob - ra) / τ)) - (nc / ob) * ob) ∧
    meanPerformanceNadir (constOutageRate nc ob) (expRestoreRate nc ra τ) =
      nc * max (ra / ob) (Real.exp (-(ob - ra) / τ)) := by
  have hob : 0 < ob := hra.trans_lt hraob
  have hcurve_Icc : ∀ t ∈ Icc ra ob,
      meanPerformanceCurve (constOutageRate nc ob) (expRestoreRate nc ra τ) t =
        nc * (1 - Real.exp (-(t - ra) / τ)) - (nc / ob) * t := by
    intro t ht
    rw [meanPerformanceCurve_apply, expRestoreCumulative_eq nc hra hτ t,
      ite_eq_left_iff.mpr fun h ↦ absurd ht.1 h,
      (constOutageCumulative_eq nc hob t).2.1 ⟨hra.trans ht.1, ht.2⟩]
  have hcurve_ra :
      meanPerformanceCurve (constOutageRate nc ob) (expRestoreRate nc ra τ) ra =
        -(nc / ob) * ra := by
    rw [hcurve_Icc ra ⟨le_rfl, hraob.le⟩]
    simp
  have hcurve_ob :
      meanPerformanceCurve (constOutageRate nc ob) (expRestoreRate nc ra τ) ob =
        nc * (1 - Real.exp (-(ob - ra) / τ)) - (nc / ob) * ob :=
    hcurve_Icc ob ⟨hraob.le, le_rfl⟩
  have hconcave_min : ∀ t ∈ Icc ra ob,
      min (meanPerformanceCurve (constOutageRate nc ob) (expRestoreRate nc ra τ) ra)
        (meanPerformanceCurve (constOutageRate nc ob) (expRestoreRate nc ra τ) ob) ≤
        meanPerformanceCurve (constOutageRate nc ob) (expRestoreRate nc ra τ) t := by
    intro t ht
    let θ : ℝ := (t - ra) / (ob - ra)
    have hsub_pos : 0 < ob - ra := sub_pos.mpr hraob
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ht.1) hsub_pos.le
    have hθ1 : θ ≤ 1 := (div_le_one hsub_pos).mpr (sub_le_sub_right ht.2 ra)
    have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
    have hsum : (1 - θ) + θ = 1 := sub_add_cancel 1 θ
    have harg : (1 - θ) * 0 + θ * (-(ob - ra) / τ) = -(t - ra) / τ := by
      dsimp only [θ]
      rw [mul_zero, zero_add]
      have hmul : ((t - ra) / (ob - ra)) * (-(ob - ra) / τ) = -(t - ra) / τ := by
        field_simp [hsub_pos.ne', hτ.ne']
      exact hmul
    have hexp_conv : Real.exp (-(t - ra) / τ) ≤
        (1 - θ) * Real.exp 0 + θ * Real.exp (-(ob - ra) / τ) := by
      rw [← harg]
      exact convexOn_exp.2 (mem_univ _) (mem_univ _) h1θ hθ0 hsum
    rw [Real.exp_zero, mul_one] at hexp_conv
    have ht_lin : t = (1 - θ) * ra + θ * ob := by
      dsimp only [θ]
      field_simp [hsub_pos.ne']
      ring
    rw [hcurve_Icc t ht, hcurve_ra, hcurve_ob]
    have hcomb :
        (1 - θ) * (-(nc / ob) * ra) +
          θ * (nc * (1 - Real.exp (-(ob - ra) / τ)) - (nc / ob) * ob) ≤
        nc * (1 - Real.exp (-(t - ra) / τ)) - (nc / ob) * t := by
      have h1 : nc * Real.exp (-(t - ra) / τ) ≤
          nc * ((1 - θ) + θ * Real.exp (-(ob - ra) / τ)) :=
        mul_le_mul_of_nonneg_left hexp_conv hnc.le
      have h2 : (nc / ob) * t = (1 - θ) * ((nc / ob) * ra) + θ * ((nc / ob) * ob) := by
        conv_lhs => rw [ht_lin]
        ring
      linarith
    have hmin_le :
        min (-(nc / ob) * ra) (nc * (1 - Real.exp (-(ob - ra) / τ)) - (nc / ob) * ob) ≤
        (1 - θ) * (-(nc / ob) * ra) +
          θ * (nc * (1 - Real.exp (-(ob - ra) / τ)) - (nc / ob) * ob) := by
      rcases le_total (-(nc / ob) * ra)
        (nc * (1 - Real.exp (-(ob - ra) / τ)) - (nc / ob) * ob) with hle | hle
      · rw [min_eq_left hle]
        nlinarith
      · rw [min_eq_right hle]
        nlinarith
    exact hmin_le.trans hcomb
  have hnadir := (meanPerformanceNadir_eq_neg_sInf_Icc hra hraob
    (constOutageRate_nonneg hnc.le hob.le) (expRestoreRate_nonneg hnc.le hτ)
    (integrableOn_constOutageRate_Ioi nc ob) (integrableOn_expRestoreRate_Ioi nc hra hτ)
    (fun s hs ↦ by simp [not_le.mpr hs]) (fun s hs ↦ by simp [not_le.mpr hs])).1
  have hsInf_eq : sInf (meanPerformanceCurve (constOutageRate nc ob)
      (expRestoreRate nc ra τ) '' Icc ra ob) =
      min (meanPerformanceCurve (constOutageRate nc ob) (expRestoreRate nc ra τ) ra)
        (meanPerformanceCurve (constOutageRate nc ob) (expRestoreRate nc ra τ) ob) := by
    refine le_antisymm ?_ ?_
    · refine le_min ?_ ?_
      · exact csInf_le ⟨min (meanPerformanceCurve (constOutageRate nc ob)
            (expRestoreRate nc ra τ) ra)
          (meanPerformanceCurve (constOutageRate nc ob) (expRestoreRate nc ra τ) ob),
          by rintro y ⟨t, ht, rfl⟩; exact hconcave_min t ht⟩ ⟨ra, ⟨le_rfl, hraob.le⟩, rfl⟩
      · exact csInf_le ⟨min (meanPerformanceCurve (constOutageRate nc ob)
            (expRestoreRate nc ra τ) ra)
          (meanPerformanceCurve (constOutageRate nc ob) (expRestoreRate nc ra τ) ob),
          by rintro y ⟨t, ht, rfl⟩; exact hconcave_min t ht⟩ ⟨ob, ⟨hraob.le, le_rfl⟩, rfl⟩
    · refine le_csInf ⟨meanPerformanceCurve (constOutageRate nc ob)
        (expRestoreRate nc ra τ) ra, ⟨ra, ⟨le_rfl, hraob.le⟩, rfl⟩⟩ ?_
      rintro y ⟨t, ht, rfl⟩; exact hconcave_min t ht
  have hform1 : meanPerformanceNadir (constOutageRate nc ob) (expRestoreRate nc ra τ) =
      -min (-(nc / ob) * ra) (nc * (1 - Real.exp (-(ob - ra) / τ)) - (nc / ob) * ob) := by
    rw [hnadir, hsInf_eq, hcurve_ra, hcurve_ob]
  have hob_cancel : (nc / ob) * ob = nc := div_mul_cancel₀ _ hob.ne'
  have hform2 : -min (-(nc / ob) * ra) (nc * (1 - Real.exp (-(ob - ra) / τ)) - (nc / ob) * ob) =
      nc * max (ra / ob) (Real.exp (-(ob - ra) / τ)) := by
    rw [hob_cancel]
    have h1 : -(nc / ob) * ra = -(nc * (ra / ob)) := by ring
    have h2 : nc * (1 - Real.exp (-(ob - ra) / τ)) - nc = -(nc * Real.exp (-(ob - ra) / τ)) := by
      ring
    rw [h1, h2]
    rcases le_total (ra / ob) (Real.exp (-(ob - ra) / τ)) with hle | hle
    · have hmul : nc * (ra / ob) ≤ nc * Real.exp (-(ob - ra) / τ) :=
        mul_le_mul_of_nonneg_left hle hnc.le
      rw [max_eq_right hle, min_eq_right (neg_le_neg hmul), neg_neg]
    · have hmul : nc * Real.exp (-(ob - ra) / τ) ≤ nc * (ra / ob) :=
        mul_le_mul_of_nonneg_left hle hnc.le
      rw [max_eq_left hle, min_eq_left (neg_le_neg hmul), neg_neg]
  exact ⟨hform1, hform1.trans hform2⟩

/-- Section III-C, line 263 and Section VI, line 354: at event duration
$r_a + \overline{D}_{95\%}^{\exp} = r_a + \tau \ln 20$, the exponential restore process reaches
95% of its total expected restores, $\overline{R}(r_a + \tau \ln 20) = \frac{19}{20} n_c$. -/
theorem expRestoreCumulative_duration95 (nc : ℝ) {ra τ : ℝ} (hra : 0 ≤ ra) (hτ : 0 < τ) :
    restoreCumulative (expRestoreRate nc ra τ) (ra + expRestoreDuration95 τ) =
      (19 / 20) * nc := by
  have hlog_pos : 0 < Real.log 20 := Real.log_pos (by norm_num)
  have hge : ra ≤ ra + expRestoreDuration95 τ := by
    simp only [expRestoreDuration95_apply]
    linarith [mul_pos hτ hlog_pos]
  rw [expRestoreCumulative_eq nc hra hτ, ite_eq_left_iff.mpr fun h ↦ absurd hge h]
  simp only [expRestoreDuration95_apply, add_sub_cancel_left]
  have hdiv : -(τ * Real.log 20) / τ = -Real.log 20 := by
    field_simp [hτ.ne']
  rw [hdiv, Real.exp_neg, Real.exp_log (by norm_num)]
  ring

end ExponentialModel

end Papers.arxiv_2303_07930
