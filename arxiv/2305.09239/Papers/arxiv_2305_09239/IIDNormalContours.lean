module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Åsmund Hausken Sande, "Convex Environmental
   Contours for Non-Stationary Processes", arXiv:2305.09239, https://arxiv.org/abs/2305.09239.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2305_09239.ContourValidity
public import Papers.arxiv_2305_09239.OrnsteinUhlenbeckContours
public import Papers.arxiv_2305_09239.OrnsteinUhlenbeckExample
public import Papers.arxiv_2305_09239.ProcessContours

import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Discrete I.I.D. Standard Normal Contour Realizations and Return-Period Comparison

Formalization of the discrete i.i.d. standard normal process $\overline{V}_t =
\overline{W}_{\lfloor t / \Delta t \rfloor}$ from Section 6 (`main.tex:892-898`) of Åsmund Hausken
Sande, *Convex Environmental Contours for Non-Stationary Processes* (`arXiv:2305.09239`), together
with explicit contour realizations in the exceedence, quantile, and return-period senses and the
time-indexing disproof on `iidStdNormal1DProcess` (`\label{sec:classiccontour}`,
`\label{sec:dyncontour}`, `main.tex:334, 372, 894`).

## Main declarations

* `isProperExceedenceContour_iidNormal`, `isValidExceedenceContour_iidNormal`:
  proper and valid exceedence contour realizations of radius `iidNormalContourRadius dt tr` at
  level `dt / tr`.
* `isValidQuantileContour_iidNormal`, `isProperQuantileContour_iidNormal`:
  valid and proper quantile contour realizations at horizon `n * dt` and survival level
  `(1 - dt / tr) ^ (n + 1)`.
* `lintegral_firstHittingTime_upperHalfSpace_iidNormal`, `exceedenceThreshold_iidNormal`,
  `returnPeriodThreshold_iidNormal`, `returnPeriodThreshold_iidNormal_eq_exceedenceThreshold`,
  `isProperReturnPeriodContour_iidNormal`, `isValidReturnPeriodContour_iidNormal`:
  exact 0-indexed return-period threshold $C_T(u) = C_e(u) = \Phi^{-1}(1 - \Delta t / t_r)$ at
  target `ENNReal.ofReal (tr - dt)` and proper/valid return-period contours.
* `lintegral_hittingAfter_dt_upperHalfSpace_iidNormal`, `le_iInf_hittingAfter_dt_iidNormal`,
  `returnPeriod_iidNormal_ge`: period-endpoint properness and contour-level lower bound at target
  `ENNReal.ofReal tr`.
* `not_isValidReturnPeriodContour_iidStdNormal1DProcess`: concrete disproof showing that on
  `iidStdNormal1DMeasure` (`dt = 1`, `tr = 4`), `Metric.closedBall 0 (iidNormalContourRadius 1 4)`
  satisfies `IsValidExceedenceContour` at `1 / 4` yet has `returnPeriod = 3 < 4` under 0-indexed
  `firstHittingTime`, refuting literal `t_r = Δt / p_e` without the `Δt` shift.

## Source correspondence

* Section 2–3 & Section 6 (`main.tex:334, 372, 892-898`):
  `isProperExceedenceContour_iidNormal`, `isValidExceedenceContour_iidNormal`,
  `isValidQuantileContour_iidNormal`, `isProperQuantileContour_iidNormal`,
  `lintegral_firstHittingTime_upperHalfSpace_iidNormal`, `exceedenceThreshold_iidNormal`,
  `returnPeriodThreshold_iidNormal`, `returnPeriodThreshold_iidNormal_eq_exceedenceThreshold`,
  `isProperReturnPeriodContour_iidNormal`, `isValidReturnPeriodContour_iidNormal`,
  `lintegral_hittingAfter_dt_upperHalfSpace_iidNormal`, `le_iInf_hittingAfter_dt_iidNormal`,
  `returnPeriod_iidNormal_ge`, `not_isValidReturnPeriodContour_iidStdNormal1DProcess`.

## Formalization notes

* Time-indexing convention (`main.tex:334, 372, 894`): under 0-indexed `firstHittingTime`
  (`MeasureTheory.hittingAfter V F 0`), the i.i.d. normal contour of radius
  `iidNormalContourRadius dt tr` has return period `tr - dt`
  (`isProperReturnPeriodContour_iidNormal`, `returnPeriodThreshold_iidNormal`) rather than `tr`
  (`not_isValidReturnPeriodContour_iidStdNormal1DProcess`), whereas evaluating failure at period
  endpoints $t \ge \Delta t$ (`MeasureTheory.hittingAfter V F dt`) gives return period `tr`
  (`lintegral_hittingAfter_dt_upperHalfSpace_iidNormal`, `le_iInf_hittingAfter_dt_iidNormal`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2305_09239

private lemma hasLaw_inner_vec_fin_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P)
    {u : EuclideanSpace ℝ (Fin 1)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    HasLaw (fun ω ↦ ⟪u, (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![X ω]⟫_ℝ) (gaussianReal 0 1) P := by
  have heq : (fun ω ↦ ⟪u, (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![X ω]⟫_ℝ) =
      fun ω ↦ u 0 * X ω := by
    funext ω
    rw [PiLp.inner_apply, Fin.sum_univ_one]
    simp [RCLike.inner_apply, mul_comm]
  rw [heq]
  exact hX.gaussianReal_const_mul_of_abs_eq_one (abs_apply_zero_of_mem_sphere_fin_one hu)

private lemma probReal_mem_upperHalfSpace_vec_fin_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P)
    {u : EuclideanSpace ℝ (Fin 1)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)
    (R : ℝ) :
    P.real {ω | (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![X ω] ∈ upperHalfSpace u R} = gaussianQ R := by
  have hlaw := hasLaw_inner_vec_fin_one hX hu
  let Y : Ω → ℝ := fun ω ↦ ⟪u, (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![X ω]⟫_ℝ
  have hpre :
      {ω | (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![X ω] ∈ upperHalfSpace u R} =
        {ω | R ≤ Y ω} := by
    ext ω
    simp [Y, mem_upperHalfSpace]
  rw [hpre, hlaw.measureReal_eq (measurableSet_Ici : MeasurableSet {x : ℝ | R ≤ x}),
    measureReal_def]
  have hnull : (gaussianReal 0 1) {R} = 0 := by
    let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    exact measure_singleton R
  have hIci : Ici R = ({R} : Set ℝ) ∪ Ioi R := by
    ext x
    simp [le_iff_eq_or_lt]
  have hmeas_eq : (gaussianReal 0 1) (Ici R) = (gaussianReal 0 1) (Ioi R) := by
    rw [hIci, measure_union (by simp) measurableSet_Ioi, hnull, zero_add]
  change ((gaussianReal 0 1) (Ici R)).toReal = gaussianQ R
  rw [hmeas_eq, ← measureReal_def, gaussianQ_eq_measureReal_Ioi]

private lemma probReal_gt_inner_vec_fin_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P)
    {u : EuclideanSpace ℝ (Fin 1)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)
    (R : ℝ) :
    P.real {ω | R < ⟪u, (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![X ω]⟫_ℝ} = gaussianQ R := by
  have hlaw := hasLaw_inner_vec_fin_one hX hu
  rw [hlaw.measureReal_eq (measurableSet_Ioi : MeasurableSet {x : ℝ | R < x}),
    gaussianQ_eq_measureReal_Ioi]
  rfl

private lemma measurable_liftRealVec :
    Measurable (fun x : ℝ ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![x]) := by
  change Measurable (fun x : ℝ ↦ WithLp.toLp 2 (![x] : Fin 1 → ℝ))
  exact (WithLp.measurable_toLp 2 (Fin 1 → ℝ)).comp
    (measurable_pi_iff.mpr fun i ↦ by fin_cases i; exact measurable_id)

/-- Proper exceedence contour realization for a standard normal random variable in `ℝ¹`
(`main.tex:894-898`): for `0 < dt` and `2 * dt < tr`, the closed interval
`[-iidNormalContourRadius dt tr, iidNormalContourRadius dt tr]` is a proper exceedence contour at
level `dt / tr`. -/
theorem isProperExceedenceContour_iidNormal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {dt tr : ℝ} (hdt : 0 < dt) (htr : 2 * dt < tr)
    {W₀ : Ω → ℝ} (hW₀ : HasLaw W₀ (gaussianReal 0 1) P) :
    IsProperExceedenceContour P (fun ω ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![W₀ ω])
      (dt / tr) (Metric.closedBall 0 (iidNormalContourRadius dt tr)) := by
  have hR_pos : 0 < iidNormalContourRadius dt tr := iidNormalContourRadius_pos hdt htr
  rw [isProperExceedenceContour_def]
  refine ⟨isCompact_closedBall 0 _, convex_closedBall 0 _, fun u hu ↦ ?_⟩
  rw [dirSupport_closedBall_zero hR_pos.le hu,
    probReal_mem_upperHalfSpace_vec_fin_one hW₀ hu (iidNormalContourRadius dt tr),
    gaussianQ_iidNormalContourRadius hdt htr]

/-- Valid exceedence contour realization for a standard normal random variable in `ℝ¹`
(`main.tex:894-898`). -/
theorem isValidExceedenceContour_iidNormal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {dt tr : ℝ} (hdt : 0 < dt) (htr : 2 * dt < tr)
    {W₀ : Ω → ℝ} (hW₀ : HasLaw W₀ (gaussianReal 0 1) P) :
    IsValidExceedenceContour P (fun ω ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![W₀ ω])
      (dt / tr) (Metric.closedBall 0 (iidNormalContourRadius dt tr)) := by
  let _ : IsProbabilityMeasure P := hW₀.isProbabilityMeasure
  have hR_pos : 0 < iidNormalContourRadius dt tr := iidNormalContourRadius_pos hdt htr
  have hint : (interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1))
      (iidNormalContourRadius dt tr))).Nonempty :=
    ⟨0, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hR_pos)⟩
  exact (isProperExceedenceContour_iidNormal P hdt htr hW₀).isValid hint

private noncomputable def liftRealVecSeq {Ω : Type*} (W : ℕ → Ω → ℝ) :
    ℕ → Ω → EuclideanSpace ℝ (Fin 1) :=
  fun k ω ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![W k ω]

private lemma measurable_liftRealVecSeq {Ω : Type*} [MeasurableSpace Ω] {W : ℕ → Ω → ℝ}
    (hW_meas : ∀ k : ℕ, Measurable (W k)) (k : ℕ) :
    Measurable (liftRealVecSeq W k) :=
  measurable_liftRealVec.comp (hW_meas k)

private lemma iIndepFun_liftRealVecSeq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℕ → Ω → ℝ} (hW_indep : iIndepFun W P) :
    iIndepFun (liftRealVecSeq W) P :=
  hW_indep.comp (fun _ ↦ fun x : ℝ ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![x])
    fun _ ↦ measurable_liftRealVec

private lemma identDistrib_liftRealVecSeq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℕ → Ω → ℝ} (hW_meas : ∀ k : ℕ, Measurable (W k))
    (hW_law : ∀ k : ℕ, HasLaw (W k) (gaussianReal 0 1) P) (k : ℕ) :
    IdentDistrib (liftRealVecSeq W k) (liftRealVecSeq W 0) P P :=
  let h0k : IdentDistrib (W k) (W 0) P P :=
    ⟨(hW_meas k).aemeasurable, (hW_meas 0).aemeasurable,
      (hW_law k).map_eq.trans (hW_law 0).map_eq.symm⟩
  h0k.comp measurable_liftRealVec

/-- Valid quantile contour realization for the discrete i.i.d. standard normal piecewise-constant
process at horizon `n * dt` and survival probability `(1 - dt / tr) ^ (n + 1)`. -/
theorem isValidQuantileContour_iidNormal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {dt : ℝ≥0} {tr : ℝ} (hdt : 0 < dt) (htr : 2 * (dt : ℝ) < tr)
    {W : ℕ → Ω → ℝ} (hW_meas : ∀ k : ℕ, Measurable (W k))
    (hW_indep : iIndepFun W P) (hW_law : ∀ k : ℕ, HasLaw (W k) (gaussianReal 0 1) P)
    (n : ℕ) :
    IsValidQuantileContour P
      (piecewiseConstProcess (fun k ω ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![W k ω]) dt)
      ((n : ℝ≥0) * dt) ((1 - (dt : ℝ) / tr) ^ (n + 1))
      (Metric.closedBall 0 (iidNormalContourRadius dt tr)) := by
  let _ : IsProbabilityMeasure P := (hW_law 0).isProbabilityMeasure
  have hdt_pos : (0 : ℝ) < (dt : ℝ) := NNReal.coe_pos.mpr hdt
  have hR_pos : 0 < iidNormalContourRadius dt tr := iidNormalContourRadius_pos hdt_pos htr
  have hint : (interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1))
      (iidNormalContourRadius dt tr))).Nonempty :=
    ⟨0, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hR_pos)⟩
  have hpe_le : (dt : ℝ) / tr ≤ 1 := by
    have htr_pos : 0 < tr := by linarith
    exact (div_le_one htr_pos).mpr (by linarith)
  exact (isValidExceedenceContour_iff_isValidQuantileContour_piecewiseConstProcess P hdt
    (measurable_liftRealVecSeq hW_meas) (iIndepFun_liftRealVecSeq hW_indep)
    (identDistrib_liftRealVecSeq hW_meas hW_law) hint hpe_le n).mp
    (isValidExceedenceContour_iidNormal P hdt_pos htr (hW_law 0))

/-- Proper quantile contour realization for the discrete i.i.d. standard normal piecewise-constant
process at horizon `n * dt` and survival probability `(1 - dt / tr) ^ (n + 1)`. -/
theorem isProperQuantileContour_iidNormal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {dt : ℝ≥0} {tr : ℝ} (hdt : 0 < dt) (htr : 2 * (dt : ℝ) < tr)
    {W : ℕ → Ω → ℝ} (hW_meas : ∀ k : ℕ, Measurable (W k))
    (hW_indep : iIndepFun W P) (hW_law : ∀ k : ℕ, HasLaw (W k) (gaussianReal 0 1) P)
    (n : ℕ) :
    IsProperQuantileContour P
      (piecewiseConstProcess (fun k ω ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![W k ω]) dt)
      ((n : ℝ≥0) * dt) ((1 - (dt : ℝ) / tr) ^ (n + 1))
      (Metric.closedBall 0 (iidNormalContourRadius dt tr)) := by
  let _ : IsProbabilityMeasure P := (hW_law 0).isProbabilityMeasure
  have hdt_pos : (0 : ℝ) < (dt : ℝ) := NNReal.coe_pos.mpr hdt
  have hR_pos : 0 < iidNormalContourRadius dt tr := iidNormalContourRadius_pos hdt_pos htr
  rw [isProperQuantileContour_def]
  refine ⟨isCompact_closedBall 0 _, convex_closedBall 0 _, fun u hu ↦ ?_⟩
  have hFu : MeasurableSet (upperHalfSpace u
      (dirSupport (Metric.closedBall 0 (iidNormalContourRadius dt tr)) u)) :=
    (isClosed_upperHalfSpace _ _).measurableSet
  change P.real {ω | (((n : ℝ≥0) * dt : ℝ≥0) : ℝ≥0∞) <
      firstHittingTime (piecewiseConstProcess (liftRealVecSeq W) dt)
        (upperHalfSpace u (dirSupport (Metric.closedBall 0 (iidNormalContourRadius dt tr)) u))
        ω} =
    (1 - (dt : ℝ) / tr) ^ (n + 1)
  rw [ENNReal.coe_mul, measureReal_nat_mul_lt_firstHittingTime_piecewiseConstProcess
    P hdt hFu (measurable_liftRealVecSeq hW_meas) (iIndepFun_liftRealVecSeq hW_indep)
    (identDistrib_liftRealVecSeq hW_meas hW_law) n,
    dirSupport_closedBall_zero hR_pos.le hu]
  dsimp only [liftRealVecSeq]
  rw [probReal_mem_upperHalfSpace_vec_fin_one (hW_law 0) hu (iidNormalContourRadius dt tr),
    gaussianQ_iidNormalContourRadius hdt_pos htr]

/-- Exact 0-indexed expected hitting time of `upperHalfSpace u b` for the discrete i.i.d.
standard normal piecewise-constant process: `dt * (1 - gaussianQ b) / gaussianQ b`. -/
theorem lintegral_firstHittingTime_upperHalfSpace_iidNormal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {dt : ℝ≥0} (hdt : 0 < dt)
    {W : ℕ → Ω → ℝ} (hW_meas : ∀ k : ℕ, Measurable (W k))
    (hW_indep : iIndepFun W P) (hW_law : ∀ k : ℕ, HasLaw (W k) (gaussianReal 0 1) P)
    {u : EuclideanSpace ℝ (Fin 1)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)
    (b : ℝ) :
    (∫⁻ ω, firstHittingTime
        (piecewiseConstProcess (fun k ω ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![W k ω]) dt)
        (upperHalfSpace u b) ω ∂P) =
      ENNReal.ofReal ((dt : ℝ) * (1 - gaussianQ b) / gaussianQ b) := by
  let _ : IsProbabilityMeasure P := (hW_law 0).isProbabilityMeasure
  have hFu : MeasurableSet (upperHalfSpace u b) := (isClosed_upperHalfSpace u b).measurableSet
  have hprob : P.real {ω | liftRealVecSeq W 0 ω ∈ upperHalfSpace u b} = gaussianQ b :=
    probReal_mem_upperHalfSpace_vec_fin_one (hW_law 0) hu b
  have hpos : 0 < P.real {ω | liftRealVecSeq W 0 ω ∈ upperHalfSpace u b} := by
    rw [hprob]; exact gaussianQ_pos b
  change (∫⁻ ω, firstHittingTime (piecewiseConstProcess (liftRealVecSeq W) dt)
      (upperHalfSpace u b) ω ∂P) = _
  rw [lintegral_firstHittingTime_piecewiseConstProcess P hdt hFu
    (measurable_liftRealVecSeq hW_meas) (iIndepFun_liftRealVecSeq hW_indep)
    (identDistrib_liftRealVecSeq hW_meas hW_law) hpos, hprob]

/-- Exact evaluation of `exceedenceThreshold` at level `dt / tr` for a standard normal random
variable in `ℝ¹` (`main.tex:894-898`). -/
theorem exceedenceThreshold_iidNormal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {dt tr : ℝ} (hdt : 0 < dt) (htr : 2 * dt < tr)
    {W₀ : Ω → ℝ} (hW₀ : HasLaw W₀ (gaussianReal 0 1) P)
    {u : EuclideanSpace ℝ (Fin 1)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    exceedenceThreshold P (fun ω ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![W₀ ω]) (dt / tr) u =
      iidNormalContourRadius dt tr := by
  rw [exceedenceThreshold_def]
  have hset : {c : ℝ | P.real {ω | c < ⟪u, (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![W₀ ω]⟫_ℝ} =
      dt / tr} = {iidNormalContourRadius dt tr} := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff,
      probReal_gt_inner_vec_fin_one hW₀ hu c, ← gaussianQ_iidNormalContourRadius hdt htr]
    exact ⟨fun h ↦ strictAnti_gaussianQ.injective h, fun h ↦ by rw [h]⟩
  rw [hset, csInf_singleton]

/-- Exact evaluation of `returnPeriodThreshold` at shifted 0-indexed target `tr - dt` for the
discrete i.i.d. standard normal process (`main.tex:894-898`). -/
theorem returnPeriodThreshold_iidNormal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {dt : ℝ≥0} {tr : ℝ} (hdt : 0 < dt) (htr : 2 * (dt : ℝ) < tr)
    {W : ℕ → Ω → ℝ} (hW_meas : ∀ k : ℕ, Measurable (W k))
    (hW_indep : iIndepFun W P) (hW_law : ∀ k : ℕ, HasLaw (W k) (gaussianReal 0 1) P)
    {u : EuclideanSpace ℝ (Fin 1)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    returnPeriodThreshold P
        (piecewiseConstProcess (fun k ω ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![W k ω]) dt)
        (ENNReal.ofReal (tr - (dt : ℝ))) u =
      iidNormalContourRadius dt tr := by
  have hdt_pos : (0 : ℝ) < (dt : ℝ) := NNReal.coe_pos.mpr hdt
  have htr_pos : 0 < tr := by linarith
  have hsub_pos : 0 < tr - (dt : ℝ) := by linarith
  rw [returnPeriodThreshold_def]
  have hset : {b : ℝ | (∫⁻ ω, firstHittingTime
      (piecewiseConstProcess (fun k ω ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![W k ω]) dt)
      (upperHalfSpace u b) ω ∂P) = ENNReal.ofReal (tr - (dt : ℝ))} =
      {iidNormalContourRadius dt tr} := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    rw [lintegral_firstHittingTime_upperHalfSpace_iidNormal P hdt hW_meas hW_indep hW_law hu b]
    have hqb_pos : 0 < gaussianQ b := gaussianQ_pos b
    have hqb_lt : gaussianQ b < 1 := gaussianQ_lt_one b
    have hlhs_pos : 0 < (dt : ℝ) * (1 - gaussianQ b) / gaussianQ b :=
      div_pos (mul_pos hdt_pos (sub_pos.mpr hqb_lt)) hqb_pos
    rw [ENNReal.ofReal_eq_ofReal_iff hlhs_pos.le hsub_pos.le]
    constructor
    · intro heq
      have hqb_eq : gaussianQ b = (dt : ℝ) / tr := by
        have h1 : (dt : ℝ) * (1 - gaussianQ b) = (tr - (dt : ℝ)) * gaussianQ b :=
          (div_eq_iff hqb_pos.ne').mp heq
        have h2 : (dt : ℝ) = tr * gaussianQ b := by linarith
        exact (eq_div_iff htr_pos.ne').mpr (by linarith)
      exact strictAnti_gaussianQ.injective
        (hqb_eq.trans (gaussianQ_iidNormalContourRadius hdt_pos htr).symm)
    · rintro rfl
      rw [gaussianQ_iidNormalContourRadius hdt_pos htr]
      field_simp [hdt_pos.ne', htr_pos.ne']
  rw [hset, csInf_singleton]

/-- Threshold equivalence $C_T(\overline{V}, t_r - \Delta t)(u) = C_e(W_0, \Delta t / t_r)(u)$
for the discrete i.i.d. standard normal process (`main.tex:894`). -/
theorem returnPeriodThreshold_iidNormal_eq_exceedenceThreshold {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {dt : ℝ≥0} {tr : ℝ} (hdt : 0 < dt) (htr : 2 * (dt : ℝ) < tr)
    {W : ℕ → Ω → ℝ} (hW_meas : ∀ k : ℕ, Measurable (W k))
    (hW_indep : iIndepFun W P) (hW_law : ∀ k : ℕ, HasLaw (W k) (gaussianReal 0 1) P)
    {u : EuclideanSpace ℝ (Fin 1)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    returnPeriodThreshold P
        (piecewiseConstProcess (fun k ω ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![W k ω]) dt)
        (ENNReal.ofReal (tr - (dt : ℝ))) u =
      exceedenceThreshold P (fun ω ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![W 0 ω])
        ((dt : ℝ) / tr) u :=
  (returnPeriodThreshold_iidNormal P hdt htr hW_meas hW_indep hW_law hu).trans
    (exceedenceThreshold_iidNormal P (NNReal.coe_pos.mpr hdt) htr (hW_law 0) hu).symm

/-- Proper 0-indexed return-period contour realization for the discrete i.i.d. standard normal
process at shifted target `ENNReal.ofReal (tr - dt)` (`main.tex:894`). -/
theorem isProperReturnPeriodContour_iidNormal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {dt : ℝ≥0} {tr : ℝ} (hdt : 0 < dt) (htr : 2 * (dt : ℝ) < tr)
    {W : ℕ → Ω → ℝ} (hW_meas : ∀ k : ℕ, Measurable (W k))
    (hW_indep : iIndepFun W P) (hW_law : ∀ k : ℕ, HasLaw (W k) (gaussianReal 0 1) P) :
    IsProperReturnPeriodContour P
      (piecewiseConstProcess (fun k ω ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![W k ω]) dt)
      (ENNReal.ofReal (tr - (dt : ℝ)))
      (Metric.closedBall 0 (iidNormalContourRadius dt tr)) := by
  have hdt_pos : (0 : ℝ) < (dt : ℝ) := NNReal.coe_pos.mpr hdt
  have htr_pos : 0 < tr := by linarith
  have hR_pos : 0 < iidNormalContourRadius dt tr := iidNormalContourRadius_pos hdt_pos htr
  rw [isProperReturnPeriodContour_def]
  refine ⟨isCompact_closedBall 0 _, convex_closedBall 0 _, fun u hu ↦ ?_⟩
  rw [dirSupport_closedBall_zero hR_pos.le hu,
    lintegral_firstHittingTime_upperHalfSpace_iidNormal P hdt hW_meas hW_indep hW_law hu,
    gaussianQ_iidNormalContourRadius hdt_pos htr]
  congr 1
  field_simp [hdt_pos.ne', htr_pos.ne']

/-- Valid 0-indexed return-period contour realization for the discrete i.i.d. standard normal
process at shifted target `ENNReal.ofReal (tr - dt)` (`main.tex:894`). -/
theorem isValidReturnPeriodContour_iidNormal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {dt : ℝ≥0} {tr : ℝ} (hdt : 0 < dt) (htr : 2 * (dt : ℝ) < tr)
    {W : ℕ → Ω → ℝ} (hW_meas : ∀ k : ℕ, Measurable (W k))
    (hW_indep : iIndepFun W P) (hW_law : ∀ k : ℕ, HasLaw (W k) (gaussianReal 0 1) P) :
    IsValidReturnPeriodContour P
      (piecewiseConstProcess (fun k ω ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![W k ω]) dt)
      (ENNReal.ofReal (tr - (dt : ℝ)))
      (Metric.closedBall 0 (iidNormalContourRadius dt tr)) := by
  let _ : IsProbabilityMeasure P := (hW_law 0).isProbabilityMeasure
  have hR_pos : 0 < iidNormalContourRadius dt tr :=
    iidNormalContourRadius_pos (NNReal.coe_pos.mpr hdt) htr
  have hint : (interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1))
      (iidNormalContourRadius dt tr))).Nonempty :=
    ⟨0, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hR_pos)⟩
  exact (isProperReturnPeriodContour_iidNormal P hdt htr hW_meas hW_indep hW_law).isValid hint

/-- Period-endpoint properness (`MeasureTheory.hittingAfter ... dt`) for `iidNormalContourRadius` at
target return period `ENNReal.ofReal tr` (`main.tex:894-898`). -/
theorem lintegral_hittingAfter_dt_upperHalfSpace_iidNormal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {dt : ℝ≥0} {tr : ℝ} (hdt : 0 < dt) (htr : 2 * (dt : ℝ) < tr)
    {W : ℕ → Ω → ℝ} (hW_meas : ∀ k : ℕ, Measurable (W k))
    (hW_indep : iIndepFun W P) (hW_law : ∀ k : ℕ, HasLaw (W k) (gaussianReal 0 1) P)
    {u : EuclideanSpace ℝ (Fin 1)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    (∫⁻ ω, MeasureTheory.hittingAfter
        (piecewiseConstProcess (fun k ω ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![W k ω]) dt)
        (upperHalfSpace u (dirSupport (Metric.closedBall 0 (iidNormalContourRadius dt tr)) u))
        dt ω ∂P) =
      ENNReal.ofReal tr := by
  let _ : IsProbabilityMeasure P := (hW_law 0).isProbabilityMeasure
  have hdt_pos : (0 : ℝ) < (dt : ℝ) := NNReal.coe_pos.mpr hdt
  have htr_pos : 0 < tr := by linarith
  have hR_pos : 0 < iidNormalContourRadius dt tr := iidNormalContourRadius_pos hdt_pos htr
  rw [dirSupport_closedBall_zero hR_pos.le hu]
  let F := upperHalfSpace u (iidNormalContourRadius dt tr)
  have hFu : MeasurableSet F := (isClosed_upperHalfSpace u _).measurableSet
  have hprob : P.real {ω | liftRealVecSeq W 0 ω ∈ F} = (dt : ℝ) / tr := by
    dsimp only [F, liftRealVecSeq]
    rw [probReal_mem_upperHalfSpace_vec_fin_one (hW_law 0) hu,
      gaussianQ_iidNormalContourRadius hdt_pos htr]
  have hp_pos : 0 < P.real {ω | liftRealVecSeq W 0 ω ∈ F} :=
    hprob ▸ div_pos hdt_pos htr_pos
  change (∫⁻ ω, MeasureTheory.hittingAfter (piecewiseConstProcess (liftRealVecSeq W) dt)
      F dt ω ∂P) = ENNReal.ofReal tr
  rw [lintegral_hittingAfter_piecewiseConstProcess_dt P hdt hFu (measurable_liftRealVecSeq hW_meas)
    (iIndepFun_liftRealVecSeq hW_indep) (identDistrib_liftRealVecSeq hW_meas hW_law) hp_pos, hprob]
  congr 1
  field_simp [hdt_pos.ne', htr_pos.ne']

/-- Full failure-class period-endpoint return-period validity at target `ENNReal.ofReal tr` for
`Metric.closedBall 0 (iidNormalContourRadius dt tr)` (`main.tex:894-898`). -/
theorem le_iInf_hittingAfter_dt_iidNormal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {dt : ℝ≥0} {tr : ℝ} (hdt : 0 < dt) (htr : 2 * (dt : ℝ) < tr)
    {W : ℕ → Ω → ℝ} (hW_meas : ∀ k : ℕ, Measurable (W k))
    (hW_indep : iIndepFun W P) (hW_law : ∀ k : ℕ, HasLaw (W k) (gaussianReal 0 1) P) :
    ENNReal.ofReal tr ≤
      ⨅ F ∈ failureClass (Metric.closedBall 0 (iidNormalContourRadius dt tr)),
        ∫⁻ ω, MeasureTheory.hittingAfter
          (piecewiseConstProcess (fun k ω ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![W k ω]) dt)
          F dt ω ∂P := by
  let _ : IsProbabilityMeasure P := (hW_law 0).isProbabilityMeasure
  have hdt_pos : (0 : ℝ) < (dt : ℝ) := NNReal.coe_pos.mpr hdt
  have htr_pos : 0 < tr := by linarith
  have hR_pos : 0 < iidNormalContourRadius dt tr := iidNormalContourRadius_pos hdt_pos htr
  have hint : (interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1))
      (iidNormalContourRadius dt tr))).Nonempty :=
    ⟨0, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hR_pos)⟩
  have heq := (isValidExceedenceContour_iff_le_iInf_hittingAfter_dt P hdt
    (measurable_liftRealVecSeq hW_meas) (iIndepFun_liftRealVecSeq hW_indep)
    (identDistrib_liftRealVecSeq hW_meas hW_law) hint (div_pos hdt_pos htr_pos)).mp
    (isValidExceedenceContour_iidNormal P hdt_pos htr (hW_law 0))
  have hdiv : (dt : ℝ) / ((dt : ℝ) / tr) = tr := by
    field_simp [hdt_pos.ne', htr_pos.ne']
  calc ENNReal.ofReal tr
      = ENNReal.ofReal ((dt : ℝ) / ((dt : ℝ) / tr)) := by rw [hdiv]
    _ ≤ _ := heq.2.2

private lemma measureReal_le_exceedenceProb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin 1)}
    {B F : Set (EuclideanSpace ℝ (Fin 1))} (hF : F ∈ failureClass B) :
    P.real {ω | X ω ∈ F} ≤ exceedenceProb P X B := by
  have hbdd : BddAbove (range fun F' ↦ ⨆ (_ : F' ∈ failureClass B), P.real {ω | X ω ∈ F'}) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨F', rfl⟩
    by_cases hF' : F' ∈ failureClass B
    · simp only [hF', ciSup_pos]
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := P))
    · simp [hF']
  have hpos : P.real {ω | X ω ∈ F} = ⨆ (_ : F ∈ failureClass B), P.real {ω | X ω ∈ F} :=
    (ciSup_pos (f := fun _ : F ∈ failureClass B ↦ P.real {ω | X ω ∈ F}) hF).symm
  rw [exceedenceProb_def, hpos]
  exact le_ciSup hbdd F

/-- Period-endpoint return-period lower bound `tr ≤ E[τ_F]` for every measurable failure set
`F ∈ failureClass (closedBall 0 (iidNormalContourRadius dt tr))` under the discrete i.i.d.
standard normal model (`main.tex:894-898`). -/
theorem returnPeriod_iidNormal_ge {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {dt : ℝ≥0} {tr : ℝ} (hdt : 0 < dt) (htr : 2 * (dt : ℝ) < tr)
    {W : ℕ → Ω → ℝ} (hW_meas : ∀ k : ℕ, Measurable (W k))
    (hW_indep : iIndepFun W P) (hW_law : ∀ k : ℕ, HasLaw (W k) (gaussianReal 0 1) P)
    {F : Set (EuclideanSpace ℝ (Fin 1))} (hF_meas : MeasurableSet F)
    (hF_mem : F ∈ failureClass (Metric.closedBall 0 (iidNormalContourRadius dt tr))) :
    ENNReal.ofReal tr ≤
      ∫⁻ ω, MeasureTheory.hittingAfter
        (piecewiseConstProcess (fun k ω ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![W k ω]) dt)
        F dt ω ∂P := by
  let _ : IsProbabilityMeasure P := (hW_law 0).isProbabilityMeasure
  have hdt_pos : (0 : ℝ) < (dt : ℝ) := NNReal.coe_pos.mpr hdt
  have htr_pos : 0 < tr := by linarith
  have hvalid := isValidExceedenceContour_iidNormal P hdt_pos htr (hW_law 0)
  rw [isValidExceedenceContour_def] at hvalid
  have hp_le : P.real {ω | liftRealVecSeq W 0 ω ∈ F} ≤ (dt : ℝ) / tr :=
    (measureReal_le_exceedenceProb hF_mem).trans hvalid.2.2
  have hge := returnPeriod_piecewiseConstProcess_ge_of_exceedenceProb_le P hdt hF_meas
    (measurable_liftRealVecSeq hW_meas) (iIndepFun_liftRealVecSeq hW_indep)
    (identDistrib_liftRealVecSeq hW_meas hW_law) (div_pos hdt_pos htr_pos) hp_le
  have hdiv : (dt : ℝ) / ((dt : ℝ) / tr) = tr := by
    field_simp [hdt_pos.ne', htr_pos.ne']
  rwa [hdiv] at hge

/-- Concrete counterexample on `iidStdNormal1DMeasure` / `iidStdNormal1DProcess` (`dt = 1`,
`tr = 4`, `p_e = 1 / 4`, `main.tex:334, 372, 894`):
`Metric.closedBall 0 (iidNormalContourRadius 1 4)` satisfies `IsValidExceedenceContour` at `1 / 4`,
yet its 0-indexed `returnPeriod` equals `3 < 4`, so `IsValidReturnPeriodContour` fails at
`t_r = 4`. -/
theorem not_isValidReturnPeriodContour_iidStdNormal1DProcess :
    IsValidExceedenceContour iidStdNormal1DMeasure (iidStdNormal1DStep 0) (1 / 4)
        (Metric.closedBall 0 (iidNormalContourRadius 1 4)) ∧
      returnPeriod iidStdNormal1DMeasure iidStdNormal1DProcess
        (Metric.closedBall 0 (iidNormalContourRadius 1 4)) = 3 ∧
      ¬ IsValidReturnPeriodContour iidStdNormal1DMeasure iidStdNormal1DProcess 4
        (Metric.closedBall 0 (iidNormalContourRadius 1 4)) := by
  let W : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
  have hW_meas : ∀ k : ℕ, Measurable (W k) := measurable_pi_apply
  have hW_indep : iIndepFun W iidStdNormal1DMeasure := by
    rw [iidStdNormal1DMeasure_def]
    exact ProbabilityTheory.iIndepFun_infinitePi fun _ : ℕ ↦ measurable_id
  have hW_law : ∀ k : ℕ, HasLaw (W k) (gaussianReal 0 1) iidStdNormal1DMeasure := fun k ↦
    ⟨(hW_meas k).aemeasurable, by rw [iidStdNormal1DMeasure_def, Measure.infinitePi_map_eval]⟩
  have hstep_eq : iidStdNormal1DStep = fun k ω ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![W k ω] := by
    ext k ω i; fin_cases i; simp [iidStdNormal1DStep_def, W]
  have hproc_eq : iidStdNormal1DProcess =
      piecewiseConstProcess (fun k ω ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![W k ω]) 1 := by
    rw [iidStdNormal1DProcess_def, hstep_eq]
  have hdt : (0 : ℝ≥0) < 1 := zero_lt_one
  have htr : (2 : ℝ) * ((1 : ℝ≥0) : ℝ) < 4 := by norm_num
  have hR_pos : 0 < iidNormalContourRadius 1 4 :=
    iidNormalContourRadius_pos zero_lt_one (by norm_num)
  have hex : IsValidExceedenceContour iidStdNormal1DMeasure (iidStdNormal1DStep 0) (1 / 4)
      (Metric.closedBall 0 (iidNormalContourRadius 1 4)) := by
    have hv := isValidExceedenceContour_iidNormal iidStdNormal1DMeasure
      zero_lt_one (by norm_num : (2 : ℝ) * 1 < 4) (hW_law 0)
    have hstep0 : iidStdNormal1DStep 0 =
        fun ω ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![W 0 ω] := congrFun hstep_eq 0
    rwa [← hstep0] at hv
  have h3 : ENNReal.ofReal ((4 : ℝ) - ((1 : ℝ≥0) : ℝ)) = 3 := by
    rw [NNReal.coe_one, show (4 : ℝ) - 1 = 3 by norm_num, ENNReal.ofReal_ofNat]
  have hret_ge : (3 : ℝ≥0∞) ≤ returnPeriod iidStdNormal1DMeasure iidStdNormal1DProcess
      (Metric.closedBall 0 (iidNormalContourRadius 1 4)) := by
    have hv := isValidReturnPeriodContour_iidNormal iidStdNormal1DMeasure hdt htr
      hW_meas hW_indep hW_law
    rw [isValidReturnPeriodContour_def, ← hproc_eq, h3] at hv
    exact hv.2.2
  have hret_le : returnPeriod iidStdNormal1DMeasure iidStdNormal1DProcess
      (Metric.closedBall 0 (iidNormalContourRadius 1 4)) ≤ 3 := by
    let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    have he0 : e0 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single, norm_one]
    have hmem :
        upperHalfSpace e0 (dirSupport (Metric.closedBall 0 (iidNormalContourRadius 1 4)) e0) ∈
          failureClass (Metric.closedBall 0 (iidNormalContourRadius 1 4)) :=
      upperHalfSpace_dirSupport_mem_failureClass Metric.isClosed_closedBall
        ⟨0, Metric.mem_closedBall_self hR_pos.le⟩ Metric.isBounded_closedBall he0
    have hp := isProperReturnPeriodContour_iidNormal iidStdNormal1DMeasure hdt htr
      hW_meas hW_indep hW_law
    rw [isProperReturnPeriodContour_def] at hp
    have hp_e0 := hp.2.2 e0 he0
    rw [NNReal.coe_one] at hp_e0
    calc returnPeriod iidStdNormal1DMeasure iidStdNormal1DProcess
          (Metric.closedBall 0 (iidNormalContourRadius 1 4))
        ≤ ∫⁻ ω, firstHittingTime iidStdNormal1DProcess
            (upperHalfSpace e0 (dirSupport (Metric.closedBall 0 (iidNormalContourRadius 1 4)) e0))
            ω ∂iidStdNormal1DMeasure := by
          rw [returnPeriod_def]; exact iInf₂_le _ hmem
      _ = 3 := by rw [hproc_eq, hp_e0, show (4 : ℝ) - 1 = 3 by norm_num, ENNReal.ofReal_ofNat]
  have hret_eq : returnPeriod iidStdNormal1DMeasure iidStdNormal1DProcess
      (Metric.closedBall 0 (iidNormalContourRadius 1 4)) = 3 := le_antisymm hret_le hret_ge
  refine ⟨hex, hret_eq, ?_⟩
  rw [isValidReturnPeriodContour_def, hret_eq]
  rintro ⟨_, _, hle4⟩
  exact not_le_of_gt (by norm_num : (3 : ℝ≥0∞) < 4) hle4

end Papers.arxiv_2305_09239

end
