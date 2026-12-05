module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjiv Kumar Bariwal, Gourav Arora, Rajesh
   Kumar, "Semi-analytical Solutions for Breakage and Aggregation-breakage Equations via
   Daftardar-Jafari Method", arXiv:2303.17265, https://arxiv.org/abs/2303.17265. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_17265/README.md.
-/

public import PaperLib.Analysis.Distribution.OneDimDistribution

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Breakage and Aggregation-Breakage Operators, Kernels, Moments, and Solution Concepts

Core analytical, measure-theoretic, and distributional definitions and foundational lemmas for pure
breakage and binary nonlinear aggregation-breakage population balance equations and the general
Daftardar–Jafari operator decomposition from Bariwal, Arora, and Kumar (`arXiv:2303.17265v1`).

## Main declarations

* `Papers.arxiv_2303_17265.IsAdmissibleBreakage`,
  `Papers.arxiv_2303_17265.binaryBreakageKernel`,
  `Papers.arxiv_2303_17265.isAdmissibleBreakage_binaryBreakageKernel`,
  `Papers.arxiv_2303_17265.powerLawBreakageKernel`,
  `Papers.arxiv_2303_17265.isAdmissibleBreakage_powerLawBreakageKernel`: admissible breakage
  kernels and `0..v` / `Icc 0 v` equivalences, instantiated on binary and power-law kernels.
* `Papers.arxiv_2303_17265.IsSymmetricKernel`,
  `Papers.arxiv_2303_17265.constAggregationKernel`,
  `Papers.arxiv_2303_17265.isSymmetricKernel_constAggregationKernel`: symmetric coagulation
  kernels.
* `Papers.arxiv_2303_17265.breakageOp`, `Papers.arxiv_2303_17265.aggregationOp`,
  `Papers.arxiv_2303_17265.densityMoment`, `Papers.arxiv_2303_17265.measureMoment`,
  `Papers.arxiv_2303_17265.densityMoment_eq_measureMoment_withDensity`: operators and moments.
* `Papers.arxiv_2303_17265.IsBreakageSol`,
  `Papers.arxiv_2303_17265.IsAggregationBreakageSol`: classical PDE solutions on
  `[0, ∞) × (0, ∞)` for pure breakage and coupled aggregation-breakage.
* `Papers.arxiv_2303_17265.IsWeakMeasureBreakageSol`,
  `Papers.arxiv_2303_17265.diracDensityMeasure`,
  `Papers.arxiv_2303_17265.diracDeltaMeasureDistribution`,
  `Papers.arxiv_2303_17265.integral_diracDensityMeasure_eq_diracDeltaMeasureDistribution`,
  `Papers.arxiv_2303_17265.heavisideStep`,
  `Papers.arxiv_2303_17265.toDistributionLM_heavisideReal_apply`: measure-valued weak solutions
  and Dirac/Heaviside distributional bridges.
* `Papers.arxiv_2303_17265.integral_mul_breakageOp_eq_zero`,
  `Papers.arxiv_2303_17265.IsBreakageSol.densityMoment_one_eq`,
  `Papers.arxiv_2303_17265.IsAdmissibleBreakage.measureMoment_one_eq_of_hasDerivAt`: volume
  conservation.
* `Papers.arxiv_2303_17265.integrableOn_pow_mul_exp_neg_mul_Ioi_of_nonneg`,
  `Papers.arxiv_2303_17265.integral_Ioi_pow_mul_exp_neg_mul`,
  `Papers.arxiv_2303_17265.integral_Ioo_pow_mul_sub_pow`: tail exponential and Beta power
  integrals.
* `Papers.arxiv_2303_17265.IsDJMFunctionalSol`,
  `Papers.arxiv_2303_17265.djmSeries_decomposition`,
  `Papers.arxiv_2303_17265.djmContraction_convergence`: Section 2 general Banach-space DJM
  functional-equation decomposition and contraction convergence.

## Source correspondence

* `semi.tex` (`arXiv:2303.17265v1`):
  * `\label{maineq1}`, `\label{in1}`: `Papers.arxiv_2303_17265.breakageOp`,
    `Papers.arxiv_2303_17265.IsBreakageSol`, `Papers.arxiv_2303_17265.IsWeakMeasureBreakageSol`.
  * `\label{breakagecon1}`, `\label{breakagecon2}`:
    `Papers.arxiv_2303_17265.IsAdmissibleBreakage`,
    `Papers.arxiv_2303_17265.isAdmissibleBreakage_binaryBreakageKernel`,
    `Papers.arxiv_2303_17265.isAdmissibleBreakage_powerLawBreakageKernel`.
  * `\label{maineq2}`, `\label{in2}`: `Papers.arxiv_2303_17265.IsSymmetricKernel`,
    `Papers.arxiv_2303_17265.constAggregationKernel`,
    `Papers.arxiv_2303_17265.aggregationOp`, `Papers.arxiv_2303_17265.IsAggregationBreakageSol`.
  * `\label{moment}`, `\label{massconserve}`: `Papers.arxiv_2303_17265.densityMoment`,
    `Papers.arxiv_2303_17265.measureMoment`,
    `Papers.arxiv_2303_17265.integral_mul_breakageOp_eq_zero`,
    `Papers.arxiv_2303_17265.IsBreakageSol.densityMoment_one_eq`,
    `Papers.arxiv_2303_17265.IsAdmissibleBreakage.measureMoment_one_eq_of_hasDerivAt`.
  * `\label{eq1}`,
    `\label{eq6}`: `Papers.arxiv_2303_17265.IsDJMFunctionalSol`,
    `Papers.arxiv_2303_17265.djmSeries_decomposition`,
    `Papers.arxiv_2303_17265.djmContraction_convergence`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_17265

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Interval Topology

/-! ### 1. Breakage and aggregation kernels -/

section Kernels

/-- A breakage kernel `B(u, v)` with fragment-multiplicity function `γ(v)` is admissible if it
vanishes for daughter volumes `u > v`, is nonnegative on `0 ≤ u ≤ v` for `v > 0`, has integrable
zeroth moment `γ(v) ≥ 1` on `(0, v)`, and conserves particle volume `∫_{0}^{v} u B(u, v) du = v`. -/
def IsAdmissibleBreakage (B : ℝ → ℝ → ℝ) (γ : ℝ → ℝ) : Prop :=
  (∀ v u : ℝ, v < u → B u v = 0) ∧ (∀ u v : ℝ, 0 < v → 0 ≤ u → u ≤ v → 0 ≤ B u v) ∧
  (∀ v : ℝ, 0 < v → IntegrableOn (fun u ↦ B u v) (Set.Ioo 0 v)) ∧
  (∀ v : ℝ, 0 < v → (∫ u in Set.Ioo 0 v, B u v) = γ v) ∧ (∀ v : ℝ, 0 < v → 1 ≤ γ v) ∧
  (∀ v : ℝ, 0 < v → IntegrableOn (fun u ↦ u * B u v) (Set.Ioo 0 v)) ∧
  (∀ v : ℝ, 0 < v → (∫ u in Set.Ioo 0 v, u * B u v) = v)

@[simp, grind =]
theorem isAdmissibleBreakage_iff {B : ℝ → ℝ → ℝ} {γ : ℝ → ℝ} :
    IsAdmissibleBreakage B γ ↔
      (∀ v u : ℝ, v < u → B u v = 0) ∧ (∀ u v : ℝ, 0 < v → 0 ≤ u → u ≤ v → 0 ≤ B u v) ∧
      (∀ v : ℝ, 0 < v → IntegrableOn (fun u ↦ B u v) (Set.Ioo 0 v)) ∧
      (∀ v : ℝ, 0 < v → (∫ u in Set.Ioo 0 v, B u v) = γ v) ∧ (∀ v : ℝ, 0 < v → 1 ≤ γ v) ∧
      (∀ v : ℝ, 0 < v → IntegrableOn (fun u ↦ u * B u v) (Set.Ioo 0 v)) ∧
      (∀ v : ℝ, 0 < v → (∫ u in Set.Ioo 0 v, u * B u v) = v) := Iff.rfl

/-- Daughter fragments cannot exceed parent volume: `B u v = 0` for `v < u`. -/
theorem IsAdmissibleBreakage.eq_zero_of_lt {B : ℝ → ℝ → ℝ} {γ : ℝ → ℝ}
    (h : IsAdmissibleBreakage B γ) {v u : ℝ} (hvu : v < u) : B u v = 0 := h.1 v u hvu

/-- Nonnegativity of an admissible breakage kernel on `0 ≤ u ≤ v` for `0 < v`. -/
theorem IsAdmissibleBreakage.nonneg {B : ℝ → ℝ → ℝ} {γ : ℝ → ℝ}
    (h : IsAdmissibleBreakage B γ) {u v : ℝ} (hv : 0 < v) (hu : 0 ≤ u) (huv : u ≤ v) :
    0 ≤ B u v := h.2.1 u v hv hu huv

/-- Integrability of `u ↦ B u v` on `(0, v)` for `0 < v`. -/
theorem IsAdmissibleBreakage.integrableOn {B : ℝ → ℝ → ℝ} {γ : ℝ → ℝ}
    (h : IsAdmissibleBreakage B γ) {v : ℝ} (hv : 0 < v) :
    IntegrableOn (fun u ↦ B u v) (Set.Ioo 0 v) := h.2.2.1 v hv

/-- Fragment-number integral `∫ u in Ioo 0 v, B u v = γ v` for `0 < v`. -/
theorem IsAdmissibleBreakage.integral_Ioo_eq {B : ℝ → ℝ → ℝ} {γ : ℝ → ℝ}
    (h : IsAdmissibleBreakage B γ) {v : ℝ} (hv : 0 < v) :
    (∫ u in Set.Ioo 0 v, B u v) = γ v := h.2.2.2.1 v hv

/-- Total fragment count satisfies `1 ≤ γ v` for `0 < v`. -/
theorem IsAdmissibleBreakage.one_le {B : ℝ → ℝ → ℝ} {γ : ℝ → ℝ}
    (h : IsAdmissibleBreakage B γ) {v : ℝ} (hv : 0 < v) : 1 ≤ γ v := h.2.2.2.2.1 v hv

/-- Integrability of `u ↦ u * B u v` on `(0, v)` for `0 < v`. -/
theorem IsAdmissibleBreakage.integrableOn_mul {B : ℝ → ℝ → ℝ} {γ : ℝ → ℝ}
    (h : IsAdmissibleBreakage B γ) {v : ℝ} (hv : 0 < v) :
    IntegrableOn (fun u ↦ u * B u v) (Set.Ioo 0 v) := h.2.2.2.2.2.1 v hv

/-- Volume conservation `∫ u in Ioo 0 v, u * B u v = v` for `0 < v`. -/
theorem IsAdmissibleBreakage.integral_Ioo_mul_eq {B : ℝ → ℝ → ℝ} {γ : ℝ → ℝ}
    (h : IsAdmissibleBreakage B γ) {v : ℝ} (hv : 0 < v) :
    (∫ u in Set.Ioo 0 v, u * B u v) = v := h.2.2.2.2.2.2 v hv

/-- Integrability of `u ↦ B u v` on `[0, v]` for `0 < v`. -/
theorem IsAdmissibleBreakage.integrableOn_Icc {B : ℝ → ℝ → ℝ} {γ : ℝ → ℝ}
    (h : IsAdmissibleBreakage B γ) {v : ℝ} (hv : 0 < v) :
    IntegrableOn (fun u ↦ B u v) (Set.Icc 0 v) := by
  rw [integrableOn_Icc_iff_integrableOn_Ioo]; exact h.integrableOn hv

/-- Interval integrability of `u ↦ B u v` on `0..v` for `0 < v`. -/
theorem IsAdmissibleBreakage.intervalIntegrable {B : ℝ → ℝ → ℝ} {γ : ℝ → ℝ}
    (h : IsAdmissibleBreakage B γ) {v : ℝ} (hv : 0 < v) :
    IntervalIntegrable (fun u ↦ B u v) volume 0 v :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hv.le).mpr (h.integrableOn hv)

/-- Closed-interval fragment-number identity `∫ u in Icc 0 v, B u v = γ v` for `0 < v`. -/
theorem IsAdmissibleBreakage.integral_Icc_eq {B : ℝ → ℝ → ℝ} {γ : ℝ → ℝ}
    (h : IsAdmissibleBreakage B γ) {v : ℝ} (hv : 0 < v) :
    (∫ u in Set.Icc 0 v, B u v) = γ v := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioo, h.integral_Ioo_eq hv]

/-- Interval-integral fragment-number identity `∫ u in 0..v, B u v = γ v` for `0 < v`. -/
theorem IsAdmissibleBreakage.intervalIntegral_eq {B : ℝ → ℝ → ℝ} {γ : ℝ → ℝ}
    (h : IsAdmissibleBreakage B γ) {v : ℝ} (hv : 0 < v) :
    (∫ u in (0 : ℝ)..v, B u v) = γ v := by
  rw [intervalIntegral.integral_of_le hv.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    h.integral_Ioo_eq hv]

/-- Integrability of `u ↦ u * B u v` on `[0, v]` for `0 < v`. -/
theorem IsAdmissibleBreakage.integrableOn_Icc_mul {B : ℝ → ℝ → ℝ} {γ : ℝ → ℝ}
    (h : IsAdmissibleBreakage B γ) {v : ℝ} (hv : 0 < v) :
    IntegrableOn (fun u ↦ u * B u v) (Set.Icc 0 v) := by
  rw [integrableOn_Icc_iff_integrableOn_Ioo]; exact h.integrableOn_mul hv

/-- Interval integrability of `u ↦ u * B u v` on `0..v` for `0 < v`. -/
theorem IsAdmissibleBreakage.intervalIntegrable_mul {B : ℝ → ℝ → ℝ} {γ : ℝ → ℝ}
    (h : IsAdmissibleBreakage B γ) {v : ℝ} (hv : 0 < v) :
    IntervalIntegrable (fun u ↦ u * B u v) volume 0 v :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hv.le).mpr (h.integrableOn_mul hv)

/-- Closed-interval volume conservation `∫ u in Icc 0 v, u * B u v = v` for `0 < v`. -/
theorem IsAdmissibleBreakage.integral_Icc_mul_eq {B : ℝ → ℝ → ℝ} {γ : ℝ → ℝ}
    (h : IsAdmissibleBreakage B γ) {v : ℝ} (hv : 0 < v) :
    (∫ u in Set.Icc 0 v, u * B u v) = v := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioo, h.integral_Ioo_mul_eq hv]

/-- Interval-integral volume conservation `∫ u in 0..v, u * B u v = v` for `0 < v`. -/
theorem IsAdmissibleBreakage.intervalIntegral_mul_eq {B : ℝ → ℝ → ℝ} {γ : ℝ → ℝ}
    (h : IsAdmissibleBreakage B γ) {v : ℝ} (hv : 0 < v) :
    (∫ u in (0 : ℝ)..v, u * B u v) = v := by
  rw [intervalIntegral.integral_of_le hv.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    h.integral_Ioo_mul_eq hv]

/-- Equivalence of `IsAdmissibleBreakage` with interval-integral conditions on `0..v`. -/
theorem isAdmissibleBreakage_iff_intervalIntegral {B : ℝ → ℝ → ℝ} {γ : ℝ → ℝ} :
    IsAdmissibleBreakage B γ ↔
      (∀ v u : ℝ, v < u → B u v = 0) ∧ (∀ u v : ℝ, 0 < v → 0 ≤ u → u ≤ v → 0 ≤ B u v) ∧
      (∀ v : ℝ, 0 < v → IntervalIntegrable (fun u ↦ B u v) volume 0 v) ∧
      (∀ v : ℝ, 0 < v → (∫ u in (0 : ℝ)..v, B u v) = γ v) ∧ (∀ v : ℝ, 0 < v → 1 ≤ γ v) ∧
      (∀ v : ℝ, 0 < v → IntervalIntegrable (fun u ↦ u * B u v) volume 0 v) ∧
      (∀ v : ℝ, 0 < v → (∫ u in (0 : ℝ)..v, u * B u v) = v) := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, fun _ hv ↦ h.intervalIntegrable hv,
    fun _ hv ↦ h.intervalIntegral_eq hv, h.2.2.2.2.1,
    fun _ hv ↦ h.intervalIntegrable_mul hv, fun _ hv ↦ h.intervalIntegral_mul_eq hv⟩, ?_⟩
  rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
  refine ⟨h1, h2, fun v hv ↦ (intervalIntegrable_iff_integrableOn_Ioo_of_le hv.le).mp (h3 v hv),
    fun v hv ↦ ?_, h5,
    fun v hv ↦ (intervalIntegrable_iff_integrableOn_Ioo_of_le hv.le).mp (h6 v hv), fun v hv ↦ ?_⟩
  · rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hv.le]
    exact h4 v hv
  · rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hv.le]
    exact h7 v hv

/-- Equivalence of `IsAdmissibleBreakage` with closed-interval conditions on `Set.Icc 0 v`. -/
theorem isAdmissibleBreakage_iff_Icc {B : ℝ → ℝ → ℝ} {γ : ℝ → ℝ} :
    IsAdmissibleBreakage B γ ↔
      (∀ v u : ℝ, v < u → B u v = 0) ∧ (∀ u v : ℝ, 0 < v → 0 ≤ u → u ≤ v → 0 ≤ B u v) ∧
      (∀ v : ℝ, 0 < v → IntegrableOn (fun u ↦ B u v) (Set.Icc 0 v)) ∧
      (∀ v : ℝ, 0 < v → (∫ u in Set.Icc 0 v, B u v) = γ v) ∧ (∀ v : ℝ, 0 < v → 1 ≤ γ v) ∧
      (∀ v : ℝ, 0 < v → IntegrableOn (fun u ↦ u * B u v) (Set.Icc 0 v)) ∧
      (∀ v : ℝ, 0 < v → (∫ u in Set.Icc 0 v, u * B u v) = v) := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, fun _ hv ↦ h.integrableOn_Icc hv,
    fun _ hv ↦ h.integral_Icc_eq hv, h.2.2.2.2.1,
    fun _ hv ↦ h.integrableOn_Icc_mul hv, fun _ hv ↦ h.integral_Icc_mul_eq hv⟩, ?_⟩
  rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
  refine ⟨h1, h2, fun v hv ↦ ?_, fun v hv ↦ ?_, h5, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · have h' := h3 v hv; rwa [integrableOn_Icc_iff_integrableOn_Ioo] at h'
  · rw [← MeasureTheory.integral_Icc_eq_integral_Ioo]; exact h4 v hv
  · have h' := h6 v hv; rwa [integrableOn_Icc_iff_integrableOn_Ioo] at h'
  · rw [← MeasureTheory.integral_Icc_eq_integral_Ioo]; exact h7 v hv

/-- Uniform binary breakage kernel `B(u, v) = 2 / v` for `u ≤ v` and `0` for `v < u`. -/
def binaryBreakageKernel (u v : ℝ) : ℝ := if u ≤ v then 2 / v else 0

/-- Definitional unfolding of `Papers.arxiv_2303_17265.binaryBreakageKernel`. -/
theorem binaryBreakageKernel_def :
    binaryBreakageKernel = fun u v ↦ if u ≤ v then 2 / v else 0 := rfl

@[simp, grind =]
theorem binaryBreakageKernel_apply (u v : ℝ) :
    binaryBreakageKernel u v = if u ≤ v then 2 / v else 0 := rfl

/-- Evaluation of `binaryBreakageKernel` when `u ≤ v`. -/
theorem binaryBreakageKernel_of_le {u v : ℝ} (huv : u ≤ v) :
    binaryBreakageKernel u v = 2 / v := by simp [huv]

/-- Evaluation of `binaryBreakageKernel` when `v < u`. -/
theorem binaryBreakageKernel_of_lt {u v : ℝ} (hvu : v < u) :
    binaryBreakageKernel u v = 0 := by simp [not_le.mpr hvu]

/-- Measurability of `Function.uncurry binaryBreakageKernel` on `ℝ × ℝ`. -/
theorem measurable_uncurry_binaryBreakageKernel :
    Measurable (Function.uncurry binaryBreakageKernel) := by
  change Measurable fun p : ℝ × ℝ ↦ if p.1 ≤ p.2 then 2 / p.2 else 0
  exact Measurable.ite (isClosed_le continuous_fst continuous_snd).measurableSet
    (measurable_const.div measurable_snd) measurable_const

/-- The uniform binary breakage kernel `B(u, v) = 2 / v` (on `u ≤ v`) is admissible with constant
fragment multiplicity `γ(v) = 2`. -/
theorem isAdmissibleBreakage_binaryBreakageKernel :
    IsAdmissibleBreakage binaryBreakageKernel (fun _ ↦ 2) := by
  refine ⟨fun v u hvu ↦ binaryBreakageKernel_of_lt hvu,
    fun u v hv _ huv ↦ by rw [binaryBreakageKernel_of_le huv]; positivity,
    fun v hv ↦ ?_, fun v hv ↦ ?_, fun _ _ ↦ by norm_num, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · exact ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (2 / v : ℝ))
      (Set.Icc 0 v)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun
      (fun u hu ↦ (binaryBreakageKernel_of_le hu.2.le).symm) measurableSet_Ioo
  · rw [setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ binaryBreakageKernel_of_le hu.2.le,
      setIntegral_const, Real.volume_real_Ioo_of_le hv.le, smul_eq_mul]
    have hv0 : v ≠ 0 := hv.ne'; field_simp; ring
  · exact ((by fun_prop : ContinuousOn (fun u : ℝ ↦ u * (2 / v))
      (Set.Icc 0 v)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun
      (fun u hu ↦ by rw [binaryBreakageKernel_of_le hu.2.le]) measurableSet_Ioo
  · have hcongr : (∫ u in Set.Ioo 0 v, u * binaryBreakageKernel u v) =
        ∫ u in Set.Ioo 0 v, (2 / v) * u ^ 1 :=
      setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        rw [binaryBreakageKernel_of_le hu.2.le]; ring
    rw [hcongr, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hv.le, intervalIntegral.integral_const_mul, integral_pow]
    have hv0 : v ≠ 0 := hv.ne'; field_simp; ring

/-- Power-law breakage kernel `B(u, v) = ((α + 2) / v) * (u / v) ^ α` for `u ≤ v` and `0` for
`v < u`. -/
def powerLawBreakageKernel (α u v : ℝ) : ℝ :=
  if u ≤ v then (α + 2) / v * (u / v) ^ α else 0

/-- Definitional unfolding of `Papers.arxiv_2303_17265.powerLawBreakageKernel`. -/
theorem powerLawBreakageKernel_def (α : ℝ) :
    powerLawBreakageKernel α = fun u v ↦ if u ≤ v then (α + 2) / v * (u / v) ^ α else 0 := rfl

@[simp, grind =]
theorem powerLawBreakageKernel_apply (α u v : ℝ) :
    powerLawBreakageKernel α u v = if u ≤ v then (α + 2) / v * (u / v) ^ α else 0 := rfl

@[simp]
theorem powerLawBreakageKernel_zero : powerLawBreakageKernel 0 = binaryBreakageKernel := by
  ext u v; simp

/-- For `-1 < α`, the power-law breakage kernel `B(u, v) = ((α + 2) / v) * (u / v) ^ α` is
admissible with constant fragment multiplicity `γ(v) = (α + 2) / (α + 1)`. -/
theorem isAdmissibleBreakage_powerLawBreakageKernel {α : ℝ} (hα : -1 < α) :
    IsAdmissibleBreakage (powerLawBreakageKernel α) (fun _ ↦ (α + 2) / (α + 1)) := by
  have hα1 : 0 < α + 1 := by linarith
  have hα2 : 0 < α + 2 := by linarith
  have hrew : ∀ {u v : ℝ}, 0 < v → 0 < u → u ≤ v →
      powerLawBreakageKernel α u v = ((α + 2) / (v * v ^ α)) * u ^ α := fun hv hu huv ↦ by
    rw [powerLawBreakageKernel_apply, ite_eq_left huv, Real.div_rpow hu.le hv.le]; ring
  have hrew_mul : ∀ {u v : ℝ}, 0 < v → 0 < u → u ≤ v →
      u * powerLawBreakageKernel α u v = ((α + 2) / (v * v ^ α)) * u ^ (α + 1) := fun hv hu huv ↦ by
    rw [hrew hv hu huv, Real.rpow_add_one hu.ne' α]; ring
  refine ⟨fun v u hvu ↦ by simp [not_le.mpr hvu],
    fun u v hv hu huv ↦ by
      rw [powerLawBreakageKernel_apply, ite_eq_left huv]
      exact mul_nonneg (div_nonneg hα2.le hv.le) (Real.rpow_nonneg (div_nonneg hu hv.le) α),
    fun v hv ↦ ?_, fun v hv ↦ ?_, fun _ _ ↦ (one_le_div hα1).mpr (by linarith),
    fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hv.le).mp
      ((intervalIntegral.intervalIntegrable_rpow' hα).const_mul ((α + 2) / (v * v ^ α)))).congr_fun
      (fun u hu ↦ (hrew hv hu.1 hu.2.le).symm) measurableSet_Ioo
  · rw [setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ hrew hv hu.1 hu.2.le,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hv.le,
      intervalIntegral.integral_const_mul, integral_rpow (Or.inl hα),
      Real.zero_rpow hα1.ne', sub_zero, Real.rpow_add_one hv.ne' α]
    have hv0 : v ≠ 0 := hv.ne'
    have hvα : v ^ α ≠ 0 := (Real.rpow_pos_of_pos hv α).ne'
    have hα1' : α + 1 ≠ 0 := hα1.ne'
    field_simp
  · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hv.le).mp
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α + 1)).const_mul
        ((α + 2) / (v * v ^ α)))).congr_fun
      (fun u hu ↦ (hrew_mul hv hu.1 hu.2.le).symm) measurableSet_Ioo
  · rw [setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ hrew_mul hv hu.1 hu.2.le,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hv.le,
      intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < α + 1))]
    have hvpow : v ^ (α + 2) = v ^ α * v * v := by
      rw [show α + 2 = (α + 1) + 1 by ring, Real.rpow_add_one hv.ne', Real.rpow_add_one hv.ne']
    rw [show α + 1 + 1 = α + 2 by ring, Real.zero_rpow hα2.ne', sub_zero, hvpow]
    have hv0 : v ≠ 0 := hv.ne'
    have hvα : v ^ α ≠ 0 := (Real.rpow_pos_of_pos hv α).ne'
    have hα2' : α + 2 ≠ 0 := hα2.ne'
    field_simp

/-- In the physical fragmentation range `-1 < α ≤ 0`, `(α + 2) / (α + 1) ≥ 2`. -/
theorem two_le_powerLawFragmentCount {α : ℝ} (hα : -1 < α) (hα0 : α ≤ 0) :
    2 ≤ (α + 2) / (α + 1) := (le_div_iff₀ (by linarith)).mpr (by linarith)

/-- An aggregation kernel `K(u, v)` is symmetric and nonnegative on `(0, ∞) × (0, ∞)`. -/
def IsSymmetricKernel (K : ℝ → ℝ → ℝ) : Prop :=
  (∀ u v : ℝ, K u v = K v u) ∧ (∀ u v : ℝ, 0 < u → 0 < v → 0 ≤ K u v)

@[simp, grind =]
theorem isSymmetricKernel_iff {K : ℝ → ℝ → ℝ} :
    IsSymmetricKernel K ↔
      (∀ u v : ℝ, K u v = K v u) ∧ (∀ u v : ℝ, 0 < u → 0 < v → 0 ≤ K u v) := Iff.rfl

/-- Symmetry `K u v = K v u` of an aggregation kernel. -/
theorem IsSymmetricKernel.symm {K : ℝ → ℝ → ℝ} (h : IsSymmetricKernel K) (u v : ℝ) :
    K u v = K v u := h.1 u v

/-- Nonnegativity `0 ≤ K u v` of an aggregation kernel on `(0, ∞) × (0, ∞)`. -/
theorem IsSymmetricKernel.nonneg {K : ℝ → ℝ → ℝ} (h : IsSymmetricKernel K) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) : 0 ≤ K u v := h.2 u v hu hv

/-- Constant binary aggregation kernel `K(u, v) = 1`. -/
def constAggregationKernel : ℝ → ℝ → ℝ := fun _ _ ↦ 1

/-- Definitional unfolding of `Papers.arxiv_2303_17265.constAggregationKernel`. -/
theorem constAggregationKernel_def : constAggregationKernel = fun _ _ ↦ 1 := rfl

@[simp, grind =]
theorem constAggregationKernel_apply (u v : ℝ) : constAggregationKernel u v = 1 := rfl

/-- The constant aggregation kernel `K(u, v) = 1` is symmetric and nonnegative. -/
theorem isSymmetricKernel_constAggregationKernel : IsSymmetricKernel constAggregationKernel :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ _ ↦ zero_le_one⟩

end Kernels

/-! ### 2. Integral operators, moments, and classical PDE solutions -/

section OperatorsAndSolutions

/-- Pure breakage integral operator `(∫ v in Ioi u, B u v * c t v * S v) - S u * c t u`. -/
def breakageOp (B : ℝ → ℝ → ℝ) (S : ℝ → ℝ) (c : ℝ → ℝ → ℝ) (t u : ℝ) : ℝ :=
  (∫ v in Set.Ioi u, B u v * c t v * S v) - S u * c t u

/-- Definitional unfolding of `Papers.arxiv_2303_17265.breakageOp`. -/
theorem breakageOp_def (B : ℝ → ℝ → ℝ) (S : ℝ → ℝ) (c : ℝ → ℝ → ℝ) :
    breakageOp B S c = fun t u ↦ (∫ v in Set.Ioi u, B u v * c t v * S v) - S u * c t u := rfl

@[simp, grind =]
theorem breakageOp_apply (B : ℝ → ℝ → ℝ) (S : ℝ → ℝ) (c : ℝ → ℝ → ℝ) (t u : ℝ) :
    breakageOp B S c t u = (∫ v in Set.Ioi u, B u v * c t v * S v) - S u * c t u := rfl

/-- Binary coagulation (Smoluchowski aggregation) operator on `(0, u)` and `(0, ∞)`. -/
def aggregationOp (K : ℝ → ℝ → ℝ) (c : ℝ → ℝ → ℝ) (t u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∫ v in Set.Ioo 0 u, K v (u - v) * c t v * c t (u - v)) -
    ∫ v in Set.Ioi 0, K u v * c t u * c t v

/-- Definitional unfolding of `Papers.arxiv_2303_17265.aggregationOp`. -/
theorem aggregationOp_def (K : ℝ → ℝ → ℝ) (c : ℝ → ℝ → ℝ) :
    aggregationOp K c =
      fun t u ↦ (1 / 2 : ℝ) * (∫ v in Set.Ioo 0 u, K v (u - v) * c t v * c t (u - v)) -
        ∫ v in Set.Ioi 0, K u v * c t u * c t v := rfl

@[simp, grind =]
theorem aggregationOp_apply (K : ℝ → ℝ → ℝ) (c : ℝ → ℝ → ℝ) (t u : ℝ) :
    aggregationOp K c t u =
      (1 / 2 : ℝ) * (∫ v in Set.Ioo 0 u, K v (u - v) * c t v * c t (u - v)) -
        ∫ v in Set.Ioi 0, K u v * c t u * c t v := rfl

theorem aggregationOp_zero_kernel (c : ℝ → ℝ → ℝ) (t u : ℝ) : aggregationOp 0 c t u = 0 := by simp

/-- The `j`-th moment `μ_j = ∫ u in Ioi 0, u ^ j * f u` of a particle number density `f`. -/
def densityMoment (j : ℕ) (f : ℝ → ℝ) : ℝ := ∫ u in Set.Ioi 0, u ^ j * f u

/-- Definitional unfolding of `Papers.arxiv_2303_17265.densityMoment`. -/
theorem densityMoment_def (j : ℕ) (f : ℝ → ℝ) :
    densityMoment j f = ∫ u in Set.Ioi 0, u ^ j * f u := rfl

@[simp, grind =]
theorem densityMoment_apply (j : ℕ) (f : ℝ → ℝ) :
    densityMoment j f = ∫ u in Set.Ioi 0, u ^ j * f u := rfl

/-- The `j`-th moment `∫ u in Ioi 0, u ^ j ∂μ` of a Borel particle-volume measure `μ`. -/
def measureMoment (j : ℕ) (μ : Measure ℝ) : ℝ := ∫ u in Set.Ioi 0, u ^ j ∂μ

/-- Definitional unfolding of `Papers.arxiv_2303_17265.measureMoment`. -/
theorem measureMoment_def (j : ℕ) (μ : Measure ℝ) :
    measureMoment j μ = ∫ u in Set.Ioi 0, u ^ j ∂μ := rfl

@[simp, grind =]
theorem measureMoment_apply (j : ℕ) (μ : Measure ℝ) :
    measureMoment j μ = ∫ u in Set.Ioi 0, u ^ j ∂μ := rfl

/-- For a measurable density `f` that is nonnegative on `(0, ∞)`, `densityMoment j f` coincides
with `measureMoment j` of `volume.withDensity (fun u ↦ ENNReal.ofReal (f u))`. -/
theorem densityMoment_eq_measureMoment_withDensity (j : ℕ) {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ u : ℝ, 0 < u → 0 ≤ f u) :
    densityMoment j f =
      measureMoment j (volume.withDensity (fun u ↦ ENNReal.ofReal (f u))) := by
  rw [densityMoment_def, measureMoment_def, restrict_withDensity measurableSet_Ioi,
    integral_withDensity_eq_integral_toReal_smul hf_meas.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  rw [ENNReal.toReal_ofReal (hf_nonneg u hu), smul_eq_mul, mul_comm]

/-- Classical pointwise solution on `[0, ∞) × (0, ∞)` to the pure breakage initial-value problem
`∂_t c(t, u) = breakageOp B S c t u`, `c(0, u) = c0(u)`. -/
def IsBreakageSol (B : ℝ → ℝ → ℝ) (S c0 : ℝ → ℝ) (c : ℝ → ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 0 ≤ t → ∀ u : ℝ, 0 < u → 0 ≤ c t u) ∧ (∀ u : ℝ, 0 < u → c 0 u = c0 u) ∧
  (∀ t : ℝ, 0 ≤ t → ∀ u : ℝ, 0 < u → IntegrableOn (fun v ↦ B u v * c t v * S v) (Set.Ioi u)) ∧
  (∀ t : ℝ, 0 ≤ t → ∀ u : ℝ, 0 < u → HasDerivAt (fun s ↦ c s u) (breakageOp B S c t u) t)

@[simp, grind =]
theorem isBreakageSol_iff {B : ℝ → ℝ → ℝ} {S c0 : ℝ → ℝ} {c : ℝ → ℝ → ℝ} :
    IsBreakageSol B S c0 c ↔
      (∀ t : ℝ, 0 ≤ t → ∀ u : ℝ, 0 < u → 0 ≤ c t u) ∧ (∀ u : ℝ, 0 < u → c 0 u = c0 u) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ u : ℝ, 0 < u → IntegrableOn (fun v ↦ B u v * c t v * S v) (Set.Ioi u)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ u : ℝ, 0 < u →
        HasDerivAt (fun s ↦ c s u) (breakageOp B S c t u) t) := Iff.rfl

/-- Nonnegativity of a classical breakage solution for `0 ≤ t` and `0 < u`. -/
theorem IsBreakageSol.nonneg {B : ℝ → ℝ → ℝ} {S c0 : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (h : IsBreakageSol B S c0 c) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 < u) : 0 ≤ c t u := h.1 t ht u hu

/-- Initial condition `c 0 u = c0 u` for `0 < u`. -/
theorem IsBreakageSol.init {B : ℝ → ℝ → ℝ} {S c0 : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (h : IsBreakageSol B S c0 c) {u : ℝ} (hu : 0 < u) : c 0 u = c0 u := h.2.1 u hu

/-- Tail integrability of the breakage birth integrand on `(u, ∞)`. -/
theorem IsBreakageSol.integrableOn {B : ℝ → ℝ → ℝ} {S c0 : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (h : IsBreakageSol B S c0 c) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 < u) :
    IntegrableOn (fun v ↦ B u v * c t v * S v) (Set.Ioi u) := h.2.2.1 t ht u hu

/-- Time derivative `∂_t c(t, u) = breakageOp B S c t u` for `0 ≤ t` and `0 < u`. -/
theorem IsBreakageSol.hasDerivAt {B : ℝ → ℝ → ℝ} {S c0 : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (h : IsBreakageSol B S c0 c) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 < u) :
    HasDerivAt (fun s ↦ c s u) (breakageOp B S c t u) t := h.2.2.2 t ht u hu

/-- Classical pointwise solution on `[0, ∞) × (0, ∞)` to the coupled binary nonlinear
aggregation-breakage equation `∂_t c(t, u) = aggregationOp K c t u + breakageOp B S c t u`. -/
def IsAggregationBreakageSol (K B : ℝ → ℝ → ℝ) (S c0 : ℝ → ℝ) (c : ℝ → ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 0 ≤ t → ∀ u : ℝ, 0 < u → 0 ≤ c t u) ∧ (∀ u : ℝ, 0 < u → c 0 u = c0 u) ∧
  (∀ t : ℝ, 0 ≤ t → ∀ u : ℝ, 0 < u →
    IntegrableOn (fun v ↦ K v (u - v) * c t v * c t (u - v)) (Set.Ioo 0 u)) ∧
  (∀ t : ℝ, 0 ≤ t → ∀ u : ℝ, 0 < u → IntegrableOn (fun v ↦ K u v * c t u * c t v) (Set.Ioi 0)) ∧
  (∀ t : ℝ, 0 ≤ t → ∀ u : ℝ, 0 < u → IntegrableOn (fun v ↦ B u v * S v * c t v) (Set.Ioi u)) ∧
  (∀ t : ℝ, 0 ≤ t → ∀ u : ℝ, 0 < u →
    HasDerivAt (fun s ↦ c s u) (aggregationOp K c t u + breakageOp B S c t u) t)

@[simp, grind =]
theorem isAggregationBreakageSol_iff {K B : ℝ → ℝ → ℝ} {S c0 : ℝ → ℝ} {c : ℝ → ℝ → ℝ} :
    IsAggregationBreakageSol K B S c0 c ↔
      (∀ t : ℝ, 0 ≤ t → ∀ u : ℝ, 0 < u → 0 ≤ c t u) ∧ (∀ u : ℝ, 0 < u → c 0 u = c0 u) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ u : ℝ, 0 < u →
        IntegrableOn (fun v ↦ K v (u - v) * c t v * c t (u - v)) (Set.Ioo 0 u)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ u : ℝ, 0 < u →
        IntegrableOn (fun v ↦ K u v * c t u * c t v) (Set.Ioi 0)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ u : ℝ, 0 < u →
        IntegrableOn (fun v ↦ B u v * S v * c t v) (Set.Ioi u)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ u : ℝ, 0 < u →
        HasDerivAt (fun s ↦ c s u) (aggregationOp K c t u + breakageOp B S c t u) t) := Iff.rfl

/-- Every pure breakage solution is an aggregation-breakage solution with zero aggregation
kernel. -/
theorem IsBreakageSol.toIsAggregationBreakageSol_zero {B : ℝ → ℝ → ℝ} {S c0 : ℝ → ℝ}
    {c : ℝ → ℝ → ℝ} (h : IsBreakageSol B S c0 c) :
    IsAggregationBreakageSol 0 B S c0 c :=
  ⟨h.1, h.2.1, fun _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp,
    fun _ ht _ hu ↦ (h.integrableOn ht hu).congr_fun (fun _ _ ↦ by ring) measurableSet_Ioi,
    fun _ ht _ hu ↦ by simpa using h.hasDerivAt ht hu⟩

end OperatorsAndSolutions

/-! ### 3. Weak measure-valued and distributional solutions; volume conservation -/

section WeakAndConservation

/-- Measure-valued weak solution on `[0, ∞)` to the pure breakage equation for Borel measures
supported on `(0, ∞)`. Time differentiation uses `HasDerivWithinAt` on `[0, ∞)` (agreeing with
`HasDerivAt` for every `t > 0` and capturing the right-derivative at `t = 0` for `μ 0 = δ_r`). -/
def IsWeakMeasureBreakageSol (B : ℝ → ℝ → ℝ) (S : ℝ → ℝ)
    (μ0 : Measure ℝ) (μ : ℝ → Measure ℝ) : Prop :=
  (∀ t : ℝ, 0 ≤ t → μ t (Set.Iic 0) = 0) ∧ μ 0 = μ0 ∧
  ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ), tsupport (φ : ℝ → ℝ) ⊆ Set.Ioi 0 → ∀ t : ℝ, 0 ≤ t →
    Integrable (fun u ↦ φ u) (μ t) ∧
    IntegrableOn (fun v ↦ S v * ((∫ u in Set.Ioo 0 v, φ u * B u v) - φ v)) (Set.Ioi 0) (μ t) ∧
    HasDerivWithinAt (fun s ↦ ∫ u, φ u ∂(μ s))
      (∫ v in Set.Ioi 0, S v * ((∫ u in Set.Ioo 0 v, φ u * B u v) - φ v) ∂(μ t)) (Set.Ici 0) t

@[simp, grind =]
theorem isWeakMeasureBreakageSol_iff {B : ℝ → ℝ → ℝ} {S : ℝ → ℝ}
    {μ0 : Measure ℝ} {μ : ℝ → Measure ℝ} :
    IsWeakMeasureBreakageSol B S μ0 μ ↔
      (∀ t : ℝ, 0 ≤ t → μ t (Set.Iic 0) = 0) ∧ μ 0 = μ0 ∧
      ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ), tsupport (φ : ℝ → ℝ) ⊆ Set.Ioi 0 → ∀ t : ℝ, 0 ≤ t →
        Integrable (fun u ↦ φ u) (μ t) ∧
        IntegrableOn (fun v ↦ S v * ((∫ u in Set.Ioo 0 v, φ u * B u v) - φ v)) (Set.Ioi 0) (μ t) ∧
        HasDerivWithinAt (fun s ↦ ∫ u, φ u ∂(μ s))
          (∫ v in Set.Ioi 0, S v * ((∫ u in Set.Ioo 0 v, φ u * B u v) - φ v) ∂(μ t))
          (Set.Ici 0) t := Iff.rfl

/-- At every strictly positive time `0 < t`, a weak measure breakage solution satisfies the
two-sided derivative `HasDerivAt` against every test function supported in `(0, ∞)`. -/
theorem IsWeakMeasureBreakageSol.hasDerivAt {B : ℝ → ℝ → ℝ} {S : ℝ → ℝ}
    {μ0 : Measure ℝ} {μ : ℝ → Measure ℝ} (h : IsWeakMeasureBreakageSol B S μ0 μ)
    {φ : 𝓓((⊤ : Opens ℝ), ℝ)} (hφ : tsupport (φ : ℝ → ℝ) ⊆ Set.Ioi 0) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ ∫ u, φ u ∂(μ s))
      (∫ v in Set.Ioi 0, S v * ((∫ u in Set.Ioo 0 v, φ u * B u v) - φ v) ∂(μ t)) t :=
  (h.2.2 φ hφ t ht.le).2.2.hasDerivAt (Ici_mem_nhds ht)

/-- Unit Heaviside step function `θ(x) = 1` for `0 ≤ x` and `0` for `x < 0`. -/
def heavisideStep (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0

/-- Definitional unfolding of `Papers.arxiv_2303_17265.heavisideStep`. -/
theorem heavisideStep_def : heavisideStep = fun x ↦ if 0 ≤ x then 1 else 0 := rfl

@[simp, grind =]
theorem heavisideStep_apply (x : ℝ) : heavisideStep x = if 0 ≤ x then 1 else 0 := rfl

/-- Pairing the embedded 1D tempered Heaviside distribution `heavisideReal` with a real test
function `φ` recovers the step-weighted Lebesgue integral `∫ u, φ u * heavisideStep u`. -/
theorem toDistributionLM_heavisideReal_apply (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    TemperedDistribution.toDistributionLM TemperedDistribution.heavisideReal φ =
      ((∫ u : ℝ, φ u * heavisideStep u : ℝ) : ℂ) := by
  rw [TemperedDistribution.toDistributionLM_apply, TemperedDistribution.heavisideReal_apply]
  have hreal : (∫ u in Set.Ioi (0 : ℝ), (TestFunction.toSchwartzCLM φ) u) =
      ((∫ u in Set.Ioi (0 : ℝ), φ u : ℝ) : ℂ) := integral_ofReal
  rw [hreal, ← MeasureTheory.integral_Ici_eq_integral_Ioi,
    ← MeasureTheory.integral_indicator measurableSet_Ici]
  congr 1
  exact MeasureTheory.integral_congr_ae (Eventually.of_forall fun u ↦ by
    by_cases hu : 0 ≤ u <;> simp [hu])

/-- Concrete Borel measure `a • δ_r + f(u) du` combining a weighted Dirac atom with density `f`. -/
def diracDensityMeasure (a r : ℝ) (f : ℝ → ℝ) : Measure ℝ :=
  ENNReal.ofReal a • Measure.dirac r + volume.withDensity (fun u ↦ ENNReal.ofReal (f u))

/-- Definitional unfolding of `Papers.arxiv_2303_17265.diracDensityMeasure`. -/
theorem diracDensityMeasure_def (a r : ℝ) (f : ℝ → ℝ) :
    diracDensityMeasure a r f =
      ENNReal.ofReal a • Measure.dirac r + volume.withDensity (fun u ↦ ENNReal.ofReal (f u)) := rfl

@[simp]
theorem diracDensityMeasure_one_zero (r : ℝ) : diracDensityMeasure 1 r 0 = Measure.dirac r := by
  simp [diracDensityMeasure_def]

/-- When `0 < r` and `f = 0` on `(-∞, 0]`, `diracDensityMeasure a r f (Set.Iic 0) = 0`. -/
theorem diracDensityMeasure_Iic_zero (a : ℝ) {r : ℝ} (hr : 0 < r) {f : ℝ → ℝ}
    (hf0 : ∀ u : ℝ, u ≤ 0 → f u = 0) :
    diracDensityMeasure a r f (Set.Iic 0) = 0 := by
  rw [diracDensityMeasure_def, add_apply, smul_apply, Measure.dirac_apply' r measurableSet_Iic,
    Set.indicator_of_notMem (not_le.mpr hr), smul_zero, zero_add,
    withDensity_apply _ measurableSet_Iic,
    setLIntegral_congr_fun measurableSet_Iic fun u hu ↦ by rw [hf0 u hu, ENNReal.ofReal_zero],
    lintegral_zero]

/-- Classical distribution `a • δ_r + f` in `𝓓'((⊤ : Opens ℝ), ℝ)`. -/
def diracDeltaMeasureDistribution (a r : ℝ) (f : ℝ → ℝ) : 𝓓'((⊤ : Opens ℝ), ℝ) :=
  a • Distribution.delta r + Distribution.ofFun (⊤ : Opens ℝ) f volume ⊤

/-- Definitional unfolding of `Papers.arxiv_2303_17265.diracDeltaMeasureDistribution`. -/
theorem diracDeltaMeasureDistribution_def (a r : ℝ) (f : ℝ → ℝ) :
    diracDeltaMeasureDistribution a r f =
      a • Distribution.delta r + Distribution.ofFun (⊤ : Opens ℝ) f volume ⊤ := rfl

/-- Evaluation of `diracDeltaMeasureDistribution a r f` when `f` is locally integrable. -/
theorem diracDeltaMeasureDistribution_apply (a r : ℝ) {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    diracDeltaMeasureDistribution a r f φ = a * φ r + ∫ u, φ u * f u := by
  rw [diracDeltaMeasureDistribution_def, add_apply, smul_apply, Distribution.delta_apply,
    smul_eq_mul, Distribution.ofFun_apply (hf.locallyIntegrableOn (⊤ : Opens ℝ))]
  simp [smul_eq_mul]

/-- Integrability of any test function `φ` against `diracDensityMeasure a r f`. -/
theorem integrable_diracDensityMeasure (a r : ℝ) {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_loc : LocallyIntegrable f volume) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    Integrable (fun u ↦ φ u) (diracDensityMeasure a r f) := by
  rw [diracDensityMeasure_def, integrable_add_measure]
  refine ⟨(integrable_dirac (a := r) eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top, ?_⟩
  rw [integrable_withDensity_iff hf_meas.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hprod : Integrable (fun u ↦ φ u • f u) volume :=
    hf_loc.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport
  have hmeas : AEStronglyMeasurable (fun u ↦ φ u * (ENNReal.ofReal (f u)).toReal) volume :=
    (φ.continuous.measurable.mul hf_meas.ennreal_ofReal.ennreal_toReal).aestronglyMeasurable
  refine hprod.norm.mono' hmeas (Eventually.of_forall fun u ↦ ?_)
  simp only [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  rcases le_total 0 (f u) with hfu | hfu
  · rw [ENNReal.toReal_ofReal hfu, abs_of_nonneg hfu]
  · rw [ENNReal.ofReal_of_nonpos hfu, ENNReal.toReal_zero, mul_zero]; positivity

/-- **Measure-distribution bridge**: for `0 ≤ a` and nonnegative measurable locally integrable `f`,
integrating `φ` against `diracDensityMeasure a r f` agrees with `diracDeltaMeasureDistribution`. -/
theorem integral_diracDensityMeasure_eq_diracDeltaMeasureDistribution {a : ℝ} (ha : 0 ≤ a)
    (r : ℝ) {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ u : ℝ, 0 ≤ f u)
    (hf_loc : LocallyIntegrable f volume) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (∫ u, φ u ∂(diracDensityMeasure a r f)) = diracDeltaMeasureDistribution a r f φ := by
  have hint := integrable_diracDensityMeasure a r hf_meas hf_loc φ
  rw [diracDensityMeasure_def, integrable_add_measure] at hint
  rw [diracDensityMeasure_def, integral_add_measure hint.1 hint.2, integral_smul_measure,
    integral_dirac, ENNReal.toReal_ofReal ha, smul_eq_mul,
    integral_withDensity_eq_integral_toReal_smul hf_meas.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    diracDeltaMeasureDistribution_apply a r hf_loc φ]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hf_nonneg u), smul_eq_mul, mul_comm]

/-- Direct evaluation formula `∫ u, φ u ∂(diracDensityMeasure a r f) = a * φ r + ∫ u, φ u * f u`. -/
theorem integral_diracDensityMeasure {a : ℝ} (ha : 0 ≤ a) (r : ℝ) {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ u : ℝ, 0 ≤ f u)
    (hf_loc : LocallyIntegrable f volume) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (∫ u, φ u ∂(diracDensityMeasure a r f)) = a * φ r + ∫ u, φ u * f u := by
  rw [integral_diracDensityMeasure_eq_diracDeltaMeasureDistribution ha r hf_meas hf_nonneg hf_loc,
    diracDeltaMeasureDistribution_apply a r hf_loc]

/-- Moment formula `measureMoment j (diracDensityMeasure a r f) = a * r ^ j + densityMoment j f`
for `0 ≤ a`, `0 < r`, and nonnegative measurable `f` with integrable `j`-th moment on `(0, ∞)`. -/
theorem measureMoment_diracDensityMeasure (j : ℕ) {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ u : ℝ, 0 < u → 0 ≤ f u)
    (hf_int : IntegrableOn (fun u ↦ u ^ j * f u) (Set.Ioi 0)) :
    measureMoment j (diracDensityMeasure a r f) = a * r ^ j + densityMoment j f := by
  classical
  have hr_mem : r ∈ Set.Ioi (0 : ℝ) := hr
  rw [measureMoment_def, diracDensityMeasure_def, Measure.restrict_add]
  have hint1 : Integrable (fun u : ℝ ↦ u ^ j)
      ((ENNReal.ofReal a • Measure.dirac r).restrict (Set.Ioi 0)) := by
    rw [Measure.restrict_smul, restrict_dirac, ite_eq_left hr_mem]
    exact (integrable_dirac (a := r) eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have hint2 : Integrable (fun u : ℝ ↦ u ^ j)
      ((volume.withDensity (fun u ↦ ENNReal.ofReal (f u))).restrict (Set.Ioi 0)) := by
    rw [restrict_withDensity measurableSet_Ioi,
      integrable_withDensity_iff hf_meas.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine hf_int.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [ENNReal.toReal_ofReal (hf_nonneg u hu)]
  rw [integral_add_measure hint1 hint2, Measure.restrict_smul, restrict_dirac,
    ite_eq_left hr_mem, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal ha,
    smul_eq_mul, ← measureMoment_def,
    ← densityMoment_eq_measureMoment_withDensity j hf_meas hf_nonneg]

/-- **Tonelli-Fubini first-moment cancellation for admissible breakage**: if `B` is an admissible
breakage kernel and `v ↦ v * f v * S v` is integrable on `(0, ∞)` with `f, S ≥ 0`, then
`u ↦ u * breakageOp B S (fun _ ↦ f) t u` is integrable on `(0, ∞)` and its integral vanishes. -/
theorem integral_mul_breakageOp_eq_zero {B : ℝ → ℝ → ℝ} {γ S f : ℝ → ℝ}
    (hB : IsAdmissibleBreakage B γ) (hB_meas : Measurable (Function.uncurry B))
    (hS_meas : Measurable S) (hS_nonneg : ∀ v : ℝ, 0 < v → 0 ≤ S v)
    (hf_meas : Measurable f) (hf_nonneg : ∀ v : ℝ, 0 < v → 0 ≤ f v)
    (hf_int : IntegrableOn (fun v ↦ v * f v * S v) (Set.Ioi 0)) (t : ℝ) :
    IntegrableOn (fun u ↦ u * breakageOp B S (fun _ ↦ f) t u) (Set.Ioi 0) ∧
      (∫ u in Set.Ioi 0, u * breakageOp B S (fun _ ↦ f) t u) = 0 := by
  let μplus : Measure ℝ := volume.restrict (Set.Ioi 0)
  let g : ℝ → ℝ → ℝ := fun u v ↦ if u < v then u * (B u v * f v * S v) else 0
  have hg_meas : Measurable (Function.uncurry g) := by
    change Measurable fun p : ℝ × ℝ ↦ if p.1 < p.2 then p.1 * (B p.1 p.2 * f p.2 * S p.2) else 0
    exact Measurable.ite (isOpen_lt continuous_fst continuous_snd).measurableSet
      (measurable_fst.mul ((hB_meas.mul (hf_meas.comp measurable_snd)).mul
        (hS_meas.comp measurable_snd))) measurable_const
  have hg_nonneg : ∀ u > 0, ∀ v > 0, 0 ≤ g u v := fun u hu v hv ↦ by
    dsimp only [g]; split_ifs with huv
    · exact mul_nonneg hu.le (mul_nonneg (mul_nonneg (hB.nonneg hv hu.le huv.le)
        (hf_nonneg v hv)) (hS_nonneg v hv))
    · exact le_rfl
  have hslice_v : ∀ v > 0, Integrable (fun u ↦ g u v) μplus ∧
      (∫ u, g u v ∂μplus) = v * f v * S v := fun v hv ↦ by
    have heq : ∀ u ∈ Set.Ioi (0 : ℝ),
        g u v = (Set.Ioo 0 v).indicator (fun u ↦ (f v * S v) * (u * B u v)) u := fun u hu ↦ by
      dsimp only [g]; by_cases huv : u < v
      · have hm : u ∈ Set.Ioo 0 v := ⟨hu, huv⟩
        rw [ite_eq_left huv, Set.indicator_of_mem hm]; ring
      · have hnm : u ∉ Set.Ioo 0 v := fun hm ↦ huv hm.2
        rw [ite_eq_right huv, Set.indicator_of_notMem hnm]
    have hint_ind : Integrable
        ((Set.Ioo 0 v).indicator (fun u ↦ (f v * S v) * (u * B u v))) μplus := by
      rw [integrable_indicator_iff measurableSet_Ioo]
      change Integrable _ (μplus.restrict (Set.Ioo 0 v))
      rw [Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self]
      exact (hB.integrableOn_mul hv).const_mul (f v * S v)
    refine ⟨hint_ind.congr ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun u hu ↦ (heq u hu).symm)), ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self, integral_const_mul,
      hB.integral_Ioo_mul_eq hv]; ring
  have hg_prod : Integrable (Function.uncurry g) (μplus.prod μplus) := by
    rw [integrable_prod_iff' hg_meas.aestronglyMeasurable]
    refine ⟨(ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun v hv ↦ (hslice_v v hv).1),
      hf_int.congr_fun (fun v hv ↦ (hslice_v v hv).2.symm.trans
        (setIntegral_congr_fun measurableSet_Ioi fun u hu ↦
          (Real.norm_of_nonneg (hg_nonneg u hu v hv)).symm)) measurableSet_Ioi⟩
  have hslice_u : ∀ u > 0, (∫ v, g u v ∂μplus) = u * ∫ v in Set.Ioi u, B u v * f v * S v :=
      fun u hu ↦ by
    have heq : ∀ v ∈ Set.Ioi (0 : ℝ),
        g u v = (Set.Ioi u).indicator (fun v ↦ u * (B u v * f v * S v)) v := fun v _ ↦ by
      dsimp only [g]; by_cases huv : u < v
      · have hm : v ∈ Set.Ioi u := huv; rw [ite_eq_left huv, Set.indicator_of_mem hm]
      · have hnm : v ∉ Set.Ioi u := huv; rw [ite_eq_right huv, Set.indicator_of_notMem hnm]
    rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hu.le), integral_const_mul]
  have hbirth_int : IntegrableOn
      (fun u ↦ u * ∫ v in Set.Ioi u, B u v * f v * S v) (Set.Ioi 0) :=
    IntegrableOn.congr_fun hg_prod.integral_prod_left (fun u hu ↦ hslice_u u hu) measurableSet_Ioi
  have hdeath_int : IntegrableOn (fun u ↦ u * (S u * f u)) (Set.Ioi 0) :=
    hf_int.congr_fun (fun _ _ ↦ by ring) measurableSet_Ioi
  have hop_eq : ∀ u ∈ Set.Ioi (0 : ℝ), u * breakageOp B S (fun _ ↦ f) t u =
      (u * ∫ v in Set.Ioi u, B u v * f v * S v) - u * (S u * f u) := fun _ _ ↦ by
    rw [breakageOp_apply]; ring
  refine ⟨(hbirth_int.sub hdeath_int).congr_fun (fun u hu ↦ (hop_eq u hu).symm)
    measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hop_eq, integral_sub hbirth_int hdeath_int]
  have hbirth_val : (∫ u in Set.Ioi 0, u * ∫ v in Set.Ioi u, B u v * f v * S v) =
      ∫ v in Set.Ioi 0, v * f v * S v :=
    (setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ (hslice_u u hu).symm).trans
      ((integral_integral_swap hg_prod).trans
        (setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ (hslice_v v hv).2))
  rw [hbirth_val, setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ (by ring :
    u * (S u * f u) = u * f u * S u), sub_self]

/-- **Volume conservation for classical breakage solutions**: if `c` solves the pure breakage
equation for an admissible breakage kernel `B`, with integrable weighted selection rate
`v ↦ v * c s v * S v` and locally dominated time derivative `u * breakageOp B S c s u` on every
bounded time horizon `[0, T]`, then `densityMoment 1 (c t) = densityMoment 1 c0` for all `t ≥ 0`. -/
theorem IsBreakageSol.densityMoment_one_eq {B : ℝ → ℝ → ℝ} {γ S c0 : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hsol : IsBreakageSol B S c0 c) (hB : IsAdmissibleBreakage B γ)
    (hB_meas : Measurable (Function.uncurry B)) (hS_meas : Measurable S)
    (hS_nonneg : ∀ v : ℝ, 0 < v → 0 ≤ S v) (hc_meas : ∀ t : ℝ, 0 ≤ t → Measurable (c t))
    (hc0_int : IntegrableOn (fun u ↦ u * c0 u) (Set.Ioi 0))
    (hcS_int : ∀ t : ℝ, 0 ≤ t → IntegrableOn (fun v ↦ v * c t v * S v) (Set.Ioi 0))
    (hdom : ∀ T : ℝ, 0 < T → ∃ bound : ℝ → ℝ, IntegrableOn bound (Set.Ioi 0) ∧
      ∀ s ∈ Set.Icc 0 T, ∀ u : ℝ, 0 < u → |u * breakageOp B S c s u| ≤ bound u)
    {t : ℝ} (ht : 0 ≤ t) :
    densityMoment 1 (c t) = densityMoment 1 c0 := by
  have h0_eq : densityMoment 1 (c 0) = densityMoment 1 c0 := by
    simp only [densityMoment_def, pow_one]
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by rw [hsol.init hu]
  rcases ht.eq_or_lt with rfl | ht_pos
  · exact h0_eq
  · let T : ℝ := t + 1
    obtain ⟨bound, hbound_int, hbound⟩ := hdom T (by positivity)
    let μplus : Measure ℝ := volume.restrict (Set.Ioi 0)
    let F : ℝ → ℝ → ℝ := fun s u ↦ u * c s u
    let F' : ℝ → ℝ → ℝ := fun s u ↦ u * breakageOp B S c s u
    have hF0_int : Integrable (F 0) μplus :=
      hc0_int.congr_fun (fun u hu ↦ by dsimp [F]; rw [hsol.init hu]) measurableSet_Ioi
    have hF_dom : ∀ s ∈ Set.Icc 0 T, ∀ u > 0, ‖F s u‖ ≤ ‖F 0 u‖ + T * |bound u| :=
        fun s hs u hu ↦ by
      have hmvt := (convex_Icc 0 s).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun τ (hτ : τ ∈ Set.Icc 0 s) ↦ ((hsol.hasDerivAt hτ.1 hu).const_mul u).hasDerivWithinAt)
        (fun τ (hτ : τ ∈ Set.Icc 0 s) ↦ by
          rw [Real.norm_eq_abs]
          exact (hbound τ (Set.Icc_subset_Icc_right hs.2 hτ) u hu).trans (le_abs_self _))
        (Set.left_mem_Icc.mpr hs.1) (Set.right_mem_Icc.mpr hs.1)
      rw [sub_zero, Real.norm_of_nonneg hs.1] at hmvt
      have hmul : |bound u| * s ≤ T * |bound u| := by
        rw [mul_comm T]; exact mul_le_mul_of_nonneg_left hs.2 (abs_nonneg _)
      calc ‖F s u‖ = ‖F 0 u + (F s u - F 0 u)‖ := by ring_nf
        _ ≤ ‖F 0 u‖ + ‖F s u - F 0 u‖ := norm_add_le _ _
        _ ≤ ‖F 0 u‖ + T * |bound u| := add_le_add le_rfl (hmvt.trans hmul)
    have hdom_int : Integrable (fun u ↦ ‖F 0 u‖ + T * |bound u|) μplus :=
      hF0_int.norm.add (hbound_int.norm.const_mul T)
    have hF_meas : ∀ s ∈ Set.Icc 0 T, AEStronglyMeasurable (F s) μplus := fun s hs ↦
      (measurable_id.mul (hc_meas s hs.1)).aestronglyMeasurable
    have hcont : ContinuousOn (fun s ↦ ∫ u, F s u ∂μplus) (Set.Icc 0 t) :=
      (continuousOn_of_dominated hF_meas
        (fun s hs ↦ (ae_restrict_iff' measurableSet_Ioi).mpr
          (Eventually.of_forall fun u hu ↦ hF_dom s hs u hu)) hdom_int
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu _ hs ↦
          (((hsol.hasDerivAt hs.1 hu).const_mul u).continuousAt).continuousWithinAt))).mono
        (Set.Icc_subset_Icc_right (by dsimp [T]; linarith))
    have hderiv_zero : ∀ s ∈ Set.Ioo 0 t, HasDerivAt (fun r ↦ ∫ u, F r u ∂μplus) 0 s :=
        fun s hs ↦ by
      have hsT : s ∈ Set.Ioo 0 T := ⟨hs.1, by dsimp [T]; linarith [hs.2]⟩
      have hnhds : Set.Ioo 0 T ∈ 𝓝 s := Ioo_mem_nhds hsT.1 hsT.2
      have hFs_int : Integrable (F s) μplus :=
        hdom_int.mono' (hF_meas s ⟨hsT.1.le, hsT.2.le⟩) ((ae_restrict_iff' measurableSet_Ioi).mpr
          (Eventually.of_forall fun u hu ↦ hF_dom s ⟨hsT.1.le, hsT.2.le⟩ u hu))
      have hzero_op := integral_mul_breakageOp_eq_zero hB hB_meas hS_meas hS_nonneg
        (hc_meas s hs.1.le) (fun _ hv ↦ hsol.nonneg hs.1.le hv) (hcS_int s hs.1.le) s
      have hF's_eq : (fun u ↦ u * breakageOp B S c s u) =
          fun u ↦ u * breakageOp B S (fun _ ↦ c s) s u := by ext u; simp [breakageOp_apply]
      have hF'_meas : AEStronglyMeasurable (F' s) μplus := by
        change AEStronglyMeasurable (fun u ↦ u * breakageOp B S c s u) μplus
        rw [hF's_eq]; exact hzero_op.1.aestronglyMeasurable
      have hleib := hasDerivAt_integral_of_dominated_loc_of_deriv_le hnhds
        (Filter.eventually_of_mem hnhds fun r hr ↦ hF_meas r ⟨hr.1.le, hr.2.le⟩) hFs_int hF'_meas
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu r hr ↦ by
          rw [Real.norm_eq_abs]; exact hbound r ⟨hr.1.le, hr.2.le⟩ u hu)) hbound_int
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu r hr ↦
          (hsol.hasDerivAt hr.1.le hu).const_mul u))
      have hint_eq : ∫ u, F' s u ∂μplus = 0 := by
        change ∫ u, u * breakageOp B S c s u ∂μplus = 0; rw [hF's_eq]; exact hzero_op.2
      exact hleib.2.congr_deriv hint_eq
    obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ ∫ u, F s u ∂μplus)
      (fun _ ↦ (0 : ℝ)) ht_pos hcont fun s hs ↦ hderiv_zero s hs
    have hdiff_zero : (∫ u, F t u ∂μplus) - (∫ u, F 0 u ∂μplus) = 0 :=
      (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr ht_pos.ne')
    have hFt_eq : densityMoment 1 (c t) = densityMoment 1 (c 0) := by
      simpa [densityMoment_def, F, μplus] using sub_eq_zero.mp hdiff_zero
    exact hFt_eq.trans h0_eq

/-- Pointwise vanishing of the first-moment weak breakage integrand for any admissible breakage
kernel `B`: `S v * ((∫ u in Ioo 0 v, u * B u v) - v) = 0` for `0 < v`. -/
theorem IsAdmissibleBreakage.first_moment_kernel_eq_zero {B : ℝ → ℝ → ℝ} {γ : ℝ → ℝ}
    (hB : IsAdmissibleBreakage B γ) (S : ℝ → ℝ) {v : ℝ} (hv : 0 < v) :
    S v * ((∫ u in Set.Ioo 0 v, u * B u v) - v) = 0 := by
  rw [hB.integral_Ioo_mul_eq hv, sub_self, mul_zero]

/-- **Measure-valued first-moment conservation**: if `B` is an admissible breakage kernel and
`s ↦ measureMoment 1 (μ s)` is continuous on `[0, ∞)` with weak first-moment derivative on
`(0, ∞)`, then its derivative vanishes on `(0, ∞)` and `measureMoment 1 (μ t) = measureMoment 1 μ0`
for all `t ≥ 0`. -/
theorem IsAdmissibleBreakage.measureMoment_one_eq_of_hasDerivAt {B : ℝ → ℝ → ℝ} {γ S : ℝ → ℝ}
    (hB : IsAdmissibleBreakage B γ) {μ0 : Measure ℝ} {μ : ℝ → Measure ℝ} (hμ0 : μ 0 = μ0)
    (hcont : ContinuousOn (fun s ↦ measureMoment 1 (μ s)) (Set.Ici 0))
    (hderiv : ∀ s : ℝ, 0 < s → HasDerivAt (fun r ↦ measureMoment 1 (μ r))
      (∫ v in Set.Ioi 0, S v * ((∫ u in Set.Ioo 0 v, u * B u v) - v) ∂(μ s)) s) :
    (∀ s : ℝ, 0 < s → HasDerivAt (fun r ↦ measureMoment 1 (μ r)) 0 s) ∧
      (∀ t : ℝ, 0 ≤ t → measureMoment 1 (μ t) = measureMoment 1 μ0) := by
  have hzero : ∀ s : ℝ, 0 < s → HasDerivAt (fun r ↦ measureMoment 1 (μ r)) 0 s := fun s hs ↦ by
    have hint0 : (∫ v in Set.Ioi 0, S v * ((∫ u in Set.Ioo 0 v, u * B u v) - v) ∂(μ s)) = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioi fun _ hv ↦ hB.first_moment_kernel_eq_zero S hv,
        integral_zero]
    exact (hderiv s hs).congr_deriv hint0
  refine ⟨hzero, fun t ht ↦ ?_⟩
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [hμ0]
  · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun r ↦ measureMoment 1 (μ r))
      (fun _ ↦ (0 : ℝ)) ht_pos (hcont.mono Set.Icc_subset_Ici_self) fun s hs ↦ hzero s hs.1
    have hdiff : measureMoment 1 (μ t) - measureMoment 1 (μ 0) = 0 :=
      (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr ht_pos.ne')
    rw [sub_eq_zero.mp hdiff, hμ0]

end WeakAndConservation

/-! ### 4. Tail exponential-polynomial integrals and causal Beta power integrals -/

section Integrals

/-- For `0 < a` and `0 ≤ u`, `v ↦ v ^ k * exp (-(a * v))` is integrable on `(u, ∞)`. -/
theorem integrableOn_pow_mul_exp_neg_mul_Ioi_of_nonneg (k : ℕ) {a u : ℝ}
    (ha : 0 < a) (hu : 0 ≤ u) :
    IntegrableOn (fun v : ℝ ↦ v ^ k * Real.exp (-(a * v))) (Set.Ioi u) :=
  (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi k ha).mono_set (Set.Ioi_subset_Ioi hu)

/-- Exact evaluation of the tail exponential-monomial integral on `(u, ∞)` for `0 < a`, giving
`exp (-(a * u)) * ∑ j ≤ k, (k! / j! / a ^ (k + 1 - j)) * u ^ j`. -/
theorem integral_Ioi_pow_mul_exp_neg_mul (k : ℕ) {a : ℝ} (ha : 0 < a) (u : ℝ) :
    (∫ v in Set.Ioi u, v ^ k * Real.exp (-(a * v))) = Real.exp (-(a * u)) *
      ∑ j ∈ Finset.range (k + 1), ((k.factorial : ℝ) / (j.factorial : ℝ) / a ^ (k + 1 - j)) *
        u ^ j := by
  have hpre : (· + u) ⁻¹' Set.Ioi u = Set.Ioi (0 : ℝ) := by ext w; simp
  have hshift := (measurePreserving_add_right volume u).setIntegral_preimage_emb
    (Homeomorph.addRight u).measurableEmbedding
    (fun v : ℝ ↦ v ^ k * Real.exp (-(a * v))) (Set.Ioi u)
  rw [hpre] at hshift; rw [← hshift]
  have hexpand : ∀ w : ℝ, (w + u) ^ k * Real.exp (-(a * (w + u))) = ∑ j ∈ Finset.range (k + 1),
      Real.exp (-(a * u)) * (k.choose j : ℝ) * u ^ j * (w ^ (k - j) * Real.exp (-(a * w))) := by
    intro w
    rw [show -(a * (w + u)) = -(a * w) + -(a * u) by ring, Real.exp_add, add_comm w u, add_pow,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hexpand]
  rw [integral_finsetSum (Finset.range (k + 1)) fun j _ ↦
    (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (k - j) ha).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [integral_const_mul, TauCeti.integral_pow_mul_exp_neg_mul_Ioi (k - j) ha,
    show k - j + 1 = k + 1 - j by omega]
  have hchoose : (k.choose j : ℝ) * ((k - j).factorial : ℝ) =
      (k.factorial : ℝ) / (j.factorial : ℝ) := by
    have hcast : (k.choose j : ℝ) * (j.factorial : ℝ) * ((k - j).factorial : ℝ) =
        (k.factorial : ℝ) := mod_cast Nat.choose_mul_factorial_mul_factorial hjle
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))]; linarith
  calc Real.exp (-(a * u)) * (k.choose j : ℝ) * u ^ j * (((k - j).factorial : ℝ) / a ^ (k + 1 - j))
      = Real.exp (-(a * u)) *
          ((((k.choose j : ℝ) * ((k - j).factorial : ℝ)) / a ^ (k + 1 - j)) * u ^ j) := by ring
    _ = Real.exp (-(a * u)) *
          (((k.factorial : ℝ) / (j.factorial : ℝ) / a ^ (k + 1 - j)) * u ^ j) := by rw [hchoose]

/-- Tail exponential integral for `k = 0`: `∫ v in Ioi u, exp (-(a * v)) = exp (-(a * u)) / a`. -/
theorem integral_Ioi_exp_neg_mul {a : ℝ} (ha : 0 < a) (u : ℝ) :
    (∫ v in Set.Ioi u, Real.exp (-(a * v))) = Real.exp (-(a * u)) / a := by
  have h := integral_Ioi_pow_mul_exp_neg_mul 0 ha u
  simp only [pow_zero, one_mul, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, Nat.factorial] at h
  rw [h]; norm_num; ring

/-- Tail exponential integral for `k = 1` when `0 < a`. -/
theorem integral_Ioi_mul_exp_neg_mul {a : ℝ} (ha : 0 < a) (u : ℝ) :
    (∫ v in Set.Ioi u, v * Real.exp (-(a * v))) = Real.exp (-(a * u)) * (1 / a ^ 2 + u / a) := by
  have h := integral_Ioi_pow_mul_exp_neg_mul 1 ha u
  simp only [pow_one, Finset.sum_range_succ, Nat.factorial] at h; rw [h]; norm_num; ring

/-- Tail exponential integral for `k = 2` when `0 < a`. -/
theorem integral_Ioi_sq_mul_exp_neg_mul {a : ℝ} (ha : 0 < a) (u : ℝ) :
    (∫ v in Set.Ioi u, v ^ 2 * Real.exp (-(a * v))) =
      Real.exp (-(a * u)) * (2 / a ^ 3 + 2 * u / a ^ 2 + u ^ 2 / a) := by
  have h := integral_Ioi_pow_mul_exp_neg_mul 2 ha u
  simp only [Finset.sum_range_succ, Nat.factorial] at h; rw [h]; norm_num; ring

/-- Tail exponential integral for `k = 3` when `0 < a`. -/
theorem integral_Ioi_pow_three_mul_exp_neg_mul {a : ℝ} (ha : 0 < a) (u : ℝ) :
    (∫ v in Set.Ioi u, v ^ 3 * Real.exp (-(a * v))) =
      Real.exp (-(a * u)) * (6 / a ^ 4 + 6 * u / a ^ 3 + 3 * u ^ 2 / a ^ 2 + u ^ 3 / a) := by
  have h := integral_Ioi_pow_mul_exp_neg_mul 3 ha u
  simp only [Finset.sum_range_succ, Nat.factorial] at h; rw [h]; norm_num; ring

private lemma intervalIntegral_pow_mul_sub_pow (p q : ℕ) (u : ℝ) :
    (∫ v in (0 : ℝ)..u, v ^ p * (u - v) ^ q) =
      ((p.factorial * q.factorial : ℝ) / ((p + q + 1).factorial : ℝ)) * u ^ (p + q + 1) := by
  induction q generalizing p with
  | zero =>
    simp only [pow_zero, mul_one, add_zero, Nat.factorial_zero, Nat.cast_one, integral_pow,
      zero_pow (Nat.succ_ne_zero p), sub_zero]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hp0 : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
    have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  | succ q ih =>
    have hF : ∀ v ∈ Set.uIcc 0 u,
        HasDerivAt (fun x : ℝ ↦ x ^ (p + 1) / (p + 1 : ℝ)) (v ^ p) v := fun v _ ↦ by
      have hp1 : (p + 1 : ℝ) ≠ 0 := by positivity
      exact ((hasDerivAt_pow (p + 1) v).div_const (p + 1 : ℝ)).congr_deriv
        (by push_cast; field_simp)
    have hG : ∀ v ∈ Set.uIcc 0 u,
        HasDerivAt (fun x : ℝ ↦ (u - x) ^ (q + 1)) (-(q + 1 : ℝ) * (u - v) ^ q) v := fun v _ ↦ by
      have hsub : HasDerivAt (fun x : ℝ ↦ u - x) (-1) v :=
        ((hasDerivAt_const v u).sub (hasDerivAt_id v)).congr_deriv (by ring)
      exact ((hasDerivAt_pow (q + 1) (u - v)).comp (x := v) hsub).congr_deriv (by push_cast; ring)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hF hG
      ((continuous_pow p).intervalIntegrable 0 u)
      ((continuous_const.mul ((continuous_const.sub continuous_id).pow q)).intervalIntegrable 0 u)
    have hbdry : u ^ (p + 1) / (p + 1 : ℝ) * (u - u) ^ (q + 1) -
        (0 : ℝ) ^ (p + 1) / (p + 1 : ℝ) * (u - 0) ^ (q + 1) = 0 := by
      simp [zero_pow (Nat.succ_ne_zero _)]
    have hlhs : (∫ v in (0 : ℝ)..u,
        v ^ (p + 1) / (p + 1 : ℝ) * (-(q + 1 : ℝ) * (u - v) ^ q)) =
          -((q + 1 : ℝ) / (p + 1 : ℝ)) * ∫ v in (0 : ℝ)..u, v ^ (p + 1) * (u - v) ^ q := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun v _ ↦ by ring
    rw [hbdry, zero_sub, hlhs] at hibp
    have hstep : (∫ v in (0 : ℝ)..u, v ^ p * (u - v) ^ (q + 1)) =
        ((q + 1 : ℝ) / (p + 1 : ℝ)) * ∫ v in (0 : ℝ)..u, v ^ (p + 1) * (u - v) ^ q := by linarith
    rw [hstep, ih (p + 1), show p + 1 + q + 1 = p + (q + 1) + 1 by omega]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
    have hpq1 : ((p + (q + 1) + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp

/-- Integrability of `v ↦ v ^ p * (u - v) ^ q` on `Set.Ioo 0 u`. -/
theorem integrableOn_Ioo_pow_mul_sub_pow (p q : ℕ) (u : ℝ) :
    IntegrableOn (fun v : ℝ ↦ v ^ p * (u - v) ^ q) (Set.Ioo 0 u) :=
  (by fun_prop : ContinuousOn (fun v : ℝ ↦ v ^ p * (u - v) ^ q)
    (Set.Icc 0 u)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

/-- **Causal Beta-convolution power integral**: for `0 ≤ u` and `p, q : ℕ`,
`∫ v in Ioo 0 u, v ^ p * (u - v) ^ q = (p! * q! / (p + q + 1)!) * u ^ (p + q + 1)`. -/
theorem integral_Ioo_pow_mul_sub_pow (p q : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (∫ v in Set.Ioo 0 u, v ^ p * (u - v) ^ q) =
      ((p.factorial * q.factorial : ℝ) / ((p + q + 1).factorial : ℝ)) * u ^ (p + q + 1) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu,
    intervalIntegral_pow_mul_sub_pow p q u]

end Integrals

/-! ### 5. Section 2 Daftardar–Jafari functional equation and convergence bridge -/

namespace DaftardarJafari

/-- Auxiliary state triple `(u_n, S_n, S_{n-1})` for the Daftardar–Jafari recurrence. -/
def djmStep {E : Type*} [AddCommGroup E] (f : E) (L N : E → E) : ℕ → E × E × E
  | 0 => (f, f, 0)
  | 1 =>
    let u₁ := L f + N f
    (u₁, f + u₁, f)
  | m + 2 =>
    let (u₁, s₁, s₀) := djmStep f L N (m + 1)
    let u₂ := L u₁ + (N s₁ - N s₀)
    (u₂, s₁ + u₂, s₁)

/-- The `n`-th Daftardar–Jafari series term for `c = f + L c + N c`. -/
def djmTerm {E : Type*} [AddCommGroup E] (f : E) (L N : E → E) (n : ℕ) : E :=
  (djmStep f L N n).1

/-- The `k`-term Daftardar–Jafari partial sum `∑ m ∈ Finset.range k, djmTerm f L N m`. -/
def djmPartialSum {E : Type*} [AddCommGroup E] (f : E) (L N : E → E) (k : ℕ) : E :=
  ∑ m ∈ Finset.range k, djmTerm f L N m

/-- The inclusive `n`-th Daftardar–Jafari partial sum
`∑ m ∈ Finset.range (n + 1), djmTerm f L N m`. -/
def djmPartialSumAdd {E : Type*} [AddCommGroup E] (f : E) (L N : E → E) (n : ℕ) : E :=
  ∑ m ∈ Finset.range (n + 1), djmTerm f L N m

/-- The `n`-th nonlinear Daftardar–Jafari increment `G_n`. -/
def djmNonlinTerm {E : Type*} [AddCommGroup E] (f : E) (L N : E → E) : ℕ → E
  | 0 => N f
  | m + 1 => N (djmPartialSumAdd f L N (m + 1)) - N (djmPartialSumAdd f L N m)

/-- Definitional unfolding of `djmPartialSumAdd`. -/
theorem djmPartialSumAdd_def {E : Type*} [AddCommGroup E] (f : E) (L N : E → E) (n : ℕ) :
    djmPartialSumAdd f L N n = ∑ m ∈ Finset.range (n + 1), djmTerm f L N m := rfl

private lemma djmStep_snd {E : Type*} [AddCommGroup E] (f : E) (L N : E → E) (n : ℕ) :
    (djmStep f L N n).2.1 = djmPartialSumAdd f L N n := by
  induction n with
  | zero =>
    simp [djmStep, djmPartialSumAdd, djmTerm]
  | succ k ih =>
    cases k with
    | zero =>
      simp [djmStep, djmPartialSumAdd, djmTerm, Finset.sum_range_succ]
    | succ m =>
      rw [djmPartialSumAdd, Finset.sum_range_succ, ← djmPartialSumAdd, ← ih]
      rfl

private lemma djmStep_snd_snd {E : Type*} [AddCommGroup E] (f : E) (L N : E → E) (m : ℕ) :
    (djmStep f L N (m + 1)).2.2 = djmPartialSumAdd f L N m := by
  cases m with
  | zero =>
    simp [djmStep, djmPartialSumAdd, djmTerm]
  | succ k =>
    exact djmStep_snd f L N (k + 1)

/-- Zeroth Daftardar–Jafari term `djmTerm f L N 0 = f`. -/
theorem djmTerm_zero {E : Type*} [AddCommGroup E] (f : E) (L N : E → E) :
    djmTerm f L N 0 = f := rfl

/-- First Daftardar–Jafari term `djmTerm f L N 1 = L f + N f`. -/
theorem djmTerm_one {E : Type*} [AddCommGroup E] (f : E) (L N : E → E) :
    djmTerm f L N 1 = L f + N f := rfl

/-- Higher-order nonlinear DJM increment as a difference of consecutive partial sums. -/
theorem djmNonlinTerm_succ_eq_sub_djmPartialSumAdd {E : Type*} [AddCommGroup E]
    (f : E) (L N : E → E) (m : ℕ) :
    djmNonlinTerm f L N (m + 1) =
      N (djmPartialSumAdd f L N (m + 1)) - N (djmPartialSumAdd f L N m) := rfl

/-- For `N = 0`, every nonlinear DJM increment vanishes. -/
theorem djmNonlinTerm_zero_right {E : Type*} [AddCommGroup E] (f : E) (L : E → E) (m : ℕ) :
    djmNonlinTerm f L 0 m = 0 := by
  cases m <;> simp [djmNonlinTerm]

/-- Inductive step `djmTerm f L N (n + 1) = L (djmTerm f L N n) + djmNonlinTerm f L N n`. -/
theorem djmTerm_succ {E : Type*} [AddCommGroup E] (f : E) (L N : E → E) (n : ℕ) :
    djmTerm f L N (n + 1) = L (djmTerm f L N n) + djmNonlinTerm f L N n := by
  cases n with
  | zero => rfl
  | succ m =>
    simp only [djmTerm, djmStep, djmNonlinTerm, djmStep_snd, djmStep_snd_snd]

/-- For `N = 0`, the `m`-th DJM term is the `m`-th iterate `L^[m] f`. -/
theorem djmTerm_zero_right {E : Type*} [AddCommGroup E] (f : E) (L : E → E) (m : ℕ) :
    djmTerm f L 0 m = L^[m] f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [djmTerm_succ, djmNonlinTerm_zero_right, add_zero, ih, Function.iterate_succ_apply']

private lemma djmPartialSum_add_two {E : Type*} [AddCommGroup E] {f : E} {L N : E → E}
    (hL_add : ∀ x y : E, L (x + y) = L x + L y) (k : ℕ) :
    djmPartialSum f L N (k + 2) =
      f + L (djmPartialSum f L N (k + 1)) + N (djmPartialSum f L N (k + 1)) := by
  induction k with
  | zero =>
    simp [djmPartialSum, Finset.sum_range_succ, djmTerm_zero, djmTerm_one, add_assoc]
  | succ m ih =>
    have hsplit' : djmPartialSum f L N (m + 2) =
        djmPartialSum f L N (m + 1) + djmTerm f L N (m + 1) :=
      Finset.sum_range_succ _ (m + 1)
    have hstep : djmTerm f L N (m + 2) =
        L (djmTerm f L N (m + 1)) +
          (N (djmPartialSum f L N (m + 2)) - N (djmPartialSum f L N (m + 1))) := by
      rw [djmTerm_succ, djmNonlinTerm_succ_eq_sub_djmPartialSumAdd]
      rfl
    calc djmPartialSum f L N (m + 3)
        = djmPartialSum f L N (m + 2) + djmTerm f L N (m + 2) :=
            Finset.sum_range_succ _ (m + 2)
      _ = (f + L (djmPartialSum f L N (m + 1)) + N (djmPartialSum f L N (m + 1))) +
            (L (djmTerm f L N (m + 1)) +
              (N (djmPartialSum f L N (m + 2)) - N (djmPartialSum f L N (m + 1)))) :=
            congrArg₂ (· + ·) ih hstep
      _ = f + (L (djmPartialSum f L N (m + 1)) + L (djmTerm f L N (m + 1))) +
            N (djmPartialSum f L N (m + 2)) := by abel
      _ = f + L (djmPartialSum f L N (m + 1) + djmTerm f L N (m + 1)) +
            N (djmPartialSum f L N (m + 2)) := by rw [← hL_add]
      _ = f + L (djmPartialSum f L N (m + 2)) + N (djmPartialSum f L N (m + 2)) := by
            rw [← hsplit']

/-- If the DJM series sums to `c` in a Hausdorff topological additive group, then
`c = f + L c + N c`. -/
theorem eq_add_of_hasSum_djmTerm {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [T2Space E] {f c : E} {L N : E → E}
    (hL_add : ∀ x y : E, L (x + y) = L x + L y) (hLc : Continuous L) (hNc : Continuous N)
    (hc : HasSum (djmTerm f L N) c) :
    c = f + L c + N c := by
  have hS : Tendsto (djmPartialSum f L N) atTop (𝓝 c) := hc.tendsto_sum_nat
  have hS1 : Tendsto (fun k ↦ djmPartialSum f L N (k + 1)) atTop (𝓝 c) :=
    hS.comp (tendsto_add_atTop_nat 1)
  have hS2 : Tendsto (fun k ↦ djmPartialSum f L N (k + 2)) atTop (𝓝 c) :=
    hS.comp (tendsto_add_atTop_nat 2)
  have hRHS :
      Tendsto (fun k ↦ f + L (djmPartialSum f L N (k + 1)) + N (djmPartialSum f L N (k + 1)))
        atTop (𝓝 (f + L c + N c)) :=
    (tendsto_const_nhds.add (hLc.continuousAt.tendsto.comp hS1)).add
      (hNc.continuousAt.tendsto.comp hS1)
  have hEq : (fun k ↦ djmPartialSum f L N (k + 2)) =
      (fun k ↦ f + L (djmPartialSum f L N (k + 1)) + N (djmPartialSum f L N (k + 1))) := by
    ext k
    exact djmPartialSum_add_two hL_add k
  rw [hEq] at hS2
  exact tendsto_nhds_unique hS2 hRHS

private lemma norm_djmTerm_succ_le {𝕜 : Type*} {E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (f : E) (L : E →L[𝕜] E) {N : E → E} {K_N : NNReal}
    (hN : LipschitzWith K_N N) (m : ℕ) :
    ‖djmTerm f L N (m + 2)‖ ≤ (‖L‖ + (K_N : ℝ)) * ‖djmTerm f L N (m + 1)‖ := by
  rw [djmTerm_succ, djmNonlinTerm_succ_eq_sub_djmPartialSumAdd]
  have hdiff : djmPartialSumAdd f L N (m + 1) - djmPartialSumAdd f L N m =
      djmTerm f L N (m + 1) := by
    rw [djmPartialSumAdd_def, djmPartialSumAdd_def, Finset.sum_range_succ, add_sub_cancel_left]
  have hLip : ‖N (djmPartialSumAdd f L N (m + 1)) - N (djmPartialSumAdd f L N m)‖ ≤
      (K_N : ℝ) * ‖djmTerm f L N (m + 1)‖ := by
    simpa [dist_eq_norm, hdiff] using
      hN.dist_le_mul (djmPartialSumAdd f L N (m + 1)) (djmPartialSumAdd f L N m)
  calc ‖L (djmTerm f L N (m + 1)) +
          (N (djmPartialSumAdd f L N (m + 1)) - N (djmPartialSumAdd f L N m))‖
      ≤ ‖L (djmTerm f L N (m + 1))‖ +
          ‖N (djmPartialSumAdd f L N (m + 1)) - N (djmPartialSumAdd f L N m)‖ :=
        norm_add_le _ _
    _ ≤ ‖L‖ * ‖djmTerm f L N (m + 1)‖ + (K_N : ℝ) * ‖djmTerm f L N (m + 1)‖ :=
        add_le_add (L.le_opNorm _) hLip
    _ = (‖L‖ + (K_N : ℝ)) * ‖djmTerm f L N (m + 1)‖ := by ring

private lemma norm_djmTerm_add_one_le {𝕜 : Type*} {E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (f : E) (L : E →L[𝕜] E) {N : E → E} {K_N : NNReal}
    (hN : LipschitzWith K_N N) (m : ℕ) :
    ‖djmTerm f L N (m + 1)‖ ≤ (‖L‖ + (K_N : ℝ)) ^ m * ‖djmTerm f L N 1‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hq_nonneg : 0 ≤ ‖L‖ + (K_N : ℝ) := add_nonneg (norm_nonneg L) K_N.coe_nonneg
    calc ‖djmTerm f L N (m + 2)‖
        ≤ (‖L‖ + (K_N : ℝ)) * ‖djmTerm f L N (m + 1)‖ := norm_djmTerm_succ_le f L hN m
      _ ≤ (‖L‖ + (K_N : ℝ)) * ((‖L‖ + (K_N : ℝ)) ^ m * ‖djmTerm f L N 1‖) :=
          mul_le_mul_of_nonneg_left ih hq_nonneg
      _ = (‖L‖ + (K_N : ℝ)) ^ (m + 1) * ‖djmTerm f L N 1‖ := by ring

/-- Existence, uniqueness, and absolute convergence of the DJM series on a Banach space
under the contraction bound `‖L‖ + K_N < 1`. -/
theorem existsUnique_hasSum_djmTerm_of_opNorm_add_lipschitz_lt_one
    {𝕜 : Type*} {E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (f : E) (L : E →L[𝕜] E) {N : E → E} {K_N : NNReal}
    (hN : LipschitzWith K_N N) (hκ : ‖L‖ + (K_N : ℝ) < 1) :
    ∃ cStar : E, cStar = f + L cStar + N cStar ∧
      (∀ u : E, u = f + L u + N u → u = cStar) ∧
      Tendsto (djmPartialSum f L N) atTop (𝓝 cStar) ∧
      HasSum (djmTerm f L N) cStar ∧ Summable (fun n ↦ ‖djmTerm f L N n‖) := by
  have hq_nonneg : 0 ≤ ‖L‖ + (K_N : ℝ) := add_nonneg (norm_nonneg L) K_N.coe_nonneg
  have hgeom : Summable (fun m : ℕ ↦ (‖L‖ + (K_N : ℝ)) ^ m * ‖djmTerm f L N 1‖) :=
    (summable_geometric_of_lt_one hq_nonneg hκ).mul_right ‖djmTerm f L N 1‖
  have hnorm_shift : Summable (fun m : ℕ ↦ ‖djmTerm f L N (m + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_djmTerm_add_one_le f L hN) hgeom
  have hnorm : Summable (fun n : ℕ ↦ ‖djmTerm f L N n‖) :=
    (summable_nat_add_iff 1).mp hnorm_shift
  have hsummable : Summable (djmTerm f L N) := hnorm.of_norm
  refine ⟨∑' n, djmTerm f L N n, ?_, ?_, hsummable.hasSum.tendsto_sum_nat,
    hsummable.hasSum, hnorm⟩
  · exact eq_add_of_hasSum_djmTerm (fun x y ↦ map_add L x y) L.continuous hN.continuous
      hsummable.hasSum
  · intro u hu
    set cStar := ∑' n, djmTerm f L N n
    have hcStar : cStar = f + L cStar + N cStar :=
      eq_add_of_hasSum_djmTerm (fun x y ↦ map_add L x y) L.continuous hN.continuous
        hsummable.hasSum
    have hsub : u - cStar = L (u - cStar) + (N u - N cStar) := by
      rw [map_sub]
      calc u - cStar = (f + L u + N u) - (f + L cStar + N cStar) := by
            conv_lhs => rw [hu, hcStar]
        _ = (L u - L cStar) + (N u - N cStar) := by abel
    have hle : ‖u - cStar‖ ≤ (‖L‖ + (K_N : ℝ)) * ‖u - cStar‖ := by
      have hLip : ‖N u - N cStar‖ ≤ (K_N : ℝ) * ‖u - cStar‖ := by
        simpa [dist_eq_norm] using hN.dist_le_mul u cStar
      calc ‖u - cStar‖ = ‖L (u - cStar) + (N u - N cStar)‖ := congrArg norm hsub
        _ ≤ ‖L (u - cStar)‖ + ‖N u - N cStar‖ := norm_add_le _ _
        _ ≤ ‖L‖ * ‖u - cStar‖ + (K_N : ℝ) * ‖u - cStar‖ :=
            add_le_add (L.le_opNorm _) hLip
        _ = (‖L‖ + (K_N : ℝ)) * ‖u - cStar‖ := by ring
    have hzero : ‖u - cStar‖ = 0 := by nlinarith [norm_nonneg (u - cStar)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

end DaftardarJafari

section DJMMethod

universe u v

/-- A point `c : E` solves the Daftardar–Jafari functional equation `c = f + L c + N c` in an
additive group `E`. -/
def IsDJMFunctionalSol {E : Type u} [Add E] (f : E) (L N : E → E) (c : E) : Prop :=
  c = f + L c + N c

@[simp, grind =]
theorem isDJMFunctionalSol_iff {E : Type u} [Add E] {f : E} {L N : E → E} {c : E} :
    IsDJMFunctionalSol f L N c ↔ c = f + L c + N c := Iff.rfl

/-- **DJM series decomposition (`\label{eq2}`–`\label{eq6}`)**: if `L` is additive and continuous,
`N` is continuous, and the DJM series `DaftardarJafari.djmTerm f L N` sums to `c` in a Hausdorff
topological additive group `E`, then `c` solves `c = f + L c + N c` and the `k`-term partial sums
`DaftardarJafari.djmPartialSum f L N k` converge to `c`. -/
theorem djmSeries_decomposition {E : Type u} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [T2Space E] {f c : E} {L N : E → E}
    (hL_add : ∀ x y : E, L (x + y) = L x + L y) (hLc : Continuous L) (hNc : Continuous N)
    (hc : HasSum (DaftardarJafari.djmTerm f L N) c) :
    IsDJMFunctionalSol f L N c ∧
      Tendsto (DaftardarJafari.djmPartialSum f L N) atTop (𝓝 c) :=
  ⟨DaftardarJafari.eq_add_of_hasSum_djmTerm hL_add hLc hNc hc, hc.tendsto_sum_nat⟩

/-- **Banach-space DJM existence, uniqueness, and convergence**: for a bounded linear operator `L`
and Lipschitz nonlinear operator `N` on a Banach space `E` with `‖L‖ + K_N < 1`, there exists a
unique solution `cStar` to `c = f + L c + N c`, the DJM series
converges unconditionally to `cStar`, and the `k`-term approximations tend to `cStar`. -/
theorem djmContraction_convergence {𝕜 : Type u} {E : Type v} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E] (f : E) (L : E →L[𝕜] E)
    {N : E → E} {K_N : NNReal} (hN : LipschitzWith K_N N) (hκ : ‖L‖ + (K_N : ℝ) < 1) :
    ∃ cStar : E, IsDJMFunctionalSol f L N cStar ∧
      (∀ u : E, IsDJMFunctionalSol f L N u → u = cStar) ∧
      HasSum (DaftardarJafari.djmTerm f L N) cStar ∧
      Tendsto (DaftardarJafari.djmPartialSum f L N) atTop (𝓝 cStar) := by
  obtain ⟨cStar, hfix, huniq, htend, hsum⟩ :=
    DaftardarJafari.existsUnique_hasSum_djmTerm_of_opNorm_add_lipschitz_lt_one f L hN hκ
  exact ⟨cStar, hfix, huniq, hsum.1, htend⟩

end DJMMethod

end

end Papers.arxiv_2303_17265
