module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Angst, Dominique Malicet, Guillaume
   Poly, "Almost sure behavior of the critical points of random polynomials", arXiv:2301.06973v1,
   https://arxiv.org/abs/2301.06973v1, DOI: https://doi.org/10.1112/blms.12963. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Papers.arxiv_2301_06973.JensenInequality

import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Geometry.Manifold.Instances.OnePoint.RoundSphere

/-!
# Riemann Sphere Weak Convergence Bridge and Berti–Pratelli–Rigo Equivalences

This module formalizes the topological and measure-theoretic weak-convergence bridge between
`ProbabilityMeasure ℂ` and `ProbabilityMeasure (OnePoint ℂ)` on the Riemann sphere, together
with the almost-sure and in-probability equivalences recorded in Remark 1.1 of
Jürgen Angst, Dominique Malicet, and Guillaume Poly, *Almost sure behavior of the critical points
of random polynomials* (`arXiv:2301.06973`), all under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2301.06973».toOnePointProb`: pushforward of a complex Borel probability measure
  to the Riemann sphere `OnePoint ℂ` along the canonical embedding `ℂ → OnePoint ℂ`.
* `Papers.«arxiv-2301.06973».integral_toOnePointProb` and
  `Papers.«arxiv-2301.06973».lintegral_toOnePointProb`: change-of-variables formulas for
  integrals against `toOnePointProb μ`.
* `Papers.«arxiv-2301.06973».tendsto_of_tendsto_toOnePointProb`: weak convergence on `OnePoint ℂ`
  of pushforwards `toOnePointProb (ν n)` to `toOnePointProb μ` implies weak convergence `ν n → μ`
  on `ℂ` (no mass escapes to `∞`).
* `Papers.«arxiv-2301.06973».tendsto_of_forall_mapClusterPt_toOnePointProb_eq` and
  `Papers.«arxiv-2301.06973».tendsto_of_forall_subseq_toOnePointProb_eq`: compactness-based
  unique-cluster-point and unique-subsequential-limit criteria on `OnePoint ℂ` for weak
  convergence on `ℂ`.
* `Papers.«arxiv-2301.06973».ae_tendsto_probabilityMeasure_iff_forall_boundedContinuous` and
  `Papers.«arxiv-2301.06973».ae_tendsto_probabilityMeasure_iff_forall_boundedContinuous_complex`:
  equivalence between almost sure weak convergence of random probability measures on `ℂ` to a
  deterministic limit `μ` and almost sure convergence of integrals of each bounded continuous
  test function (without assuming measurability of the random measures).
* `Papers.«arxiv-2301.06973».tendstoInMeasure_levyProkhorov_iff_nhds`,
  `Papers.«arxiv-2301.06973».tendstoInProbability_iff_forall_boundedContinuous_tendstoInMeasure`,
  and
  `Papers.«arxiv-2301.06973».tendstoInProbability_probabilityMeasure_iff_forall_boundedContinuous`:
  equivalence between convergence in probability in the weak topology / Lévy–Prokhorov metric and
  convergence in probability of integrals of every bounded continuous test function.

## Source correspondence

* `main.tex`, Section 1 (`\label{sec.intro}`, Remark 1.1,
  lines 76–95): `ae_tendsto_probabilityMeasure_iff_forall_boundedContinuous`,
  `ae_tendsto_probabilityMeasure_iff_forall_boundedContinuous_complex`,
  `tendstoInMeasure_levyProkhorov_iff_nhds`,
  `tendstoInProbability_iff_forall_boundedContinuous_tendstoInMeasure`,
  `tendstoInProbability_probabilityMeasure_iff_forall_boundedContinuous`.
* `main.tex`, Section 2.4 (`\label{sec.convergence}`,
  lines 399–406 and 484–503, Riemann-sphere embedding and unique cluster value):
  `toOnePointProb`, `integral_toOnePointProb`, `tendsto_of_tendsto_toOnePointProb`,
  `tendsto_of_forall_mapClusterPt_toOnePointProb_eq`,
  `tendsto_of_forall_subseq_toOnePointProb_eq`.
-/

public section

noncomputable section

open BoundedContinuousFunction Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal OnePoint Topology

namespace Papers.arxiv_2301_06973

/-! ### 1. Pushforward to `OnePoint ℂ` and weak convergence bridge -/

/-- Pushforward of a complex Borel probability measure `μ` to the Riemann sphere `OnePoint ℂ`
along the canonical embedding `ℂ → OnePoint ℂ`. -/
def toOnePointProb (μ : ProbabilityMeasure ℂ) : ProbabilityMeasure (OnePoint ℂ) :=
  μ.map ((↑) : ℂ → OnePoint ℂ)

theorem toOnePointProb_def (μ : ProbabilityMeasure ℂ) :
    toOnePointProb μ = μ.map ((↑) : ℂ → OnePoint ℂ) := by
  rfl

@[simp]
theorem coe_toOnePointProb (μ : ProbabilityMeasure ℂ) :
    (toOnePointProb μ : Measure (OnePoint ℂ)) = (μ : Measure ℂ).map ((↑) : ℂ → OnePoint ℂ) := by
  rfl

/-- Change-of-variables formula for integrating a continuous real-valued function on `OnePoint ℂ`
against the pushforward probability measure `toOnePointProb μ`. -/
theorem integral_toOnePointProb (μ : ProbabilityMeasure ℂ) (f : C(OnePoint ℂ, ℝ)) :
    ∫ x, f x ∂(toOnePointProb μ : Measure (OnePoint ℂ)) =
      ∫ z, f (z : OnePoint ℂ) ∂(μ : Measure ℂ) := by
  rw [coe_toOnePointProb]
  exact integral_map OnePoint.continuous_coe.aemeasurable f.continuous.aestronglyMeasurable

/-- Change-of-variables formula for Lebesgue integrating a measurable `[0, ∞]`-valued function
on `OnePoint ℂ` against `toOnePointProb μ`. -/
theorem lintegral_toOnePointProb (μ : ProbabilityMeasure ℂ) {f : OnePoint ℂ → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f x ∂(toOnePointProb μ : Measure (OnePoint ℂ)) =
      ∫⁻ z, f (z : OnePoint ℂ) ∂(μ : Measure ℂ) := by
  rw [coe_toOnePointProb]
  exact lintegral_map hf OnePoint.continuous_coe.measurable

/-- The pushforward map `toOnePointProb : ProbabilityMeasure ℂ → ProbabilityMeasure (OnePoint ℂ)`
is continuous for the topologies of weak convergence. -/
theorem continuous_toOnePointProb :
    Continuous (toOnePointProb : ProbabilityMeasure ℂ → ProbabilityMeasure (OnePoint ℂ)) :=
  ProbabilityMeasure.continuous_map OnePoint.continuous_coe

/-- Weak convergence on `ℂ` implies weak convergence of pushforwards to `OnePoint ℂ`. -/
theorem tendsto_toOnePointProb {ι : Type*} {F : Filter ι} {ν : ι → ProbabilityMeasure ℂ}
    {μ : ProbabilityMeasure ℂ} (h : Tendsto ν F (𝓝 μ)) :
    Tendsto (fun i ↦ toOnePointProb (ν i)) F (𝓝 (toOnePointProb μ)) :=
  (continuous_toOnePointProb.tendsto μ).comp h

private def radialCutoff (R : ℕ) (z : ℂ) : ℝ :=
  max 0 (min 1 ((R : ℝ) + 1 - ‖z‖))

private lemma radialCutoff_nonneg (R : ℕ) (z : ℂ) : 0 ≤ radialCutoff R z :=
  le_max_left _ _

private lemma radialCutoff_le_one (R : ℕ) (z : ℂ) : radialCutoff R z ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma radialCutoff_eq_one_of_mem {R : ℕ} {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) R) : radialCutoff R z = 1 := by
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have hle : (1 : ℝ) ≤ (R : ℝ) + 1 - ‖z‖ := by linarith
  simp [radialCutoff, min_eq_left hle]

private lemma radialCutoff_eq_zero_of_notMem {R : ℕ} {z : ℂ}
    (hz : z ∉ Metric.closedBall (0 : ℂ) ((R : ℝ) + 1)) : radialCutoff R z = 0 := by
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
  have hlt : (R : ℝ) + 1 - ‖z‖ < 0 := by linarith
  have hmin : min (1 : ℝ) ((R : ℝ) + 1 - ‖z‖) ≤ 0 := (min_le_right _ _).trans hlt.le
  simp [radialCutoff, max_eq_left hmin]

private lemma continuous_radialCutoff (R : ℕ) : Continuous (radialCutoff R) := by
  unfold radialCutoff
  fun_prop

private noncomputable def radialCutoffExt (R : ℕ) (f : ℂ → ℝ) (hf : Continuous f) :
    C(OnePoint ℂ, ℝ) where
  toFun := OnePoint.rec 0 fun z ↦ radialCutoff R z * f z
  continuous_toFun := by
    rw [OnePoint.continuous_iff]
    refine ⟨?_, (continuous_radialCutoff R).mul hf⟩
    have hmem : (Metric.closedBall (0 : ℂ) ((R : ℝ) + 1))ᶜ ∈ coclosedCompact ℂ :=
      hasBasis_coclosedCompact.mem_iff.mpr
        ⟨Metric.closedBall (0 : ℂ) ((R : ℝ) + 1),
          ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩, Subset.rfl⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hmem] with z hz
    change 0 = radialCutoff R z * f z
    rw [radialCutoff_eq_zero_of_notMem hz, zero_mul]

private lemma radialCutoffExt_coe (R : ℕ) (f : ℂ → ℝ) (hf : Continuous f) (z : ℂ) :
    radialCutoffExt R f hf (z : OnePoint ℂ) = radialCutoff R z * f z := by
  rfl

private lemma integral_one_sub_radialCutoff_lt (μ : ProbabilityMeasure ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℕ, ∫ z, (1 - radialCutoff R z) ∂(μ : Measure ℂ) < δ := by
  have hmono : Monotone fun R : ℕ ↦ Metric.closedBall (0 : ℂ) R :=
    fun _ _ hmn ↦ Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hmn)
  have htend : Tendsto (fun R : ℕ ↦ (μ : Measure ℂ) (Metric.closedBall (0 : ℂ) R)) atTop
      (𝓝 ((μ : Measure ℂ) Set.univ)) :=
    tendsto_measure_iUnion_atTop hmono |>.trans (by rw [Metric.iUnion_closedBall_nat])
  rw [measure_univ] at htend
  have hreal : Tendsto (fun R : ℕ ↦ (μ : Measure ℂ).real (Metric.closedBall (0 : ℂ) R)) atTop
      (𝓝 1) := by
    have ht : Tendsto (fun R : ℕ ↦ ((μ : Measure ℂ) (Metric.closedBall (0 : ℂ) R)).toReal) atTop
        (𝓝 (1 : ℝ≥0∞).toReal) :=
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp htend
    simpa [Measure.real] using ht
  have hcompl : Tendsto (fun R : ℕ ↦ (μ : Measure ℂ).real (Metric.closedBall (0 : ℂ) R)ᶜ)
      atTop (𝓝 0) := by
    have hsub : Tendsto (fun R : ℕ ↦ 1 - (μ : Measure ℂ).real (Metric.closedBall (0 : ℂ) R))
        atTop (𝓝 (1 - 1)) := tendsto_const_nhds.sub hreal
    rw [sub_self] at hsub
    refine hsub.congr fun R ↦ ?_
    rw [measureReal_compl Metric.isClosed_closedBall.measurableSet, probReal_univ]
  obtain ⟨R, hR⟩ := ((tendsto_order.mp hcompl).2 δ hδ).exists
  refine ⟨R, lt_of_le_of_lt ?_ hR⟩
  have hcut_bcf : ∃ g : ℂ →ᵇ ℝ, ∀ z, g z = 1 - radialCutoff R z := by
    refine ⟨⟨⟨fun z ↦ 1 - radialCutoff R z, continuous_const.sub (continuous_radialCutoff R)⟩,
      1, fun x y ↦ ?_⟩, fun _ ↦ rfl⟩
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [radialCutoff_nonneg R x, radialCutoff_le_one R x,
      radialCutoff_nonneg R y, radialCutoff_le_one R y]
  obtain ⟨g, hg⟩ := hcut_bcf
  have hint_cut : Integrable (fun z ↦ 1 - radialCutoff R z) (μ : Measure ℂ) := by
    simpa only [← hg] using g.integrable (μ : Measure ℂ)
  have hint_ind : Integrable ((Metric.closedBall (0 : ℂ) R)ᶜ.indicator (1 : ℂ → ℝ))
      (μ : Measure ℂ) :=
    (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet.compl).mpr
      integrableOn_const
  calc ∫ z, (1 - radialCutoff R z) ∂(μ : Measure ℂ)
      ≤ ∫ z, (Metric.closedBall (0 : ℂ) R)ᶜ.indicator (1 : ℂ → ℝ) z ∂(μ : Measure ℂ) := by
        refine integral_mono hint_cut hint_ind fun z ↦ ?_
        by_cases hz : z ∈ Metric.closedBall (0 : ℂ) R
        · rw [radialCutoff_eq_one_of_mem hz, sub_self, Set.indicator_of_notMem (by simp [hz])]
        · rw [Set.indicator_of_mem hz, Pi.one_apply]
          linarith [radialCutoff_nonneg R z]
    _ = (μ : Measure ℂ).real (Metric.closedBall (0 : ℂ) R)ᶜ := by
        rw [integral_indicator_one Metric.isClosed_closedBall.measurableSet.compl]

private lemma radialCutoff_integral_sub_abs_le (P : ProbabilityMeasure ℂ) (R : ℕ) (φ : ℂ →ᵇ ℝ) :
    |∫ z, φ z ∂(P : Measure ℂ) - ∫ z, radialCutoff R z * φ z ∂(P : Measure ℂ)| ≤
      (‖φ‖ + 1) * ∫ z, (1 - radialCutoff R z) ∂(P : Measure ℂ) := by
  let g : ℂ →ᵇ ℝ :=
    ⟨⟨fun z ↦ radialCutoff R z * φ z, (continuous_radialCutoff R).mul φ.continuous⟩,
      2 * ‖φ‖, fun x y ↦ by
        rw [Real.dist_eq]
        have hx : |radialCutoff R x * φ x| ≤ ‖φ‖ := by
          rw [abs_mul, abs_of_nonneg (radialCutoff_nonneg R x)]
          calc radialCutoff R x * |φ x| ≤ 1 * ‖φ‖ :=
              mul_le_mul (radialCutoff_le_one R x) (φ.norm_coe_le_norm x) (abs_nonneg _) zero_le_one
            _ = ‖φ‖ := one_mul _
        have hy : |radialCutoff R y * φ y| ≤ ‖φ‖ := by
          rw [abs_mul, abs_of_nonneg (radialCutoff_nonneg R y)]
          calc radialCutoff R y * |φ y| ≤ 1 * ‖φ‖ :=
              mul_le_mul (radialCutoff_le_one R y) (φ.norm_coe_le_norm y) (abs_nonneg _) zero_le_one
            _ = ‖φ‖ := one_mul _
        exact (abs_sub _ _).trans (by linarith)⟩
  let h : ℂ →ᵇ ℝ :=
    ⟨⟨fun z ↦ (‖φ‖ + 1) * (1 - radialCutoff R z),
        continuous_const.mul (continuous_const.sub (continuous_radialCutoff R))⟩,
      ‖φ‖ + 1, fun x y ↦ by
        rw [Real.dist_eq, abs_le]
        have hx0 := radialCutoff_nonneg R x
        have hx1 := radialCutoff_le_one R x
        have hy0 := radialCutoff_nonneg R y
        have hy1 := radialCutoff_le_one R y
        have hM : 0 ≤ ‖φ‖ + 1 := by positivity
        constructor <;> nlinarith⟩
  have hint_φ : Integrable (fun z ↦ φ z) (P : Measure ℂ) := φ.integrable (P : Measure ℂ)
  have hint_g : Integrable (fun z ↦ radialCutoff R z * φ z) (P : Measure ℂ) :=
    g.integrable (P : Measure ℂ)
  have hint_abs : Integrable (fun z ↦ |φ z - radialCutoff R z * φ z|) (P : Measure ℂ) :=
    (hint_φ.sub hint_g).abs
  have hint_h : Integrable (fun z ↦ (‖φ‖ + 1) * (1 - radialCutoff R z)) (P : Measure ℂ) :=
    h.integrable (P : Measure ℂ)
  rw [← integral_sub hint_φ hint_g]
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ z, |φ z - radialCutoff R z * φ z| ∂(P : Measure ℂ)
      ≤ ∫ z, (‖φ‖ + 1) * (1 - radialCutoff R z) ∂(P : Measure ℂ) := by
        refine integral_mono hint_abs hint_h fun z ↦ ?_
        have hfac : φ z - radialCutoff R z * φ z = (1 - radialCutoff R z) * φ z := by ring
        rw [hfac, abs_mul, abs_of_nonneg (sub_nonneg.mpr (radialCutoff_le_one R z)),
          mul_comm (‖φ‖ + 1)]
        have hle : |φ z| ≤ ‖φ‖ + 1 := (φ.norm_coe_le_norm z).trans (by linarith)
        exact mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr (radialCutoff_le_one R z))
    _ = (‖φ‖ + 1) * ∫ z, (1 - radialCutoff R z) ∂(P : Measure ℂ) := integral_const_mul _ _

/-- Weak convergence of pushforwards `toOnePointProb (ν n) → toOnePointProb μ` on the Riemann
sphere `OnePoint ℂ` implies weak convergence `ν n → μ` on `ℂ`. -/
theorem tendsto_of_tendsto_toOnePointProb
    {ν : ℕ → ProbabilityMeasure ℂ} {μ : ProbabilityMeasure ℂ}
    (h : Tendsto (fun n ↦ toOnePointProb (ν n)) atTop (𝓝 (toOnePointProb μ))) :
    Tendsto ν atTop (𝓝 μ) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro φ
  rw [Metric.tendsto_nhds]
  intro ε hε
  set M : ℝ := ‖φ‖ + 1
  have hM : 0 < M := by positivity
  set δ : ℝ := ε / (3 * M)
  have hδ : 0 < δ := by positivity
  obtain ⟨R, hR⟩ := integral_one_sub_radialCutoff_lt μ hδ
  let χ : C(OnePoint ℂ, ℝ) := radialCutoffExt R (fun _ ↦ 1) continuous_const
  let g : C(OnePoint ℂ, ℝ) := radialCutoffExt R φ φ.continuous
  have hlim_χ : Tendsto (fun n ↦ ∫ z, radialCutoff R z ∂(ν n : Measure ℂ)) atTop
      (𝓝 (∫ z, radialCutoff R z ∂(μ : Measure ℂ))) := by
    have hto := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h)
      (BoundedContinuousFunction.mkOfCompact χ)
    have heq (P : ProbabilityMeasure ℂ) :
        ∫ x, (BoundedContinuousFunction.mkOfCompact χ) x
            ∂(toOnePointProb P : Measure (OnePoint ℂ)) =
          ∫ z, radialCutoff R z ∂(P : Measure ℂ) := by
      simp_rw [BoundedContinuousFunction.mkOfCompact_apply]
      rw [integral_toOnePointProb]
      simp [χ, radialCutoffExt_coe]
    simpa only [heq] using hto
  have hlim_sub : Tendsto (fun n ↦ ∫ z, (1 - radialCutoff R z) ∂(ν n : Measure ℂ)) atTop
      (𝓝 (∫ z, (1 - radialCutoff R z) ∂(μ : Measure ℂ))) := by
    have hconst (P : ProbabilityMeasure ℂ) :
        ∫ z, (1 - radialCutoff R z) ∂(P : Measure ℂ) =
          1 - ∫ z, radialCutoff R z ∂(P : Measure ℂ) := by
      let cutBCF : ℂ →ᵇ ℝ :=
        ⟨⟨radialCutoff R, continuous_radialCutoff R⟩, 1, fun x y ↦ by
          rw [Real.dist_eq, abs_le]
          constructor <;> linarith [radialCutoff_nonneg R x, radialCutoff_le_one R x,
            radialCutoff_nonneg R y, radialCutoff_le_one R y]⟩
      change ∫ z, (1 : ℝ) - cutBCF z ∂(P : Measure ℂ) = 1 - ∫ z, cutBCF z ∂(P : Measure ℂ)
      rw [integral_sub (integrable_const _) (cutBCF.integrable (P : Measure ℂ))]
      simp
    simp_rw [hconst]
    exact tendsto_const_nhds.sub hlim_χ
  have hlim_g : Tendsto (fun n ↦ ∫ z, radialCutoff R z * φ z ∂(ν n : Measure ℂ)) atTop
      (𝓝 (∫ z, radialCutoff R z * φ z ∂(μ : Measure ℂ))) := by
    have hto := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h)
      (BoundedContinuousFunction.mkOfCompact g)
    have heq (P : ProbabilityMeasure ℂ) :
        ∫ x, (BoundedContinuousFunction.mkOfCompact g) x
            ∂(toOnePointProb P : Measure (OnePoint ℂ)) =
          ∫ z, radialCutoff R z * φ z ∂(P : Measure ℂ) := by
      simp_rw [BoundedContinuousFunction.mkOfCompact_apply]
      rw [integral_toOnePointProb]
      simp [g, radialCutoffExt_coe]
    simpa only [heq] using hto
  have hev_tail : ∀ᶠ n in atTop, ∫ z, (1 - radialCutoff R z) ∂(ν n : Measure ℂ) < δ :=
    (tendsto_order.mp hlim_sub).2 δ hR
  have hev_g : ∀ᶠ n in atTop,
      |∫ z, radialCutoff R z * φ z ∂(ν n : Measure ℂ) -
          ∫ z, radialCutoff R z * φ z ∂(μ : Measure ℂ)| < ε / 3 := by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hlim_g (ε / 3) (by positivity)
  filter_upwards [hev_tail, hev_g] with n hn_tail hn_g
  have h1 : |∫ z, φ z ∂(ν n : Measure ℂ) - ∫ z, radialCutoff R z * φ z ∂(ν n : Measure ℂ)| <
      ε / 3 := by
    refine (radialCutoff_integral_sub_abs_le (ν n) R φ).trans_lt ?_
    calc M * ∫ z, (1 - radialCutoff R z) ∂(ν n : Measure ℂ)
        < M * δ := mul_lt_mul_of_pos_left hn_tail hM
      _ = ε / 3 := by simp [δ]; field_simp
  have h2 : |∫ z, φ z ∂(μ : Measure ℂ) - ∫ z, radialCutoff R z * φ z ∂(μ : Measure ℂ)| <
      ε / 3 := by
    refine (radialCutoff_integral_sub_abs_le μ R φ).trans_lt ?_
    calc M * ∫ z, (1 - radialCutoff R z) ∂(μ : Measure ℂ)
        < M * δ := mul_lt_mul_of_pos_left hR hM
      _ = ε / 3 := by simp [δ]; field_simp
  rw [Real.dist_eq]
  calc |∫ z, φ z ∂(ν n : Measure ℂ) - ∫ z, φ z ∂(μ : Measure ℂ)|
      ≤ |∫ z, φ z ∂(ν n : Measure ℂ) - ∫ z, radialCutoff R z * φ z ∂(ν n : Measure ℂ)| +
          |∫ z, radialCutoff R z * φ z ∂(ν n : Measure ℂ) -
            ∫ z, radialCutoff R z * φ z ∂(μ : Measure ℂ)| +
          |∫ z, φ z ∂(μ : Measure ℂ) - ∫ z, radialCutoff R z * φ z ∂(μ : Measure ℂ)| := by
        have htri := abs_sub_le (∫ z, φ z ∂(ν n : Measure ℂ))
          (∫ z, radialCutoff R z * φ z ∂(ν n : Measure ℂ))
          (∫ z, φ z ∂(μ : Measure ℂ))
        have htri2 := abs_sub_le (∫ z, radialCutoff R z * φ z ∂(ν n : Measure ℂ))
          (∫ z, radialCutoff R z * φ z ∂(μ : Measure ℂ))
          (∫ z, φ z ∂(μ : Measure ℂ))
        rw [abs_sub_comm (∫ z, radialCutoff R z * φ z ∂(μ : Measure ℂ))
          (∫ z, φ z ∂(μ : Measure ℂ))] at htri2
        linarith
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- Equivalence between weak convergence on `ℂ` and weak convergence of pushforwards to the
Riemann sphere `OnePoint ℂ`. -/
theorem tendsto_iff_tendsto_toOnePointProb
    {ν : ℕ → ProbabilityMeasure ℂ} {μ : ProbabilityMeasure ℂ} :
    Tendsto ν atTop (𝓝 μ) ↔
      Tendsto (fun n ↦ toOnePointProb (ν n)) atTop (𝓝 (toOnePointProb μ)) :=
  ⟨tendsto_toOnePointProb, tendsto_of_tendsto_toOnePointProb⟩

/-- Compactness criterion on the Riemann sphere: if `toOnePointProb μ` is the unique cluster
point of `toOnePointProb ∘ ν` in `ProbabilityMeasure (OnePoint ℂ)`, then `ν` converges weakly to
`μ` on `ℂ`. -/
theorem tendsto_of_forall_mapClusterPt_toOnePointProb_eq
    {ν : ℕ → ProbabilityMeasure ℂ} {μ : ProbabilityMeasure ℂ}
    (h : ∀ η : ProbabilityMeasure (OnePoint ℂ),
      MapClusterPt η atTop (toOnePointProb ∘ ν) → η = toOnePointProb μ) :
    Tendsto ν atTop (𝓝 μ) :=
  tendsto_of_tendsto_toOnePointProb (tendsto_nhds_of_unique_mapClusterPt h)

/-- Subsequential compactness criterion on the Riemann sphere: if every convergent subsequence of
`toOnePointProb ∘ ν` in `ProbabilityMeasure (OnePoint ℂ)` converges to `toOnePointProb μ`, then
`ν` converges weakly to `μ` on `ℂ`. -/
theorem tendsto_of_forall_subseq_toOnePointProb_eq
    {ν : ℕ → ProbabilityMeasure ℂ} {μ : ProbabilityMeasure ℂ}
    (h : ∀ η : ProbabilityMeasure (OnePoint ℂ),
      (∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun k ↦ toOnePointProb (ν (φ k))) atTop (𝓝 η)) →
      η = toOnePointProb μ) :
    Tendsto ν atTop (𝓝 μ) := by
  have _ : TopologicalSpace.PseudoMetrizableSpace (OnePoint ℂ) :=
    OnePoint.homeomorphSphere.isInducing.pseudoMetrizableSpace
  have _ : SecondCountableTopology (OnePoint ℂ) :=
    OnePoint.homeomorphSphere.secondCountableTopology
  refine tendsto_of_forall_mapClusterPt_toOnePointProb_eq fun η hη ↦ ?_
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := hη.tendsto_subseq
  exact h η ⟨φ, hφ_mono, hφ_lim⟩

/-! ### 2. Remark 1.1: Almost sure and in-probability weak convergence equivalences -/

/-- Almost sure weak convergence of random complex probability measures to a deterministic limit
`μ` is equivalent to almost sure convergence of integrals of each real-valued bounded continuous
test function (with no measurability assumption on `ν`). -/
theorem ae_tendsto_probabilityMeasure_iff_forall_boundedContinuous
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ν : ℕ → Ω → ProbabilityMeasure ℂ) (μ : ProbabilityMeasure ℂ) :
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ ν n ω) atTop (𝓝 μ)) ↔
      ∀ φ : ℂ →ᵇ ℝ, ∀ᵐ ω ∂P,
        Tendsto (fun n ↦ ∫ x, φ x ∂(ν n ω : Measure ℂ)) atTop
          (𝓝 (∫ x, φ x ∂(μ : Measure ℂ))) := by
  refine ⟨fun h φ ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h] with ω hω
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hω) φ
  · have _ : SecondCountableTopology (OnePoint ℂ) :=
      OnePoint.homeomorphSphere.secondCountableTopology
    obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense C(OnePoint ℂ, ℝ)
    let coeMap : C(ℂ, OnePoint ℂ) := ⟨(↑), OnePoint.continuous_coe⟩
    have hD_ae : ∀ ψ ∈ D, ∀ᵐ ω ∂P,
        Tendsto (fun n ↦ ∫ x, ψ x ∂(toOnePointProb (ν n ω) : Measure (OnePoint ℂ))) atTop
          (𝓝 (∫ x, ψ x ∂(toOnePointProb μ : Measure (OnePoint ℂ)))) := by
      intro ψ _
      let ψℂ : ℂ →ᵇ ℝ := (BoundedContinuousFunction.mkOfCompact ψ).compContinuous coeMap
      have hψ_eq (Q : ProbabilityMeasure ℂ) :
          ∫ z, ψℂ z ∂(Q : Measure ℂ) =
            ∫ x, ψ x ∂(toOnePointProb Q : Measure (OnePoint ℂ)) := by
        rw [integral_toOnePointProb]
        rfl
      filter_upwards [h ψℂ] with ω hω
      simpa only [hψ_eq] using hω
    filter_upwards [(ae_ball_iff hD_count).mpr hD_ae] with ω hω
    refine tendsto_of_tendsto_toOnePointProb ?_
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨ψ, hψ_ball, hψD⟩ := Metric.dense_iff.mp hD_dense f.toContinuousMap (ε / 3)
      (by positivity)
    have hψ_dist : dist f.toContinuousMap ψ < ε / 3 := by
      simpa [dist_comm] using Metric.mem_ball.mp hψ_ball
    have happrox (η : ProbabilityMeasure (OnePoint ℂ)) :
        |∫ x, f x ∂(η : Measure (OnePoint ℂ)) - ∫ x, ψ x ∂(η : Measure (OnePoint ℂ))| <
          ε / 3 := by
      have hint_f : Integrable (fun x ↦ f x) (η : Measure (OnePoint ℂ)) :=
        f.integrable (η : Measure (OnePoint ℂ))
      have hint_ψ : Integrable (fun x ↦ ψ x) (η : Measure (OnePoint ℂ)) :=
        (BoundedContinuousFunction.mkOfCompact ψ).integrable (η : Measure (OnePoint ℂ))
      rw [← integral_sub hint_f hint_ψ]
      refine (abs_integral_le_integral_abs).trans_lt ?_
      calc ∫ x, |f x - ψ x| ∂(η : Measure (OnePoint ℂ))
          ≤ ∫ _ : OnePoint ℂ, dist f.toContinuousMap ψ ∂(η : Measure (OnePoint ℂ)) := by
            refine integral_mono (hint_f.sub hint_ψ).abs (integrable_const _) fun x ↦ ?_
            rw [← Real.dist_eq]
            exact ContinuousMap.dist_apply_le_dist x
        _ = dist f.toContinuousMap ψ := by simp
        _ < ε / 3 := hψ_dist
    have hlim_ψ : ∀ᶠ n in atTop,
        |∫ x, ψ x ∂(toOnePointProb (ν n ω) : Measure (OnePoint ℂ)) -
            ∫ x, ψ x ∂(toOnePointProb μ : Measure (OnePoint ℂ))| < ε / 3 := by
      simpa [Real.dist_eq] using Metric.tendsto_nhds.mp (hω ψ hψD) (ε / 3) (by positivity)
    filter_upwards [hlim_ψ] with n hn
    rw [Real.dist_eq]
    have h1 := happrox (toOnePointProb (ν n ω))
    have h2 := happrox (toOnePointProb μ)
    have htri := abs_sub_le
      (∫ x, f x ∂(toOnePointProb (ν n ω) : Measure (OnePoint ℂ)))
      (∫ x, ψ x ∂(toOnePointProb (ν n ω) : Measure (OnePoint ℂ)))
      (∫ x, f x ∂(toOnePointProb μ : Measure (OnePoint ℂ)))
    have htri2 := abs_sub_le
      (∫ x, ψ x ∂(toOnePointProb (ν n ω) : Measure (OnePoint ℂ)))
      (∫ x, ψ x ∂(toOnePointProb μ : Measure (OnePoint ℂ)))
      (∫ x, f x ∂(toOnePointProb μ : Measure (OnePoint ℂ)))
    rw [abs_sub_comm (∫ x, ψ x ∂(toOnePointProb μ : Measure (OnePoint ℂ)))
      (∫ x, f x ∂(toOnePointProb μ : Measure (OnePoint ℂ)))] at htri2
    linarith

/-- Complex-valued bounded-continuous test-function form of the almost sure weak convergence
equivalence. -/
theorem ae_tendsto_probabilityMeasure_iff_forall_boundedContinuous_complex
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ν : ℕ → Ω → ProbabilityMeasure ℂ) (μ : ProbabilityMeasure ℂ) :
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ ν n ω) atTop (𝓝 μ)) ↔
      ∀ φ : ℂ →ᵇ ℂ, ∀ᵐ ω ∂P,
        Tendsto (fun n ↦ ∫ x, φ x ∂(ν n ω : Measure ℂ)) atTop
          (𝓝 (∫ x, φ x ∂(μ : Measure ℂ))) := by
  refine ⟨fun h φ ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h] with ω hω
    exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ |>.mp hω) φ
  · rw [ae_tendsto_probabilityMeasure_iff_forall_boundedContinuous]
    intro φ
    let φℂ : ℂ →ᵇ ℂ := φ.comp ((↑) : ℝ → ℂ) Complex.isometry_ofReal.lipschitzWith
    have hint (Q : ProbabilityMeasure ℂ) :
        (∫ x, φℂ x ∂(Q : Measure ℂ)).re = ∫ x, φ x ∂(Q : Measure ℂ) := by
      simpa [φℂ] using (Complex.reCLM.integral_comp_comm (φℂ.integrable (Q : Measure ℂ))).symm
    filter_upwards [h φℂ] with ω hω
    have hre : Tendsto (fun n ↦ (∫ x, φℂ x ∂(ν n ω : Measure ℂ)).re) atTop
        (𝓝 (∫ x, φℂ x ∂(μ : Measure ℂ)).re) :=
      (Complex.continuous_re.tendsto _).comp hω
    simpa only [hint] using hre

/-- Equivalence between convergence in measure with respect to the Lévy–Prokhorov metric on
`ProbabilityMeasure ℂ` (to a deterministic limit `μ`) and convergence in probability to `0` of
the complement of every neighborhood of `μ` in the weak topology. -/
theorem tendstoInMeasure_levyProkhorov_iff_nhds
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : ℕ → Ω → ProbabilityMeasure ℂ) (μ : ProbabilityMeasure ℂ) :
    TendstoInMeasure P (fun n ω ↦ LevyProkhorov.ofMeasure (f n ω)) atTop
        (fun _ ↦ LevyProkhorov.ofMeasure μ) ↔
      ∀ U ∈ 𝓝 μ, Tendsto (fun n ↦ P {ω | f n ω ∉ U}) atTop (𝓝 0) := by
  rw [tendstoInMeasure_iff_dist]
  refine ⟨fun h U hU ↦ ?_, fun h ε hε ↦ ?_⟩
  · have hpre : LevyProkhorov.toMeasure ⁻¹' U ∈ 𝓝 (LevyProkhorov.ofMeasure μ) :=
      (LevyProkhorov.continuous_toMeasure_probabilityMeasure.tendsto
        (LevyProkhorov.ofMeasure μ)) hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
      (fun _ ↦ zero_le) (fun n ↦ measure_mono fun ω hω ↦ ?_)
    change ε ≤ dist (LevyProkhorov.ofMeasure (f n ω)) (LevyProkhorov.ofMeasure μ)
    by_contra hlt
    rw [not_le] at hlt
    exact hω (hball hlt)
  · let U : Set (ProbabilityMeasure ℂ) :=
      LevyProkhorov.ofMeasure ⁻¹' Metric.ball (LevyProkhorov.ofMeasure μ) ε
    have hU : U ∈ 𝓝 μ :=
      (LevyProkhorov.continuous_ofMeasure_probabilityMeasure.tendsto μ)
        (Metric.ball_mem_nhds _ hε)
    simpa [U, not_lt, mem_preimage, Metric.mem_ball] using h U hU

/-- Equivalence between convergence in measure for the `LevyProkhorov` wrapper and the direct
`levyProkhorovDist` tail condition. -/
theorem tendstoInMeasure_levyProkhorov_iff_levyProkhorovDist
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : ℕ → Ω → ProbabilityMeasure ℂ) (μ : ProbabilityMeasure ℂ) :
    TendstoInMeasure P (fun n ω ↦ LevyProkhorov.ofMeasure (f n ω)) atTop
        (fun _ ↦ LevyProkhorov.ofMeasure μ) ↔
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n ↦ P {ω | ε ≤ levyProkhorovDist (f n ω : Measure ℂ) (μ : Measure ℂ)})
          atTop (𝓝 0) := by
  rw [tendstoInMeasure_iff_dist]
  simp_rw [LevyProkhorov.dist_probabilityMeasure_def]

private lemma dist_toWeakDualBCNN_eq_dist_integral (η μ : ProbabilityMeasure ℂ)
    (f : ℂ →ᵇ ℝ≥0) :
    dist (η.toWeakDualBCNN f) (μ.toWeakDualBCNN f) =
      dist (∫ x, ((f x : ℝ≥0) : ℝ) ∂(η : Measure ℂ))
        (∫ x, ((f x : ℝ≥0) : ℝ) ∂(μ : Measure ℂ)) := by
  rw [NNReal.dist_eq, Real.dist_eq]
  have hcoe (Q : ProbabilityMeasure ℂ) :
      ((Q.toWeakDualBCNN f : ℝ≥0) : ℝ) = ∫ x, ((f x : ℝ≥0) : ℝ) ∂(Q : Measure ℂ) := by
    change (∫⁻ x, (f x : ℝ≥0∞) ∂(Q : Measure ℂ)).toReal = _
    exact BoundedContinuousFunction.toReal_lintegral_coe_eq_integral f (Q : Measure ℂ)
  rw [hcoe η, hcoe μ]

/-- Neighborhood formulation of the in-probability weak convergence equivalence for bounded
continuous real-valued test functions (no measurability assumption on `ν`). -/
theorem tendstoInProbability_iff_forall_boundedContinuous_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ν : ℕ → Ω → ProbabilityMeasure ℂ) (μ : ProbabilityMeasure ℂ) :
    (∀ U ∈ 𝓝 μ, Tendsto (fun n ↦ P {ω | ν n ω ∉ U}) atTop (𝓝 0)) ↔
      ∀ φ : ℂ →ᵇ ℝ,
        TendstoInMeasure P (fun n ω ↦ ∫ x, φ x ∂(ν n ω : Measure ℂ)) atTop
          (fun _ ↦ ∫ x, φ x ∂(μ : Measure ℂ)) := by
  refine ⟨fun h φ ↦ ?_, fun h U hU ↦ ?_⟩
  · rw [tendstoInMeasure_iff_dist]
    intro ε hε
    let U : Set (ProbabilityMeasure ℂ) :=
      (fun η : ProbabilityMeasure ℂ ↦ ∫ x, φ x ∂(η : Measure ℂ)) ⁻¹'
        Metric.ball (∫ x, φ x ∂(μ : Measure ℂ)) ε
    have hU : U ∈ 𝓝 μ :=
      ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction φ).tendsto μ)
        (Metric.ball_mem_nhds _ hε)
    simpa [U, not_lt, mem_preimage, Metric.mem_ball] using h U hU
  · let Φ : ProbabilityMeasure ℂ → ((ℂ →ᵇ ℝ≥0) → ℝ≥0) := fun η f ↦ η.toWeakDualBCNN f
    have hΦ : IsInducing Φ :=
      (IsInducing.mk (f := fun φ : WeakDual ℝ≥0 (ℂ →ᵇ ℝ≥0) ↦ (φ : (ℂ →ᵇ ℝ≥0) → ℝ≥0)) rfl).comp <|
        (IsInducing.mk (f := FiniteMeasure.toWeakDualBCNN (Ω := ℂ)) rfl).comp <|
        (ProbabilityMeasure.toFiniteMeasure_isEmbedding ℂ).isInducing
    rw [hΦ.nhds_eq_comap, mem_comap] at hU
    obtain ⟨W, hW, hWU⟩ := hU
    obtain ⟨W₀, hW₀_sub, hW₀_open, hW₀_mem⟩ := mem_nhds_iff.mp hW
    obtain ⟨J, u, hu, hpi_sub⟩ := isOpen_pi_iff.mp hW₀_open _ hW₀_mem
    have hδ_ex : ∀ f ∈ J, ∃ δ : ℝ, 0 < δ ∧ Metric.ball (Φ μ f) δ ⊆ u f := fun f hf ↦
      Metric.mem_nhds_iff.mp ((hu f hf).1.mem_nhds (hu f hf).2)
    choose δ hδ_pos hδ_sub using hδ_ex
    let fℝ (f : ℂ →ᵇ ℝ≥0) : ℂ →ᵇ ℝ :=
      f.comp ((↑) : ℝ≥0 → ℝ) NNReal.isometry_coe.lipschitzWith
    have hsub : ∀ n, {ω | ν n ω ∉ U} ⊆
        ⋃ f ∈ J, {ω | ∃ hf : f ∈ J,
          δ f hf ≤ dist (∫ x, fℝ f x ∂(ν n ω : Measure ℂ))
            (∫ x, fℝ f x ∂(μ : Measure ℂ))} := by
      intro n ω hω
      have hnotW : Φ (ν n ω) ∉ W := fun hmem ↦ hω (hWU hmem)
      have hnotpi : Φ (ν n ω) ∉ (J : Set (ℂ →ᵇ ℝ≥0)).pi u :=
        fun hmem ↦ hnotW (hW₀_sub (hpi_sub hmem))
      simp only [Set.mem_pi, Finset.mem_coe, not_forall] at hnotpi
      obtain ⟨f, hf, hnotu⟩ := hnotpi
      refine Set.mem_iUnion₂.mpr ⟨f, hf, ⟨hf, ?_⟩⟩
      have hnotball : Φ (ν n ω) f ∉ Metric.ball (Φ μ f) (δ f hf) :=
        fun hmem ↦ hnotu (hδ_sub f hf hmem)
      rw [Metric.mem_ball, not_lt] at hnotball
      change δ f hf ≤ dist ((ν n ω).toWeakDualBCNN f) (μ.toWeakDualBCNN f) at hnotball
      rw [dist_toWeakDualBCNN_eq_dist_integral] at hnotball
      exact hnotball
    have hterm : ∀ f ∈ J, Tendsto (fun n ↦ P {ω | ∃ hf : f ∈ J,
        δ f hf ≤ dist (∫ x, fℝ f x ∂(ν n ω : Measure ℂ))
          (∫ x, fℝ f x ∂(μ : Measure ℂ))}) atTop (𝓝 0) := by
      intro f hf
      have hlim := (tendstoInMeasure_iff_dist.mp (h (fℝ f))) (δ f hf) (hδ_pos f hf)
      refine hlim.congr fun n ↦ ?_
      congr 1
      ext ω
      simp [hf]
    have hsum : Tendsto (fun n ↦ ∑ f ∈ J, P {ω | ∃ hf : f ∈ J,
        δ f hf ≤ dist (∫ x, fℝ f x ∂(ν n ω : Measure ℂ))
          (∫ x, fℝ f x ∂(μ : Measure ℂ))}) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum J hterm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ zero_le) (fun n ↦ (measure_mono (hsub n)).trans (measure_biUnion_finset_le _ _))

/-- Complex-valued bounded continuous test-function neighborhood formulation of the in-probability
weak convergence equivalence (no measurability assumption on `ν`). -/
theorem tendstoInProbability_iff_forall_boundedContinuous_tendstoInMeasure_complex
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ν : ℕ → Ω → ProbabilityMeasure ℂ) (μ : ProbabilityMeasure ℂ) :
    (∀ U ∈ 𝓝 μ, Tendsto (fun n ↦ P {ω | ν n ω ∉ U}) atTop (𝓝 0)) ↔
      ∀ φ : ℂ →ᵇ ℂ,
        TendstoInMeasure P (fun n ω ↦ ∫ x, φ x ∂(ν n ω : Measure ℂ)) atTop
          (fun _ ↦ ∫ x, φ x ∂(μ : Measure ℂ)) := by
  refine ⟨fun h φ ↦ ?_, fun h ↦ ?_⟩
  · rw [tendstoInMeasure_iff_dist]
    intro ε hε
    have hcont : Continuous fun η : ProbabilityMeasure ℂ ↦ ∫ x, φ x ∂(η : Measure ℂ) := by
      have hre : Continuous fun η : ProbabilityMeasure ℂ ↦
          ∫ x, (φ x).re ∂(η : Measure ℂ) :=
        ProbabilityMeasure.continuous_integral_boundedContinuousFunction
          (φ.comp RCLike.re RCLike.lipschitzWith_re)
      have him : Continuous fun η : ProbabilityMeasure ℂ ↦
          ∫ x, (φ x).im ∂(η : Measure ℂ) :=
        ProbabilityMeasure.continuous_integral_boundedContinuousFunction
          (φ.comp RCLike.im RCLike.lipschitzWith_im)
      have hsum : (fun η : ProbabilityMeasure ℂ ↦ ∫ x, φ x ∂(η : Measure ℂ)) =
          fun η : ProbabilityMeasure ℂ ↦ ((∫ x, (φ x).re ∂(η : Measure ℂ) : ℝ) : ℂ) +
            ((∫ x, (φ x).im ∂(η : Measure ℂ) : ℝ) : ℂ) * Complex.I := by
        funext η
        exact (integral_re_add_im (φ.integrable (η : Measure ℂ))).symm
      rw [hsum]
      exact (Complex.continuous_ofReal.comp hre).add
        ((Complex.continuous_ofReal.comp him).mul continuous_const)
    let U : Set (ProbabilityMeasure ℂ) :=
      (fun η : ProbabilityMeasure ℂ ↦ ∫ x, φ x ∂(η : Measure ℂ)) ⁻¹'
        Metric.ball (∫ x, φ x ∂(μ : Measure ℂ)) ε
    have hU : U ∈ 𝓝 μ := (hcont.tendsto μ) (Metric.ball_mem_nhds _ hε)
    simpa [U, not_lt, mem_preimage, Metric.mem_ball] using h U hU
  · rw [tendstoInProbability_iff_forall_boundedContinuous_tendstoInMeasure]
    intro φ
    let φℂ : ℂ →ᵇ ℂ := φ.comp ((↑) : ℝ → ℂ) Complex.isometry_ofReal.lipschitzWith
    have hint (Q : ProbabilityMeasure ℂ) :
        ∫ x, φℂ x ∂(Q : Measure ℂ) = ((∫ x, φ x ∂(Q : Measure ℂ) : ℝ) : ℂ) := by
      simpa [φℂ] using Complex.ofRealCLM.integral_comp_comm (φ.integrable (Q : Measure ℂ))
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    have hlim := (tendstoInMeasure_iff_dist.mp (h φℂ)) ε hε
    refine hlim.congr fun n ↦ ?_
    congr 1
    ext ω
    simp only [hint, Complex.isometry_ofReal.dist_eq]

/-- Lévy–Prokhorov formulation of the in-probability weak convergence equivalence: convergence in
probability of random complex probability measures to a deterministic limit `μ` is equivalent to
convergence in probability of integrals of every real-valued bounded continuous test function. -/
theorem tendstoInProbability_probabilityMeasure_iff_forall_boundedContinuous
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ν : ℕ → Ω → ProbabilityMeasure ℂ) (μ : ProbabilityMeasure ℂ) :
    TendstoInMeasure P (fun n ω ↦ LevyProkhorov.ofMeasure (ν n ω)) atTop
        (fun _ ↦ LevyProkhorov.ofMeasure μ) ↔
      ∀ φ : ℂ →ᵇ ℝ,
        TendstoInMeasure P (fun n ω ↦ ∫ x, φ x ∂(ν n ω : Measure ℂ)) atTop
          (fun _ ↦ ∫ x, φ x ∂(μ : Measure ℂ)) :=
  (tendstoInMeasure_levyProkhorov_iff_nhds P ν μ).trans
    (tendstoInProbability_iff_forall_boundedContinuous_tendstoInMeasure P ν μ)

/-- Complex-valued bounded continuous test-function Lévy–Prokhorov formulation of the
in-probability weak convergence equivalence. -/
theorem tendstoInProbability_probabilityMeasure_iff_forall_boundedContinuous_complex
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ν : ℕ → Ω → ProbabilityMeasure ℂ) (μ : ProbabilityMeasure ℂ) :
    TendstoInMeasure P (fun n ω ↦ LevyProkhorov.ofMeasure (ν n ω)) atTop
        (fun _ ↦ LevyProkhorov.ofMeasure μ) ↔
      ∀ φ : ℂ →ᵇ ℂ,
        TendstoInMeasure P (fun n ω ↦ ∫ x, φ x ∂(ν n ω : Measure ℂ)) atTop
          (fun _ ↦ ∫ x, φ x ∂(μ : Measure ℂ)) :=
  (tendstoInMeasure_levyProkhorov_iff_nhds P ν μ).trans
    (tendstoInProbability_iff_forall_boundedContinuous_tendstoInMeasure_complex P ν μ)

end Papers.arxiv_2301_06973
