module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Hegland, Conrad J. Burden, and
   Zbigniew Stachurski, "Computing expected moments of the Rényi parking problem on the circle",
   arXiv:2301.12115 (2023-01-28), https://arxiv.org/abs/2301.12115. Original paper copyright (c)
   2023 Markus Hegland, Conrad J. Burden, and Zbigniew Stachurski, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Papers.arxiv_2301_12115.BlockVolterra
public import Papers.arxiv_2301_12115.IntegralEquations

import PaperLib.Analysis.SpecialFunctions.ComplexSinc
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Block Volterra Regularity and Circular Disk Accretion Moments

Connects the expected moment functions `u₁(x)`, `u₂(x)`, and `u₃(x)` to the block lower-triangular
delayed Volterra equation framework of Section 4, proves their continuity on `[1, ∞)` and piecewise
`C^∞` smoothness (together with the boundary discontinuities of `u₁` and `u₂` at `x = 1`), and
establishes all Section 5 moment formulas for unit-diameter disks accreting onto a central
unit-diameter disk.

## Main declarations

- `Papers.arxiv_2301_12115.countForcing`, `Papers.arxiv_2301_12115.vectorForcing`,
  `Papers.arxiv_2301_12115.pairCosForcing`: right-hand side forcing functions placing `u₁`, `u₂`,
  and `u₃` into the delayed Volterra form `u = ℒ u + g`.
- `Papers.arxiv_2301_12115.isDelayedVolterraSol_expectedRenyiCount`,
  `Papers.arxiv_2301_12115.isDelayedVolterraSol_expectedRenyiVectorSum`,
  `Papers.arxiv_2301_12115.isDelayedVolterraSol_expectedRenyiPairCosSum`: verification that `u₁`,
  `u₂`, and `u₃` solve their respective block lower-triangular delayed Volterra equations.
- `Papers.arxiv_2301_12115.continuousOn_expectedRenyiCount_Ici_one`,
  `Papers.arxiv_2301_12115.continuousOn_expectedRenyiVectorSum_Ici_one`,
  `Papers.arxiv_2301_12115.continuousOn_expectedRenyiPairCosSum_Icc_one_two`: continuity on
  `[1, ∞)` for `u₁` and `u₂` (and on `[1, 2]` for `u₃`), plus piecewise `C^∞` smoothness on
  `[0, 1)` and on every integer block `[k, k + 1]` (`k ≥ 1`)
  (`contDiffOn_expectedRenyiCount_Ico_zero_one`, `contDiffOn_expectedRenyiCount_Icc`,
  `contDiffOn_expectedRenyiCount_Icc_one_two`, `contDiffOn_expectedRenyiCount_Icc_two_three`,
  `contDiffOn_expectedRenyiVectorSum_Ico_zero_one`, `contDiffOn_expectedRenyiVectorSum_Icc`),
  closed-form evaluation `expectedRenyiVectorSum_eq_of_mem_Icc_one_two` on `[1, 2]`, and the
  boundary counterexamples `not_continuousOn_expectedRenyiCount_Icc_zero_one`,
  `not_contDiffOn_expectedRenyiCount_Icc_zero_one`,
  `not_continuousOn_expectedRenyiVectorSum_Icc_zero_one`, and
  `not_contDiffOn_expectedRenyiVectorSum_Icc_zero_one` at `x = 1`.
- `Papers.arxiv_2301_12115.circleTotalDiskCount`,
  `Papers.arxiv_2301_12115.circleCenterSum`,
  `Papers.arxiv_2301_12115.circleMeanSquareShift`: total attached disk count `1 + K(1, 6)`,
  centre vector sum `(1, 0)ᵀ + F(1, 6)`, and squared shift `I = ‖(1, 0)ᵀ + F(1, 6)‖²`.
- `Papers.arxiv_2301_12115.expected_circleTotalDiskCount`,
  `Papers.arxiv_2301_12115.expected_circleCenterSum`,
  `Papers.arxiv_2301_12115.expected_circleCenterSum_zero`,
  `Papers.arxiv_2301_12115.expected_circleCenterSum_one`,
  `Papers.arxiv_2301_12115.circleMeanSquareShift_eq`,
  `Papers.arxiv_2301_12115.expected_circleMeanSquareShift`: all exact Section 5 expectations and
  the reflection-symmetry vanishing `(𝔼[(1, 0)ᵀ + F(1, 6)])₁ = 0`.
- `Papers.arxiv_2301_12115.saturated_circleDiskAccretion`: pathwise disjointness and maximality
  (saturation) of the attached unit-diameter disks around the central disk.

## Source correspondence

- `main.tex` (arXiv:2301.12115v2):
  - Section 4 (Equation (14), lines 326–357): `countForcing`,
    `vectorForcing`, `pairCosForcing`, `isDelayedVolterraSol_expectedRenyiCount`,
    `isDelayedVolterraSol_expectedRenyiVectorSum`, `isDelayedVolterraSol_expectedRenyiPairCosSum`,
    `continuousOn_expectedRenyiCount_Ici_one`, `continuousOn_expectedRenyiVectorSum_Ici_one`,
    `contDiffOn_expectedRenyiCount_Ico_zero_one`, `contDiffOn_expectedRenyiCount_Icc`,
    `contDiffOn_expectedRenyiCount_Icc_one_two`, `contDiffOn_expectedRenyiCount_Icc_two_three`,
    `contDiffOn_expectedRenyiVectorSum_Ico_zero_one`, `contDiffOn_expectedRenyiVectorSum_Icc`,
    `expectedRenyiVectorSum_eq_of_mem_Icc_one_two`.
  - Section 5 (lines 370–394): `circleTotalDiskCount`,
    `circleCenterSum`, `circleMeanSquareShift`, `expected_circleTotalDiskCount`,
    `expected_circleCenterSum`, `expected_circleCenterSum_zero`, `expected_circleCenterSum_one`,
    `circleMeanSquareShift_eq`, `expected_circleMeanSquareShift`,
    `saturated_circleDiskAccretion`.

## Formalization notes

- Section 4 (line 353) states that a solution `u` to `u = ℒ u + g` vanishing on `[0, 1)` is `C^∞`
  on every closed interval `[j - 1, j]` for `j = 1, 2, …`. For `j = 1` (`[0, 1]`), `u₁(x) = 0` and
  `u₂(x) = 0` on `[0, 1)` while `u₁(1) = 1` and `u₂(1) = (1, 0)ᵀ`, so `u₁` and `u₂` are `C^∞` on
  `[0, 1)` (`contDiffOn_expectedRenyiCount_Ico_zero_one`,
  `contDiffOn_expectedRenyiVectorSum_Ico_zero_one`) but discontinuous and non-`C^∞` on `[0, 1]`
  (`not_continuousOn_expectedRenyiCount_Icc_zero_one`,
  `not_contDiffOn_expectedRenyiCount_Icc_zero_one`,
  `not_continuousOn_expectedRenyiVectorSum_Icc_zero_one`,
  `not_contDiffOn_expectedRenyiVectorSum_Icc_zero_one`).
-/

public section

namespace Papers.arxiv_2301_12115

open Filter MeasureTheory Set
open scoped Topology

/-! ### 1. Section 4 Delayed Volterra Realizations and Regularity -/

/-- Forcing term `g₁(x)` for `u₁(x) = 𝔼[K(0, x)]`: `0` for `x < 1` and `1` for `x ≥ 1`. -/
@[expose] noncomputable def countForcing (x : ℝ) : ℝ :=
  if 1 ≤ x then 1 else 0

/-- Definitional unfolding of `countForcing`. -/
theorem countForcing_def (x : ℝ) : countForcing x = if 1 ≤ x then 1 else 0 := rfl

@[simp]
theorem countForcing_of_lt_one {x : ℝ} (hx : x < 1) : countForcing x = 0 := by
  rw [countForcing_def, ite_eq_right (not_le.mpr hx)]

@[simp]
theorem countForcing_of_one_le {x : ℝ} (hx : 1 ≤ x) : countForcing x = 1 := by
  rw [countForcing_def, ite_eq_left hx]

/-- Forcing term `g₂(x)` for `u₂(x) = 𝔼[F(0, x)]`: `0` for `x < 1`, `v(0)` at `x = 1`, and
`(1 / (x - 1)) ∫_0^{x - 1} v(y) dy` for `x > 1`. -/
@[expose] noncomputable def vectorForcing (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if 1 < x then (1 / (x - 1)) • ∫ y in (0 : ℝ)..(x - 1), circleVec y
  else if x = 1 then circleBaseVec else 0

/-- Definitional unfolding of `vectorForcing`. -/
theorem vectorForcing_def (x : ℝ) :
    vectorForcing x =
      if 1 < x then (1 / (x - 1)) • ∫ y in (0 : ℝ)..(x - 1), circleVec y
      else if x = 1 then circleBaseVec else 0 := rfl

@[simp]
theorem vectorForcing_of_lt_one {x : ℝ} (hx : x < 1) : vectorForcing x = 0 := by
  rw [vectorForcing_def, ite_eq_right (not_lt.mpr hx.le), ite_eq_right hx.ne]

@[simp]
theorem vectorForcing_one : vectorForcing 1 = circleBaseVec := by
  rw [vectorForcing_def, ite_eq_right (lt_irrefl 1), ite_eq_left rfl]

theorem vectorForcing_of_one_lt {x : ℝ} (hx : 1 < x) :
    vectorForcing x = (1 / (x - 1)) • ∫ y in (0 : ℝ)..(x - 1), circleVec y := by
  rw [vectorForcing_def, ite_eq_left hx]

/-- Forcing term for `u₃(x) = 𝔼[E₂(0, x)]`: `0` for `x ≤ 1` and `pairCosSourceTerm x` for
`x > 1`. -/
@[expose] noncomputable def pairCosForcing (x : ℝ) : ℝ :=
  if 1 < x then pairCosSourceTerm x else 0

/-- Definitional unfolding of `pairCosForcing`. -/
theorem pairCosForcing_def (x : ℝ) :
    pairCosForcing x = if 1 < x then pairCosSourceTerm x else 0 := rfl

@[simp]
theorem pairCosForcing_of_le_one {x : ℝ} (hx : x ≤ 1) : pairCosForcing x = 0 := by
  rw [pairCosForcing_def, ite_eq_right (not_lt.mpr hx)]

theorem pairCosForcing_of_one_lt {x : ℝ} (hx : 1 < x) :
    pairCosForcing x = pairCosSourceTerm x := by
  rw [pairCosForcing_def, ite_eq_left hx]

/-- `expectedRenyiCount` (`u₁`) solves the scalar delayed Volterra equation with kernel `M = 2`
and forcing `countForcing` (Section 4 lines 331–341). -/
theorem isDelayedVolterraSol_expectedRenyiCount :
    IsDelayedVolterraSol (scalarVolterraKernel ℝ) countForcing expectedRenyiCount := by
  refine ⟨fun x hx ↦ expectedRenyiCount_of_lt_one hx, fun x hx ↦ ?_, fun x _ ↦ ?_⟩
  · rcases eq_or_lt_of_le hx with rfl | hgt
    · simp
    · rw [delayedVolterraOp_of_one_lt _ _ hgt, expectedRenyiCount_integral_eq hgt,
        countForcing_of_one_le hgt.le]
      have hcongr : ∫ y in (0 : ℝ)..(x - 1), scalarVolterraKernel ℝ x y (expectedRenyiCount y) =
          (2 : ℝ) * ∫ y in (0 : ℝ)..(x - 1), expectedRenyiCount y := by
        simp_rw [scalarVolterraKernel_apply, smul_eq_mul]
        exact intervalIntegral.integral_const_mul 2 expectedRenyiCount
      rw [hcongr, smul_eq_mul]
      ring
  · simp_rw [scalarVolterraKernel_apply, smul_eq_mul]
    exact (intervalIntegrable_expectedRenyiCount (x - 1)).const_mul 2

private lemma intervalIntegrable_shift_expectedRenyiVectorSum {x : ℝ} (hx : 1 < x) :
    IntervalIntegrable
      (fun y ↦ shiftVolterraKernel (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
        circleRot x y (expectedRenyiVectorSum y))
      volume 0 (x - 1) := by
  simp_rw [shiftVolterraKernel_apply, ContinuousLinearMap.id_apply]
  have h1 := intervalIntegrable_expectedRenyiVectorSum (x - 1)
  have hmeas_u : Measurable expectedRenyiVectorSum := by
    have hm : Measurable fun p : ℝ × (ℕ → ℝ) ↦ renyiVectorSum 0 p.1 p.2 :=
      measurable_renyiVectorSum_uncurry.comp
        (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
    exact hm.stronglyMeasurable.integral_prod_right.measurable
  have hmeas : Measurable fun y : ℝ ↦ circleRot (x - y) (expectedRenyiVectorSum y) :=
    contDiff_circleRot_uncurry.continuous.measurable.comp
      ((measurable_const.sub measurable_id).prodMk hmeas_u)
  have h2 : IntervalIntegrable
      (fun y ↦ circleRot (x - y) (expectedRenyiVectorSum y)) volume 0 (x - 1) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc 0 (x - 1))) := by
      rw [isFiniteMeasure_iff, Measure.restrict_apply_univ, Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    refine Integrable.of_bound hmeas.aestronglyMeasurable (Nat.floor (x - 1) : ℝ) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [norm_circleRot]
    exact (norm_expectedRenyiVectorSum_le_floor y).trans
      (Nat.cast_le.mpr (Nat.floor_mono hy.2))
  exact h1.add h2

/-- `expectedRenyiVectorSum` (`u₂`) solves the vector delayed Volterra equation with kernel
`M(x, y) = I + Q(x - y)` and forcing `vectorForcing` (Section 4 lines 331–340). -/
theorem isDelayedVolterraSol_expectedRenyiVectorSum :
    IsDelayedVolterraSol
      (shiftVolterraKernel (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) circleRot)
      vectorForcing expectedRenyiVectorSum := by
  refine ⟨fun x hx ↦ expectedRenyiVectorSum_of_lt_one hx, fun x hx ↦ ?_,
    fun _ hx ↦ intervalIntegrable_shift_expectedRenyiVectorSum hx⟩
  rcases eq_or_lt_of_le hx with rfl | hgt
  · simp
  · rw [delayedVolterraOp_of_one_lt _ _ hgt, expectedRenyiVectorSum_integral_eq hgt,
      vectorForcing_of_one_lt hgt, ← smul_add]
    congr 1
    have hi1 : IntervalIntegrable
        (fun y ↦ expectedRenyiVectorSum y + circleRot (x - y) (expectedRenyiVectorSum y))
        volume 0 (x - 1) := by
      simpa [shiftVolterraKernel_apply, ContinuousLinearMap.id_apply] using
        intervalIntegrable_shift_expectedRenyiVectorSum hgt
    have hi2 : IntervalIntegrable circleVec volume 0 (x - 1) :=
      continuous_circleVec.intervalIntegrable 0 (x - 1)
    exact intervalIntegral.integral_add hi1 hi2

/-- `expectedRenyiPairCosSum` (`u₃`) solves the scalar delayed Volterra equation with kernel `M = 2`
and forcing `pairCosForcing` (Section 4 lines 331–341). -/
theorem isDelayedVolterraSol_expectedRenyiPairCosSum :
    IsDelayedVolterraSol (scalarVolterraKernel ℝ) pairCosForcing expectedRenyiPairCosSum := by
  refine ⟨fun x hx ↦ expectedRenyiPairCosSum_of_lt_one hx, fun x hx ↦ ?_, fun x _ ↦ ?_⟩
  · rcases eq_or_lt_of_le hx with rfl | hgt
    · simp
    · rw [delayedVolterraOp_of_one_lt _ _ hgt, expectedRenyiPairCosSum_integral_eq hgt,
        pairCosForcing_of_one_lt hgt]
      have hcongr :
          ∫ y in (0 : ℝ)..(x - 1), scalarVolterraKernel ℝ x y (expectedRenyiPairCosSum y) =
            (2 : ℝ) * ∫ y in (0 : ℝ)..(x - 1), expectedRenyiPairCosSum y := by
        simp_rw [scalarVolterraKernel_apply, smul_eq_mul]
        exact intervalIntegral.integral_const_mul 2 expectedRenyiPairCosSum
      rw [hcongr, smul_eq_mul]
      ring
  · simp_rw [scalarVolterraKernel_apply, smul_eq_mul]
    exact (intervalIntegrable_expectedRenyiPairCosSum (x - 1)).const_mul 2

/-- Continuity of `u₁(x) = 𝔼[K(0, x)]` on `[1, ∞)` (Section 4 line 353). -/
theorem continuousOn_expectedRenyiCount_Ici_one :
    ContinuousOn expectedRenyiCount (Set.Ici 1) := by
  refine isDelayedVolterraSol_continuousOn_Ici_one isDelayedVolterraSol_expectedRenyiCount ?_
    (continuous_scalarVolterraKernel ℝ)
  exact continuousOn_const.congr fun _ hx ↦ countForcing_of_one_le hx

private lemma continuousOn_vectorForcing_Ici_one :
    ContinuousOn vectorForcing (Set.Ici 1) := by
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hgt
  · rw [ContinuousWithinAt, vectorForcing_one, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hcont0 : ContinuousAt circleVec 0 := continuous_circleVec.continuousAt
    rw [Metric.continuousAt_iff] at hcont0
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont0 (ε / 2) (half_pos hε)
    refine ⟨δ, hδ_pos, fun y hy hy_dist ↦ ?_⟩
    rcases eq_or_lt_of_le hy with rfl | hy_gt
    · simpa [vectorForcing_one] using hε
    · rw [vectorForcing_of_one_lt hy_gt, dist_eq_norm]
      have hy1_pos : 0 < y - 1 := by linarith
      have hy1_lt : y - 1 < δ := by
        rw [Real.dist_eq, abs_of_pos hy1_pos] at hy_dist
        exact hy_dist
      have havg : (1 / (y - 1)) • ∫ t in (0 : ℝ)..(y - 1), circleVec t - circleBaseVec =
          (1 / (y - 1)) • (∫ t in (0 : ℝ)..(y - 1), circleVec t) - circleBaseVec := by
        rw [intervalIntegral.integral_sub (continuous_circleVec.intervalIntegrable 0 (y - 1))
          intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_sub,
          smul_smul, one_div_mul_cancel hy1_pos.ne', one_smul]
      rw [← havg, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hbound : ‖∫ t in (0 : ℝ)..(y - 1), circleVec t - circleBaseVec‖ ≤
          (ε / 2) * |y - 1 - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
        rw [Set.uIoc_of_le hy1_pos.le] at ht
        have ht_dist : dist t 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
          linarith [ht.2]
        have htd := hδ ht_dist
        rw [dist_eq_norm, circleVec_zero] at htd
        exact htd.le
      rw [sub_zero, abs_of_pos hy1_pos] at hbound
      calc
        1 / (y - 1) * ‖∫ t in (0 : ℝ)..(y - 1), circleVec t - circleBaseVec‖ ≤
            1 / (y - 1) * ((ε / 2) * (y - 1)) := by gcongr
        _ = ε / 2 := by field_simp [hy1_pos.ne']
        _ < ε := half_lt_self hε
  · have hopen : Set.Ioi (1 : ℝ) ∈ 𝓝 x := isOpen_Ioi.mem_nhds hgt
    have hinv_cont : ContinuousOn (fun z : ℝ ↦ (1 : ℝ) / (z - 1)) (Set.Ioi 1) :=
      continuousOn_const.div (continuous_id.sub continuous_const).continuousOn
        fun z hz ↦ by linarith [Set.mem_Ioi.mp hz]
    have hint_cont :
        ContinuousOn (fun z : ℝ ↦ ∫ y in (0 : ℝ)..(z - 1), circleVec y) (Set.Ioi 1) := by
      have hint_all : ∀ a b : ℝ, IntervalIntegrable circleVec volume a b := fun a b ↦
        continuous_circleVec.intervalIntegrable a b
      have hprim := intervalIntegral.continuous_primitive hint_all 0
      exact (hprim.comp (continuous_id.sub continuous_const)).continuousOn
    have hcont_Ioi : ContinuousOn
        (fun z : ℝ ↦ (1 / (z - 1)) • ∫ y in (0 : ℝ)..(z - 1), circleVec y) (Set.Ioi 1) :=
      hinv_cont.smul hint_cont
    have hcat : ContinuousAt vectorForcing x :=
      (hcont_Ioi.continuousAt hopen).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem hopen fun z hz ↦ vectorForcing_of_one_lt (Set.mem_Ioi.mp hz))
    exact hcat.continuousWithinAt

/-- Continuity of `u₂(x) = 𝔼[F(0, x)]` on `[1, ∞)` (Section 4 line 353). -/
theorem continuousOn_expectedRenyiVectorSum_Ici_one :
    ContinuousOn expectedRenyiVectorSum (Set.Ici 1) :=
  isDelayedVolterraSol_continuousOn_Ici_one isDelayedVolterraSol_expectedRenyiVectorSum
    continuousOn_vectorForcing_Ici_one (continuous_shiftVolterraKernel _ continuous_circleRot)

/-- Continuity of `u₃(x) = 𝔼[E₂(0, x)]` on `[1, 2]` (where `u₃(x) = 0`). -/
theorem continuousOn_expectedRenyiPairCosSum_Icc_one_two :
    ContinuousOn expectedRenyiPairCosSum (Set.Icc 1 2) :=
  continuousOn_const.congr fun _ hx ↦ expectedRenyiPairCosSum_eq_zero_of_le_two hx.2

/-- Piecewise `C^∞` smoothness of `u₁(x)` on `[0, 1)` (block `j = 1`, Section 4 line 353). -/
theorem contDiffOn_expectedRenyiCount_Ico_zero_one :
    ContDiffOn ℝ ⊤ expectedRenyiCount (Set.Ico 0 1) :=
  isDelayedVolterraSol_contDiffOn_Ico_zero_one isDelayedVolterraSol_expectedRenyiCount

private lemma tendsto_one_sub_one_div_add_two :
    Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝[Set.Icc 0 1] 1) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, .of_forall fun n ↦ ?_⟩
  · have ht1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)
      refine h.congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      push_cast
      ring_nf
    have ht := tendsto_const_nhds (x := (1 : ℝ)).sub ht1
    simpa using ht
  · have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hle : 1 / ((n : ℝ) + 2) ≤ 1 := by
      rw [div_le_one hpos]
      linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
    exact ⟨by linarith, by linarith [show 0 < 1 / ((n : ℝ) + 2) by positivity]⟩

/-- Boundary counterexample at `j = 1` (`[0, 1]`): `u₁(x)` jumps from `0` on `[0, 1)` to `1` at
`x = 1`, so `u₁` is not continuous (and hence not `C^∞`) on the closed interval `[0, 1]`. -/
theorem not_continuousOn_expectedRenyiCount_Icc_zero_one :
    ¬ ContinuousOn expectedRenyiCount (Set.Icc 0 1) := by
  intro hcont
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hcomp := (hcont 1 h1).tendsto.comp tendsto_one_sub_one_div_add_two
  have hev : (expectedRenyiCount ∘ fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) = fun _ ↦ (0 : ℝ) := by
    funext n
    dsimp only [Function.comp_apply]
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    exact expectedRenyiCount_of_lt_one (by linarith)
  have h0 : Tendsto (expectedRenyiCount ∘ fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    rw [hev]
    exact tendsto_const_nhds
  rw [expectedRenyiCount_one] at hcomp
  exact zero_ne_one (tendsto_nhds_unique h0 hcomp)

/-- Boundary counterexample at `j = 1` (`[0, 1]`): `u₁` is not `C^∞` on `[0, 1]` because of its
jump discontinuity at `x = 1` (Section 4 line 353). -/
theorem not_contDiffOn_expectedRenyiCount_Icc_zero_one :
    ¬ ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) expectedRenyiCount (Set.Icc 0 1) :=
  fun h ↦ not_continuousOn_expectedRenyiCount_Icc_zero_one h.continuousOn

/-- Piecewise `C^∞` smoothness of `u₁(x) = 𝔼[K(0, x)]` on every closed integer block `[k, k + 1]`
for `k ≥ 1` (blocks `j = k + 1 ≥ 2`, Section 4 line 353). -/
theorem contDiffOn_expectedRenyiCount_Icc {k : ℕ} (hk : 1 ≤ k) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) expectedRenyiCount (Set.Icc (k : ℝ) (k + 1 : ℝ)) :=
  isDelayedVolterraSol_contDiffOn_Icc isDelayedVolterraSol_expectedRenyiCount
    (contDiffOn_const.congr fun _ hx ↦ countForcing_of_one_le hx)
    ((contDiff_scalarVolterraKernel ℝ).of_le le_top) hk

/-- `C^∞` smoothness of `u₁(x)` on `[1, 2]` (block `j = 2`, Section 4 line 353). -/
theorem contDiffOn_expectedRenyiCount_Icc_one_two :
    ContDiffOn ℝ ⊤ expectedRenyiCount (Set.Icc 1 2) :=
  contDiffOn_const.congr fun _ hx ↦ expectedRenyiCount_eq_one_of_mem_Icc hx

/-- `C^∞` smoothness of `u₁(x)` on `[2, 3]` (block `j = 3`, Section 4 line 353). -/
theorem contDiffOn_expectedRenyiCount_Icc_two_three :
    ContDiffOn ℝ ⊤ expectedRenyiCount (Set.Icc 2 3) := by
  have hsmooth : ContDiffOn ℝ ⊤ (fun x : ℝ ↦ (3 * x - 5) / (x - 1)) (Set.Icc 2 3) :=
    ((contDiffOn_const.mul contDiffOn_id).sub contDiffOn_const).div
      (contDiffOn_id.sub contDiffOn_const) fun x hx ↦ by linarith [hx.1]
  exact hsmooth.congr fun _ hx ↦ expectedRenyiCount_eq_of_mem_Icc_two_three hx

private lemma circleVec_eq_cos_smul_add_sin_smul (y : ℝ) :
    circleVec y =
      Real.cos (Real.pi * y / 3) • circleBaseVec +
        Real.sin (Real.pi * y / 3) • circleRot (3 / 2) circleBaseVec := by
  have hhalf : Real.pi * (3 / 2 : ℝ) / 3 = Real.pi / 2 := by ring
  ext i
  fin_cases i <;> simp [circleVec_apply_zero, circleVec_apply_one, hhalf]

private lemma vectorForcing_eq_sinc_on_Ici_one {x : ℝ} (hx : 1 ≤ x) :
    vectorForcing x =
      Real.sinc (Real.pi * (x - 1) / 3) • circleBaseVec +
        (Real.sin (Real.pi * (x - 1) / 6) * Real.sinc (Real.pi * (x - 1) / 6)) •
          circleRot (3 / 2) circleBaseVec := by
  rcases eq_or_lt_of_le hx with rfl | hgt
  · simp [vectorForcing_one]
  · rw [vectorForcing_of_one_lt hgt]
    have ht_pos : 0 < x - 1 := sub_pos.mpr hgt
    have hcos_i : IntervalIntegrable (fun y : ℝ ↦ Real.cos (Real.pi * y / 3)) volume 0 (x - 1) :=
      (Real.continuous_cos.comp
        ((continuous_const.mul continuous_id).div_const 3)).intervalIntegrable 0 (x - 1)
    have hsin_i : IntervalIntegrable (fun y : ℝ ↦ Real.sin (Real.pi * y / 3)) volume 0 (x - 1) :=
      (Real.continuous_sin.comp
        ((continuous_const.mul continuous_id).div_const 3)).intervalIntegrable 0 (x - 1)
    have hint_vec : ∫ y in (0 : ℝ)..(x - 1), circleVec y =
        (∫ y in (0 : ℝ)..(x - 1), Real.cos (Real.pi * y / 3)) • circleBaseVec +
          (∫ y in (0 : ℝ)..(x - 1), Real.sin (Real.pi * y / 3)) •
            circleRot (3 / 2) circleBaseVec := by
      simp_rw [circleVec_eq_cos_smul_add_sin_smul]
      have hcos_v : IntervalIntegrable (fun y : ℝ ↦ Real.cos (Real.pi * y / 3) • circleBaseVec)
          volume 0 (x - 1) :=
        ((Real.continuous_cos.comp
          ((continuous_const.mul continuous_id).div_const 3)).smul
          continuous_const).intervalIntegrable 0 (x - 1)
      have hsin_v : IntervalIntegrable
          (fun y : ℝ ↦ Real.sin (Real.pi * y / 3) • circleRot (3 / 2) circleBaseVec)
          volume 0 (x - 1) :=
        ((Real.continuous_sin.comp
          ((continuous_const.mul continuous_id).div_const 3)).smul
          continuous_const).intervalIntegrable 0 (x - 1)
      rw [intervalIntegral.integral_add hcos_v hsin_v,
        intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const]
    have hcos_int : ∫ y in (0 : ℝ)..(x - 1), Real.cos (Real.pi * y / 3) =
        (3 / Real.pi) * Real.sin (Real.pi * (x - 1) / 3) := by
      have hd : ∀ y ∈ Set.uIcc (0 : ℝ) (x - 1),
          HasDerivAt (fun t : ℝ ↦ (3 / Real.pi) * Real.sin (Real.pi * t / 3))
            (Real.cos (Real.pi * y / 3)) y := by
        intro y _
        have h1 : HasDerivAt (fun t : ℝ ↦ Real.pi * t / 3) (Real.pi / 3) y := by
          simpa using ((hasDerivAt_id y).const_mul Real.pi).div_const 3
        have h2 := ((Real.hasDerivAt_sin (Real.pi * y / 3)).comp y h1).const_mul (3 / Real.pi)
        exact h2.congr_deriv (by field_simp [Real.pi_ne_zero])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcos_i]
      simp
    have hsin_int : ∫ y in (0 : ℝ)..(x - 1), Real.sin (Real.pi * y / 3) =
        (3 / Real.pi) * (1 - Real.cos (Real.pi * (x - 1) / 3)) := by
      have hd : ∀ y ∈ Set.uIcc (0 : ℝ) (x - 1),
          HasDerivAt (fun t : ℝ ↦ -(3 / Real.pi) * Real.cos (Real.pi * t / 3))
            (Real.sin (Real.pi * y / 3)) y := by
        intro y _
        have h1 : HasDerivAt (fun t : ℝ ↦ Real.pi * t / 3) (Real.pi / 3) y := by
          simpa using ((hasDerivAt_id y).const_mul Real.pi).div_const 3
        have h2 := ((Real.hasDerivAt_cos (Real.pi * y / 3)).comp y h1).const_mul (-(3 / Real.pi))
        exact h2.congr_deriv (by field_simp [Real.pi_ne_zero])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hsin_i]
      simp
      ring
    rw [hint_vec, hcos_int, hsin_int, smul_add, smul_smul, smul_smul]
    congr 2
    · have harg : Real.pi * (x - 1) / 3 ≠ 0 := by positivity
      rw [Real.sinc_of_ne_zero harg]
      field_simp [Real.pi_ne_zero, ht_pos.ne']
    · have harg6 : Real.pi * (x - 1) / 6 ≠ 0 := by positivity
      have hdouble : Real.pi * (x - 1) / 3 = 2 * (Real.pi * (x - 1) / 6) := by ring
      rw [Real.sinc_of_ne_zero harg6, hdouble, Real.cos_two_mul]
      have hpythag : 1 - (2 * Real.cos (Real.pi * (x - 1) / 6) ^ 2 - 1) =
          2 * Real.sin (Real.pi * (x - 1) / 6) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (Real.pi * (x - 1) / 6)]
      rw [hpythag]
      field_simp [Real.pi_ne_zero, ht_pos.ne']
      ring

/-- Closed-form evaluation of `u₂(x) = 𝔼[F(0, x)]` on `[1, 2]` in terms of `Real.sinc` and
trigonometric functions (Section 4 line 357). -/
theorem expectedRenyiVectorSum_eq_of_mem_Icc_one_two {x : ℝ} (hx : x ∈ Set.Icc 1 2) :
    expectedRenyiVectorSum x =
      Real.sinc (Real.pi * (x - 1) / 3) • circleBaseVec +
        (Real.sin (Real.pi * (x - 1) / 6) * Real.sinc (Real.pi * (x - 1) / 6)) •
          circleRot (3 / 2) circleBaseVec := by
  rw [isDelayedVolterraSol_eq_on_Icc_one_two isDelayedVolterraSol_expectedRenyiVectorSum hx]
  exact vectorForcing_eq_sinc_on_Ici_one hx.1

private lemma contDiffOn_vectorForcing_Ici_one :
    ContDiffOn ℝ ⊤ vectorForcing (Set.Ici 1) := by
  have hlin3 : ContDiff ℝ ⊤ (fun x : ℝ ↦ Real.pi * (x - 1) / 3) :=
    (contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const 3
  have hlin6 : ContDiff ℝ ⊤ (fun x : ℝ ↦ Real.pi * (x - 1) / 6) :=
    (contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const 6
  have hsmooth : ContDiff ℝ ⊤ (fun x : ℝ ↦
      Real.sinc (Real.pi * (x - 1) / 3) • circleBaseVec +
        (Real.sin (Real.pi * (x - 1) / 6) * Real.sinc (Real.pi * (x - 1) / 6)) •
          circleRot (3 / 2) circleBaseVec) :=
    ((PaperLib.Real.contDiff_sinc.comp hlin3).smul contDiff_const).add
      (((Real.contDiff_sin.comp hlin6).mul
        (PaperLib.Real.contDiff_sinc.comp hlin6)).smul contDiff_const)
  exact hsmooth.contDiffOn.congr fun _ hx ↦ vectorForcing_eq_sinc_on_Ici_one hx

/-- `C^∞` smoothness of `u₂(x) = 𝔼[F(0, x)]` on `[0, 1)` (block `j = 1`, Section 4 line 353). -/
theorem contDiffOn_expectedRenyiVectorSum_Ico_zero_one :
    ContDiffOn ℝ ⊤ expectedRenyiVectorSum (Set.Ico 0 1) :=
  isDelayedVolterraSol_contDiffOn_Ico_zero_one isDelayedVolterraSol_expectedRenyiVectorSum

/-- Boundary counterexample at `j = 1` (`[0, 1]`): `u₂(x)` jumps from `0` on `[0, 1)` to
`v(0) = (1, 0)ᵀ` at `x = 1`, so `u₂` is not continuous on `[0, 1]` (Section 4 line 353). -/
theorem not_continuousOn_expectedRenyiVectorSum_Icc_zero_one :
    ¬ ContinuousOn expectedRenyiVectorSum (Set.Icc 0 1) := by
  intro hcont
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hcomp := (hcont 1 h1).tendsto.comp tendsto_one_sub_one_div_add_two
  have hev : (expectedRenyiVectorSum ∘ fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) =
      fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2)) := by
    funext n
    dsimp only [Function.comp_apply]
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    exact expectedRenyiVectorSum_of_lt_one (by linarith)
  have h0 : Tendsto (expectedRenyiVectorSum ∘ fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    rw [hev]
    exact tendsto_const_nhds
  rw [expectedRenyiVectorSum_one] at hcomp
  have hzero : (0 : EuclideanSpace ℝ (Fin 2)) = circleBaseVec := tendsto_nhds_unique h0 hcomp
  have h00 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hzero
  simp at h00

/-- Boundary counterexample at `j = 1` (`[0, 1]`): `u₂` is not `C^∞` on `[0, 1]` because of its
jump discontinuity at `x = 1` (Section 4 line 353). -/
theorem not_contDiffOn_expectedRenyiVectorSum_Icc_zero_one :
    ¬ ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) expectedRenyiVectorSum (Set.Icc 0 1) :=
  fun h ↦ not_continuousOn_expectedRenyiVectorSum_Icc_zero_one h.continuousOn

/-- Piecewise `C^∞` smoothness of `u₂(x) = 𝔼[F(0, x)]` on every closed integer block `[k, k + 1]`
for `k ≥ 1` (Section 4 line 353). -/
theorem contDiffOn_expectedRenyiVectorSum_Icc {k : ℕ} (hk : 1 ≤ k) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) expectedRenyiVectorSum (Set.Icc (k : ℝ) (k + 1 : ℝ)) :=
  isDelayedVolterraSol_contDiffOn_Icc isDelayedVolterraSol_expectedRenyiVectorSum
    (contDiffOn_vectorForcing_Ici_one.of_le le_top)
    ((contDiff_shiftVolterraKernel _ contDiff_circleRot).of_le le_top) hk

/-! ### 2. Section 5 Circular Disk Accretion Moments -/

/-- Total number of attached unit-diameter disks `1 + K(1, 6)` conditional on the initial disk
being centred at `v(0) = (1, 0)ᵀ` (Section 5 line 372). -/
@[expose] noncomputable def circleTotalDiskCount (ω : ℕ → ℝ) : ℕ :=
  1 + renyiCount 1 6 ω

/-- Definitional unfolding of `circleTotalDiskCount`. -/
theorem circleTotalDiskCount_def (ω : ℕ → ℝ) :
    circleTotalDiskCount ω = 1 + renyiCount 1 6 ω := rfl

/-- Vector sum of centres `(1, 0)ᵀ + F(1, 6)` of all attached unit-diameter disks conditional on
the initial disk being centred at `(1, 0)ᵀ` (Section 5 lines 376–378). -/
@[expose] noncomputable def circleCenterSum (ω : ℕ → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  circleBaseVec + renyiVectorSum 1 6 ω

/-- Definitional unfolding of `circleCenterSum`. -/
theorem circleCenterSum_def (ω : ℕ → ℝ) :
    circleCenterSum ω = circleBaseVec + renyiVectorSum 1 6 ω := rfl

/-- Squared norm shift `I := ‖(1, 0)ᵀ + F(1, 6)‖²` of the sum of centres of the attached disks
(Section 5 lines 384–386). -/
@[expose] noncomputable def circleMeanSquareShift (ω : ℕ → ℝ) : ℝ :=
  ‖circleBaseVec + renyiVectorSum 1 6 ω‖ ^ 2

/-- Definitional unfolding of `circleMeanSquareShift`. -/
theorem circleMeanSquareShift_def (ω : ℕ → ℝ) :
    circleMeanSquareShift ω = ‖circleBaseVec + renyiVectorSum 1 6 ω‖ ^ 2 := rfl

/-- **Section 5 Expected Total Disk Count** (line 374): `𝔼[1 + K(1, 6)] = 1 + u₁(5)`. -/
theorem expected_circleTotalDiskCount :
    ∫ ω, (circleTotalDiskCount ω : ℝ) ∂renyiSampleMeasure = 1 + expectedRenyiCount 5 := by
  simp_rw [circleTotalDiskCount_def, Nat.cast_add, Nat.cast_one]
  rw [integral_add (integrable_const _) (integrable_renyiCount_real 1 6),
    integral_const, integral_renyiCount_eq_expectedRenyiCount 1 6]
  norm_num

/-- **Section 5 Expected Vector Sum of Disk Centres** (lines 378–380):
`𝔼[(1, 0)ᵀ + F(1, 6)] = (1, 0)ᵀ + Q(1) u₂(5)`. -/
theorem expected_circleCenterSum :
    ∫ ω, circleCenterSum ω ∂renyiSampleMeasure =
      circleBaseVec + circleRot 1 (expectedRenyiVectorSum 5) := by
  simp_rw [circleCenterSum_def]
  rw [integral_add (integrable_const _) (integrable_renyiVectorSum 1 6),
    integral_const, integral_renyiVectorSum_eq_circleRot_expected 1 6]
  norm_num

/-- Horizontal component of `𝔼[(1, 0)ᵀ + F(1, 6)]` (lines 380–381):
`1 + cos(π / 3) (u₂(5))₀ - sin(π / 3) (u₂(5))₁`. -/
theorem expected_circleCenterSum_zero :
    (∫ ω, circleCenterSum ω ∂renyiSampleMeasure) 0 =
      1 + Real.cos (Real.pi / 3) * (expectedRenyiVectorSum 5) 0 -
        Real.sin (Real.pi / 3) * (expectedRenyiVectorSum 5) 1 := by
  rw [expected_circleCenterSum]
  simp [circleRot_apply_zero]
  ring

/-- **Section 5 Symmetry Vanishing** (line 383): the second component of the expected vector sum
of attached disk centres vanishes identically: `(𝔼[(1, 0)ᵀ + F(1, 6)])₁ = 0`. -/
theorem expected_circleCenterSum_one :
    (∫ ω, circleCenterSum ω ∂renyiSampleMeasure) 1 = 0 := by
  rw [expected_circleCenterSum, PiLp.add_apply, circleBaseVec_one, zero_add,
    circleRot_one_expectedRenyiVectorSum_five_one]

/-- Pathwise expansion of the squared shift `I` (lines 386–388):
`I = 1 + 2 (cos(π / 3) (F(0, 5))₀ - sin(π / 3) (F(0, 5))₁) + L²(0, 5)`. -/
theorem circleMeanSquareShift_eq (ω : ℕ → ℝ) :
    circleMeanSquareShift ω =
      1 + 2 * (Real.cos (Real.pi / 3) * (renyiVectorSum 0 5 ω) 0 -
        Real.sin (Real.pi / 3) * (renyiVectorSum 0 5 ω) 1) + renyiNormSq 0 5 ω := by
  have h16 : renyiVectorSum 1 6 ω = circleRot 1 (renyiVectorSum 0 5 ω) := by
    simpa [show (1 : ℝ) + 5 = 6 by norm_num] using renyiVectorSum_add_right 1 5 ω
  rw [circleMeanSquareShift_def, norm_add_sq_real, norm_circleBaseVec, one_pow, h16,
    inner_circleBaseVec_circleRot_one, norm_circleRot, ← renyiNormSq_def]

/-- **Section 5 Expected Mean Square Shift** (lines 390–393): using Proposition 2,
`𝔼[I] = 1 + 2 (cos(π / 3) (u₂(5))₀ - sin(π / 3) (u₂(5))₁) + u₁(5) + 2 u₃(5)`. -/
theorem expected_circleMeanSquareShift :
    ∫ ω, circleMeanSquareShift ω ∂renyiSampleMeasure =
      1 + 2 * (Real.cos (Real.pi / 3) * (expectedRenyiVectorSum 5) 0 -
        Real.sin (Real.pi / 3) * (expectedRenyiVectorSum 5) 1) +
        expectedRenyiCount 5 + 2 * expectedRenyiPairCosSum 5 := by
  simp_rw [circleMeanSquareShift_eq, renyiNormSq_eq_count_add_two_mul_pairCosSum, ← add_assoc]
  have hF0 : Integrable (fun ω ↦ (renyiVectorSum 0 5 ω) 0) renyiSampleMeasure :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).integrable_comp (integrable_renyiVectorSum 0 5)
  have hF1 : Integrable (fun ω ↦ (renyiVectorSum 0 5 ω) 1) renyiSampleMeasure :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).integrable_comp (integrable_renyiVectorSum 0 5)
  have hlin : Integrable (fun ω ↦
      1 + 2 * (Real.cos (Real.pi / 3) * (renyiVectorSum 0 5 ω) 0 -
        Real.sin (Real.pi / 3) * (renyiVectorSum 0 5 ω) 1)) renyiSampleMeasure :=
    (integrable_const _).add
      (((hF0.const_mul (Real.cos (Real.pi / 3))).sub
        (hF1.const_mul (Real.sin (Real.pi / 3)))).const_mul 2)
  have hK := integrable_renyiCount_real 0 5
  have hE := (integrable_renyiPairCosSum 0 5).const_mul 2
  rw [integral_add (f := fun ω ↦ 1 + 2 * (Real.cos (Real.pi / 3) * (renyiVectorSum 0 5 ω) 0 -
        Real.sin (Real.pi / 3) * (renyiVectorSum 0 5 ω) 1) + (renyiCount 0 5 ω : ℝ))
      (g := fun ω ↦ 2 * renyiPairCosSum 0 5 ω) (hlin.add hK) hE,
    integral_add (f := fun ω ↦ 1 + 2 * (Real.cos (Real.pi / 3) * (renyiVectorSum 0 5 ω) 0 -
        Real.sin (Real.pi / 3) * (renyiVectorSum 0 5 ω) 1))
      (g := fun ω ↦ (renyiCount 0 5 ω : ℝ)) hlin hK,
    integral_add (f := fun _ ↦ (1 : ℝ))
      (g := fun ω ↦ 2 * (Real.cos (Real.pi / 3) * (renyiVectorSum 0 5 ω) 0 -
        Real.sin (Real.pi / 3) * (renyiVectorSum 0 5 ω) 1))
      (integrable_const _) (((hF0.const_mul (Real.cos (Real.pi / 3))).sub
        (hF1.const_mul (Real.sin (Real.pi / 3)))).const_mul 2),
    integral_const, integral_const_mul,
    integral_sub (hF0.const_mul (Real.cos (Real.pi / 3)))
      (hF1.const_mul (Real.sin (Real.pi / 3))),
    integral_const_mul, integral_const_mul, integral_const_mul,
    ← expectedRenyiCount_def, ← expectedRenyiPairCosSum_def]
  have hp0 : ∫ ω, (renyiVectorSum 0 5 ω) 0 ∂renyiSampleMeasure = (expectedRenyiVectorSum 5) 0 := by
    rw [expectedRenyiVectorSum_def]
    change ∫ ω, (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) (renyiVectorSum 0 5 ω)
        ∂renyiSampleMeasure =
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0)
        (∫ ω, renyiVectorSum 0 5 ω ∂renyiSampleMeasure)
    exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).integral_comp_comm
      (integrable_renyiVectorSum 0 5)
  have hp1 : ∫ ω, (renyiVectorSum 0 5 ω) 1 ∂renyiSampleMeasure = (expectedRenyiVectorSum 5) 1 := by
    rw [expectedRenyiVectorSum_def]
    change ∫ ω, (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) (renyiVectorSum 0 5 ω)
        ∂renyiSampleMeasure =
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)
        (∫ ω, renyiVectorSum 0 5 ω ∂renyiSampleMeasure)
    exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).integral_comp_comm
      (integrable_renyiVectorSum 0 5)
  rw [hp0, hp1]
  norm_num

/-- Pathwise circular disk packing saturation: for every sample `ω : ℕ → ℝ`, the open
unit-diameter disks at `circleBaseVec` and `circleVec y` (`y ∈ renyiFinset 1 6 ω`) are disjoint
from the central disk `unitDiamDisk 0`, pairwise disjoint from one another, and maximal among all
unit-diameter disks centred on the unit circle (`circleVec z` for `z ∈ [0, 6)`). -/
theorem saturated_circleDiskAccretion (ω : ℕ → ℝ) :
    (∀ y ∈ renyiFinset 1 6 ω, Disjoint (unitDiamDisk 0) (unitDiamDisk (circleVec y)) ∧
      Disjoint (unitDiamDisk (circleVec y)) (unitDiamDisk circleBaseVec)) ∧
    (renyiFinset 1 6 ω : Set ℝ).PairwiseDisjoint (fun y ↦ unitDiamDisk (circleVec y)) ∧
    (∀ z ∈ Set.Ico (0 : ℝ) 6,
      ¬ Disjoint (unitDiamDisk (circleVec z)) (unitDiamDisk circleBaseVec) ∨
        ∃ y ∈ renyiFinset 1 6 ω,
          ¬ Disjoint (unitDiamDisk (circleVec z)) (unitDiamDisk (circleVec y))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    have hy15 : y ∈ Set.Icc 1 5 := by
      have hsub := renyiFinset_subset_Icc 1 6 ω hy
      exact ⟨hsub.1, by linarith [hsub.2]⟩
    have hy06 : y ∈ Set.Ico 0 6 := ⟨by linarith [hy15.1], by linarith [hy15.2]⟩
    refine ⟨disjoint_central_unitDiamDisk_of_mem_sphere (circleVec_mem_sphere y), ?_⟩
    rw [← circleVec_zero]
    exact (disjoint_unitDiamDisk_circleVec_zero_iff hy06).mpr hy15
  · intro y₁ hy₁ y₂ hy₂ hne
    have hy₁' : y₁ ∈ Set.Icc 1 5 := by
      have h := renyiFinset_subset_Icc 1 6 ω hy₁; exact ⟨h.1, by linarith [h.2]⟩
    have hy₂' : y₂ ∈ Set.Icc 1 5 := by
      have h := renyiFinset_subset_Icc 1 6 ω hy₂; exact ⟨h.1, by linarith [h.2]⟩
    dsimp only [Function.onFun]
    rw [disjoint_unitDiamDisk_circleVec_iff_disjoint_Ico hy₁' hy₂',
      ← carInterval_def, ← carInterval_def]
    exact pairwiseDisjoint_carInterval_renyiFinset 1 6 ω hy₁ hy₂ hne
  · intro z hz
    by_cases hz15 : z ∈ Set.Icc 1 5
    · right
      obtain ⟨y, hy, hnot⟩ :=
        exists_mem_renyiFinset_not_disjoint_carInterval (a := 1) (b := 6)
          ⟨hz15.1, by linarith [hz15.2]⟩ ω
      have hy15 : y ∈ Set.Icc 1 5 := by
        have h := renyiFinset_subset_Icc 1 6 ω hy; exact ⟨h.1, by linarith [h.2]⟩
      refine ⟨y, hy, ?_⟩
      rw [disjoint_unitDiamDisk_circleVec_iff_disjoint_Ico hz15 hy15,
        ← carInterval_def, ← carInterval_def]
      exact hnot
    · left
      rw [← circleVec_zero, disjoint_unitDiamDisk_circleVec_zero_iff hz]
      exact hz15

/-- Non-vacuity check: on the concrete sequence `ω₀ = 0`, `renyiFinset 1 6 ω₀` produces a maximal
collection of pairwise-disjoint open unit-diameter disks touching the central disk at
`circleBaseVec` and `circleVec y` (`y ∈ renyiFinset 1 6 ω₀`), with at least two attached disks. -/
theorem nonvacuity_circleDiskAccretion :
    let ω₀ : ℕ → ℝ := fun _ ↦ 0
    2 ≤ circleTotalDiskCount ω₀ ∧
      (∀ y ∈ renyiFinset 1 6 ω₀, Disjoint (unitDiamDisk 0) (unitDiamDisk (circleVec y)) ∧
        Disjoint (unitDiamDisk (circleVec y)) (unitDiamDisk circleBaseVec)) ∧
      (renyiFinset 1 6 ω₀ : Set ℝ).PairwiseDisjoint
        (fun y ↦ unitDiamDisk (circleVec y)) := by
  intro ω₀
  obtain ⟨h1, h2, _⟩ := saturated_circleDiskAccretion ω₀
  refine ⟨?_, h1, h2⟩
  obtain ⟨y, hy, _⟩ :=
    exists_mem_renyiFinset_not_disjoint_carInterval (a := 1) (b := 6) ⟨le_rfl, by norm_num⟩ ω₀
  have hpos : 0 < (renyiFinset 1 6 ω₀).card := Finset.card_pos.mpr ⟨y, hy⟩
  rw [circleTotalDiskCount_def, renyiCount_def]
  omega

end Papers.arxiv_2301_12115
