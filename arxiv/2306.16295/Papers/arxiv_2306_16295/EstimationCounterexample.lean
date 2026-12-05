module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alejandro Cholaquidis, Leonardo Moreno, and Beatriz Pateiro-López, "On standardness: estimation of
the standardness constant and decidability aspects" (earlier version: "On standardness and the
non-estimability of certain functionals of a set"), arXiv:2306.16295,
https://arxiv.org/abs/2306.16295. Original paper copyright (c) 2023-2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2306_16295/README.md. -/

public import Papers.arxiv_2306_16295.Estimation
public import Papers.arxiv_2306_16295.Standardness

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Measure.Support

/-!
# Sharpness Counterexample to the Literal Rate Condition in Theorem `th:esti`

Formalization of the sharpness counterexample showing that the literal shifted bias hypothesis
$\beta_n \Omega(r_n^{1 + \gamma}) \to 0$ ($\gamma > 0$) in Theorem `th:esti` (line 376 of
`arxiv_13_09_24.tex`, `arXiv:2306.16295`) does not suffice for
$\beta_n |\hat{\Upsilon}_n - \Upsilon(S, \nu)| \to 0$ almost surely:

- On the compact interval $S = [0, 1] \subseteq \mathbb{R}^1$ equipped with the probability
  measure $\nu$ of linear density $f(x) = \frac{2}{3}(1 + x)$, condition `(H1)` holds,
  $\Upsilon(S, \nu) = 1 / 3$, and the boundary discrepancy satisfies $\Omega(r) = r / 6$ for all
  $r \in (0, 1 / 2]$.
- Taking $r_n = (n + 1)^{-1/6}$, $\beta_n = (n + 1)^{1/4}$, and $\gamma = 1$, we have
  $r_n \to 0^+$, $\beta_n \to \infty$, $\beta_n \Omega(r_n^{1 + \gamma}) =
  \frac{1}{6}(n + 1)^{-1/12} \to 0$, and $n r_n^2 / (\beta_n^2 \log n) \to \infty$, while both
  $\beta_n \Omega(r_n) = \frac{1}{6}(n + 1)^{1/12} \to \infty$ and
  $\beta_n |\hat{\Upsilon}_n - \Upsilon(S, \nu)| \to \infty$ almost surely.

## Main declarations

- `Papers.arxiv_2306_16295.exists_literal_thEsti_rate_divergence`: counterexample demonstrating
  almost-sure divergence of the scaled plug-in error under the unshifted
  $\beta_n \Omega(r_n^{1 + \gamma}) \to 0$ condition.

## Source correspondence

From `arxiv_13_09_24.tex`:
- Section 4, Theorem `th:esti` (line 376):
  `Papers.arxiv_2306_16295.exists_literal_thEsti_rate_divergence`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_16295

open Asymptotics EuclideanGeometry Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

section CounterexampleHelpers

private def euclFinOneEquiv : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun x := EuclideanSpace.single 0 x
  map_add' x y := by ext i; fin_cases i; simp
  map_smul' c x := by ext i; fin_cases i; simp
  invFun v := v 0
  left_inv x := by simp
  right_inv v := by ext i; fin_cases i; simp
  norm_map' x := by simp

private lemma volume_image_euclFinOneEquiv {A : Set ℝ} (hA : MeasurableSet A) :
    volume (euclFinOneEquiv '' A) = volume A := by
  have hpre : euclFinOneEquiv '' A = euclFinOneEquiv.symm ⁻¹' A := by
    ext v
    exact ⟨fun ⟨x, hx, heq⟩ ↦ heq ▸ by simpa using hx,
      fun hv ↦ ⟨euclFinOneEquiv.symm v, hv, euclFinOneEquiv.apply_symm_apply v⟩⟩
  rw [hpre, ← Measure.map_apply euclFinOneEquiv.symm.continuous.measurable hA,
    euclFinOneEquiv.symm.measurePreserving.map_eq]

private lemma euclFinOneEquiv_image_closedBall (x r : ℝ) :
    euclFinOneEquiv '' Metric.closedBall x r = Metric.closedBall (euclFinOneEquiv x) r := by
  ext v
  refine ⟨fun ⟨z, hz, heq⟩ ↦ heq ▸ by simpa using hz,
    fun hv ↦ ⟨euclFinOneEquiv.symm v, ?_, euclFinOneEquiv.apply_symm_apply v⟩⟩
  have hd : dist (euclFinOneEquiv.symm v) x = dist v (euclFinOneEquiv x) := by
    rw [← euclFinOneEquiv.dist_map (euclFinOneEquiv.symm v) x, euclFinOneEquiv.apply_symm_apply]
  exact Metric.mem_closedBall.mpr (hd ▸ Metric.mem_closedBall.mp hv)

private lemma unitBallVol_one : unitBallVol 1 = 2 := by
  have himg : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 =
      euclFinOneEquiv '' Set.Icc (-1 : ℝ) 1 := by
    have h0 : (0 : EuclideanSpace ℝ (Fin 1)) = euclFinOneEquiv 0 := (map_zero _).symm
    rw [h0, ← euclFinOneEquiv_image_closedBall 0 1, Real.closedBall_eq_Icc]
    congr 2 <;> norm_num
  rw [unitBallVol_def, measureReal_def, himg, volume_image_euclFinOneEquiv measurableSet_Icc,
    Real.volume_Icc]
  norm_num

private def unitIntervalOne : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | x 0 ∈ Set.Icc (0 : ℝ) 1}

private lemma unitIntervalOne_eq_image :
    unitIntervalOne = euclFinOneEquiv '' Set.Icc (0 : ℝ) 1 := by
  ext v
  refine ⟨fun hv ↦ ⟨v 0, hv, by ext i; fin_cases i; simp [euclFinOneEquiv]⟩, ?_⟩
  rintro ⟨x, hx, rfl⟩
  simpa [unitIntervalOne, euclFinOneEquiv] using hx

private lemma isCompact_unitIntervalOne : IsCompact unitIntervalOne :=
  unitIntervalOne_eq_image ▸ isCompact_Icc.image euclFinOneEquiv.continuous

private lemma nonempty_unitIntervalOne : unitIntervalOne.Nonempty :=
  ⟨euclFinOneEquiv 0, by simp [unitIntervalOne, euclFinOneEquiv]⟩

private lemma convex_unitIntervalOne : Convex ℝ unitIntervalOne :=
  unitIntervalOne_eq_image ▸ (convex_Icc (0 : ℝ) 1).linear_image euclFinOneEquiv.toLinearMap

private lemma frontier_unitIntervalOne :
    frontier unitIntervalOne = euclFinOneEquiv '' ({0, 1} : Set ℝ) := by
  rw [unitIntervalOne_eq_image]
  change frontier (euclFinOneEquiv.toHomeomorph '' Set.Icc (0 : ℝ) 1) =
    euclFinOneEquiv.toHomeomorph '' ({0, 1} : Set ℝ)
  rw [frontier_eq_closure_inter_closure,
    ← Set.image_compl_eq euclFinOneEquiv.toHomeomorph.bijective,
    ← euclFinOneEquiv.toHomeomorph.image_closure,
    ← euclFinOneEquiv.toHomeomorph.image_closure,
    ← Set.image_inter euclFinOneEquiv.toHomeomorph.injective,
    ← frontier_eq_closure_inter_closure, frontier_Icc zero_le_one]

private lemma volumeReal_closedBall_inter_unitIntervalOne {x r : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hr0 : 0 < r) :
    volume.real (Metric.closedBall (euclFinOneEquiv x) r ∩ unitIntervalOne) =
      min (x + r) 1 - max (x - r) 0 := by
  rw [unitIntervalOne_eq_image, ← euclFinOneEquiv_image_closedBall x r,
    ← Set.image_inter euclFinOneEquiv.injective, Real.closedBall_eq_Icc, Set.Icc_inter_Icc,
    measureReal_def, volume_image_euclFinOneEquiv measurableSet_Icc, Real.volume_Icc,
    ENNReal.toReal_ofReal]
  have hle : max (x - r) 0 ≤ min (x + r) 1 := by
    refine le_min (max_le ?_ ?_) (max_le ?_ ?_) <;> linarith [hx.1, hx.2]
  exact sub_nonneg.mpr hle

private lemma frontier_vol_lim_unitIntervalOne :
    Tendsto (fun r ↦ sInf ((fun x ↦ volume.real (Metric.closedBall x r ∩ unitIntervalOne) /
      (r ^ 1 * unitBallVol 1)) '' frontier unitIntervalOne)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r ⟨hr0, hr1⟩
  have hfr : frontier unitIntervalOne = {euclFinOneEquiv 0, euclFinOneEquiv 1} := by
    rw [frontier_unitIntervalOne, Set.image_pair]
  have h0 : volume.real (Metric.closedBall (euclFinOneEquiv 0) r ∩ unitIntervalOne) /
      (r ^ 1 * unitBallVol 1) = 1 / 2 := by
    rw [volumeReal_closedBall_inter_unitIntervalOne ⟨le_rfl, zero_le_one⟩ hr0,
      min_eq_left (by linarith), max_eq_right (by linarith), zero_add, sub_zero, pow_one,
      unitBallVol_one]
    field_simp [hr0.ne']
  have h1 : volume.real (Metric.closedBall (euclFinOneEquiv 1) r ∩ unitIntervalOne) /
      (r ^ 1 * unitBallVol 1) = 1 / 2 := by
    rw [volumeReal_closedBall_inter_unitIntervalOne ⟨zero_le_one, le_rfl⟩ hr0,
      min_eq_right (by linarith), max_eq_left (by linarith),
      show (1 : ℝ) - (1 - r) = r by ring, pow_one, unitBallVol_one]
    field_simp [hr0.ne']
  have himg : ((fun x ↦ volume.real (Metric.closedBall x r ∩ unitIntervalOne) /
      (r ^ 1 * unitBallVol 1)) '' frontier unitIntervalOne) = {1 / 2} := by
    rw [hfr, Set.image_pair, h0, h1, Set.pair_eq_singleton]
  rw [himg, csInf_singleton]

private def linearDensity (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (2 / 3 : ℝ) * (1 + x 0)

private def linearMeasure : Measure (EuclideanSpace ℝ (Fin 1)) :=
  (volume.restrict unitIntervalOne).withDensity (fun x ↦ ENNReal.ofReal (linearDensity x))

private lemma integral_linearDensity_Icc (a b : ℝ) :
    ∫ t in a..b, (2 / 3 : ℝ) * (1 + t) = (1 / 3 : ℝ) * (b - a) * (2 + a + b) := by
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ ↦ (2 / 3 : ℝ) * s + (1 / 3 : ℝ) * s ^ 2)
        ((2 / 3 : ℝ) * (1 + t)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ (2 / 3 : ℝ) * s) (2 / 3 : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (2 / 3 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 / 3 : ℝ) * s ^ 2) ((2 / 3 : ℝ) * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul (1 / 3 : ℝ) using 1
      ring
    convert h1.add h2 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul (continuous_const.add continuous_id)).intervalIntegrable a b)]
  ring

private lemma linearMeasure_image_Icc {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    linearMeasure (euclFinOneEquiv '' Set.Icc a b) =
      ENNReal.ofReal ((1 / 3 : ℝ) * (b - a) * (2 + a + b)) := by
  have hsub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc ha0 hb1
  have hmeas : MeasurableSet (euclFinOneEquiv '' Set.Icc a b) := by
    have hpre : euclFinOneEquiv '' Set.Icc a b = euclFinOneEquiv.symm ⁻¹' Set.Icc a b := by
      ext v
      exact ⟨fun ⟨x, hx, heq⟩ ↦ heq ▸ by simpa using hx,
        fun hv ↦ ⟨euclFinOneEquiv.symm v, hv, euclFinOneEquiv.apply_symm_apply v⟩⟩
    rw [hpre]
    exact measurableSet_Icc.preimage euclFinOneEquiv.symm.continuous.measurable
  rw [linearMeasure, withDensity_apply _ hmeas,
    Measure.restrict_restrict hmeas, unitIntervalOne_eq_image,
    ← Set.image_inter euclFinOneEquiv.injective, Set.inter_eq_left.mpr hsub]
  have hlint : ∫⁻ v in euclFinOneEquiv '' Set.Icc a b,
      ENNReal.ofReal (linearDensity v) ∂volume =
      ∫⁻ t in Set.Icc a b, ENNReal.ofReal ((2 / 3 : ℝ) * (1 + t)) ∂volume := by
    have hmeas_int : Measurable ((euclFinOneEquiv '' Set.Icc a b).indicator
        fun v ↦ ENNReal.ofReal (linearDensity v)) := by
      refine Measurable.indicator ?_ hmeas
      unfold linearDensity
      fun_prop
    rw [← lintegral_indicator hmeas, ← euclFinOneEquiv.measurePreserving.map_eq,
      lintegral_map hmeas_int euclFinOneEquiv.continuous.measurable]
    simp only [Set.indicator_image euclFinOneEquiv.injective, Function.comp_def,
      lintegral_indicator measurableSet_Icc]
    refine setLIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
    simp [linearDensity, euclFinOneEquiv]
  rw [hlint]
  have hnonneg : ∀ t ∈ Set.Icc a b, 0 ≤ (2 / 3 : ℝ) * (1 + t) := fun t ht ↦ by
    linarith [ha0.trans ht.1]
  have hint : IntegrableOn (fun t : ℝ ↦ (2 / 3 : ℝ) * (1 + t)) (Set.Icc a b) volume :=
    (continuous_const.mul (continuous_const.add continuous_id)).integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Icc hnonneg),
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    integral_linearDensity_Icc a b]

private lemma isProbabilityMeasure_linearMeasure : IsProbabilityMeasure linearMeasure where
  measure_univ := by
    have hS_meas : MeasurableSet unitIntervalOne :=
      isCompact_unitIntervalOne.isClosed.measurableSet
    have huniv : linearMeasure Set.univ = linearMeasure (euclFinOneEquiv '' Set.Icc (0 : ℝ) 1) := by
      rw [← unitIntervalOne_eq_image, linearMeasure, withDensity_apply _ MeasurableSet.univ,
        withDensity_apply _ hS_meas, Measure.restrict_univ, Measure.restrict_restrict hS_meas,
        Set.inter_self]
    rw [huniv, linearMeasure_image_Icc le_rfl zero_le_one le_rfl]
    norm_num

private lemma linearMeasure_closedBall_formula {x r : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hr0 : 0 < r) :
    linearMeasure.real (Metric.closedBall (euclFinOneEquiv x) r) =
      (1 / 3 : ℝ) * (min (x + r) 1 - max (x - r) 0) * (2 + max (x - r) 0 + min (x + r) 1) := by
  have hinter : linearMeasure (Metric.closedBall (euclFinOneEquiv x) r) =
      linearMeasure (Metric.closedBall (euclFinOneEquiv x) r ∩ unitIntervalOne) := by
    rw [linearMeasure, withDensity_apply _ measurableSet_closedBall,
      withDensity_apply _ (measurableSet_closedBall.inter
        isCompact_unitIntervalOne.isClosed.measurableSet),
      Measure.restrict_restrict measurableSet_closedBall,
      Measure.restrict_restrict (measurableSet_closedBall.inter
        isCompact_unitIntervalOne.isClosed.measurableSet),
      Set.inter_assoc, Set.inter_self]
  have hset : Metric.closedBall (euclFinOneEquiv x) r ∩ unitIntervalOne =
      euclFinOneEquiv '' Set.Icc (max (x - r) 0) (min (x + r) 1) := by
    rw [unitIntervalOne_eq_image, ← euclFinOneEquiv_image_closedBall x r,
      ← Set.image_inter euclFinOneEquiv.injective, Real.closedBall_eq_Icc, Set.Icc_inter_Icc]
  have ha0 : 0 ≤ max (x - r) 0 := le_max_right _ _
  have hb1 : min (x + r) 1 ≤ 1 := min_le_right _ _
  have hab : max (x - r) 0 ≤ min (x + r) 1 := by
    refine le_min (max_le ?_ ?_) (max_le ?_ ?_) <;> linarith [hx.1, hx.2]
  rw [measureReal_def, hinter, hset, linearMeasure_image_Icc ha0 hab hb1, ENNReal.toReal_ofReal]
  exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hab)) (by linarith)

private lemma linearMeasure_properties :
    linearMeasure.support = unitIntervalOne ∧
      IsStandardWith unitIntervalOne linearMeasure ∧
      SatisfiesH1 linearMeasure ∧
      standardnessConstant unitIntervalOne linearMeasure = 1 / 3 := by
  have : IsProbabilityMeasure linearMeasure := isProbabilityMeasure_linearMeasure
  have hf_cont : ContinuousOn linearDensity unitIntervalOne := by
    unfold linearDensity
    fun_prop
  have hf_pos : ∃ c > 0, ∀ x ∈ unitIntervalOne, c ≤ linearDensity x := by
    refine ⟨2 / 3, by norm_num, fun x hx ↦ ?_⟩
    have hx0 : 0 ≤ x 0 := hx.1
    dsimp [linearDensity]
    linarith
  obtain ⟨hsupp, hstd, hH1, L_f, hLf_pos, hLf_lim, hconst⟩ :=
    satisfiesH1_and_standardnessConstant_of_convex_withDensity
      isCompact_unitIntervalOne convex_unitIntervalOne
      ⟨1 / 2, by norm_num, frontier_vol_lim_unitIntervalOne⟩
      hf_cont hf_pos (ν := linearMeasure) rfl
  have hfr : frontier unitIntervalOne = {euclFinOneEquiv 0, euclFinOneEquiv 1} := by
    rw [frontier_unitIntervalOne, Set.image_pair]
  have hlin0 : linearDensity (euclFinOneEquiv 0) = 2 / 3 := by
    simp [linearDensity, euclFinOneEquiv]
  have hlin1 : linearDensity (euclFinOneEquiv 1) = 4 / 3 := by
    simp [linearDensity, euclFinOneEquiv]
    norm_num
  have hLf_eq : L_f = 1 / 3 := by
    have hev : (fun r ↦ sInf ((fun x ↦ linearDensity x *
        (volume.real (Metric.closedBall x r ∩ unitIntervalOne) /
          (r ^ 1 * unitBallVol 1))) '' frontier unitIntervalOne)) =ᶠ[𝓝[>] 0]
        fun _ ↦ (1 / 3 : ℝ) := by
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r ⟨hr0, hr1⟩
      have h0 : linearDensity (euclFinOneEquiv 0) *
          (volume.real (Metric.closedBall (euclFinOneEquiv 0) r ∩ unitIntervalOne) /
            (r ^ 1 * unitBallVol 1)) = 1 / 3 := by
        rw [hlin0, volumeReal_closedBall_inter_unitIntervalOne ⟨le_rfl, zero_le_one⟩ hr0,
          min_eq_left (by linarith), max_eq_right (by linarith), zero_add, sub_zero, pow_one,
          unitBallVol_one]
        field_simp [hr0.ne']
      have h1 : linearDensity (euclFinOneEquiv 1) *
          (volume.real (Metric.closedBall (euclFinOneEquiv 1) r ∩ unitIntervalOne) /
            (r ^ 1 * unitBallVol 1)) = 2 / 3 := by
        rw [hlin1, volumeReal_closedBall_inter_unitIntervalOne ⟨zero_le_one, le_rfl⟩ hr0,
          min_eq_right (by linarith), max_eq_left (by linarith),
          show (1 : ℝ) - (1 - r) = r by ring, pow_one, unitBallVol_one]
        field_simp [hr0.ne']
        norm_num
      have himg : ((fun x ↦ linearDensity x *
          (volume.real (Metric.closedBall x r ∩ unitIntervalOne) /
            (r ^ 1 * unitBallVol 1))) '' frontier unitIntervalOne) = {1 / 3, 2 / 3} := by
        rw [hfr, Set.image_pair, h0, h1]
      rw [himg, csInf_pair]
      norm_num
    exact tendsto_nhds_unique (hLf_lim.congr' hev) tendsto_const_nhds
  have hmin_f : sInf (linearDensity '' unitIntervalOne) = 2 / 3 := by
    have hbdd_f : BddBelow (linearDensity '' unitIntervalOne) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      dsimp [linearDensity]
      linarith [hx.1]
    have hmem_f : (2 / 3 : ℝ) ∈ linearDensity '' unitIntervalOne :=
      ⟨euclFinOneEquiv 0, by simp [unitIntervalOne, euclFinOneEquiv], hlin0⟩
    refine le_antisymm (csInf_le hbdd_f hmem_f) ?_
    refine le_csInf (nonempty_unitIntervalOne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp [linearDensity]
    linarith [hx.1]
  rw [hLf_eq, hmin_f] at hconst
  norm_num at hconst
  exact ⟨hsupp, hstd, hH1, hconst⟩

private lemma linearMeasureReal_inter_unitIntervalOne
    (A : Set (EuclideanSpace ℝ (Fin 1))) :
    linearMeasure.real (A ∩ unitIntervalOne) = linearMeasure.real A := by
  have : IsProbabilityMeasure linearMeasure := isProbabilityMeasure_linearMeasure
  rw [← linearMeasure_properties.1, measureReal_def, measureReal_def]
  congr 1
  refine le_antisymm (measure_mono Set.inter_subset_left) ?_
  have hsub : A ⊆ (A ∩ linearMeasure.support) ∪ linearMeasure.supportᶜ := fun z hz ↦ by
    by_cases h : z ∈ linearMeasure.support
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr h
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by simp))

private lemma linearMeasure_frontier_closedBall_zero
    (x : EuclideanSpace ℝ (Fin 1)) (r : ℝ) :
    linearMeasure (frontier (Metric.closedBall x r)) = 0 := by
  have hsub : frontier (Metric.closedBall x r) ⊆
      {euclFinOneEquiv (x 0 - r), euclFinOneEquiv (x 0 + r)} := by
    intro v hv
    have hv_closed : v ∈ Metric.closedBall x r :=
      (frontier_subset_closure.trans isClosed_closedBall.closure_eq.subset) hv
    have hv_not_ball : v ∉ Metric.ball x r := fun hball ↦
      hv.2 (Metric.ball_subset_interior_closedBall hball)
    have hreq : dist v x = |v 0 - x 0| := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq]
      simp [Finset.univ_unique, Real.sqrt_sq_eq_abs]
    have hdist : |v 0 - x 0| = r := by
      have h1 : dist v x ≤ r := Metric.mem_closedBall.mp hv_closed
      have h2 : ¬ dist v x < r := Metric.mem_ball.not.mp hv_not_ball
      linarith
    have hr_nn : 0 ≤ r := dist_nonneg.trans_eq (hreq.trans hdist)
    rcases (abs_eq hr_nn).mp hdist with hpos | hneg
    · right
      rw [Set.mem_singleton_iff]
      ext i; fin_cases i; simp [euclFinOneEquiv]; linarith
    · left
      ext i; fin_cases i; simp [euclFinOneEquiv]; linarith
  have hvol0 : volume (frontier (Metric.closedBall x r)) = 0 :=
    measure_mono_null hsub ((Set.toFinite _).measure_zero volume)
  rw [linearMeasure, withDensity_apply _ isClosed_frontier.measurableSet]
  exact setLIntegral_measure_zero _ _
    (le_antisymm ((Measure.restrict_apply_le _ _).trans_eq hvol0) bot_le)

private lemma linearMeasure_ball_ratio_ge {v : EuclideanSpace ℝ (Fin 1)}
    (hv : v ∈ unitIntervalOne) {r : ℝ} (hr0 : 0 < r) (hr_half : r ≤ 1 / 2) :
    1 / 3 + r / 6 ≤
      linearMeasure.real (Metric.closedBall v r ∩ unitIntervalOne) /
        volume.real (Metric.closedBall v r) := by
  have hv_eq : v = euclFinOneEquiv (v 0) := by
    ext i; fin_cases i; simp [euclFinOneEquiv]
  rw [linearMeasureReal_inter_unitIntervalOne, volume_real_closedBall_euclidean v hr0.le,
    pow_one, unitBallVol_one, hv_eq, linearMeasure_closedBall_formula hv hr0]
  set x : ℝ := v 0
  have hx0 : 0 ≤ x := hv.1
  have hx1 : x ≤ 1 := hv.2
  by_cases hxr : x ≤ r
  · have hmin : min (x + r) 1 = x + r := min_eq_left (by linarith)
    have hmax : max (x - r) 0 = 0 := max_eq_right (by linarith)
    rw [hmin, hmax, le_div_iff₀ (by positivity)]
    have hdiff : ((1 / 3 : ℝ) * (x + r - 0) * (2 + 0 + (x + r))) -
        (1 / 3 + r / 6) * (r * 2) = (1 / 3 : ℝ) * x * (2 + x + 2 * r) := by ring
    have hnonneg : 0 ≤ (1 / 3 : ℝ) * x * (2 + x + 2 * r) := by positivity
    linarith
  · push Not at hxr
    by_cases hx1r : x ≤ 1 - r
    · have hmin : min (x + r) 1 = x + r := min_eq_left (by linarith)
      have hmax : max (x - r) 0 = x - r := max_eq_left (by linarith)
      rw [hmin, hmax, le_div_iff₀ (by positivity)]
      have hdiff : ((1 / 3 : ℝ) * (x + r - (x - r)) * (2 + (x - r) + (x + r))) -
          (1 / 3 + r / 6) * (r * 2) = (1 / 3 : ℝ) * r * (2 + 4 * x - r) := by ring
      have hnonneg : 0 ≤ (1 / 3 : ℝ) * r * (2 + 4 * x - r) := by nlinarith
      linarith
    · push Not at hx1r
      have hmin : min (x + r) 1 = 1 := min_eq_right (by linarith)
      have hmax : max (x - r) 0 = x - r := max_eq_left (by linarith)
      rw [hmin, hmax, le_div_iff₀ (by positivity)]
      set u : ℝ := 1 - (x - r)
      have hu_ge : r ≤ u := by dsimp [u]; linarith
      have hu_le : u ≤ 2 * r := by dsimp [u]; linarith
      have hdiff : ((1 / 3 : ℝ) * (1 - (x - r)) * (2 + (x - r) + 1)) -
          (1 / 3 + r / 6) * (r * 2) =
          (1 / 3 : ℝ) * ((u - r) * (4 - u - r) + 2 * r * (1 - r)) := by
        dsimp [u]; ring
      have hnonneg : 0 ≤ (1 / 3 : ℝ) * ((u - r) * (4 - u - r) + 2 * r * (1 - r)) := by
        have h1 : 0 ≤ (u - r) * (4 - u - r) := mul_nonneg (by linarith) (by linarith)
        have h2 : 0 ≤ 2 * r * (1 - r) := mul_nonneg (by positivity) (by linarith)
        linarith
      linarith

private lemma discrepancyOmega_linearMeasure_eq {r : ℝ} (hr0 : 0 < r) (hr_half : r ≤ 1 / 2) :
    discrepancyOmega unitIntervalOne linearMeasure r = r / 6 := by
  have hbdd : BddBelow ((fun x ↦ linearMeasure.real (Metric.closedBall x r ∩ unitIntervalOne) /
      volume.real (Metric.closedBall x r)) '' unitIntervalOne) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    exact div_nonneg measureReal_nonneg measureReal_nonneg
  have h0_mem : euclFinOneEquiv 0 ∈ unitIntervalOne := by
    simp [unitIntervalOne, euclFinOneEquiv]
  have h0_val : linearMeasure.real (Metric.closedBall (euclFinOneEquiv 0) r ∩ unitIntervalOne) /
      volume.real (Metric.closedBall (euclFinOneEquiv 0) r) = 1 / 3 + r / 6 := by
    rw [linearMeasureReal_inter_unitIntervalOne,
      volume_real_closedBall_euclidean (euclFinOneEquiv 0) hr0.le, pow_one,
      unitBallVol_one, linearMeasure_closedBall_formula ⟨le_rfl, zero_le_one⟩ hr0,
      zero_add, zero_sub, min_eq_left (by linarith), max_eq_right (by linarith)]
    field_simp [hr0.ne']
    ring
  have hinf_eq : sInf ((fun x ↦ linearMeasure.real (Metric.closedBall x r ∩ unitIntervalOne) /
      volume.real (Metric.closedBall x r)) '' unitIntervalOne) = 1 / 3 + r / 6 := by
    refine le_antisymm ?_ ?_
    · exact (csInf_le hbdd ⟨euclFinOneEquiv 0, h0_mem, rfl⟩).trans_eq h0_val
    · refine le_csInf (nonempty_unitIntervalOne.image _) ?_
      rintro _ ⟨v, hv, rfl⟩
      exact linearMeasure_ball_ratio_ge hv hr0 hr_half
  rw [discrepancyOmega_def, hinf_eq, linearMeasure_properties.2.2.2,
    show (1 / 3 + r / 6) - (1 / 3 : ℝ) = r / 6 by ring, abs_of_pos (by positivity)]

private def counterexampleRadius (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) ^ (-(1 / 6 : ℝ))

private def counterexampleScale (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) ^ (1 / 4 : ℝ)

private lemma counterexampleRadius_pos (n : ℕ) : 0 < counterexampleRadius n :=
  Real.rpow_pos_of_pos (by positivity) _

private lemma tendsto_counterexampleRadius : Tendsto counterexampleRadius atTop (𝓝 0) := by
  have hbase : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp hbase

private lemma tendsto_counterexampleScale : Tendsto counterexampleScale atTop atTop := by
  have hbase : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hbase

private lemma eventually_log_le_rpow_twelfth :
    ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ≤ ((n : ℝ) + 1) ^ (1 / 12 : ℝ) := by
  have hlim : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 / 12 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).tendsto_div_nhds_zero
  have hev_real : ∀ᶠ x : ℝ in atTop, Real.log x / x ^ (1 / 12 : ℝ) < 1 :=
    hlim.eventually (Iio_mem_nhds zero_lt_one)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hev_real, eventually_ge_atTop 1]
    with n hn hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hle1 : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 12 : ℝ) :=
    ((div_lt_one (Real.rpow_pos_of_pos hn_pos _)).mp hn).le
  exact hle1.trans (Real.rpow_le_rpow hn_pos.le (by linarith) (by norm_num))

private lemma tendsto_counterexample_shifted_bias :
    Tendsto (fun n ↦ counterexampleScale n *
      discrepancyOmega unitIntervalOne linearMeasure ((counterexampleRadius n) ^ (1 + (1 : ℝ))))
      atTop (𝓝 0) := by
  have hev_small : ∀ᶠ n : ℕ in atTop,
      (counterexampleRadius n) ^ (1 + (1 : ℝ)) ≤ 1 / 2 := by
    have hsq : Tendsto (fun n ↦ (counterexampleRadius n) ^ (1 + (1 : ℝ))) atTop (𝓝 0) := by
      simpa [Real.rpow_zero] using
        tendsto_counterexampleRadius.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 + 1))
    filter_upwards [hsq.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
    exact hn.le
  have hcongr : (fun n ↦ counterexampleScale n *
      discrepancyOmega unitIntervalOne linearMeasure ((counterexampleRadius n) ^ (1 + (1 : ℝ))))
      =ᶠ[atTop] fun n : ℕ ↦ (1 / 6 : ℝ) * ((n : ℝ) + 1) ^ (-(1 / 12 : ℝ)) := by
    filter_upwards [hev_small] with n hn
    have hrpow_pos : 0 < (counterexampleRadius n) ^ (1 + (1 : ℝ)) :=
      Real.rpow_pos_of_pos (counterexampleRadius_pos n) _
    rw [discrepancyOmega_linearMeasure_eq hrpow_pos hn]
    dsimp [counterexampleScale, counterexampleRadius]
    have hbase_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [← Real.rpow_mul hbase_pos.le, ← mul_div_assoc, mul_comm, div_eq_mul_inv, mul_comm,
      ← Real.rpow_add hbase_pos]
    norm_num
  have hbase : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ ↦ (1 / 6 : ℝ) * ((n : ℝ) + 1) ^ (-(1 / 12 : ℝ)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 12)).comp hbase).const_mul (1 / 6 : ℝ)
  exact hlim.congr' hcongr.symm

private lemma tendsto_counterexample_unshifted_bias :
    Tendsto (fun n ↦ counterexampleScale n *
      discrepancyOmega unitIntervalOne linearMeasure (counterexampleRadius n)) atTop atTop := by
  have hev_small : ∀ᶠ n : ℕ in atTop, counterexampleRadius n ≤ 1 / 2 := by
    filter_upwards [tendsto_counterexampleRadius.eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
    exact hn.le
  have hcongr : (fun n ↦ counterexampleScale n *
      discrepancyOmega unitIntervalOne linearMeasure (counterexampleRadius n))
      =ᶠ[atTop] fun n : ℕ ↦ (1 / 6 : ℝ) * ((n : ℝ) + 1) ^ (1 / 12 : ℝ) := by
    filter_upwards [hev_small] with n hn
    rw [discrepancyOmega_linearMeasure_eq (counterexampleRadius_pos n) hn]
    dsimp [counterexampleScale, counterexampleRadius]
    have hbase_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [← mul_div_assoc, mul_comm, div_eq_mul_inv, mul_comm, ← Real.rpow_add hbase_pos]
    norm_num
  have hbase : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ ↦ (1 / 6 : ℝ) * ((n : ℝ) + 1) ^ (1 / 12 : ℝ))
      atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).comp hbase).const_mul_atTop (by norm_num)
  exact hlim.congr' hcongr.symm

private lemma tendsto_counterexample_rate_ratio :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / (1 : ℝ)) * (counterexampleRadius n) ^ (2 * 1) /
      (counterexampleScale n ^ 2 * (Real.log n) ^ (1 / (1 : ℝ)))) atTop atTop := by
  have hbase : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * ((n : ℝ) + 1) ^ (1 / 12 : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).comp hbase).const_mul_atTop (by norm_num)
  refine tendsto_atTop_mono' atTop ?_ hlim
  filter_upwards [eventually_ge_atTop 2, eventually_log_le_rpow_twelfth] with n hn2 hlog_le
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hbase_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hhalf_le : (1 / 2 : ℝ) * ((n : ℝ) + 1) ≤ (n : ℝ) := by linarith
  simp only [div_self (one_ne_zero : (1 : ℝ) ≠ 0), Real.rpow_one]
  have hr2 : (counterexampleRadius n) ^ 2 = ((n : ℝ) + 1) ^ (-(1 / 3 : ℝ)) := by
    dsimp [counterexampleRadius]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le]
    norm_num
  have hβ2 : counterexampleScale n ^ 2 = ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by
    dsimp [counterexampleScale]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le]
    norm_num
  rw [hr2, hβ2]
  have hden_le : ((n : ℝ) + 1) ^ (1 / 2 : ℝ) * Real.log (n : ℝ) ≤
      ((n : ℝ) + 1) ^ (7 / 12 : ℝ) := by
    calc ((n : ℝ) + 1) ^ (1 / 2 : ℝ) * Real.log (n : ℝ)
        ≤ ((n : ℝ) + 1) ^ (1 / 2 : ℝ) * ((n : ℝ) + 1) ^ (1 / 12 : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg hbase_pos.le _)
      _ = ((n : ℝ) + 1) ^ (7 / 12 : ℝ) := by
          rw [← Real.rpow_add hbase_pos]; norm_num
  have hden_pos : 0 < ((n : ℝ) + 1) ^ (1 / 2 : ℝ) * Real.log (n : ℝ) :=
    mul_pos (Real.rpow_pos_of_pos hbase_pos _) hlog_pos
  calc (1 / 2 : ℝ) * ((n : ℝ) + 1) ^ (1 / 12 : ℝ)
      = ((1 / 2 : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (-(1 / 3 : ℝ))) /
          ((n : ℝ) + 1) ^ (7 / 12 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_one_add' hbase_pos.le (by norm_num : (1 : ℝ) + -(1 / 3) ≠ 0),
          mul_div_assoc, ← Real.rpow_sub hbase_pos]
        norm_num
    _ ≤ ((n : ℝ) * ((n : ℝ) + 1) ^ (-(1 / 3 : ℝ))) / ((n : ℝ) + 1) ^ (7 / 12 : ℝ) := by
        gcongr
    _ ≤ ((n : ℝ) * ((n : ℝ) + 1) ^ (-(1 / 3 : ℝ))) /
          (((n : ℝ) + 1) ^ (1 / 2 : ℝ) * Real.log (n : ℝ)) :=
        div_le_div_of_nonneg_left
          (mul_nonneg (by positivity) (Real.rpow_nonneg hbase_pos.le _)) hden_pos hden_le

private lemma ae_tendsto_counterexample_plugIn_error :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ linearMeasure),
      Tendsto (fun n ↦ counterexampleScale n *
        |plugInStandardness (fun i : Fin n ↦ ω i.val) (counterexampleRadius n) -
          standardnessConstant unitIntervalOne linearMeasure|) atTop atTop := by
  have : IsProbabilityMeasure linearMeasure := isProbabilityMeasure_linearMeasure
  let β_conc : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ (1 / 6 : ℝ)
  have hβ_conc_one : ∀ᶠ n : ℕ in atTop, 1 ≤ β_conc n :=
    Eventually.of_forall fun n ↦ Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (by norm_num)
  have hrate_conc : Tendsto (fun n : ℕ ↦ (n : ℝ) * (counterexampleRadius n) ^ (2 * 1) /
      (β_conc n ^ 2 * Real.log n)) atTop atTop := by
    have hbase : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    have hlim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) atTop atTop :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hbase).const_mul_atTop
        (by norm_num)
    refine tendsto_atTop_mono' atTop ?_ hlim
    filter_upwards [eventually_ge_atTop 2, eventually_log_le_rpow_twelfth] with n hn2 hlog_le
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hbase_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hhalf_le : (1 / 2 : ℝ) * ((n : ℝ) + 1) ≤ (n : ℝ) := by linarith
    simp only [mul_one]
    have hr2 : (counterexampleRadius n) ^ 2 = ((n : ℝ) + 1) ^ (-(1 / 3 : ℝ)) := by
      dsimp [counterexampleRadius]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le]
      norm_num
    have hβ2 : β_conc n ^ 2 = ((n : ℝ) + 1) ^ (1 / 3 : ℝ) := by
      dsimp [β_conc]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le]
      norm_num
    rw [hr2, hβ2]
    have hden_le : ((n : ℝ) + 1) ^ (1 / 3 : ℝ) * Real.log (n : ℝ) ≤
        ((n : ℝ) + 1) ^ (5 / 12 : ℝ) := by
      calc ((n : ℝ) + 1) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)
          ≤ ((n : ℝ) + 1) ^ (1 / 3 : ℝ) * ((n : ℝ) + 1) ^ (1 / 12 : ℝ) :=
            mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg hbase_pos.le _)
        _ = ((n : ℝ) + 1) ^ (5 / 12 : ℝ) := by
            rw [← Real.rpow_add hbase_pos]; norm_num
    have hden_pos : 0 < ((n : ℝ) + 1) ^ (1 / 3 : ℝ) * Real.log (n : ℝ) :=
      mul_pos (Real.rpow_pos_of_pos hbase_pos _) hlog_pos
    calc (1 / 2 : ℝ) * ((n : ℝ) + 1) ^ (1 / 4 : ℝ)
        = ((1 / 2 : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (-(1 / 3 : ℝ))) /
            ((n : ℝ) + 1) ^ (5 / 12 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_one_add' hbase_pos.le (by norm_num : (1 : ℝ) + -(1 / 3) ≠ 0),
            mul_div_assoc, ← Real.rpow_sub hbase_pos]
          norm_num
      _ ≤ ((n : ℝ) * ((n : ℝ) + 1) ^ (-(1 / 3 : ℝ))) / ((n : ℝ) + 1) ^ (5 / 12 : ℝ) := by
          gcongr
      _ ≤ ((n : ℝ) * ((n : ℝ) + 1) ^ (-(1 / 3 : ℝ))) /
            (((n : ℝ) + 1) ^ (1 / 3 : ℝ) * Real.log (n : ℝ)) :=
          div_le_div_of_nonneg_left
            (mul_nonneg (by positivity) (Real.rpow_nonneg hbase_pos.le _)) hden_pos hden_le
  have hae_conc := ae_eventually_forall_plugInBallDensity_sub_lt linearMeasure
    counterexampleRadius_pos tendsto_counterexampleRadius hβ_conc_one hrate_conc
    (by norm_num : (0 : ℝ) < 1 / 12)
  have hae_supp : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ linearMeasure),
      ∀ k : ℕ, ω k ∈ unitIntervalOne := by
    rw [ae_all_iff]
    intro k
    have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ linearMeasure) k
    rw [ae_iff]
    change (Measure.infinitePi fun _ : ℕ ↦ linearMeasure)
      ((fun ω : ℕ → EuclideanSpace ℝ (Fin 1) ↦ ω k) ⁻¹' unitIntervalOneᶜ) = 0
    rw [hmp.measure_preimage
      isCompact_unitIntervalOne.isClosed.isOpen_compl.measurableSet.nullMeasurableSet,
      ← linearMeasure_properties.1, Measure.measure_compl_support]
  have hev_r_half : ∀ᶠ n : ℕ in atTop, counterexampleRadius n ≤ 1 / 2 := by
    filter_upwards [tendsto_counterexampleRadius.eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
    exact hn.le
  have hbase : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hdiv_lim : Tendsto (fun n : ℕ ↦ (1 / 12 : ℝ) * ((n : ℝ) + 1) ^ (1 / 12 : ℝ))
      atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).comp hbase).const_mul_atTop
      (by norm_num)
  filter_upwards [hae_conc, hae_supp] with ω hω_conc hω_supp
  refine tendsto_atTop_mono' atTop ?_ hdiv_lim
  filter_upwards [hω_conc, eventually_ge_atTop 1, hev_r_half] with n hn_conc hn1 hr_half
  have hr_pos : 0 < counterexampleRadius n := counterexampleRadius_pos n
  have hbase_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hpt_ge : ∀ j : Fin n,
      1 / 3 + counterexampleRadius n / 12 ≤
        plugInBallDensity (fun i : Fin n ↦ ω i.val) (counterexampleRadius n) (ω j.val) := by
    intro j
    have hj_bound := hn_conc j
    have hprod : β_conc n * counterexampleRadius n = 1 := by
      dsimp [β_conc, counterexampleRadius]
      rw [← Real.rpow_add hbase_pos]
      norm_num
    have hdiff_lt :
        |plugInBallDensity (fun i : Fin n ↦ ω i.val) (counterexampleRadius n) (ω j.val) -
          linearMeasure.real (Metric.closedBall (ω j.val) (counterexampleRadius n)) /
            ((counterexampleRadius n) ^ 1 * unitBallVol 1)| < counterexampleRadius n / 12 := by
      have hmul := mul_lt_mul_of_pos_left hj_bound hr_pos
      rwa [← mul_assoc, mul_comm (counterexampleRadius n) (β_conc n), hprod, one_mul,
        mul_one_div] at hmul
    have hball_ge : 1 / 3 + counterexampleRadius n / 6 ≤
        linearMeasure.real (Metric.closedBall (ω j.val) (counterexampleRadius n)) /
          ((counterexampleRadius n) ^ 1 * unitBallVol 1) := by
      rw [← linearMeasureReal_inter_unitIntervalOne,
        ← volume_real_closedBall_euclidean (ω j.val) hr_pos.le]
      exact linearMeasure_ball_ratio_ge (hω_supp j.val) hr_pos hr_half
    linarith [(abs_lt.mp hdiff_lt).1]
  have hinf_ge : 1 / 3 + counterexampleRadius n / 12 ≤
      plugInStandardness (fun i : Fin n ↦ ω i.val) (counterexampleRadius n) := by
    rw [plugInStandardness_of_pos hn1]
    exact Finset.le_inf' _ _ fun j _ ↦ hpt_ge j
  rw [linearMeasure_properties.2.2.2, abs_of_nonneg (by linarith)]
  have hscale_eq : (1 / 12 : ℝ) * ((n : ℝ) + 1) ^ (1 / 12 : ℝ) =
      counterexampleScale n * (counterexampleRadius n / 12) := by
    dsimp [counterexampleScale, counterexampleRadius]
    rw [← mul_div_assoc, mul_comm, div_eq_mul_inv, mul_comm, ← Real.rpow_add hbase_pos]
    norm_num
    ring
  rw [hscale_eq]
  exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hbase_pos.le _)

end CounterexampleHelpers

section MainCounterexample

/-- Sharpness counterexample to the literal $\beta_n \Omega(r_n^{1 + \gamma}) \to 0$ condition in
Theorem `th:esti`: on $S = [0, 1] \subseteq \mathbb{R}^1$ with linear density
$f(x) = \frac{2}{3}(1 + x)$, condition `(H1)` holds, $\Upsilon(S, \nu) = 1 / 3$, and
$\Omega(r) = r / 6$ for $r \in (0, 1 / 2]$. For $r_n = (n + 1)^{-1/6}$, $\beta_n = (n + 1)^{1/4}$,
and $\gamma = 1$, all literal rate hypotheses hold ($\beta_n \Omega(r_n^{1 + \gamma}) \to 0$ and
$n r_n^2 / (\beta_n^2 \log n) \to \infty$), yet $\beta_n \Omega(r_n) \to \infty$ and
$\beta_n |\hat{\Upsilon}_n - \Upsilon(S, \nu)| \to \infty$ almost surely. -/
theorem exists_literal_thEsti_rate_divergence :
    ∃ (S : Set (EuclideanSpace ℝ (Fin 1)))
      (ν : Measure (EuclideanSpace ℝ (Fin 1)))
      (r β : ℕ → ℝ) (γ : ℝ),
      IsCompact S ∧
      S.Nonempty ∧
      IsProbabilityMeasure ν ∧
      ν.support = S ∧
      (∀ x ∈ S, ∀ t : ℝ, 0 < t → t < 1 / 2 → ν (frontier (Metric.closedBall x t)) = 0) ∧
      SatisfiesH1 ν ∧
      IsStandardWith S ν ∧
      standardnessConstant S ν = 1 / 3 ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) (1 / 2), discrepancyOmega S ν t = t / 6) ∧
      (∀ n, 0 < r n) ∧
      Tendsto r atTop (𝓝 0) ∧
      Tendsto β atTop atTop ∧
      0 < γ ∧
      Tendsto (fun n ↦ β n * discrepancyOmega S ν ((r n) ^ (1 + γ))) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / (1 : ℝ)) * (r n) ^ (2 * 1) /
        (β n ^ 2 * (Real.log n) ^ (1 / (1 : ℝ)))) atTop atTop ∧
      Tendsto (fun n ↦ β n * discrepancyOmega S ν (r n)) atTop atTop ∧
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ν),
        Tendsto (fun n ↦
          β n * |plugInStandardness (fun i : Fin n ↦ ω i.val) (r n) - standardnessConstant S ν|)
          atTop atTop :=
  ⟨unitIntervalOne, linearMeasure, counterexampleRadius, counterexampleScale, 1,
    isCompact_unitIntervalOne, nonempty_unitIntervalOne, isProbabilityMeasure_linearMeasure,
    linearMeasure_properties.1,
    fun x _ t _ _ ↦ linearMeasure_frontier_closedBall_zero x t,
    linearMeasure_properties.2.2.1, linearMeasure_properties.2.1,
    linearMeasure_properties.2.2.2,
    fun _ ht ↦ discrepancyOmega_linearMeasure_eq ht.1 ht.2,
    counterexampleRadius_pos, tendsto_counterexampleRadius, tendsto_counterexampleScale,
    zero_lt_one, tendsto_counterexample_shifted_bias, tendsto_counterexample_rate_ratio,
    tendsto_counterexample_unshifted_bias, ae_tendsto_counterexample_plugIn_error⟩

end MainCounterexample

end Papers.arxiv_2306_16295
