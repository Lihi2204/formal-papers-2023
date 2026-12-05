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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2306_16295.BoundaryDiscrepancy
public import Papers.arxiv_2306_16295.Estimation
public import Papers.arxiv_2306_16295.RollingBallStandardness

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.Probability.Moments.Bernstein
import TauCeti.Probability.StrongLaw

/-!
# Bias-Corrected Standardness Estimation (`sesgo`) and Radius Schedule (`biasCorrectedRadius`)

Formalization of `biascorrect` / `sesgo` (lines 417–433, proof lines 741–760) of Cholaquidis,
Moreno, and Pateiro-López, *On standardness: estimation of the standardness constant and
decidability aspects* (`arXiv:2306.16295`, `arxiv_13_09_24.tex`),
re-exporting `BoundaryDiscrepancy` (`omega`):

- When the locus of points in $S$ where the local ball-density ratio converges to $\Upsilon(S, \nu)$
  (equation `hipaux`, or where its `ℝ≥0∞`-valued $\liminf$ is at most $\Upsilon(S, \nu)$) is
  $\nu$-null, Besicovitch differentiation and Bernstein ball-mass concentration establish
  almost-sure consistency $\tilde{\Upsilon}_n \to \Upsilon(S, \nu)$ under both the Hoeffding rate
  $n^{1/d} r_n^{2d} / (\log n)^{1/d} \to \infty$ (`tendsto_biasCorrectedStandardness_ae`,
  `tendsto_biasCorrectedStandardness_ae_of_tendsto`) and the sharper volume-concentration rate
  $n r_n^d / \log n \to \infty$ (`tendsto_plugInStandardness_ae_of_volume_rate`,
  `tendsto_biasCorrectedStandardness_ae_of_volume_rate`,
  `tendsto_biasCorrectedStandardness_ae_of_volume_rate_and_tendsto`).
- Although the explicit schedule $r_n = (\log n / n)^{1/(2d)}$ (`biasCorrectedRadius`, line 419)
  violates the Hoeffding rate condition of `th:esti`
  (`not_tendsto_hoeffding_rate_biasCorrectedRadius`,
  `tendsto_hoeffding_rate_biasCorrectedRadius_zero`), both $\hat{\Upsilon}_n$ and
  $\tilde{\Upsilon}_n$ at `biasCorrectedRadius` converge almost surely to $\Upsilon(S, \nu)$
  (`tendsto_plugInStandardness_biasCorrectedRadius_ae`,
  `tendsto_biasCorrectedStandardness_biasCorrectedRadius_ae`,
  `tendsto_biasCorrectedStandardness_biasCorrectedRadius_ae_of_tendsto`,
  `exists_sesgo_standing_hypotheses_and_not_hoeffding_rate`).

## Main declarations

- `Papers.arxiv_2306_16295.tendsto_plugInStandardness_ae_of_volume_rate`,
  `Papers.arxiv_2306_16295.tendsto_biasCorrectedStandardness_ae_of_volume_rate`,
  `Papers.arxiv_2306_16295.tendsto_biasCorrectedStandardness_ae_of_volume_rate_and_tendsto`.
- `Papers.arxiv_2306_16295.tendsto_biasCorrectedStandardness_ae`,
  `Papers.arxiv_2306_16295.tendsto_biasCorrectedStandardness_ae_of_tendsto`.
- `Papers.arxiv_2306_16295.tendsto_biasCorrectedRadius_zero`,
  `Papers.arxiv_2306_16295.tendsto_volume_rate_biasCorrectedRadius`,
  `Papers.arxiv_2306_16295.not_tendsto_hoeffding_rate_biasCorrectedRadius`,
  `Papers.arxiv_2306_16295.tendsto_hoeffding_rate_biasCorrectedRadius_zero`,
  `Papers.arxiv_2306_16295.tendsto_plugInStandardness_biasCorrectedRadius_ae`,
  `Papers.arxiv_2306_16295.tendsto_biasCorrectedStandardness_biasCorrectedRadius_ae`,
  `Papers.arxiv_2306_16295.tendsto_biasCorrectedStandardness_biasCorrectedRadius_ae_of_tendsto`,
  `Papers.arxiv_2306_16295.exists_sesgo_standing_hypotheses_and_not_hoeffding_rate`.

## Source correspondence

From `arxiv_13_09_24.tex`:
- `\label{biascorrect}`, and `\label{sesgo}` (lines 406–433, proof lines 741–760):
  `tendsto_biasCorrectedStandardness_ae`, `tendsto_biasCorrectedStandardness_ae_of_tendsto`,
  `tendsto_plugInStandardness_biasCorrectedRadius_ae`,
  `tendsto_biasCorrectedStandardness_biasCorrectedRadius_ae`,
  `tendsto_biasCorrectedStandardness_biasCorrectedRadius_ae_of_tendsto`.

## Formalization Notes

- In `\label{biascorrect}` and `\label{sesgo}` (lines 419, 430–433), the radius choice
  $r_n = (\log n / n)^{1/(2d)}$ (`biasCorrectedRadius`) does not satisfy the Hoeffding rate
  hypothesis $n^{1/d} r_n^{2d} / (\beta_n^2 (\log n)^{1/d}) \to \infty$ of `\label{th:esti}` for
  any $d \ge 1$ and $\beta_n \ge 1$ (`not_tendsto_hoeffding_rate_biasCorrectedRadius`), because
  $n^{1/d} r_n^{2d} / (\log n)^{1/d} = (\log n / n)^{1 - 1/d} \le 1$ for $n \ge 4$. Replacing
  Hoeffding concentration by Bernstein ball-mass concentration under $n r_n^d / \log n =
  \sqrt{n / \log n} \to \infty$ establishes almost-sure consistency of both $\hat{\Upsilon}_n$ and
  $\tilde{\Upsilon}_n$ at `biasCorrectedRadius`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_16295

open Asymptotics EuclideanGeometry Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal Pointwise Topology

/-! ### 1. Private Measurability, Concentration, and SLLN Helpers for Theorem `sesgo` -/

section SesgoHelpers

variable {d : ℕ}

private lemma support_nonempty_of_isProbabilityMeasure (ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ν] : ν.support.Nonempty :=
  Measure.nonempty_support (IsProbabilityMeasure.ne_zero ν)

private lemma bddBelow_ballRatio_image (S : Set (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) {r : ℝ} (hr : 0 < r) :
    BddBelow ((fun x ↦ ν.real (Metric.closedBall x r) / (r ^ d * unitBallVol d)) '' S) :=
  ⟨0, Set.forall_mem_image.mpr fun _ _ ↦
    div_nonneg measureReal_nonneg (mul_pos (pow_pos hr d) (unitBallVol_pos d)).le⟩

private lemma ballRatioInf_le_of_mem {S : Set (EuclideanSpace ℝ (Fin d))}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S)
    {r : ℝ} (hr : 0 < r) :
    ballRatioInf S ν r ≤ ν.real (Metric.closedBall x r) / (r ^ d * unitBallVol d) := by
  rw [ballRatioInf_def]
  exact csInf_le (bddBelow_ballRatio_image S ν hr) (Set.mem_image_of_mem _ hx)

private lemma ae_forall_mem_support_infinitePi
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν] :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ν), ∀ n : ℕ, ω n ∈ ν.support := by
  rw [ae_all_iff]
  intro n
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) n
  have hnull : ν ν.supportᶜ = 0 := Measure.measure_compl_support
  have hpre : (Measure.infinitePi fun _ : ℕ ↦ ν) ((fun ω : ℕ → EuclideanSpace ℝ (Fin d) ↦ ω n) ⁻¹'
      ν.supportᶜ) = 0 := by
    rw [hmp.measure_preimage ν.isClosed_support.isOpen_compl.nullMeasurableSet, hnull]
  exact ae_iff.mpr hpre

private lemma one_le_log_of_four_le {n : ℕ} (hn : 4 ≤ n) : 1 ≤ Real.log (n : ℝ) := by
  have hexp_half : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hexp_neg : (1 / 4 : ℝ) ≤ (Real.exp 1)⁻¹ := by
    rw [← Real.exp_neg]
    calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
      _ ≤ (Real.exp (-(1 / 2 : ℝ))) ^ 2 := by gcongr
      _ = Real.exp (2 * (-(1 / 2 : ℝ))) := (Real.exp_nat_mul _ 2).symm
      _ = Real.exp (-1) := by norm_num
  have hexp_le4 : Real.exp 1 ≤ 4 := by
    have hmul := mul_le_mul_of_nonneg_left hexp_neg (Real.exp_pos 1).le
    rw [mul_inv_cancel₀ (Real.exp_pos 1).ne'] at hmul
    linarith
  have hn_ge : Real.exp 1 ≤ (n : ℝ) := hexp_le4.trans (by exact_mod_cast hn)
  calc
    (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) hn_ge

private lemma rate_rpow_inv_d_implies_linear [NeZero d] {r : ℕ → ℝ}
    (hr_pos : ∀ n, 0 < r n) (hr_lim : Tendsto r atTop (𝓝 0))
    (hrate : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / (d : ℝ)) * (r n) ^ (2 * d) /
      (Real.log n) ^ (1 / (d : ℝ))) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (r n) ^ (2 * d) / ((1 : ℝ) ^ 2 * Real.log n)) atTop atTop := by
  have hd_pos : 0 < d := NeZero.pos d
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hpow_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (1 / (d : ℝ)) * (r n) ^ (2 * d) /
      (Real.log n) ^ (1 / (d : ℝ))) ^ d) atTop atTop :=
    (tendsto_pow_atTop (NeZero.ne d)).comp hrate
  refine tendsto_atTop_mono' atTop ?_ hpow_lim
  filter_upwards [eventually_ge_atTop 4, hr_lim.eventually (Iio_mem_nhds zero_lt_one)] with
    n hn4 hr1
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one (one_le_log_of_four_le hn4)
  have hr_le1 : r n ≤ 1 := Set.mem_Iio.mp hr1 |>.le
  have hr2d_nn : 0 ≤ (r n) ^ (2 * d) := pow_nonneg (hr_pos n).le _
  have hr2d_le1 : (r n) ^ (2 * d) ≤ 1 := pow_le_one₀ (hr_pos n).le hr_le1
  have hr2d_pow_le : ((r n) ^ (2 * d)) ^ d ≤ (r n) ^ (2 * d) := by
    calc ((r n) ^ (2 * d)) ^ d ≤ ((r n) ^ (2 * d)) ^ 1 :=
          pow_le_pow_of_le_one hr2d_nn hr2d_le1 hd_pos
      _ = (r n) ^ (2 * d) := pow_one _
  have hpow_eq : ((n : ℝ) ^ (1 / (d : ℝ)) * (r n) ^ (2 * d) /
      (Real.log n) ^ (1 / (d : ℝ))) ^ d =
      (n : ℝ) * ((r n) ^ (2 * d)) ^ d / Real.log n := by
    rw [div_pow, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / (d : ℝ))), ← Real.rpow_mul hn_pos.le,
      ← Real.rpow_natCast ((Real.log n) ^ (1 / (d : ℝ))), ← Real.rpow_mul hlog_pos.le,
      one_div_mul_cancel hd_ne, Real.rpow_one, Real.rpow_one]
  rw [hpow_eq, one_pow, one_mul]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr2d_pow_le hn_pos.le) hlog_pos.le

private lemma rate_rpow_inv_d_implies_volume_rate [NeZero d] {r : ℕ → ℝ}
    (hr_pos : ∀ n, 0 < r n) (hr_lim : Tendsto r atTop (𝓝 0))
    (hrate : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / (d : ℝ)) * (r n) ^ (2 * d) /
      (Real.log n) ^ (1 / (d : ℝ))) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (r n) ^ d / Real.log n) atTop atTop := by
  have hlin := rate_rpow_inv_d_implies_linear hr_pos hr_lim hrate
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop 4, hr_lim.eventually (Iio_mem_nhds zero_lt_one)] with
    n hn4 hr1
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one (one_le_log_of_four_le hn4)
  have hr_le1 : r n ≤ 1 := (Set.mem_Iio.mp hr1).le
  have hrd_le1 : (r n) ^ d ≤ 1 := pow_le_one₀ (hr_pos n).le hr_le1
  have hpow : (r n) ^ (2 * d) ≤ (r n) ^ d := by
    calc (r n) ^ (2 * d) = (r n) ^ d * (r n) ^ d := by rw [two_mul, pow_add]
      _ ≤ (r n) ^ d * 1 := mul_le_mul_of_nonneg_left hrd_le1 (pow_nonneg (hr_pos n).le d)
      _ = (r n) ^ d := mul_one _
  rw [one_pow, one_mul]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hn_pos.le) hlog_pos.le

private lemma tendsto_log_div_self_rpow_div_of_volume_rate [NeZero d] {r : ℕ → ℝ}
    (hr_pos : ∀ᶠ n in atTop, 0 < r n)
    (hrate : Tendsto (fun n : ℕ ↦ (n : ℝ) * (r n) ^ d / Real.log n) atTop atTop) (K : ℝ) :
    Tendsto (fun n : ℕ ↦ K * (Real.log n / (n : ℝ)) ^ (1 / (d : ℝ)) / r n) atTop (𝓝 0) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  let Q : ℕ → ℝ := fun n ↦ (n : ℝ) * (r n) ^ d / Real.log n
  have hQ_inv : Tendsto (fun n ↦ 1 / Q n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hrate
  have hQ_rpow : Tendsto (fun n ↦ (1 / Q n) ^ (1 / (d : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow (one_div_ne_zero hd_pos.ne')] using
      ((Real.continuousAt_rpow_const 0 (1 / (d : ℝ)) (Or.inr (by positivity))).tendsto).comp hQ_inv
  have hK_rpow : Tendsto (fun n ↦ K * (1 / Q n) ^ (1 / (d : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hQ_rpow.const_mul K
  refine hK_rpow.congr' ?_
  filter_upwards [eventually_ge_atTop 4, hr_pos] with n hn4 hrn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one (one_le_log_of_four_le hn4)
  have hQ_eq : 1 / Q n = (Real.log n / (n : ℝ)) / (r n) ^ d := by
    dsimp [Q]
    field_simp [hn_pos.ne', hlog_pos.ne', (pow_pos hrn d).ne']
  have hrd_rpow : ((r n) ^ d) ^ (1 / (d : ℝ)) = r n := by
    rw [← Real.rpow_natCast (r n) d, ← Real.rpow_mul hrn.le, mul_one_div_cancel hd_pos.ne',
      Real.rpow_one]
  rw [hQ_eq, Real.div_rpow (by positivity) (by positivity), hrd_rpow, mul_div_assoc]

private lemma measurable_measureReal_closedBall_local
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν] (r : ℝ) :
    Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ν.real (Metric.closedBall x r)) := by
  let S_pair : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    {p | dist p.2 p.1 ≤ r}
  have hS_meas : MeasurableSet S_pair :=
    (isClosed_le (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  have hf_meas : Measurable (S_pair.indicator
      (1 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞)) :=
    measurable_const.indicator hS_meas
  have heq : (fun x ↦ ν (Metric.closedBall x r)) =
      fun x ↦ ∫⁻ y, S_pair.indicator
        (1 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (x, y) ∂ν := by
    ext x
    rw [← lintegral_indicator_one measurableSet_closedBall]
    refine lintegral_congr fun y ↦ ?_
    by_cases h : dist y x ≤ r <;> simp [S_pair, Metric.mem_closedBall, h]
  exact ENNReal.measurable_toReal.comp (heq ▸ hf_meas.lintegral_prod_right')

private lemma measurableSet_sublevel_closedBall
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsClosed S)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν] (ρ c : ℝ) :
    MeasurableSet {x ∈ S | ν.real (Metric.closedBall x ρ) / (ρ ^ d * unitBallVol d) ≤ c} :=
  hS.measurableSet.inter
    (measurableSet_le ((measurable_measureReal_closedBall_local ν ρ).div_const _) measurable_const)

private lemma infinitePi_map_prefix_local {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ ν).map (fun ω (i : Fin n) ↦ ω i.val) =
      Measure.pi fun _ : Fin n ↦ ν := by
  let P : Measure (ℕ → X) := Measure.infinitePi fun _ : ℕ ↦ ν
  have hind : iIndepFun (fun (i : Fin n) (ω : ℕ → X) ↦ ω i.val) P :=
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ a ↦ a)
      fun _ ↦ measurable_id).precomp Fin.val_injective
  rw [hind.map_fun_eq_pi_map fun (i : Fin n) ↦
    ((measurable_pi_apply (i : ℕ)).aemeasurable : AEMeasurable (fun ω : ℕ → X ↦ ω i.val) _)]
  simp [P, Measure.infinitePi_map_eval]

private lemma ae_eventually_notMem_infinitePi_of_measureReal_le_inv_sq_local {X : Type*}
    [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    (B : (n : ℕ) → Set (Fin n → X)) (hBm : ∀ n, MeasurableSet (B n)) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᶠ n in atTop, (Measure.pi fun _ : Fin n ↦ ν).real (B n) ≤ C / (n : ℝ) ^ 2) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ν),
      ∀ᶠ n in atTop, (fun i : Fin n ↦ ω i.val) ∉ B n := by
  let P : Measure (ℕ → X) := Measure.infinitePi fun _ : ℕ ↦ ν
  let E : ℕ → Set (ℕ → X) := fun n ↦ (fun ω (i : Fin n) ↦ ω i.val) ⁻¹' B n
  obtain ⟨N, hN⟩ := eventually_atTop.mp hbound
  have hsum : (∑' n : ℕ, P (if N ≤ n then E n else ∅)) ≠ ∞ := by
    have hle : ∀ n : ℕ, P (if N ≤ n then E n else ∅) ≤ ENNReal.ofReal (C / (n : ℝ) ^ 2) := by
      intro n
      split_ifs with hn
      · have hproj : Measurable (fun ω : ℕ → X ↦ fun i : Fin n ↦ ω i.val) :=
          measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
        have hmap : P (E n) = (Measure.pi fun _ : Fin n ↦ ν) (B n) := by
          rw [← infinitePi_map_prefix_local ν n, Measure.map_apply hproj (hBm n)]
        rw [hmap, ← ofReal_measureReal (measure_ne_top _ _)]
        exact ENNReal.ofReal_le_ofReal (hN n hn)
      · simp
    have hsumm_real : Summable (fun n : ℕ ↦ C / (n : ℝ) ^ 2) := by
      simpa only [div_eq_mul_inv] using (Real.summable_nat_pow_inv.mpr one_lt_two).mul_left C
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsumm_real]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem (μ := P) hsum] with ω hω
  obtain ⟨M, hM⟩ := eventually_atTop.mp hω
  refine eventually_atTop.mpr ⟨max N M, fun n hn ↦ ?_⟩
  have hnN : N ≤ n := (le_max_left N M).trans hn
  have hnM : M ≤ n := (le_max_right N M).trans hn
  simpa [hnN, E] using hM n hnM

private lemma bernstein_centered_ball_sum_local
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν] (m : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) {u : ℝ} (hu : 0 < u) :
    (Measure.pi fun _ : Fin m ↦ ν).real
      {z : Fin m → EuclideanSpace ℝ (Fin d) |
        u ≤ |∑ k : Fin m,
          ((Metric.closedBall x r).indicator
            (1 : EuclideanSpace ℝ (Fin d) → ℝ) (z k) -
            ν.real (Metric.closedBall x r))|} ≤
      2 * Real.exp (- u ^ 2 / (2 * ((m : ℝ) * ν.real (Metric.closedBall x r) + u / 3))) := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall x r
  set p : ℝ := ν.real B
  let μ_m : Measure (Fin m → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ : Fin m ↦ ν
  let oneB : EuclideanSpace ℝ (Fin d) → ℝ := B.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ)
  have honeB_meas : Measurable oneB := measurable_const.indicator measurableSet_closedBall
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ oneB y - p
  have hg_meas : Measurable g := honeB_meas.sub measurable_const
  let Y : Fin m → (Fin m → EuclideanSpace ℝ (Fin d)) → ℝ := fun k z ↦ g (z k)
  have h_indep : iIndepFun Y μ_m :=
    iIndepFun_pi (μ := fun _ : Fin m ↦ ν) (X := fun _ ↦ g) (fun _ ↦ hg_meas.aemeasurable)
  have hY_meas : ∀ k ∈ (Finset.univ : Finset (Fin m)), AEMeasurable (Y k) μ_m := fun k _ ↦
    (hg_meas.comp (measurable_pi_apply k)).aemeasurable
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := measureReal_le_one
  have hY_mean : ∀ k ∈ (Finset.univ : Finset (Fin m)), μ_m[Y k] = 0 := by
    intro k _
    have hmap := (measurePreserving_eval (fun _ : Fin m ↦ ν) k).map_eq
    have hproj : Measurable (fun z : Fin m → EuclideanSpace ℝ (Fin d) ↦ z k) :=
      measurable_pi_apply k
    have heq_int : μ_m[Y k] = ∫ y, g y ∂(μ_m.map (fun z ↦ z k)) :=
      (integral_map (μ := μ_m) (f := g) hproj.aemeasurable hg_meas.aestronglyMeasurable).symm
    rw [heq_int, hmap]
    have hintB : Integrable oneB ν :=
      (integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const (measure_ne_top ν B))
    rw [integral_sub hintB (integrable_const p), integral_indicator_one measurableSet_closedBall,
      integral_const, smul_eq_mul, measureReal_def ν Set.univ, measure_univ, ENNReal.toReal_one,
      one_mul, sub_self]
  have hY_abs : ∀ k ∈ (Finset.univ : Finset (Fin m)), ∀ᵐ z ∂μ_m, |Y k z| ≤ 1 := by
    intro k _
    refine ae_of_all _ fun z ↦ ?_
    by_cases hz : z k ∈ B <;> simp only [Y, g, oneB, Set.indicator_of_mem, Set.indicator_of_notMem,
      hz, not_false_eq_true, Pi.one_apply, zero_sub, abs_neg, abs_le] <;> constructor <;> linarith
  have hv_le : ∑ k : Fin m, ∫ z, (Y k z) ^ 2 ∂μ_m ≤ (m : ℝ) * p := by
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin m)), ∫ z, (Y k z) ^ 2 ∂μ_m ≤ p := by
      intro k _
      have hmap := (measurePreserving_eval (fun _ : Fin m ↦ ν) k).map_eq
      have hproj : Measurable (fun z : Fin m → EuclideanSpace ℝ (Fin d) ↦ z k) :=
        measurable_pi_apply k
      have hsq_meas : Measurable (fun y ↦ (g y) ^ 2) := hg_meas.pow_const 2
      have heq_int : (∫ z, (Y k z) ^ 2 ∂μ_m) = ∫ y, (g y) ^ 2 ∂(μ_m.map (fun z ↦ z k)) :=
        (integral_map (μ := μ_m) (f := fun y ↦ (g y) ^ 2) hproj.aemeasurable
          hsq_meas.aestronglyMeasurable).symm
      rw [heq_int, hmap]
      have hpt : (fun y ↦ (g y) ^ 2) = fun y ↦ (1 - 2 * p) * oneB y + p ^ 2 := by
        ext y
        by_cases hy : y ∈ B
        · simp only [g, oneB, Set.indicator_of_mem hy, Pi.one_apply]; ring
        · simp only [g, oneB, Set.indicator_of_notMem hy]; ring
      have hintB : Integrable oneB ν :=
        (integrable_indicator_iff measurableSet_closedBall).mpr
          (integrableOn_const (measure_ne_top ν B))
      rw [hpt, integral_add (hintB.const_mul (1 - 2 * p)) (integrable_const (p ^ 2)),
        integral_const_mul, integral_indicator_one measurableSet_closedBall, integral_const,
        smul_eq_mul, measureReal_def ν Set.univ, measure_univ, ENNReal.toReal_one, one_mul]
      have hp_def : p = ν.real B := rfl
      nlinarith
    simpa only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using Finset.sum_le_sum hterm
  have hbern := h_indep.measureReal_abs_sum_ge_le_of_abs_le (s := Finset.univ) (b := 1)
    hY_meas hY_mean hY_abs hu.le
  refine hbern.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
  have hv_nonneg : 0 ≤ ∑ k : Fin m, ∫ z, (Y k z) ^ 2 ∂μ_m :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hD1 : 0 < 2 * ((∑ k : Fin m, ∫ z, (Y k z) ^ 2 ∂μ_m) + 1 * u / 3) := by positivity
  have hD2 : 2 * ((∑ k : Fin m, ∫ z, (Y k z) ^ 2 ∂μ_m) + 1 * u / 3) ≤
      2 * ((m : ℝ) * p + u / 3) := by linarith
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg u) hD1 hD2

private lemma ae_eventually_forall_plugInBallDensity_sub_lt_max
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    {r : ℕ → ℝ} (hr_pos : ∀ᶠ n in atTop, 0 < r n)
    (hrate : Tendsto (fun n : ℕ ↦ (n : ℝ) * (r n) ^ d / Real.log n) atTop atTop)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ν), ∀ᶠ n in atTop, ∀ j : Fin n,
      |plugInBallDensity (fun i : Fin n ↦ ω i.val) (r n) (ω j.val) -
        ν.real (Metric.closedBall (ω j.val) (r n)) / ((r n) ^ d * unitBallVol d)| <
        ε * max 1 (ν.real (Metric.closedBall (ω j.val) (r n)) / ((r n) ^ d * unitBallVol d)) := by
  have hω_pos : 0 < unitBallVol d := unitBallVol_pos d
  let V : ℕ → ℝ := fun n ↦ (r n) ^ d * unitBallVol d
  let D_fn : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun n x ↦ ν.real (Metric.closedBall x (r n)) / V n
  let B_bad : (n : ℕ) → Set (Fin n → EuclideanSpace ℝ (Fin d)) := fun n ↦
    ⋃ j ∈ (Finset.univ : Finset (Fin n)),
      {X | ε * max 1 (D_fn n (X j)) ≤ |plugInBallDensity X (r n) (X j) - D_fn n (X j)|}
  have hB_meas : ∀ n, MeasurableSet (B_bad n) := fun n ↦
    Finset.measurableSet_biUnion Finset.univ fun j _ ↦
      measurableSet_le
        ((measurable_const.max
          (((measurable_measureReal_closedBall_local ν (r n)).comp
            (measurable_pi_apply j)).div_const _)).const_mul ε)
        (continuous_abs.measurable.comp <|
          (measurable_plugInBallDensity (r n) j).sub <|
            ((measurable_measureReal_closedBall_local ν (r n)).comp
              (measurable_pi_apply j)).div_const _)
  have hB_prob : ∀ᶠ n in atTop,
      (Measure.pi fun _ : Fin n ↦ ν).real (B_bad n) ≤ 2 / (n : ℝ) ^ 2 := by
    set C_thr : ℝ := 48 / (unitBallVol d * ε ^ 2) + 4 / (unitBallVol d * ε)
    filter_upwards [eventually_ge_atTop 4, hr_pos,
      hrate.eventually (eventually_ge_atTop C_thr)] with n hn4 hrn hrate_large
    have hn_pos : 0 < n := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
    set nR : ℝ := ((m + 1 : ℕ) : ℝ)
    have hnR_pos : 0 < nR := by positivity
    have hlog1 : 1 ≤ Real.log nR := one_le_log_of_four_le hn4
    have hlog_pos : 0 < Real.log nR := lt_of_lt_of_le zero_lt_one hlog1
    have hV_pos : 0 < V (m + 1) := mul_pos (pow_pos hrn d) hω_pos
    have hnrd_ge : C_thr * Real.log nR ≤ nR * (r (m + 1)) ^ d :=
      (le_div_iff₀ hlog_pos).mp hrate_large
    have h4_le : 4 ≤ ε * nR * V (m + 1) := by
      have hc1 : 4 / (unitBallVol d * ε) ≤ C_thr :=
        le_add_of_nonneg_left (by positivity)
      have h1 : (4 / (unitBallVol d * ε)) * Real.log nR ≤ nR * (r (m + 1)) ^ d :=
        (mul_le_mul_of_nonneg_right hc1 hlog_pos.le).trans hnrd_ge
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos hω_pos hε0).le
      have hcancel : (unitBallVol d * ε) * ((4 / (unitBallVol d * ε)) * Real.log nR) =
          4 * Real.log nR := by field_simp [hω_pos.ne', hε0.ne']
      have hrhs : (unitBallVol d * ε) * (nR * (r (m + 1)) ^ d) = ε * nR * V (m + 1) := by
        dsimp [V]; ring
      linarith
    have h3log_le : 3 * Real.log nR ≤ (ε ^ 2 / 16) * (nR * V (m + 1)) := by
      have hc2 : 48 / (unitBallVol d * ε ^ 2) ≤ C_thr :=
        le_add_of_nonneg_right (by positivity)
      have h1 : (48 / (unitBallVol d * ε ^ 2)) * Real.log nR ≤ nR * (r (m + 1)) ^ d :=
        (mul_le_mul_of_nonneg_right hc2 hlog_pos.le).trans hnrd_ge
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ unitBallVol d * ε ^ 2 / 16)
      have hcancel : (unitBallVol d * ε ^ 2 / 16) *
          ((48 / (unitBallVol d * ε ^ 2)) * Real.log nR) = 3 * Real.log nR := by
        field_simp [hω_pos.ne', hε0.ne']; ring
      have hrhs : (unitBallVol d * ε ^ 2 / 16) * (nR * (r (m + 1)) ^ d) =
          (ε ^ 2 / 16) * (nR * V (m + 1)) := by dsimp [V]; ring
      linarith
    have hj_bound : ∀ j : Fin (m + 1),
        (Measure.pi fun _ : Fin (m + 1) ↦ ν).real
          {X : Fin (m + 1) → EuclideanSpace ℝ (Fin d) |
            ε * max 1 (D_fn (m + 1) (X j)) ≤
              |plugInBallDensity X (r (m + 1)) (X j) - D_fn (m + 1) (X j)|} ≤
          2 * (1 / nR ^ 3) := by
      intro j
      let e := MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin d)) j
      let μ_m := Measure.pi fun _ : Fin m ↦ ν
      let A : Set (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :=
        {X | ε * max 1 (D_fn (m + 1) (X j)) ≤
          |plugInBallDensity X (r (m + 1)) (X j) - D_fn (m + 1) (X j)|}
      have hA_meas : MeasurableSet A :=
        measurableSet_le
          ((measurable_const.max
            (((measurable_measureReal_closedBall_local ν (r (m + 1))).comp
              (measurable_pi_apply j)).div_const _)).const_mul ε)
          (continuous_abs.measurable.comp <|
            (measurable_plugInBallDensity (r (m + 1)) j).sub <|
              ((measurable_measureReal_closedBall_local ν (r (m + 1))).comp
                (measurable_pi_apply j)).div_const _)
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ν) j
      have heq_meas : (Measure.pi fun _ : Fin (m + 1) ↦ ν) A = (ν.prod μ_m) (e.symm ⁻¹' A) := by
        rw [← hmp.symm.measure_preimage hA_meas.nullMeasurableSet]
      rw [measureReal_def, heq_meas, Measure.prod_apply (e.symm.measurable hA_meas)]
      set B_exp : ℝ := 2 * (1 / nR ^ 3)
      have hslice : ∀ x : EuclideanSpace ℝ (Fin d),
          μ_m (Prod.mk x ⁻¹' (e.symm ⁻¹' A)) ≤ ENNReal.ofReal B_exp := by
        intro x
        set p : ℝ := ν.real (Metric.closedBall x (r (m + 1)))
        have hp0 : 0 ≤ p := measureReal_nonneg
        have hp1 : p ≤ 1 := measureReal_le_one
        set Mxp : ℝ := max (V (m + 1)) p
        have hMxp_pos : 0 < Mxp := hV_pos.trans_le (le_max_left _ _)
        set w : ℝ := ε * nR * Mxp
        have hw_eq : nR * V (m + 1) * (ε * max 1 (p / V (m + 1))) = w := by
          have hmax : V (m + 1) * max 1 (p / V (m + 1)) = Mxp := by
            rw [mul_max_of_nonneg _ _ hV_pos.le, mul_one, mul_div_cancel₀ _ hV_pos.ne']
          calc nR * V (m + 1) * (ε * max 1 (p / V (m + 1)))
              = ε * nR * (V (m + 1) * max 1 (p / V (m + 1))) := by ring
            _ = w := by rw [hmax]
        have hw_ge4 : 4 ≤ w := h4_le.trans (mul_le_mul_of_nonneg_left (le_max_left _ _)
          (mul_pos hε0 hnR_pos).le)
        have hsub : Prod.mk x ⁻¹' (e.symm ⁻¹' A) ⊆
            {z : Fin m → EuclideanSpace ℝ (Fin d) |
              w / 2 ≤ |∑ k : Fin m,
                ((Metric.closedBall x (r (m + 1))).indicator
                  (1 : EuclideanSpace ℝ (Fin d) → ℝ) (z k) - p)|} := by
          intro z hz
          simp only [Set.mem_preimage, A, D_fn, Set.mem_ofPred_eq] at hz ⊢
          have hejx : e.symm (x, z) j = x := by
            simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
          rw [hejx] at hz
          have hnV_pos : 0 < nR * V (m + 1) := mul_pos hnR_pos hV_pos
          have hmul : w ≤ |(1 - p) + ∑ k : Fin m,
              ((Metric.closedBall x (r (m + 1))).indicator
                (1 : EuclideanSpace ℝ (Fin d) → ℝ) (z k) - p)| := by
            have h1 : w ≤ nR * V (m + 1) *
                |plugInBallDensity (e.symm (x, z)) (r (m + 1)) x - p / V (m + 1)| := by
              rw [← hw_eq]
              exact mul_le_mul_of_nonneg_left hz hnV_pos.le
            rwa [← abs_of_pos hnV_pos, ← abs_mul,
              plugInBallDensity_piFinSuccAbove_symm_sub j x z hrn p] at h1
          have htri := hmul.trans (abs_add_le (1 - p) _)
          have h1p : |1 - p| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          linarith
        refine (measure_mono hsub).trans ?_
        rw [← ofReal_measureReal (measure_ne_top μ_m _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hbern := bernstein_centered_ball_sum_local ν m x (r (m + 1))
          (u := w / 2) (by linarith)
        refine hbern.trans ?_
        have hm_le : (m : ℝ) * p ≤ nR * Mxp := by
          have hm_nR : (m : ℝ) ≤ nR := by dsimp [nR]; exact_mod_cast Nat.le_succ m
          calc (m : ℝ) * p ≤ nR * p := mul_le_mul_of_nonneg_right hm_nR hp0
            _ ≤ nR * Mxp := mul_le_mul_of_nonneg_left (le_max_right _ _) hnR_pos.le
        have hw6_le : (w / 2) / 3 ≤ nR * Mxp := by
          dsimp [w]
          nlinarith [mul_pos hnR_pos hMxp_pos]
        have hden_pos : 0 < 2 * ((m : ℝ) * p + (w / 2) / 3) := by positivity
        have hden_le : 2 * ((m : ℝ) * p + (w / 2) / 3) ≤ 4 * (nR * Mxp) := by linarith
        have hquot_ge : 3 * Real.log nR ≤ (w / 2) ^ 2 / (2 * ((m : ℝ) * p + (w / 2) / 3)) := by
          have hq1 : (ε ^ 2 / 16) * (nR * Mxp) = (w / 2) ^ 2 / (4 * (nR * Mxp)) := by
            dsimp [w]; field_simp [hnR_pos.ne', hMxp_pos.ne']; ring
          have hq2 : (ε ^ 2 / 16) * (nR * V (m + 1)) ≤ (ε ^ 2 / 16) * (nR * Mxp) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (le_max_left _ _) hnR_pos.le) (by positivity)
          exact (h3log_le.trans (hq2.trans_eq hq1)).trans
            (div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le)
        have hexp_le : Real.exp (- (w / 2) ^ 2 / (2 * ((m : ℝ) * p + (w / 2) / 3))) ≤
            1 / nR ^ 3 := by
          have hle1 : Real.exp (- (w / 2) ^ 2 / (2 * ((m : ℝ) * p + (w / 2) / 3))) ≤
              Real.exp (-(3 * Real.log nR)) :=
            Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
          refine hle1.trans_eq ?_
          rw [show -(3 * Real.log nR) = (-(3 : ℝ)) * Real.log nR by ring,
            mul_comm, ← Real.rpow_def_of_pos hnR_pos, Real.rpow_neg hnR_pos.le]
          norm_num
        exact mul_le_mul_of_nonneg_left hexp_le zero_le_two
      have hlint : ∫⁻ x, μ_m (Prod.mk x ⁻¹' (e.symm ⁻¹' A)) ∂ν ≤ ENNReal.ofReal B_exp := by
        calc ∫⁻ x, μ_m (Prod.mk x ⁻¹' (e.symm ⁻¹' A)) ∂ν
            ≤ ∫⁻ _, ENNReal.ofReal B_exp ∂ν := lintegral_mono hslice
          _ = ENNReal.ofReal B_exp := by simp
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans_eq
        (ENNReal.toReal_ofReal (by dsimp [B_exp]; positivity))
    rw [measureReal_def]
    have hle_sum := measure_biUnion_finset_le (μ := Measure.pi fun _ : Fin (m + 1) ↦ ν)
      (Finset.univ : Finset (Fin (m + 1)))
      (fun j ↦ {X : Fin (m + 1) → _ | ε * max 1 (D_fn (m + 1) (X j)) ≤
        |plugInBallDensity X (r (m + 1)) (X j) - D_fn (m + 1) (X j)|})
    have htr := ENNReal.toReal_mono (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_lt_top _ _).ne
      hle_sum
    rw [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _] at htr
    have hsum_real : ∑ j : Fin (m + 1),
        ((Measure.pi fun _ : Fin (m + 1) ↦ ν)
          {X | ε * max 1 (D_fn (m + 1) (X j)) ≤
            |plugInBallDensity X (r (m + 1)) (X j) - D_fn (m + 1) (X j)|}).toReal ≤
        nR * (2 * (1 / nR ^ 3)) := by
      exact (Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin (m + 1))) _ _ fun j _ ↦ by
        have hj := hj_bound j
        rwa [measureReal_def] at hj).trans_eq (by simp [nR, nsmul_eq_mul])
    exact (htr.trans hsum_real).trans_eq (by field_simp [hnR_pos.ne'])
  filter_upwards [ae_eventually_notMem_infinitePi_of_measureReal_le_inv_sq_local ν B_bad hB_meas
    zero_le_two hB_prob] with ω hω
  filter_upwards [hω] with n hn_good j
  have hnot : (fun i : Fin n ↦ ω i.val) ∉ B_bad n := hn_good
  simp only [B_bad, D_fn, V, Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_ofPred_eq,
    not_exists, not_le] at hnot
  exact hnot j

private lemma ballDensity_dichotomy_of_sub_lt_max {D hatD M η ε : ℝ}
    (hM1 : 1 ≤ M) (hε0 : 0 ≤ ε) (hε_le_M : ε * M ≤ η) (hε_half : ε ≤ 1 / 2)
    (hsub : |hatD - D| < ε * max 1 D) :
    (D ≤ M ∧ |hatD - D| < η) ∨ (M < D ∧ M / 2 < hatD) := by
  rcases le_or_gt D M with hDM | hMD
  · refine Or.inl ⟨hDM, hsub.trans_le ?_⟩
    exact (mul_le_mul_of_nonneg_left (max_le hM1 hDM) hε0).trans hε_le_M
  · refine Or.inr ⟨hMD, ?_⟩
    have hmax : max 1 D = D := max_eq_right (hM1.trans hMD.le)
    rw [hmax] at hsub
    have hlow := (abs_sub_lt_iff.mp hsub).2
    have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (hM1.trans hMD.le)
    nlinarith

private lemma measure_liminf_le_eq_zero_of_tendsto_eq_zero [NeZero d]
    {S : Set (EuclideanSpace ℝ (Fin d))} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ν] (hS_supp : S = ν.support) (hH1 : SatisfiesH1 ν)
    (hnull_eq : ν {x ∈ S |
      Tendsto (fun ρ ↦ ν.real (Metric.closedBall x ρ) / (ρ ^ d * unitBallVol d))
        (𝓝[>] 0) (𝓝 (standardnessConstant S ν))} = 0) :
    ν {x ∈ S | Filter.liminf
      (fun ρ ↦ ν (Metric.closedBall x ρ) / volume (Metric.closedBall x ρ)) (𝓝[>] 0) ≤
      ENNReal.ofReal (standardnessConstant S ν)} = 0 := by
  have hinf_lim : Tendsto (ballRatioInf S ν) (𝓝[>] 0) (𝓝 (standardnessConstant S ν)) :=
    hS_supp ▸ hH1.tendsto_ballRatioInf_standardnessConstant
  have hΥ_nn : 0 ≤ standardnessConstant S ν := standardnessConstant_nonneg S ν
  have hbes : ∀ᵐ x ∂ν,
      Tendsto (fun ρ ↦ volume (Metric.closedBall x ρ) / ν (Metric.closedBall x ρ))
        (𝓝[>] 0) (𝓝 (volume.rnDeriv ν x)) :=
    Besicovitch.ae_tendsto_rnDeriv volume ν
  let E : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | Tendsto (fun ρ ↦ volume (Metric.closedBall x ρ) / ν (Metric.closedBall x ρ))
      (𝓝[>] 0) (𝓝 (volume.rnDeriv ν x))}
  have hE_compl : ν Eᶜ = 0 := ae_iff.mp hbes
  have hsub : {x ∈ S | Filter.liminf
      (fun ρ ↦ ν (Metric.closedBall x ρ) / volume (Metric.closedBall x ρ)) (𝓝[>] 0) ≤
      ENNReal.ofReal (standardnessConstant S ν)} ⊆
      Eᶜ ∪ {x ∈ S |
        Tendsto (fun ρ ↦ ν.real (Metric.closedBall x ρ) / (ρ ^ d * unitBallVol d))
          (𝓝[>] 0) (𝓝 (standardnessConstant S ν))} := by
    intro x ⟨hxS, hliminf⟩
    by_cases hxE : x ∈ E
    · refine Or.inr ⟨hxS, ?_⟩
      have hinv : Tendsto
          (fun ρ ↦ (volume (Metric.closedBall x ρ) / ν (Metric.closedBall x ρ))⁻¹)
          (𝓝[>] 0) (𝓝 (volume.rnDeriv ν x)⁻¹) :=
        tendsto_inv_iff.mpr hxE
      have htend_enn : Tendsto
          (fun ρ ↦ ν (Metric.closedBall x ρ) / volume (Metric.closedBall x ρ))
          (𝓝[>] 0) (𝓝 (volume.rnDeriv ν x)⁻¹) := by
        refine hinv.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
        have hvol_pos : 0 < ρ ^ d * unitBallVol d := mul_pos (pow_pos hρ d) (unitBallVol_pos d)
        have hvol_eq := volume_closedBall_euclidean x hρ.le
        have hvol_ne_zero : volume (Metric.closedBall x ρ) ≠ 0 :=
          hvol_eq ▸ (ENNReal.ofReal_pos.mpr hvol_pos).ne'
        have hvol_ne_top : volume (Metric.closedBall x ρ) ≠ ⊤ :=
          hvol_eq ▸ ENNReal.ofReal_ne_top
        exact ENNReal.inv_div (Or.inr hvol_ne_top) (Or.inr hvol_ne_zero)
      have hL_le : (volume.rnDeriv ν x)⁻¹ ≤ ENNReal.ofReal (standardnessConstant S ν) := by
        rwa [htend_enn.liminf_eq] at hliminf
      have hL_ne_top : (volume.rnDeriv ν x)⁻¹ ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top hL_le
      have htend_toReal : Tendsto
          (fun ρ ↦ (ν (Metric.closedBall x ρ) / volume (Metric.closedBall x ρ)).toReal)
          (𝓝[>] 0) (𝓝 ((volume.rnDeriv ν x)⁻¹).toReal) :=
        (ENNReal.continuousAt_toReal hL_ne_top).tendsto.comp htend_enn
      have htend_real : Tendsto
          (fun ρ ↦ ν.real (Metric.closedBall x ρ) / (ρ ^ d * unitBallVol d))
          (𝓝[>] 0) (𝓝 ((volume.rnDeriv ν x)⁻¹).toReal) := by
        refine htend_toReal.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
        have hvol_pos : 0 < ρ ^ d * unitBallVol d := mul_pos (pow_pos hρ d) (unitBallVol_pos d)
        rw [ENNReal.toReal_div, ← measureReal_def, volume_closedBall_euclidean x hρ.le,
          ENNReal.toReal_ofReal hvol_pos.le]
      have hle_upper : ((volume.rnDeriv ν x)⁻¹).toReal ≤ standardnessConstant S ν := by
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hL_le
        rwa [ENNReal.toReal_ofReal hΥ_nn] at h
      have hle_lower : standardnessConstant S ν ≤ ((volume.rnDeriv ν x)⁻¹).toReal :=
        le_of_tendsto_of_tendsto hinf_lim htend_real
          (Filter.eventually_of_mem self_mem_nhdsWithin fun ρ (hρ : 0 < ρ) ↦
            ballRatioInf_le_of_mem hxS hρ)
      have hL_eq : ((volume.rnDeriv ν x)⁻¹).toReal = standardnessConstant S ν :=
        le_antisymm hle_upper hle_lower
      rwa [hL_eq] at htend_real
    · exact Or.inl hxE
  exact nonpos_iff_eq_zero.mp
    ((measure_mono hsub).trans
      ((measure_union_le _ _).trans_eq (by rw [hE_compl, hnull_eq, add_zero])))

private lemma tendsto_log_div_self_nat_local :
    Tendsto (fun n : ℕ ↦ Real.log n / (n : ℝ)) atTop (𝓝 0) := by
  have hreal : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
  exact hreal.comp tendsto_natCast_atTop_atTop

private lemma isInsideBallRolling_closedBall_unit [NeZero d] :
    IsInsideBallRolling (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) 1 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by infer_instance
  refine isInsideBallRolling_iff.mpr ⟨zero_lt_one, Metric.isClosed_closedBall, fun s hs ↦ ?_⟩
  rw [frontier_closedBall (0 : EuclideanSpace ℝ (Fin d)) one_ne_zero] at hs
  exact ⟨0, Metric.mem_closedBall_self zero_le_one,
    Metric.sphere_subset_closedBall hs, Set.Subset.rfl⟩

private lemma isOutsideRolling_closedBall_unit [NeZero d] :
    IsOutsideRolling (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) (1 / 2) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by infer_instance
  refine isOutsideRolling_iff.mpr ⟨by norm_num, Metric.isClosed_closedBall, fun s hs ↦ ?_⟩
  have hfr : frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) =
      Metric.sphere 0 1 := frontier_closedBall 0 one_ne_zero
  rw [hfr] at hs ⊢
  have hs_norm : ‖s‖ = 1 := by simpa using hs
  refine ⟨(3 / 2 : ℝ) • s, ?_, Set.Subset.antisymm ?_ ?_⟩
  · simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2), hs_norm, mul_one]
    norm_num
  · rintro y ⟨hy_ball, hy_sph⟩
    have hy_norm : ‖y‖ = 1 := by simpa using hy_sph
    have hy_dist : ‖y - (3 / 2 : ℝ) • s‖ ≤ 1 / 2 :=
      dist_eq_norm y _ ▸ Metric.mem_closedBall.mp hy_ball
    have hsq_le : ‖y - (3 / 2 : ℝ) • s‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_pos (by norm_num)]; exact hy_dist)
    have hexp : ‖y - (3 / 2 : ℝ) • s‖ ^ 2 = 13 / 4 - 3 * ⟪y, s⟫_ℝ := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2),
        real_inner_smul_right, hy_norm, hs_norm]
      ring
    have hdiff : ‖y - s‖ ^ 2 = 2 - 2 * ⟪y, s⟫_ℝ := by
      rw [norm_sub_sq_real, hy_norm, hs_norm]; ring
    have hzero : ‖y - s‖ ^ 2 ≤ 0 := by linarith
    have heq0 : ‖y - s‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hzero (sq_nonneg _))
    exact Set.mem_singleton_iff.mpr (sub_eq_zero.mp (norm_eq_zero.mp heq0))
  · refine Set.singleton_subset_iff.mpr ⟨Metric.mem_closedBall.mpr ?_, hs⟩
    have hdiff_s : s - (3 / 2 : ℝ) • s = -((1 / 2 : ℝ) • s) := by ext i; simp; ring
    rw [dist_eq_norm, hdiff_s, norm_neg, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), hs_norm, mul_one]

private lemma slln_indicator_infinitePi
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : MeasurableSet G) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ν),
      Tendsto (fun n : ℕ ↦
        (∑ i : Fin n, G.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) (ω i.val)) / (n : ℝ))
        atTop (𝓝 (ν.real G)) := by
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := G.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ)
  have hint : Integrable φ ν := by
    refine Integrable.of_bound ((measurable_const (a := (1 : ℝ))).indicator hG).aestronglyMeasurable
      1 (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ G <;> simp [φ, hx]
  have hint_eq : ∫ y, φ y ∂ν = ν.real G := by
    simp [φ, integral_indicator_one hG]
  filter_upwards [TauCeti.Probability.strong_law_ae_infinitePi ν hint] with ω hω
  rw [hint_eq] at hω
  refine hω.congr fun n ↦ ?_
  rw [smul_eq_mul, inv_mul_eq_div, ← Fin.sum_univ_eq_sum_range]

private lemma card_biasCorrectedIndexSet_div_le_indicator_avg_dichotomy
    {S : Set (EuclideanSpace ℝ (Fin d))} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {n : ℕ} {ω : ℕ → EuclideanSpace ℝ (Fin d)} (hωS : ∀ i : Fin n, ω i.val ∈ S)
    {r η : ℝ} (hr : 0 < r) (hη1 : η ≤ 1)
    {G : Set (EuclideanSpace ℝ (Fin d))}
    (hCG : {x ∈ S | ν.real (Metric.closedBall x r) / (r ^ d * unitBallVol d) ≤
      standardnessConstant S ν + η} ⊆ G)
    (hplug_eta : plugInStandardness (fun i : Fin n ↦ ω i.val) r ≤ standardnessConstant S ν + η / 3)
    (hplug_one : plugInStandardness (fun i : Fin n ↦ ω i.val) r ≤ standardnessConstant S ν + 1)
    (hr_small : (standardnessConstant S ν + 1) * unitBallVol d * r ^ ((d : ℝ) / 2) ≤ η / 3)
    (hdichot : ∀ j : Fin n,
      (ν.real (Metric.closedBall (ω j.val) r) / (r ^ d * unitBallVol d) ≤
        2 * (standardnessConstant S ν + 2) ∧
        |plugInBallDensity (fun i : Fin n ↦ ω i.val) r (ω j.val) -
          ν.real (Metric.closedBall (ω j.val) r) / (r ^ d * unitBallVol d)| < η / 3) ∨
      (2 * (standardnessConstant S ν + 2) <
        ν.real (Metric.closedBall (ω j.val) r) / (r ^ d * unitBallVol d) ∧
        standardnessConstant S ν + 2 <
          plugInBallDensity (fun i : Fin n ↦ ω i.val) r (ω j.val))) :
    ((biasCorrectedIndexSet (fun i : Fin n ↦ ω i.val) r).card : ℝ) / (n : ℝ) ≤
      (∑ i : Fin n, G.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) (ω i.val)) / (n : ℝ) := by
  classical
  let X : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ ω i.val
  have hmemG : ∀ i ∈ biasCorrectedIndexSet X r, ω i.val ∈ G := by
    intro i hi
    have hi_le := mem_biasCorrectedIndexSet_iff.mp hi
    have hfac_nn : 0 ≤ unitBallVol d * r ^ ((d : ℝ) / 2) :=
      mul_nonneg (unitBallVol_pos d).le (Real.rpow_nonneg hr.le _)
    have h1 : plugInBallDensity X r (X i) ≤ standardnessConstant S ν + 2 * η / 3 := by
      have hprod : plugInStandardness X r * (1 + unitBallVol d * r ^ ((d : ℝ) / 2)) ≤
          (standardnessConstant S ν + η / 3) +
            (standardnessConstant S ν + 1) * unitBallVol d * r ^ ((d : ℝ) / 2) := by
        calc plugInStandardness X r * (1 + unitBallVol d * r ^ ((d : ℝ) / 2))
            = plugInStandardness X r +
                plugInStandardness X r * (unitBallVol d * r ^ ((d : ℝ) / 2)) := by ring
          _ ≤ (standardnessConstant S ν + η / 3) +
                (standardnessConstant S ν + 1) * (unitBallVol d * r ^ ((d : ℝ) / 2)) := by
              gcongr
          _ = (standardnessConstant S ν + η / 3) +
                (standardnessConstant S ν + 1) * unitBallVol d * r ^ ((d : ℝ) / 2) := by ring
      linarith
    rcases hdichot i with ⟨_, hconc_i⟩ | ⟨_, hlarge_i⟩
    · have h2 := (abs_sub_lt_iff.mp hconc_i).2
      refine hCG ⟨hωS i, ?_⟩
      dsimp [X] at h1 h2
      linarith
    · dsimp [X] at h1
      linarith
  have hcard_le : ((biasCorrectedIndexSet X r).card : ℝ) ≤
      ∑ i : Fin n, G.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) (ω i.val) := by
    have hsum_eq : (∑ i : Fin n, if i ∈ biasCorrectedIndexSet X r then (1 : ℝ) else 0) =
        ((biasCorrectedIndexSet X r).card : ℝ) := by
      rw [biasCorrectedIndexSet_def]
      simp [Finset.sum_boole]
    rw [← hsum_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i ∈ biasCorrectedIndexSet X r
    · simp [hi, hmemG i hi]
    · simp only [hi, ↓reduceIte]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  exact div_le_div_of_nonneg_right hcard_le (Nat.cast_nonneg n)

end SesgoHelpers

/-! ### 2. Main Consistency Theorems for `sesgo` -/

section MainTheorems

/-- Almost-sure consistency of the plug-in standardness estimator $\hat{\Upsilon}_n$ under the
Bernstein volume-concentration rate $n r_n^d / \log n \to \infty$ ($r_n \to 0^+$ eventually
positive). -/
theorem tendsto_plugInStandardness_ae_of_volume_rate {d : ℕ} [NeZero d]
    {S : Set (EuclideanSpace ℝ (Fin d))} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ν] (hS_compact : IsCompact S) (hS_supp : S = ν.support)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsphere : ∀ x ∈ S, ∀ r : ℝ, 0 < r → r < r₀ → ν (frontier (Metric.closedBall x r)) = 0)
    (hH1 : SatisfiesH1 ν)
    {r : ℕ → ℝ} (hr_pos : ∀ᶠ n in atTop, 0 < r n) (hr_lim : Tendsto r atTop (𝓝 0))
    (hrate : Tendsto (fun n : ℕ ↦ (n : ℝ) * (r n) ^ d / Real.log n) atTop atTop) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ν),
      Tendsto (fun n ↦ plugInStandardness (fun i : Fin n ↦ ω i.val) (r n))
        atTop (𝓝 (standardnessConstant S ν)) := by
  have hd_pos : 0 < d := NeZero.pos d
  have hS_ne : S.Nonempty := hS_supp ▸ support_nonempty_of_isProbabilityMeasure ν
  have hStd : IsStandardWith S ν := hS_supp ▸ hH1.isStandardWith
  have hinf_lim : Tendsto (ballRatioInf S ν) (𝓝[>] 0) (𝓝 (standardnessConstant S ν)) :=
    hS_supp ▸ hH1.tendsto_ballRatioInf_standardnessConstant
  let Υ : ℝ := standardnessConstant S ν
  have hΥ_nn : 0 ≤ Υ := standardnessConstant_nonneg S ν
  obtain ⟨K, hK_pos, hcov_ae⟩ := ae_eventually_hausdorff_sample_cover hS_compact hS_supp hStd
  let εn : ℕ → ℝ := fun n ↦ K * (Real.log n / (n : ℝ)) ^ (1 / (d : ℝ))
  have heps_div_r : Tendsto (fun n ↦ εn n / r n) atTop (𝓝 0) :=
    tendsto_log_div_self_rpow_div_of_volume_rate hr_pos hrate K
  have heps_lim : Tendsto εn atTop (𝓝 0) := by
    have hd_real : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
    have h0 : Tendsto (fun n : ℕ ↦ (Real.log n / (n : ℝ)) ^ (1 / (d : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.zero_rpow (one_div_ne_zero hd_real.ne')] using
        ((Real.continuousAt_rpow_const 0 (1 / (d : ℝ)) (Or.inr (by positivity))).tendsto).comp
          tendsto_log_div_self_nat_local
    simpa only [mul_zero] using h0.const_mul K
  have hr_nhdsGT : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hr_lim, hr_pos⟩
  have hrad_lim : Tendsto (fun n ↦ r n + εn n) atTop (𝓝 0) := by
    simpa only [add_zero] using hr_lim.add heps_lim
  have hrad_nhdsGT : Tendsto (fun n ↦ r n + εn n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hrad_lim, ?_⟩
    filter_upwards [eventually_ge_atTop 4, hr_pos] with n hn4 hrn
    have hlog : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one (one_le_log_of_four_le hn4)
    have heps_nn : 0 ≤ εn n := by dsimp [εn]; positivity
    exact Set.mem_Ioi.mpr (by linarith)
  have hinf_r : Tendsto (fun n ↦ ballRatioInf S ν (r n)) atTop (𝓝 Υ) :=
    hinf_lim.comp hr_nhdsGT
  have hinf_rad : Tendsto (fun n ↦ ballRatioInf S ν (r n + εn n)) atTop (𝓝 Υ) :=
    hinf_lim.comp hrad_nhdsGT
  have hupp_seq : Tendsto (fun n ↦ (1 + εn n / r n) ^ d * ballRatioInf S ν (r n + εn n))
      atTop (𝓝 Υ) := by
    have h1 : Tendsto (fun n ↦ (1 + εn n / r n) ^ d) atTop (𝓝 1) := by
      simpa only [add_zero, one_pow] using
        ((tendsto_const_nhds (x := (1 : ℝ))).add heps_div_r).pow d
    simpa only [one_mul] using h1.mul hinf_rad
  set M : ℝ := 2 ^ (d + 1) * (Υ + 2)
  have h2d_ge1 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have hM_half_ge : Υ + 2 ≤ M / 2 := by
    have hM_half : M / 2 = 2 ^ d * (Υ + 2) := by dsimp [M]; rw [pow_succ]; ring
    rw [hM_half]
    nlinarith
  have hM_ge1 : 1 ≤ M := by linarith
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  have h_inv_nat : ∀ k : ℕ,
      ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ν), ∀ᶠ n in atTop,
        |plugInStandardness (fun i : Fin n ↦ ω i.val) (r n) - Υ| < 1 / ((k : ℝ) + 1) := by
    intro k
    set δ : ℝ := 1 / ((k : ℝ) + 1)
    have hδ_pos : 0 < δ := by positivity
    set η : ℝ := δ / 2
    have hη_pos : 0 < η := half_pos hδ_pos
    set ε : ℝ := min (η / M) (1 / 2)
    have hε_pos : 0 < ε := lt_min (div_pos hη_pos hM_pos) (by norm_num)
    have hε_le1 : ε ≤ 1 := (min_le_right _ _).trans (by norm_num)
    have hεM_le : ε * M ≤ η := by
      calc ε * M ≤ (η / M) * M := mul_le_mul_of_nonneg_right (min_le_left _ _) hM_pos.le
        _ = η := div_mul_cancel₀ η hM_pos.ne'
    have hconc_ae := ae_eventually_forall_plugInBallDensity_sub_lt_max ν hr_pos hrate hε_pos hε_le1
    filter_upwards [hcov_ae, hconc_ae, ae_forall_mem_support_infinitePi ν] with ω hcov hconc hsupp
    filter_upwards [hcov, hconc, eventually_ge_atTop 4, hr_pos,
      hrad_lim.eventually (Iio_mem_nhds hr₀),
      heps_div_r.eventually (Iio_mem_nhds zero_lt_one),
      hinf_r.eventually (Ioo_mem_nhds (by linarith : Υ - η < Υ) (by linarith : Υ < Υ + 1)),
      hinf_rad.eventually (Iio_mem_nhds (by linarith : Υ < Υ + 1)),
      hupp_seq.eventually (Iio_mem_nhds (by linarith : Υ < Υ + η))]
      with n hcov_n hconc_n hn4 hrn hrad_r₀ heps_r1 hinf_rn hinf_radn hupp_n
    have hn_pos : 0 < n := by omega
    have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one (one_le_log_of_four_le hn4)
    have heps_pos : 0 < εn n := by dsimp [εn]; positivity
    have hrad_pos : 0 < r n + εn n := add_pos hrn heps_pos
    let X : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ ω i.val
    have hdichot : ∀ j : Fin n,
        (ν.real (Metric.closedBall (X j) (r n)) / ((r n) ^ d * unitBallVol d) ≤ M ∧
          |plugInBallDensity X (r n) (X j) -
            ν.real (Metric.closedBall (X j) (r n)) / ((r n) ^ d * unitBallVol d)| < η) ∨
        (M < ν.real (Metric.closedBall (X j) (r n)) / ((r n) ^ d * unitBallVol d) ∧
          M / 2 < plugInBallDensity X (r n) (X j)) := fun j ↦
      ballDensity_dichotomy_of_sub_lt_max hM_ge1 hε_pos.le hεM_le (min_le_right _ _) (hconc_n j)
    have hlow_plug : Υ - δ < plugInStandardness X (r n) := by
      rw [plugInStandardness_of_pos hn_pos]
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf'
        (⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin n)).Nonempty)
        (fun j : Fin n ↦ plugInBallDensity X (r n) (X j))
      rw [hj₀]
      rcases hdichot j₀ with ⟨_, hclose⟩ | ⟨_, hlarge⟩
      · have htrue_ge := ballRatioInf_le_of_mem (ν := ν) (hS_supp ▸ hsupp j₀.val) hrn
        have hc := (abs_lt.mp hclose).1
        have hr_gt := (Set.mem_Ioo.mp hinf_rn).1
        dsimp [η] at *; linarith
      · linarith
    have hupp_plug : plugInStandardness X (r n) < Υ + δ := by
      obtain ⟨y, hyS, _, hy_eq⟩ := exists_mem_argMin_closedBall_of_isCompact hS_compact hS_ne
        hrad_pos fun x hx ↦ hsphere x hx (r n + εn n) hrad_pos (Set.mem_Iio.mp hrad_r₀)
      obtain ⟨i₀, hi₀_dist⟩ := hcov_n y hyS
      have hball_sub : Metric.closedBall (X i₀) (r n) ⊆ Metric.closedBall y (r n + εn n) :=
        fun z hz ↦ by
          rw [Metric.mem_closedBall] at hz ⊢
          exact (dist_triangle z (X i₀) y).trans (add_le_add hz hi₀_dist)
      have hω_pos : 0 < unitBallVol d := unitBallVol_pos d
      have htrue_i₀ : ν.real (Metric.closedBall (X i₀) (r n)) / ((r n) ^ d * unitBallVol d) ≤
          (1 + εn n / r n) ^ d * ballRatioInf S ν (r n + εn n) := by
        have hratio_eq : (r n + εn n) / r n = 1 + εn n / r n := by field_simp [hrn.ne']
        calc ν.real (Metric.closedBall (X i₀) (r n)) / ((r n) ^ d * unitBallVol d)
            ≤ ν.real (Metric.closedBall y (r n + εn n)) / ((r n) ^ d * unitBallVol d) :=
                div_le_div_of_nonneg_right (measureReal_mono hball_sub (measure_ne_top ν _))
                  (by positivity)
          _ = ((r n + εn n) / r n) ^ d *
                (ν.real (Metric.closedBall y (r n + εn n)) /
                  ((r n + εn n) ^ d * unitBallVol d)) := by
                rw [div_pow]; field_simp [hrn.ne', hrad_pos.ne', hω_pos.ne']
          _ = (1 + εn n / r n) ^ d * ballRatioInf S ν (r n + εn n) := by rw [hratio_eq, ← hy_eq]
      have hDi₀_le_M :
          ν.real (Metric.closedBall (X i₀) (r n)) / ((r n) ^ d * unitBallVol d) ≤ M := by
        have h1_le2 : 1 + εn n / r n ≤ 2 := by linarith [Set.mem_Iio.mp heps_r1]
        have hpow_le : (1 + εn n / r n) ^ d ≤ 2 ^ d :=
          pow_le_pow_left₀ (by positivity) h1_le2 d
        have hinf_le : ballRatioInf S ν (r n + εn n) ≤ Υ + 2 := by
          linarith [Set.mem_Iio.mp hinf_radn]
        have hinf_nn : 0 ≤ ballRatioInf S ν (r n + εn n) :=
          hy_eq ▸ div_nonneg measureReal_nonneg (by positivity)
        calc ν.real (Metric.closedBall (X i₀) (r n)) / ((r n) ^ d * unitBallVol d)
            ≤ (1 + εn n / r n) ^ d * ballRatioInf S ν (r n + εn n) := htrue_i₀
          _ ≤ 2 ^ d * (Υ + 2) := mul_le_mul hpow_le hinf_le hinf_nn (by positivity)
          _ ≤ M := by dsimp [M]; rw [pow_succ]; nlinarith [pow_pos (zero_lt_two' ℝ) d]
      rcases hdichot i₀ with ⟨_, hclose⟩ | ⟨hgt, _⟩
      · have hplug_le := plugInStandardness_le X (r n) i₀
        have hc := (abs_lt.mp hclose).2
        have hupp_lt := Set.mem_Iio.mp hupp_n
        dsimp [η] at *; linarith
      · exact absurd hDi₀_le_M (not_le_of_gt hgt)
    exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  filter_upwards [ae_all_iff.mpr h_inv_nat] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hω k)
  exact ⟨N, fun n hn ↦ (Real.dist_eq _ _ ▸ hN n hn).trans hk⟩

/-- Almost-sure consistency of the bias-corrected estimator $\tilde{\Upsilon}_n$ under the
Bernstein volume-concentration rate $n r_n^d / \log n \to \infty$ and the `ℝ≥0∞`-valued $\liminf$
null-set condition. -/
theorem tendsto_biasCorrectedStandardness_ae_of_volume_rate {d : ℕ} [NeZero d]
    {S : Set (EuclideanSpace ℝ (Fin d))} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ν] (hS_compact : IsCompact S) (hS_supp : S = ν.support)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsphere : ∀ x ∈ S, ∀ r : ℝ, 0 < r → r < r₀ → ν (frontier (Metric.closedBall x r)) = 0)
    (hH1 : SatisfiesH1 ν)
    {r : ℕ → ℝ} (hr_pos : ∀ᶠ n in atTop, 0 < r n) (hr_lim : Tendsto r atTop (𝓝 0))
    (hrate : Tendsto (fun n : ℕ ↦ (n : ℝ) * (r n) ^ d / Real.log n) atTop atTop)
    (hnull : ν {x ∈ S | Filter.liminf
      (fun ρ ↦ ν (Metric.closedBall x ρ) / volume (Metric.closedBall x ρ)) (𝓝[>] 0) ≤
      ENNReal.ofReal (standardnessConstant S ν)} = 0) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ν),
      Tendsto (fun n ↦ biasCorrectedStandardness (fun i : Fin n ↦ ω i.val) (r n))
        atTop (𝓝 (standardnessConstant S ν)) := by
  let P : Measure (ℕ → EuclideanSpace ℝ (Fin d)) := Measure.infinitePi fun _ : ℕ ↦ ν
  let Υ : ℝ := standardnessConstant S ν
  have hΥ_nn : 0 ≤ Υ := standardnessConstant_nonneg S ν
  have hS_closed : IsClosed S := hS_compact.isClosed
  have hplug_ae : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ plugInStandardness (fun i : Fin n ↦ ω i.val) (r n)) atTop (𝓝 Υ) :=
    tendsto_plugInStandardness_ae_of_volume_rate hS_compact hS_supp hr₀ hsphere hH1 hr_pos hr_lim
      hrate
  have hr_nhdsGT : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hr_lim, hr_pos⟩
  have hr_half_lim : Tendsto (fun n : ℕ ↦ (Υ + 1) * unitBallVol d * (r n) ^ ((d : ℝ) / 2))
      atTop (𝓝 0) := by
    have hd2_pos : (0 : ℝ) < (d : ℝ) / 2 := half_pos (Nat.cast_pos.mpr (NeZero.pos d))
    have h0 : Tendsto (fun n : ℕ ↦ (r n) ^ ((d : ℝ) / 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.zero_rpow hd2_pos.ne'] using
        ((Real.continuousAt_rpow_const 0 ((d : ℝ) / 2) (Or.inr hd2_pos.le)).tendsto).comp hr_lim
    simpa only [mul_zero] using h0.const_mul ((Υ + 1) * unitBallVol d)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hr_pos
  let C : ℝ → ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun η n ↦
    {x ∈ S | ν.real (Metric.closedBall x (r n)) / ((r n) ^ d * unitBallVol d) ≤ Υ + η}
  have hC_meas : ∀ η : ℝ, ∀ n : ℕ, MeasurableSet (C η n) := fun η n ↦
    measurableSet_sublevel_closedBall hS_closed ν (r n) (Υ + η)
  let G : ℝ → ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun η m ↦ ⋃ n ≥ M₀ + m, C η n
  have hG_meas : ∀ η : ℝ, ∀ m : ℕ, MeasurableSet (G η m) := fun η m ↦
    MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hC_meas η n
  have hG_anti : ∀ η : ℝ, Antitone (G η) := fun η m₁ m₂ hm ↦
    Set.iUnion₂_mono' fun n hn ↦ ⟨n, by omega, Set.Subset.rfl⟩
  let H : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun k ↦ ⋂ m : ℕ, G (1 / ((k : ℝ) + 1)) m
  have hH_meas : ∀ k : ℕ, MeasurableSet (H k) := fun k ↦
    MeasurableSet.iInter fun m ↦ hG_meas (1 / ((k : ℝ) + 1)) m
  have hH_anti : Antitone H := fun k₁ k₂ hk ↦ by
    refine Set.iInter_mono fun m ↦ Set.iUnion₂_mono fun n _ x hx ↦ ?_
    have hη_le : 1 / ((k₂ : ℝ) + 1) ≤ 1 / ((k₁ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    exact ⟨hx.1, hx.2.trans (by linarith)⟩
  have hH_sub_liminf : ∀ k : ℕ, H k ⊆ {x ∈ S | Filter.liminf
      (fun ρ ↦ ν (Metric.closedBall x ρ) / volume (Metric.closedBall x ρ)) (𝓝[>] 0) ≤
      ENNReal.ofReal (Υ + 1 / ((k : ℝ) + 1))} := by
    intro k x hx
    rw [Set.mem_iInter] at hx
    obtain ⟨n₀, _, hxC₀⟩ := Set.mem_iUnion₂.mp (hx 0)
    refine ⟨hxC₀.1, Filter.liminf_le_of_frequently_le ?_⟩
    refine hr_nhdsGT.frequently (Filter.frequently_atTop.mpr fun N ↦ ?_)
    obtain ⟨n, hn, hxC⟩ := Set.mem_iUnion₂.mp (hx N)
    refine ⟨n, by omega, ?_⟩
    have hrn : 0 < r n := hM₀ n (by omega)
    have hvol_pos : 0 < (r n) ^ d * unitBallVol d := mul_pos (pow_pos hrn d) (unitBallVol_pos d)
    have hratio : ν (Metric.closedBall x (r n)) / volume (Metric.closedBall x (r n)) =
        ENNReal.ofReal (ν.real (Metric.closedBall x (r n)) / ((r n) ^ d * unitBallVol d)) := by
      rw [ENNReal.ofReal_div_of_pos hvol_pos, ofReal_measureReal (measure_ne_top ν _),
        volume_closedBall_euclidean x hrn.le]
    rw [hratio]
    exact ENNReal.ofReal_le_ofReal hxC.2
  have hH_iInter_null : ν (⋂ k : ℕ, H k) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) hnull
    rw [Set.mem_iInter] at hx
    have hx0 := hH_sub_liminf 0 (hx 0)
    refine ⟨hx0.1, ?_⟩
    have hlim_rhs : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (Υ + 1 / ((k : ℝ) + 1)))
        atTop (𝓝 (ENNReal.ofReal Υ)) := by
      have hreal : Tendsto (fun k : ℕ ↦ Υ + 1 / ((k : ℝ) + 1)) atTop (𝓝 Υ) := by
        simpa only [add_zero] using
          (tendsto_const_nhds (x := Υ)).add tendsto_one_div_add_atTop_nhds_zero_nat
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
    exact ge_of_tendsto hlim_rhs (Eventually.of_forall fun k ↦ (hH_sub_liminf k (hx k)).2)
  have hH_lim : Tendsto (fun k : ℕ ↦ ν.real (H k)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (fun k ↦ (hH_meas k).nullMeasurableSet)
      hH_anti ⟨0, measure_ne_top ν _⟩
    rw [hH_iInter_null] at h
    exact ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h).congr fun _ ↦ rfl
  set M_dens : ℝ := 2 * (Υ + 2)
  have hM_ge1 : 1 ≤ M_dens := by dsimp [M_dens]; linarith
  have hM_pos : 0 < M_dens := lt_of_lt_of_le zero_lt_one hM_ge1
  have h_prop_inv_nat : ∀ q : ℕ,
      ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
        ((biasCorrectedIndexSet (fun i : Fin n ↦ ω i.val) (r n)).card : ℝ) / (n : ℝ) <
          1 / ((q : ℝ) + 1) := by
    intro q
    set ε : ℝ := 1 / ((q : ℝ) + 1)
    have hε_pos : 0 < ε := by positivity
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hH_lim (ε / 4) (by positivity)
    have hHk_lt : ν.real (H k) < ε / 4 := by
      have h := Real.dist_eq _ _ ▸ hk k le_rfl
      rw [sub_zero, abs_of_nonneg measureReal_nonneg] at h
      exact h
    set η : ℝ := 1 / ((k : ℝ) + 1)
    have hη_pos : 0 < η := by positivity
    have hη_le1 : η ≤ 1 := by
      dsimp [η]
      exact div_le_one_of_le₀ (by exact_mod_cast Nat.le_add_left 1 k) (by positivity)
    have hG_lim : Tendsto (fun m : ℕ ↦ ν.real (G η m)) atTop (𝓝 (ν.real (H k))) := by
      have h := tendsto_measure_iInter_atTop (fun m ↦ (hG_meas η m).nullMeasurableSet)
        (hG_anti η) ⟨0, measure_ne_top ν _⟩
      exact ((ENNReal.continuousAt_toReal (measure_ne_top ν _)).tendsto.comp h).congr fun _ ↦ rfl
    obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp hG_lim (ε / 4) (by positivity)
    have hGm_lt : ν.real (G η m) < ε / 2 := by
      have h := Real.dist_eq _ _ ▸ hm m le_rfl
      linarith [(abs_lt.mp h).2]
    set ε_b : ℝ := min ((η / 3) / M_dens) (1 / 2)
    have hεb_pos : 0 < ε_b := lt_min (div_pos (by positivity) hM_pos) (by norm_num)
    have hεb_le1 : ε_b ≤ 1 := (min_le_right _ _).trans (by norm_num)
    have hεb_M : ε_b * M_dens ≤ η / 3 := by
      calc ε_b * M_dens ≤ ((η / 3) / M_dens) * M_dens :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hM_pos.le
        _ = η / 3 := div_mul_cancel₀ _ hM_pos.ne'
    have hconc_ae := ae_eventually_forall_plugInBallDensity_sub_lt_max ν hr_pos hrate
      hεb_pos hεb_le1
    have hslln_ae := slln_indicator_infinitePi (ν := ν) (hG_meas η m)
    filter_upwards [hplug_ae, hconc_ae, hslln_ae, ae_forall_mem_support_infinitePi ν] with
      ω hω_plug hω_conc hω_slln hω_supp
    filter_upwards [eventually_ge_atTop (max (M₀ + m) 1),
      hω_plug.eventually (Iic_mem_nhds (by linarith : Υ < Υ + η / 3)),
      hω_plug.eventually (Iic_mem_nhds (by linarith : Υ < Υ + 1)),
      hr_half_lim.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < η / 3)),
      hω_conc,
      hω_slln.eventually (Iio_mem_nhds (by linarith : ν.real (G η m) < ε / 2))] with
      n hn_ge hplug_eta hplug_one hr_small hconc_n hslln_n
    have hrn : 0 < r n := hM₀ n (by omega)
    have hCG : C η n ⊆ G η m :=
      Set.subset_iUnion₂_of_subset n (by omega) Set.Subset.rfl
    have hdichot_n : ∀ j : Fin n,
        (ν.real (Metric.closedBall (ω j.val) (r n)) / ((r n) ^ d * unitBallVol d) ≤
          2 * (Υ + 2) ∧
          |plugInBallDensity (fun i : Fin n ↦ ω i.val) (r n) (ω j.val) -
            ν.real (Metric.closedBall (ω j.val) (r n)) / ((r n) ^ d * unitBallVol d)| < η / 3) ∨
        (2 * (Υ + 2) <
          ν.real (Metric.closedBall (ω j.val) (r n)) / ((r n) ^ d * unitBallVol d) ∧
          Υ + 2 < plugInBallDensity (fun i : Fin n ↦ ω i.val) (r n) (ω j.val)) := by
      intro j
      have hd_j :=
        ballDensity_dichotomy_of_sub_lt_max hM_ge1 hεb_pos.le hεb_M (min_le_right _ _) (hconc_n j)
      simpa only [M_dens, show (2 * (Υ + 2)) / 2 = Υ + 2 by ring] using hd_j
    have hle_avg := card_biasCorrectedIndexSet_div_le_indicator_avg_dichotomy (S := S) (ν := ν)
      (fun i ↦ hS_supp ▸ hω_supp i.val) hrn hη_le1 hCG
      (Set.mem_Iic.mp hplug_eta) (Set.mem_Iic.mp hplug_one)
      (Set.mem_Iic.mp hr_small) hdichot_n
    exact hle_avg.trans_lt ((Set.mem_Iio.mp hslln_n).trans_le (by linarith))
  have hprop_ae : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦
        ((biasCorrectedIndexSet (fun i : Fin n ↦ ω i.val) (r n)).card : ℝ) / (n : ℝ))
        atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.mpr h_prop_inv_nat] with ω hω
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨q, hq⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hω q)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact (hN n hn).trans hq
  filter_upwards [hplug_ae, hprop_ae] with ω hω_plug hω_prop
  have hlim : Tendsto (fun n ↦
      plugInStandardness (fun i : Fin n ↦ ω i.val) (r n) *
        (1 + ((biasCorrectedIndexSet (fun i : Fin n ↦ ω i.val) (r n)).card : ℝ) / (n : ℝ)))
      atTop (𝓝 (Υ * (1 + 0))) :=
    hω_plug.mul (tendsto_const_nhds.add hω_prop)
  simpa only [biasCorrectedStandardness_def, add_zero, mul_one] using hlim

/-- Almost-sure consistency of the bias-corrected estimator $\tilde{\Upsilon}_n$ under the
Bernstein volume-concentration rate $n r_n^d / \log n \to \infty$ and the exact null-set hypothesis
`hipaux` ($\nu(\{x \in S : \lim_{r \to 0^+} \nu(\overline{B}(x, r)) / (r^d \omega_d) =
\Upsilon(S, \nu)\}) = 0$). -/
theorem tendsto_biasCorrectedStandardness_ae_of_volume_rate_and_tendsto {d : ℕ} [NeZero d]
    {S : Set (EuclideanSpace ℝ (Fin d))} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ν] (hS_compact : IsCompact S) (hS_supp : S = ν.support)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsphere : ∀ x ∈ S, ∀ r : ℝ, 0 < r → r < r₀ → ν (frontier (Metric.closedBall x r)) = 0)
    (hH1 : SatisfiesH1 ν)
    {r : ℕ → ℝ} (hr_pos : ∀ᶠ n in atTop, 0 < r n) (hr_lim : Tendsto r atTop (𝓝 0))
    (hrate : Tendsto (fun n : ℕ ↦ (n : ℝ) * (r n) ^ d / Real.log n) atTop atTop)
    (hnull_eq : ν {x ∈ S |
      Tendsto (fun ρ ↦ ν.real (Metric.closedBall x ρ) / (ρ ^ d * unitBallVol d))
        (𝓝[>] 0) (𝓝 (standardnessConstant S ν))} = 0) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ν),
      Tendsto (fun n ↦ biasCorrectedStandardness (fun i : Fin n ↦ ω i.val) (r n))
        atTop (𝓝 (standardnessConstant S ν)) :=
  tendsto_biasCorrectedStandardness_ae_of_volume_rate hS_compact hS_supp hr₀ hsphere hH1
    hr_pos hr_lim hrate (measure_liminf_le_eq_zero_of_tendsto_eq_zero hS_supp hH1 hnull_eq)

/-- Bias-corrected consistency (`sesgo`) under the hypotheses of `th:esti`: if the set of points
$x \in S$ where the `ℝ≥0∞`-valued $\liminf_{r \to 0^+} \nu(\overline{B}(x, r)) /
\mu(\overline{B}(x, r))$ is at most $\Upsilon(S, \nu)$ has $\nu$-measure zero, then
$\tilde{\Upsilon}_n = \hat{\Upsilon}_n (1 + \#\mathcal{A}_n / n)$ satisfies
$\tilde{\Upsilon}_n \to \Upsilon(S, \nu)$ almost surely. -/
theorem tendsto_biasCorrectedStandardness_ae {d : ℕ} [NeZero d]
    {S : Set (EuclideanSpace ℝ (Fin d))} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ν] (hS_compact : IsCompact S) (hS_supp : S = ν.support)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsphere : ∀ x ∈ S, ∀ r : ℝ, 0 < r → r < r₀ → ν (frontier (Metric.closedBall x r)) = 0)
    (hH1 : SatisfiesH1 ν)
    {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_lim : Tendsto r atTop (𝓝 0))
    (hrate : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / (d : ℝ)) * (r n) ^ (2 * d) /
      (Real.log n) ^ (1 / (d : ℝ))) atTop atTop)
    (hnull : ν {x ∈ S | Filter.liminf
      (fun ρ ↦ ν (Metric.closedBall x ρ) / volume (Metric.closedBall x ρ)) (𝓝[>] 0) ≤
      ENNReal.ofReal (standardnessConstant S ν)} = 0) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ν),
      Tendsto (fun n ↦ biasCorrectedStandardness (fun i : Fin n ↦ ω i.val) (r n))
        atTop (𝓝 (standardnessConstant S ν)) :=
  tendsto_biasCorrectedStandardness_ae_of_volume_rate hS_compact hS_supp hr₀ hsphere hH1
    (Eventually.of_forall hr_pos) hr_lim
    (rate_rpow_inv_d_implies_volume_rate hr_pos hr_lim hrate) hnull

/-- Bias-corrected consistency (`sesgo`) under the hypotheses of `th:esti` and the exact null-set
condition `hipaux` ($\nu(\{x \in S : \lim_{r \to 0^+} \nu(\overline{B}(x, r)) / (r^d \omega_d) =
\Upsilon(S, \nu)\}) = 0$), proved unconditionally via Besicovitch differentiation. -/
theorem tendsto_biasCorrectedStandardness_ae_of_tendsto {d : ℕ} [NeZero d]
    {S : Set (EuclideanSpace ℝ (Fin d))} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ν] (hS_compact : IsCompact S) (hS_supp : S = ν.support)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsphere : ∀ x ∈ S, ∀ r : ℝ, 0 < r → r < r₀ → ν (frontier (Metric.closedBall x r)) = 0)
    (hH1 : SatisfiesH1 ν)
    {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr_lim : Tendsto r atTop (𝓝 0))
    (hrate : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / (d : ℝ)) * (r n) ^ (2 * d) /
      (Real.log n) ^ (1 / (d : ℝ))) atTop atTop)
    (hnull_eq : ν {x ∈ S |
      Tendsto (fun ρ ↦ ν.real (Metric.closedBall x ρ) / (ρ ^ d * unitBallVol d))
        (𝓝[>] 0) (𝓝 (standardnessConstant S ν))} = 0) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ν),
      Tendsto (fun n ↦ biasCorrectedStandardness (fun i : Fin n ↦ ω i.val) (r n))
        atTop (𝓝 (standardnessConstant S ν)) :=
  tendsto_biasCorrectedStandardness_ae hS_compact hS_supp hr₀ hsphere hH1 hr_pos hr_lim hrate
    (measure_liminf_le_eq_zero_of_tendsto_eq_zero hS_supp hH1 hnull_eq)

/-! ### 3. Properties, Rate Incompatibility, and Bernstein Consistency at `biasCorrectedRadius` -/

/-- For $d \ge 1$, the bias-correction radius $r_n = (\log n / n)^{1 / (2d)}$ converges to $0$ as
$n \to \infty$. -/
theorem tendsto_biasCorrectedRadius_zero (d : ℕ) :
    Tendsto (biasCorrectedRadius d) atTop (𝓝 0) := by
  by_cases hd0 : d = 0
  · have hfn : biasCorrectedRadius d = fun _ ↦ 0 := by
      ext n; simp [biasCorrectedRadius_def, hd0]
    rw [hfn]
    exact tendsto_const_nhds
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
    have hexp_pos : (0 : ℝ) < 1 / (2 * (d : ℝ)) := by positivity
    have h0 : Tendsto (fun n : ℕ ↦ (Real.log n / (n : ℝ)) ^ (1 / (2 * (d : ℝ)))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.zero_rpow hexp_pos.ne'] using
        ((Real.continuousAt_rpow_const 0 (1 / (2 * (d : ℝ))) (Or.inr hexp_pos.le)).tendsto).comp
          tendsto_log_div_self_nat_local
    have hfn : biasCorrectedRadius d =
        fun n : ℕ ↦ (Real.log n / (n : ℝ)) ^ (1 / (2 * (d : ℝ))) := by
      ext n; simp [biasCorrectedRadius_def, hd0]
    rwa [hfn]

/-- For $d \ge 1$, the bias-correction radius $r_n = (\log n / n)^{1 / (2d)}$ satisfies the
Bernstein volume-concentration rate $n r_n^d / \log n = \sqrt{n / \log n} \to \infty$ as
$n \to \infty$. -/
theorem tendsto_volume_rate_biasCorrectedRadius {d : ℕ} [NeZero d] :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (biasCorrectedRadius d n) ^ d / Real.log n) atTop atTop := by
  have hd0 : d ≠ 0 := NeZero.ne d
  have hd_real : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  have hu_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log n) atTop atTop := by
    have hnhds : Tendsto (fun n : ℕ ↦ Real.log n / (n : ℝ)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_log_div_self_nat_local, ?_⟩
      filter_upwards [eventually_ge_atTop 4] with n hn4
      have hlog : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one (one_le_log_of_four_le hn4)
      exact Set.mem_Ioi.mpr (div_pos hlog (by positivity))
    exact (Tendsto.inv_tendsto_nhdsGT_zero hnhds).congr fun n ↦ inv_div (Real.log (n : ℝ)) (n : ℝ)
  have hsqrt : Tendsto (fun n : ℕ ↦ ((n : ℝ) / Real.log n) ^ (1 / (2 : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hu_atTop
  refine hsqrt.congr' ?_
  filter_upwards [eventually_ge_atTop 4] with n hn4
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one (one_le_log_of_four_le hn4)
  have hrd : (biasCorrectedRadius d n) ^ d = (Real.log n / (n : ℝ)) ^ (1 / (2 : ℝ)) := by
    have hbcr : biasCorrectedRadius d n = (Real.log n / (n : ℝ)) ^ (1 / (2 * (d : ℝ))) := by
      simp [biasCorrectedRadius_def, hd0]
    rw [hbcr, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]
    congr 1
    field_simp [hd_real]
  rw [hrd, Real.div_rpow hn_pos.le hlog_pos.le, Real.div_rpow hlog_pos.le hn_pos.le]
  have hsq_n : ((n : ℝ) ^ (1 / (2 : ℝ))) ^ 2 = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  have hsq_l : ((Real.log n) ^ (1 / (2 : ℝ))) ^ 2 = Real.log n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le]; norm_num
  have hn_rpow_pos : 0 < (n : ℝ) ^ (1 / (2 : ℝ)) := Real.rpow_pos_of_pos hn_pos _
  have hl_rpow_pos : 0 < (Real.log n) ^ (1 / (2 : ℝ)) := Real.rpow_pos_of_pos hlog_pos _
  calc ((n : ℝ) ^ (1 / (2 : ℝ)) / (Real.log n) ^ (1 / (2 : ℝ)))
      = (((n : ℝ) ^ (1 / (2 : ℝ))) ^ 2) * (Real.log n) ^ (1 / (2 : ℝ)) /
          ((n : ℝ) ^ (1 / (2 : ℝ)) * (((Real.log n) ^ (1 / (2 : ℝ))) ^ 2)) := by
        field_simp [hn_rpow_pos.ne', hl_rpow_pos.ne']
    _ = (n : ℝ) * ((Real.log n) ^ (1 / (2 : ℝ)) / (n : ℝ) ^ (1 / (2 : ℝ))) / Real.log n := by
        rw [hsq_n, hsq_l]; ring

private lemma hoeffding_rate_biasCorrectedRadius_le_inv_sq {d n : ℕ} [NeZero d]
    (hn4 : 4 ≤ n) {b : ℝ} (hb : 1 ≤ b) :
    (n : ℝ) ^ (1 / (d : ℝ)) * (biasCorrectedRadius d n) ^ (2 * d) /
      (b ^ 2 * (Real.log n) ^ (1 / (d : ℝ))) ≤ 1 / b ^ 2 := by
  have hd0 : d ≠ 0 := NeZero.ne d
  have hd1 : 1 ≤ d := NeZero.pos d
  have hd_real_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have h1d_le : 1 / (d : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hd1) hd_real_pos.le
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one (one_le_log_of_four_le hn4)
  have hq_pos : 0 < Real.log (n : ℝ) / (n : ℝ) := div_pos hlog_pos hn_pos
  have hq_le1 : Real.log (n : ℝ) / (n : ℝ) ≤ 1 :=
    (div_le_one hn_pos).mpr
      (by linarith [Real.add_one_le_exp (Real.log (n : ℝ)), Real.exp_log hn_pos])
  have hbcr : biasCorrectedRadius d n = (Real.log n / (n : ℝ)) ^ (1 / (2 * (d : ℝ))) := by
    simp [biasCorrectedRadius_def, hd0]
  have hr2d : (biasCorrectedRadius d n) ^ (2 * d) = Real.log n / (n : ℝ) := by
    rw [hbcr, ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le, Nat.cast_mul, Nat.cast_ofNat,
      one_div_mul_cancel (by positivity), Real.rpow_one]
  have hq_rpow : Real.log n / (n : ℝ) ≤ (Real.log n / (n : ℝ)) ^ (1 / (d : ℝ)) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hq_pos hq_le1 h1d_le
  rw [Real.div_rpow hlog_pos.le hn_pos.le] at hq_rpow
  have hn_rpow_pos : 0 < (n : ℝ) ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos hn_pos _
  have hlog_rpow_pos : 0 < (Real.log n) ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos hlog_pos _
  have hnum_le : (n : ℝ) ^ (1 / (d : ℝ)) * (Real.log n / (n : ℝ)) ≤
      (Real.log n) ^ (1 / (d : ℝ)) := (le_div_iff₀' hn_rpow_pos).mp hq_rpow
  have hb_pos : 0 < b ^ 2 := by nlinarith
  rw [hr2d]
  calc (n : ℝ) ^ (1 / (d : ℝ)) * (Real.log n / (n : ℝ)) /
        (b ^ 2 * (Real.log n) ^ (1 / (d : ℝ)))
      ≤ (Real.log n) ^ (1 / (d : ℝ)) / (b ^ 2 * (Real.log n) ^ (1 / (d : ℝ))) :=
        div_le_div_of_nonneg_right hnum_le (by positivity)
    _ = 1 / b ^ 2 := by field_simp [hlog_rpow_pos.ne', hb_pos.ne']

/-- For any $d \ge 1$ and any sequence $\beta_n$ with $\beta_n \ge 1$ eventually, the explicit
schedule $r_n = \mathrm{biasCorrectedRadius}(d, n) = (\log n / n)^{1/(2d)}$ violates the Hoeffding
rate hypothesis $n^{1/d} r_n^{2d} / (\beta_n^2 (\log n)^{1/d}) \to \infty$ of `th:esti`. -/
theorem not_tendsto_hoeffding_rate_biasCorrectedRadius {d : ℕ} [NeZero d]
    {β : ℕ → ℝ} (hβ_one : ∀ᶠ n in atTop, 1 ≤ β n) :
    ¬ Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / (d : ℝ)) * (biasCorrectedRadius d n) ^ (2 * d) /
      (β n ^ 2 * (Real.log n) ^ (1 / (d : ℝ)))) atTop atTop := by
  have hle_one : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (1 / (d : ℝ)) * (biasCorrectedRadius d n) ^ (2 * d) /
        (β n ^ 2 * (Real.log n) ^ (1 / (d : ℝ))) ≤ 1 := by
    filter_upwards [eventually_ge_atTop 4, hβ_one] with n hn4 hβ1
    exact (hoeffding_rate_biasCorrectedRadius_le_inv_sq hn4 hβ1).trans
      (div_le_one_of_le₀ (by nlinarith) (sq_nonneg _))
  intro htend
  obtain ⟨n, hn_le, hn_gt⟩ := (hle_one.and (htend.eventually (eventually_gt_atTop 1))).exists
  linarith

/-- When $\beta_n \to \infty$ (as assumed in `th:esti`), the Hoeffding rate expression
$n^{1/d} r_n^{2d} / (\beta_n^2 (\log n)^{1/d})$ at $r_n = \mathrm{biasCorrectedRadius}(d, n)$
converges to $0$ rather than $+\infty$. -/
theorem tendsto_hoeffding_rate_biasCorrectedRadius_zero {d : ℕ} [NeZero d]
    {β : ℕ → ℝ} (hβ_lim : Tendsto β atTop atTop) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / (d : ℝ)) * (biasCorrectedRadius d n) ^ (2 * d) /
      (β n ^ 2 * (Real.log n) ^ (1 / (d : ℝ)))) atTop (𝓝 0) := by
  have hd1 : 1 ≤ d := NeZero.pos d
  have hβ_sq_lim : Tendsto (fun n : ℕ ↦ 1 / β n ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hβ_lim)
  refine squeeze_zero' ?_ ?_ hβ_sq_lim
  · filter_upwards [eventually_ge_atTop 4, hβ_lim.eventually (eventually_ge_atTop 1)] with
      n hn4 hβ1
    have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one (one_le_log_of_four_le hn4)
    have hrn : 0 < biasCorrectedRadius d n := biasCorrectedRadius_pos hd1 (by omega)
    positivity
  · filter_upwards [eventually_ge_atTop 4, hβ_lim.eventually (eventually_ge_atTop 1)] with
      n hn4 hβ1
    exact hoeffding_rate_biasCorrectedRadius_le_inv_sq hn4 hβ1

/-- Almost-sure consistency of the plug-in estimator $\hat{\Upsilon}_n$ evaluated at the explicit
radius schedule $r_n = \mathrm{biasCorrectedRadius}(d, n) = (\log n / n)^{1/(2d)}$. -/
theorem tendsto_plugInStandardness_biasCorrectedRadius_ae {d : ℕ} [NeZero d]
    {S : Set (EuclideanSpace ℝ (Fin d))} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ν] (hS_compact : IsCompact S) (hS_supp : S = ν.support)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsphere : ∀ x ∈ S, ∀ r : ℝ, 0 < r → r < r₀ → ν (frontier (Metric.closedBall x r)) = 0)
    (hH1 : SatisfiesH1 ν) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ν),
      Tendsto (fun n ↦ plugInStandardness (fun i : Fin n ↦ ω i.val) (biasCorrectedRadius d n))
        atTop (𝓝 (standardnessConstant S ν)) := by
  have hr_pos : ∀ᶠ n in atTop, 0 < biasCorrectedRadius d n := by
    filter_upwards [eventually_ge_atTop 2] with n hn2
    exact biasCorrectedRadius_pos (NeZero.pos d) hn2
  exact tendsto_plugInStandardness_ae_of_volume_rate hS_compact hS_supp hr₀ hsphere hH1 hr_pos
    (tendsto_biasCorrectedRadius_zero d) tendsto_volume_rate_biasCorrectedRadius

/-- Almost-sure consistency of the bias-corrected estimator $\tilde{\Upsilon}_n$ evaluated at
$r_n = \mathrm{biasCorrectedRadius}(d, n) = (\log n / n)^{1/(2d)}$ under `(H1)` and the
`ℝ≥0∞`-valued $\liminf$ null-set condition. -/
theorem tendsto_biasCorrectedStandardness_biasCorrectedRadius_ae {d : ℕ} [NeZero d]
    {S : Set (EuclideanSpace ℝ (Fin d))} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ν] (hS_compact : IsCompact S) (hS_supp : S = ν.support)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsphere : ∀ x ∈ S, ∀ r : ℝ, 0 < r → r < r₀ → ν (frontier (Metric.closedBall x r)) = 0)
    (hH1 : SatisfiesH1 ν)
    (hnull : ν {x ∈ S | Filter.liminf
      (fun ρ ↦ ν (Metric.closedBall x ρ) / volume (Metric.closedBall x ρ)) (𝓝[>] 0) ≤
      ENNReal.ofReal (standardnessConstant S ν)} = 0) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ν),
      Tendsto
        (fun n ↦ biasCorrectedStandardness (fun i : Fin n ↦ ω i.val) (biasCorrectedRadius d n))
        atTop (𝓝 (standardnessConstant S ν)) := by
  have hr_pos : ∀ᶠ n in atTop, 0 < biasCorrectedRadius d n := by
    filter_upwards [eventually_ge_atTop 2] with n hn2
    exact biasCorrectedRadius_pos (NeZero.pos d) hn2
  exact tendsto_biasCorrectedStandardness_ae_of_volume_rate hS_compact hS_supp hr₀ hsphere hH1
    hr_pos (tendsto_biasCorrectedRadius_zero d) tendsto_volume_rate_biasCorrectedRadius hnull

/-- Almost-sure consistency of the bias-corrected estimator $\tilde{\Upsilon}_n$ evaluated at
$r_n = \mathrm{biasCorrectedRadius}(d, n) = (\log n / n)^{1/(2d)}$ under `(H1)` and the exact
source null-set hypothesis `hipaux`. -/
theorem tendsto_biasCorrectedStandardness_biasCorrectedRadius_ae_of_tendsto {d : ℕ} [NeZero d]
    {S : Set (EuclideanSpace ℝ (Fin d))} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure ν] (hS_compact : IsCompact S) (hS_supp : S = ν.support)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsphere : ∀ x ∈ S, ∀ r : ℝ, 0 < r → r < r₀ → ν (frontier (Metric.closedBall x r)) = 0)
    (hH1 : SatisfiesH1 ν)
    (hnull_eq : ν {x ∈ S |
      Tendsto (fun ρ ↦ ν.real (Metric.closedBall x ρ) / (ρ ^ d * unitBallVol d))
        (𝓝[>] 0) (𝓝 (standardnessConstant S ν))} = 0) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ν),
      Tendsto
        (fun n ↦ biasCorrectedStandardness (fun i : Fin n ↦ ω i.val) (biasCorrectedRadius d n))
        atTop (𝓝 (standardnessConstant S ν)) :=
  tendsto_biasCorrectedStandardness_biasCorrectedRadius_ae hS_compact hS_supp hr₀ hsphere hH1
    (measure_liminf_le_eq_zero_of_tendsto_eq_zero hS_supp hH1 hnull_eq)

/-- Joint non-vacuity and sharpness witness in every dimension $d \ge 1$: on the closed unit ball
$S = \overline{B}(0, 1) \subseteq \mathbb{R}^d$ with uniform probability measure $\nu$, all
standing hypotheses of `th:esti` and `sesgo` (`IsCompact S`, $S = \mathrm{supp}(\nu)$, vanishing
sphere mass, condition `(H1)`, and equation `hipaux`) hold simultaneously with
$\Upsilon(S, \nu) = 1 / (2 \omega_d)$, the radius schedule `biasCorrectedRadius d` violates the
Hoeffding rate condition of `th:esti` for every $\beta_n \ge 1$, and yet both $\hat{\Upsilon}_n$
and $\tilde{\Upsilon}_n$ at `biasCorrectedRadius d` converge almost surely to $\Upsilon(S, \nu)$. -/
theorem exists_sesgo_standing_hypotheses_and_not_hoeffding_rate {d : ℕ} [NeZero d] :
    ∃ (S : Set (EuclideanSpace ℝ (Fin d))) (ν : Measure (EuclideanSpace ℝ (Fin d))),
      IsProbabilityMeasure ν ∧ IsCompact S ∧ S = ν.support ∧
      (∀ x ∈ S, ∀ r : ℝ, 0 < r → ν (frontier (Metric.closedBall x r)) = 0) ∧
      SatisfiesH1 ν ∧ standardnessConstant S ν = 1 / (2 * unitBallVol d) ∧
      ν {x ∈ S |
        Tendsto (fun ρ ↦ ν.real (Metric.closedBall x ρ) / (ρ ^ d * unitBallVol d))
          (𝓝[>] 0) (𝓝 (standardnessConstant S ν))} = 0 ∧
      (∀ β : ℕ → ℝ, (∀ᶠ n in atTop, 1 ≤ β n) →
        ¬ Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / (d : ℝ)) * (biasCorrectedRadius d n) ^ (2 * d) /
          (β n ^ 2 * (Real.log n) ^ (1 / (d : ℝ)))) atTop atTop) ∧
      (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ν),
        Tendsto (fun n ↦ plugInStandardness (fun i : Fin n ↦ ω i.val) (biasCorrectedRadius d n))
          atTop (𝓝 (standardnessConstant S ν))) ∧
      (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ ν),
        Tendsto
          (fun n ↦ biasCorrectedStandardness (fun i : Fin n ↦ ω i.val) (biasCorrectedRadius d n))
          atTop (𝓝 (standardnessConstant S ν))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by infer_instance
  let S : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 1
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := (volume S)⁻¹ • volume.restrict S
  have hS_compact : IsCompact S := isCompact_closedBall 0 1
  have hS_ne : S.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hin : IsInsideBallRolling S 1 := isInsideBallRolling_closedBall_unit
  have hout : IsOutsideRolling S (1 / 2) := isOutsideRolling_closedBall_unit
  obtain ⟨_, hvol_lt, hprob, hsupp, _, _⟩ :=
    IsInsideBallRolling.standardnessConstant_uniform_ge hS_compact hS_ne hin
  obtain ⟨hH1, hconst⟩ :=
    IsInsideBallRolling.standardnessConstant_uniform_eq hS_compact hS_ne hin hout
  have hvol_S : volume.real S = unitBallVol d := by
    simpa [S] using volume_real_closedBall_euclidean (0 : EuclideanSpace ℝ (Fin d)) zero_le_one
  rw [hvol_S] at hconst
  have hsphere : ∀ x ∈ S, ∀ r : ℝ, 0 < r → ν (frontier (Metric.closedBall x r)) = 0 := by
    intro x _ r hr
    rw [frontier_closedBall x hr.ne', smul_apply, smul_eq_mul]
    have h0 : (volume.restrict S) (Metric.sphere x r) = 0 :=
      nonpos_iff_eq_zero.mp
        ((Measure.restrict_apply_le S (Metric.sphere x r)).trans_eq
          (Measure.addHaar_sphere volume x r))
    rw [h0, mul_zero]
  have hnull_eq : ν {x ∈ S |
      Tendsto (fun ρ ↦ ν.real (Metric.closedBall x ρ) / (ρ ^ d * unitBallVol d))
        (𝓝[>] 0) (𝓝 (standardnessConstant S ν))} = 0 := by
    have hsub_sph : {x ∈ S |
        Tendsto (fun ρ ↦ ν.real (Metric.closedBall x ρ) / (ρ ^ d * unitBallVol d))
          (𝓝[>] 0) (𝓝 (standardnessConstant S ν))} ⊆ Metric.sphere 0 1 := by
      intro x ⟨hxS, hlim_x⟩
      rw [Metric.mem_closedBall] at hxS
      rw [Metric.mem_sphere]
      refine le_antisymm hxS ?_
      by_contra! hlt
      have hconst_lim : Tendsto
          (fun ρ : ℝ ↦ ν.real (Metric.closedBall x ρ) / (ρ ^ d * unitBallVol d))
          (𝓝[>] 0) (𝓝 (1 / unitBallVol d)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hlt)] with ρ ⟨hρ0, hρ_lt⟩
        have hball_in : Metric.closedBall x ρ ⊆ S := fun y hy ↦ by
          rw [Metric.mem_closedBall] at hy ⊢
          linarith [dist_triangle y x 0]
        have hν_ball : ν.real (Metric.closedBall x ρ) =
            (ρ ^ d * unitBallVol d) / unitBallVol d := by
          rw [measureReal_def, smul_apply, smul_eq_mul,
            Measure.restrict_apply Metric.isClosed_closedBall.measurableSet,
            Set.inter_eq_left.mpr hball_in, ENNReal.toReal_mul, ENNReal.toReal_inv,
            ← measureReal_def, ← measureReal_def, hvol_S,
            volume_real_closedBall_euclidean x hρ0.le, inv_mul_eq_div]
        have hv_pos : 0 < ρ ^ d * unitBallVol d := mul_pos (pow_pos hρ0 d) (unitBallVol_pos d)
        have hω_pos : 0 < unitBallVol d := unitBallVol_pos d
        rw [hν_ball]
        field_simp [hv_pos.ne', hω_pos.ne']
      have heq_lim : 1 / unitBallVol d = standardnessConstant S ν :=
        tendsto_nhds_unique hconst_lim hlim_x
      rw [hconst] at heq_lim
      have hω_pos : 0 < unitBallVol d := unitBallVol_pos d
      have hlt_val : 1 / (2 * unitBallVol d) < 1 / unitBallVol d :=
        one_div_lt_one_div_of_lt hω_pos (by linarith)
      linarith
    have hsph0 : ν (Metric.sphere 0 1) = 0 := by
      have h := hsphere 0 (Metric.mem_closedBall_self zero_le_one) 1 zero_lt_one
      rwa [frontier_closedBall 0 one_ne_zero] at h
    exact measure_mono_null hsub_sph hsph0
  exact ⟨S, ν, hprob, hS_compact, hsupp.symm, hsphere, hH1, hconst, hnull_eq,
    fun _ hβ ↦ not_tendsto_hoeffding_rate_biasCorrectedRadius hβ,
    tendsto_plugInStandardness_biasCorrectedRadius_ae hS_compact hsupp.symm zero_lt_one
      (fun x hx r hr _ ↦ hsphere x hx r hr) hH1,
    tendsto_biasCorrectedStandardness_biasCorrectedRadius_ae_of_tendsto hS_compact hsupp.symm
      zero_lt_one (fun x hx r hr _ ↦ hsphere x hx r hr) hH1 hnull_eq⟩

end MainTheorems

end Papers.arxiv_2306_16295
