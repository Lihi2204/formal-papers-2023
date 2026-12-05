module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Bobrowski, Primoz Skraba,
   "Cluster-Persistence for Weighted Graphs", arXiv:2310.00350v1,
   https://arxiv.org/abs/2310.00350v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00350.TorusGeometry
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.Pi

/-!
# First-Moment Component Estimates for Random Geometric Graphs on the Flat Torus

Shared asymptotic, Euclidean exponential-integral, and local torus-chart tools, together with
matching lower and upper first-moment bounds for the number $N_k$ of connected components of size
$k$ in the homogeneous Poisson random geometric graph $G(n, r)$ on the $d$-dimensional flat torus
$\mathbb{T}^d$ (Section 6.1 and Appendix A of Bobrowski–Skraba, `arXiv:2310.00350v1`).

## Main declarations

- `Papers.arxiv_2310_00350.expNeg_ofReal_eq`,
  `Papers.arxiv_2310_00350.lintegral_exp_neg_mul_norm_euclidean`,
  `Papers.arxiv_2310_00350.dist_le_pred_mul_of_geometricGraph_connected`,
  `Papers.arxiv_2310_00350.measurable_expNeg_torusUnionClosedBall`,
  `Papers.arxiv_2310_00350.eventually_lambda_and_radius_bounds`: shared analytic, geometric, and
  asymptotic helpers.
- `Papers.arxiv_2310_00350.lintegral_torusNumComponents_one`: exact isolated-vertex first moment
  $\mathbb{E}[N_1] = n e^{-\Lambda}$ for `0 ≤ r < 1 / 2`.
- `Papers.arxiv_2310_00350.lintegral_torusNumComponents_ge`,
  `Papers.arxiv_2310_00350.lintegral_torusNumComponents_le`: matching
  $n \Lambda^{-(d - 1)(k - 1)} e^{-\Lambda}$ lower and upper bounds on $\mathbb{E}[N_k]$ for all
  $d \ge 1$ and $k \ge 1$.

## Source correspondence

- `main.tex` Section 6.1 (lines 508–515) and Appendix A (lines 649–660): first-moment scaling of
  $N_k$ in $G(n, r)$ on $\mathbb{T}^d$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_00350

open Dynamics Filter Function MeasureTheory Metric ProbabilityTheory Set SimpleGraph
open scoped ENNReal NNReal Topology

section Helpers

/-- Coercion of `ENNReal.expNeg (ENNReal.ofReal x)` to `ENNReal.ofReal (Real.exp (-x))` for
`0 ≤ x`. -/
theorem expNeg_ofReal_eq {x : ℝ} (hx : 0 ≤ x) :
    (ENNReal.expNeg (ENNReal.ofReal x) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-x)) := by
  rw [ENNReal.ofReal_eq_coe_nnreal hx, ENNReal.expNeg_coe,
    ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos _).le]
  congr 1
  ext
  simp [Real.coe_toNNReal _ (Real.exp_pos _).le]

/-- Elementary exponential-norm integral bound on `EuclideanSpace ℝ (Fin d)` for `1 ≤ d` and
`0 < α`: `∫⁻ z, ofReal (exp (-α * ‖z‖)) ≤ ofReal ((2 * d / α) ^ d)`. -/
theorem lintegral_exp_neg_mul_norm_euclidean {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) :
    ∫⁻ z : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (Real.exp (-α * ‖z‖)) ∂volume ≤
      ENNReal.ofReal ((2 * (d : ℝ) / α) ^ d) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  set β : ℝ := α / (d : ℝ)
  have hβ : 0 < β := div_pos hα hd_pos
  have hpt (z : EuclideanSpace ℝ (Fin d)) :
      ENNReal.ofReal (Real.exp (-α * ‖z‖)) ≤
        ∏ l : Fin d, ENNReal.ofReal (Real.exp (-(β * |z.ofLp l|))) := by
    have hsum_le : ∑ l : Fin d, |z.ofLp l| ≤ (d : ℝ) * ‖z‖ := by
      calc ∑ l : Fin d, |z.ofLp l|
          ≤ ∑ _ : Fin d, ‖z‖ := Finset.sum_le_sum fun l _ ↦ by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z l
        _ = (d : ℝ) * ‖z‖ := by simp
    have hexp_le : -α * ‖z‖ ≤ ∑ l : Fin d, -(β * |z.ofLp l|) := by
      have hmul : β * ∑ l : Fin d, |z.ofLp l| ≤ α * ‖z‖ := by
        calc β * ∑ l : Fin d, |z.ofLp l|
            ≤ β * ((d : ℝ) * ‖z‖) := mul_le_mul_of_nonneg_left hsum_le hβ.le
          _ = α * ‖z‖ := by dsimp only [β]; field_simp [hd_pos.ne']
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
      linarith
    calc ENNReal.ofReal (Real.exp (-α * ‖z‖))
        ≤ ENNReal.ofReal (Real.exp (∑ l : Fin d, -(β * |z.ofLp l|))) :=
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hexp_le)
      _ = ENNReal.ofReal (∏ l : Fin d, Real.exp (-(β * |z.ofLp l|))) := by rw [Real.exp_sum]
      _ = ∏ l : Fin d, ENNReal.ofReal (Real.exp (-(β * |z.ofLp l|))) := by
          rw [ENNReal.ofReal_prod_of_nonneg fun l _ ↦ (Real.exp_pos _).le]
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ))
      (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    PiLp.volume_preserving_toLp (Fin d)
  have hmeas_fac (l : Fin d) :
      Measurable fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-(β * |t|))) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp
        ((measurable_const.mul continuous_abs.measurable).neg))
  calc ∫⁻ z : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (Real.exp (-α * ‖z‖)) ∂volume
      ≤ ∫⁻ z : EuclideanSpace ℝ (Fin d),
          (∏ l : Fin d, ENNReal.ofReal (Real.exp (-(β * |z.ofLp l|)))) ∂volume :=
        lintegral_mono hpt
    _ = ∫⁻ x : Fin d → ℝ,
          (∏ l : Fin d, ENNReal.ofReal (Real.exp (-(β * |x l|))))
          ∂(Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) := by
        rw [← hmp.lintegral_comp_emb (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
        rfl
    _ = ∏ _ : Fin d, ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-(β * |t|))) ∂volume :=
        TauCeti.lintegral_fintype_prod_eq_prod _ hmeas_fac
    _ = ∏ _ : Fin d, ENNReal.ofReal (2 * (d : ℝ) / α) := by
        refine Finset.prod_congr rfl fun _ _ ↦ ?_
        have h1 := TauCeti.lintegral_ofReal_mul_exp_neg_mul_abs hβ 1
        simp only [one_mul, mul_one] at h1
        rw [h1]
        congr 1
        dsimp only [β]
        field_simp [hα.ne', hd_pos.ne']
    _ = ENNReal.ofReal ((2 * (d : ℝ) / α) ^ d) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← ENNReal.ofReal_pow (by positivity)]

/-- Diameter bound for connected `k`-tuples in `SimpleGraph.geometricGraph`: every pair of vertices
has distance at most `(k - 1) * r`. -/
theorem dist_le_pred_mul_of_geometricGraph_connected {X : Type*} [PseudoMetricSpace X]
    {k : ℕ} {x : Fin k → X} {r : ℝ} (hr : 0 ≤ r)
    (hconn : (SimpleGraph.geometricGraph x r).Connected) (i j : Fin k) :
    dist (x i) (x j) ≤ ((k - 1 : ℕ) : ℝ) * r := by
  have hwalk_dist : ∀ {u v : Fin k} (w : (SimpleGraph.geometricGraph x r).Walk u v),
      dist (x u) (x v) ≤ (w.length : ℝ) * r := by
    intro u v w
    induction w with
    | nil => simp
    | @cons a b c hab w' ih =>
      have h1 : dist (x a) (x b) ≤ r := (SimpleGraph.geometricGraph_adj x r a b).mp hab |>.2
      simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
      linarith [dist_triangle (x a) (x b) (x c)]
  let p := (hconn.preconnected i j).some.toPath
  have hlen : p.1.length ≤ k - 1 := by
    have hlt : p.1.length < Fintype.card (Fin k) := p.2.length_lt
    rw [Fintype.card_fin] at hlt
    omega
  exact (hwalk_dist p.1).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen) hr)

/-- Measurability of the single-cluster void-exponential integrand on `Fin k → FlatTorus d`. -/
theorem measurable_expNeg_torusUnionClosedBall (d k : ℕ) (r : ℝ) (n : ℝ≥0) :
    Measurable fun x : Fin k → FlatTorus d ↦
      {x : Fin k → FlatTorus d | (SimpleGraph.geometricGraph x r).Connected}.indicator
        (fun x ↦ (ENNReal.expNeg
          ((n : ℝ≥0∞) * flatTorusHaarMeasure d (⋃ i, Metric.closedBall (x i) r)) : ℝ≥0∞)) x := by
  have hconn_m : MeasurableSet
      {x : Fin k → FlatTorus d | (SimpleGraph.geometricGraph x r).Connected} :=
    measurableSet_geometricGraph_invariant k r SimpleGraph.Connected
  refine Measurable.indicator ?_ hconn_m
  have hvol_m : Measurable fun x : Fin k → FlatTorus d ↦
      flatTorusHaarMeasure d (⋃ i, Metric.closedBall (x i) r) := by
    let A : Set ((Fin k → FlatTorus d) × FlatTorus d) :=
      ⋃ i : Fin k, {q | dist q.2 (q.1 i) ≤ r}
    have hA : MeasurableSet A := MeasurableSet.iUnion fun i ↦
      measurableSet_le
        (continuous_snd.dist ((continuous_apply i).comp continuous_fst)).measurable measurable_const
    have heq : (fun x : Fin k → FlatTorus d ↦
        flatTorusHaarMeasure d (⋃ i, Metric.closedBall (x i) r)) =
        fun x ↦ ∫⁻ y, A.indicator 1 (x, y) ∂flatTorusHaarMeasure d := by
      funext x
      have hslice :
          (fun y : FlatTorus d ↦ A.indicator (1 : ((Fin k → FlatTorus d) × FlatTorus d) → ℝ≥0∞)
            (x, y)) = (⋃ i, Metric.closedBall (x i) r).indicator 1 := by
        funext y
        by_cases hy : y ∈ ⋃ i, Metric.closedBall (x i) r
        · have hmem : (x, y) ∈ A := by
            rcases mem_iUnion.mp hy with ⟨i, hi⟩
            exact mem_iUnion.mpr ⟨i, Metric.mem_closedBall.mp hi⟩
          rw [indicator_of_mem hmem, indicator_of_mem hy]; rfl
        · have hnot : (x, y) ∉ A := by
            intro hmem; rcases mem_iUnion.mp hmem with ⟨i, hi⟩
            exact hy (mem_iUnion.mpr ⟨i, Metric.mem_closedBall.mpr hi⟩)
          rw [indicator_of_notMem hnot, indicator_of_notMem hy]
      rw [hslice, lintegral_indicator_one (MeasurableSet.iUnion fun _ ↦ measurableSet_closedBall)]
    rw [heq]
    exact (measurable_one.indicator hA).lintegral_prod_right'
  exact (measurable_coe_nnreal_ennreal.comp ENNReal.measurable_expNeg).comp
    (measurable_const.mul hvol_m)

/-- Standard `Real.log n → +∞`. -/
private lemma tendsto_log_nat_atTop_geom :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- Standard `Real.log (Real.log n) → +∞`. -/
private lemma tendsto_log_log_nat_atTop_geom :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_nat_atTop_geom

/-- Standard `(Real.log (Real.log n)) / Real.log n → 0`. -/
theorem tendsto_log_log_div_log_geom :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 0) := by
  have h0 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 zero_lt_one).comp
    tendsto_log_log_nat_atTop_geom
  refine h0.congr' ?_
  filter_upwards [tendsto_log_nat_atTop_geom.eventually (eventually_gt_atTop (0 : ℝ))] with n hlog
  simp only [Function.comp_apply, Real.rpow_one, neg_mul, one_mul, Real.exp_neg,
    Real.exp_log hlog, div_eq_mul_inv]

/-- Standard `(Real.log n) ^ m * n ^ (-α) → 0` for `0 < α`. -/
theorem tendsto_pow_log_mul_rpow_neg_geom (m : ℕ) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ m * (n : ℝ) ^ (-α)) atTop (𝓝 0) := by
  have h0 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m : ℝ) α hα).comp
    tendsto_log_nat_atTop_geom
  refine h0.congr' ?_
  filter_upwards [eventually_ge_atTop 1,
    tendsto_log_nat_atTop_geom.eventually (eventually_ge_atTop (1 : ℝ))] with n hn1 hlog
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  simp only [Function.comp_apply]
  rw [Real.rpow_natCast, Real.rpow_def_of_pos hn_pos, mul_comm (-α)]

/-- Standard asymptotic bounds on $\Lambda_n = n \omega_d r_n^d$ and $r_n$ whenever eventually
$\Lambda_n = \log n - c \log \log n + u_n$ with $u_n = o(\log \log n)$. -/
theorem eventually_lambda_and_radius_bounds {d : ℕ} (hd : 1 ≤ d) (c : ℝ) {u : ℕ → ℝ}
    (hu : Tendsto (fun n : ℕ ↦ u n / Real.log (Real.log (n : ℝ))) atTop (𝓝 0))
    {r : ℕ → ℝ≥0}
    (hr : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * unitBallVolume d * (r n : ℝ) ^ d =
        Real.log (n : ℝ) - c * Real.log (Real.log (n : ℝ)) + u n) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) * unitBallVolume d * (r n : ℝ) ^ d) / Real.log (n : ℝ))
        atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ (r n : ℝ)) atTop (𝓝 0) ∧
      (∀ᶠ n : ℕ in atTop, 2 ≤ (n : ℝ) * unitBallVolume d * (r n : ℝ) ^ d) ∧
      (∀ᶠ n : ℕ in atTop, 0 < (r n : ℝ)) := by
  have hu_div_log : Tendsto (fun n : ℕ ↦ u n / Real.log (n : ℝ)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n : ℕ ↦
        (u n / Real.log (Real.log (n : ℝ))) *
          (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) atTop (𝓝 (0 * 0)) :=
      hu.mul tendsto_log_log_div_log_geom
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [tendsto_log_log_nat_atTop_geom.eventually (eventually_gt_atTop (0 : ℝ))]
      with n hll
    field_simp [hll.ne']
  have hlam_div : Tendsto (fun n : ℕ ↦
      ((n : ℝ) * unitBallVolume d * (r n : ℝ) ^ d) / Real.log (n : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦
        (1 : ℝ) - c * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) +
          u n / Real.log (n : ℝ)) atTop (𝓝 (1 - c * 0 + 0)) :=
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_log_log_div_log_geom)).add hu_div_log
    simp only [mul_zero, sub_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hr, tendsto_log_nat_atTop_geom.eventually (eventually_gt_atTop (0 : ℝ))]
      with n hrn hlog
    rw [hrn]
    field_simp [hlog.ne']
  have hlam_ge2 : ∀ᶠ n : ℕ in atTop, 2 ≤ (n : ℝ) * unitBallVolume d * (r n : ℝ) ^ d := by
    filter_upwards [hlam_div.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      tendsto_log_nat_atTop_geom.eventually (eventually_ge_atTop (4 : ℝ))] with n hdiv hlog
    have hge := (le_div_iff₀ (by linarith : 0 < Real.log (n : ℝ))).mp hdiv
    linarith
  have hr_pos : ∀ᶠ n : ℕ in atTop, 0 < (r n : ℝ) := by
    filter_upwards [hlam_ge2, eventually_ge_atTop 1] with n hlam _
    by_contra hle
    have hr0 : (r n : ℝ) = 0 := le_antisymm (not_lt.mp hle) (NNReal.coe_nonneg (r n))
    rw [hr0, zero_pow (by omega : d ≠ 0), mul_zero] at hlam
    linarith
  have hrd_zero : Tendsto (fun n : ℕ ↦ (r n : ℝ) ^ d) atTop (𝓝 0) := by
    have hlog_n : Tendsto (fun n : ℕ ↦ (2 / unitBallVolume d) *
        (Real.log (n : ℝ) * (n : ℝ) ^ (-1 : ℝ))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_pow_log_mul_rpow_neg_geom 1 zero_lt_one)
    refine squeeze_zero' (Eventually.of_forall fun n ↦ pow_nonneg (NNReal.coe_nonneg (r n)) d)
      ?_ hlog_n
    filter_upwards [hlam_div.eventually (Iic_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      eventually_ge_atTop 1,
      tendsto_log_nat_atTop_geom.eventually (eventually_gt_atTop (0 : ℝ))] with n hdiv hn1 hlog
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hω_pos : 0 < unitBallVolume d := unitBallVolume_pos d
    have hlam_le : (n : ℝ) * unitBallVolume d * (r n : ℝ) ^ d ≤ 2 * Real.log (n : ℝ) :=
      (div_le_iff₀ hlog).mp hdiv
    rw [Real.rpow_neg_one]
    have hmul : (n : ℝ) * unitBallVolume d * (r n : ℝ) ^ d ≤
        (n : ℝ) * unitBallVolume d * (2 / unitBallVolume d * (Real.log (n : ℝ) * (n : ℝ)⁻¹)) := by
      have hsimp : (n : ℝ) * unitBallVolume d *
          (2 / unitBallVolume d * (Real.log (n : ℝ) * (n : ℝ)⁻¹)) = 2 * Real.log (n : ℝ) := by
        field_simp [hn_pos.ne', hω_pos.ne']
      rw [hsimp]
      exact hlam_le
    exact le_of_mul_le_mul_left hmul (mul_pos hn_pos hω_pos)
  have hr_zero : Tendsto (fun n : ℕ ↦ (r n : ℝ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hrd_zero ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hrd_zero (ε ^ d) (pow_pos hε d)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt : (r n : ℝ) ^ d < ε ^ d := by
      have h1 := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (NNReal.coe_nonneg (r n)) d)] at h1
      exact h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (NNReal.coe_nonneg (r n))]
    by_contra hge
    exact not_lt.mpr (pow_le_pow_left₀ hε.le (not_lt.mp hge) d) hlt
  exact ⟨hlam_div, hr_zero, hlam_ge2, hr_pos⟩

private lemma one_add_pow_le_one_add_two_pow {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ d : ℕ, (1 + t) ^ d ≤ 1 + ((2 : ℝ) ^ d - 1) * t
  | 0 => by simp
  | d + 1 => by
    have ih := one_add_pow_le_one_add_two_pow ht0 ht1 d
    have h1 : (1 + t) ^ (d + 1) = (1 + t) ^ d * (1 + t) := pow_succ _ _
    have h2 : (1 + t) ^ d * (1 + t) ≤ (1 + ((2 : ℝ) ^ d - 1) * t) * (1 + t) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2d : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    have ht_sq : t ^ 2 ≤ t := by nlinarith
    have h3 : (1 + ((2 : ℝ) ^ d - 1) * t) * (1 + t) ≤ 1 + ((2 : ℝ) ^ (d + 1) - 1) * t := by
      rw [pow_succ]; nlinarith
    exact (h1 ▸ h2).trans h3

end Helpers

section FirstMoment

/-- Exact first moment for isolated vertices (`k = 1`) on `FlatTorus d` whenever `0 ≤ r < 1 / 2`:
`∫⁻ ω, N_1(ω) = ofReal (n * exp (-(n * ω_d * r^d)))`. -/
theorem lintegral_torusNumComponents_one {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < 1 / 2) (n : ℝ≥0) :
    ∫⁻ ω, (torusNumComponents r 1 ω : ℝ≥0∞)
        ∂poissonConfigMeasure n (flatTorusHaarMeasure d) =
      ENNReal.ofReal ((n : ℝ) * Real.exp (-((n : ℝ) * unitBallVolume d * r ^ d))) := by
  rw [lintegral_torusNumComponents hd r 1 n]
  have hconn (x : Fin 1 → FlatTorus d) : (SimpleGraph.geometricGraph x r).Connected := by
    have : Nonempty (Fin 1) := ⟨0⟩
    exact ⟨fun i j ↦ by rw [Subsingleton.elim i j]⟩
  have hvol (x : Fin 1 → FlatTorus d) :
      flatTorusHaarMeasure d (⋃ i : Fin 1, Metric.closedBall (x i) r) =
        ENNReal.ofReal (r ^ d * unitBallVolume d) := by
    have hu : (⋃ i : Fin 1, Metric.closedBall (x i) r) = Metric.closedBall (x 0) r := by
      ext y; simp
    rw [hu, flatTorusHaarMeasure_closedBall (x 0) hr0 hr]
  have hint :
      ∫⁻ x : Fin 1 → FlatTorus d,
        {x : Fin 1 → FlatTorus d | (SimpleGraph.geometricGraph x r).Connected}.indicator
          (fun x ↦ (ENNReal.expNeg
            ((n : ℝ≥0∞) * flatTorusHaarMeasure d (⋃ i, Metric.closedBall (x i) r)) : ℝ≥0∞)) x
        ∂Measure.pi (fun _ : Fin 1 ↦ flatTorusHaarMeasure d) =
      ENNReal.ofReal (Real.exp (-((n : ℝ) * unitBallVolume d * r ^ d))) := by
    have hcongr : ∀ x : Fin 1 → FlatTorus d,
        {x : Fin 1 → FlatTorus d | (SimpleGraph.geometricGraph x r).Connected}.indicator
          (fun x ↦ (ENNReal.expNeg
            ((n : ℝ≥0∞) * flatTorusHaarMeasure d (⋃ i, Metric.closedBall (x i) r)) : ℝ≥0∞)) x =
        ENNReal.ofReal (Real.exp (-((n : ℝ) * unitBallVolume d * r ^ d))) := fun x ↦ by
      rw [indicator_of_mem (hconn x), hvol x,
        show (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) from ENNReal.ofReal_coe_nnreal.symm,
        ← ENNReal.ofReal_mul (NNReal.coe_nonneg n),
        expNeg_ofReal_eq (mul_nonneg (NNReal.coe_nonneg n)
          (mul_nonneg (pow_nonneg hr0 d) (unitBallVolume_nonneg d)))]
      congr 2; ring
    simp_rw [hcongr]
    rw [lintegral_const, measure_univ, mul_one]
  rw [hint, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
    show (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) from ENNReal.ofReal_coe_nnreal.symm,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg n)]

private lemma measurePreserving_pi_add_flatTorusQuotient {d m : ℕ} (x₀ : FlatTorus d) {R : ℝ}
    (hR : R < 1 / 2) :
    MeasurePreserving
      (fun (y : Fin m → EuclideanSpace ℝ (Fin d)) (j : Fin m) ↦ x₀ + flatTorusQuotient d (y j))
      ((Measure.pi fun _ : Fin m ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))).restrict
        (Set.univ.pi fun _ : Fin m ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R))
      ((Measure.pi fun _ : Fin m ↦ flatTorusHaarMeasure d).restrict
        (Set.univ.pi fun _ : Fin m ↦ Metric.closedBall x₀ R)) := by
  rw [Measure.restrict_pi_pi, Measure.restrict_pi_pi]
  exact measurePreserving_pi _ _ fun _ ↦ measurePreserving_add_flatTorusQuotient_closedBall x₀ hR

private lemma flatTorusHaarMeasure_union_closedBall_cons {d m : ℕ} (x₀ : FlatTorus d)
    {r R : ℝ} (hR0 : 0 ≤ R) (hRr : R + r < 1 / 2)
    {y : Fin m → EuclideanSpace ℝ (Fin d)} (hy : ∀ j : Fin m, ‖y j‖ ≤ R) :
    let x_full : Fin (m + 1) → FlatTorus d :=
      Fin.cons x₀ (fun j : Fin m ↦ x₀ + flatTorusQuotient d (y j))
    let y_full : Fin (m + 1) → EuclideanSpace ℝ (Fin d) := Fin.cons 0 y
    flatTorusHaarMeasure d (⋃ i : Fin (m + 1), Metric.closedBall (x_full i) r) =
      volume (⋃ i : Fin (m + 1), Metric.closedBall (y_full i) r) := by
  intro x_full y_full
  let A : Set (EuclideanSpace ℝ (Fin d)) := ⋃ i : Fin (m + 1), Metric.closedBall (y_full i) r
  have hAm : MeasurableSet A := MeasurableSet.iUnion fun _ ↦ measurableSet_closedBall
  have hA_sub : A ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) := by
    intro z hz
    rcases mem_iUnion.mp hz with ⟨i, hi⟩
    rw [Metric.mem_ball, dist_zero_right]
    have hdist : ‖z - y_full i‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hi
    have hyi : ‖y_full i‖ ≤ R := Fin.cases (by simpa [y_full] using hR0) hy i
    have htri : ‖z‖ ≤ ‖z - y_full i‖ + ‖y_full i‖ := by
      simpa [sub_add_cancel] using norm_add_le (z - y_full i) (y_full i)
    linarith
  have himg : (x₀ + ·) '' (flatTorusQuotient d '' A) =
      ⋃ i : Fin (m + 1), Metric.closedBall (x_full i) r := by
    rw [image_iUnion, image_iUnion]
    refine iUnion_congr fun i ↦ ?_
    rw [image_flatTorusQuotient_closedBall]
    have hcenter : x₀ + flatTorusQuotient d (y_full i) = x_full i :=
      Fin.cases (by simp [x_full, y_full]) (fun _ ↦ rfl) i
    ext z
    simp only [mem_image, Metric.mem_closedBall, ← hcenter]
    refine ⟨fun ⟨w, hw, h⟩ ↦ by rw [← h, dist_add_left]; exact hw, fun hz ↦ ⟨-x₀ + z, ?_,
      add_neg_cancel_left x₀ z⟩⟩
    have : dist (-x₀ + z) (flatTorusQuotient d (y_full i)) =
        dist z (x₀ + flatTorusQuotient d (y_full i)) := by
      rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
    rwa [this]
  rw [← himg, flatTorusHaarMeasure_image_add_left,
    flatTorusHaarMeasure_image_flatTorusQuotient hAm hA_sub]

/-- **First-moment lower bound** for connected components of size `k` (`1 ≤ d`, `1 ≤ k`):
whenever `0 < r`, `k * r < 1 / 4`, and `2 ≤ Λ := n * ω_d * r^d`,
`𝔼[N_k] ≥ (exp (-2^d) / k!) * n / Λ^((d - 1)*(k - 1)) * exp (-Λ)`. -/
theorem lintegral_torusNumComponents_ge {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {n : ℝ≥0} {r : ℝ} (hr : 0 < r) (hkr : (k : ℝ) * r < 1 / 4)
    (hΛ : 2 ≤ (n : ℝ) * unitBallVolume d * r ^ d) :
    ENNReal.ofReal (Real.exp (-(2 : ℝ) ^ d) / (Nat.factorial k : ℝ) * (n : ℝ) /
        ((n : ℝ) * unitBallVolume d * r ^ d) ^ ((d - 1) * (k - 1)) *
        Real.exp (-((n : ℝ) * unitBallVolume d * r ^ d))) ≤
      ∫⁻ ω, (torusNumComponents r k ω : ℝ≥0∞)
        ∂poissonConfigMeasure n (flatTorusHaarMeasure d) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  set Λ : ℝ := (n : ℝ) * unitBallVolume d * r ^ d
  have hΛ_pos : 0 < Λ := by linarith
  have hω_pos : 0 < unitBallVolume d := unitBallVolume_pos d
  rw [lintegral_torusNumComponents hd r (m + 1) n]
  let F : (Fin (m + 1) → FlatTorus d) → ℝ≥0∞ :=
    {x : Fin (m + 1) → FlatTorus d | (SimpleGraph.geometricGraph x r).Connected}.indicator
      (fun x ↦ (ENNReal.expNeg
        ((n : ℝ≥0∞) * flatTorusHaarMeasure d (⋃ i, Metric.closedBall (x i) r)) : ℝ≥0∞))
  have hmeas_F : Measurable F := measurable_expNeg_torusUnionClosedBall d (m + 1) r n
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ FlatTorus d) 0
  have hmp_split : MeasurePreserving e.symm
      ((flatTorusHaarMeasure d).prod (Measure.pi fun _ : Fin m ↦ flatTorusHaarMeasure d))
      (Measure.pi fun _ : Fin (m + 1) ↦ flatTorusHaarMeasure d) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ flatTorusHaarMeasure d) 0).symm e
  have hsplit_int : ∫⁻ x, F x ∂Measure.pi (fun _ : Fin (m + 1) ↦ flatTorusHaarMeasure d) =
      ∫⁻ x₀ : FlatTorus d,
        ∫⁻ x' : Fin m → FlatTorus d, F (Fin.cons x₀ x')
          ∂Measure.pi (fun _ : Fin m ↦ flatTorusHaarMeasure d)
        ∂flatTorusHaarMeasure d := by
    rw [← hmp_split.lintegral_comp_emb e.symm.measurableEmbedding,
      MeasureTheory.lintegral_prod (fun p ↦ F (e.symm p))
        (hmeas_F.comp e.symm.measurable).aemeasurable]
    refine lintegral_congr fun x₀ ↦ lintegral_congr fun x' ↦ ?_
    change F (Fin.insertNth 0 x₀ x') = F (Fin.cons x₀ x')
    simp only [Fin.insertNth_zero]
    congr 1
  set δ : ℝ := r / Λ
  have hδ_pos : 0 < δ := div_pos hr hΛ_pos
  have hδ_le_half_r : δ ≤ r / 2 := by
    dsimp only [δ]
    rw [div_le_div_iff₀ hΛ_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hr_lt_quarter : r < 1 / 4 := by
    have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    nlinarith
  have hδ_lt_half : δ < 1 / 2 := by linarith
  have hδr_lt_half : δ + r < 1 / 2 := by linarith
  have hslice_lb (x₀ : FlatTorus d) :
      ENNReal.ofReal ((δ ^ d * unitBallVolume d) ^ m *
          Real.exp (-(Λ + (2 : ℝ) ^ d))) ≤
        ∫⁻ x' : Fin m → FlatTorus d, F (Fin.cons x₀ x')
          ∂Measure.pi (fun _ : Fin m ↦ flatTorusHaarMeasure d) := by
    let B_torus : Set (Fin m → FlatTorus d) := Set.univ.pi fun _ ↦ Metric.closedBall x₀ δ
    let B_euc : Set (Fin m → EuclideanSpace ℝ (Fin d)) :=
      Set.univ.pi fun _ ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) δ
    have hmp_B := measurePreserving_pi_add_flatTorusQuotient (m := m) x₀ hδ_lt_half
    have hpt (y : Fin m → EuclideanSpace ℝ (Fin d)) (hy : y ∈ B_euc) :
        ENNReal.ofReal (Real.exp (-(Λ + (2 : ℝ) ^ d))) ≤
          F (Fin.cons x₀ (fun j ↦ x₀ + flatTorusQuotient d (y j))) := by
      have hy_norm : ∀ j : Fin m, ‖y j‖ ≤ δ := fun j ↦ by
        simpa [Metric.mem_closedBall, dist_zero_right] using hy j (mem_univ j)
      let x_full : Fin (m + 1) → FlatTorus d :=
        Fin.cons x₀ (fun j : Fin m ↦ x₀ + flatTorusQuotient d (y j))
      let y_full : Fin (m + 1) → EuclideanSpace ℝ (Fin d) := Fin.cons 0 y
      have hdist_x₀ (i : Fin (m + 1)) : dist (x_full i) x₀ ≤ δ := by
        refine Fin.cases (by simp [x_full, hδ_pos.le]) (fun l ↦ ?_) i
        change dist (x₀ + flatTorusQuotient d (y l)) x₀ ≤ δ
        calc dist (x₀ + flatTorusQuotient d (y l)) x₀
            = dist (flatTorusQuotient d (y l)) (flatTorusQuotient d 0) := by
              rw [map_zero, dist_eq_norm, dist_eq_norm, sub_zero, add_sub_cancel_left]
          _ ≤ dist (y l) 0 := dist_flatTorusQuotient_le d (y l) 0
          _ = ‖y l‖ := dist_zero_right _
          _ ≤ δ := hy_norm l
      have hconn_y : (SimpleGraph.geometricGraph x_full r).Connected := by
        have : Nonempty (Fin (m + 1)) := ⟨0⟩
        refine ⟨fun i j ↦ ?_⟩
        by_cases hij : i = j
        · rw [hij]
        · refine SimpleGraph.Adj.reachable ((SimpleGraph.geometricGraph_adj x_full r i j).mpr
            ⟨hij, ?_⟩)
          linarith [dist_triangle_right (x_full i) (x_full j) x₀, hdist_x₀ i, hdist_x₀ j]
      change ENNReal.ofReal (Real.exp (-(Λ + (2 : ℝ) ^ d))) ≤ F x_full
      rw [show F x_full = (ENNReal.expNeg ((n : ℝ≥0∞) * flatTorusHaarMeasure d
          (⋃ i, Metric.closedBall (x_full i) r)) : ℝ≥0∞) from indicator_of_mem hconn_y _]
      rw [flatTorusHaarMeasure_union_closedBall_cons x₀ hδ_pos.le hδr_lt_half hy_norm]
      have hsub_ball : (⋃ i : Fin (m + 1), Metric.closedBall (y_full i) r) ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (r + δ) := by
        intro z hz
        rcases mem_iUnion.mp hz with ⟨i, hi⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        have h1 : ‖z - y_full i‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hi
        have h2 : ‖y_full i‖ ≤ δ := Fin.cases (by simp [y_full, hδ_pos.le]) hy_norm i
        have htri : ‖z‖ ≤ ‖z - y_full i‖ + ‖y_full i‖ := by
          simpa [sub_add_cancel] using norm_add_le (z - y_full i) (y_full i)
        linarith
      have hvol_le : volume (⋃ i : Fin (m + 1), Metric.closedBall (y_full i) r) ≤
          ENNReal.ofReal ((r + δ) ^ d * unitBallVolume d) :=
        (measure_mono hsub_ball).trans_eq (volume_closedBall_eq_unitBallVolume 0 (by linarith))
      have hprod_le : (n : ℝ≥0∞) * volume (⋃ i, Metric.closedBall (y_full i) r) ≤
          ENNReal.ofReal (Λ + (2 : ℝ) ^ d) := by
        have h1 : (n : ℝ≥0∞) * volume (⋃ i, Metric.closedBall (y_full i) r) ≤
            ENNReal.ofReal ((n : ℝ) * ((r + δ) ^ d * unitBallVolume d)) := by
          rw [ENNReal.ofReal_mul (NNReal.coe_nonneg n), ENNReal.ofReal_coe_nnreal]
          gcongr
        refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
        have hrδ_eq : r + δ = r * (1 + Λ⁻¹) := by
          dsimp only [δ]; field_simp [hΛ_pos.ne']
        have hpow_le : (1 + Λ⁻¹) ^ d ≤ 1 + (2 : ℝ) ^ d * Λ⁻¹ := by
          have h0 := one_add_pow_le_one_add_two_pow (inv_nonneg.mpr hΛ_pos.le)
            (inv_le_one_of_one_le₀ (by linarith)) d
          nlinarith [inv_nonneg.mpr hΛ_pos.le]
        calc (n : ℝ) * ((r + δ) ^ d * unitBallVolume d)
            = Λ * (1 + Λ⁻¹) ^ d := by rw [hrδ_eq, mul_pow]; dsimp only [Λ]; ring
          _ ≤ Λ * (1 + (2 : ℝ) ^ d * Λ⁻¹) := mul_le_mul_of_nonneg_left hpow_le hΛ_pos.le
          _ = Λ + (2 : ℝ) ^ d := by field_simp [hΛ_pos.ne']
      rw [← expNeg_ofReal_eq (by positivity : 0 ≤ Λ + (2 : ℝ) ^ d)]
      exact ENNReal.coe_le_coe.mpr (ENNReal.antitone_expNeg hprod_le)
    have hvol_Beuc : (Measure.pi fun _ : Fin m ↦ (volume : Measure (EuclideanSpace ℝ (Fin d))))
        B_euc = ENNReal.ofReal ((δ ^ d * unitBallVolume d) ^ m) := by
      rw [Measure.pi_pi]
      simp_rw [volume_closedBall_eq_unitBallVolume 0 hδ_pos.le]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_pow (by positivity)]
    have hcons_meas : Measurable (fun x' : Fin m → FlatTorus d ↦ F (Fin.cons x₀ x')) :=
      hmeas_F.comp (measurable_pi_iff.mpr fun i ↦
        Fin.cases measurable_const (fun j ↦ measurable_pi_apply j) i)
    calc ENNReal.ofReal ((δ ^ d * unitBallVolume d) ^ m * Real.exp (-(Λ + (2 : ℝ) ^ d)))
        = ENNReal.ofReal (Real.exp (-(Λ + (2 : ℝ) ^ d))) *
            (Measure.pi fun _ : Fin m ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))) B_euc := by
          rw [hvol_Beuc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
      _ = ∫⁻ _ in B_euc, ENNReal.ofReal (Real.exp (-(Λ + (2 : ℝ) ^ d)))
            ∂Measure.pi (fun _ : Fin m ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
          (setLIntegral_const B_euc _).symm
      _ ≤ ∫⁻ y in B_euc, F (Fin.cons x₀ (fun j ↦ x₀ + flatTorusQuotient d (y j)))
            ∂Measure.pi (fun _ : Fin m ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
          setLIntegral_mono' (MeasurableSet.univ_pi fun _ ↦ measurableSet_closedBall) hpt
      _ = ∫⁻ x' in B_torus, F (Fin.cons x₀ x')
            ∂Measure.pi (fun _ : Fin m ↦ flatTorusHaarMeasure d) :=
          hmp_B.lintegral_comp hcons_meas
      _ ≤ ∫⁻ x' : Fin m → FlatTorus d, F (Fin.cons x₀ x')
            ∂Measure.pi (fun _ : Fin m ↦ flatTorusHaarMeasure d) :=
          setLIntegral_le_lintegral B_torus _
  have houter_lb : ENNReal.ofReal ((δ ^ d * unitBallVolume d) ^ m *
        Real.exp (-(Λ + (2 : ℝ) ^ d))) ≤
      ∫⁻ x, F x ∂Measure.pi (fun _ : Fin (m + 1) ↦ flatTorusHaarMeasure d) := by
    rw [hsplit_int]
    calc ENNReal.ofReal ((δ ^ d * unitBallVolume d) ^ m * Real.exp (-(Λ + (2 : ℝ) ^ d)))
        = ∫⁻ _ : FlatTorus d, ENNReal.ofReal ((δ ^ d * unitBallVolume d) ^ m *
            Real.exp (-(Λ + (2 : ℝ) ^ d))) ∂flatTorusHaarMeasure d := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ x₀ : FlatTorus d,
            ∫⁻ x' : Fin m → FlatTorus d, F (Fin.cons x₀ x')
              ∂Measure.pi (fun _ : Fin m ↦ flatTorusHaarMeasure d)
            ∂flatTorusHaarMeasure d := lintegral_mono hslice_lb
  have hpref : ((n : ℝ≥0∞) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ≥0∞)) =
      ENNReal.ofReal ((n : ℝ) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_pow (NNReal.coe_nonneg n), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast]
  rw [hpref]
  have hmul_lb : ENNReal.ofReal ((n : ℝ) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) *
        ENNReal.ofReal ((δ ^ d * unitBallVolume d) ^ m * Real.exp (-(Λ + (2 : ℝ) ^ d))) ≤
      ENNReal.ofReal ((n : ℝ) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) *
        ∫⁻ x, F x ∂Measure.pi (fun _ : Fin (m + 1) ↦ flatTorusHaarMeasure d) := by
    gcongr
  refine le_trans (le_of_eq ?_) hmul_lb
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hpow_eq : (d - 1) * m + m = d * m := by
    have : d - 1 + 1 = d := Nat.sub_add_cancel hd
    nlinarith
  have hrexp : Real.exp (-(Λ + (2 : ℝ) ^ d)) = Real.exp (-(2 : ℝ) ^ d) * Real.exp (-Λ) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hrexp]
  have hδd : (δ ^ d * unitBallVolume d) ^ m = (r ^ d * unitBallVolume d) ^ m / Λ ^ (d * m) := by
    dsimp only [δ]; rw [div_pow, div_mul_eq_mul_div, div_pow, ← pow_mul]
  rw [hδd, pow_succ', show ((m + 1) - 1) = m from Nat.add_sub_cancel m 1]
  have hΛm : (n : ℝ) ^ m * (r ^ d * unitBallVolume d) ^ m = Λ ^ m := by
    rw [← mul_pow]; congr 1; dsimp only [Λ]; ring
  have hΛsplit : Λ ^ (d * m) = Λ ^ ((d - 1) * m) * Λ ^ m := by rw [← pow_add, hpow_eq]
  have hfac : (Nat.factorial (m + 1) : ℝ) ≠ 0 := by positivity
  have hΛm_ne : Λ ^ m ≠ 0 := pow_ne_zero m hΛ_pos.ne'
  have hΛdm_ne : Λ ^ ((d - 1) * m) ≠ 0 := pow_ne_zero _ hΛ_pos.ne'
  rw [hΛsplit]
  field_simp [hfac, hΛm_ne, hΛdm_ne]
  rw [← hΛm]
  ring

/-- **First-moment upper bound** for connected components of size `k` (`1 ≤ d`, `1 ≤ k`):
there exists `C > 0` (depending only on `d, k`) such that whenever `0 < r`, `k * r < 1 / 4`, and
`1 ≤ Λ := n * ω_d * r^d`,
`𝔼[N_k] ≤ C * n / Λ^((d - 1)*(k - 1)) * exp (-Λ)`. -/
theorem lintegral_torusNumComponents_le {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    ∃ C > 0, ∀ {n : ℝ≥0} {r : ℝ}, 0 < r → (k : ℝ) * r < 1 / 4 →
      1 ≤ (n : ℝ) * unitBallVolume d * r ^ d →
      ∫⁻ ω, (torusNumComponents r k ω : ℝ≥0∞)
          ∂poissonConfigMeasure n (flatTorusHaarMeasure d) ≤
        ENNReal.ofReal (C * (n : ℝ) /
          ((n : ℝ) * unitBallVolume d * r ^ d) ^ ((d - 1) * (k - 1)) *
          Real.exp (-((n : ℝ) * unitBallVolume d * r ^ d))) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  by_cases hm : m = 0
  · subst hm
    refine ⟨1, zero_lt_one, fun {n} {r} hr hkr _ ↦ ?_⟩
    rw [lintegral_torusNumComponents_one hd hr.le (by linarith)]
    simp
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hω_pos : 0 < unitBallVolume d := unitBallVolume_pos d
  have hcc_pos : 0 < crescentConst d := crescentConst_pos d
  set c_m : ℝ := crescentConst d / ((m : ℝ) ^ 2 * unitBallVolume d)
  have hcm_pos : 0 < c_m := by positivity
  set C : ℝ := ((2 * (d : ℝ) / c_m) ^ d / unitBallVolume d) ^ m / (Nat.factorial (m + 1) : ℝ)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {n} {r} hr hkr hΛ ↦ ?_⟩
  set Λ : ℝ := (n : ℝ) * unitBallVolume d * r ^ d
  have hΛ_pos : 0 < Λ := by linarith
  rw [lintegral_torusNumComponents hd r (m + 1) n]
  let F : (Fin (m + 1) → FlatTorus d) → ℝ≥0∞ :=
    {x : Fin (m + 1) → FlatTorus d | (SimpleGraph.geometricGraph x r).Connected}.indicator
      (fun x ↦ (ENNReal.expNeg
        ((n : ℝ≥0∞) * flatTorusHaarMeasure d (⋃ i, Metric.closedBall (x i) r)) : ℝ≥0∞))
  have hmeas_F : Measurable F := measurable_expNeg_torusUnionClosedBall d (m + 1) r n
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ FlatTorus d) 0
  have hmp_split : MeasurePreserving e.symm
      ((flatTorusHaarMeasure d).prod (Measure.pi fun _ : Fin m ↦ flatTorusHaarMeasure d))
      (Measure.pi fun _ : Fin (m + 1) ↦ flatTorusHaarMeasure d) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ flatTorusHaarMeasure d) 0).symm e
  have hsplit_int : ∫⁻ x, F x ∂Measure.pi (fun _ : Fin (m + 1) ↦ flatTorusHaarMeasure d) =
      ∫⁻ x₀ : FlatTorus d,
        ∫⁻ x' : Fin m → FlatTorus d, F (Fin.cons x₀ x')
          ∂Measure.pi (fun _ : Fin m ↦ flatTorusHaarMeasure d)
        ∂flatTorusHaarMeasure d := by
    rw [← hmp_split.lintegral_comp_emb e.symm.measurableEmbedding,
      MeasureTheory.lintegral_prod (fun p ↦ F (e.symm p))
        (hmeas_F.comp e.symm.measurable).aemeasurable]
    refine lintegral_congr fun x₀ ↦ lintegral_congr fun x' ↦ ?_
    change F (Fin.insertNth 0 x₀ x') = F (Fin.cons x₀ x')
    simp only [Fin.insertNth_zero]
    congr 1
  set R : ℝ := (m : ℝ) * r
  have hR0 : 0 ≤ R := by positivity
  have hRr : R + r < 1 / 2 := by
    have : R + r = ((m + 1 : ℕ) : ℝ) * r := by dsimp only [R]; push_cast; ring
    linarith
  have hR_lt_half : R < 1 / 2 := by linarith
  have hslice_ub (x₀ : FlatTorus d) :
      ∫⁻ x' : Fin m → FlatTorus d, F (Fin.cons x₀ x')
          ∂Measure.pi (fun _ : Fin m ↦ flatTorusHaarMeasure d) ≤
        ENNReal.ofReal (Real.exp (-Λ) * ((2 * (d : ℝ) * r / (c_m * Λ)) ^ d) ^ m) := by
    let B_torus : Set (Fin m → FlatTorus d) := Set.univ.pi fun _ ↦ Metric.closedBall x₀ R
    let B_euc : Set (Fin m → EuclideanSpace ℝ (Fin d)) :=
      Set.univ.pi fun _ ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
    have hsupp : ∫⁻ x' : Fin m → FlatTorus d, F (Fin.cons x₀ x')
          ∂Measure.pi (fun _ : Fin m ↦ flatTorusHaarMeasure d) =
        ∫⁻ x' in B_torus, F (Fin.cons x₀ x')
          ∂Measure.pi (fun _ : Fin m ↦ flatTorusHaarMeasure d) := by
      rw [← lintegral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_closedBall)]
      refine lintegral_congr fun x' ↦ ?_
      by_cases hx' : x' ∈ B_torus
      · rw [indicator_of_mem hx']
      · rw [indicator_of_notMem hx']
        have hnotconn : ¬ (SimpleGraph.geometricGraph (Fin.cons x₀ x') r).Connected := by
          intro hconn
          apply hx'
          intro j _
          have hd_le := dist_le_pred_mul_of_geometricGraph_connected hr.le hconn j.succ 0
          simpa [Metric.mem_closedBall, R] using hd_le
        exact indicator_of_notMem hnotconn _
    rw [hsupp]
    have hmp_B := measurePreserving_pi_add_flatTorusQuotient (m := m) x₀ hR_lt_half
    have hcons_meas : Measurable (fun x' : Fin m → FlatTorus d ↦ F (Fin.cons x₀ x')) :=
      hmeas_F.comp (measurable_pi_iff.mpr fun i ↦
        Fin.cases measurable_const (fun j ↦ measurable_pi_apply j) i)
    rw [← hmp_B.lintegral_comp hcons_meas]
    set α : ℝ := c_m * Λ / r
    have hα_pos : 0 < α := by positivity
    have hpt (y : Fin m → EuclideanSpace ℝ (Fin d)) (hy : y ∈ B_euc) :
        F (Fin.cons x₀ (fun j ↦ x₀ + flatTorusQuotient d (y j))) ≤
          ENNReal.ofReal (Real.exp (-Λ)) *
            ∏ j : Fin m, ENNReal.ofReal (Real.exp (-α * ‖y j‖)) := by
      have hy_norm : ∀ j : Fin m, ‖y j‖ ≤ R := fun j ↦ by
        simpa [Metric.mem_closedBall, dist_zero_right] using hy j (mem_univ j)
      let x_full : Fin (m + 1) → FlatTorus d :=
        Fin.cons x₀ (fun j : Fin m ↦ x₀ + flatTorusQuotient d (y j))
      let y_full : Fin (m + 1) → EuclideanSpace ℝ (Fin d) := Fin.cons 0 y
      have hF_le : F x_full ≤ (ENNReal.expNeg
          ((n : ℝ≥0∞) * flatTorusHaarMeasure d (⋃ i, Metric.closedBall (x_full i) r)) : ℝ≥0∞) :=
        indicator_le_self' (fun _ _ ↦ zero_le) x_full
      refine hF_le.trans ?_
      rw [flatTorusHaarMeasure_union_closedBall_cons x₀ hR0 hRr hy_norm]
      have hvol_j (j : Fin m) :
          ENNReal.ofReal (r ^ d * unitBallVolume d +
              crescentConst d * r ^ (d - 1) * (‖y j‖ / (m : ℝ))) ≤
            volume (⋃ i : Fin (m + 1), Metric.closedBall (y_full i) r) := by
        have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ∪
              Metric.closedBall (y j) r ⊆
            ⋃ i : Fin (m + 1), Metric.closedBall (y_full i) r :=
          union_subset (subset_iUnion_of_subset 0 (by simp [y_full]))
            (subset_iUnion_of_subset j.succ (by simp [y_full]))
        have hmin_ge : ‖y j‖ / (m : ℝ) ≤ min r ‖y j‖ := by
          refine le_min ?_ ?_
          · rw [div_le_iff₀ hm_pos, mul_comm]; exact hy_norm j
          · exact div_le_self (norm_nonneg _) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm)
        have hdisj : Disjoint (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)
            (Metric.closedBall (y j) r \ Metric.closedBall 0 r) := disjoint_sdiff_self_right
        have hunion_eq : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ∪
              (Metric.closedBall (y j) r \ Metric.closedBall 0 r) =
            Metric.closedBall 0 r ∪ Metric.closedBall (y j) r := union_sdiff_self
        calc ENNReal.ofReal (r ^ d * unitBallVolume d +
              crescentConst d * r ^ (d - 1) * (‖y j‖ / (m : ℝ)))
            = ENNReal.ofReal (r ^ d * unitBallVolume d) +
                ENNReal.ofReal (crescentConst d * r ^ (d - 1) * (‖y j‖ / (m : ℝ))) :=
              ENNReal.ofReal_add (by positivity) (by positivity)
          _ ≤ volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) +
                volume (Metric.closedBall (y j) r \ Metric.closedBall 0 r) := by
              rw [volume_closedBall_eq_unitBallVolume 0 hr.le]
              gcongr
              exact (ENNReal.ofReal_le_ofReal
                (mul_le_mul_of_nonneg_left hmin_ge (by positivity))).trans
                (crescent_volume_lower_bound hd hr (y j))
          _ = volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ∪
                Metric.closedBall (y j) r) := by
              rw [← hunion_eq, measure_union hdisj
                (measurableSet_closedBall.diff measurableSet_closedBall)]
          _ ≤ volume (⋃ i : Fin (m + 1), Metric.closedBall (y_full i) r) :=
              measure_mono hsub
      have hvol_avg :
          ENNReal.ofReal (r ^ d * unitBallVolume d +
              (crescentConst d * r ^ (d - 1) / (m : ℝ) ^ 2) * ∑ j : Fin m, ‖y j‖) ≤
            volume (⋃ i : Fin (m + 1), Metric.closedBall (y_full i) r) := by
        have hfin : volume (⋃ i : Fin (m + 1), Metric.closedBall (y_full i) r) ≠ ⊤ :=
          ((measure_iUnion_fintype_le _ _).trans_lt
            (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_closedBall_lt_top)).ne
        rw [← ENNReal.ofReal_toReal hfin]
        refine ENNReal.ofReal_le_ofReal ?_
        have hle_j : ∀ j : Fin m, r ^ d * unitBallVolume d +
            crescentConst d * r ^ (d - 1) * (‖y j‖ / (m : ℝ)) ≤
            (volume (⋃ i : Fin (m + 1), Metric.closedBall (y_full i) r)).toReal := fun j ↦ by
          have hj := hvol_j j
          rw [← ENNReal.ofReal_toReal hfin] at hj
          exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hj
        have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hle_j j
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div] at hsum
        have hdiv := (div_le_iff₀ hm_pos).mpr (by linarith :
          (m : ℝ) * (r ^ d * unitBallVolume d) +
            crescentConst d * r ^ (d - 1) * ((∑ j : Fin m, ‖y j‖) / (m : ℝ)) ≤
          (volume (⋃ i : Fin (m + 1), Metric.closedBall (y_full i) r)).toReal * (m : ℝ))
        refine le_trans (le_of_eq ?_) hdiv
        field_simp [hm_pos.ne']
      have hmul_lb :
          ENNReal.ofReal (Λ + ∑ j : Fin m, α * ‖y j‖) ≤
            (n : ℝ≥0∞) * volume (⋃ i : Fin (m + 1), Metric.closedBall (y_full i) r) := by
        have hmul : ENNReal.ofReal ((n : ℝ) * (r ^ d * unitBallVolume d +
              (crescentConst d * r ^ (d - 1) / (m : ℝ) ^ 2) * ∑ j : Fin m, ‖y j‖)) ≤
            (n : ℝ≥0∞) * volume (⋃ i : Fin (m + 1), Metric.closedBall (y_full i) r) := by
          rw [ENNReal.ofReal_mul (NNReal.coe_nonneg n), ENNReal.ofReal_coe_nnreal]
          gcongr
        refine le_trans (le_of_eq ?_) hmul
        congr 1
        rw [mul_add, ← Finset.mul_sum]
        have hr_pow : r ^ d = r ^ (d - 1) * r := by
          conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
        have hcoeff : (n : ℝ) * (crescentConst d * r ^ (d - 1) / (m : ℝ) ^ 2) = α := by
          dsimp only [α, c_m, Λ]
          rw [hr_pow]
          field_simp [hr.ne', hω_pos.ne', hm_pos.ne']
        rw [← hcoeff]
        dsimp only [Λ]
        ring
      have hexp_le := ENNReal.coe_le_coe.mpr (ENNReal.antitone_expNeg hmul_lb)
      refine hexp_le.trans (le_of_eq ?_)
      have hnn : 0 ≤ Λ + ∑ j : Fin m, α * ‖y j‖ :=
        add_nonneg hΛ_pos.le (Finset.sum_nonneg fun _ _ ↦ by positivity)
      rw [expNeg_ofReal_eq hnn, neg_add, Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_pos _).le, ← Finset.sum_neg_distrib, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ by rw [neg_mul]
    have hfac_meas : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (Real.exp (-α * ‖z‖))) :=
      ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul continuous_norm.measurable))
    calc ∫⁻ y in B_euc, F (Fin.cons x₀ (fun j ↦ x₀ + flatTorusQuotient d (y j)))
          ∂Measure.pi (fun _ : Fin m ↦ (volume : Measure (EuclideanSpace ℝ (Fin d))))
        ≤ ∫⁻ y in B_euc, ENNReal.ofReal (Real.exp (-Λ)) *
            (∏ j : Fin m, ENNReal.ofReal (Real.exp (-α * ‖y j‖)))
          ∂Measure.pi (fun _ : Fin m ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
          setLIntegral_mono' (MeasurableSet.univ_pi fun _ ↦ measurableSet_closedBall) hpt
      _ ≤ ∫⁻ y : Fin m → EuclideanSpace ℝ (Fin d), ENNReal.ofReal (Real.exp (-Λ)) *
            (∏ j : Fin m, ENNReal.ofReal (Real.exp (-α * ‖y j‖)))
          ∂Measure.pi (fun _ : Fin m ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
          setLIntegral_le_lintegral B_euc _
      _ = ENNReal.ofReal (Real.exp (-Λ)) *
            ∫⁻ y : Fin m → EuclideanSpace ℝ (Fin d),
              (∏ j : Fin m, ENNReal.ofReal (Real.exp (-α * ‖y j‖)))
            ∂Measure.pi (fun _ : Fin m ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
          lintegral_const_mul _ (Finset.measurable_prod _ fun j _ ↦
            hfac_meas.comp (measurable_pi_apply j))
      _ = ENNReal.ofReal (Real.exp (-Λ)) *
            ∏ _ : Fin m, ∫⁻ z : EuclideanSpace ℝ (Fin d),
              ENNReal.ofReal (Real.exp (-α * ‖z‖)) ∂volume := by
          congr 1
          exact TauCeti.lintegral_fintype_prod_eq_prod _ (fun _ ↦ hfac_meas)
      _ ≤ ENNReal.ofReal (Real.exp (-Λ)) *
            ∏ _ : Fin m, ENNReal.ofReal ((2 * (d : ℝ) / α) ^ d) := by
          gcongr
          exact lintegral_exp_neg_mul_norm_euclidean hd hα_pos
      _ = ENNReal.ofReal (Real.exp (-Λ) * ((2 * (d : ℝ) * r / (c_m * Λ)) ^ d) ^ m) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
          congr 3
          dsimp only [α]
          field_simp [hcm_pos.ne', hΛ_pos.ne', hr.ne']
  have houter_ub :
      ∫⁻ x, F x ∂Measure.pi (fun _ : Fin (m + 1) ↦ flatTorusHaarMeasure d) ≤
        ENNReal.ofReal (Real.exp (-Λ) * ((2 * (d : ℝ) * r / (c_m * Λ)) ^ d) ^ m) := by
    rw [hsplit_int]
    calc ∫⁻ x₀ : FlatTorus d,
            ∫⁻ x' : Fin m → FlatTorus d, F (Fin.cons x₀ x')
              ∂Measure.pi (fun _ : Fin m ↦ flatTorusHaarMeasure d)
            ∂flatTorusHaarMeasure d
        ≤ ∫⁻ _ : FlatTorus d,
            ENNReal.ofReal (Real.exp (-Λ) * ((2 * (d : ℝ) * r / (c_m * Λ)) ^ d) ^ m)
            ∂flatTorusHaarMeasure d := lintegral_mono hslice_ub
      _ = ENNReal.ofReal (Real.exp (-Λ) * ((2 * (d : ℝ) * r / (c_m * Λ)) ^ d) ^ m) := by
          rw [lintegral_const, measure_univ, mul_one]
  have hpref : ((n : ℝ≥0∞) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ≥0∞)) =
      ENNReal.ofReal ((n : ℝ) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_pow (NNReal.coe_nonneg n), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast]
  rw [hpref]
  have hmul_ub : ENNReal.ofReal ((n : ℝ) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) *
        ∫⁻ x, F x ∂Measure.pi (fun _ : Fin (m + 1) ↦ flatTorusHaarMeasure d) ≤
      ENNReal.ofReal ((n : ℝ) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) *
        ENNReal.ofReal (Real.exp (-Λ) * ((2 * (d : ℝ) * r / (c_m * Λ)) ^ d) ^ m) := by
    gcongr
  refine hmul_ub.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hpow_eq : (d - 1) * m + m = d * m := by
    have : d - 1 + 1 = d := Nat.sub_add_cancel hd
    nlinarith
  have hΛsplit : Λ ^ (d * m) = Λ ^ ((d - 1) * m) * Λ ^ m := by rw [← pow_add, hpow_eq]
  have hfac : (Nat.factorial (m + 1) : ℝ) ≠ 0 := by positivity
  have hΛm_ne : Λ ^ m ≠ 0 := pow_ne_zero m hΛ_pos.ne'
  have hΛdm_ne : Λ ^ ((d - 1) * m) ≠ 0 := pow_ne_zero _ hΛ_pos.ne'
  have hterm : ((2 * (d : ℝ) * r / (c_m * Λ)) ^ d) ^ m =
      ((2 * (d : ℝ) / c_m) ^ d) ^ m * (r ^ d) ^ m / Λ ^ (d * m) := by
    have h1 : 2 * (d : ℝ) * r / (c_m * Λ) = (2 * (d : ℝ) / c_m) * r / Λ := by
      field_simp [hcm_pos.ne', hΛ_pos.ne']
    rw [h1, div_pow, mul_pow, div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  rw [hterm, hΛsplit, pow_succ', show ((m + 1) - 1) = m from Nat.add_sub_cancel m 1]
  dsimp only [C]
  rw [div_pow]
  have hnm : (n : ℝ) ^ m * (r ^ d) ^ m * (unitBallVolume d) ^ m = Λ ^ m := by
    rw [← mul_pow, ← mul_pow]; congr 1; dsimp only [Λ]; ring
  field_simp [hfac, hΛm_ne, hΛdm_ne, pow_ne_zero m hω_pos.ne']
  rw [← hnm]
  have hc_ne : c_m ≠ 0 := hcm_pos.ne'
  generalize c_m = x at hc_ne ⊢
  rw [div_pow, div_pow, mul_pow]
  field_simp [pow_ne_zero m hω_pos.ne', pow_ne_zero m (pow_ne_zero d hc_ne)]
  rw [mul_pow]
  ring

end FirstMoment

end Papers.arxiv_2310_00350
