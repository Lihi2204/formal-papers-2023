module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Taariq Mowzer, "Convergence in
   distribution of the Bernstein-Durrmeyer kernel and pointwise convergence of a generalised
   operator for functions of bounded variation", arXiv:2303.11061,
   https://arxiv.org/abs/2303.11061, DOI: https://doi.org/10.1016/j.jat.2024.106086. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.Order.LeftRightLim
public import Papers.arxiv_2303_11061.Operators
public import Papers.arxiv_2303_11061.BetaNormalApprox
public import Papers.arxiv_2303_11061.CompactAndBoundedConvergence

import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.Probability.Quantile

/-!
# Pointwise Convergence of the Generalised Bernstein–Durrmeyer Operator

This module formalizes the compact uniform normal approximation of the Lupaş Beta operator,
the limiting weight kernel `weightedLimitNu` and its closed-form evaluations, the pointwise
convergence theorem for the weighted Bernstein–Durrmeyer operator on functions of bounded
variation, its continuous-weight and unweighted corollaries (including Guo's theorem), and a
concrete step-weight non-vacuity witness, all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_11061.lupasBetaOp_tendstoUniformlyOn` and
  `Papers.arxiv_2303_11061.lupasBetaOp_div_nat_tendstoUniformlyOn`: uniform convergence of
  `L_n(f)(x + α / √n)` on compact subsets of `ℝ`.
* `Papers.arxiv_2303_11061.weightedLimitNu`: integral parameter `ν(w⁻, w⁺)` with `_def`,
  `_apply`, `weightedLimitNu_eq_half_of_eq`, `weightedLimitNu_of_left_zero`,
  `weightedLimitNu_of_right_zero`, and `weightedLimitNu_eq_log_formula`.
* `Papers.arxiv_2303_11061.weightedBernsteinDurrmeyerOp_tendsto`: pointwise convergence of
  `M_{n,w}(f)(x)` for bounded-variation functions and weights.
* `Papers.arxiv_2303_11061.weightedBernsteinDurrmeyerOp_tendsto_log_formula`: pointwise
  convergence with the closed-form logarithmic limit constant for distinct positive one-sided
  weight limits.
* `Papers.arxiv_2303_11061.weightedBernsteinDurrmeyerOp_tendsto_of_leftLim_eq_rightLim`,
  `Papers.arxiv_2303_11061.weightedBernsteinDurrmeyerOp_tendsto_of_continuousAt`,
  `Papers.arxiv_2303_11061.bernsteinDurrmeyerOp_tendsto_bv` (on `Polynomial.bernsteinDurrmeyer`),
  and `Papers.arxiv_2303_11061.stepWeight_weightedBernsteinDurrmeyerOp_tendsto_witness`.

## Source correspondence

* `Manuscript.tex`, `\label{lem:incomplete_beta_approx}`:
  `lupasBetaOp_tendstoUniformlyOn`, `lupasBetaOp_div_nat_tendstoUniformlyOn`.
* `Manuscript.tex`, `\label{thrm:result_stated_twice_first}` and
  `\label{eqn:weighted_char}`: `weightedLimitNu`, `weightedBernsteinDurrmeyerOp_tendsto`, and
  `weightedBernsteinDurrmeyerOp_tendsto_log_formula`.
* `Manuscript.tex`, `\label{eqn:Well-known-disc}`:
  `weightedBernsteinDurrmeyerOp_tendsto_of_leftLim_eq_rightLim`,
  `weightedBernsteinDurrmeyerOp_tendsto_of_continuousAt`, and `bernsteinDurrmeyerOp_tendsto_bv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_11061

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

/-! ### Uniform convergence of the Lupaş Beta operator -/

private lemma lupasBetaOp_seq_tendsto {f : ℝ → ℝ}
    (hf : BoundedVariationOn f (Set.Icc (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    {αs : ℕ → ℝ} {a : ℝ} (hα : Tendsto αs atTop (𝓝 a)) :
    Tendsto (fun n ↦ lupasBetaOp n f (x + αs n / √(n : ℝ))) atTop
      (𝓝 (cdf (gaussianReal 0 ⟨x * (1 - x), by nlinarith [hx.1, hx.2]⟩) (-a) *
          Function.leftLim f x +
        (1 - cdf (gaussianReal 0 ⟨x * (1 - x), by nlinarith [hx.1, hx.2]⟩) (-a)) *
          Function.rightLim f x)) := by
  classical
  let v : ℝ≥0 := ⟨x * (1 - x), by nlinarith [hx.1, hx.2]⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (mul_pos hx.1 (sub_pos.mpr hx.2)).ne'
  let y : ℕ → ℝ := fun n ↦ x + αs n / √(n : ℝ)
  let k : ℕ → ℝ := fun n ↦ (n : ℝ) * y n
  have hsqrt : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hy_lim : Tendsto y atTop (𝓝 x) := by
    simpa only [y, add_zero] using tendsto_const_nhds.add (hα.div_atTop hsqrt)
  have hev_y : ∀ᶠ n in atTop, y n ∈ Set.Ioo (0 : ℝ) 1 ∧ 1 ≤ n :=
    (hy_lim.eventually (isOpen_Ioo.mem_nhds hx)).and (eventually_ge_atTop 1)
  have hk_lim : Tendsto (fun n : ℕ ↦ √(n : ℝ) * (k n / n - x)) atTop (𝓝 a) := by
    refine hα.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hs_pos : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
    dsimp [k, y]; field_simp [hn_pos.ne', hs_pos.ne']; ring
  let P : (n : ℕ) → Measure ℝ := fun n ↦
    if _ : y n ∈ Set.Icc (0 : ℝ) 1 ∧ 1 ≤ n then
      betaMeasure (k n + 1) ((n : ℝ) - k n + 1)
    else gaussianReal 0 1
  have hP_prob (n : ℕ) : IsProbabilityMeasure (P n) := by
    dsimp only [P]; split_ifs with h
    · exact isProbabilityMeasureBeta
        (add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg n) h.1.1) one_pos)
        (by dsimp only [k]; linarith [mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr h.1.2)])
    · infer_instance
  have hB : ∀ᶠ n in atTop,
      HasLaw (id : ℝ → ℝ) (betaMeasure (k n + 1) ((n : ℝ) - k n + 1)) (P n) := by
    filter_upwards [hev_y] with n hn
    have hP_eq : P n = betaMeasure (k n + 1) ((n : ℝ) - k n + 1) := by
      dsimp only [P]; split_ifs with h'
      · rfl
      · exact absurd ⟨Set.Ioo_subset_Icc_self hn.1, hn.2⟩ h'
    rw [hP_eq]; exact HasLaw.id
  let P' : Measure ℝ := gaussianReal a v
  have hX := beta_nat_eventually_tendstoInDistribution_normal hx hk_lim
    (B := fun _ ↦ id) (P := P) (fun _ ↦ aemeasurable_id) hB (Z := id) (HasLaw.id (μ := P'))
  let hn : ℕ → ℝ → ℝ := fun n t ↦ Set.indicator (Set.Icc (0 : ℝ) 1) f (t / √(n : ℝ) + x)
  let h : ℝ → ℝ := fun t ↦
    if t < 0 then Function.leftLim f x else if t = 0 then f x else Function.rightLim f x
  have hfn_meas : ∀ n, Measurable (hn n) := fun n ↦
    (measurable_indicator_Icc_of_boundedVariationOn hf).comp (by fun_prop)
  obtain ⟨M, hM0, hM⟩ := exists_bound_of_boundedVariationOn_Icc hf
  have hfn_bdd : ∃ C : ℝ, ∀ n t, |hn n t| ≤ C := ⟨M, fun n t ↦ by
    dsimp [hn]; by_cases ht : t / √(n : ℝ) + x ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem ht]; exact hM _ ht
    · rw [Set.indicator_of_notMem ht, abs_zero]; exact hM0⟩
  have hfn_unif : ∀ a₁ b₁ : ℝ, a₁ ≤ b₁ → TendstoUniformlyOn hn h atTop (Set.Icc a₁ b₁) := by
    intro a₁ b₁ _; rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨δ₁, hδ₁, hL⟩ := Metric.mem_nhdsWithin_iff.mp
      (tendsto_leftLim_of_boundedVariationOn_Icc hf hx (Metric.ball_mem_nhds _ hε))
    obtain ⟨δ₂, hδ₂, hR⟩ := Metric.mem_nhdsWithin_iff.mp
      (tendsto_rightLim_of_boundedVariationOn_Icc hf hx (Metric.ball_mem_nhds _ hε))
    let r : ℝ := max (max |a₁| |b₁|) 1
    let d : ℝ := min (min x (1 - x)) (min δ₁ δ₂)
    have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hd : 0 < d := lt_min (lt_min hx.1 (sub_pos.mpr hx.2)) (lt_min hδ₁ hδ₂)
    obtain ⟨N, hN⟩ := exists_nat_gt ((r / d) ^ 2)
    refine eventually_atTop.mpr ⟨max N 1, fun n hn_ge t ht ↦ ?_⟩
    have hs_pos : (0 : ℝ) < √(n : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr ((le_max_right N 1).trans hn_ge))
    have h_ratio : r / √(n : ℝ) < d := by
      rw [div_lt_iff₀ hs_pos, mul_comm]; refine (div_lt_iff₀ hd).mp ?_
      rw [← Real.sqrt_sq (div_nonneg hr.le hd.le)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _)
        (hN.trans_le (Nat.cast_le.mpr ((le_max_left N 1).trans hn_ge)))
    have ht_abs : |t| ≤ r := abs_le.mpr
      ⟨by linarith [ht.1, neg_le_abs a₁, le_max_left |a₁| |b₁|, le_max_left (max |a₁| |b₁|) 1],
       by linarith [ht.2, le_abs_self b₁, le_max_right |a₁| |b₁|, le_max_left (max |a₁| |b₁|) 1]⟩
    have hstep_abs : |t / √(n : ℝ)| < d := by
      rw [abs_div, abs_of_pos hs_pos]
      exact (div_le_div_of_nonneg_right ht_abs hs_pos.le).trans_lt h_ratio
    have hstep_mem : t / √(n : ℝ) + x ∈ Set.Ioo (0 : ℝ) 1 := by
      have hd1 : d ≤ x := (min_le_left _ _).trans (min_le_left _ _)
      have hd2 : d ≤ 1 - x := (min_le_left _ _).trans (min_le_right _ _)
      obtain ⟨h1, h2⟩ := abs_lt.mp hstep_abs; exact ⟨by linarith, by linarith⟩
    have hball : t / √(n : ℝ) + x ∈ Metric.ball x d := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_right]; exact hstep_abs
    rw [show hn n t = f (t / √(n : ℝ) + x) from
      Set.indicator_of_mem (Set.Ioo_subset_Icc_self hstep_mem) f]
    rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
    · rw [show h t = Function.leftLim f x from ite_eq_left_iff.mpr fun h0 ↦ absurd ht_neg h0,
        dist_comm]
      exact Metric.mem_ball.mp (hL ⟨Metric.ball_subset_ball
        ((min_le_right _ _).trans (min_le_left _ _)) hball,
        by change t / √(n : ℝ) + x < x; linarith [div_neg_of_neg_of_pos ht_neg hs_pos]⟩)
    · rw [show h 0 = f x by simp [h], zero_div, zero_add, dist_self]; exact hε
    · rw [show h t = Function.rightLim f x by simp [h, not_lt.mpr ht_pos.le, ht_pos.ne'],
        dist_comm]
      exact Metric.mem_ball.mp (hR ⟨Metric.ball_subset_ball
        ((min_le_right _ _).trans (min_le_right _ _)) hball,
        by change x < t / √(n : ℝ) + x; linarith [div_pos ht_pos hs_pos]⟩)
  have hh_meas : Measurable h := measurable_const.ite measurableSet_Iio
    (measurable_const.ite (measurableSet_singleton 0) measurable_const)
  have hD_sub : {t : ℝ | ¬ ContinuousAt h t} ⊆ {0} := by
    intro t ht; by_contra hne; rcases lt_or_gt_of_ne hne with ht0 | ht0
    · refine ht ((continuousAt_const (y := Function.leftLim f x)).congr ?_)
      filter_upwards [Iio_mem_nhds ht0] with s hs
      exact (ite_eq_left_iff.mpr fun hnot ↦ absurd hs hnot).symm
    · refine ht ((continuousAt_const (y := Function.rightLim f x)).congr ?_)
      filter_upwards [Ioi_mem_nhds ht0] with s hs; simp [h, not_lt.mpr hs.le, hs.ne']
  have hD_closed : IsClosed {t : ℝ | ¬ ContinuousAt h t} :=
    ((Set.finite_singleton (0 : ℝ)).subset hD_sub).isClosed
  have _ : NullSingletonClass P' := nullSingletonClass_gaussianReal hv
  have hD_null : P' {t | ContinuousAt h t} = 1 := by
    have hopen : IsOpen {t | ContinuousAt h t} := by
      simpa only [compl_ofPred, not_not] using hD_closed.isOpen_compl
    exact (prob_compl_eq_zero_iff hopen.measurableSet).mp
      (by simpa only [compl_ofPred] using measure_mono_null hD_sub (measure_singleton 0))
  have htend := tendsto_integral_comp_of_tendstoInDistribution hX hfn_meas hfn_bdd hfn_unif
    hh_meas hD_closed hD_null
  have hint_eq : ∀ᶠ n in atTop,
      lupasBetaOp n f (y n) = ∫ θ, hn n (√(n : ℝ) * (θ - x)) ∂(P n) := by
    filter_upwards [hev_y] with n hn_y
    have hyIcc : y n ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hn_y.1
    have hP_eq : P n = betaMeasure (k n + 1) ((n : ℝ) - k n + 1) := by
      dsimp only [P]; split_ifs with h'
      · rfl
      · exact absurd ⟨hyIcc, hn_y.2⟩ h'
    rw [lupasBetaOp_eq_integral_betaMeasure f hyIcc, ← show k n = (n : ℝ) * y n from rfl,
      ← show (n : ℝ) - k n = (n : ℝ) * (1 - y n) from by dsimp [k]; ring, ← hP_eq]
    refine integral_congr_ae ?_
    have hae : ∀ᵐ θ ∂(P n), θ ∈ Set.Icc (0 : ℝ) 1 := by
      rw [hP_eq]; exact TauCeti.Probability.ae_mem_Icc_betaMeasure _ _
    filter_upwards [hae] with θ hθ
    have hs_pos : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_y.2)
    have harg : (√(n : ℝ) * (θ - x)) / √(n : ℝ) + x = θ := by field_simp [hs_pos.ne']; ring
    dsimp [hn]; rw [harg, Set.indicator_of_mem hθ]
  have hlim_eq : ∫ t, h t ∂P' =
      cdf (gaussianReal 0 v) (-a) * Function.leftLim f x +
        (1 - cdf (gaussianReal 0 v) (-a)) * Function.rightLim f x := by
    let hstep : ℝ → ℝ := fun t ↦
      (Set.Iic (0 : ℝ)).indicator (fun _ ↦ Function.leftLim f x) t +
        (Set.Ioi (0 : ℝ)).indicator (fun _ ↦ Function.rightLim f x) t
    have hae_step : h =ᵐ[P'] hstep := by
      filter_upwards [ae_iff.mpr (by simp : P' {t : ℝ | ¬ t ≠ 0} = 0)] with t ht0
      dsimp [h, hstep]; rcases lt_or_gt_of_ne ht0 with ht | ht
      · simp [ht, ht.le, not_lt.mpr ht.le]
      · simp [ht, not_le.mpr ht, not_lt.mpr ht.le, ht.ne']
    rw [integral_congr_ae hae_step]
    have hcdf0 : cdf P' 0 = cdf (gaussianReal 0 v) (-a) := by
      rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one a hv 0,
        TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv (-a), zero_sub, sub_zero]
    dsimp only [hstep]
    rw [integral_add ((integrable_const _).indicator measurableSet_Iic)
        ((integrable_const _).indicator measurableSet_Ioi),
      integral_indicator measurableSet_Iic, integral_indicator measurableSet_Ioi,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, ← cdf_eq_real,
      Measure.measureReal_Ioi_eq_one_sub_cdf, hcdf0]
  rw [← hlim_eq]; exact htend.congr' (hint_eq.mono fun _ h ↦ h.symm)

/-- Uniform convergence of the Lupaş Beta operator `L_n(f)(x + α / √n)` on compact subsets of `ℝ`
when `f` has bounded variation on `[0, 1]` and `x ∈ (0, 1)`. -/
theorem lupasBetaOp_tendstoUniformlyOn {f : ℝ → ℝ}
    (hf : BoundedVariationOn f (Set.Icc (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun (n : ℕ) α ↦ lupasBetaOp n f (x + α / √(n : ℝ)))
      (fun α ↦ cdf (gaussianReal 0 ⟨x * (1 - x), by nlinarith [hx.1, hx.2]⟩) (-α) *
          Function.leftLim f x +
        (1 - cdf (gaussianReal 0 ⟨x * (1 - x), by nlinarith [hx.1, hx.2]⟩) (-α)) *
          Function.rightLim f x)
      atTop K :=
  ((tendstoUniformlyOn_and_continuousOn_iff_seq hK _ _).mpr fun _ _ _ hα ↦
    lupasBetaOp_seq_tendsto hf hx hα).1

/-- Scaled-index form of `lupasBetaOp_tendstoUniformlyOn` at `(x * n + α * √n) / n`. -/
theorem lupasBetaOp_div_nat_tendstoUniformlyOn {f : ℝ → ℝ}
    (hf : BoundedVariationOn f (Set.Icc (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun (n : ℕ) α ↦ lupasBetaOp n f ((x * n + α * √(n : ℝ)) / n))
      (fun α ↦ cdf (gaussianReal 0 ⟨x * (1 - x), by nlinarith [hx.1, hx.2]⟩) (-α) *
          Function.leftLim f x +
        (1 - cdf (gaussianReal 0 ⟨x * (1 - x), by nlinarith [hx.1, hx.2]⟩) (-α)) *
          Function.rightLim f x)
      atTop K := by
  refine (lupasBetaOp_tendstoUniformlyOn hf hx hK).congr ?_
  filter_upwards [eventually_ge_atTop 1] with n hn α _
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs_pos : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have heq : x + α / √(n : ℝ) = (x * n + α * √(n : ℝ)) / n := by
    calc x + α / √(n : ℝ) = (x * n * √(n : ℝ) + α * n) / (√(n : ℝ) * n) := by
          field_simp [hn_pos.ne', hs_pos.ne']
      _ = (x * n * √(n : ℝ) + α * (√(n : ℝ) * √(n : ℝ))) / (√(n : ℝ) * n) := by
          rw [Real.mul_self_sqrt hn_pos.le]
      _ = (x * n + α * √(n : ℝ)) / n := by field_simp [hn_pos.ne', hs_pos.ne']
  dsimp only; rw [heq]

/-! ### Limiting weight integral `weightedLimitNu` and closed forms -/

/-- The limiting weight parameter
`ν(w⁻, w⁺) = ∫_0^1 (w⁺ * (1 - u)) / (w⁻ * u + w⁺ * (1 - u)) du`. -/
noncomputable def weightedLimitNu (wLeft wRight : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, (wRight * (1 - u)) / (wLeft * u + wRight * (1 - u))

/-- Function-level unfolding of `weightedLimitNu`. -/
theorem weightedLimitNu_def (wLeft : ℝ) :
    weightedLimitNu wLeft = fun wRight ↦
      ∫ u in (0 : ℝ)..1, (wRight * (1 - u)) / (wLeft * u + wRight * (1 - u)) := by rfl

/-- Pointwise unfolding of `weightedLimitNu`. -/
@[simp, grind =]
theorem weightedLimitNu_apply (wLeft wRight : ℝ) :
    weightedLimitNu wLeft wRight =
      ∫ u in (0 : ℝ)..1, (wRight * (1 - u)) / (wLeft * u + wRight * (1 - u)) := by rfl

/-- When `wLeft = wRight ≠ 0`, `weightedLimitNu wLeft wRight = 1 / 2`. -/
theorem weightedLimitNu_eq_half_of_eq {wLeft wRight : ℝ} (heq : wLeft = wRight) (hne : wLeft ≠ 0) :
    weightedLimitNu wLeft wRight = 1 / 2 := by
  subst heq; rw [weightedLimitNu_apply]
  have hcongr : ∫ u in (0 : ℝ)..1, (wLeft * (1 - u)) / (wLeft * u + wLeft * (1 - u)) =
      ∫ u in (0 : ℝ)..1, (1 - u) := intervalIntegral.integral_congr fun u _ ↦ by
    rw [show wLeft * u + wLeft * (1 - u) = wLeft by ring, mul_div_cancel_left₀ _ hne]
  rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_const
    (continuous_id'.intervalIntegrable 0 1), intervalIntegral.integral_const, integral_id]
  norm_num

/-- When `wLeft = 0` and `0 < wRight`, `weightedLimitNu 0 wRight = 1`. -/
theorem weightedLimitNu_of_left_zero {wRight : ℝ} (hw : 0 < wRight) :
    weightedLimitNu 0 wRight = 1 := by
  rw [weightedLimitNu_apply]
  have hae1 : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ (1 : ℝ) := ae_iff.mpr (by simp)
  have hcongr : ∫ u in (0 : ℝ)..1, (wRight * (1 - u)) / (0 * u + wRight * (1 - u)) =
      ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae1] with u hu1 hu_mem
    rw [Set.uIoc_of_le zero_le_one] at hu_mem
    rw [show 0 * u + wRight * (1 - u) = wRight * (1 - u) by ring,
      div_self (mul_pos hw (sub_pos.mpr (lt_of_le_of_ne hu_mem.2 hu1))).ne']
  rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]

/-- When `wRight = 0`, `weightedLimitNu wLeft 0 = 0`. -/
theorem weightedLimitNu_of_right_zero (wLeft : ℝ) : weightedLimitNu wLeft 0 = 0 := by
  simp [weightedLimitNu_apply]

/-- Closed-form logarithmic evaluation of `weightedLimitNu wLeft wRight` when `0 < wLeft`,
`0 < wRight`, and `wLeft ≠ wRight`. -/
theorem weightedLimitNu_eq_log_formula {wLeft wRight : ℝ} (hl : 0 < wLeft) (hr : 0 < wRight)
    (hne : wLeft ≠ wRight) :
    weightedLimitNu wLeft wRight =
      ((wRight / wLeft) ^ 2 - (wRight / wLeft) * (1 + Real.log (wRight / wLeft))) /
        (wRight / wLeft - 1) ^ 2 := by
  rw [weightedLimitNu_apply]
  let r : ℝ := wRight / wLeft
  have hr_pos : 0 < r := div_pos hr hl
  have hr_ne1 : r ≠ 1 := fun h ↦ hne ((div_eq_one_iff_eq hl.ne').mp h).symm
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr_ne1.symm
  let F : ℝ → ℝ := fun u ↦ (-r * u) / (1 - r) + (r / (1 - r) ^ 2) * Real.log (r + (1 - r) * u)
  let g : ℝ → ℝ := fun u ↦ (wRight * (1 - u)) / (wLeft * u + wRight * (1 - u))
  have hden_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < r + (1 - r) * u := fun u hu ↦ by
    rw [show r + (1 - r) * u = (1 - u) * r + u * 1 by ring]
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · simpa using hr_pos
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu.2) hr_pos.le) (by linarith)
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (g u) u := fun u hu ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hpos : 0 < r + (1 - r) * u := hden_pos u hu
    have hd1 : HasDerivAt (fun t ↦ (-r * t) / (1 - r)) ((-r) / (1 - r)) u := by
      simpa only [mul_one] using ((hasDerivAt_id' u).const_mul (-r)).div_const (1 - r)
    have hd_arg : HasDerivAt (fun t ↦ r + (1 - r) * t) (1 - r) u := by
      simpa only [zero_add, mul_one] using
        (hasDerivAt_const u r).fun_add ((hasDerivAt_id' u).const_mul (1 - r))
    have hd2 : HasDerivAt (fun t ↦ (r / (1 - r) ^ 2) * Real.log (r + (1 - r) * t))
        ((r / (1 - r) ^ 2) * ((1 - r) / (r + (1 - r) * u))) u :=
      (hd_arg.log hpos.ne').const_mul (r / (1 - r) ^ 2)
    have hpos_w : 0 < wLeft * u + wRight * (1 - u) := by
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · simpa using hr
      · exact add_pos_of_pos_of_nonneg (mul_pos hl hu0) (mul_nonneg hr.le (sub_nonneg.mpr hu.2))
    have hg_r : g u = (r * (1 - u)) / (r + (1 - r) * u) := by
      dsimp only [g, r]; field_simp [hl.ne', hpos_w.ne', hpos.ne']; ring
    have hval : (-r) / (1 - r) + (r / (1 - r) ^ 2) * ((1 - r) / (r + (1 - r) * u)) = g u := by
      rw [hg_r]; field_simp [h1r, hpos.ne']; ring
    exact hval ▸ (hd1.fun_add hd2)
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu ↦ by
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · simpa using hr.ne'
      · exact (add_pos_of_pos_of_nonneg (mul_pos hl hu0)
          (mul_nonneg hr.le (sub_nonneg.mpr hu.2))).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hg_cont.intervalIntegrable_of_Icc zero_le_one)]
  dsimp only [F]
  rw [show r + (1 - r) * 1 = 1 by ring, show r + (1 - r) * 0 = r by ring,
    Real.log_one, mul_zero, add_zero, mul_one, mul_zero, zero_div, zero_add]
  change (-r) / (1 - r) - (r / (1 - r) ^ 2) * Real.log r =
    (r ^ 2 - r * (1 + Real.log r)) / (r - 1) ^ 2
  field_simp [h1r, sub_ne_zero.mpr hr_ne1]; ring

/-! ### Convergence of the weighted Bernstein–Durrmeyer operator -/

private lemma continuousOn_integral_rpow_mul_bv {g : ℝ → ℝ}
    (hg : BoundedVariationOn g (Set.Icc (0 : ℝ) 1)) (n : ℕ) :
    ContinuousOn
      (fun y ↦ ∫ θ in (0 : ℝ)..1, g θ * (θ ^ ((n : ℝ) * y) * (1 - θ) ^ ((n : ℝ) * (1 - y))))
      (Set.Icc (0 : ℝ) 1) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_of_boundedVariationOn_Icc hg
  let G : ℝ → ℝ → ℝ := fun y θ ↦ g θ * (θ ^ ((n : ℝ) * y) * (1 - θ) ^ ((n : ℝ) * (1 - y)))
  have hG_int_eq (y : ℝ) : ∫ θ in (0 : ℝ)..1, G y θ = ∫ θ in Set.Ioo (0 : ℝ) 1, G y θ := by
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  change ContinuousOn (fun y ↦ ∫ θ in (0 : ℝ)..1, G y θ) (Set.Icc (0 : ℝ) 1)
  simp_rw [hG_int_eq]; rw [Metric.continuousOn_iff]; intro y hy ε hε
  refine by_contra fun hnot ↦ ?_; push Not at hnot
  choose z hz_mem hz_dist hz_eps using fun k : ℕ ↦ hnot (1 / ((k : ℝ) + 1)) (by positivity)
  have hadd : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    simp_rw [one_div]; exact tendsto_inv_atTop_zero.comp hadd
  have hz_lim : Tendsto z atTop (𝓝 y) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hz_dist k).le) hinv)
  have haesm_g : AEStronglyMeasurable g (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    refine ((measurable_indicator_Icc_of_boundedVariationOn hg).aestronglyMeasurable).congr ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun θ hθ ↦ Set.indicator_of_mem (Set.Ioo_subset_Icc_self hθ) g
  have haesm_G : ∀ w, AEStronglyMeasurable (G w) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    fun w ↦ haesm_g.mul ((by fun_prop : Measurable fun θ : ℝ ↦
      θ ^ ((n : ℝ) * w) * (1 - θ) ^ ((n : ℝ) * (1 - w))).aestronglyMeasurable)
  have hbound : ∀ k, ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), ‖G (z k) θ‖ ≤ M := fun k ↦ by
    rw [ae_restrict_iff' measurableSet_Ioo]; refine Eventually.of_forall fun θ hθ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 : |θ ^ ((n : ℝ) * z k)| ≤ 1 := by
      rw [abs_of_nonneg (Real.rpow_nonneg hθ.1.le _)]
      exact Real.rpow_le_one hθ.1.le hθ.2.le (mul_nonneg (Nat.cast_nonneg n) (hz_mem k).1)
    have h2 : |(1 - θ) ^ ((n : ℝ) * (1 - z k))| ≤ 1 := by
      rw [abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hθ.2.le) _)]
      exact Real.rpow_le_one (sub_nonneg.mpr hθ.2.le) (by linarith [hθ.1])
        (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr (hz_mem k).2))
    calc |g θ| * (|θ ^ ((n : ℝ) * z k)| * |(1 - θ) ^ ((n : ℝ) * (1 - z k))|)
        ≤ M * (1 * 1) := mul_le_mul (hM _ (Set.Ioo_subset_Icc_self hθ))
          (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one) (by positivity) hM0
      _ = M := by ring
  have hae_lim : ∀ᵐ θ ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      Tendsto (fun k ↦ G (z k) θ) atTop (𝓝 (G y θ)) := by
    rw [ae_restrict_iff' measurableSet_Ioo]; refine Eventually.of_forall fun θ hθ ↦ ?_
    have hc1 : Continuous fun w : ℝ ↦ θ ^ ((n : ℝ) * w) := Continuous.rpow continuous_const
      (continuous_const.mul continuous_id) (fun _ ↦ Or.inl hθ.1.ne')
    have hc2 : Continuous fun w : ℝ ↦ (1 - θ) ^ ((n : ℝ) * (1 - w)) :=
      Continuous.rpow continuous_const (continuous_const.mul (continuous_const.sub continuous_id))
        (fun _ ↦ Or.inl (sub_pos.mpr hθ.2).ne')
    exact tendsto_const_nhds.mul ((hc1.continuousAt.tendsto.comp hz_lim).mul
      (hc2.continuousAt.tendsto.comp hz_lim))
  have hlim_int := tendsto_integral_of_dominated_convergence (fun _ ↦ M)
    (fun k ↦ haesm_G (z k)) (integrableOn_const (by simp)) hbound hae_lim
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hlim_int ε hε)
  linarith [hK₀ K₀ le_rfl, hz_eps K₀]

private lemma measurable_indicator_lupasBetaOp {g : ℝ → ℝ}
    (hg : BoundedVariationOn g (Set.Icc (0 : ℝ) 1)) (n : ℕ) :
    Measurable ((Set.Icc (0 : ℝ) 1).indicator (lupasBetaOp n g)) := by
  have hnum_cont := continuousOn_integral_rpow_mul_bv hg n
  have hbv_one : BoundedVariationOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc (0 : ℝ) 1) :=
    (monotoneOn_const).boundedVariationOn (C := 1) fun _ _ ↦ by norm_num
  have hden_cont : ContinuousOn
      (fun y ↦ ProbabilityTheory.beta ((n : ℝ) * y + 1) ((n : ℝ) * (1 - y) + 1))
      (Set.Icc (0 : ℝ) 1) := by
    refine (continuousOn_integral_rpow_mul_bv hbv_one n).congr fun y hy ↦ ?_
    have ha : 0 < (n : ℝ) * y + 1 := by linarith [mul_nonneg (Nat.cast_nonneg n) hy.1]
    have hb : 0 < (n : ℝ) * (1 - y) + 1 :=
      by linarith [mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hy.2)]
    let _ := isProbabilityMeasureBeta ha hb
    have h1 := TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul ha hb
      (fun _ : ℝ ↦ (1 : ℝ))
    simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
      smul_eq_mul, mul_one, add_sub_cancel_right, one_div] at h1
    have h2 : (∫ θ in (0 : ℝ)..1, (1 : ℝ) * (θ ^ ((n : ℝ) * y) * (1 - θ) ^ ((n : ℝ) * (1 - y)))) =
        ∫ θ in Set.Ioo (0 : ℝ) 1, θ ^ ((n : ℝ) * y) * (1 - θ) ^ ((n : ℝ) * (1 - y)) := by
      rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      simp only [one_mul]
    dsimp only; rw [h2]
    have h3 := congrArg (ProbabilityTheory.beta ((n : ℝ) * y + 1) ((n : ℝ) * (1 - y) + 1) * ·) h1
    rw [mul_one, ← mul_assoc, mul_inv_cancel₀ (beta_pos ha hb).ne', one_mul] at h3
    exact h3
  have hcont : ContinuousOn (lupasBetaOp n g) (Set.Icc (0 : ℝ) 1) := by
    have heq : Set.EqOn (lupasBetaOp n g)
        (fun y ↦ (∫ θ in (0 : ℝ)..1,
            g θ * (θ ^ ((n : ℝ) * y) * (1 - θ) ^ ((n : ℝ) * (1 - y)))) /
          ProbabilityTheory.beta ((n : ℝ) * y + 1) ((n : ℝ) * (1 - y) + 1))
        (Set.Icc (0 : ℝ) 1) := fun y _ ↦ by
      dsimp only; rw [lupasBetaOp_apply]; simp_rw [← mul_div_assoc]
      rw [intervalIntegral.integral_div]
    refine (ContinuousOn.div hnum_cont hden_cont fun y hy ↦ ?_).congr heq
    exact (beta_pos (by linarith [mul_nonneg (Nat.cast_nonneg n) hy.1])
      (by linarith [mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hy.2)])).ne'
  classical
  have hpiece : (Set.Icc (0 : ℝ) 1).indicator (lupasBetaOp n g) =
      (Set.Icc (0 : ℝ) 1).piecewise (lupasBetaOp n g) (fun _ ↦ (0 : ℝ)) := by
    ext y; by_cases hy : y ∈ Set.Icc (0 : ℝ) 1 <;> simp [Set.indicator, Set.piecewise, hy]
  rw [hpiece]; exact hcont.measurable_piecewise continuousOn_const measurableSet_Icc

private lemma integrable_of_boundedVariationOn_betaMeasure {g : ℝ → ℝ}
    (hg : BoundedVariationOn g (Set.Icc (0 : ℝ) 1)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable g (betaMeasure a b) := by
  let _ : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  obtain ⟨M, hM0, hM⟩ := exists_bound_of_boundedVariationOn_Icc hg
  have hind : Integrable ((Set.Icc (0 : ℝ) 1).indicator g) (betaMeasure a b) := by
    refine Integrable.of_bound
      (measurable_indicator_Icc_of_boundedVariationOn hg).aestronglyMeasurable M
      (Eventually.of_forall fun θ ↦ ?_)
    rw [Real.norm_eq_abs]; by_cases hθ : θ ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hθ]; exact hM θ hθ
    · rw [Set.indicator_of_notMem hθ, abs_zero]; exact hM0
  refine hind.congr ?_
  filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure a b] with θ hθ
  exact Set.indicator_of_mem hθ g

/-- Pointwise convergence of the weighted Bernstein–Durrmeyer operator `M_{n,w}(f)(x)` for
functions `f` and nonnegative weights `w` of bounded variation on `[0, 1]` at every `x ∈ (0, 1)`
where `w(x-) ≠ 0` or `w(x+) ≠ 0`. -/
theorem weightedBernsteinDurrmeyerOp_tendsto {w f : ℝ → ℝ}
    (hw_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w t)
    (hw_bv : BoundedVariationOn w (Set.Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hlim : Function.leftLim w x ≠ 0 ∨ Function.rightLim w x ≠ 0)
    (hf_bv : BoundedVariationOn f (Set.Icc (0 : ℝ) 1)) :
    Tendsto (fun n : ℕ ↦ weightedBernsteinDurrmeyerOp n w f x) atTop
      (𝓝 ((1 - weightedLimitNu (Function.leftLim w x) (Function.rightLim w x)) *
          Function.leftLim f x +
        weightedLimitNu (Function.leftLim w x) (Function.rightLim w x) *
          Function.rightLim f x)) := by
  let v : ℝ≥0 := ⟨x * (1 - x), by nlinarith [hx.1, hx.2]⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (mul_pos hx.1 (sub_pos.mpr hx.2)).ne'
  let Ψ : ℝ → ℝ := cdf (gaussianReal 0 v)
  let pI : unitInterval := ⟨x, hx.1.le, hx.2.le⟩
  let wL : ℝ := Function.leftLim w x
  let wR : ℝ := Function.rightLim w x
  let fL : ℝ := Function.leftLim f x
  let fR : ℝ := Function.rightLim f x
  have hwL_nonneg : 0 ≤ wL := ge_of_tendsto (tendsto_leftLim_of_boundedVariationOn_Icc hw_bv hx)
    (mem_of_superset (Ioo_mem_nhdsLT hx.1) fun t ht ↦ hw_nonneg t ⟨ht.1.le, (ht.2.trans hx.2).le⟩)
  have hwR_nonneg : 0 ≤ wR := ge_of_tendsto (tendsto_rightLim_of_boundedVariationOn_Icc hw_bv hx)
    (mem_of_superset (Ioo_mem_nhdsGT hx.2) fun t ht ↦ hw_nonneg t ⟨(hx.1.trans ht.1).le, ht.2.le⟩)
  have hfw_bv : BoundedVariationOn (fun t ↦ f t * w t) (Set.Icc (0 : ℝ) 1) := hf_bv.mul hw_bv
  have hfwL : Function.leftLim (fun t ↦ f t * w t) x = fL * wL :=
    tendsto_nhds_unique (tendsto_leftLim_of_boundedVariationOn_Icc hfw_bv hx)
      ((tendsto_leftLim_of_boundedVariationOn_Icc hf_bv hx).mul
        (tendsto_leftLim_of_boundedVariationOn_Icc hw_bv hx))
  have hfwR : Function.rightLim (fun t ↦ f t * w t) x = fR * wR :=
    tendsto_nhds_unique (tendsto_rightLim_of_boundedVariationOn_Icc hfw_bv hx)
      ((tendsto_rightLim_of_boundedVariationOn_Icc hf_bv hx).mul
        (tendsto_rightLim_of_boundedVariationOn_Icc hw_bv hx))
  let tₙ : ℕ → ℝ → ℝ := fun n α ↦ lupasBetaOp n (fun t ↦ f t * w t) (x + α / √(n : ℝ))
  let bₙ : ℕ → ℝ → ℝ := fun n α ↦ lupasBetaOp n w (x + α / √(n : ℝ))
  let cₙ : ℕ → ℝ → ℝ := fun n α ↦
    ((Set.Icc (0 : ℝ) 1).indicator (lupasBetaOp n (fun t ↦ f t * w t)) (x + α / √(n : ℝ))) /
      ((Set.Icc (0 : ℝ) 1).indicator (lupasBetaOp n w) (x + α / √(n : ℝ)))
  let num : ℝ → ℝ := fun α ↦ Ψ (-α) * (fL * wL) + (1 - Ψ (-α)) * (fR * wR)
  let den : ℝ → ℝ := fun α ↦ Ψ (-α) * wL + (1 - Ψ (-α)) * wR
  let cStar : ℝ → ℝ := fun α ↦ num α / den α
  have hden_pos (α : ℝ) : 0 < den α := by
    have h1 := TauCeti.Probability.cdf_gaussianReal_pos 0 hv (-α)
    have h2 := TauCeti.Probability.cdf_gaussianReal_lt_one 0 hv (-α)
    rcases hlim with hl | hr
    · exact add_pos_of_pos_of_nonneg (mul_pos h1 (lt_of_le_of_ne hwL_nonneg (Ne.symm hl)))
        (mul_nonneg (sub_nonneg.mpr h2.le) hwR_nonneg)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h1.le hwL_nonneg)
        (mul_pos (sub_pos.mpr h2) (lt_of_le_of_ne hwR_nonneg (Ne.symm hr)))
  have _ : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  have hΨ_cont : Continuous Ψ := Measure.continuous_cdf_of_noAtoms (gaussianReal 0 v)
  have hΨneg_cont : Continuous fun α : ℝ ↦ Ψ (-α) := hΨ_cont.comp continuous_neg
  have hnum_cont : Continuous num := by fun_prop
  have hden_cont : Continuous den := by fun_prop
  have hcStar_cont : Continuous cStar := hnum_cont.div hden_cont fun α ↦ (hden_pos α).ne'
  have hcₙ_meas (n : ℕ) : Measurable (cₙ n) :=
    ((measurable_indicator_lupasBetaOp hfw_bv n).comp (by fun_prop)).div
      ((measurable_indicator_lupasBetaOp hw_bv n).comp (by fun_prop))
  obtain ⟨M, hM0, hM⟩ := exists_bound_of_boundedVariationOn_Icc hf_bv
  have hcₙ_bdd : ∃ C : ℝ, ∀ n α, |cₙ n α| ≤ C := ⟨M, fun n α ↦ by
    dsimp [cₙ]; by_cases hy : x + α / √(n : ℝ) ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
      let y : ℝ := x + α / √(n : ℝ)
      have ha : 0 < (n : ℝ) * y + 1 := by linarith [mul_nonneg (Nat.cast_nonneg n) hy.1]
      have hb : 0 < (n : ℝ) * (1 - y) + 1 :=
        by linarith [mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hy.2)]
      let μ := betaMeasure ((n : ℝ) * y + 1) ((n : ℝ) * (1 - y) + 1)
      have h_b_nonneg : 0 ≤ lupasBetaOp n w y := by
        rw [lupasBetaOp_eq_integral_betaMeasure w hy]; refine integral_nonneg_of_ae ?_
        filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure _ _] with θ hθ
        exact hw_nonneg θ hθ
      have h_t_le : |lupasBetaOp n (fun t ↦ f t * w t) y| ≤ M * lupasBetaOp n w y := by
        rw [lupasBetaOp_eq_integral_betaMeasure _ hy, lupasBetaOp_eq_integral_betaMeasure w hy,
          ← integral_const_mul, ← Real.norm_eq_abs]
        have hint_fw := integrable_of_boundedVariationOn_betaMeasure hfw_bv ha hb
        have hint_w := integrable_of_boundedVariationOn_betaMeasure hw_bv ha hb
        calc ‖∫ θ, f θ * w θ ∂μ‖
            ≤ ∫ θ, ‖f θ * w θ‖ ∂μ := norm_integral_le_integral_norm _
          _ ≤ ∫ θ, M * w θ ∂μ := by
              refine integral_mono_ae hint_fw.norm (hint_w.const_mul M) ?_
              filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure _ _] with θ hθ
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg θ hθ)]
              exact mul_le_mul_of_nonneg_right (hM θ hθ) (hw_nonneg θ hθ)
      rw [abs_div, abs_of_nonneg h_b_nonneg]
      rcases eq_or_lt_of_le h_b_nonneg with hb0 | hb_pos
      · rw [← hb0, div_zero]; exact hM0
      · exact (div_le_iff₀ hb_pos).mpr h_t_le
    · simp only [Set.indicator_of_notMem hy, zero_div, abs_zero]; exact hM0⟩
  have hcₙ_unif (a b : ℝ) (_ : a ≤ b) : TendstoUniformlyOn cₙ cStar atTop (Set.Icc a b) := by
    refine ((tendstoUniformlyOn_and_continuousOn_iff_seq isCompact_Icc cStar cₙ).mpr ?_).1
    intro αs a₀ hα_mem hα_lim
    have ht_unif := lupasBetaOp_tendstoUniformlyOn hfw_bv hx (K := Set.Icc a b) isCompact_Icc
    simp only [hfwL, hfwR] at ht_unif
    have ht_seq := (tendstoUniformlyOn_and_continuousOn_iff_seq isCompact_Icc num tₙ).mp
      ⟨ht_unif, hnum_cont.continuousOn⟩ αs a₀ hα_mem hα_lim
    have hb_seq := (tendstoUniformlyOn_and_continuousOn_iff_seq isCompact_Icc den bₙ).mp
      ⟨lupasBetaOp_tendstoUniformlyOn hw_bv hx isCompact_Icc, hden_cont.continuousOn⟩
      αs a₀ hα_mem hα_lim
    have hsqrt : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hlim_x : Tendsto (fun n : ℕ ↦ x + αs n / √(n : ℝ)) atTop (𝓝 x) := by
      simpa only [add_zero] using tendsto_const_nhds.add (hα_lim.div_atTop hsqrt)
    have hev_mem : ∀ᶠ n in atTop, x + αs n / √(n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      (hlim_x.eventually (isOpen_Ioo.mem_nhds hx)).mono fun _ h ↦ Set.Ioo_subset_Icc_self h
    refine (ht_seq.div hb_seq (hden_pos a₀).ne').congr' ?_
    filter_upwards [hev_mem] with n hn
    dsimp [cₙ, tₙ, bₙ]; rw [Set.indicator_of_mem hn, Set.indicator_of_mem hn]
  have hD_closed : IsClosed {α : ℝ | ¬ ContinuousAt cStar α} := by
    have hD : {α : ℝ | ¬ ContinuousAt cStar α} = ∅ :=
      Set.eq_empty_of_forall_notMem fun α h ↦ h hcStar_cont.continuousAt
    rw [hD]; exact isClosed_empty
  have hD_null : (gaussianReal 0 v) {α | ContinuousAt cStar α} = 1 := by
    have hD : {α : ℝ | ContinuousAt cStar α} = Set.univ :=
      Set.eq_univ_of_forall fun α ↦ hcStar_cont.continuousAt
    rw [hD, measure_univ]
  have hX := binomial_tendstoInDistribution_normal hx (Ω := fun _ ↦ ℕ)
    (P := fun n ↦ binomial n pI) (C := fun _ ↦ id) (fun _ ↦ HasLaw.id)
    (Ω' := ℝ) (P' := gaussianReal 0 v) (Z := id) HasLaw.id
  have htend := tendsto_integral_comp_of_tendstoInDistribution hX hcₙ_meas hcₙ_bdd hcₙ_unif
    hcStar_cont.measurable hD_closed hD_null
  have hev_op : ∀ᶠ n in atTop,
      weightedBernsteinDurrmeyerOp n w f x =
        ∫ k : ℕ, cₙ n (√(n : ℝ) * ((k : ℝ) / n - x)) ∂(binomial n pI) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hs_pos : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
    rw [weightedBernsteinDurrmeyerOp_eq_sum_lupasBetaOp hn w f x, integral_binomial,
      ← Nat.range_succ_eq_Iic]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hmem : (k : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg k) hn_pos.le, (div_le_one hn_pos).mpr (Nat.cast_le.mpr hkn)⟩
    have harg : x + (√(n : ℝ) * ((k : ℝ) / n - x)) / √(n : ℝ) = (k : ℝ) / n := by
      field_simp [hs_pos.ne']; ring
    rw [smul_eq_mul]; dsimp [cₙ, pI]
    rw [harg, Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]; simp [bernsteinPolynomial,
      mul_assoc]
  have hlim_int : ∫ α, cStar α ∂(gaussianReal 0 v) =
      (1 - weightedLimitNu wL wR) * fL + weightedLimitNu wL wR * fR := by
    let φ : ℝ → ℝ := fun u ↦ (u * (fL * wL) + (1 - u) * (fR * wR)) / (wL * u + wR * (1 - u))
    have hcStar_eq : ∀ α, cStar α = φ (Ψ (-α)) := fun α ↦ by
      dsimp [cStar, num, den, φ]; rw [mul_comm wL, mul_comm wR]
    simp_rw [hcStar_eq]
    have hmap : (gaussianReal 0 v).map (fun α ↦ Ψ (-α)) = volume.restrict (Set.Icc (0 : ℝ) 1) := by
      have hneg : (gaussianReal 0 v).map (fun α ↦ -α) = gaussianReal 0 v :=
        IsGaussian.map_neg_eq_self (gaussianReal 0 v) (by simp [integral_id_gaussianReal])
      rw [show (fun α ↦ Ψ (-α)) = Ψ ∘ (fun α ↦ -α) from rfl,
        ← Measure.map_map hΨ_cont.measurable measurable_neg, hneg]
      exact Measure.cdf_map_eq_volume_restrict (gaussianReal 0 v)
    change ∫ α, φ ((fun α ↦ Ψ (-α)) α) ∂(gaussianReal 0 v) = _
    rw [← integral_map hΨneg_cont.measurable.aemeasurable
      (by fun_prop : Measurable φ).aestronglyMeasurable, hmap,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    let g₂ : ℝ → ℝ := fun u ↦ (wR * (1 - u)) / (wL * u + wR * (1 - u))
    have hg₂_int : IntervalIntegrable g₂ volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine Integrable.of_bound (by fun_prop : Measurable g₂).aestronglyMeasurable 1 ?_
      rw [ae_restrict_iff' measurableSet_Ioc]; refine Eventually.of_forall fun u hu ↦ ?_
      have h0 : 0 ≤ wL * u := mul_nonneg hwL_nonneg hu.1.le
      have h1 : 0 ≤ wR * (1 - u) := mul_nonneg hwR_nonneg (sub_nonneg.mpr hu.2)
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h1 (add_nonneg h0 h1))]
      exact div_le_one_of_le₀ (le_add_of_nonneg_left h0) (add_nonneg h0 h1)
    have hae1 : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ (1 : ℝ) := ae_iff.mpr (by simp)
    have hcongr : ∫ u in (0 : ℝ)..1, φ u = ∫ u in (0 : ℝ)..1, ((1 - g₂ u) * fL + g₂ u * fR) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae1] with u hu1 hu_mem
      rw [Set.uIoc_of_le zero_le_one] at hu_mem
      have hu_oo : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu_mem.1, lt_of_le_of_ne hu_mem.2 hu1⟩
      have hden_pos_u : 0 < wL * u + wR * (1 - u) := by
        rcases hlim with hl | hr
        · exact add_pos_of_pos_of_nonneg
            (mul_pos (lt_of_le_of_ne hwL_nonneg (Ne.symm hl)) hu_oo.1)
            (mul_nonneg hwR_nonneg (sub_nonneg.mpr hu_oo.2.le))
        · exact add_pos_of_nonneg_of_pos (mul_nonneg hwL_nonneg hu_oo.1.le)
            (mul_pos (lt_of_le_of_ne hwR_nonneg (Ne.symm hr)) (sub_pos.mpr hu_oo.2))
      have h1sub : 1 - g₂ u = (wL * u) / (wL * u + wR * (1 - u)) := by
        dsimp only [g₂]; rw [one_sub_div hden_pos_u.ne']; ring
      rw [h1sub]; dsimp only [φ, g₂]; ring
    rw [hcongr, intervalIntegral.integral_add
      ((intervalIntegrable_const.sub hg₂_int).mul_const fL) (hg₂_int.mul_const fR),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub intervalIntegrable_const hg₂_int,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, ← weightedLimitNu_apply]
  rw [← hlim_int]; exact htend.congr' (hev_op.mono fun _ h ↦ h.symm)

/-! ### Corollaries and concrete witness -/

/-- Closed-form logarithmic evaluation of the limit of `M_{n,w}(f)(x)` when `0 < w(x-)`,
`0 < w(x+)`, and `w(x-) ≠ w(x+)`. -/
theorem weightedBernsteinDurrmeyerOp_tendsto_log_formula {w f : ℝ → ℝ}
    (hw_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w t)
    (hw_bv : BoundedVariationOn w (Set.Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hl : 0 < Function.leftLim w x) (hr : 0 < Function.rightLim w x)
    (hne : Function.leftLim w x ≠ Function.rightLim w x)
    (hf_bv : BoundedVariationOn f (Set.Icc (0 : ℝ) 1)) :
    Tendsto (fun n : ℕ ↦ weightedBernsteinDurrmeyerOp n w f x) atTop
      (𝓝 ((1 -
          ((Function.rightLim w x / Function.leftLim w x) ^ 2 -
              (Function.rightLim w x / Function.leftLim w x) *
                (1 + Real.log (Function.rightLim w x / Function.leftLim w x))) /
            (Function.rightLim w x / Function.leftLim w x - 1) ^ 2) *
          Function.leftLim f x +
        ((Function.rightLim w x / Function.leftLim w x) ^ 2 -
            (Function.rightLim w x / Function.leftLim w x) *
              (1 + Real.log (Function.rightLim w x / Function.leftLim w x))) /
          (Function.rightLim w x / Function.leftLim w x - 1) ^ 2 *
          Function.rightLim f x)) := by
  have h := weightedBernsteinDurrmeyerOp_tendsto hw_nonneg hw_bv hx (Or.inl hl.ne') hf_bv
  rwa [weightedLimitNu_eq_log_formula hl hr hne] at h

/-- When the left and right limits of `w` at `x` agree and are nonzero, the weighted
Bernstein–Durrmeyer operator converges to `(1 / 2) * f(x-) + (1 / 2) * f(x+)`. -/
theorem weightedBernsteinDurrmeyerOp_tendsto_of_leftLim_eq_rightLim {w f : ℝ → ℝ}
    (hw_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w t)
    (hw_bv : BoundedVariationOn w (Set.Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (heq : Function.leftLim w x = Function.rightLim w x)
    (hne : Function.leftLim w x ≠ 0)
    (hf_bv : BoundedVariationOn f (Set.Icc (0 : ℝ) 1)) :
    Tendsto (fun n : ℕ ↦ weightedBernsteinDurrmeyerOp n w f x) atTop
      (𝓝 ((1 / 2 : ℝ) * Function.leftLim f x + (1 / 2 : ℝ) * Function.rightLim f x)) := by
  have h := weightedBernsteinDurrmeyerOp_tendsto hw_nonneg hw_bv hx (Or.inl hne) hf_bv
  rwa [weightedLimitNu_eq_half_of_eq heq hne, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h

/-- When `w` is continuous and nonzero at `x`, the weighted Bernstein–Durrmeyer operator converges
to `(1 / 2) * f(x-) + (1 / 2) * f(x+)`. -/
theorem weightedBernsteinDurrmeyerOp_tendsto_of_continuousAt {w f : ℝ → ℝ}
    (hw_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w t)
    (hw_bv : BoundedVariationOn w (Set.Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hcont : ContinuousAt w x) (hwx : w x ≠ 0)
    (hf_bv : BoundedVariationOn f (Set.Icc (0 : ℝ) 1)) :
    Tendsto (fun n : ℕ ↦ weightedBernsteinDurrmeyerOp n w f x) atTop
      (𝓝 ((1 / 2 : ℝ) * Function.leftLim f x + (1 / 2 : ℝ) * Function.rightLim f x)) := by
  have hl : Function.leftLim w x = w x :=
    tendsto_nhds_unique (tendsto_leftLim_of_boundedVariationOn_Icc hw_bv hx)
      (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  have hr : Function.rightLim w x = w x :=
    tendsto_nhds_unique (tendsto_rightLim_of_boundedVariationOn_Icc hw_bv hx)
      (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  exact weightedBernsteinDurrmeyerOp_tendsto_of_leftLim_eq_rightLim hw_nonneg hw_bv hx
    (hl.trans hr.symm) (hl ▸ hwx) hf_bv

/-- Guo's pointwise convergence theorem for the unweighted Bernstein–Durrmeyer operator on
functions of bounded variation on `[0, 1]`. -/
theorem bernsteinDurrmeyerOp_tendsto_bv {f : ℝ → ℝ}
    (hf_bv : BoundedVariationOn f (Set.Icc (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ Polynomial.bernsteinDurrmeyer n f x) atTop
      (𝓝 ((1 / 2 : ℝ) * Function.leftLim f x + (1 / 2 : ℝ) * Function.rightLim f x)) := by
  have hw_bv : BoundedVariationOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc (0 : ℝ) 1) :=
    (monotoneOn_const).boundedVariationOn (C := 1) fun _ _ ↦ by norm_num
  have h := weightedBernsteinDurrmeyerOp_tendsto_of_continuousAt
    (fun _ _ ↦ zero_le_one) hw_bv hx continuousAt_const one_ne_zero hf_bv
  have hint := intervalIntegrable_of_boundedVariationOn_Icc hf_bv
  refine h.congr fun n ↦ weightedBernsteinDurrmeyerOp_one_eq hint x

private lemma leftLim_eq_of_lt {g : ℝ → ℝ} (hg : BoundedVariationOn g (Set.Icc (0 : ℝ) 1))
    {x a : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (h : ∀ t < x, g t = a) : Function.leftLim g x = a :=
  tendsto_nhds_unique (tendsto_leftLim_of_boundedVariationOn_Icc hg hx)
    (tendsto_const_nhds.congr' <| Eventually.mono self_mem_nhdsWithin fun t ht ↦ (h t ht).symm)

private lemma rightLim_eq_of_gt {g : ℝ → ℝ} (hg : BoundedVariationOn g (Set.Icc (0 : ℝ) 1))
    {x b : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (h : ∀ t > x, g t = b) : Function.rightLim g x = b :=
  tendsto_nhds_unique (tendsto_rightLim_of_boundedVariationOn_Icc hg hx)
    (tendsto_const_nhds.congr' <| Eventually.mono self_mem_nhdsWithin fun t ht ↦ (h t ht).symm)

/-- Concrete non-vacuity witness on a step weight `w(t) = 1` (`t < 1/2`), `2` (`t ≥ 1/2`) and
step function `f(t) = 3` (`t < 1/2`), `7` (`t ≥ 1/2`) at `x = 1/2`, verifying all hypotheses of
the main convergence theorem and evaluating the limit to `11 - 8 * log 2`. -/
theorem stepWeight_weightedBernsteinDurrmeyerOp_tendsto_witness :
    Tendsto (fun n : ℕ ↦ weightedBernsteinDurrmeyerOp n
        (fun t ↦ if t < 1 / 2 then 1 else 2)
        (fun t ↦ if t < 1 / 2 then 3 else 7) (1 / 2))
      atTop (𝓝 (11 - 8 * Real.log 2)) := by
  let w : ℝ → ℝ := fun t ↦ if t < 1 / 2 then 1 else 2
  let f : ℝ → ℝ := fun t ↦ if t < 1 / 2 then 3 else 7
  have hw_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w t :=
    fun t _ ↦ by dsimp [w]; split_ifs <;> norm_num
  have hw_bv : BoundedVariationOn w (Set.Icc (0 : ℝ) 1) :=
    MonotoneOn.boundedVariationOn (fun s _ t _ hst ↦ by dsimp [w]; split_ifs <;> linarith)
      (C := 2) fun t _ ↦ by dsimp [w]; split_ifs <;> norm_num
  have hf_bv : BoundedVariationOn f (Set.Icc (0 : ℝ) 1) :=
    MonotoneOn.boundedVariationOn (fun s _ t _ hst ↦ by dsimp [f]; split_ifs <;> linarith)
      (C := 7) fun t _ ↦ by dsimp [f]; split_ifs <;> norm_num
  have hx : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hwL : Function.leftLim w (1 / 2) = 1 :=
    leftLim_eq_of_lt hw_bv hx fun t (ht : t < 1 / 2) ↦ ite_eq_left_iff.mpr fun hnot ↦ absurd ht hnot
  have hwR : Function.rightLim w (1 / 2) = 2 := rightLim_eq_of_gt hw_bv hx
    fun t (ht : (1 / 2 : ℝ) < t) ↦ ite_eq_right_iff.mpr fun hnot ↦ absurd hnot ht.not_gt
  have hfL : Function.leftLim f (1 / 2) = 3 :=
    leftLim_eq_of_lt hf_bv hx fun t (ht : t < 1 / 2) ↦ ite_eq_left_iff.mpr fun hnot ↦ absurd ht hnot
  have hfR : Function.rightLim f (1 / 2) = 7 := rightLim_eq_of_gt hf_bv hx
    fun t (ht : (1 / 2 : ℝ) < t) ↦ ite_eq_right_iff.mpr fun hnot ↦ absurd hnot ht.not_gt
  have hmain := weightedBernsteinDurrmeyerOp_tendsto_log_formula hw_nonneg hw_bv hx
    (by rw [hwL]; exact zero_lt_one) (by rw [hwR]; exact zero_lt_two) (by rw [hwL, hwR]; norm_num)
    hf_bv
  rw [hwL, hwR, hfL, hfR] at hmain; convert hmain using 2; ring_nf

end Papers.arxiv_2303_11061
