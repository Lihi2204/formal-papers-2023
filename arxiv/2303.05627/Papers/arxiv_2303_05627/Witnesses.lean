module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheikh Tidiane Seck, Salha Mamane, "Strong
   uniform convergence rates of the linear wavelet estimator of a multivariate copula density",
   arXiv:2303.05627, https://arxiv.org/abs/2303.05627. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05627.Hypotheses

import PaperLib.Probability.Copula.Multivariate.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Concrete Wavelet and Copula-Density Witnesses

This module constructs canonical non-degenerate witnesses verifying the wavelet, Besov regularity,
and copula density hypotheses: the centered cubic B-spline father wavelet `cubicBSpline` (`N_4`
satisfying `WaveletH1`, `WaveletH3`, `Condition1N` up to order `3`, `HasPolyReproduction` up to
degree `1`, and constant second moment `2 / 3`), the non-independent bivariate polynomial copula
`quadCopula` with density `quadCopulaDensity` in `B^{N + α}_{∞,∞}((0, 1)²)`, and the independence
copula density `1`.

All declarations are constructed in Lean 4 under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Papers.arxiv_2303_05627

/-! ### 5. Concrete Wavelet and Copula-Density Witnesses -/

private lemma hasDerivAt_posPartPow (k : ℕ) (hk : 2 ≤ k) (x : ℝ) :
    HasDerivAt (fun t ↦ (max t 0) ^ k) ((k : ℝ) * (max x 0) ^ (k - 1)) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · refine ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (by
      filter_upwards [isOpen_Iio.mem_nhds hx] with z hz
      simp [hz.le, zero_pow (by omega : k ≠ 0)])).congr_deriv
      (by simp [hx.le, zero_pow (by omega : k - 1 ≠ 0)])
  · rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
    filter_upwards [Metric.ball_mem_nhds 0 (lt_min hc zero_lt_one)] with h hh
    have hlt : |h| ≤ min c 1 := by simpa [Real.dist_eq] using (Metric.mem_ball.mp hh).le
    have hnm : ‖max h 0‖ ≤ |h| := by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self h) (abs_nonneg h)
    have hpow : |h| ^ k ≤ c * |h| := by
      rw [show k = (k - 2) + 2 by omega, pow_add, sq]
      exact (mul_le_mul (pow_le_one₀ (abs_nonneg _) (hlt.trans (min_le_right _ _)))
        (mul_le_mul_of_nonneg_right (hlt.trans (min_le_left _ _)) (abs_nonneg _))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one).trans_eq (one_mul _)
    simpa [norm_pow, zero_pow (by omega : k - 1 ≠ 0), zero_pow (by omega : k ≠ 0)] using
      (pow_le_pow_left₀ (norm_nonneg _) hnm k).trans hpow
  · refine (((hasDerivAt_id x).pow k).congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with z hz; simp [hz.le])).congr_deriv
      (by simp [hx.le])

private lemma abs_max_zero_sub_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · simp [ha, hb]
  · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb,
      abs_of_nonpos (by linarith)]; linarith
  · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha,
      abs_of_nonneg (by linarith)]; linarith
  · rw [max_eq_left ha, max_eq_left hb]

/-- Centered cubic B-spline father wavelet `N_4` supported on `[0, 4]`. -/
def cubicBSpline (x : ℝ) : ℝ :=
  (1 / 6 : ℝ) * ((max x 0) ^ 3 - 4 * (max (x - 1) 0) ^ 3 +
    6 * (max (x - 2) 0) ^ 3 - 4 * (max (x - 3) 0) ^ 3 + (max (x - 4) 0) ^ 3)
/-- Definitional unfolding of `cubicBSpline`. -/
theorem cubicBSpline_def : cubicBSpline = fun x ↦ (1 / 6 : ℝ) * ((max x 0) ^ 3 -
    4 * (max (x - 1) 0) ^ 3 + 6 * (max (x - 2) 0) ^ 3 - 4 * (max (x - 3) 0) ^ 3 +
      (max (x - 4) 0) ^ 3) := (rfl)
/-- Pointwise evaluation of `cubicBSpline`. -/
@[simp] theorem cubicBSpline_apply (x : ℝ) : cubicBSpline x = (1 / 6 : ℝ) * ((max x 0) ^ 3 -
    4 * (max (x - 1) 0) ^ 3 + 6 * (max (x - 2) 0) ^ 3 - 4 * (max (x - 3) 0) ^ 3 +
      (max (x - 4) 0) ^ 3) := (rfl)
/-- `cubicBSpline x = 0` for `x ≤ 0`. -/
theorem cubicBSpline_eq_zero_of_le_zero {x : ℝ} (hx : x ≤ 0) : cubicBSpline x = 0 := by
  rw [cubicBSpline_apply, max_eq_right hx, max_eq_right (by linarith), max_eq_right (by linarith),
    max_eq_right (by linarith), max_eq_right (by linarith)]; ring
/-- `cubicBSpline x = 0` for `4 ≤ x`. -/
theorem cubicBSpline_eq_zero_of_ge_four {x : ℝ} (hx : 4 ≤ x) : cubicBSpline x = 0 := by
  rw [cubicBSpline_apply, max_eq_left (by linarith), max_eq_left (by linarith),
    max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]; ring
/-- `cubicBSpline` vanishes outside `[0, 4]`. -/
theorem cubicBSpline_eq_zero_of_notMem_Icc {x : ℝ} (hx : x ∉ Set.Icc (0 : ℝ) 4) :
    cubicBSpline x = 0 :=
  if h0 : x ≤ 0 then cubicBSpline_eq_zero_of_le_zero h0
  else cubicBSpline_eq_zero_of_ge_four (not_lt.mp fun h : x < 4 ↦ hx ⟨(not_le.mp h0).le, h.le⟩)
/-- Piecewise formula for `cubicBSpline` on `[0, 1]`. -/
theorem cubicBSpline_Icc01 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    cubicBSpline x = (1 / 6 : ℝ) * x ^ 3 := by
  rw [cubicBSpline_apply, max_eq_left hx0, max_eq_right (by linarith), max_eq_right (by linarith),
    max_eq_right (by linarith), max_eq_right (by linarith)]; ring
/-- Piecewise formula for `cubicBSpline` on `[1, 2]`. -/
theorem cubicBSpline_Icc12 {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 2) :
    cubicBSpline x = (1 / 6 : ℝ) * (-3 * x ^ 3 + 12 * x ^ 2 - 12 * x + 4) := by
  rw [cubicBSpline_apply, max_eq_left (by linarith), max_eq_left (by linarith),
    max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]; ring
/-- Piecewise formula for `cubicBSpline` on `[2, 3]`. -/
theorem cubicBSpline_Icc23 {x : ℝ} (hx2 : 2 ≤ x) (hx3 : x ≤ 3) :
    cubicBSpline x = (1 / 6 : ℝ) * (3 * x ^ 3 - 24 * x ^ 2 + 60 * x - 44) := by
  rw [cubicBSpline_apply, max_eq_left (by linarith), max_eq_left (by linarith),
    max_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]; ring
/-- Piecewise formula for `cubicBSpline` on `[3, 4]`. -/
theorem cubicBSpline_Icc34 {x : ℝ} (hx3 : 3 ≤ x) (hx4 : x ≤ 4) :
    cubicBSpline x = (1 / 6 : ℝ) * (4 - x) ^ 3 := by
  rw [cubicBSpline_apply, max_eq_left (by linarith), max_eq_left (by linarith),
    max_eq_left (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]; ring
/-- Nonnegativity of `cubicBSpline` everywhere on `ℝ`. -/
theorem cubicBSpline_nonneg (x : ℝ) : 0 ≤ cubicBSpline x := by
  rcases le_or_gt x 0 with h0 | h0; · rw [cubicBSpline_eq_zero_of_le_zero h0]
  rcases le_or_gt x 1 with h1 | h1; · rw [cubicBSpline_Icc01 h0.le h1]; positivity
  rcases le_or_gt x 2 with h2 | h2
  · rw [cubicBSpline_Icc12 h1.le h2]; nlinarith [sq_nonneg (x - 1)]
  rcases le_or_gt x 3 with h3 | h3
  · rw [cubicBSpline_Icc23 h2.le h3]; nlinarith [sq_nonneg (3 - x)]
  rcases le_or_gt x 4 with h4 | h4
  · rw [cubicBSpline_Icc34 h3.le h4]; nlinarith [pow_nonneg (by linarith : 0 ≤ 4 - x) 3]
  · rw [cubicBSpline_eq_zero_of_ge_four h4.le]
private def cubicBSplineD1 (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((max x 0) ^ 2 - 4 * (max (x - 1) 0) ^ 2 + 6 * (max (x - 2) 0) ^ 2 -
    4 * (max (x - 3) 0) ^ 2 + (max (x - 4) 0) ^ 2)
private def cubicBSplineD2 (x : ℝ) : ℝ :=
  max x 0 - 4 * max (x - 1) 0 + 6 * max (x - 2) 0 - 4 * max (x - 3) 0 + max (x - 4) 0
private lemma hasDerivAt_shift_pow (k : ℕ) (hk : 2 ≤ k) (a x : ℝ) :
    HasDerivAt (fun t ↦ (max (t - a) 0) ^ k) ((k : ℝ) * (max (x - a) 0) ^ (k - 1)) x := by
  simpa only [Function.comp_def, id_eq, mul_one] using
    (hasDerivAt_posPartPow k hk (x - a)).comp x ((hasDerivAt_id x).sub_const a)
private lemma hasDerivAt_cubicBSpline (x : ℝ) : HasDerivAt cubicBSpline (cubicBSplineD1 x) x := by
  have h0 := hasDerivAt_posPartPow 3 (by omega) x; have hc := hasDerivAt_shift_pow 3 (by omega)
  refine ((((((h0.sub ((hc 1 x).const_mul 4)).add ((hc 2 x).const_mul 6)).sub
    ((hc 3 x).const_mul 4)).add (hc 4 x)).const_mul (1 / 6 : ℝ)).congr_deriv ?_)
  dsimp [cubicBSplineD1]; norm_num; ring

private lemma hasDerivAt_cubicBSplineD1 (x : ℝ) :
    HasDerivAt cubicBSplineD1 (cubicBSplineD2 x) x := by
  have h0 := hasDerivAt_posPartPow 2 (le_refl 2) x; have hc := hasDerivAt_shift_pow 2 (le_refl 2)
  refine ((((((h0.sub ((hc 1 x).const_mul 4)).add ((hc 2 x).const_mul 6)).sub
    ((hc 3 x).const_mul 4)).add (hc 4 x)).const_mul (1 / 2 : ℝ)).congr_deriv ?_)
  dsimp [cubicBSplineD2]; simp only [pow_one]; ring

/-- `cubicBSpline` satisfies `WaveletH1 cubicBSpline 4`. -/
theorem cubicBSpline_h1 : WaveletH1 cubicBSpline 4 := by
  have hd : Differentiable ℝ cubicBSpline := fun x ↦ (hasDerivAt_cubicBSpline x).differentiableAt
  have hsupp : ∀ x ∉ Set.Icc (0 : ℝ) (4 : ℕ), cubicBSpline x = 0 := by
    simpa using fun x hx ↦ cubicBSpline_eq_zero_of_notMem_Icc hx
  have hd_cont : Continuous (deriv cubicBSpline) := by
    rw [show deriv cubicBSpline = cubicBSplineD1 from
      funext fun x ↦ (hasDerivAt_cubicBSpline x).deriv]
    exact continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_cubicBSplineD1 x).continuousAt
  obtain ⟨M₀, hM₀⟩ := bounded_of_continuous_of_support hd.continuous fun x hx ↦ by
    simpa [iteratedDeriv_zero] using iteratedDeriv_eq_zero_of_notMem_Icc hsupp 0 hx
  obtain ⟨M₁, hM₁⟩ := bounded_of_continuous_of_support hd_cont fun x hx ↦ by
    simpa [iteratedDeriv_one] using iteratedDeriv_eq_zero_of_notMem_Icc hsupp 1 hx
  rw [WaveletH1_def]
  exact ⟨by omega, hd, ⟨M₀, M₁, (abs_nonneg _).trans (hM₀ 0), (abs_nonneg _).trans (hM₁ 0),
    hM₀, hM₁⟩, hsupp⟩

/-- `cubicBSpline` satisfies `Condition1N cubicBSpline 4 3`. -/
theorem cubicBSpline_cond3 : Condition1N cubicBSpline 4 3 := by
  have hsupp : ∀ x ∉ Set.Icc (0 : ℝ) (4 : ℕ), cubicBSpline x = 0 := by
    simpa using fun x hx ↦ cubicBSpline_eq_zero_of_notMem_Icc hx
  have hd1 : deriv cubicBSpline = cubicBSplineD1 :=
    funext fun x ↦ (hasDerivAt_cubicBSpline x).deriv
  have hd2 : iteratedDeriv 2 cubicBSpline = cubicBSplineD2 := by
    ext x; rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    exact (hasDerivAt_cubicBSplineD1 x).deriv
  rw [Condition1N_def]
  refine ⟨by omega, hsupp, fun h0 ↦ by omega, fun k hk ↦ ?_, fun _ ↦ ⟨16, fun x y ↦ ?_⟩⟩
  · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · rw [iteratedDeriv_zero]; exact cubicBSpline_h1.differentiable
    · rw [iteratedDeriv_one, hd1]; exact fun x ↦ (hasDerivAt_cubicBSplineD1 x).differentiableAt
  · rw [show (3 - 1 : ℕ) = 2 by rfl, hd2]; dsimp [cubicBSplineD2]
    have hm (c : ℝ) : |max (x - c) 0 - max (y - c) 0| ≤ |x - y| := by
      simpa only [sub_sub_sub_cancel_right] using abs_max_zero_sub_le (x - c) (y - c)
    rw [abs_le]; constructor <;> linarith [abs_le.mp (abs_max_zero_sub_le x y),
      abs_le.mp (hm 1), abs_le.mp (hm 2), abs_le.mp (hm 3), abs_le.mp (hm 4)]

/-- `cubicBSpline` satisfies `Condition1N cubicBSpline 4 2`. -/
theorem cubicBSpline_cond2 : Condition1N cubicBSpline 4 2 := cubicBSpline_cond3.mono (by omega)

private lemma integral_cubicBSpline_shift (g : ℝ → ℝ) (hg : Continuous g) :
    ∫ t : ℝ, cubicBSpline t * g t = ∫ r in (0 : ℝ)..1,
      (cubicBSpline r * g r + cubicBSpline (r + 1) * g (r + 1) +
       cubicBSpline (r + 2) * g (r + 2) + cubicBSpline (r + 3) * g (r + 3)) := by
  let f : ℝ → ℝ := fun t ↦ cubicBSpline t * g t
  have hf : Continuous f := cubicBSpline_h1.continuous.mul hg
  have hsupp : ∀ t ∉ Set.Ioc (0 : ℝ) 4, f t = 0 := fun t ht ↦ by
    rcases le_or_gt t 0 with h0 | h0
    · simp only [f, cubicBSpline_eq_zero_of_le_zero h0, zero_mul]
    · simp only [f, cubicBSpline_eq_zero_of_ge_four (not_lt.mp fun h : t < 4 ↦ ht ⟨h0, h.le⟩),
        zero_mul]
  have hi (a b : ℝ) : IntervalIntegrable f volume a b := hf.intervalIntegrable a b
  have hs (k : ℝ) : ∫ t in k..(k + 1), f t = ∫ r in (0 : ℝ)..1, f (r + k) := by
    simpa only [zero_add, add_comm (1 : ℝ) k] using
      (intervalIntegral.integral_comp_add_right (a := 0) (b := 1) f k).symm
  have hs1 : ∫ t in (1 : ℝ)..2, f t = ∫ r in (0 : ℝ)..1, f (r + 1) := by
    simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using hs 1
  have hs2 : ∫ t in (2 : ℝ)..3, f t = ∫ r in (0 : ℝ)..1, f (r + 2) := by
    simpa only [show (2 : ℝ) + 1 = 3 by norm_num] using hs 2
  have hs3 : ∫ t in (3 : ℝ)..4, f t = ∫ r in (0 : ℝ)..1, f (r + 3) := by
    simpa only [show (3 : ℝ) + 1 = 4 by norm_num] using hs 3
  have hj (k : ℝ) : IntervalIntegrable (fun r ↦ f (r + k)) volume 0 1 :=
    (hf.comp (continuous_id.add continuous_const)).intervalIntegrable 0 1
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 4),
    ← intervalIntegral.integral_add_adjacent_intervals (((hi 0 1).trans (hi 1 2)).trans (hi 2 3))
      (hi 3 4), ← intervalIntegral.integral_add_adjacent_intervals ((hi 0 1).trans (hi 1 2))
      (hi 2 3), ← intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 2),
    hs1, hs2, hs3, ← intervalIntegral.integral_add (hi 0 1) (hj 1),
    ← intervalIntegral.integral_add ((hi 0 1).add (hj 1)) (hj 2),
    ← intervalIntegral.integral_add (((hi 0 1).add (hj 1)).add (hj 2)) (hj 3)]

private lemma cubicBSpline_sum_polys {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (cubicBSpline r + cubicBSpline (r + 1) + cubicBSpline (r + 2) + cubicBSpline (r + 3) = 1) ∧
    (cubicBSpline r * r + cubicBSpline (r + 1) * (r + 1) +
      cubicBSpline (r + 2) * (r + 2) + cubicBSpline (r + 3) * (r + 3) = 2) ∧
    (cubicBSpline r * r ^ 2 + cubicBSpline (r + 1) * (r + 1) ^ 2 +
      cubicBSpline (r + 2) * (r + 2) ^ 2 +
      cubicBSpline (r + 3) * (r + 3) ^ 2 = (13 / 3 : ℝ)) := by
  rw [cubicBSpline_Icc01 hr0 hr1, cubicBSpline_Icc12 (by linarith) (by linarith),
    cubicBSpline_Icc23 (by linarith) (by linarith),
    cubicBSpline_Icc34 (by linarith) (by linarith)]
  exact ⟨by ring, by ring, by ring⟩

private lemma integral_cubicBSpline_moments :
    (∫ t : ℝ, cubicBSpline t = 1) ∧ (∫ t : ℝ, cubicBSpline t * t = 2) ∧
      (∫ t : ℝ, cubicBSpline t * t ^ 2 = (13 / 3 : ℝ)) := by
  have hc (g : ℝ → ℝ) (hg : Continuous g) (c : ℝ)
      (hsum : ∀ r ∈ Set.Icc (0 : ℝ) 1, cubicBSpline r * g r + cubicBSpline (r + 1) * g (r + 1) +
        cubicBSpline (r + 2) * g (r + 2) + cubicBSpline (r + 3) * g (r + 3) = c) :
      ∫ t : ℝ, cubicBSpline t * g t = c := by
    rw [integral_cubicBSpline_shift g hg, intervalIntegral.integral_congr (g := fun _ ↦ c)
      fun r hr ↦ hsum r (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hr)]
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
  exact ⟨by simpa only [mul_one] using (hc (fun _ ↦ 1) continuous_const 1
      fun r hr ↦ by simpa only [mul_one] using (cubicBSpline_sum_polys hr.1 hr.2).1),
    hc id continuous_id 2 fun r hr ↦ (cubicBSpline_sum_polys hr.1 hr.2).2.1,
    hc (fun t ↦ t ^ 2) (continuous_pow 2) (13 / 3)
      fun r hr ↦ (cubicBSpline_sum_polys hr.1 hr.2).2.2⟩

private lemma integral_cubicBSpline_moment_eq (y : ℝ) (m : ℕ) (hm : m ≤ 2) :
    ∫ x : ℝ, waveletKernelZ cubicBSpline x y * (x - y) ^ m =
      if m = 0 then 1 else if m = 1 then 0 else (2 / 3 : ℝ) := by
  let n₀ : ℤ := ⌊y⌋; let r : ℝ := y - (n₀ : ℝ); let idx (k : Fin 4) : ℤ := n₀ - (k : ℤ)
  have hr0 : 0 ≤ r := sub_nonneg.mpr (Int.floor_le y)
  have hr1 : r < 1 := sub_lt_iff_lt_add.mpr (by linarith [Int.lt_floor_add_one y])
  have hk (x : ℝ) : waveletKernelZ cubicBSpline x y =
      ∑ k : Fin 4, cubicBSpline (x - (idx k : ℝ)) * cubicBSpline (r + ((k : ℕ) : ℝ)) := by
    rw [waveletKernelZ_apply, tsum_eq_sum (s := Finset.univ.image idx) ?_,
      Finset.sum_image (fun a _ b _ hab ↦ Fin.ext (by dsimp [idx] at hab; omega))]
    · exact Finset.sum_congr rfl fun k _ ↦ by
        rw [show y - (idx k : ℝ) = r + ((k : ℕ) : ℝ) by dsimp [idx, r]; push_cast; ring]
    · intro l hl; simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hl
      have h0 := hl 0; have h1 := hl 1; have h2 := hl 2; have h3 := hl 3; dsimp [idx] at *
      rcases (by omega : l ≤ n₀ - 4 ∨ n₀ + 1 ≤ l) with hle | hge
      · rw [cubicBSpline_eq_zero_of_ge_four (x := y - (l : ℝ))
          (by linarith [Int.floor_le y, show (l : ℝ) ≤ n₀ - 4 by exact_mod_cast hle]), mul_zero]
      · rw [cubicBSpline_eq_zero_of_le_zero (x := y - (l : ℝ))
          (by linarith [Int.lt_floor_add_one y, show (n₀ : ℝ) + 1 ≤ l by exact_mod_cast hge]),
          mul_zero]
  have hint_term (l : ℤ) : Integrable (fun x : ℝ ↦ cubicBSpline (x - (l : ℝ)) * (x - y) ^ m) :=
    (integrableOn_iff_integrable_of_support_subset (s := Set.Icc (l : ℝ) ((l : ℝ) + 4))
      fun x hx ↦ not_not.mp fun hn ↦ hx (by
        change cubicBSpline (x - (l : ℝ)) * (x - y) ^ m = 0
        rw [cubicBSpline_eq_zero_of_notMem_Icc fun h ↦ hn ⟨by linarith [h.1], by linarith [h.2]⟩,
          zero_mul])).mp
      ((cubicBSpline_h1.continuous.comp (continuous_id.sub continuous_const) |>.mul
        ((continuous_id.sub continuous_const).pow m)).continuousOn.integrableOn_Icc)
  rw [show (fun x : ℝ ↦ waveletKernelZ cubicBSpline x y * (x - y) ^ m) = fun x ↦
      ∑ k : Fin 4, cubicBSpline (r + ((k : ℕ) : ℝ)) *
        (cubicBSpline (x - (idx k : ℝ)) * (x - y) ^ m) by
      ext x; rw [hk x, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    integral_finsetSum Finset.univ fun k _ ↦ (hint_term (idx k)).const_mul _]
  simp_rw [integral_const_mul]
  have hshift (k : Fin 4) : ∫ x : ℝ, cubicBSpline (x - (idx k : ℝ)) * (x - y) ^ m =
      ∫ t : ℝ, cubicBSpline t * (t - (r + ((k : ℕ) : ℝ))) ^ m := by
    rw [show (fun x : ℝ ↦ cubicBSpline (x - (idx k : ℝ)) * (x - y) ^ m) = fun x ↦
        cubicBSpline (x - (idx k : ℝ)) * ((x - (idx k : ℝ)) - (r + ((k : ℕ) : ℝ))) ^ m by
      ext x; dsimp [idx, r]; push_cast; ring_nf]
    exact integral_sub_right_eq_self
      (fun t ↦ cubicBSpline t * (t - (r + ((k : ℕ) : ℝ))) ^ m) (idx k : ℝ)
  obtain ⟨hm0, hm1, hm2⟩ := integral_cubicBSpline_moments
  have hi0 : Integrable cubicBSpline := by by_contra h; linarith [integral_undef h, hm0]
  have hi1 : Integrable (fun t ↦ cubicBSpline t * t) := by
    by_contra h; linarith [integral_undef h, hm1]
  have hi2 : Integrable (fun t ↦ cubicBSpline t * t ^ 2) := by
    by_contra h; linarith [integral_undef h, hm2]
  obtain ⟨hp0, hp1, hp2⟩ := cubicBSpline_sum_polys hr0 hr1.le
  have hc2 : (((2 : Fin 4) : ℕ) : ℝ) = 2 := by norm_num
  have hc3 : (((3 : Fin 4) : ℕ) : ℝ) = 3 := by norm_num
  simp_rw [hshift]; rw [Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, add_zero, hc2, hc3]
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
  · simp only [pow_zero, mul_one, hm0, ↓reduceIte, hp0]
  · have h1 (s : ℝ) : ∫ t : ℝ, cubicBSpline t * (t - s) ^ 1 = 2 - s := by
      rw [show (fun t ↦ cubicBSpline t * (t - s) ^ 1) =
          fun t ↦ cubicBSpline t * t - s * cubicBSpline t by ext t; ring,
        integral_sub hi1 (hi0.const_mul s), integral_const_mul, hm1, hm0, mul_one]
    simp only [h1, one_ne_zero, ↓reduceIte]; linear_combination 2 * hp0 - hp1
  · have h2 (s : ℝ) : ∫ t : ℝ, cubicBSpline t * (t - s) ^ 2 = 13 / 3 - 4 * s + s ^ 2 := by
      have hint_add :
          ∫ t : ℝ, (cubicBSpline t * t ^ 2 - 2 * s * (cubicBSpline t * t)) +
            s ^ 2 * cubicBSpline t =
            (∫ t : ℝ, cubicBSpline t * t ^ 2 - 2 * s * (cubicBSpline t * t)) +
              ∫ t : ℝ, s ^ 2 * cubicBSpline t :=
        integral_add (hi2.sub (hi1.const_mul (2 * s))) (hi0.const_mul (s ^ 2))
      have hint_sub :
          ∫ t : ℝ, cubicBSpline t * t ^ 2 - 2 * s * (cubicBSpline t * t) =
            (∫ t : ℝ, cubicBSpline t * t ^ 2) - ∫ t : ℝ, 2 * s * (cubicBSpline t * t) :=
        integral_sub hi2 (hi1.const_mul (2 * s))
      rw [show (fun t ↦ cubicBSpline t * (t - s) ^ 2) = fun t ↦
          (cubicBSpline t * t ^ 2 - 2 * s * (cubicBSpline t * t)) + s ^ 2 * cubicBSpline t by
          ext t; ring, hint_add, hint_sub, integral_const_mul, integral_const_mul,
        hm2, hm1, hm0]; ring
    simp only [h2, OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one]
    linear_combination (13 / 3 : ℝ) * hp0 - 4 * hp1 + hp2

/-- `cubicBSpline` satisfies `WaveletH3 cubicBSpline`. -/
theorem cubicBSpline_h3 : WaveletH3 cubicBSpline := by
  rw [WaveletH3_def]; intro y; simpa using integral_cubicBSpline_moment_eq y 0 (by omega)

/-- `cubicBSpline` reproduces polynomials up to degree `1`. -/
theorem cubicBSpline_poly1 : HasPolyReproduction cubicBSpline 1 := by
  rw [HasPolyReproduction_def]; intro y m hm
  have h := integral_cubicBSpline_moment_eq y m (by omega)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl <;> simpa using h

/-- Exact constant second moment `∫ x, waveletKernelZ cubicBSpline x y * (x - y)^2 = 2 / 3`. -/
theorem cubicBSpline_second_moment_eq (y : ℝ) :
    ∫ x : ℝ, waveletKernelZ cubicBSpline x y * (x - y) ^ 2 = (2 / 3 : ℝ) := by
  simpa using integral_cubicBSpline_moment_eq y 2 (le_refl 2)

/-- Positivity lower bound on the second moment of `waveletKernelZ cubicBSpline`. -/
theorem cubicBSpline_second_moment_pos (y : ℝ) :
    (1 / 3 : ℝ) ≤ ∫ x : ℝ, waveletKernelZ cubicBSpline x y * (x - y) ^ 2 := by
  rw [cubicBSpline_second_moment_eq y]; norm_num

/-- Polynomial copula density function `1 + (1/4)(6u₀² - 6u₀ + 1)(6u₁² - 6u₁ + 1)`. -/
def quadCopulaFun (u : Fin 2 → ℝ) : ℝ :=
  1 + (1 / 4 : ℝ) * (6 * (u 0) ^ 2 - 6 * (u 0) + 1) * (6 * (u 1) ^ 2 - 6 * (u 1) + 1)

/-- Definitional unfolding of `quadCopulaFun`. -/
theorem quadCopulaFun_def : quadCopulaFun = fun u ↦
    1 + (1 / 4 : ℝ) * (6 * (u 0) ^ 2 - 6 * (u 0) + 1) * (6 * (u 1) ^ 2 - 6 * (u 1) + 1) := (rfl)

/-- Pointwise evaluation of `quadCopulaFun`. -/
@[simp] theorem quadCopulaFun_apply (u : Fin 2 → ℝ) : quadCopulaFun u =
    1 + (1 / 4 : ℝ) * (6 * (u 0) ^ 2 - 6 * (u 0) + 1) * (6 * (u 1) ^ 2 - 6 * (u 1) + 1) := (rfl)

/-- Nonnegative Borel density `max 0 (quadCopulaFun u)` for `quadCopula`. -/
def quadCopulaDensity (u : Fin 2 → ℝ) : ℝ := max 0 (quadCopulaFun u)

/-- Definitional unfolding of `quadCopulaDensity`. -/
theorem quadCopulaDensity_def : quadCopulaDensity = fun u ↦ max 0 (quadCopulaFun u) := (rfl)

/-- Pointwise evaluation of `quadCopulaDensity`. -/
@[simp] theorem quadCopulaDensity_apply (u : Fin 2 → ℝ) :
    quadCopulaDensity u = max 0 (quadCopulaFun u) := (rfl)

private lemma poly_quad_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |6 * t ^ 2 - 6 * t + 1| ≤ 1 :=
  abs_le.mpr ⟨by nlinarith [sq_nonneg (t - 1 / 2)],
    by nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1)]⟩

/-- On `[0, 1]²`, `quadCopulaFun u` is bounded below by `3 / 4`. -/
theorem quadCopulaFun_pos_of_mem_unitClosedCube {u : Fin 2 → ℝ} (hu : u ∈ unitClosedCube 2) :
    (3 / 4 : ℝ) ≤ quadCopulaFun u := by
  have h0 := mem_unitClosedCube.mp hu 0; have h1 := mem_unitClosedCube.mp hu 1
  have hprod := mul_le_mul (poly_quad_bounds h0.1 h0.2) (poly_quad_bounds h1.1 h1.2)
    (abs_nonneg _) zero_le_one
  rw [← abs_mul, one_mul, abs_le] at hprod; rw [quadCopulaFun_apply]; linarith [hprod.1]

/-- On `[0, 1]²`, `quadCopulaDensity u = quadCopulaFun u`. -/
theorem quadCopulaDensity_eq_of_mem_unitClosedCube {u : Fin 2 → ℝ} (hu : u ∈ unitClosedCube 2) :
    quadCopulaDensity u = quadCopulaFun u :=
  max_eq_right (by linarith [quadCopulaFun_pos_of_mem_unitClosedCube hu])

/-- On `(0, 1)²`, `quadCopulaDensity u = quadCopulaFun u`. -/
theorem quadCopulaDensity_eq_of_mem_unitOpenCube {u : Fin 2 → ℝ} (hu : u ∈ unitOpenCube 2) :
    quadCopulaDensity u = quadCopulaFun u :=
  quadCopulaDensity_eq_of_mem_unitClosedCube (unitOpenCube_subset_unitClosedCube 2 hu)

private def quadCdfAux (t : ℝ) : ℝ := t * (t - 1) * (2 * t - 1)

private def quadCopulaRaw (u : Fin 2 → unitInterval) : ℝ :=
  (u 0 : ℝ) * (u 1 : ℝ) + (1 / 4 : ℝ) * quadCdfAux (u 0) * quadCdfAux (u 1)

private lemma abs_quadCdfAux_sub_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hab : a ≤ b) : |quadCdfAux b - quadCdfAux a| ≤ b - a := by
  rw [show quadCdfAux b - quadCdfAux a = (b - a) *
      (2 * a ^ 2 + 2 * a * b + 2 * b ^ 2 - 3 * a - 3 * b + 1) by dsimp [quadCdfAux]; ring,
    abs_mul, abs_of_nonneg (sub_nonneg.mpr hab)]
  exact mul_le_of_le_one_right (sub_nonneg.mpr hab) (abs_le.mpr
    ⟨by nlinarith [sq_nonneg (a + b / 2 - 3 / 4), sq_nonneg (b - 1 / 2)],
     by nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha1), mul_nonneg hb0 (sub_nonneg.mpr hb1),
       mul_nonneg ha0 (sub_nonneg.mpr hb1), mul_nonneg hb0 (sub_nonneg.mpr ha1)]⟩)

private lemma isMultivariateCopula_quadCopulaRaw : IsMultivariateCopula 2 quadCopulaRaw := by
  refine isMultivariateCopula_iff.mpr ⟨fun u ⟨i, _⟩ ↦ by
    fin_cases i <;> simp_all [quadCopulaRaw, quadCdfAux], fun i t ↦ by
    fin_cases i <;> simp [quadCopulaRaw, quadCdfAux], fun a b hab ↦ ?_⟩
  rw [hyperrectVol_two_eq, show quadCopulaRaw ![b 0, b 1] - quadCopulaRaw ![b 0, a 1] -
      quadCopulaRaw ![a 0, b 1] + quadCopulaRaw ![a 0, a 1] =
      ((b 0 : ℝ) - a 0) * ((b 1 : ℝ) - a 1) + (1 / 4 : ℝ) *
        (quadCdfAux (b 0) - quadCdfAux (a 0)) * (quadCdfAux (b 1) - quadCdfAux (a 1)) by
    simp [quadCopulaRaw]; ring]
  have h0 : (a 0 : ℝ) ≤ b 0 := hab 0; have h1 : (a 1 : ℝ) ≤ b 1 := hab 1
  have hm := (abs_mul _ _).trans_le (mul_le_mul
    (abs_quadCdfAux_sub_le (a 0).2.1 (a 0).2.2 (b 0).2.1 (b 0).2.2 h0)
    (abs_quadCdfAux_sub_le (a 1).2.1 (a 1).2.2 (b 1).2.1 (b 1).2.2 h1)
    (abs_nonneg _) (sub_nonneg.mpr h0))
  linarith [(abs_le.mp hm).1, mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr h1)]

/-- Bivariate polynomial copula with density `quadCopulaDensity`. -/
def quadCopula : ProbabilityTheory.MultivariateCopula 2 :=
  ProbabilityTheory.MultivariateCopula.ofIsMultivariateCopula quadCopulaRaw
    isMultivariateCopula_quadCopulaRaw

/-- Pointwise formula for `quadCopula`. -/
theorem quadCopula_apply (u : Fin 2 → unitInterval) : quadCopula u =
    (u 0 : ℝ) * (u 1 : ℝ) +
      (1 / 4 : ℝ) * ((u 0 : ℝ) * ((u 0 : ℝ) - 1) * (2 * (u 0 : ℝ) - 1)) *
        ((u 1 : ℝ) * ((u 1 : ℝ) - 1) * (2 * (u 1 : ℝ) - 1)) := by
  rw [quadCopula, MultivariateCopula.ofIsMultivariateCopula_apply]; rfl

private lemma setIntegral_Iic_inter_Ioo (y : ℝ) {g G : ℝ → ℝ} (hg : Continuous g)
    (hG : ∀ t, HasDerivAt G (g t) t) (hG0 : G 0 = 0) :
    ∫ t in Set.Iic y ∩ Set.Ioo (0 : ℝ) 1, g t = G (Set.projIcc 0 1 zero_le_one y : ℝ) := by
  rcases le_or_gt y 0 with hy0 | hy0
  · rw [show Set.Iic y ∩ Set.Ioo (0 : ℝ) 1 = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun t ht ↦ by
        linarith [Set.mem_Iic.mp ht.1, ht.2.1],
      setIntegral_empty, Set.projIcc_of_le_left zero_le_one hy0]; simp [hG0]
  · have hint {b : ℝ} (hb : 0 ≤ b) : ∫ t in Set.Ioc 0 b, g t = G b := by
      rw [← intervalIntegral.integral_of_le hb, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hG t) (hg.intervalIntegrable _ _), hG0, sub_zero]
    rcases lt_or_ge y 1 with hy1 | hy1
    · rw [show Set.Iic y ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioc 0 y by
          ext t
          exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans_lt hy1⟩⟩,
        hint hy0.le, Set.projIcc_of_mem zero_le_one ⟨hy0.le, hy1.le⟩]
    · rw [show Set.Iic y ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 1 by
          ext t; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.2.le.trans hy1, h⟩⟩,
        setIntegral_congr_set Ioo_ae_eq_Ioc, hint zero_le_one,
        Set.projIcc_of_right_le zero_le_one hy1]

private lemma setIntegral_pi_fin_two (S : Fin 2 → Set ℝ) (hS : ∀ m, MeasurableSet (S m))
    (g : Fin 2 → ℝ → ℝ) :
    ∫ u in Set.pi Set.univ S, (∏ m : Fin 2, g m (u m)) = ∏ m : Fin 2, ∫ t in S m, g m t := by
  have hind : (Set.pi Set.univ S).indicator (fun u : Fin 2 → ℝ ↦ ∏ m : Fin 2, g m (u m)) =
      fun u ↦ ∏ m : Fin 2, (S m).indicator (g m) (u m) := by
    ext u; by_cases hu : u ∈ Set.pi Set.univ S
    · rw [Set.indicator_of_mem hu]; exact Finset.prod_congr rfl fun m _ ↦ by simp [hu m trivial]
    · rw [Set.mem_pi] at hu; push Not at hu; obtain ⟨m₀, _, hm₀⟩ := hu
      rw [Set.indicator_of_notMem (fun h ↦ hm₀ (Set.mem_pi.mp h m₀ (Set.mem_univ m₀))),
        Finset.prod_eq_zero (Finset.mem_univ m₀) (by simp [hm₀])]
  rw [← integral_indicator (MeasurableSet.univ_pi hS), hind,
    integral_fin_nat_prod_volume_eq_prod fun m t ↦ (S m).indicator (g m) t]
  exact Finset.prod_congr rfl fun m _ ↦ integral_indicator (hS m)

private lemma setIntegral_quadCopulaFun_Iic (x : Fin 2 → ℝ) :
    ∫ u in Set.Iic x ∩ unitOpenCube 2, quadCopulaFun u =
      quadCopula (fun m ↦ Set.projIcc 0 1 zero_le_one (x m)) := by
  let S : Fin 2 → Set ℝ := fun m ↦ Set.Iic (x m) ∩ Set.Ioo (0 : ℝ) 1
  have hS (m : Fin 2) : MeasurableSet (S m) := measurableSet_Iic.inter measurableSet_Ioo
  have hset : Set.Iic x ∩ unitOpenCube 2 = Set.pi Set.univ S := by
    ext u; simp [S, Pi.le_def, forall_and]
  let p (t : ℝ) : ℝ := 6 * t ^ 2 - 6 * t + 1
  have hp_cont : Continuous p := by dsimp [p]; continuity
  have hp_deriv (t : ℝ) : HasDerivAt quadCdfAux (p t) t := by
    rw [show quadCdfAux = fun s ↦ 2 * s ^ 3 - 3 * s ^ 2 + s by
      ext s; dsimp [quadCdfAux]; ring]
    exact (((((hasDerivAt_id t).pow 3).const_mul 2).sub
      (((hasDerivAt_id t).pow 2).const_mul 3)).add (hasDerivAt_id t)).congr_deriv
      (by dsimp [p]; ring)
  have hint {f : (Fin 2 → ℝ) → ℝ} (hf : Continuous f) : IntegrableOn f (Set.pi Set.univ S) :=
    (hf.continuousOn.integrableOn_compact (isCompact_unitClosedCube 2)).mono_set
      (hset ▸ Set.inter_subset_right.trans (unitOpenCube_subset_unitClosedCube 2))
  have hadd : ∫ u in Set.pi Set.univ S, ((1 : ℝ) + (1 / 4 : ℝ) * (p (u 0) * p (u 1))) =
      (∫ _u in Set.pi Set.univ S, (1 : ℝ)) +
        ∫ u in Set.pi Set.univ S, (1 / 4 : ℝ) * (p (u 0) * p (u 1)) :=
    integral_add (hint continuous_const) ((hint ((hp_cont.comp (continuous_apply 0)).mul
      (hp_cont.comp (continuous_apply 1)))).const_mul _)
  rw [hset, show (fun u : Fin 2 → ℝ ↦ quadCopulaFun u) =
      fun u ↦ (1 : ℝ) + (1 / 4 : ℝ) * (p (u 0) * p (u 1)) by
      ext u; simp [quadCopulaFun_apply, p]; ring,
    hadd, integral_const_mul,
    show ∫ _u in Set.pi Set.univ S, (1 : ℝ) = ∏ m : Fin 2, ∫ _t in S m, (1 : ℝ) by
      simpa using setIntegral_pi_fin_two S hS (fun _ _ ↦ 1),
    show ∫ u in Set.pi Set.univ S, p (u 0) * p (u 1) = ∏ m : Fin 2, ∫ t in S m, p t by
      simpa [Fin.prod_univ_two] using setIntegral_pi_fin_two S hS (fun _ ↦ p),
    Fin.prod_univ_two, Fin.prod_univ_two,
    setIntegral_Iic_inter_Ioo (x 0) continuous_const (fun t ↦ hasDerivAt_id t) rfl,
    setIntegral_Iic_inter_Ioo (x 1) continuous_const (fun t ↦ hasDerivAt_id t) rfl,
    setIntegral_Iic_inter_Ioo (x 0) hp_cont hp_deriv (by simp [quadCdfAux]),
    setIntegral_Iic_inter_Ioo (x 1) hp_cont hp_deriv (by simp [quadCdfAux]), quadCopula_apply]
  dsimp [quadCdfAux]; ring

private lemma quadCopulaDensity_lintegral_Iic (hcont : Continuous quadCopulaDensity)
    (x : Fin 2 → ℝ) :
    ∫⁻ u in Set.Iic x ∩ unitOpenCube 2, ENNReal.ofReal (quadCopulaDensity u) =
      ENNReal.ofReal (quadCopula (fun m ↦ Set.projIcc 0 1 zero_le_one (x m))) := by
  have hm : MeasurableSet (Set.Iic x ∩ unitOpenCube 2) :=
    measurableSet_Iic.inter (measurableSet_unitOpenCube 2)
  have hint : IntegrableOn quadCopulaFun (Set.Iic x ∩ unitOpenCube 2) :=
    ((hcont.continuousOn.integrableOn_compact (isCompact_unitClosedCube 2)).mono_set
      (Set.inter_subset_right.trans (unitOpenCube_subset_unitClosedCube 2))).congr_fun
      (fun _ hu ↦ quadCopulaDensity_eq_of_mem_unitOpenCube hu.2) hm
  rw [lintegral_congr_ae (ae_restrict_of_forall_mem hm fun _ hu ↦
      congrArg ENNReal.ofReal (quadCopulaDensity_eq_of_mem_unitOpenCube hu.2)),
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem hm fun _ hu ↦ by
      change 0 ≤ quadCopulaFun _
      linarith [quadCopulaFun_pos_of_mem_unitClosedCube
        (unitOpenCube_subset_unitClosedCube 2 hu.2)]),
    setIntegral_quadCopulaFun_Iic x]

/-- `quadCopulaDensity` is the Borel density of `quadCopula.measure`. -/
theorem isCopulaDensity_quadCopula : IsCopulaDensity 2 quadCopula quadCopulaDensity := by
  have hcont : Continuous quadCopulaDensity :=
    continuous_const.max (by rw [quadCopulaFun_def]; continuity)
  rw [IsCopulaDensity_def]
  refine ⟨hcont.measurable, fun _ ↦ le_max_left _ _, ?_⟩
  let π : Measure (Fin 2 → ℝ) :=
    (volume.restrict (unitOpenCube 2)).withDensity
      (fun u ↦ ENNReal.ofReal (quadCopulaDensity u))
  have hl := quadCopulaDensity_lintegral_Iic hcont (fun _ ↦ 1)
  have hinter : Set.Iic (fun _ : Fin 2 ↦ (1 : ℝ)) ∩ unitOpenCube 2 = unitOpenCube 2 :=
    Set.inter_eq_right.mpr fun _ hu m ↦ (mem_unitOpenCube.mp hu m).2.le
  rw [hinter] at hl
  have : IsProbabilityMeasure π := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, hl, quadCopula_apply]
    simp⟩
  symm; rw [ProbabilityTheory.MultivariateCopula.eq_measure_iff_forall_Iic]; intro x
  rw [Measure.real, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, quadCopulaDensity_lintegral_Iic hcont x,
    ENNReal.toReal_ofReal (quadCopula.nonneg _)]

private lemma contDiff_quadCopulaFun (n : WithTop ℕ∞) : ContDiff ℝ n quadCopulaFun := by
  have hp (m : Fin 2) : ContDiff ℝ n fun u : Fin 2 → ℝ ↦ 6 * (u m) ^ 2 - 6 * (u m) + 1 :=
    ((((contDiff_const.mul ((contDiff_apply ℝ (fun _ ↦ ℝ) m).pow 2)).sub
      (contDiff_const.mul (contDiff_apply ℝ (fun _ ↦ ℝ) m)))).add contDiff_const)
  exact contDiff_const.add ((contDiff_const.mul (hp 0)).mul (hp 1))

/-- `quadCopulaDensity` belongs to `B^{N + α}_{∞,∞}((0, 1)²)` for every `N : ℕ` and
`0 < α ≤ 1`. -/
theorem quadCopulaDensity_inBesovInfInf (N : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    InBesovInfInf 2 N α quadCopulaDensity := by
  have hopen : IsOpen (unitOpenCube 2) :=
    (unitOpenCube_def 2).symm ▸ isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  rw [InBesovInfInf_def]
  refine ⟨hα0, hα1, (contDiff_quadCopulaFun N).contDiffOn.congr fun u hu ↦
      quadCopulaDensity_eq_of_mem_unitOpenCube hu, ⟨5 / 4, fun u hu ↦ ?_⟩, fun k _ ↦ ?_⟩
  · have h0 := mem_unitOpenCube.mp hu 0; have h1 := mem_unitOpenCube.mp hu 1
    have hmul := (abs_mul _ _).trans_le <| mul_le_mul (poly_quad_bounds h0.1.le h0.2.le)
      (poly_quad_bounds h1.1.le h1.2.le) (abs_nonneg _) zero_le_one
    rw [quadCopulaDensity_eq_of_mem_unitOpenCube hu, quadCopulaFun_apply, abs_le]
    rw [one_mul, abs_le] at hmul; constructor <;> linarith [hmul.1, hmul.2]
  · have hcd : ContDiff ℝ (↑(k + 1) : WithTop ℕ∞) quadCopulaFun := contDiff_quadCopulaFun _
    obtain ⟨M, hM⟩ := (isCompact_unitClosedCube 2).exists_bound_of_continuousOn
      (hcd.continuous_iteratedFDeriv (le_refl _)).continuousOn
    let K : ℝ≥0 := ⟨max M 0, le_max_right M 0⟩
    have hconv : Convex ℝ (unitClosedCube 2) :=
      unitClosedCube_def 2 ▸ convex_pi fun _ _ ↦ convex_Icc 0 1
    have hlip : LipschitzOnWith K (iteratedFDeriv ℝ k quadCopulaFun) (unitClosedCube 2) :=
      hconv.lipschitzOnWith_of_nnNorm_fderiv_le
        (fun u _ ↦ (hcd.differentiable_iteratedFDeriv (by exact_mod_cast k.lt_succ_self)) u)
        fun u hu ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm, norm_fderiv_iteratedFDeriv]
          exact (hM u hu).trans (le_max_left M 0)
    refine ⟨K, K.2, fun u hu v hv ↦ ?_⟩
    have heq w (hw : w ∈ unitOpenCube 2) :
        iteratedFDeriv ℝ k quadCopulaDensity w = iteratedFDeriv ℝ k quadCopulaFun w :=
      (Filter.EventuallyEq.iteratedFDeriv ℝ (by
        filter_upwards [hopen.mem_nhds hw] with z hz
        exact quadCopulaDensity_eq_of_mem_unitOpenCube hz) k).eq_of_nhds
    rw [heq u hu, heq v hv]
    by_cases huv : u = v
    · subst huv; simp [Real.zero_rpow hα0.ne']
    · have hnorm : ‖u - v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun m ↦ by
        have hm1 := mem_unitOpenCube.mp hu m; have hm2 := mem_unitOpenCube.mp hv m
        rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]; constructor <;> linarith
      exact (hlip.norm_sub_le (unitOpenCube_subset_unitClosedCube 2 hu)
        (unitOpenCube_subset_unitClosedCube 2 hv)).trans (mul_le_mul_of_nonneg_left
          ((Real.rpow_one ‖u - v‖).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge
            (norm_pos_iff.mpr (sub_ne_zero.mpr huv)) hnorm hα1)) K.2)

/-- `quadCopulaDensity` is not identically equal to `1` on `(0, 1)²`. -/
theorem quadCopulaDensity_ne_one : ∃ u ∈ unitOpenCube 2, quadCopulaDensity u ≠ 1 := by
  refine ⟨fun _ ↦ (1 / 2 : ℝ), mem_unitOpenCube.mpr fun _ ↦ by constructor <;> norm_num, ?_⟩
  rw [quadCopulaDensity_apply, quadCopulaFun_apply]; norm_num

/-- The constant density `1` on `(0, 1)ᵈ` is the density of `MultivariateCopula.indep d`. -/
theorem isCopulaDensity_indep_one (d : ℕ) [NeZero d] :
    IsCopulaDensity d (ProbabilityTheory.MultivariateCopula.indep d) (fun _ ↦ 1) := by
  rw [IsCopulaDensity_def]; refine ⟨measurable_const, fun _ ↦ zero_le_one, ?_⟩
  rw [ProbabilityTheory.MultivariateCopula.measure_indep,
    show (fun u : Fin d → ℝ ↦ ENNReal.ofReal (1 : ℝ)) = 1 from by ext u; simp, withDensity_one]
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.restrict_apply (MeasurableSet.univ_pi hs), show Set.univ.pi s ∩ unitOpenCube d =
      Set.univ.pi fun i ↦ s i ∩ Set.Ioo (0 : ℝ) 1 by ext x; simp [forall_and],
    volume_pi_pi]
  exact Finset.prod_congr rfl fun m _ ↦ by
    rw [ProbabilityTheory.unitUniformMeasure_eq_Ioo, Measure.restrict_apply (hs m)]

/-- The constant function `1` belongs to `B^{N + α}_{∞,∞}((0, 1)ᵈ)` for all `d, N` and
`0 < α ≤ 1`. -/
theorem const_one_inBesovInfInf (d N : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    InBesovInfInf d N α (fun _ ↦ 1) := by
  rw [InBesovInfInf_def]
  refine ⟨hα0, hα1, contDiffOn_const, ⟨1, fun _ _ ↦ by norm_num⟩, fun k _ ↦ ⟨0, le_refl 0, ?_⟩⟩
  intro u _ v _; cases k with
  | zero => rw [show iteratedFDeriv ℝ 0 (fun _ : Fin d → ℝ ↦ (1 : ℝ)) u =
      iteratedFDeriv ℝ 0 (fun _ : Fin d → ℝ ↦ (1 : ℝ)) v from by ext; simp, sub_self]; simp
  | succ k => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]

end Papers.arxiv_2303_05627
