module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Nguyen, "On Some Series Involving
   Harmonic and Skew-Harmonic Numbers", arXiv:2304.11614, https://arxiv.org/abs/2304.11614, DOI:
   https://doi.org/10.7153/jca-2023-22-03. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Harmonic.SkewHarmonic
public import PaperLib.NumberTheory.MultipleZeta.ArakawaKaneko
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.Harmonic.EulerSum
import PaperLib.NumberTheory.Harmonic.OddEulerSum
import PaperLib.NumberTheory.Harmonic.OddHarmonic
import PaperLib.NumberTheory.MultipleZeta.Dilogarithm
import PaperLib.NumberTheory.MultipleZeta.Trilogarithm
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Papers.arxiv_2304_11614.LogPolylogIntegral

/-!
# Skew-Harmonic Series Weighted by the $\zeta(3)$ Tail

This module formalizes the polylogarithmic integrals (Lemmas 3–5) and the skew-harmonic
$\zeta(3)$-tail series $S_2$ (Theorem 2.2) from Section 2.2 of `arXiv:2304.11614v1`:
- `integral_polylog_four_neg_div_one_add` (Lemma 3):
  $\int_0^1 \frac{\mathrm{Li}_4(-x)}{1 + x}\,dx = \frac{17}{16}\zeta(5) -
  \frac{3}{8}\zeta(2)\zeta(3) - \frac{7}{8}\log 2\,\zeta(4)$.
- `integral_log_one_add_mul_polylog_three_neg_div_one_add` (Lemma 4):
  closed form for $\int_0^1 \frac{\log(1 + x)\,\mathrm{Li}_3(-x)}{1 + x}\,dx$.
- `integral_polylog_two_neg_sq_div_one_add` (Lemma 5):
  closed form for $\int_0^1 \frac{\mathrm{Li}_2(-x)^2}{1 + x}\,dx$.
- `hasSum_skewHarmonic_div_mul_zeta_three_tail` and
  `tsum_skewHarmonic_div_mul_zeta_three_tail` (Theorem 2.2):
  closed form for $\sum_{n=1}^\infty \frac{\widetilde{H}_n}{n}(\zeta(3) - H_n^{(3)})$.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2304_11614

open Filter Topology Set MeasureTheory Harmonic MultipleZeta

/-! ### Polylogarithm Derivative and Integrability Helpers -/

private lemma continuousOn_polylog_neg_div_series {k : ℕ} (hk : 2 ≤ k) :
    ContinuousOn (fun x : ℝ ↦ -∑' n : ℕ, (-x) ^ n / ((n : ℝ) + 1) ^ k) (Icc (-1) 1) := by
  have hs : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) :=
    Harmonic.summable_one_div_nat_add_one_pow le_rfl
  refine (continuousOn_tsum
    (fun n ↦ (((continuous_pow n).comp continuous_neg).div_const (((n : ℝ) + 1) ^ k)).continuousOn)
    hs fun n x hx ↦ ?_).neg
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpow_le : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ k := pow_le_pow_right₀ hn1 hk
  have hnum : |x| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg x) (abs_le.mpr hx)
  dsimp only [Function.comp_def]
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg,
    abs_of_pos (show (0 : ℝ) < ((n : ℝ) + 1) ^ k by positivity)]
  exact div_le_div₀ zero_le_one hnum (by positivity) hpow_le

private lemma polylog_neg_div_eq_series {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx0 : x ≠ 0)
    (hx : |x| ≤ 1) :
    polylog k (-x) / x = -∑' n : ℕ, (-x) ^ n / ((n : ℝ) + 1) ^ k := by
  have hneg_x : -x ≠ 0 := neg_ne_zero.mpr hx0
  have hsum : HasSum (fun n : ℕ ↦ ((-x) ^ (n + 1) / ((n : ℝ) + 1) ^ k) / (-x))
      (polylog k (-x) / (-x)) := by
    have hs := hasSum_polylog_of_abs_le_one hk (z := -x) (by simpa using hx)
    simpa only [Nat.cast_add, Nat.cast_one] using hs.div_const (-x)
  have hcongr : (fun n : ℕ ↦ ((-x) ^ (n + 1) / ((n : ℝ) + 1) ^ k) / (-x)) =
      fun n : ℕ ↦ (-x) ^ n / ((n : ℝ) + 1) ^ k := by
    funext n
    rw [pow_succ, div_div, mul_comm (((n : ℝ) + 1) ^ k) (-x), ← div_div,
      mul_div_cancel_right₀ _ hneg_x]
  rw [hcongr] at hsum
  have hneg : polylog k (-x) / (-x) = ∑' n : ℕ, (-x) ^ n / ((n : ℝ) + 1) ^ k := hsum.tsum_eq.symm
  linarith [show polylog k (-x) / (-x) = -(polylog k (-x) / x) by ring]

private lemma intervalIntegrable_mul_polylog_neg_div {k : ℕ} (hk : 2 ≤ k) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) :
    IntervalIntegrable (fun x : ℝ ↦ f x * polylog k (-x) / x) volume 0 1 := by
  let g : ℝ → ℝ := fun x ↦ f x * (-∑' n : ℕ, (-x) ^ n / ((n : ℝ) + 1) ^ k)
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    hf.mul ((continuousOn_polylog_neg_div_series hk).mono fun x hx ↦
      ⟨by linarith [hx.1], hx.2⟩)
  refine (hg_cont.intervalIntegrable_of_Icc zero_le_one).congr_uIoo fun x hx ↦ ?_
  rw [uIoo_of_le zero_le_one] at hx
  dsimp only [g]
  rw [mul_div_assoc, polylog_neg_div_eq_series hk hx.1.ne'
    (abs_le.mpr ⟨by linarith [hx.1], hx.2.le⟩)]

private lemma hasDerivAt_polylog_neg {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1) :
    HasDerivAt (fun y : ℝ ↦ polylog (k + 1) (-y)) (polylog k (-x) / x) x := by
  have hc := (hasDerivAt_polylog_succ hk (neg_ne_zero.mpr hx0) (by simpa using hx)).comp x
    (hasDerivAt_id x).neg
  refine hc.congr_deriv ?_
  ring

/-! ### Lemma 3: Evaluation of $\int_0^1 \frac{\mathrm{Li}_4(-x)}{1 + x}\,dx$ -/

private lemma integral_pow_mul_log_one_add (m : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ m * Real.log (1 + x) =
      (1 - (-1 : ℝ) ^ (m + 1)) / ((m : ℝ) + 1) * Real.log 2 +
        (-1 : ℝ) ^ (m + 1) / ((m : ℝ) + 1) * skewHarmonic (m + 1) := by
  let u : ℝ → ℝ := fun x ↦ Real.log (1 + x)
  let u' : ℝ → ℝ := fun x ↦ 1 / (1 + x)
  let v : ℝ → ℝ := fun x ↦ (x ^ (m + 1) - (-1 : ℝ) ^ (m + 1)) / ((m : ℝ) + 1)
  let v' : ℝ → ℝ := fun x ↦ x ^ m
  have hu_cont : ContinuousOn u (uIcc (0 : ℝ) 1) := fun x hx ↦ by
    rw [uIcc_of_le zero_le_one] at hx
    exact ((Real.continuousAt_log (by linarith [hx.1])).comp (by fun_prop)).continuousWithinAt
  have hv_cont : ContinuousOn v (uIcc (0 : ℝ) 1) := by
    dsimp only [v]
    fun_prop
  have hu_deriv : ∀ x ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt u (u' x) x := by
    intro x hx
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hx
    have hd := ((hasDerivAt_id' x).const_add (1 : ℝ)).log (by linarith [hx.1])
    refine hd.congr_deriv ?_
    dsimp only [u']
  have hv_deriv : ∀ x ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt v (v' x) x := by
    intro x _
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hd := (((hasDerivAt_pow (m + 1) x).sub_const ((-1 : ℝ) ^ (m + 1))).div_const
      ((m : ℝ) + 1))
    refine hd.congr_deriv ?_
    dsimp only [v']
    push_cast
    field_simp [hm1]
  have hu'_int : IntervalIntegrable u' volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    intro x hx
    exact (continuousAt_const.div (by fun_prop) (by linarith [hx.1])).continuousWithinAt
  have hv'_int : IntervalIntegrable v' volume 0 1 := (continuous_pow m).intervalIntegrable 0 1
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu_cont hv_cont hu_deriv hv_deriv hu'_int hv'_int
  have hcongr_lhs : (fun x : ℝ ↦ x ^ m * Real.log (1 + x)) = fun x : ℝ ↦ u x * v' x := by
    ext x; dsimp only [u, v']; ring
  have hcongr_rhs : (fun x : ℝ ↦ u' x * v x) =
      fun x : ℝ ↦ -((-1 : ℝ) ^ (m + 1) / ((m : ℝ) + 1)) * ((1 - (-x) ^ (m + 1)) / (1 + x)) := by
    ext x
    dsimp only [u', v]
    have hpow : x ^ (m + 1) = (-1 : ℝ) ^ (m + 1) * (-x) ^ (m + 1) := by
      rw [← mul_pow]
      ring_nf
    rw [hpow]
    ring
  rw [hcongr_lhs, hibp, hcongr_rhs, intervalIntegral.integral_const_mul,
    ← Harmonic.skewHarmonic_eq_integral (m + 1)]
  dsimp only [u, v]
  rw [show (1 : ℝ) + 1 = 2 by norm_num, show (1 : ℝ) + 0 = 1 by norm_num, Real.log_one, zero_mul,
    sub_zero, one_pow]
  ring

private lemma integral_log_one_add_mul_polylog_three_neg_div :
    ∫ x in (0 : ℝ)..1, Real.log (1 + x) * polylog 3 (-x) / x =
      -(17 / 16) * (riemannZeta 5).re + 3 / 8 * (riemannZeta 2).re * (riemannZeta 3).re := by
  let F : ℕ → ℝ → ℝ := fun m x ↦
    (-1 : ℝ) ^ (m + 1) * (x ^ m * Real.log (1 + x)) / ((m : ℝ) + 1) ^ 3
  have hF_int : ∀ m : ℕ, IntegrableOn (F m) (Ioo 0 1) := fun m ↦ by
    have hcont : ContinuousOn (F m) (Icc 0 1) := fun x hx ↦ by
      have h1x : 1 + x ≠ 0 := by linarith [hx.1]
      have hl : ContinuousAt (fun y : ℝ ↦ Real.log (1 + y)) x :=
        (Real.continuousAt_log h1x).comp (by fun_prop)
      exact ((((continuousAt_const.mul ((continuous_pow m).continuousAt.mul hl)).div_const
        (((m : ℝ) + 1) ^ 3)))).continuousWithinAt
    exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hF_sum : Summable (fun m : ℕ ↦ ∫ x in Ioo (0 : ℝ) 1, ‖F m x‖) := by
    have hs3 : Summable (fun m : ℕ ↦ 1 / ((m : ℝ) + 1) ^ 3) :=
      Harmonic.summable_one_div_nat_add_one_pow (by omega)
    refine Summable.of_nonneg_of_le (fun m ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun m ↦ ?_) hs3
    have hconst : (∫ _ in Ioo (0 : ℝ) 1, 1 / ((m : ℝ) + 1) ^ 3) = 1 / ((m : ℝ) + 1) ^ 3 := by
      simp [Measure.real_def]
    rw [← hconst]
    refine setIntegral_mono_on (hF_int m).norm
      (continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      measurableSet_Ioo fun x hx ↦ ?_
    dsimp only [F]
    have hx0 : 0 ≤ x := hx.1.le
    have hx1 : x ≤ 1 := hx.2.le
    have hl_nn : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
    have hl_le : Real.log (1 + x) ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_mul, abs_pow, abs_of_nonneg hx0, abs_of_nonneg hl_nn,
      abs_of_pos (show (0 : ℝ) < ((m : ℝ) + 1) ^ 3 by positivity)]
    have hnum : x ^ m * Real.log (1 + x) ≤ 1 := by
      calc
        x ^ m * Real.log (1 + x) ≤ 1 * 1 :=
          mul_le_mul (pow_le_one₀ hx0 hx1) hl_le hl_nn zero_le_one
        _ = 1 := one_mul 1
    exact div_le_div_of_nonneg_right hnum (by positivity)
  have hcongr : EqOn (fun x : ℝ ↦ Real.log (1 + x) * polylog 3 (-x) / x)
      (fun x : ℝ ↦ ∑' m : ℕ, F m x) (Ioo 0 1) := fun x hx ↦ by
    dsimp only
    rw [mul_div_assoc, polylog_neg_div_eq_series (k := 3) (by omega) hx.1.ne'
      (abs_le.mpr ⟨by linarith [hx.1], hx.2.le⟩), mul_neg, ← tsum_mul_left, ← tsum_neg]
    refine tsum_congr fun m ↦ ?_
    dsimp only [F]
    have hpow : (-x) ^ m = (-1 : ℝ) ^ m * x ^ m := by
      rw [← mul_pow]
      ring_nf
    rw [hpow, pow_succ]
    ring
  have hswap : ∫ x in (0 : ℝ)..1, Real.log (1 + x) * polylog 3 (-x) / x =
      ∑' m : ℕ, ∫ x in (0 : ℝ)..1, F m x := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo hcongr,
      ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
    refine tsum_congr fun m ↦ ?_
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hF_eval : ∀ m : ℕ, (∫ x in (0 : ℝ)..1, F m x) =
      ((-1 : ℝ) ^ (m + 1) - 1) / ((m : ℝ) + 1) ^ 4 * Real.log 2 +
        skewHarmonic (m + 1) / ((m : ℝ) + 1) ^ 4 := fun m ↦ by
    have hrew : F m = fun x ↦ (-1 : ℝ) ^ (m + 1) / ((m : ℝ) + 1) ^ 3 * (x ^ m * Real.log (1 + x)) :=
      funext fun x ↦ by dsimp only [F]; ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_pow_mul_log_one_add]
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have h2m : (-1 : ℝ) ^ (m * 2) = 1 := by
      rw [mul_comm, pow_mul]
      norm_num
    ring_nf
    rw [h2m]
    field_simp [hm1]
    ring
  let a : ℕ → ℝ := fun m ↦ ((-1 : ℝ) ^ (m + 1) - 1) / ((m : ℝ) + 1) ^ 4 * Real.log 2
  let b : ℕ → ℝ := fun m ↦ skewHarmonic (m + 1) / ((m : ℝ) + 1) ^ 4
  have ha_sum : HasSum a (-(15 / 8) * Real.log 2 * (riemannZeta 4).re) := by
    have hpoly4 : HasSum (fun m : ℕ ↦ (-1 : ℝ) ^ (m + 1) / ((m : ℝ) + 1) ^ 4)
        (polylog 4 (-1)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        hasSum_polylog_of_abs_le_one (k := 4) (by omega) (z := -1) (by norm_num)
    rw [polylog_neg_one_eq (k := 4) (by omega)] at hpoly4
    have hz4 : HasSum (fun m : ℕ ↦ 1 / ((m : ℝ) + 1) ^ 4) (riemannZeta 4).re := by
      simpa using Harmonic.hasSum_one_div_nat_add_one_pow (n := 4) (by omega)
    refine (((hpoly4.sub hz4).mul_right (Real.log 2)).congr_fun fun m ↦ ?_).trans_eq ?_
    · dsimp only [a]; ring
    · norm_num; ring
  have hb_summable : Summable b := by
    refine Summable.of_norm_bounded (Harmonic.summable_one_div_nat_add_one_pow (n := 4) (by omega))
      fun m ↦ ?_
    dsimp only [b]
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (skewHarmonic_nonneg (m + 1)),
      abs_of_pos (show (0 : ℝ) < ((m : ℝ) + 1) ^ 4 by positivity)]
    exact div_le_div_of_nonneg_right (skewHarmonic_le_one (m + 1)) (by positivity)
  have hb_val : (∑' m : ℕ, b m) =
      -(17 / 16) * (riemannZeta 5).re + 3 / 8 * (riemannZeta 2).re * (riemannZeta 3).re +
        15 / 8 * Real.log 2 * (riemannZeta 4).re := by
    have hbe : Summable (fun k : ℕ ↦ b (2 * k)) :=
      hb_summable.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
    have hbo : Summable (fun k : ℕ ↦ b (2 * k + 1)) :=
      hb_summable.comp_injective
        ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ)))
    let g : ℕ → ℝ := fun k ↦ genHarmonic (k + 1) 1 / ((k : ℝ) + 1) ^ 4
    have hg_sum : Summable g := by
      simpa [g] using Harmonic.summable_linearEulerSum (n := 1) (m := 4) le_rfl (by omega)
    have hge : Summable (fun k : ℕ ↦ g (2 * k)) :=
      hg_sum.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
    have hgo : Summable (fun k : ℕ ↦ g (2 * k + 1)) :=
      hg_sum.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ)))
    have hodd_sum : Summable (fun k : ℕ ↦ genHarmonic k 1 / (2 * (k : ℝ) + 1) ^ 4) := by
      simpa using Harmonic.summable_genHarmonic_sub_one_div_odd_pow (n := 1) (m := 4)
        le_rfl (by omega)
    have hbe_eq : (fun k : ℕ ↦ b (2 * k)) =
        fun k ↦ g (2 * k) - genHarmonic k 1 / (2 * (k : ℝ) + 1) ^ 4 := funext fun k ↦ by
      dsimp only [b, g]
      rw [skewHarmonic_two_mul_add_one, ← genHarmonic_one, ← genHarmonic_one]
      push_cast
      ring
    have hbo_eq : (fun k : ℕ ↦ b (2 * k + 1)) =
        fun k ↦ g (2 * k + 1) - 1 / 16 * g k := funext fun k ↦ by
      dsimp only [b, g]
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, skewHarmonic_two_mul,
        ← genHarmonic_one, ← genHarmonic_one]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hcast : ((2 * k + 1 : ℕ) : ℝ) + 1 = 2 * ((k : ℝ) + 1) := by push_cast; ring
      rw [hcast]
      field_simp [hk1]
      ring
    have hg_tsum : (∑' k : ℕ, g (2 * k)) + ∑' k : ℕ, g (2 * k + 1) = linearEulerSum 1 4 := by
      rw [tsum_even_add_odd hge hgo, linearEulerSum_def]
      simp only [Nat.cast_one, g]
    rw [← tsum_even_add_odd hbe hbo, hbe_eq, hbo_eq, hge.tsum_sub hodd_sum,
      hgo.tsum_sub (hg_sum.mul_left (1 / 16)), tsum_mul_left]
    have hsum_g : (∑' k : ℕ, g k) = linearEulerSum 1 4 := by
      rw [linearEulerSum_def]; simp only [Nat.cast_one, g]
    have hsub_eq : (∑' k : ℕ, g (2 * k)) - (∑' k : ℕ, genHarmonic k 1 / (2 * (k : ℝ) + 1) ^ 4) +
        ((∑' k : ℕ, g (2 * k + 1)) - 1 / 16 * ∑' k : ℕ, g k) =
        ((∑' k : ℕ, g (2 * k)) + ∑' k : ℕ, g (2 * k + 1)) - 1 / 16 * ∑' k : ℕ, g k -
          ∑' k : ℕ, genHarmonic k 1 / (2 * (k : ℝ) + 1) ^ 4 := by ring
    rw [hsub_eq, hg_tsum, hsum_g, Harmonic.linearEulerSum_one_four,
      Harmonic.tsum_genHarmonic_one_div_odd_pow_four]
    ring
  rw [hswap]
  simp_rw [hF_eval]
  change (∑' m : ℕ, (a m + b m)) = _
  rw [ha_sum.summable.tsum_add hb_summable, ha_sum.tsum_eq, hb_val]
  ring

/-- Closed-form evaluation of $\int_0^1 \frac{\mathrm{Li}_4(-x)}{1 + x}\,dx$. -/
theorem integral_polylog_four_neg_div_one_add :
    ∫ x in (0 : ℝ)..1, MultipleZeta.polylog 4 (-x) / (1 + x) =
      17 / 16 * (riemannZeta 5).re - 3 / 8 * (riemannZeta 2).re * (riemannZeta 3).re -
        7 / 8 * Real.log 2 * (riemannZeta 4).re := by
  let u : ℝ → ℝ := fun x ↦ polylog 4 (-x)
  let u' : ℝ → ℝ := fun x ↦ polylog 3 (-x) / x
  let v : ℝ → ℝ := fun x ↦ Real.log (1 + x)
  let v' : ℝ → ℝ := fun x ↦ 1 / (1 + x)
  have hu_cont : ContinuousOn u (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (continuousOn_polylog_of_two_le (k := 4) (by omega)).comp continuousOn_neg fun x hx ↦
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hv_cont : ContinuousOn v (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    intro x hx
    exact ((Real.continuousAt_log (by linarith [hx.1])).comp (by fun_prop)).continuousWithinAt
  have hu_deriv : ∀ x ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt u (u' x) x := by
    intro x hx
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hx
    exact hasDerivAt_polylog_neg (k := 3) (by omega) hx.1.ne'
      (abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩)
  have hv_deriv : ∀ x ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt v (v' x) x := by
    intro x hx
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hx
    have hd := ((hasDerivAt_id' x).const_add (1 : ℝ)).log (by linarith [hx.1])
    refine hd.congr_deriv ?_
    dsimp only [v']
  have hu'_int : IntervalIntegrable u' volume 0 1 := by
    simpa only [one_mul, u'] using
      intervalIntegrable_mul_polylog_neg_div (k := 3) (by omega) (f := fun _ ↦ 1) continuousOn_const
  have hv'_int : IntervalIntegrable v' volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    intro x hx
    exact (continuousAt_const.div (by fun_prop) (by linarith [hx.1])).continuousWithinAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu_cont hv_cont hu_deriv hv_deriv hu'_int hv'_int
  have hlhs : (fun x : ℝ ↦ polylog 4 (-x) / (1 + x)) = fun x : ℝ ↦ u x * v' x := by
    ext x; dsimp only [u, v']; ring
  have hrhs : (fun x : ℝ ↦ u' x * v x) = fun x : ℝ ↦ Real.log (1 + x) * polylog 3 (-x) / x := by
    ext x; dsimp only [u', v]; ring
  rw [hlhs, hibp, hrhs, integral_log_one_add_mul_polylog_three_neg_div]
  dsimp only [u, v]
  rw [show (1 : ℝ) + 1 = 2 by norm_num, show (1 : ℝ) + 0 = 1 by norm_num, Real.log_one, mul_zero,
    sub_zero, polylog_neg_one_eq (k := 4) (by omega)]
  norm_num
  ring

/-! ### Lemmas 4 and 5: Weight-Five Polylogarithmic Integrals -/

/-- Closed-form evaluation of $\int_0^1 \frac{\log(1 + x)\,\mathrm{Li}_3(-x)}{1 + x}\,dx$. -/
theorem integral_log_one_add_mul_polylog_three_neg_div_one_add :
    ∫ x in (0 : ℝ)..1, Real.log (1 + x) * polylog 3 (-x) / (1 + x) =
      1 / 16 * (riemannZeta 2).re * (riemannZeta 3).re + 125 / 64 * (riemannZeta 5).re -
        Real.log 2 ^ 5 / 15 + 1 / 3 * Real.log 2 ^ 3 * (riemannZeta 2).re -
        5 / 4 * Real.log 2 ^ 2 * (riemannZeta 3).re -
        2 * Real.log 2 * polylog 4 (1 / 2) - 2 * polylog 5 (1 / 2) := by
  let u : ℝ → ℝ := fun x ↦ polylog 3 (-x)
  let u' : ℝ → ℝ := fun x ↦ polylog 2 (-x) / x
  let v : ℝ → ℝ := fun x ↦ Real.log (1 + x) ^ 2 / 2
  let v' : ℝ → ℝ := fun x ↦ Real.log (1 + x) / (1 + x)
  have hu_cont : ContinuousOn u (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (continuousOn_polylog_of_two_le (k := 3) (by omega)).comp continuousOn_neg fun x hx ↦
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hv_cont : ContinuousOn v (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    intro x hx
    exact ((((Real.continuousAt_log (by linarith [hx.1])).comp (by fun_prop)).pow 2).div_const
      2).continuousWithinAt
  have hu_deriv : ∀ x ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt u (u' x) x := by
    intro x hx
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hx
    exact hasDerivAt_polylog_neg (k := 2) (by omega) hx.1.ne'
      (abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩)
  have hv_deriv : ∀ x ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt v (v' x) x := by
    intro x hx
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hx
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x :=
      (((hasDerivAt_id' x).const_add (1 : ℝ)).log (by linarith [hx.1])).congr_deriv (by ring)
    have hsq := (hlog.pow 2).div_const 2
    refine hsq.congr_deriv ?_
    dsimp only [v']
    ring
  have hu'_int : IntervalIntegrable u' volume 0 1 := by
    simpa only [one_mul, u'] using
      intervalIntegrable_mul_polylog_neg_div (k := 2) le_rfl (f := fun _ ↦ 1) continuousOn_const
  have hv'_int : IntervalIntegrable v' volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    intro x hx
    exact (((Real.continuousAt_log (by linarith [hx.1])).comp (by fun_prop)).div (by fun_prop)
      (by linarith [hx.1])).continuousWithinAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu_cont hv_cont hu_deriv hv_deriv hu'_int hv'_int
  have hlhs : (fun x : ℝ ↦ Real.log (1 + x) * polylog 3 (-x) / (1 + x)) =
      fun x : ℝ ↦ u x * v' x := by
    ext x; dsimp only [u, v']; ring
  have hrhs : (fun x : ℝ ↦ u' x * v x) =
      fun x : ℝ ↦ (1 / 2) * (Real.log (1 + x) ^ 2 * polylog 2 (-x) / x) := by
    ext x; dsimp only [u', v]; ring
  rw [hlhs, hibp, hrhs, intervalIntegral.integral_const_mul,
    integral_log_one_add_sq_mul_polylog_two_neg_div]
  dsimp only [u, v]
  rw [show (1 : ℝ) + 1 = 2 by norm_num, show (1 : ℝ) + 0 = 1 by norm_num, Real.log_one,
    zero_pow (by omega), zero_div, mul_zero, sub_zero, polylog_neg_one_eq (k := 3) (by omega)]
  norm_num
  ring

/-- Closed-form evaluation of $\int_0^1 \frac{\mathrm{Li}_2(-x)^2}{1 + x}\,dx$. -/
theorem integral_polylog_two_neg_sq_div_one_add :
    ∫ x in (0 : ℝ)..1, polylog 2 (-x) ^ 2 / (1 + x) =
      4 / 15 * Real.log 2 ^ 5 - 4 / 3 * Real.log 2 ^ 3 * (riemannZeta 2).re +
        7 / 2 * Real.log 2 ^ 2 * (riemannZeta 3).re +
        5 / 8 * Real.log 2 * (riemannZeta 4).re -
        125 / 16 * (riemannZeta 5).re - 1 / 4 * (riemannZeta 2).re * (riemannZeta 3).re +
        8 * Real.log 2 * polylog 4 (1 / 2) + 8 * polylog 5 (1 / 2) := by
  let u : ℝ → ℝ := fun x ↦ polylog 2 (-x) ^ 2
  let u' : ℝ → ℝ := fun x ↦ 2 * polylog 2 (-x) * (-Real.log (1 + x) / x)
  let v : ℝ → ℝ := fun x ↦ Real.log (1 + x)
  let v' : ℝ → ℝ := fun x ↦ 1 / (1 + x)
  have hu_cont : ContinuousOn u (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact ((continuousOn_polylog_of_two_le (k := 2) le_rfl).comp continuousOn_neg fun x hx ↦
      ⟨by linarith [hx.2], by linarith [hx.1]⟩).pow 2
  have hv_cont : ContinuousOn v (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    intro x hx
    exact ((Real.continuousAt_log (by linarith [hx.1])).comp (by fun_prop)).continuousWithinAt
  have hu_deriv : ∀ x ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt u (u' x) x := by
    intro x hx
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hx
    have habs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
    have hd1 := hasDerivAt_polylog_neg (k := 1) le_rfl hx.1.ne' habs
    have hpoly1 : polylog 1 (-x) = -Real.log (1 + x) := by
      rw [polylog_one_eq_neg_log (by simpa using habs), sub_neg_eq_add]
    rw [hpoly1] at hd1
    have hd2 := hd1.pow 2
    refine hd2.congr_deriv ?_
    dsimp only [u']
    ring
  have hv_deriv : ∀ x ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt v (v' x) x := by
    intro x hx
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hx
    have hd := ((hasDerivAt_id' x).const_add (1 : ℝ)).log (by linarith [hx.1])
    refine hd.congr_deriv ?_
    dsimp only [v']
  have hu'_int : IntervalIntegrable u' volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have hmeas : AEStronglyMeasurable u' (volume.restrict (Ioo 0 1)) := by
      refine ContinuousOn.aestronglyMeasurable (fun x hx ↦ ?_) measurableSet_Ioo
      have hpoly : ContinuousAt (fun y : ℝ ↦ polylog 2 (-y)) x :=
        ((continuousOn_polylog_of_two_le (k := 2) le_rfl).comp continuousOn_neg fun y hy ↦
          ⟨by linarith [hy.2], by linarith [hy.1]⟩).continuousAt
          (Icc_mem_nhds hx.1 hx.2)
      have hlog : ContinuousAt (fun y : ℝ ↦ Real.log (1 + y)) x :=
        (Real.continuousAt_log (by linarith [hx.1])).comp (by fun_prop)
      exact (((continuousAt_const.mul hpoly).mul
        (hlog.neg.div continuousAt_id hx.1.ne'))).continuousWithinAt
    have hdom : IntegrableOn (fun x : ℝ ↦ 2 * ‖polylog 2 (-x)‖) (Ioo 0 1) := by
      have hcont : ContinuousOn (fun x : ℝ ↦ 2 * ‖polylog 2 (-x)‖) (Icc 0 1) :=
        continuousOn_const.mul (((continuousOn_polylog_of_two_le (k := 2) le_rfl).comp
          continuousOn_neg fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩).norm)
      exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    refine hdom.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_)
    have hl_nn : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith [hx.1])
    have hl_le : Real.log (1 + x) ≤ x := by
      linarith [Real.log_le_sub_one_of_pos (by linarith [hx.1] : 0 < 1 + x)]
    have hdiv_le : Real.log (1 + x) / x ≤ 1 := (div_le_one hx.1).mpr hl_le
    dsimp only [u']
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos, abs_div, abs_neg,
      abs_of_nonneg hl_nn, abs_of_pos hx.1]
    calc
      2 * |polylog 2 (-x)| * (Real.log (1 + x) / x)
          ≤ 2 * |polylog 2 (-x)| * 1 :=
        mul_le_mul_of_nonneg_left hdiv_le (by positivity)
      _ = 2 * ‖polylog 2 (-x)‖ := by rw [mul_one, Real.norm_eq_abs]
  have hv'_int : IntervalIntegrable v' volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    intro x hx
    exact (continuousAt_const.div (by fun_prop) (by linarith [hx.1])).continuousWithinAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu_cont hv_cont hu_deriv hv_deriv hu'_int hv'_int
  have hlhs : (fun x : ℝ ↦ polylog 2 (-x) ^ 2 / (1 + x)) = fun x : ℝ ↦ u x * v' x := by
    ext x; dsimp only [u, v']; ring
  have hrhs : (fun x : ℝ ↦ u' x * v x) =
      fun x : ℝ ↦ (-2) * (Real.log (1 + x) ^ 2 * polylog 2 (-x) / x) := by
    ext x; dsimp only [u', v]; ring
  rw [hlhs, hibp, hrhs, intervalIntegral.integral_const_mul,
    integral_log_one_add_sq_mul_polylog_two_neg_div]
  dsimp only [u, v]
  rw [show (1 : ℝ) + 1 = 2 by norm_num, show (1 : ℝ) + 0 = 1 by norm_num, Real.log_one,
    mul_zero, sub_zero, polylog_neg_one_eq (k := 2) le_rfl]
  norm_num
  have hz : (1 / 2 * (riemannZeta 2).re) ^ 2 = 5 / 8 * (riemannZeta 4).re := by
    rw [mul_pow, Harmonic.riemannZeta_two_re_sq]
    ring
  rw [hz]
  ring

/-! ### Generating Function for the $\zeta(3)$ Tail -/

private lemma hasSum_zeta_three_sub_genHarmonic_div :
    HasSum (fun n : ℕ ↦ ((riemannZeta 3).re - genHarmonic (n + 1) 3) / ((n : ℝ) + 1))
      ((riemannZeta 4).re / 4) := by
  let e : (Σ _ : ℕ, ℕ) ≃ Σ m : ℕ, Fin m :=
    { toFun := fun p ↦ ⟨p.1 + p.2 + 1, ⟨p.1, by omega⟩⟩
      invFun := fun s ↦ ⟨s.2.1, s.1 - 1 - s.2.1⟩
      left_inv := fun ⟨n, k⟩ ↦ Sigma.ext rfl (by simp only [heq_eq_eq]; omega)
      right_inv := fun ⟨m, ⟨n, hn⟩⟩ ↦
        Sigma.ext (by dsimp only; omega) (Fin.heq_ext_iff (by dsimp only; omega) |>.mpr rfl) }
  let term : (Σ m : ℕ, Fin m) → ℝ := fun s ↦
    1 / (((s.2 : ℕ) : ℝ) + 1) / ((s.1 : ℝ) + 1) ^ 3
  have hterm_nn : ∀ s : Σ m : ℕ, Fin m, 0 ≤ term s := fun _ ↦ by positivity
  have hinner_sum : ∀ m : ℕ,
      (∑ j : Fin m, term ⟨m, j⟩) = genHarmonic m 1 / ((m : ℝ) + 1) ^ 3 := fun m ↦ by
    dsimp only [term]
    rw [← Finset.sum_div]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ 1 / ((j : ℝ) + 1)) m,
      Harmonic.genHarmonic_eq_sum_range]
    simp only [Real.rpow_neg_one, one_div]
  have houter_sum : Summable (fun m : ℕ ↦ ∑' j : Fin m, term ⟨m, j⟩) := by
    simp_rw [tsum_fintype, hinner_sum]
    simpa using Harmonic.summable_genHarmonic_sub_one_div_pow (n := 1) (m := 3) le_rfl (by omega)
  have hinner_fin_summable : ∀ m : ℕ, Summable (fun c : Fin m ↦ term ⟨m, c⟩) := fun m ↦
    HasSum.summable (hasSum_fintype fun c : Fin m ↦ term ⟨m, c⟩)
  have hsigma_sum : Summable term :=
    (summable_sigma_of_nonneg hterm_nn).mpr ⟨hinner_fin_summable, houter_sum⟩
  have hsigma2 : Summable (fun p : (Σ _ : ℕ, ℕ) ↦ term (e p)) :=
    e.summable_iff.mpr hsigma_sum
  have htsum_sigma : (∑' s : Σ m : ℕ, Fin m, term s) = (riemannZeta 4).re / 4 := by
    rw [Summable.tsum_sigma' hinner_fin_summable hsigma_sum]
    simp_rw [tsum_fintype, hinner_sum]
    have hval := Harmonic.tsum_genHarmonic_sub_one_div_pow (n := 1) (m := 3) le_rfl (by omega)
    rw [Nat.cast_one, show (1 + 3 : ℕ) = 4 by omega, Harmonic.linearEulerSum_one_three] at hval
    linarith
  have hinner_n : ∀ n : ℕ,
      (∑' k : ℕ, term (e ⟨n, k⟩)) =
        ((riemannZeta 3).re - genHarmonic (n + 1) 3) / ((n : ℝ) + 1) := fun n ↦ by
    have htail := Harmonic.tsum_one_div_nat_add_pow (n := 3) (by omega) (n + 1)
    simp only [Nat.cast_ofNat] at htail
    have hrew : (fun k : ℕ ↦ term (e ⟨n, k⟩)) =
        fun k : ℕ ↦ (1 / ((k : ℝ) + ((n + 1 : ℕ) : ℝ) + 1) ^ 3) / ((n : ℝ) + 1) := by
      ext k
      change 1 / ((n : ℝ) + 1) / (((n + k + 1 : ℕ) : ℝ) + 1) ^ 3 =
        (1 / ((k : ℝ) + ((n + 1 : ℕ) : ℝ) + 1) ^ 3) / ((n : ℝ) + 1)
      have hc : ((n + k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + ((n + 1 : ℕ) : ℝ) + 1 := by
        push_cast; ring
      rw [hc]
      ring
    rw [hrew, tsum_div_const, htail]
  have hsigma2_split := (summable_sigma_of_nonneg (fun p ↦ hterm_nn (e p))).mp hsigma2
  have hsummable_n :
      Summable (fun n : ℕ ↦ ((riemannZeta 3).re - genHarmonic (n + 1) 3) / ((n : ℝ) + 1)) :=
    hsigma2_split.2.congr hinner_n
  have htsum_eq :
      (∑' n : ℕ, ((riemannZeta 3).re - genHarmonic (n + 1) 3) / ((n : ℝ) + 1)) =
        (riemannZeta 4).re / 4 := by
    calc
      (∑' n : ℕ, ((riemannZeta 3).re - genHarmonic (n + 1) 3) / ((n : ℝ) + 1))
          = ∑' n : ℕ, ∑' k : ℕ, term (e ⟨n, k⟩) := tsum_congr fun n ↦ (hinner_n n).symm
      _ = ∑' p : (Σ _ : ℕ, ℕ), term (e p) := (Summable.tsum_sigma' hsigma2_split.1 hsigma2).symm
      _ = ∑' s : (Σ m : ℕ, Fin m), term s := e.tsum_eq term
      _ = (riemannZeta 4).re / 4 := htsum_sigma
  exact htsum_eq ▸ hsummable_n.hasSum

private lemma genHarmonic_succ_three (M : ℕ) :
    genHarmonic (M + 1 + 1) 3 = genHarmonic (M + 1) 3 + 1 / ((M : ℝ) + 2) ^ 3 := by
  rw [Harmonic.genHarmonic_succ (M + 1) 3]
  have hc : ((M + 1 + 1 : ℕ) : ℝ) = (M : ℝ) + 2 := by push_cast; ring
  rw [hc, Real.rpow_neg (by positivity), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, one_div]

private lemma hasSum_zeta_three_sub_genHarmonic_mul_pow {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ ((riemannZeta 3).re - genHarmonic (n + 1) 3) * t ^ (n + 1))
      ((t * (riemannZeta 3).re - polylog 3 t) / (1 - t)) := by
  have h1t : 1 - t ≠ 0 := by linarith [abs_lt.mp ht]
  suffices hmul : HasSum
      (fun n : ℕ ↦ (1 - t) * (((riemannZeta 3).re - genHarmonic (n + 1) 3) * t ^ (n + 1)))
      (t * (riemannZeta 3).re - polylog 3 t) by
    exact (hmul.div_const (1 - t)).congr_fun fun n ↦ by field_simp [h1t]
  refine (hasSum_iff_tendsto_nat_of_summable_norm ?_).mpr ?_
  · refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (abs_nonneg t) ht).mul_left
        (|1 - t| * (riemannZeta 3).re)) fun n ↦ ?_
    have hlt : genHarmonic (n + 1) 3 < (riemannZeta 3).re := by
      simpa using Harmonic.genHarmonic_lt_riemannZeta_re (p := 3) (by omega) (n + 1)
    have hnn := Harmonic.genHarmonic_nonneg (n + 1) 3
    have hdiff_nn : 0 ≤ (riemannZeta 3).re - genHarmonic (n + 1) 3 := by linarith
    rw [norm_norm, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hdiff_nn, abs_pow]
    have hpow : |t| ^ (n + 1) ≤ |t| ^ n := by
      simpa [pow_succ] using mul_le_mul_of_nonneg_left ht.le (pow_nonneg (abs_nonneg t) n)
    calc
      |1 - t| * (((riemannZeta 3).re - genHarmonic (n + 1) 3) * |t| ^ (n + 1))
          ≤ |1 - t| * ((riemannZeta 3).re * |t| ^ n) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (by linarith) hpow (pow_nonneg (abs_nonneg t) _) (by linarith))
          (abs_nonneg _)
      _ = |1 - t| * (riemannZeta 3).re * |t| ^ n := by ring
  · have htele : ∀ N : ℕ,
        (∑ n ∈ Finset.range (N + 1),
          (1 - t) * (((riemannZeta 3).re - genHarmonic (n + 1) 3) * t ^ (n + 1))) =
        t * (riemannZeta 3).re -
          (∑ k ∈ Finset.range (N + 2), t ^ (k + 1) / ((k : ℝ) + 1) ^ 3) -
          ((riemannZeta 3).re - genHarmonic (N + 2) 3) * t ^ (N + 2) := by
      intro N
      induction N with
      | zero =>
        have hg2 : genHarmonic (0 + 2) 3 = 1 + 1 / (2 : ℝ) ^ 3 := by
          have h := genHarmonic_succ_three 0
          rw [Harmonic.genHarmonic_one_left] at h
          simpa using h
        rw [Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one, hg2,
          Harmonic.genHarmonic_one_left]
        norm_num
        ring
      | succ M ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ (M + 2),
          show M + 1 + 2 = M + 1 + 1 + 1 by omega, genHarmonic_succ_three (M + 1)]
        push_cast
        ring
    suffices hshift : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1),
        (1 - t) * (((riemannZeta 3).re - genHarmonic (n + 1) 3) * t ^ (n + 1)))
        atTop (𝓝 (t * (riemannZeta 3).re - polylog 3 t)) from
      (tendsto_add_atTop_iff_nat 1).mp hshift
    simp_rw [htele]
    have hpoly : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 2), t ^ (k + 1) / ((k : ℝ) + 1) ^ 3)
        atTop (𝓝 (polylog 3 t)) := by
      have hs := (MultipleZeta.hasSum_polylog 3 ht).tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using hs
    have hrem : Tendsto (fun N : ℕ ↦ ((riemannZeta 3).re - genHarmonic (N + 2) 3) * t ^ (N + 2))
        atTop (𝓝 0) := by
      have hg : Tendsto (fun N : ℕ ↦ genHarmonic (N + 2) 3) atTop (𝓝 (riemannZeta 3).re) := by
        simpa [Function.comp_def] using
          (Harmonic.tendsto_genHarmonic_natCast_atTop (n := 3) (by omega)).comp
            (tendsto_add_atTop_nat 2)
      have hd : Tendsto (fun N : ℕ ↦ (riemannZeta 3).re - genHarmonic (N + 2) 3) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (riemannZeta 3).re)).sub hg
      have hp : Tendsto (fun N : ℕ ↦ t ^ (N + 2)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_abs_lt_one ht).comp (tendsto_add_atTop_nat 2)
      simpa using hd.mul hp
    simpa using (tendsto_const_nhds.sub hpoly).sub hrem

private lemma hasSum_zeta_three_sub_genHarmonic_div_mul_pow {u : ℝ} (hu : |u| < 1) :
    HasSum (fun n : ℕ ↦ ((riemannZeta 3).re - genHarmonic (n + 1) 3) *
        u ^ (n + 1) / ((n : ℝ) + 1))
      (Real.log (1 - u) * (polylog 3 u - (riemannZeta 3).re) - polylog 4 u +
        polylog 2 u ^ 2 / 2) := by
  let R : ℝ → ℝ := fun x ↦
    Real.log (1 - x) * (polylog 3 x - (riemannZeta 3).re) - polylog 4 x + polylog 2 x ^ 2 / 2
  let f : ℕ → C(ℝ, ℝ) := fun n ↦
    ⟨fun t ↦ ((riemannZeta 3).re - genHarmonic (n + 1) 3) * t ^ n, by fun_prop⟩
  have hz3_nn : 0 ≤ (riemannZeta 3).re := by
    simpa using (Harmonic.riemannZeta_nat_re_pos (n := 3) (by omega)).le
  let K : TopologicalSpace.Compacts ℝ := ⟨uIcc 0 u, isCompact_uIcc⟩
  have hbound : Summable (fun n : ℕ ↦ ‖(f n).restrict K‖) := by
    have hgeom : Summable (fun n : ℕ ↦ (riemannZeta 3).re * |u| ^ n) :=
      (summable_geometric_of_lt_one (abs_nonneg u) hu).mul_left (riemannZeta 3).re
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom
    refine ContinuousMap.norm_le _ (mul_nonneg hz3_nn (pow_nonneg (abs_nonneg u) n)) |>.mpr
      fun ⟨t, ht⟩ ↦ ?_
    change t ∈ uIcc 0 u at ht
    have ht_abs : |t| ≤ |u| := by
      rcases le_total 0 u with hu0 | hu0
      · rw [uIcc_of_le hu0] at ht
        rw [abs_of_nonneg ht.1, abs_of_nonneg hu0]
        exact ht.2
      · rw [uIcc_of_ge hu0] at ht
        rw [abs_of_nonpos ht.2, abs_of_nonpos hu0]
        linarith [ht.1]
    have hlt : genHarmonic (n + 1) 3 < (riemannZeta 3).re := by
      simpa using Harmonic.genHarmonic_lt_riemannZeta_re (p := 3) (by omega) (n + 1)
    have hnn := Harmonic.genHarmonic_nonneg (n + 1) 3
    have hdiff_nn : 0 ≤ (riemannZeta 3).re - genHarmonic (n + 1) 3 := by linarith
    dsimp only [f]
    simp only [ContinuousMap.restrict_apply, ContinuousMap.coe_mk, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hdiff_nn, abs_pow]
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ (abs_nonneg t) ht_abs n)
      (pow_nonneg (abs_nonneg t) n) (by linarith)
  have hswap := intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm (a := 0) (b := u) hbound
  have hterm_int : ∀ n : ℕ, (∫ t in (0 : ℝ)..u, f n t) =
      ((riemannZeta 3).re - genHarmonic (n + 1) 3) * u ^ (n + 1) / ((n : ℝ) + 1) := fun n ↦ by
    simp only [ContinuousMap.coe_mk, f]
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
    ring
  have hseries_cont : ContinuousOn (fun t : ℝ ↦ ∑' n : ℕ, f n t) (uIcc 0 u) := by
    have hsumm : Summable (fun n : ℕ ↦ (riemannZeta 3).re * |u| ^ n) :=
      (summable_geometric_of_lt_one (abs_nonneg u) hu).mul_left (riemannZeta 3).re
    refine continuousOn_tsum (fun n ↦ (f n).continuous.continuousOn) hsumm fun n t ht ↦ ?_
    have ht_abs : |t| ≤ |u| := by
      rcases le_total 0 u with hu0 | hu0
      · rw [uIcc_of_le hu0] at ht
        rw [abs_of_nonneg ht.1, abs_of_nonneg hu0]
        exact ht.2
      · rw [uIcc_of_ge hu0] at ht
        rw [abs_of_nonpos ht.2, abs_of_nonpos hu0]
        linarith [ht.1]
    have hlt : genHarmonic (n + 1) 3 < (riemannZeta 3).re := by
      simpa using Harmonic.genHarmonic_lt_riemannZeta_re (p := 3) (by omega) (n + 1)
    have hnn := Harmonic.genHarmonic_nonneg (n + 1) 3
    have hdiff_nn : 0 ≤ (riemannZeta 3).re - genHarmonic (n + 1) 3 := by linarith
    simp only [ContinuousMap.coe_mk, f, Real.norm_eq_abs, abs_mul, abs_of_nonneg hdiff_nn, abs_pow]
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ (abs_nonneg t) ht_abs n)
      (pow_nonneg (abs_nonneg t) n) (by linarith)
  have hR_cont : ContinuousOn R (uIcc 0 u) := by
    intro t ht
    have ht_abs : |t| < 1 := by
      rcases le_total 0 u with hu0 | hu0
      · rw [uIcc_of_le hu0] at ht
        exact abs_lt.mpr ⟨by linarith [ht.1], lt_of_le_of_lt ht.2 (abs_lt.mp hu).2⟩
      · rw [uIcc_of_ge hu0] at ht
        exact abs_lt.mpr ⟨lt_of_lt_of_le (abs_lt.mp hu).1 ht.1, by linarith [ht.2]⟩
    have h1t : 1 - t ≠ 0 := by linarith [abs_lt.mp ht_abs]
    have hIcc : Icc (-1 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds (abs_lt.mp ht_abs).1 (abs_lt.mp ht_abs).2
    have hc_log : ContinuousAt (fun y : ℝ ↦ Real.log (1 - y)) t :=
      (Real.continuousAt_log h1t).comp (by fun_prop)
    have hc_p3 : ContinuousAt (polylog 3) t :=
      (continuousOn_polylog_of_two_le (k := 3) (by omega)).continuousAt hIcc
    have hc_p4 : ContinuousAt (polylog 4) t :=
      (continuousOn_polylog_of_two_le (k := 4) (by omega)).continuousAt hIcc
    have hc_p2 : ContinuousAt (polylog 2) t :=
      (continuousOn_polylog_of_two_le (k := 2) le_rfl).continuousAt hIcc
    exact (((hc_log.mul (hc_p3.sub continuousAt_const)).sub hc_p4).add
      ((hc_p2.pow 2).div_const 2)).continuousWithinAt
  have hR_deriv : ∀ t ∈ Ioo (min (0 : ℝ) u) (max (0 : ℝ) u),
      HasDerivAt R (∑' n : ℕ, f n t) t := by
    intro t ht
    have ht0 : t ≠ 0 := by
      rcases le_total 0 u with hu0 | hu0
      · rw [min_eq_left hu0] at ht; exact ht.1.ne'
      · rw [max_eq_left hu0] at ht; exact ht.2.ne
    have ht_abs : |t| < 1 := by
      rcases le_total 0 u with hu0 | hu0
      · rw [min_eq_left hu0, max_eq_right hu0] at ht
        exact abs_lt.mpr ⟨by linarith [ht.1], lt_trans ht.2 (abs_lt.mp hu).2⟩
      · rw [min_eq_right hu0, max_eq_left hu0] at ht
        exact abs_lt.mpr ⟨lt_of_lt_of_le (abs_lt.mp hu).1 ht.1.le, by linarith [ht.2]⟩
    have h1t : 1 - t ≠ 0 := by linarith [abs_lt.mp ht_abs]
    have hd_log : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) (-1 / (1 - t)) t := by
      have hd := ((hasDerivAt_id' t).const_sub (1 : ℝ)).log h1t
      refine hd.congr_deriv ?_
      ring
    have hd_p3 : HasDerivAt (polylog 3) (polylog 2 t / t) t :=
      hasDerivAt_polylog_succ (k := 2) (by omega) ht0 ht_abs
    have hd_p4 : HasDerivAt (polylog 4) (polylog 3 t / t) t :=
      hasDerivAt_polylog_succ (k := 3) (by omega) ht0 ht_abs
    have hd_p2 : HasDerivAt (polylog 2) (-Real.log (1 - t) / t) t :=
      hasDerivAt_polylog_two ht0 ht_abs
    have hd_R := ((hd_log.mul (hd_p3.sub_const (riemannZeta 3).re)).sub hd_p4).add
      ((hd_p2.pow 2).div_const 2)
    have hsum_t : (∑' n : ℕ, f n t) = (t * (riemannZeta 3).re - polylog 3 t) / (t * (1 - t)) := by
      have hs := (hasSum_zeta_three_sub_genHarmonic_mul_pow ht_abs).div_const t
      have hcongr : (fun n : ℕ ↦ ((riemannZeta 3).re - genHarmonic (n + 1) 3) *
          t ^ (n + 1) / t) = fun n : ℕ ↦ f n t := by
        ext n
        simp only [ContinuousMap.coe_mk, f, pow_succ]
        field_simp [ht0]
      rw [hcongr] at hs
      rw [hs.tsum_eq, div_div, mul_comm (1 - t) t]
    refine hd_R.congr_deriv ?_
    rw [hsum_t]
    field_simp [ht0, h1t]
    ring
  have hftc : ∫ t in (0 : ℝ)..u, (∑' n : ℕ, f n t) = R u := by
    have hR0 : R 0 = 0 := by simp [R]
    rcases le_total 0 u with hu0 | hu0
    · have hcont' : ContinuousOn R (Icc 0 u) := by rwa [uIcc_of_le hu0] at hR_cont
      have hderiv' : ∀ t ∈ Ioo 0 u, HasDerivAt R (∑' n : ℕ, f n t) t := fun t ht ↦
        hR_deriv t (by rwa [min_eq_left hu0, max_eq_right hu0])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu0 hcont' hderiv'
        hseries_cont.intervalIntegrable, hR0, sub_zero]
    · have hcont' : ContinuousOn R (Icc u 0) := by rwa [uIcc_of_ge hu0] at hR_cont
      have hderiv' : ∀ t ∈ Ioo u 0, HasDerivAt R (∑' n : ℕ, f n t) t := fun t ht ↦
        hR_deriv t (by rwa [min_eq_right hu0, max_eq_left hu0])
      rw [intervalIntegral.integral_symm,
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu0 hcont' hderiv'
          hseries_cont.intervalIntegrable.symm, hR0]
      ring
  have hres : (∑' n : ℕ, ((riemannZeta 3).re - genHarmonic (n + 1) 3) *
      u ^ (n + 1) / ((n : ℝ) + 1)) = R u := by
    simp_rw [← hterm_int, hswap, hftc]
  have hsummable : Summable (fun n : ℕ ↦ ((riemannZeta 3).re - genHarmonic (n + 1) 3) *
      u ^ (n + 1) / ((n : ℝ) + 1)) := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (abs_nonneg u) hu).mul_left (riemannZeta 3).re) fun n ↦ ?_
    have hlt : genHarmonic (n + 1) 3 < (riemannZeta 3).re := by
      simpa using Harmonic.genHarmonic_lt_riemannZeta_re (p := 3) (by omega) (n + 1)
    have hnn := Harmonic.genHarmonic_nonneg (n + 1) 3
    have hdiff_nn : 0 ≤ (riemannZeta 3).re - genHarmonic (n + 1) 3 := by linarith
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hdiff_nn, abs_pow,
      abs_of_pos (show (0 : ℝ) < (n : ℝ) + 1 by positivity)]
    have h1n : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpow_le : |u| ^ (n + 1) ≤ |u| ^ n := by
      simpa [pow_succ] using mul_le_mul_of_nonneg_left hu.le (pow_nonneg (abs_nonneg u) n)
    calc
      ((riemannZeta 3).re - genHarmonic (n + 1) 3) * |u| ^ (n + 1) / ((n : ℝ) + 1)
          ≤ ((riemannZeta 3).re - genHarmonic (n + 1) 3) * |u| ^ (n + 1) :=
        div_le_self (mul_nonneg hdiff_nn (pow_nonneg (abs_nonneg u) _)) h1n
      _ ≤ (riemannZeta 3).re * |u| ^ n :=
        mul_le_mul (by linarith) hpow_le (pow_nonneg (abs_nonneg u) _) (by linarith)
  have hhas := hsummable.hasSum
  rwa [hres] at hhas

/-! ### Theorem 2.2 ($S_2$) -/

private lemma integral_one_div_one_add :
    ∫ x in (0 : ℝ)..1, (1 : ℝ) / (1 + x) = Real.log 2 := by
  have hc : ContinuousOn (fun x : ℝ ↦ Real.log (1 + x)) (Icc 0 1) := fun x hx ↦
    ((Real.continuousAt_log (by linarith [hx.1])).comp (by fun_prop)).continuousWithinAt
  have hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x :=
    fun x hx ↦ (((hasDerivAt_id' x).const_add (1 : ℝ)).log (by linarith [hx.1])).congr_deriv
      (by ring)
  have hint : IntervalIntegrable (fun x : ℝ ↦ (1 : ℝ) / (1 + x)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    intro x hx
    exact (continuousAt_const.div (by fun_prop) (by linarith [hx.1])).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hd hint,
    show (1 : ℝ) + 1 = 2 by norm_num, show (1 : ℝ) + 0 = 1 by norm_num, Real.log_one, sub_zero]

private lemma integral_log_one_add_div_one_add :
    ∫ x in (0 : ℝ)..1, Real.log (1 + x) / (1 + x) = Real.log 2 ^ 2 / 2 := by
  have hc : ContinuousOn (fun x : ℝ ↦ Real.log (1 + x) ^ 2 / 2) (Icc 0 1) := fun x hx ↦
    ((((Real.continuousAt_log (by linarith [hx.1])).comp (by fun_prop)).pow 2).div_const
      2).continuousWithinAt
  have hd : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ ↦ Real.log (1 + y) ^ 2 / 2) (Real.log (1 + x) / (1 + x)) x :=
    fun x hx ↦ by
      have hl : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x :=
        (((hasDerivAt_id' x).const_add (1 : ℝ)).log (by linarith [hx.1])).congr_deriv (by ring)
      exact ((hl.pow 2).div_const 2).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.log (1 + x) / (1 + x)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    intro x hx
    exact (((Real.continuousAt_log (by linarith [hx.1])).comp (by fun_prop)).div (by fun_prop)
      (by linarith [hx.1])).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hd hint,
    show (1 : ℝ) + 1 = 2 by norm_num, show (1 : ℝ) + 0 = 1 by norm_num, Real.log_one,
    zero_pow (by omega), zero_div, sub_zero]

/-- Closed-form `HasSum` evaluation of the skew-harmonic series weighted by the $\zeta(3)$ tail. -/
theorem hasSum_skewHarmonic_div_mul_zeta_three_tail :
    HasSum (fun n : ℕ ↦ skewHarmonic (n + 1) / ((n : ℝ) + 1) *
      ((riemannZeta 3).re - genHarmonic (n + 1) 3))
      (193 / 64 * (riemannZeta 5).re -
        5 / 16 * (riemannZeta 2).re * (riemannZeta 3).re -
        Real.log 2 ^ 5 / 15 + 1 / 3 * Real.log 2 ^ 3 * (riemannZeta 2).re -
        15 / 16 * Real.log 2 * (riemannZeta 4).re -
        2 * Real.log 2 * polylog 4 (1 / 2) - 2 * polylog 5 (1 / 2)) := by
  let c : ℕ → ℝ := fun n ↦ ((riemannZeta 3).re - genHarmonic (n + 1) 3) / ((n : ℝ) + 1)
  let F : ℕ → ℝ → ℝ := fun n x ↦ (1 - (-x) ^ (n + 1)) / (1 + x) * c n
  let g : ℝ → ℝ := fun x ↦
    ((riemannZeta 4).re / 4) / (1 + x) -
      Real.log (1 + x) * polylog 3 (-x) / (1 + x) +
      (riemannZeta 3).re * (Real.log (1 + x) / (1 + x)) +
      polylog 4 (-x) / (1 + x) -
      (1 / 2) * (polylog 2 (-x) ^ 2 / (1 + x))
  have hc_nn : ∀ n : ℕ, 0 ≤ c n := fun n ↦ by
    have hlt : genHarmonic (n + 1) 3 < (riemannZeta 3).re := by
      simpa using Harmonic.genHarmonic_lt_riemannZeta_re (p := 3) (by omega) (n + 1)
    exact div_nonneg (sub_nonneg.mpr hlt.le) (by positivity)
  have hF_nn : ∀ n : ℕ, ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ F n x := fun n x hx ↦ by
    have hpow : (-x) ^ (n + 1) ≤ 1 := by
      calc
        (-x) ^ (n + 1) ≤ |(-x) ^ (n + 1)| := le_abs_self _
        _ = x ^ (n + 1) := by rw [abs_pow, abs_neg, abs_of_pos hx.1]
        _ ≤ 1 := pow_le_one₀ hx.1.le hx.2.le
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr hpow) (by linarith [hx.1])) (hc_nn n)
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Ioo 0 1) := fun n ↦ by
    have hcont : ContinuousOn (F n) (Icc 0 1) := fun x hx ↦
      ((((continuousAt_const.sub ((continuousAt_id.neg).pow (n + 1))).div (by fun_prop)
        (by linarith [hx.1])).mul continuousAt_const)).continuousWithinAt
    exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hF_eval : ∀ n : ℕ, (∫ x in Ioo (0 : ℝ) 1, F n x) = skewHarmonic (n + 1) * c n := fun n ↦ by
    dsimp only [F]
    rw [integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, ← Harmonic.skewHarmonic_eq_integral]
  have hF_sum : ∀ x ∈ Ioo (0 : ℝ) 1, HasSum (fun n : ℕ ↦ F n x) (g x) := fun x hx ↦ by
    have hx_abs : |-x| < 1 := abs_lt.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hs1 := hasSum_zeta_three_sub_genHarmonic_div
    have hs2 := hasSum_zeta_three_sub_genHarmonic_div_mul_pow hx_abs
    have h1x : 1 + x ≠ 0 := by linarith [hx.1]
    refine (((hs1.sub hs2).div_const (1 + x)).congr_fun fun n ↦ ?_).trans_eq ?_
    · dsimp only [F, c]; ring
    · dsimp only [g]
      rw [sub_neg_eq_add]
      field_simp [h1x]
      ring_nf
  have hc_log : ContinuousOn (fun x : ℝ ↦ Real.log (1 + x)) (Icc 0 1) := fun x hx ↦
    ((Real.continuousAt_log (by linarith [hx.1])).comp (by fun_prop)).continuousWithinAt
  have hc_p2 : ContinuousOn (fun x : ℝ ↦ polylog 2 (-x)) (Icc 0 1) :=
    (continuousOn_polylog_of_two_le (k := 2) le_rfl).comp continuousOn_neg fun x hx ↦
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hc_p3 : ContinuousOn (fun x : ℝ ↦ polylog 3 (-x)) (Icc 0 1) :=
    (continuousOn_polylog_of_two_le (k := 3) (by omega)).comp continuousOn_neg fun x hx ↦
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hc_p4 : ContinuousOn (fun x : ℝ ↦ polylog 4 (-x)) (Icc 0 1) :=
    (continuousOn_polylog_of_two_le (k := 4) (by omega)).comp continuousOn_neg fun x hx ↦
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hc_den : ContinuousOn (fun x : ℝ ↦ 1 + x) (Icc 0 1) := by fun_prop
  have hden_ne : ∀ x ∈ Icc (0 : ℝ) 1, 1 + x ≠ 0 := fun x hx ↦ by linarith [hx.1]
  have hg_cont : ContinuousOn g (Icc 0 1) := by
    dsimp only [g]
    exact ((((continuousOn_const.div hc_den hden_ne).sub
      ((hc_log.mul hc_p3).div hc_den hden_ne)).add
      (continuousOn_const.mul (hc_log.div hc_den hden_ne))).add
      (hc_p4.div hc_den hden_ne)).sub
      (continuousOn_const.mul ((hc_p2.pow 2).div hc_den hden_ne))
  have hg_int : IntegrableOn g (Ioo 0 1) := hg_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hg_eval : (∫ x in Ioo (0 : ℝ) 1, g x) =
      193 / 64 * (riemannZeta 5).re -
        5 / 16 * (riemannZeta 2).re * (riemannZeta 3).re -
        Real.log 2 ^ 5 / 15 + 1 / 3 * Real.log 2 ^ 3 * (riemannZeta 2).re -
        15 / 16 * Real.log 2 * (riemannZeta 4).re -
        2 * Real.log 2 * polylog 4 (1 / 2) - 2 * polylog 5 (1 / 2) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hi1 : IntervalIntegrable (fun x : ℝ ↦ ((riemannZeta 4).re / 4) / (1 + x)) volume 0 1 :=
      (continuousOn_const.div hc_den hden_ne).intervalIntegrable_of_Icc zero_le_one
    have hi2 : IntervalIntegrable
        (fun x : ℝ ↦ Real.log (1 + x) * polylog 3 (-x) / (1 + x)) volume 0 1 :=
      ((hc_log.mul hc_p3).div hc_den hden_ne).intervalIntegrable_of_Icc zero_le_one
    have hi3 : IntervalIntegrable
        (fun x : ℝ ↦ (riemannZeta 3).re * (Real.log (1 + x) / (1 + x))) volume 0 1 :=
      (continuousOn_const.mul (hc_log.div hc_den hden_ne)).intervalIntegrable_of_Icc zero_le_one
    have hi4 : IntervalIntegrable (fun x : ℝ ↦ polylog 4 (-x) / (1 + x)) volume 0 1 :=
      (hc_p4.div hc_den hden_ne).intervalIntegrable_of_Icc zero_le_one
    have hi5 : IntervalIntegrable
        (fun x : ℝ ↦ (1 / 2) * (polylog 2 (-x) ^ 2 / (1 + x))) volume 0 1 :=
      (continuousOn_const.mul ((hc_p2.pow 2).div hc_den hden_ne)).intervalIntegrable_of_Icc
        zero_le_one
    dsimp only [g]
    rw [intervalIntegral.integral_sub (((hi1.sub hi2).add hi3).add hi4) hi5,
      intervalIntegral.integral_add ((hi1.sub hi2).add hi3) hi4,
      intervalIntegral.integral_add (hi1.sub hi2) hi3,
      intervalIntegral.integral_sub hi1 hi2]
    have he1 : (∫ x in (0 : ℝ)..1, ((riemannZeta 4).re / 4) / (1 + x)) =
        (riemannZeta 4).re / 4 * Real.log 2 := by
      have heq : (fun x : ℝ ↦ ((riemannZeta 4).re / 4) / (1 + x)) =
          fun x ↦ ((riemannZeta 4).re / 4) * (1 / (1 + x)) := by ext x; ring
      rw [heq, intervalIntegral.integral_const_mul, integral_one_div_one_add]
    rw [he1, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_log_one_add_div_one_add, integral_polylog_four_neg_div_one_add,
      integral_log_one_add_mul_polylog_three_neg_div_one_add,
      integral_polylog_two_neg_sq_div_one_add]
    ring
  have hsum_c : Summable (fun n : ℕ ↦ skewHarmonic (n + 1) * c n) := by
    refine summable_of_sum_range_le (c := ∫ x in Ioo (0 : ℝ) 1, g x)
      (fun n ↦ mul_nonneg (skewHarmonic_nonneg (n + 1)) (hc_nn n)) fun N ↦ ?_
    have hsum_eq : (∑ n ∈ Finset.range N, skewHarmonic (n + 1) * c n) =
        ∫ x in Ioo (0 : ℝ) 1, ∑ n ∈ Finset.range N, F n x := by
      rw [integral_finsetSum _ (fun n _ ↦ hF_int n)]
      exact Finset.sum_congr rfl fun n _ ↦ (hF_eval n).symm
    rw [hsum_eq]
    refine setIntegral_mono_on (integrable_finsetSum _ fun n _ ↦ hF_int n) hg_int
      measurableSet_Ioo fun x hx ↦ ?_
    have hs := hF_sum x hx
    change ∑ n ∈ Finset.range N, F n x ≤ g x
    rw [← hs.tsum_eq]
    exact hs.summable.sum_le_tsum (Finset.range N) fun n _ ↦ hF_nn n x hx
  have hsum_norm : Summable (fun n : ℕ ↦ ∫ x in Ioo (0 : ℝ) 1, ‖F n x‖) :=
    hsum_c.congr fun n ↦ by
      rw [setIntegral_congr_fun measurableSet_Ioo (fun x hx ↦ Real.norm_of_nonneg (hF_nn n x hx)),
        hF_eval n]
  have htsum_eq : (∑' n : ℕ, skewHarmonic (n + 1) * c n) = ∫ x in Ioo (0 : ℝ) 1, g x := by
    simp_rw [← hF_eval]
    rw [integral_tsum_of_summable_integral_norm hF_int hsum_norm]
    exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ (hF_sum x hx).tsum_eq
  rw [hg_eval] at htsum_eq
  refine (htsum_eq ▸ hsum_c.hasSum).congr_fun fun n ↦ ?_
  dsimp only [c]
  ring

/-- Closed-form `tsum` evaluation of the skew-harmonic series weighted by the $\zeta(3)$ tail. -/
theorem tsum_skewHarmonic_div_mul_zeta_three_tail :
    (∑' n : ℕ, skewHarmonic (n + 1) / ((n : ℝ) + 1) *
      ((riemannZeta 3).re - genHarmonic (n + 1) 3)) =
      193 / 64 * (riemannZeta 5).re -
        5 / 16 * (riemannZeta 2).re * (riemannZeta 3).re -
        Real.log 2 ^ 5 / 15 + 1 / 3 * Real.log 2 ^ 3 * (riemannZeta 2).re -
        15 / 16 * Real.log 2 * (riemannZeta 4).re -
        2 * Real.log 2 * polylog 4 (1 / 2) - 2 * polylog 5 (1 / 2) :=
  hasSum_skewHarmonic_div_mul_zeta_three_tail.tsum_eq

end Papers.arxiv_2304_11614
