/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shekhar Suman, "On irrationality of Euler's
   constant and related asymptotic formulas", arXiv:2312.00295 (v1),
   https://arxiv.org/abs/2312.00295. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00295.Defs

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Beta Integral Representations of Sondow's Double Integral for `arXiv:2312.00295v1`

This module proves Lemma 2 (Equation `(25)`), Equation `(10)`, and the upper bound
`I_n ≤ 1 / n` for Sondow's double integral `I_n` in Shekhar Suman, *On irrationality of Euler's
constant and related asymptotic formulas* (`arXiv:2312.00295v1`).

## Main declarations

* `Papers.arxiv_2312_00295.sondowIntegral_nonneg`: non-negativity `0 ≤ I_n` for all `n`.
* `Papers.arxiv_2312_00295.hasSum_integral_realBeta_sq`: summability of
  `∫_0^∞ B(t + n + k + 1, n + 1)^2 dt` to `I_n` for `1 ≤ n`.
* `Papers.arxiv_2312_00295.sondowIntegral_eq_tsum_integral_beta_sq`: Lemma 2 (Equation `(25)`),
  expressing `I_n` as `∑_{k=1}^∞ ∫_0^∞ B(x + n + k, n + 1)^2 dx`.
* `Papers.arxiv_2312_00295.sondowIntegral_eq_tsum_integral_factorial_div_sq`: Equation `(10)`,
  expressing `I_n` as `∑_{v=n+1}^∞ ∫_v^∞ (n! / (x (x + 1) ... (x + n)))^2 dx`.
* `Papers.arxiv_2312_00295.sondowIntegral_le_inv`: upper bound `I_n ≤ 1 / n` for `1 ≤ n`.

## Source correspondence

* `main.tex` lines 64–66 (Section 2, equation `(10)`).
* `main.tex` lines 117–120 (Section 2, Lemma 2, equation `(25)`).

## Formalization Notes

None for the results formalized in this module.
-/

public section

open scoped BigOperators ENNReal Nat

open MeasureTheory Set

namespace Papers.arxiv_2312_00295

private lemma mul_lt_one_of_Ioo {x y : ℝ} (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1) :
    x * y < 1 := by
  calc
    x * y < 1 * y := mul_lt_mul_of_pos_right hx1 hy0
    _ = y := one_mul y
    _ < 1 := hy1

private lemma sondowIntegrand_nonneg {n : ℕ} {p : ℝ × ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) : 0 ≤ sondowIntegrand n p := by
  rw [sondowIntegrand_def]
  rcases hp with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  have h1x : 0 < 1 - p.1 := sub_pos.mpr hx1
  have h1y : 0 < 1 - p.2 := sub_pos.mpr hy1
  have hxy0 : 0 < p.1 * p.2 := mul_pos hx0 hy0
  have hxy1 : p.1 * p.2 < 1 := mul_lt_one_of_Ioo hx1 hy0 hy1
  have hlog : Real.log (p.1 * p.2) < 0 := Real.log_neg hxy0 hxy1
  refine div_nonneg (pow_nonneg (by positivity) n) ?_
  exact mul_nonneg (sub_nonneg.mpr hxy1.le) (neg_nonneg.mpr hlog.le)

/-- Non-negativity of Sondow's double integral `I_n` for every `n`. -/
theorem sondowIntegral_nonneg (n : ℕ) : 0 ≤ sondowIntegral n := by
  rw [sondowIntegral_def]
  exact setIntegral_nonneg (measurableSet_Ioo.prod measurableSet_Ioo)
    fun _ hp ↦ sondowIntegrand_nonneg hp

private lemma realBeta_nat_add_one_pos {u : ℝ} (hu : 0 < u) (n : ℕ) :
    0 < realBeta u (n + 1) := by
  rw [realBeta_nat_add_one_right hu n]
  refine div_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) ?_
  refine Finset.prod_pos fun j _ ↦ ?_
  positivity

private lemma beta_complex_integrand_eq {u : ℝ} (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (x : ℂ) ^ ((u : ℂ) - 1) * (1 - (x : ℂ)) ^ ((((n + 1 : ℕ) : ℝ) : ℂ) - 1) =
      ((x ^ (u - 1) * (1 - x) ^ n : ℝ) : ℂ) := by
  have hx0 : 0 ≤ x := hx.1.le
  have hu_cast : ((u - 1 : ℝ) : ℂ) = (u : ℂ) - 1 := by push_cast; rfl
  have hn_cast : (((n + 1 : ℕ) : ℝ) : ℂ) - 1 = (n : ℂ) := by push_cast; ring
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hx0 (u - 1), hu_cast, Complex.ofReal_pow,
    hn_cast, Complex.cpow_natCast]
  push_cast
  rfl

private lemma realBeta_nat_add_one_eq_setIntegral (u : ℝ) (n : ℕ) :
    realBeta u (n + 1) = ∫ x in Ioo (0 : ℝ) 1, x ^ (u - 1) * (1 - x) ^ n := by
  rw [realBeta_def, Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  have hcongr : EqOn
      (fun x : ℝ ↦ (x : ℂ) ^ ((u : ℂ) - 1) * (1 - (x : ℂ)) ^ ((((n + 1 : ℕ) : ℝ) : ℂ) - 1))
      (fun x : ℝ ↦ ((x ^ (u - 1) * (1 - x) ^ n : ℝ) : ℂ)) (Ioo (0 : ℝ) 1) :=
    fun _ hx ↦ beta_complex_integrand_eq n hx
  have hcast : ((n : ℝ) + 1 : ℝ) = ((n + 1 : ℕ) : ℝ) := by push_cast; rfl
  rw [hcast, setIntegral_congr_fun measurableSet_Ioo hcongr]
  simpa using congrArg Complex.re
    (integral_ofReal (𝕜 := ℂ) (f := fun x : ℝ ↦ x ^ (u - 1) * (1 - x) ^ n)
      (μ := volume.restrict (Ioo (0 : ℝ) 1)))

private lemma integrableOn_beta_Ioo {u : ℝ} (hu : 0 < u) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ (u - 1) * (1 - x) ^ n) (Ioo (0 : ℝ) 1) := by
  have hu' : 0 < (u : ℂ).re := by simpa using hu
  have hv' : 0 < (((n + 1 : ℕ) : ℝ) : ℂ).re := by
    norm_cast
    exact Nat.succ_pos n
  have hconv := Complex.betaIntegral_convergent hu' hv'
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hconv
  have hre : IntegrableOn
      (fun x : ℝ ↦ ((x : ℂ) ^ ((u : ℂ) - 1) *
        (1 - (x : ℂ)) ^ ((((n + 1 : ℕ) : ℝ) : ℂ) - 1)).re)
      (Ioo (0 : ℝ) 1) :=
    Complex.reCLM.integrable_comp hconv
  refine hre.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
  dsimp only
  rw [beta_complex_integrand_eq n hx, Complex.ofReal_re]

private lemma ofReal_realBeta_nat_add_one {u : ℝ} (hu : 0 < u) (n : ℕ) :
    ENNReal.ofReal (realBeta u (n + 1)) =
      ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (u - 1) * (1 - x) ^ n) := by
  rw [realBeta_nat_add_one_eq_setIntegral u n]
  refine ofReal_integral_eq_lintegral_ofReal (integrableOn_beta_Ioo hu n) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact mul_nonneg (Real.rpow_nonneg hx.1.le _) (pow_nonneg (sub_nonneg.mpr hx.2.le) n)

private lemma ofReal_inv_neg_log_eq_lintegral {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ENNReal.ofReal ((-Real.log r)⁻¹) = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (r ^ t) := by
  set b : ℝ := -Real.log r
  have hb : 0 < b := neg_pos.mpr (Real.log_neg hr0 hr1)
  have hint_eq : (-Real.log r)⁻¹ = ∫ t in Ioi (0 : ℝ), r ^ t := by
    have hgamma := integral_exp_neg_mul_rpow zero_lt_one hb
    have hg2 : Real.Gamma (1 / (1 : ℝ) + 1) = 1 := by
      norm_num
    have hb1 : b ^ (-1 / (1 : ℝ)) = (-Real.log r)⁻¹ := by
      rw [show (-1 / (1 : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
    rw [hg2, mul_one, hb1] at hgamma
    rw [← hgamma]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [Real.rpow_def_of_pos hr0, Real.rpow_one]
    congr 1
    simp [b, mul_comm]
  have hint_int : IntegrableOn (fun t : ℝ ↦ r ^ t) (Ioi (0 : ℝ)) := by
    have hexp : IntegrableOn (fun t : ℝ ↦ Real.exp (-b * t)) (Ioi (0 : ℝ)) :=
      exp_neg_integrableOn_Ioi 0 hb
    refine hexp.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_def_of_pos hr0]
    congr 1
    simp [b, mul_comm]
  rw [hint_eq]
  refine ofReal_integral_eq_lintegral_ofReal hint_int ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  exact Real.rpow_nonneg hr0.le t

private lemma ofReal_inv_one_sub_eq_tsum {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ENNReal.ofReal ((1 - r)⁻¹) = ∑' k : ℕ, ENNReal.ofReal (r ^ k) := by
  have hgeom := hasSum_geometric_of_lt_one hr0 hr1
  rw [← hgeom.tsum_eq]
  exact ENNReal.ofReal_tsum_of_nonneg (fun k ↦ pow_nonneg hr0 k) hgeom.summable

private lemma ofReal_sondowIntegrand_eq_tsum_lintegral (n : ℕ) {p : ℝ × ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    ENNReal.ofReal (sondowIntegrand n p) =
      ∑' k : ℕ, ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal ((p.1 ^ (t + (n : ℝ) + (k : ℝ)) * (1 - p.1) ^ n) *
          (p.2 ^ (t + (n : ℝ) + (k : ℝ)) * (1 - p.2) ^ n)) := by
  rcases hp with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
  have hxy0 : 0 < p.1 * p.2 := mul_pos hx0 hy0
  have hxy1 : p.1 * p.2 < 1 := mul_lt_one_of_Ioo hx1 hy0 hy1
  have hnum_nn : 0 ≤ (p.1 * (1 - p.1) * p.2 * (1 - p.2)) ^ n := by
    have h1 : 0 < 1 - p.1 := sub_pos.mpr hx1
    have h2 : 0 < 1 - p.2 := sub_pos.mpr hy1
    positivity
  have h1xy_nn : 0 ≤ (1 - p.1 * p.2)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hxy1.le)
  have hlog_nn : 0 ≤ (-Real.log (p.1 * p.2))⁻¹ :=
    inv_nonneg.mpr (neg_nonneg.mpr (Real.log_neg hxy0 hxy1).le)
  rw [sondowIntegrand_def, div_eq_mul_inv, mul_inv, ← mul_assoc,
    ENNReal.ofReal_mul (mul_nonneg hnum_nn h1xy_nn), ENNReal.ofReal_mul hnum_nn,
    ofReal_inv_one_sub_eq_tsum hxy0.le hxy1, ofReal_inv_neg_log_eq_lintegral hxy0 hxy1,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun k ↦ ?_
  have hmeas_t : Measurable (fun t : ℝ ↦ ENNReal.ofReal ((p.1 * p.2) ^ t)) := by
    fun_prop
  rw [← lintegral_const_mul _ hmeas_t]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have hr_nn : 0 ≤ (p.1 * p.2) ^ t := Real.rpow_nonneg hxy0.le t
  have hk_nn : 0 ≤ (p.1 * p.2) ^ k := pow_nonneg hxy0.le k
  rw [← ENNReal.ofReal_mul hnum_nn, ← ENNReal.ofReal_mul (mul_nonneg hnum_nn hk_nn)]
  congr 1
  rw [Real.mul_rpow hx0.le hy0.le, mul_pow (p.1 * (1 - p.1) * p.2) (1 - p.2) n,
    mul_pow (p.1 * (1 - p.1)) p.2 n, mul_pow p.1 (1 - p.1) n, mul_pow p.1 p.2 k,
    Real.rpow_add hx0, Real.rpow_add hx0, Real.rpow_add hy0, Real.rpow_add hy0,
    Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]
  ring

private lemma measurable_beta_factor (n k : ℕ) :
    Measurable
      (fun q : ℝ × ℝ ↦ ENNReal.ofReal (q.2 ^ (q.1 + (n : ℝ) + (k : ℝ)) * (1 - q.2) ^ n)) := by
  fun_prop

private lemma measurable_prod_integrand (n k : ℕ) :
    Measurable (fun z : (ℝ × ℝ) × ℝ ↦
      ENNReal.ofReal ((z.1.1 ^ (z.2 + (n : ℝ) + (k : ℝ)) * (1 - z.1.1) ^ n) *
        (z.1.2 ^ (z.2 + (n : ℝ) + (k : ℝ)) * (1 - z.1.2) ^ n))) := by
  fun_prop

private lemma lintegral_sondowIntegrand_eq_tsum (n : ℕ) :
    ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, ENNReal.ofReal (sondowIntegrand n p) =
      ∑' k : ℕ, ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal ((realBeta (t + (n : ℝ) + ((k + 1 : ℕ) : ℝ)) (n + 1)) ^ 2) := by
  have hs : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  rw [setLIntegral_congr_fun hs (fun _ hp ↦ ofReal_sondowIntegrand_eq_tsum_lintegral n hp)]
  rw [lintegral_tsum
    (fun k ↦ (Measurable.lintegral_prod_right' (measurable_prod_integrand n k)).aemeasurable)]
  refine tsum_congr fun k ↦ ?_
  rw [lintegral_lintegral_swap (measurable_prod_integrand n k).aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have hcongr : ∀ᵐ x : ℝ × ℝ ∂volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1),
      ENNReal.ofReal (((x, t).1.1 ^ ((x, t).2 + (n : ℝ) + (k : ℝ)) * (1 - (x, t).1.1) ^ n) *
        ((x, t).1.2 ^ ((x, t).2 + (n : ℝ) + (k : ℝ)) * (1 - (x, t).1.2) ^ n)) =
      ENNReal.ofReal (x.1 ^ (t + (n : ℝ) + (k : ℝ)) * (1 - x.1) ^ n) *
        ENNReal.ofReal (x.2 ^ (t + (n : ℝ) + (k : ℝ)) * (1 - x.2) ^ n) := by
    filter_upwards [ae_restrict_mem hs] with x hx
    exact ENNReal.ofReal_mul
      (mul_nonneg (Real.rpow_nonneg hx.1.1.le _) (pow_nonneg (sub_nonneg.mpr hx.1.2.le) n))
  rw [lintegral_congr_ae hcongr, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hf1 : AEMeasurable
      (fun x : ℝ ↦ ENNReal.ofReal (x ^ (t + (n : ℝ) + (k : ℝ)) * (1 - x) ^ n))
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((measurable_beta_factor n k).comp (measurable_const.prodMk measurable_id)).aemeasurable
  rw [lintegral_prod_mul hf1 hf1]
  have hu : 0 < t + (n : ℝ) + ((k + 1 : ℕ) : ℝ) := by
    have ht0 : 0 < t := ht
    positivity
  have hu_sub : t + (n : ℝ) + ((k + 1 : ℕ) : ℝ) - 1 = t + (n : ℝ) + (k : ℝ) := by
    push_cast
    ring
  have hbeta := ofReal_realBeta_nat_add_one hu n
  rw [hu_sub] at hbeta
  rw [← hbeta, sq, ENNReal.ofReal_mul (realBeta_nat_add_one_pos hu n).le]

private lemma factorial_mul_le_prod_range {u : ℝ} (hu : 0 < u) {n : ℕ} (hn : 1 ≤ n) :
    (n ! : ℝ) * (u * (u + 1)) ≤ ∏ j ∈ Finset.range (n + 1), (u + (j : ℝ)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Finset.prod_range_succ, Finset.prod_range_one]
    norm_num
  | succ m hm ih =>
    rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul, mul_assoc]
    have h1 : ((m + 1 : ℕ) : ℝ) ≤ u + ((m + 1 : ℕ) : ℝ) := le_add_of_nonneg_left hu.le
    have h2 : 0 ≤ (m ! : ℝ) * (u * (u + 1)) := by positivity
    calc
      ((m + 1 : ℕ) : ℝ) * ((m ! : ℝ) * (u * (u + 1)))
          ≤ (u + ((m + 1 : ℕ) : ℝ)) * ∏ j ∈ Finset.range (m + 1), (u + (j : ℝ)) :=
        mul_le_mul h1 ih h2 (by positivity)
      _ = (∏ j ∈ Finset.range (m + 1), (u + (j : ℝ))) * (u + ((m + 1 : ℕ) : ℝ)) :=
        mul_comm _ _

private lemma realBeta_nat_add_one_le {u : ℝ} (hu : 0 < u) {n : ℕ} (hn : 1 ≤ n) :
    realBeta u (n + 1) ≤ 1 / (u * (u + 1)) := by
  rw [realBeta_nat_add_one_right hu n]
  have hprod_pos : 0 < ∏ j ∈ Finset.range (n + 1), (u + (j : ℝ)) :=
    Finset.prod_pos fun j _ ↦ by positivity
  rw [div_le_div_iff₀ hprod_pos (by positivity), one_mul]
  exact factorial_mul_le_prod_range hu hn

private lemma setIntegral_Ioi_add_right (f : ℝ → ℝ) (a : ℝ) :
    ∫ t in Ioi (0 : ℝ), f (t + a) = ∫ x in Ioi a, f x := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  have hind :
      (Ioi (0 : ℝ)).indicator (fun t ↦ f (t + a)) = fun t ↦ (Ioi a).indicator f (t + a) := by
    ext t
    simp only [indicator, mem_Ioi]
    split_ifs with h1 h2 h2
    · rfl
    · linarith
    · linarith
    · rfl
  rw [hind, integral_add_right_eq_self]

private lemma integrableOn_Ioi_add_inv_sq {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ (t + a)⁻¹ ^ 2) (Ioi (0 : ℝ)) := by
  have hint : IntegrableOn (fun x : ℝ ↦ x ^ (-2 : ℝ)) (Ioi a) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) ha
  have hshift : IntegrableOn (fun t : ℝ ↦ (t + a) ^ (-2 : ℝ)) (Ioi (0 : ℝ)) := by
    rw [← integrable_indicator_iff measurableSet_Ioi] at hint ⊢
    have hind : (Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ (t + a) ^ (-2 : ℝ)) =
        fun t ↦ (Ioi a).indicator (fun x : ℝ ↦ x ^ (-2 : ℝ)) (t + a) := by
      ext t
      simp only [indicator, mem_Ioi]
      split_ifs with h1 h2 h2 <;> [rfl; linarith; linarith; rfl]
    rw [hind]
    exact hint.comp_add_right a
  refine hshift.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  dsimp only
  have hpos : 0 < t + a := add_pos ht ha
  rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hpos.le, Real.rpow_two, inv_pow]

private lemma integral_Ioi_add_inv_sq {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), (t + a)⁻¹ ^ 2 = a⁻¹ := by
  rw [setIntegral_Ioi_add_right (fun x : ℝ ↦ x⁻¹ ^ 2) a]
  have hcongr : EqOn (fun x : ℝ ↦ x⁻¹ ^ 2) (fun x : ℝ ↦ x ^ (-2 : ℝ)) (Ioi a) := by
    intro x hx
    dsimp only
    have hx0 : 0 < x := ha.trans hx
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hx0.le, Real.rpow_two, inv_pow]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha]
  norm_num
  rw [Real.rpow_neg_one]

private lemma beta_term_integrable_and_le {n k : ℕ} (hn : 1 ≤ n) :
    IntegrableOn (fun t : ℝ ↦ (realBeta (t + (n : ℝ) + ((k + 1 : ℕ) : ℝ)) (n + 1)) ^ 2)
      (Ioi (0 : ℝ)) ∧
    ∫ t in Ioi (0 : ℝ), (realBeta (t + (n : ℝ) + ((k + 1 : ℕ) : ℝ)) (n + 1)) ^ 2 ≤
      1 / ((n + k : ℝ) * (n + k + 1 : ℝ)) := by
  set a : ℝ := ((n + k + 1 : ℕ) : ℝ)
  have ha : 0 < a := Nat.cast_pos.mpr (by omega)
  have ha_eq : ∀ t : ℝ, t + (n : ℝ) + ((k + 1 : ℕ) : ℝ) = t + a := by
    intro t
    simp only [a, Nat.cast_add, Nat.cast_one]
    ring
  simp_rw [ha_eq]
  have hdom : ∀ t ∈ Ioi (0 : ℝ),
      (realBeta (t + a) (n + 1)) ^ 2 ≤ a⁻¹ ^ 2 * (t + a)⁻¹ ^ 2 := by
    intro t ht
    have ht0 : 0 < t := ht
    have hta : 0 < t + a := add_pos ht0 ha
    have hle1 : realBeta (t + a) (n + 1) ≤ 1 / ((t + a) * (t + a + 1)) :=
      realBeta_nat_add_one_le hta hn
    have hle2 : 1 / ((t + a) * (t + a + 1)) ≤ a⁻¹ * (t + a)⁻¹ := by
      rw [one_div, mul_inv, mul_comm (t + a)⁻¹]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ ha (by linarith)) (inv_nonneg.mpr hta.le)
    calc
      (realBeta (t + a) (n + 1)) ^ 2
          ≤ (a⁻¹ * (t + a)⁻¹) ^ 2 :=
        pow_le_pow_left₀ (realBeta_nat_add_one_pos hta n).le (hle1.trans hle2) 2
      _ = a⁻¹ ^ 2 * (t + a)⁻¹ ^ 2 := mul_pow _ _ 2
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (realBeta (t + a) (n + 1)) ^ 2)
      (volume.restrict (Ioi (0 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
    have hta : 0 < t + a := add_pos ht ha
    have hcongr : EqOn (fun s : ℝ ↦ (realBeta (s + a) (n + 1)) ^ 2)
        (fun s : ℝ ↦ ((n ! : ℝ) / ∏ j ∈ Finset.range (n + 1), (s + a + (j : ℝ))) ^ 2)
        (Ioi (0 : ℝ)) := by
      intro s hs
      dsimp only
      rw [realBeta_nat_add_one_right (add_pos hs ha) n]
    refine ContinuousWithinAt.congr ?_ (fun s hs ↦ hcongr hs) (hcongr ht)
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.pow ?_ 2
    refine ContinuousAt.div continuousAt_const ?_ ?_
    · fun_prop
    · exact (Finset.prod_pos fun j _ ↦ by positivity).ne'
  have hint : IntegrableOn (fun t : ℝ ↦ (realBeta (t + a) (n + 1)) ^ 2) (Ioi (0 : ℝ)) := by
    refine ((integrableOn_Ioi_add_inv_sq ha).const_mul (a⁻¹ ^ 2)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hdom t ht
  refine ⟨hint, ?_⟩
  have hmono : ∫ t in Ioi (0 : ℝ), (realBeta (t + a) (n + 1)) ^ 2 ≤
      ∫ t in Ioi (0 : ℝ), a⁻¹ ^ 2 * (t + a)⁻¹ ^ 2 := by
    refine setIntegral_mono_on hint ((integrableOn_Ioi_add_inv_sq ha).const_mul _)
      measurableSet_Ioi hdom
  rw [integral_const_mul, integral_Ioi_add_inv_sq ha] at hmono
  have ha_ge2 : (2 : ℝ) ≤ a := by
    change (2 : ℝ) ≤ ((n + k + 1 : ℕ) : ℝ)
    exact_mod_cast (by omega : 2 ≤ n + k + 1)
  have hcub : a⁻¹ ^ 2 * a⁻¹ ≤ 1 / ((n + k : ℝ) * (n + k + 1 : ℝ)) := by
    have ha_sub : (n + k : ℝ) = a - 1 := by
      simp only [a, Nat.cast_add, Nat.cast_one]
      ring
    rw [ha_sub, sub_add_cancel]
    have hpos1 : 0 < (a - 1) * a := by nlinarith
    have hpos2 : 0 < a ^ 3 := by positivity
    rw [show a⁻¹ ^ 2 * a⁻¹ = 1 / a ^ 3 by ring, div_le_div_iff₀ hpos2 hpos1]
    nlinarith
  exact hmono.trans hcub

private lemma hasSum_telescoping_inv {n : ℕ} (hn : 1 ≤ n) :
    HasSum (fun k : ℕ ↦ 1 / ((n + k : ℝ) * (n + k + 1 : ℝ))) (1 / (n : ℝ)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ by positivity)]
  have hsum : ∀ N : ℕ, (∑ k ∈ Finset.range N, 1 / ((n + k : ℝ) * (n + k + 1 : ℝ))) =
      1 / (n : ℝ) - 1 / ((n + N : ℕ) : ℝ) := by
    intro N
    induction N with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hm1 : (n + m : ℝ) ≠ 0 := by positivity
      have hm2 : (n + m + 1 : ℝ) ≠ 0 := by positivity
      simp only [Nat.cast_add, Nat.cast_one]
      field_simp [hm1, hm2]
      ring
  simp_rw [hsum]
  have htend : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((n + N : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun N : ℕ ↦ ((n + N : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono (fun N ↦ ?_) tendsto_natCast_atTop_atTop
      exact_mod_cast (by omega : N ≤ n + N)
    exact tendsto_const_nhds.div_atTop h1
  simpa using tendsto_const_nhds.sub htend

private lemma summable_and_tsum_le_inv {n : ℕ} (hn : 1 ≤ n) :
    Summable (fun k : ℕ ↦
      ∫ t in Ioi (0 : ℝ), (realBeta (t + (n : ℝ) + ((k + 1 : ℕ) : ℝ)) (n + 1)) ^ 2) ∧
    (∑' k : ℕ,
      ∫ t in Ioi (0 : ℝ), (realBeta (t + (n : ℝ) + ((k + 1 : ℕ) : ℝ)) (n + 1)) ^ 2) ≤
      1 / (n : ℝ) := by
  have htel := hasSum_telescoping_inv hn
  have hnonneg : ∀ k : ℕ, 0 ≤
      ∫ t in Ioi (0 : ℝ), (realBeta (t + (n : ℝ) + ((k + 1 : ℕ) : ℝ)) (n + 1)) ^ 2 :=
    fun k ↦ setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ sq_nonneg _
  have hle : ∀ k : ℕ,
      (∫ t in Ioi (0 : ℝ), (realBeta (t + (n : ℝ) + ((k + 1 : ℕ) : ℝ)) (n + 1)) ^ 2) ≤
        1 / ((n + k : ℝ) * (n + k + 1 : ℝ)) :=
    fun k ↦ (beta_term_integrable_and_le hn).2
  have hsum : Summable (fun k : ℕ ↦
      ∫ t in Ioi (0 : ℝ), (realBeta (t + (n : ℝ) + ((k + 1 : ℕ) : ℝ)) (n + 1)) ^ 2) :=
    Summable.of_nonneg_of_le hnonneg hle htel.summable
  refine ⟨hsum, ?_⟩
  rw [← htel.tsum_eq]
  exact hsum.tsum_le_tsum hle htel.summable

private lemma integrableOn_sondowIntegrand {n : ℕ} (hn : 1 ≤ n) :
    IntegrableOn (sondowIntegrand n) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
  have hs : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have hmeas : AEStronglyMeasurable (sondowIntegrand n)
      (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) := by
    refine ContinuousOn.aestronglyMeasurable (fun p hp ↦ ?_) hs
    have hcongr : EqOn (sondowIntegrand n)
        (fun q : ℝ × ℝ ↦ ((q.1 * (1 - q.1) * q.2 * (1 - q.2)) ^ n) /
          ((1 - q.1 * q.2) * (-Real.log (q.1 * q.2))))
        (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :=
      fun q _ ↦ sondowIntegrand_def n q
    refine ContinuousWithinAt.congr ?_ (fun q hq ↦ hcongr hq) (hcongr hp)
    rcases hp with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    have hxy0 : 0 < p.1 * p.2 := mul_pos hx0 hy0
    have hxy1 : p.1 * p.2 < 1 := mul_lt_one_of_Ioo hx1 hy0 hy1
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.div ?_ ?_ ?_
    · fun_prop
    · refine ContinuousAt.mul (by fun_prop) (ContinuousAt.neg ?_)
      exact (Real.continuousAt_log hxy0.ne').comp (f := fun q : ℝ × ℝ ↦ q.1 * q.2)
        (continuousAt_fst.mul continuousAt_snd)
    · exact mul_ne_zero (sub_ne_zero.mpr hxy1.ne') (neg_ne_zero.mpr (Real.log_neg hxy0 hxy1).ne)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)] sondowIntegrand n := by
    filter_upwards [ae_restrict_mem hs] with p hp
    exact sondowIntegrand_nonneg hp
  refine ⟨hmeas, (hasFiniteIntegral_iff_ofReal hnn).mpr ?_⟩
  rw [lintegral_sondowIntegrand_eq_tsum n]
  obtain ⟨hsum, _⟩ := summable_and_tsum_le_inv hn
  have hterm : ∀ k : ℕ,
      (∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal ((realBeta (t + (n : ℝ) + ((k + 1 : ℕ) : ℝ)) (n + 1)) ^ 2)) =
      ENNReal.ofReal
        (∫ t in Ioi (0 : ℝ), (realBeta (t + (n : ℝ) + ((k + 1 : ℕ) : ℝ)) (n + 1)) ^ 2) := by
    intro k
    refine (ofReal_integral_eq_lintegral_ofReal (beta_term_integrable_and_le hn).1 ?_).symm
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with _ _
    exact sq_nonneg _
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun k ↦ setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ sq_nonneg _) hsum]
  exact ENNReal.ofReal_lt_top

/-- Lemma 2 (Equation `(25)`): for `1 ≤ n`, Sondow's double integral `I_n` equals the series
`∑_{k=0}^∞ ∫_0^∞ B(t + n + k + 1, n + 1)^2 dt`. -/
theorem sondowIntegral_eq_tsum_integral_beta_sq {n : ℕ} (hn : 1 ≤ n) :
    sondowIntegral n =
      ∑' k : ℕ, ∫ t in Ioi (0 : ℝ), (realBeta (t + (n : ℝ) + ((k + 1 : ℕ) : ℝ)) (n + 1)) ^ 2 := by
  have hs : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)] sondowIntegrand n := by
    filter_upwards [ae_restrict_mem hs] with p hp
    exact sondowIntegrand_nonneg hp
  have hofReal : ENNReal.ofReal (sondowIntegral n) =
      ENNReal.ofReal (∑' k : ℕ,
        ∫ t in Ioi (0 : ℝ), (realBeta (t + (n : ℝ) + ((k + 1 : ℕ) : ℝ)) (n + 1)) ^ 2) := by
    rw [sondowIntegral_def,
      ofReal_integral_eq_lintegral_ofReal (integrableOn_sondowIntegrand hn) hnn,
      lintegral_sondowIntegrand_eq_tsum n]
    have hterm : ∀ k : ℕ,
        (∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal ((realBeta (t + (n : ℝ) + ((k + 1 : ℕ) : ℝ)) (n + 1)) ^ 2)) =
        ENNReal.ofReal
          (∫ t in Ioi (0 : ℝ), (realBeta (t + (n : ℝ) + ((k + 1 : ℕ) : ℝ)) (n + 1)) ^ 2) := by
      intro k
      refine (ofReal_integral_eq_lintegral_ofReal (beta_term_integrable_and_le hn).1 ?_).symm
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with _ _
      exact sq_nonneg _
    simp_rw [hterm]
    obtain ⟨hsum, _⟩ := summable_and_tsum_le_inv hn
    exact (ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ sq_nonneg _) hsum).symm
  obtain ⟨hsum, _⟩ := summable_and_tsum_le_inv hn
  have htsum_nn : 0 ≤ ∑' k : ℕ,
      ∫ t in Ioi (0 : ℝ), (realBeta (t + (n : ℝ) + ((k + 1 : ℕ) : ℝ)) (n + 1)) ^ 2 :=
    tsum_nonneg fun k ↦ setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ sq_nonneg _
  exact (ENNReal.ofReal_eq_ofReal_iff (sondowIntegral_nonneg n) htsum_nn).mp hofReal

/-- Summability version of Lemma 2: the sequence of integrals
`∫_0^∞ B(t + n + k + 1, n + 1)^2 dt` has sum `I_n` for `1 ≤ n`. -/
theorem hasSum_integral_realBeta_sq {n : ℕ} (hn : 1 ≤ n) :
    HasSum
      (fun k : ℕ ↦ ∫ t in Ioi (0 : ℝ), (realBeta (t + (n : ℝ) + ((k + 1 : ℕ) : ℝ)) (n + 1)) ^ 2)
      (sondowIntegral n) := by
  rw [sondowIntegral_eq_tsum_integral_beta_sq hn]
  exact (summable_and_tsum_le_inv hn).1.hasSum

/-- Equation `(10)`: for `1 ≤ n`, Sondow's double integral `I_n` equals
`∑_{k=0}^∞ ∫_{n+k+1}^∞ (n! / ∏_{j=0}^n (x + j))^2 dx`. -/
theorem sondowIntegral_eq_tsum_integral_factorial_div_sq {n : ℕ} (hn : 1 ≤ n) :
    sondowIntegral n =
      ∑' k : ℕ, ∫ x in Ioi (((n + k + 1 : ℕ) : ℝ)),
        ((n ! : ℝ) / ∏ j ∈ Finset.range (n + 1), (x + (j : ℝ))) ^ 2 := by
  rw [sondowIntegral_eq_tsum_integral_beta_sq hn]
  refine tsum_congr fun k ↦ ?_
  set a : ℝ := ((n + k + 1 : ℕ) : ℝ)
  have ha : 0 < a := Nat.cast_pos.mpr (by omega)
  have ha_eq : ∀ t : ℝ, t + (n : ℝ) + ((k + 1 : ℕ) : ℝ) = t + a := by
    intro t
    simp only [a, Nat.cast_add, Nat.cast_one]
    ring
  simp_rw [ha_eq]
  rw [setIntegral_Ioi_add_right (fun x : ℝ ↦ (realBeta x (n + 1)) ^ 2) a]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [realBeta_nat_add_one_right (ha.trans hx) n]

/-- Upper bound `I_n ≤ 1 / n` for all `1 ≤ n`. -/
theorem sondowIntegral_le_inv {n : ℕ} (hn : 1 ≤ n) : sondowIntegral n ≤ 1 / (n : ℝ) := by
  rw [sondowIntegral_eq_tsum_integral_beta_sq hn]
  exact (summable_and_tsum_le_inv hn).2

end Papers.arxiv_2312_00295
