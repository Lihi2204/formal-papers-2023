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

public import PaperLib.NumberTheory.MultipleZeta.ArakawaKaneko
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.Harmonic.EulerSum
import PaperLib.NumberTheory.Harmonic.OddEulerSum
import PaperLib.NumberTheory.Harmonic.OddHarmonic
import PaperLib.NumberTheory.Harmonic.QuadraticEulerSum
import PaperLib.NumberTheory.Harmonic.SkewHarmonic
import PaperLib.NumberTheory.MultipleZeta.Dilogarithm
import PaperLib.NumberTheory.MultipleZeta.Trilogarithm
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Papers.arxiv_2304_11614.LogMomentSeries
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Legendre Chi Reflection and Mixed-Parity Dilogarithm Integrals

This module evaluates the symmetric/antisymmetric dilogarithm logarithmic integrals `E_+`,
`J_\chi`, and `K - E_- / 4` on `(0, 1)` used in the proof of Vălean's weight-five integral,
proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2304_11614

open Filter Topology Set MeasureTheory Harmonic MultipleZeta

private lemma abs_lt_one_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : |x| < 1 :=
  abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩

/-! ### Even Dilogarithm Integral `E_+` -/

/-- Integrability and closed-form evaluation of the symmetric dilogarithm moment
`\int_0^1 \frac{\log(1 - x^2)^2 (\mathrm{Li}_2(x) + \mathrm{Li}_2(-x))}{x}\,dx`. -/
theorem integrableOn_and_integral_E_plus :
    IntegrableOn (fun x : ℝ ↦ Real.log (1 - x ^ 2) ^ 2 * (polylog 2 x + polylog 2 (-x)) / x)
      (Ioo 0 1) ∧
    (∫ x in Ioo (0 : ℝ) 1, Real.log (1 - x ^ 2) ^ 2 * (polylog 2 x + polylog 2 (-x)) / x) =
      1 / 2 * (riemannZeta 2).re * (riemannZeta 3).re - 1 / 4 * (riemannZeta 5).re := by
  have himg : (fun x : ℝ ↦ x ^ 2) '' Ioo (0 : ℝ) 1 = Ioo 0 1 := by
    ext w; simp only [mem_image, mem_Ioo]
    exact ⟨fun ⟨x, ⟨hx0, _⟩, h⟩ ↦ h ▸ ⟨sq_pos_of_pos hx0, by nlinarith⟩,
      fun ⟨hw0, hw1⟩ ↦ ⟨Real.sqrt w, ⟨Real.sqrt_pos.mpr hw0,
        Real.sqrt_one ▸ Real.sqrt_lt_sqrt hw0.le hw1⟩, Real.sq_sqrt hw0.le⟩⟩
  obtain ⟨hint_ia, hev_ia⟩ := integrableOn_and_integral_log_one_sub_sq_mul_polylog_two_div
  obtain ⟨hiff, hev⟩ := integrableOn_and_integral_image_iff (fun x ↦ 2 * x)
    (fun y ↦ (1 / 4 : ℝ) * (Real.log (1 - y) ^ 2 * polylog 2 y / y))
    (fun x ↦ Real.log (1 - x ^ 2) ^ 2 * (polylog 2 x + polylog 2 (-x)) / x)
    measurableSet_Ioo himg (fun x _ ↦ ((hasDerivAt_pow 2 x).congr_deriv (by ring)).hasDerivWithinAt)
    (fun x hx y hy hxy ↦ by nlinarith [hx.1, hy.1]) (fun x hx ↦ by
      simp only [smul_eq_mul, abs_of_pos (mul_pos zero_lt_two hx.1),
        polylog_two_even (abs_lt_one_Ioo hx).le]
      field_simp [hx.1.ne']; ring)
  refine ⟨hiff.mp (hint_ia.const_mul (1 / 4 : ℝ)), hev.symm.trans ?_⟩
  rw [integral_const_mul, hev_ia]; ring

/-! ### Legendre Chi Reflection and Möbius Evaluation `J_\chi` -/

private lemma polylog_two_odd_mobius {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    (polylog 2 ((1 - y) / (1 + y)) - polylog 2 (-((1 - y) / (1 + y)))) +
      (polylog 2 y - polylog 2 (-y)) =
      Real.pi ^ 2 / 4 + Real.log y * Real.log ((1 + y) / (1 - y)) := by
  let g : ℝ → ℝ := fun t ↦ (polylog 2 ((1 - t) / (1 + t)) - polylog 2 (-((1 - t) / (1 + t)))) +
    (polylog 2 t - polylog 2 (-t)) - Real.log t * Real.log ((1 + t) / (1 - t))
  have hg_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g 0 t := fun t ht ↦ by
    have ht0 : t ≠ 0 := ht.1.ne'; have h1pt : 0 < 1 + t := by linarith [ht.1]
    have h1mt : 0 < 1 - t := by linarith [ht.2]
    set u : ℝ := (1 - t) / (1 + t) with hu_def
    have hu_pos : 0 < u := div_pos h1mt h1pt
    have hu_abs : |u| < 1 := abs_lt.mpr ⟨by linarith, (div_lt_one h1pt).mpr (by linarith [ht.1])⟩
    have hu_d : HasDerivAt (fun s : ℝ ↦ (1 - s) / (1 + s)) (-2 / (1 + t) ^ 2) t :=
      (((hasDerivAt_id' t).const_sub 1).div ((hasDerivAt_id' t).const_add 1)
        h1pt.ne').congr_deriv (by ring)
    have hd5 : HasDerivAt (fun s : ℝ ↦ Real.log s * Real.log ((1 + s) / (1 - s)))
        (t⁻¹ * Real.log ((1 + t) / (1 - t)) + Real.log t * ((1 + t)⁻¹ + (1 - t)⁻¹)) t := by
      have hdiv_eq : (fun s : ℝ ↦ Real.log ((1 + s) / (1 - s))) =ᶠ[𝓝 t]
          fun s : ℝ ↦ Real.log (1 + s) - Real.log (1 - s) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        exact Real.log_div (by linarith [hs.1]) (by linarith [hs.2])
      exact (Real.hasDerivAt_log ht0).mul (((((hasDerivAt_id' t).const_add 1).log
        h1pt.ne').sub (((hasDerivAt_id' t).const_sub 1).log h1mt.ne')).congr_deriv
        (by ring) |>.congr_of_eventuallyEq hdiv_eq)
    have hlog_u : -Real.log (1 - u) + Real.log (1 - -u) = -Real.log t := by
      rw [show 1 - u = 2 * t / (1 + t) by rw [hu_def]; field_simp [h1pt.ne']; ring,
        show 1 - -u = 2 / (1 + t) by rw [hu_def]; field_simp [h1pt.ne']; ring,
        Real.log_div (by positivity) h1pt.ne', Real.log_div two_ne_zero h1pt.ne',
        Real.log_mul two_ne_zero ht0]; ring
    refine ((((hasDerivAt_polylog_two hu_pos.ne' hu_abs).comp t hu_d).fun_sub
      ((hasDerivAt_polylog_two (neg_ne_zero.mpr hu_pos.ne') (by simpa using hu_abs)).comp t
        hu_d.fun_neg)).fun_add ((hasDerivAt_polylog_two ht0 (abs_lt_one_Ioo ht)).fun_sub
      ((hasDerivAt_polylog_two (neg_ne_zero.mpr ht0) (by simpa using abs_lt_one_Ioo ht)).comp t
        (hasDerivAt_id' t).fun_neg))).fun_sub hd5 |>.congr_deriv ?_
    rw [show (-Real.log (1 - u) / u) * (-2 / (1 + t) ^ 2) -
      (-Real.log (1 - -u) / -u) * -(-2 / (1 + t) ^ 2) =
      (-Real.log (1 - u) + Real.log (1 - -u)) * (-2 / (u * (1 + t) ^ 2)) by
        field_simp [hu_pos.ne', h1pt.ne']; ring,
      hlog_u, hu_def, Real.log_div h1pt.ne' h1mt.ne', show 1 - -t = 1 + t by ring]
    field_simp [ht0, h1pt.ne', h1mt.ne']; ring
  have hlim_c : Tendsto g (𝓝[<] 1) (𝓝 (g y)) := tendsto_const_nhds.congr' (by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    exact (isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u hu ↦ (hg_deriv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hg_deriv u hu).deriv) ht ⟨hy0, hy1⟩).symm)
  have hcont2 := continuousOn_polylog_of_two_le (k := 2) le_rfl
  have hl1 : Tendsto (fun t : ℝ ↦ polylog 2 ((1 - t) / (1 + t)) -
      polylog 2 (-((1 - t) / (1 + t)))) (𝓝[<] 1) (𝓝 0) := by
    have h0 := hcont2.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num : (0 : ℝ) < 1))
    have hu : Tendsto (fun t : ℝ ↦ (1 - t) / (1 + t)) (𝓝[<] 1) (𝓝 0) :=
      (((continuous_const.sub continuous_id').continuousAt.div
        (continuous_const.add continuous_id').continuousAt (by norm_num)).tendsto.mono_left
        nhdsWithin_le_nhds).trans (by simp)
    simpa [polylog_zero_right] using
      (h0.tendsto.comp hu).sub (h0.tendsto.comp (by simpa using hu.neg))
  have hl2 : Tendsto (fun t : ℝ ↦ polylog 2 t - polylog 2 (-t)) (𝓝[<] 1)
      (𝓝 (Real.pi ^ 2 / 4)) := by
    have h1 := (hcont2 1 ⟨by norm_num, le_rfl⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuous_id'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
            exact ⟨by linarith [ht.1], ht.2.le⟩))
    have h2 := (hcont2 (-1) ⟨le_rfl, by norm_num⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
            exact ⟨by linarith [ht.2], by linarith [ht.1]⟩))
    rw [show Real.pi ^ 2 / 4 = polylog 2 1 - polylog 2 (-1) by
      rw [polylog_two_one, polylog_neg_one_eq le_rfl]
      simp only [Nat.cast_ofNat]; rw [Harmonic.riemannZeta_two_re]; norm_num; ring]
    exact h1.sub h2
  have hl3 : Tendsto (fun t : ℝ ↦ Real.log t * Real.log ((1 + t) / (1 - t))) (𝓝[<] 1) (𝓝 0) := by
    have hm1 : Tendsto (fun t : ℝ ↦ (1 - t) * Real.log (1 - t)) (𝓝[<] 1) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ (1 - t) * Real.log (1 - t)) :=
        Real.continuous_mul_log.comp (continuous_const.sub continuous_id')
      simpa using (hc.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
    have hm2 : Tendsto (fun t : ℝ ↦ (1 - t) * Real.log (1 + t)) (𝓝[<] 1) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ ↦ (1 - t) * Real.log (1 + t)) 1 :=
        (continuous_const.sub continuous_id').continuousAt.mul
          ((continuous_const.add continuous_id').continuousAt.log (by norm_num))
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' (a := fun t ↦ 2 * |(1 - t) * Real.log (1 + t)| +
        2 * |(1 - t) * Real.log (1 - t)|) ?_
      (by simpa using (hm2.abs.const_mul 2).add (hm1.abs.const_mul 2))
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with t ht
    have h1mt : 0 < 1 - t := by linarith [ht.2]
    have hlog_t : |Real.log t| ≤ 2 * (1 - t) := by
      simpa only [sub_sub_cancel] using
        abs_log_one_sub_le_two_mul (s := 1 - t) h1mt.le (by linarith [ht.1])
    rw [Real.norm_eq_abs, abs_mul, Real.log_div (by linarith [ht.1]) h1mt.ne']
    calc |Real.log t| * |Real.log (1 + t) - Real.log (1 - t)|
        ≤ (2 * (1 - t)) * (|Real.log (1 + t)| + |Real.log (1 - t)|) :=
          mul_le_mul hlog_t (abs_sub _ _) (abs_nonneg _) (by positivity)
      _ = 2 * |(1 - t) * Real.log (1 + t)| + 2 * |(1 - t) * Real.log (1 - t)| := by
          rw [abs_mul, abs_mul, abs_of_pos h1mt]; ring
  have heq := tendsto_nhds_unique hlim_c (by simpa [g] using (hl1.add hl2).sub hl3)
  dsimp only [g] at heq; linarith

private lemma integrableOn_and_integral_J_chi_G1 :
    IntegrableOn (fun y : ℝ ↦ (-Real.log y) ^ 2 / (1 - y ^ 2)) (Ioo 0 1) ∧
      (∫ y in Ioo (0 : ℝ) 1, (-Real.log y) ^ 2 / (1 - y ^ 2)) = 7 / 4 * (riemannZeta 3).re := by
  obtain ⟨hi, he⟩ := integrableOn_and_integral_Ioo_of_tsum
    (g := fun y ↦ (-Real.log y) ^ 2 / (1 - y ^ 2))
    (F := fun k y ↦ (-Real.log y) ^ 2 * y ^ (2 * k))
    ((cont_log_Ioo.neg.pow 2).div (continuousOn_const.sub (continuousOn_id.pow 2))
      fun _ hy ↦ by dsimp; nlinarith [hy.1, hy.2])
    (fun y hy ↦ by
      dsimp only; rw [div_eq_mul_inv, ← (hasSum_geometric_of_lt_one (sq_nonneg y)
        (by nlinarith [hy.1, hy.2])).tsum_eq, ← tsum_mul_left]
      exact tsum_congr fun k ↦ by rw [pow_mul])
    (fun k ↦ (integrableOn_and_integral_Ioo_neg_log_pow_mul_pow 2 (2 * k)).1)
    (fun _ _ hy ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hy.1.le _))
    (fun k ↦ by rw [(integrableOn_and_integral_Ioo_neg_log_pow_mul_pow 2 (2 * k)).2]
                norm_num [Nat.factorial]; ring)
    ((summable_one_div_two_mul_add_one_pow (n := 3) (by omega)).mul_left 2)
  refine ⟨hi, he.trans ?_⟩
  rw [tsum_mul_left, tsum_one_div_two_mul_add_one_pow (n := 3) (by omega)]; norm_num; ring

private lemma integrableOn_and_integral_J_chi_G2 :
    IntegrableOn (fun y : ℝ ↦
      (-Real.log y) ^ 2 * ((polylog 2 y - polylog 2 (-y)) / (2 * (1 - y ^ 2)))) (Ioo 0 1) ∧
    (∫ y in Ioo (0 : ℝ) 1,
      (-Real.log y) ^ 2 * ((polylog 2 y - polylog 2 (-y)) / (2 * (1 - y ^ 2)))) =
      1 / 4 * oddHarmonicEulerSum 2 3 := by
  obtain ⟨hi, he⟩ := integrableOn_and_integral_neg_log_pow_mul_series
    (g := fun y ↦ (-Real.log y) ^ 2 * ((polylog 2 y - polylog 2 (-y)) / (2 * (1 - y ^ 2))))
    2 (fun n ↦ oddHarmonic (n + 1) 2)
    (fun n ↦ 1 / 4 * (oddHarmonic (n + 1) 2 / ((n : ℝ) + 1) ^ 3)) 2 1
    ((cont_log_Ioo.neg.pow 2).mul ((cont_polylog_two_Ioo.sub cont_polylog_two_neg_Ioo).div
      (continuousOn_const.mul (continuousOn_const.sub (continuousOn_id.pow 2)))
      fun _ hy ↦ by dsimp; nlinarith [hy.1, hy.2]))
    (fun y hy ↦ by dsimp only; rw [polylog_two_odd_div_one_sub_sq_eq_tsum (abs_lt_one_Ioo hy),
      ← tsum_mul_left]; exact tsum_congr fun n ↦ by ring)
    (fun _ ↦ oddHarmonic_nonneg _ _)
    (fun n ↦ by push_cast; norm_num [Nat.factorial]
                rw [show 2 * (n : ℝ) + 1 + 1 = 2 * ((n : ℝ) + 1) by ring]
                field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]; ring)
    ((summable_oddHarmonicEulerSum (n := 2) (m := 3) (by omega) (by omega)).mul_left (1 / 4 : ℝ))
  refine ⟨hi, he.trans ?_⟩
  have hdef := oddHarmonicEulerSum_def 2 3; norm_num at hdef; rw [tsum_mul_left, hdef]

private lemma integrableOn_and_integral_J_chi_G3 :
    IntegrableOn (fun y : ℝ ↦ (-Real.log y) ^ 3 * (Real.artanh y / (1 - y ^ 2))) (Ioo 0 1) ∧
    (∫ y in Ioo (0 : ℝ) 1, (-Real.log y) ^ 3 * (Real.artanh y / (1 - y ^ 2))) =
      3 / 8 * oddHarmonicEulerSum 1 4 := by
  have hc_at : ContinuousOn Real.artanh (Ioo 0 1) :=
    Real.continuousOn_artanh.mono fun _ hy ↦ ⟨by linarith [hy.1], hy.2⟩
  obtain ⟨hi, he⟩ := integrableOn_and_integral_Ioo_of_tsum
    (g := fun y ↦ (-Real.log y) ^ 3 * (Real.artanh y / (1 - y ^ 2)))
    (F := fun n y ↦ oddHarmonic (n + 1) 1 * ((-Real.log y) ^ 3 * y ^ (2 * n + 1)))
    ((cont_log_Ioo.neg.pow 3).mul (hc_at.div (continuousOn_const.sub (continuousOn_id.pow 2))
      fun _ hy ↦ by dsimp; nlinarith [hy.1, hy.2]))
    (fun y hy ↦ by dsimp only; rw [artanh_div_one_sub_sq_eq_tsum (abs_lt_one_Ioo hy),
      ← tsum_mul_left]; exact tsum_congr fun n ↦ by ring)
    (fun n ↦ (integrableOn_and_integral_Ioo_neg_log_pow_mul_pow 3 (2 * n + 1)).1.const_mul _)
    (fun _ _ hy ↦ mul_nonneg (oddHarmonic_nonneg _ _) (mul_nonneg
      (pow_nonneg (neg_nonneg.mpr (Real.log_nonpos hy.1.le hy.2.le)) 3) (pow_nonneg hy.1.le _)))
    (fun n ↦ by
      rw [integral_const_mul, (integrableOn_and_integral_Ioo_neg_log_pow_mul_pow 3 (2 * n + 1)).2]
      norm_num [Nat.factorial]; rw [show 2 * (n : ℝ) + 1 + 1 = 2 * ((n : ℝ) + 1) by ring]
      field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]; ring)
    ((summable_oddHarmonicEulerSum (n := 1) (m := 4) le_rfl (by omega)).mul_left (3 / 8 : ℝ))
  refine ⟨hi, he.trans ?_⟩
  have hdef := oddHarmonicEulerSum_def 1 4; norm_num at hdef
  rw [tsum_mul_left, hdef]; simp only [Nat.cast_one]

/-- Integrability and closed-form evaluation of the mixed-parity integral
`\int_0^1 \frac{\mathrm{artanh}(x)^2 (\mathrm{Li}_2(x) - \mathrm{Li}_2(-x))}{x}\,dx`. -/
theorem integrableOn_and_integral_J_chi :
    IntegrableOn (fun x : ℝ ↦ Real.artanh x ^ 2 * (polylog 2 x - polylog 2 (-x)) / x)
      (Ioo 0 1) ∧
    (∫ x in Ioo (0 : ℝ) 1, Real.artanh x ^ 2 * (polylog 2 x - polylog 2 (-x)) / x) =
      7 / 16 * (riemannZeta 2).re * (riemannZeta 3).re + 31 / 32 * (riemannZeta 5).re := by
  have himg : (fun y : ℝ ↦ (1 - y) / (1 + y)) '' Ioo (0 : ℝ) 1 = Ioo 0 1 := by
    ext x; simp only [mem_image, mem_Ioo]
    refine ⟨fun ⟨y, ⟨hy0, hy1⟩, h⟩ ↦ h ▸ ⟨div_pos (by linarith) (by linarith),
      (div_lt_one (by linarith)).mpr (by linarith)⟩, fun ⟨hx0, hx1⟩ ↦
      ⟨(1 - x) / (1 + x), ⟨div_pos (by linarith) (by linarith),
        (div_lt_one (by linarith)).mpr (by linarith)⟩, by
        have h2 : 1 + (1 - x) / (1 + x) ≠ 0 := by
          linarith [div_pos (by linarith : 0 < 1 - x) (by linarith : 0 < 1 + x)]
        field_simp [show (1 + x : ℝ) ≠ 0 by linarith, h2]; ring⟩⟩
  let G1 : ℝ → ℝ := fun y ↦ Real.pi ^ 2 / 8 * ((-Real.log y) ^ 2 / (1 - y ^ 2))
  let G2 : ℝ → ℝ := fun y ↦
    (-Real.log y) ^ 2 * ((polylog 2 y - polylog 2 (-y)) / (2 * (1 - y ^ 2)))
  let G3 : ℝ → ℝ := fun y ↦ (-Real.log y) ^ 3 * (Real.artanh y / (1 - y ^ 2))
  obtain ⟨hG1_int0, hG1_ev0⟩ := integrableOn_and_integral_J_chi_G1
  obtain ⟨hG2_int, hG2_ev⟩ := integrableOn_and_integral_J_chi_G2
  obtain ⟨hG3_int, hG3_ev⟩ := integrableOn_and_integral_J_chi_G3
  have hG1_int : IntegrableOn G1 (Ioo 0 1) := hG1_int0.const_mul _
  obtain ⟨hiff, hev⟩ := integrableOn_and_integral_image_iff (fun y ↦ -2 / (1 + y) ^ 2)
    (fun x ↦ Real.artanh x ^ 2 * (polylog 2 x - polylog 2 (-x)) / x)
    (fun y ↦ (G1 y - G2 y) - G3 y) measurableSet_Ioo himg
    (fun y hy ↦ ((((hasDerivAt_id' y).const_sub 1).div ((hasDerivAt_id' y).const_add 1)
      (by linarith [hy.1])).congr_deriv (by
        field_simp [show (1 + y : ℝ) ≠ 0 by linarith [hy.1]]; ring)).hasDerivWithinAt)
    (fun y₁ hy₁ y₂ hy₂ h ↦ by
      rw [div_eq_div_iff (by linarith [hy₁.1]) (by linarith [hy₂.1])] at h; linarith)
    (fun y hy ↦ by
      have h1py : 0 < 1 + y := by linarith [hy.1]
      have h1my : 0 < 1 - y := by linarith [hy.2]
      have hat : Real.artanh ((1 - y) / (1 + y)) = -Real.log y / 2 := by
        have hmem : (1 - y) / (1 + y) ∈ Icc (-1 : ℝ) 1 :=
          ⟨by rw [le_div_iff₀ h1py]; linarith [hy.2], (div_le_one h1py).mpr (by linarith [hy.1])⟩
        rw [Real.artanh_eq_half_log hmem,
          show (1 + (1 - y) / (1 + y)) / (1 - (1 - y) / (1 + y)) = y⁻¹ by
            field_simp [h1py.ne', hy.1.ne']; ring, Real.log_inv]; ring
      have hpm : polylog 2 ((1 - y) / (1 + y)) - polylog 2 (-((1 - y) / (1 + y))) =
          Real.pi ^ 2 / 4 - (polylog 2 y - polylog 2 (-y)) + 2 * Real.log y * Real.artanh y := by
        have hmob := polylog_two_odd_mobius hy.1 hy.2
        rw [Real.artanh_eq_half_log ⟨by linarith [hy.1], hy.2.le⟩]; linarith
      simp only [G1, G2, G3, smul_eq_mul, abs_div, abs_neg,
        abs_of_pos (zero_lt_two : (0 : ℝ) < 2), abs_of_pos (sq_pos_of_pos h1py)]
      rw [hat, hpm, show 1 - y ^ 2 = (1 - y) * (1 + y) by ring]
      field_simp [hy.1.ne', h1py.ne', h1my.ne']; ring)
  refine ⟨hiff.mpr ((hG1_int.sub hG2_int).sub hG3_int), hev.trans ?_⟩
  rw [integral_sub (f := fun y ↦ G1 y - G2 y) (hG1_int.sub hG2_int) hG3_int,
    integral_sub hG1_int hG2_int]
  dsimp only [G1]; rw [integral_const_mul, hG1_ev0, hG2_ev, hG3_ev,
    show Real.pi ^ 2 = 6 * (riemannZeta 2).re by linarith [Harmonic.riemannZeta_two_re],
    oddHarmonicEulerSum_two_three, oddHarmonicEulerSum_one_four]; ring

/-! ### Mixed-Parity Cancellation `K - E_- / 4` -/

private lemma integral_Ioo_pow_mul_polylog_two_odd {m : ℕ} (hm : 1 ≤ m) :
    (∫ x in Ioo (0 : ℝ) 1, x ^ (2 * m - 1) * (polylog 2 x - polylog 2 (-x))) =
      3 / (4 * (m : ℝ)) * (riemannZeta 2).re - oddHarmonic m 1 / (2 * (m : ℝ) ^ 2) := by
  have hs1 := (summable_one_div_two_mul_add_one_pow (n := 2) le_rfl).mul_left (1 / (m : ℝ))
  have hs2 := (hasSum_one_div_two_mul_add_one_mul_add hm).summable.mul_left (1 / (m : ℝ))
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpf : ∀ k : ℕ, 2 / ((2 * (k : ℝ) + 1) ^ 2 * (2 * (k : ℝ) + 2 * (m : ℝ) + 1)) =
      1 / (m : ℝ) * (1 / (2 * (k : ℝ) + 1) ^ 2) -
      1 / (m : ℝ) * (1 / ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2 * (m : ℝ) + 1))) := fun k ↦ by
    field_simp [hm0, show 2 * (k : ℝ) + 1 ≠ 0 by positivity,
      show 2 * (k : ℝ) + 2 * (m : ℝ) + 1 ≠ 0 by positivity]; ring
  obtain ⟨_, hev⟩ := integrableOn_and_integral_neg_log_pow_mul_series
    (g := fun x ↦ x ^ (2 * m - 1) * (polylog 2 x - polylog 2 (-x))) 0
    (fun k ↦ 2 / (2 * (k : ℝ) + 1) ^ 2)
    (fun k ↦ 2 / ((2 * (k : ℝ) + 1) ^ 2 * (2 * (k : ℝ) + 2 * (m : ℝ) + 1))) 2 (2 * m)
    ((continuousOn_id.pow _).mul (cont_polylog_two_Ioo.sub cont_polylog_two_neg_Ioo))
    (fun x hx ↦ by
      dsimp only; rw [← (hasSum_polylog_two_odd (abs_lt_one_Ioo hx).le).tsum_eq, ← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      rw [pow_zero, one_mul, ← mul_div_assoc, ← mul_assoc, mul_comm (x ^ (2 * m - 1)) 2,
        mul_assoc, show x ^ (2 * m - 1) * x ^ (2 * k + 1) = x ^ (2 * k + 2 * m) by
          rw [← pow_add, show 2 * m - 1 + (2 * k + 1) = 2 * k + 2 * m by omega],
        div_mul_eq_mul_div])
    (fun _ ↦ by positivity)
    (fun k ↦ by
      push_cast; norm_num [Nat.factorial]
      field_simp [show 2 * (k : ℝ) + 1 ≠ 0 by positivity,
        show 2 * (k : ℝ) + 2 * (m : ℝ) + 1 ≠ 0 by positivity])
    ((hs1.sub hs2).congr fun k ↦ (hpf k).symm)
  rw [hev]; simp_rw [hpf]
  rw [hs1.tsum_sub hs2, tsum_mul_left, tsum_mul_left,
    tsum_one_div_two_mul_add_one_pow (n := 2) le_rfl, tsum_one_div_two_mul_add_one_mul_add hm]
  norm_num; field_simp [hm0]

private lemma integral_Ioo_pow_mul_polylog_two_even {m : ℕ} (hm : 1 ≤ m) :
    (∫ x in Ioo (0 : ℝ) 1, x ^ (2 * m - 1) * (polylog 2 x + polylog 2 (-x))) =
      (riemannZeta 2).re / (4 * (m : ℝ)) - genHarmonic m 1 / (4 * (m : ℝ) ^ 2) := by
  have hs1 : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) := by
    simpa using summable_polylog_of_abs_le_one (k := 2) le_rfl (z := 1) (by norm_num)
  have hs2 := (hasSum_one_div_nat_add_one_sub_add (m - 1)).summable
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpf : ∀ k : ℕ, 1 / (4 * ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + (m : ℝ) + 1)) =
      1 / (4 * (m : ℝ)) * (1 / ((k : ℝ) + 1) ^ 2) - 1 / (4 * (m : ℝ) ^ 2) *
        (1 / ((k : ℝ) + 1) - 1 / (((k : ℝ) + 1) + (((m - 1 : ℕ) : ℝ) + 1))) := fun k ↦ by
    rw [show ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) by exact_mod_cast Nat.sub_add_cancel hm,
      show (k : ℝ) + 1 + (m : ℝ) = (k : ℝ) + (m : ℝ) + 1 by ring]
    field_simp [hm0, show (k : ℝ) + 1 ≠ 0 by positivity,
      show (k : ℝ) + (m : ℝ) + 1 ≠ 0 by positivity]; ring
  obtain ⟨_, hev⟩ := integrableOn_and_integral_neg_log_pow_mul_series
    (g := fun x ↦ x ^ (2 * m - 1) * (polylog 2 x + polylog 2 (-x))) 0
    (fun k ↦ 1 / (2 * ((k : ℝ) + 1) ^ 2))
    (fun k ↦ 1 / (4 * ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + (m : ℝ) + 1))) 2 (2 * m + 1)
    ((continuousOn_id.pow _).mul (cont_polylog_two_Ioo.add cont_polylog_two_neg_Ioo))
    (fun x hx ↦ by
      dsimp only; rw [polylog_two_even (abs_lt_one_Ioo hx).le, polylog_def, div_eq_mul_inv,
        ← tsum_mul_right, ← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      have hpow : x ^ (2 * m - 1) * (x ^ 2) ^ (k + 1) = x ^ (2 * k + (2 * m + 1)) := by
        rw [← pow_mul, ← pow_add, show 2 * m - 1 + 2 * (k + 1) = 2 * k + (2 * m + 1) by omega]
      rw [pow_zero, one_mul, ← div_eq_mul_inv, ← hpow]
      field_simp [show (k : ℝ) + 1 ≠ 0 by positivity])
    (fun _ ↦ by positivity)
    (fun k ↦ by
      push_cast; norm_num [Nat.factorial]
      rw [show 2 * (k : ℝ) + (2 * (m : ℝ) + 1) + 1 = 2 * ((k : ℝ) + (m : ℝ) + 1) by ring]
      field_simp [show ((k : ℝ) + 1) ^ 2 ≠ 0 by positivity,
        show (k : ℝ) + (m : ℝ) + 1 ≠ 0 by positivity]; ring)
    (((hs1.mul_left (1 / (4 * (m : ℝ)))).sub (hs2.mul_left (1 / (4 * (m : ℝ) ^ 2)))).congr
      fun k ↦ (hpf k).symm)
  rw [hev]; simp_rw [hpf]
  rw [(hs1.mul_left _).tsum_sub (hs2.mul_left _), tsum_mul_left, tsum_mul_left,
    show (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 2) = (riemannZeta 2).re by
      have h2 := polylog_eq_riemannZeta_re (k := 2) le_rfl
      rw [polylog_def] at h2; simpa using h2,
    show (∑' k : ℕ, (1 / ((k : ℝ) + 1) - 1 / (((k : ℝ) + 1) + (((m - 1 : ℕ) : ℝ) + 1)))) =
      genHarmonic m 1 by
      simpa [Nat.sub_add_cancel hm] using (hasSum_one_div_nat_add_one_sub_add (m - 1)).tsum_eq]
  ring

/-- Integrability and mixed-parity cancellation evaluation of `K - E_- / 4` on `(0, 1)`. -/
theorem integrableOn_and_integral_K_sub_quarter_E :
    IntegrableOn (fun x : ℝ ↦ Real.artanh x ^ 2 * (polylog 2 x + polylog 2 (-x)) / x)
      (Ioo 0 1) ∧
    IntegrableOn (fun x : ℝ ↦ Real.log (1 - x ^ 2) ^ 2 * (polylog 2 x - polylog 2 (-x)) / x)
      (Ioo 0 1) ∧
    (∫ x in Ioo (0 : ℝ) 1, Real.artanh x ^ 2 * (polylog 2 x + polylog 2 (-x)) / x) -
      1 / 4 * (∫ x in Ioo (0 : ℝ) 1,
        Real.log (1 - x ^ 2) ^ 2 * (polylog 2 x - polylog 2 (-x)) / x) =
      15 / 16 * (riemannZeta 2).re * (riemannZeta 3).re - 31 / 16 * (riemannZeta 5).re := by
  have hc_at : ContinuousOn Real.artanh (Ioo 0 1) :=
    Real.continuousOn_artanh.mono fun _ hy ↦ ⟨by linarith [hy.1], hy.2⟩
  have hs_oh12 : Summable (fun k : ℕ ↦ oddHarmonic (k + 1) 1 / ((k : ℝ) + 1) ^ 2) := by
    simpa using summable_oddHarmonicEulerSum (n := 1) (m := 2) le_rfl le_rfl
  have hs_mix : Summable (fun k : ℕ ↦
      oddHarmonic (k + 1) 1 * genHarmonic (k + 1) 1 / ((k : ℝ) + 1) ^ 3) := by
    simpa using summable_oddHarmonic_mul_genHarmonic_div_pow (a := 1) (b := 1) (m := 3)
      le_rfl le_rfl (by omega)
  have hs_gh12 : Summable (fun k : ℕ ↦ genHarmonic k 1 / ((k : ℝ) + 1) ^ 2) := by
    simpa using summable_genHarmonic_sub_one_div_pow (n := 1) (m := 2) le_rfl le_rfl
  have hs_oh14 : Summable (fun k : ℕ ↦ oddHarmonic (k + 1) 1 / ((k : ℝ) + 1) ^ 4) := by
    simpa using summable_oddHarmonicEulerSum (n := 1) (m := 4) le_rfl (by omega)
  obtain ⟨hK_int, hK_ev⟩ := integrableOn_and_integral_Ioo_of_tsum
    (g := fun x ↦ Real.artanh x ^ 2 * (polylog 2 x + polylog 2 (-x)) / x)
    (F := fun n x ↦ oddHarmonic (n + 1) 1 / ((n : ℝ) + 1) *
      (x ^ (2 * (n + 1) - 1) * (polylog 2 x + polylog 2 (-x))))
    (a := fun n ↦ 1 / 4 * (riemannZeta 2).re * (oddHarmonic (n + 1) 1 / ((n : ℝ) + 1) ^ 2) -
      1 / 4 * (oddHarmonic (n + 1) 1 * genHarmonic (n + 1) 1 / ((n : ℝ) + 1) ^ 3))
    (((hc_at.pow 2).mul (cont_polylog_two_Ioo.add cont_polylog_two_neg_Ioo)).div continuousOn_id
      fun _ hx ↦ hx.1.ne')
    (fun x hx ↦ by
      dsimp only; rw [artanh_sq_eq_tsum (abs_lt_one_Ioo hx), mul_div_assoc, ← tsum_mul_right]
      refine tsum_congr fun n ↦ ?_
      rw [show x ^ (2 * n + 2) = x * x ^ (2 * (n + 1) - 1) by
        rw [← pow_succ', show 2 * (n + 1) - 1 + 1 = 2 * n + 2 by omega]]
      field_simp [hx.1.ne'])
    (fun n ↦ (ContinuousOn.integrableOn_Icc fun x hx ↦
      continuousWithinAt_const.mul ((continuousWithinAt_id.pow _).mul
        ((continuousOn_polylog_two_Icc x hx).add
          (continuousOn_polylog_two_neg_Icc x hx)))).mono_set Ioo_subset_Icc_self)
    (fun n x hx ↦ by
      rw [polylog_two_even (abs_lt_one_Ioo hx).le]
      exact mul_nonneg (div_nonneg (oddHarmonic_nonneg _ _) (by positivity))
        (mul_nonneg (pow_nonneg hx.1.le _)
          (div_nonneg (polylog_nonneg 2 (sq_nonneg x)) zero_le_two)))
    (fun n ↦ by
      rw [integral_const_mul, integral_Ioo_pow_mul_polylog_two_even (m := n + 1) (by omega)]
      push_cast; field_simp [show (n : ℝ) + 1 ≠ 0 by positivity])
    ((hs_oh12.mul_left (1 / 4 * (riemannZeta 2).re)).sub (hs_mix.mul_left (1 / 4)))
  obtain ⟨hE_int, hE_ev⟩ := integrableOn_and_integral_Ioo_of_tsum
    (g := fun x ↦ Real.log (1 - x ^ 2) ^ 2 * (polylog 2 x - polylog 2 (-x)) / x)
    (F := fun n x ↦ 2 * (genHarmonic n 1 / ((n : ℝ) + 1)) *
      (x ^ (2 * (n + 1) - 1) * (polylog 2 x - polylog 2 (-x))))
    (a := fun n ↦ 3 / 2 * (riemannZeta 2).re * (genHarmonic n 1 / ((n : ℝ) + 1) ^ 2) -
      (oddHarmonic (n + 1) 1 * genHarmonic (n + 1) 1 / ((n : ℝ) + 1) ^ 3 -
        oddHarmonic (n + 1) 1 / ((n : ℝ) + 1) ^ 4))
    (fun x hx ↦ ((((((continuous_const.sub (continuous_pow 2)).continuousAt.log
      (by dsimp; nlinarith [hx.1, hx.2])).pow 2).continuousWithinAt).mul
      ((cont_polylog_two_Ioo x hx).sub (cont_polylog_two_neg_Ioo x hx))).div
      continuousWithinAt_id hx.1.ne'))
    (fun x hx ↦ by
      dsimp only
      rw [log_one_sub_sq_eq_tsum (by rw [abs_pow, abs_of_pos hx.1]; nlinarith [hx.1, hx.2]),
        mul_div_assoc, mul_assoc, ← tsum_mul_right, ← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      rw [show (x ^ 2) ^ (n + 1) = x * x ^ (2 * (n + 1) - 1) by
        rw [← pow_mul, ← pow_succ', show 2 * (n + 1) - 1 + 1 = 2 * (n + 1) by omega]]
      field_simp [hx.1.ne'])
    (fun n ↦ (ContinuousOn.integrableOn_Icc fun x hx ↦
      continuousWithinAt_const.mul ((continuousWithinAt_id.pow _).mul
        ((continuousOn_polylog_two_Icc x hx).sub
          (continuousOn_polylog_two_neg_Icc x hx)))).mono_set Ioo_subset_Icc_self)
    (fun n x hx ↦ mul_nonneg
      (mul_nonneg zero_le_two (div_nonneg (genHarmonic_nonneg _ _) (by positivity)))
      (mul_nonneg (pow_nonneg hx.1.le _) (by
        rw [← (hasSum_polylog_two_odd (abs_lt_one_Ioo hx).le).tsum_eq]
        exact tsum_nonneg fun k ↦ div_nonneg (mul_nonneg zero_le_two (pow_nonneg hx.1.le _))
          (by positivity))))
    (fun n ↦ by
      rw [integral_const_mul, integral_Ioo_pow_mul_polylog_two_odd (m := n + 1) (by omega)]
      have hgh : genHarmonic n 1 = genHarmonic (n + 1) 1 - 1 / ((n : ℝ) + 1) := by
        rw [genHarmonic_succ n 1, Real.rpow_neg_one]; push_cast; ring
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      push_cast; conv_lhs => rw [show 2 * (genHarmonic n 1 / ((n : ℝ) + 1)) *
        (3 / (4 * ((n : ℝ) + 1)) * (riemannZeta 2).re -
          oddHarmonic (n + 1) 1 / (2 * ((n : ℝ) + 1) ^ 2)) =
        3 / 2 * (riemannZeta 2).re * (genHarmonic n 1 / ((n : ℝ) + 1) ^ 2) -
          oddHarmonic (n + 1) 1 * genHarmonic n 1 / ((n : ℝ) + 1) ^ 3 by field_simp [hn]; ring]
      congr 1; rw [hgh]; field_simp [hn])
    ((hs_gh12.mul_left (3 / 2 * (riemannZeta 2).re)).sub (hs_mix.sub hs_oh14))
  refine ⟨hK_int, hE_int, ?_⟩
  have h12 := tsum_genHarmonic_sub_one_div_pow (n := 1) (m := 2) le_rfl le_rfl
  simp only [Nat.cast_one] at h12
  have ho12 := oddHarmonicEulerSum_def 1 2; have ho14 := oddHarmonicEulerSum_def 1 4
  norm_num at ho12 ho14
  rw [hK_ev, hE_ev, (hs_oh12.mul_left _).tsum_sub (hs_mix.mul_left _),
    (hs_gh12.mul_left _).tsum_sub (hs_mix.sub hs_oh14), hs_mix.tsum_sub hs_oh14,
    tsum_mul_left, tsum_mul_left, tsum_mul_left, ← ho12, ← ho14, h12]
  norm_num; rw [oddHarmonicEulerSum_one_two, linearEulerSum_one_two, oddHarmonicEulerSum_one_four]
  ring

end Papers.arxiv_2304_11614
