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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.Harmonic.EulerSum
import PaperLib.NumberTheory.Harmonic.OddEulerSum
import PaperLib.NumberTheory.Harmonic.QuadraticEulerSum
import PaperLib.NumberTheory.MultipleZeta.Dilogarithm
import PaperLib.NumberTheory.MultipleZeta.PolylogIdentities
import PaperLib.NumberTheory.MultipleZeta.Trilogarithm
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Papers.arxiv_2304_11614.Defs
import Papers.arxiv_2304_11614.LegendreChiIntegrals
import Papers.arxiv_2304_11614.LogMomentSeries

/-!
# Evaluation of the Weight-Five Logarithmic-Dilogarithm Integral

This module proves the closed-form evaluation of the weight-five integral
`\int_0^1 \frac{\log(1 + x)^2\,\mathrm{Li}_2(-x)}{x}\,dx` in terms of `\log 2`, Riemann zeta
values, `\mathrm{Li}_4(1/2)`, and `\mathrm{Li}_5(1/2)`, unconditionally under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2304_11614

open Filter Topology Set MeasureTheory Harmonic MultipleZeta

/-! ### Interval Integrability of the Weight-Five Integrand -/

private lemma abs_lt_one_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : |x| < 1 :=
  abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩

private lemma abs_polylog_two_le {z : ℝ} (hz : |z| ≤ 1) :
    |polylog 2 z| ≤ |z| * (riemannZeta 2).re := by
  rw [polylog_def]
  have hs := summable_polylog_of_abs_le_one (k := 2) le_rfl (by simpa using hz : |(|z|)| ≤ 1)
  have hs1 := summable_polylog_of_abs_le_one (k := 2) le_rfl (z := 1) (by norm_num)
  have hnorm : ∀ n : ℕ, ‖z ^ (n + 1) / ((n : ℝ) + 1) ^ 2‖ = |z| ^ (n + 1) / ((n : ℝ) + 1) ^ 2 :=
    fun n ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_pow,
        abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ 2)]
  calc |∑' n : ℕ, z ^ (n + 1) / ((n : ℝ) + 1) ^ 2|
      ≤ ∑' n : ℕ, ‖z ^ (n + 1) / ((n : ℝ) + 1) ^ 2‖ := by
        rw [← Real.norm_eq_abs]; exact norm_tsum_le_tsum_norm (hs.congr fun n ↦ (hnorm n).symm)
    _ = ∑' n : ℕ, |z| ^ (n + 1) / ((n : ℝ) + 1) ^ 2 := tsum_congr hnorm
    _ ≤ ∑' n : ℕ, |z| * ((1 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 2) :=
        hs.tsum_le_tsum (fun n ↦ by
          rw [pow_succ', mul_div_assoc, one_pow]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (pow_le_one₀ (abs_nonneg z) hz) (by positivity)) (abs_nonneg z)) (hs1.mul_left |z|)
    _ = |z| * (riemannZeta 2).re := by
        rw [tsum_mul_left, ← polylog_def, polylog_eq_riemannZeta_re le_rfl]; norm_num

/-- Interval integrability of `\frac{\log(1 + x)^2\,\mathrm{Li}_2(-x)}{x}` on `[0, 1]`. -/
theorem intervalIntegrable_log_one_add_sq_mul_polylog_two_neg_div :
    IntervalIntegrable (fun x : ℝ ↦ Real.log (1 + x) ^ 2 * polylog 2 (-x) / x) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  refine (integrableOn_const (C := Real.log 2 ^ 2 * (riemannZeta 2).re)
    (hs := measure_Ioo_lt_top.ne)).mono' (((((cont_log_one_add_Ioo.pow 2).mul
      (continuousOn_polylog_two_neg_Icc.mono Ioo_subset_Icc_self)).div
      continuousOn_id fun _ hx ↦ hx.1.ne')).aestronglyMeasurable measurableSet_Ioo)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_)
  have hp_le := abs_polylog_two_le (z := -x) (by simpa [abs_neg] using (abs_lt_one_Ioo hx).le)
  rw [abs_neg, abs_of_pos hx.1] at hp_le
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos hx.1,
    mul_div_assoc]
  exact mul_le_mul (pow_le_pow_left₀ (Real.log_nonneg (by linarith [hx.1]))
    (Real.log_le_log (by linarith [hx.1]) (by linarith [hx.2])) 2)
    ((div_le_iff₀ hx.1).mpr (by linarith)) (div_nonneg (abs_nonneg _) hx.1.le) (sq_nonneg _)

/-! ### Quartic Logarithmic Integral and Alternating Cancellation -/

private lemma integrableOn_and_integral_log_pow_four_div_one_add :
    IntegrableOn (fun v : ℝ ↦ Real.log v ^ 4 / (1 + v)) (Ioo 0 1) ∧
      (∫ v in Ioo (0 : ℝ) 1, Real.log v ^ 4 / (1 + v)) = 45 / 2 * (riemannZeta 5).re := by
  have hdom := ((summable_polylog_of_abs_le_one (k := 5) (by omega) (z := (1 : ℝ))
    (by norm_num)).mul_left 24).congr fun n ↦ by rw [one_pow, mul_one_div]
  obtain ⟨hint, _, hev⟩ := integrableOn_and_integral_Ioo_of_tsum_alt
    (g := fun v ↦ Real.log v ^ 4 / (1 + v)) (s := fun n ↦ (-1 : ℝ) ^ n)
    (G := fun n v ↦ (-Real.log v) ^ 4 * v ^ n) (a := fun n ↦ 24 / ((n : ℝ) + 1) ^ 5)
    ((cont_log_Ioo.pow 4).div (continuousOn_const.add continuousOn_id)
      fun _ hv ↦ by dsimp; linarith [hv.1])
    (fun _ ↦ by simp)
    (fun v hv ↦ by
      dsimp only
      have hgeom :=
        (hasSum_geometric_of_abs_lt_one (by rw [abs_neg]; exact abs_lt_one_Ioo hv)).tsum_eq
      rw [sub_neg_eq_add] at hgeom; rw [div_eq_mul_inv, ← hgeom, ← tsum_mul_left]
      exact tsum_congr fun n ↦ by
        rw [show (-Real.log v) ^ 4 = Real.log v ^ 4 by ring,
          show (-v) ^ n = (-1 : ℝ) ^ n * v ^ n by rw [← mul_pow]; ring]; ring)
    (fun n ↦ (integrableOn_and_integral_Ioo_neg_log_pow_mul_pow 4 n).1)
    (fun _ _ hv ↦ mul_nonneg (pow_nonneg (neg_nonneg.mpr (Real.log_nonpos hv.1.le hv.2.le)) 4)
      (pow_nonneg hv.1.le _))
    (fun n ↦ by
      rw [(integrableOn_and_integral_Ioo_neg_log_pow_mul_pow 4 n).2]; norm_num [Nat.factorial])
    hdom
  refine ⟨hint, hev.trans ?_⟩
  rw [show (fun n : ℕ ↦ (-1 : ℝ) ^ n * (24 / ((n : ℝ) + 1) ^ 5)) =
    fun n : ℕ ↦ -24 * ((-1 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 5) by ext n; rw [pow_succ]; ring,
    tsum_mul_left, ← polylog_def, polylog_neg_one_eq (by omega)]; norm_num; ring

private lemma integrableOn_and_integral_log_mul_log_one_add_cube_div_tsum :
    IntegrableOn (fun v : ℝ ↦ Real.log v * Real.log (1 + v) ^ 3 / v) (Ioo 0 1) ∧
      Summable (fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1) *
        ((genHarmonic n 1 ^ 2 - genHarmonic n 2) / ((n : ℝ) + 1) ^ 3)) ∧
      (∫ v in Ioo (0 : ℝ) 1, Real.log v * Real.log (1 + v) ^ 3 / v) =
        3 * ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) *
          ((genHarmonic n 1 ^ 2 - genHarmonic n 2) / ((n : ℝ) + 1) ^ 3) := by
  let c : ℕ → ℝ := fun n ↦ (genHarmonic n 1 ^ 2 - genHarmonic n 2) / ((n : ℝ) + 1)
  have hdom : Summable (fun n : ℕ ↦ 3 *
      ((genHarmonic n 1 ^ 2 - genHarmonic n 2) / ((n : ℝ) + 1) ^ 3)) := by
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (by norm_num)
      (div_nonneg (genHarmonic_sq_sub_genHarmonic_two_nonneg n) (by positivity))) (fun n ↦ ?_)
      ((summable_genHarmonic_sq_div_pow_of_lt (q := 3) (s := 1) (by omega)
        (by norm_num)).mul_left 3)
    have hle1 : genHarmonic n 1 ^ 2 ≤ genHarmonic (n + 1) 1 ^ 2 :=
      pow_le_pow_left₀ (genHarmonic_nonneg n 1) (genHarmonic_mono_left (Nat.le_succ n) 1) 2
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by linarith [genHarmonic_nonneg n 2]) (by positivity))
      (by norm_num)
  obtain ⟨hint, hs3, hev⟩ := integrableOn_and_integral_Ioo_of_tsum_alt
    (g := fun v ↦ Real.log v * Real.log (1 + v) ^ 3 / v) (s := fun n ↦ (-1 : ℝ) ^ (n + 1))
    (G := fun n v ↦ (3 * c n) * ((-Real.log v) ^ 1 * v ^ n))
    (a := fun n ↦ 3 * ((genHarmonic n 1 ^ 2 - genHarmonic n 2) / ((n : ℝ) + 1) ^ 3))
    ((cont_log_Ioo.mul (cont_log_one_add_Ioo.pow 3)).div continuousOn_id fun _ hv ↦ hv.1.ne')
    (fun _ ↦ by simp)
    (fun v hv ↦ by
      dsimp only
      have hcube := neg_log_one_sub_cube_eq_tsum (by rw [abs_neg]; exact abs_lt_one_Ioo hv)
      rw [sub_neg_eq_add, show (-Real.log (1 + v)) ^ 3 = -(Real.log (1 + v) ^ 3) by ring] at hcube
      have hcube' : Real.log (1 + v) ^ 3 = -3 * ∑' n : ℕ, c n * (-v) ^ (n + 1) := by
        dsimp only [c]; linarith
      rw [hcube', ← mul_assoc, mul_comm (Real.log v) (-3), mul_assoc, mul_div_assoc,
        div_eq_mul_inv, ← tsum_mul_left, ← tsum_mul_right, ← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      rw [← div_eq_mul_inv, pow_one, show (-v) ^ (n + 1) = (-1 : ℝ) ^ (n + 1) * (v ^ n * v) by
        rw [neg_eq_neg_one_mul v, mul_pow, pow_succ, pow_succ]]
      field_simp [hv.1.ne'])
    (fun n ↦ (integrableOn_and_integral_Ioo_neg_log_pow_mul_pow 1 n).1.const_mul _)
    (fun n _ hv ↦ mul_nonneg (mul_nonneg (by norm_num)
      (div_nonneg (genHarmonic_sq_sub_genHarmonic_two_nonneg n) (by positivity)))
      (mul_nonneg (pow_nonneg (neg_nonneg.mpr (Real.log_nonpos hv.1.le hv.2.le)) 1)
        (pow_nonneg hv.1.le n)))
    (fun n ↦ by
      rw [integral_const_mul, (integrableOn_and_integral_Ioo_neg_log_pow_mul_pow 1 n).2]
      dsimp only [c]; norm_num [Nat.factorial]; field_simp [show (n : ℝ) + 1 ≠ 0 by positivity])
    hdom
  refine ⟨hint, (hs3.mul_left (1 / 3 : ℝ)).congr (fun _ ↦ by ring), hev.trans ?_⟩
  rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring

private lemma continuous_sum_range_pow (m : ℕ) :
    Continuous (fun x : ℝ ↦ ∑ j ∈ Finset.range m, x ^ j) := by
  induction m with
  | zero => simp [continuous_const]
  | succ m ih => simp_rw [Finset.sum_range_succ]; exact ih.add (continuous_pow m)

private lemma integral_log_mul_log_one_add_cube_div :
    (∫ v in Ioo (0 : ℝ) 1, Real.log v * Real.log (1 + v) ^ 3 / v) =
      -(2 / 5) * Real.log 2 ^ 5 + 2 * Real.log 2 ^ 3 * (riemannZeta 2).re -
        21 / 4 * Real.log 2 ^ 2 * (riemannZeta 3).re +
        3 * (riemannZeta 2).re * (riemannZeta 3).re + 99 / 16 * (riemannZeta 5).re -
        12 * Real.log 2 * polylog 4 (1 / 2) - 12 * polylog 5 (1 / 2) := by
  obtain ⟨hM_int, _, _⟩ := integrableOn_and_integral_log_mul_log_one_add_cube_div_tsum
  obtain ⟨hIv4_int, hIv4_ev⟩ := integrableOn_and_integral_log_pow_four_div_one_add
  have hIl4_int : IntegrableOn (fun v : ℝ ↦ Real.log (1 + v) ^ 4 / v) (Ioo 0 1) :=
    (integrableOn_const (C := 1) (hs := measure_Ioo_lt_top.ne)).mono'
      (((cont_log_one_add_Ioo.pow 4).div continuousOn_id fun _ hv ↦ hv.1.ne').aestronglyMeasurable
        measurableSet_Ioo)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun v hv ↦ by
        have h0 := Real.log_nonneg (by linarith [hv.1] : 1 ≤ 1 + v)
        have hle : Real.log (1 + v) ≤ v := by
          simpa using Real.log_le_sub_one_of_pos (by linarith [hv.1] : 0 < 1 + v)
        rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (pow_nonneg h0 4), abs_of_pos hv.1,
          div_le_iff₀ hv.1, one_mul]
        exact (pow_le_pow_left₀ h0 hle 4).trans
          (by simpa only [pow_one] using pow_le_pow_of_le_one hv.1.le hv.2.le (by omega : 1 ≤ 4)))
  let G : ℝ → ℝ := fun v ↦ (Real.log v * Real.log (1 + v) ^ 3 / v +
    (1 / 8 : ℝ) * (Real.log v ^ 4 / (1 + v))) - (1 / 2 : ℝ) * (Real.log (1 + v) ^ 4 / v)
  have hG_int : IntegrableOn G (Ioo 0 1) :=
    (hM_int.add (hIv4_int.const_mul _)).sub (hIl4_int.const_mul _)
  have himg : (fun t : ℝ ↦ t / (1 - t)) '' Ioo (0 : ℝ) (1 / 2) = Ioo 0 1 := by
    ext v; simp only [mem_image, mem_Ioo]
    refine ⟨fun ⟨t, ⟨ht0, ht1⟩, h⟩ ↦ h ▸ ⟨div_pos ht0 (by linarith),
      (div_lt_one (by linarith)).mpr (by linarith)⟩, fun ⟨hv0, hv1⟩ ↦
      ⟨v / (1 + v), ⟨div_pos hv0 (by linarith), (div_lt_iff₀ (by linarith)).mpr (by linarith)⟩,
        by have h1v : 1 + v ≠ 0 := by linarith
           have h2 : 1 - v / (1 + v) ≠ 0 := by
             rw [show 1 - v / (1 + v) = 1 / (1 + v) by field_simp [h1v]; ring]; positivity
           field_simp [h1v, h2]; ring⟩⟩
  obtain ⟨hG_iff, hG_pull_ev⟩ := integrableOn_and_integral_image_iff (fun t ↦ 1 / (1 - t) ^ 2)
    G (fun t ↦ |1 / (1 - t) ^ 2| • G (t / (1 - t))) measurableSet_Ioo himg
    (fun t ht ↦ (((hasDerivAt_id' t).div ((hasDerivAt_id' t).const_sub 1)
      (by linarith [ht.2])).congr_deriv (by ring)).hasDerivWithinAt)
    (fun t₁ ht₁ t₂ ht₂ h ↦ by
      rw [div_eq_div_iff (by linarith [ht₁.2]) (by linarith [ht₂.2])] at h; linarith)
    (fun _ _ ↦ rfl)
  have hG_pull_int := hG_iff.mp hG_int
  obtain ⟨hH1_int, hH1_ev⟩ :=
    integrableOn_and_integral_neg_log_pow_div_one_sub (q := 4) (by omega)
  obtain ⟨hH2_int, hH2_ev⟩ := integrableOn_and_integral_log_cube_mul_log_one_sub_div_one_sub
  let H : ℝ → ℝ := fun s ↦ (-Real.log s) ^ 4 / (1 - s) -
    4 * (Real.log s ^ 3 * Real.log (1 - s) / (1 - s))
  have hH_int : IntegrableOn H (Ioo 0 1) := hH1_int.sub (hH2_int.const_mul 4)
  have hH_half1 : IntegrableOn H (Ioo 0 (1 / 2)) :=
    hH_int.mono_set (Ioo_subset_Ioo_right (by norm_num))
  have hH_half2 : IntegrableOn H (Ioo (1 / 2) 1) :=
    hH_int.mono_set (Ioo_subset_Ioo_left (by norm_num))
  have himg_sub : (fun t : ℝ ↦ 1 - t) '' Ioo (0 : ℝ) (1 / 2) = Ioo (1 / 2) 1 := by
    ext u; simp only [mem_image, mem_Ioo]
    exact ⟨fun ⟨t, ⟨ht0, ht1⟩, h⟩ ↦ h ▸ ⟨by linarith, by linarith⟩,
      fun ⟨hu0, hu1⟩ ↦ ⟨1 - u, ⟨by linarith, by linarith⟩, by ring⟩⟩
  obtain ⟨hH_iff, hH_refl_ev⟩ := integrableOn_and_integral_image_iff (fun _ ↦ (-1 : ℝ)) H
    (fun t ↦ H (1 - t)) measurableSet_Ioo himg_sub (hasDerivWithinAt_one_sub _)
    (fun _ _ _ _ h ↦ sub_right_injective h) (fun _ _ ↦ by simp)
  have hH_refl_int := hH_iff.mp hH_half2
  have hH_sum : (∫ t in Ioo (0 : ℝ) (1 / 2), H t) + (∫ t in Ioo (0 : ℝ) (1 / 2), H (1 - t)) =
      24 * (riemannZeta 5).re - 24 * (linearEulerSum 1 4 - (riemannZeta 5).re) := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr hH_half1)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr hH_half2)
    simp only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
      intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hadj
    rw [← hH_refl_ev, hadj]; dsimp only [H]
    rw [integral_sub hH1_int (hH2_int.const_mul 4), integral_const_mul, hH1_ev, hH2_ev]
    norm_num [Nat.factorial]; ring
  let L : ℝ → ℝ := fun s ↦ Real.log s * Real.log (1 - s)
  let M : ℝ → ℝ := fun s ↦ Real.log (1 - s)
  let P : ℝ → ℝ := fun t ↦ -(1 / 4 : ℝ) * L t ^ 2 * M t +
    (3 / 8 : ℝ) * L t * M t ^ 3 - (1 / 8 : ℝ) * M t ^ 5
  let P' : ℝ → ℝ := fun t ↦ -(1 / 2 : ℝ) * Real.log t * Real.log (1 - t) ^ 3 / t +
    (3 / 4 : ℝ) * Real.log t ^ 2 * Real.log (1 - t) ^ 2 / (1 - t) +
    (3 / 8 : ℝ) * Real.log (1 - t) ^ 4 / t -
    (3 / 2 : ℝ) * Real.log t * Real.log (1 - t) ^ 3 / (1 - t) +
    (5 / 8 : ℝ) * Real.log (1 - t) ^ 4 / (1 - t)
  have hP_deriv : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), HasDerivAt P (P' t) t := fun t ht ↦ by
    have ht0 : t ≠ 0 := ht.1.ne'; have h1mt : 1 - t ≠ 0 := by linarith [ht.2]
    have hm : HasDerivAt M (-1 / (1 - t)) t :=
      (((hasDerivAt_id' t).const_sub 1).log h1mt).congr_deriv (by ring)
    have hl : HasDerivAt L (t⁻¹ * Real.log (1 - t) + Real.log t * (-1 / (1 - t))) t :=
      (Real.hasDerivAt_log ht0).mul hm
    refine (((((hl.fun_pow 2).const_mul (-(1 / 4 : ℝ))).mul hm).fun_add
      ((hl.const_mul (3 / 8 : ℝ)).mul (hm.fun_pow 3))).fun_sub
      ((hm.fun_pow 5).const_mul (1 / 8 : ℝ))).congr_deriv ?_
    dsimp only [L, M, P']; field_simp [ht0, h1mt]; ring
  have hP_cont : ContinuousOn P (Icc 0 (1 / 2)) := by
    have hM_cont : ContinuousOn M (Icc 0 (1 / 2)) := fun s hs ↦
      ((continuous_const.sub continuous_id').continuousAt.log
        (by dsimp; linarith [hs.2])).continuousWithinAt
    have hL_cont : ContinuousOn L (Icc 0 (1 / 2)) := fun t ht ↦ by
      by_cases ht0 : t = 0
      · subst ht0; rw [ContinuousWithinAt, show L 0 = 0 by simp [L]]
        refine squeeze_zero_norm' (a := fun s ↦ 2 * |s * Real.log s|)
          (by filter_upwards [self_mem_nhdsWithin] with s hs
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hs.1]
              calc |Real.log s| * |Real.log (1 - s)|
                  ≤ |Real.log s| * (2 * s) := mul_le_mul_of_nonneg_left
                    (abs_log_one_sub_le_two_mul hs.1 hs.2) (abs_nonneg _)
                _ = 2 * (s * |Real.log s|) := by ring)
          (by simpa using ((Real.continuous_mul_log.continuousAt (x := 0)).tendsto.abs.const_mul
            (2 : ℝ)).mono_left nhdsWithin_le_nhds)
      · exact ((Real.continuousAt_log ht0).continuousWithinAt).mul (hM_cont t ht)
    exact ((((hL_cont.pow 2).const_mul _).mul hM_cont).add
      ((hL_cont.const_mul _).mul (hM_cont.pow 3))).sub ((hM_cont.pow 5).const_mul _)
  have hptwise : EqOn (fun t : ℝ ↦ |1 / (1 - t) ^ 2| • G (t / (1 - t)))
      (fun t : ℝ ↦ ((1 / 8 : ℝ) * H t + (1 / 8 : ℝ) * H (1 - t)) + P' t) (Ioo 0 (1 / 2)) :=
    fun t ht ↦ by
      have h1mt : 0 < 1 - t := by linarith [ht.2]
      simp only [G, H, P', smul_eq_mul, abs_of_pos (div_pos zero_lt_one (sq_pos_of_pos h1mt)),
        sub_sub_cancel]
      rw [show 1 + t / (1 - t) = (1 - t)⁻¹ by field_simp [h1mt.ne']; ring,
        Real.log_inv, Real.log_div ht.1.ne' h1mt.ne']; field_simp [ht.1.ne', h1mt.ne']; ring
  have hHs_int : IntegrableOn (fun t : ℝ ↦ (1 / 8 : ℝ) * H t + (1 / 8 : ℝ) * H (1 - t))
      (Ioo 0 (1 / 2)) := (hH_half1.const_mul _).add (hH_refl_int.const_mul _)
  have hP'_int : IntegrableOn P' (Ioo 0 (1 / 2)) :=
    (hG_pull_int.sub hHs_int).congr_fun
      (fun t ht ↦ by
        have hp := hptwise ht; simp only [Pi.sub_apply, smul_eq_mul] at hp ⊢; linarith)
      measurableSet_Ioo
  have hP_int_ev : (∫ t in Ioo (0 : ℝ) (1 / 2), P' t) = 0 := by
    rw [integral_Ioo_eq_sub_of_hasDerivAt (by norm_num) hP_cont hP_deriv hP'_int]
    dsimp only [P, L, M]; rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_zero, Real.log_one]
    ring
  have hG_ev : (∫ v in Ioo (0 : ℝ) 1, G v) =
      3 * (2 * (riemannZeta 5).re - linearEulerSum 1 4) := by
    rw [hG_pull_ev, setIntegral_congr_fun measurableSet_Ioo hptwise,
      integral_add hHs_int hP'_int, integral_add (hH_half1.const_mul _) (hH_refl_int.const_mul _),
      integral_const_mul, integral_const_mul, hP_int_ev]
    linarith [hH_sum]
  have hG_split : (∫ v in Ioo (0 : ℝ) 1, G v) =
      (∫ v in Ioo (0 : ℝ) 1, Real.log v * Real.log (1 + v) ^ 3 / v) +
        (1 / 8 : ℝ) * (∫ v in Ioo (0 : ℝ) 1, Real.log v ^ 4 / (1 + v)) -
        (1 / 2 : ℝ) * (∫ v in (0 : ℝ)..1, Real.log (1 + v) ^ 4 / v) := by
    dsimp only [G]
    rw [integral_sub (f := fun v ↦ Real.log v * Real.log (1 + v) ^ 3 / v +
        (1 / 8 : ℝ) * (Real.log v ^ 4 / (1 + v)))
        (Integrable.add hM_int (hIv4_int.const_mul _)) (hIl4_int.const_mul _),
      integral_add hM_int (hIv4_int.const_mul _), integral_const_mul, integral_const_mul,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hIl4_ev := MultipleZeta.integral_log_one_add_pow_div_self (q := 4) (by omega)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hIl4_ev
  norm_num [Nat.factorial] at hIl4_ev
  rw [polylog_one_one_half, polylog_two_one_half, polylog_three_one_half,
    polylog_eq_riemannZeta_re (k := 3) (by omega), polylog_two_one,
    show Real.pi ^ 2 = 6 * (riemannZeta 2).re by linarith [Harmonic.riemannZeta_two_re]]
    at hIl4_ev
  rw [hG_split, hIv4_ev, hIl4_ev, linearEulerSum_one_four] at hG_ev
  linarith

private lemma integral_Ioo_pow_mul_neg_log_one_sub (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ k * (-Real.log (1 - x))) (Ioo 0 1) ∧
      (∫ x in Ioo (0 : ℝ) 1, x ^ k * (-Real.log (1 - x))) =
        genHarmonic (k + 1) 1 / ((k : ℝ) + 1) := by
  have hint := by simpa only [pow_one] using integrableOn_Ioo_pow_mul_log_one_sub_pow k 1
  have hgeom : ∀ x : ℝ, x ^ (k + 1) - 1 = -(1 - x) * ∑ j ∈ Finset.range (k + 1), x ^ j :=
    fun x ↦ by linarith [geom_sum_mul_neg x (k + 1)]
  let B : ℝ → ℝ := fun x ↦ (x ^ (k + 1) - 1) / ((k : ℝ) + 1) * (-Real.log (1 - x))
  let B' : ℝ → ℝ := fun x ↦
    x ^ k * (-Real.log (1 - x)) - 1 / ((k : ℝ) + 1) * ∑ j ∈ Finset.range (k + 1), x ^ j
  have hB_cont : ContinuousOn B (Icc 0 1) := by
    let C : ℝ → ℝ := fun x ↦ ((∑ j ∈ Finset.range (k + 1), x ^ j) / ((k : ℝ) + 1)) *
      ((1 - x) * Real.log (1 - x))
    have hC_cont : Continuous C := ((continuous_sum_range_pow (k + 1)).div_const _).mul
      (Real.continuous_mul_log.comp (continuous_const.sub continuous_id'))
    refine hC_cont.continuousOn.congr fun x _ ↦ ?_
    dsimp only [B, C]; by_cases hx1 : x = 1
    · subst hx1; simp
    · rw [hgeom x]; ring
  have hB_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt B (B' x) x := fun x hx ↦ by
    have h1mx : 1 - x ≠ 0 := by linarith [hx.2]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hd1 : HasDerivAt (fun y : ℝ ↦ (y ^ (k + 1) - 1) / ((k : ℝ) + 1)) (x ^ k) x :=
      (((hasDerivAt_pow (k + 1) x).sub_const 1).div_const ((k : ℝ) + 1)).congr_deriv
        (by push_cast; field_simp [hk1])
    have hd2 : HasDerivAt (fun y : ℝ ↦ -Real.log (1 - y)) (1 / (1 - x)) x :=
      ((((hasDerivAt_id' x).const_sub 1).log h1mx).fun_neg).congr_deriv (by ring)
    refine (hd1.mul hd2).congr_deriv ?_
    dsimp only [B']; rw [hgeom x]; field_simp [hk1, h1mx]; ring
  have hs_int : IntegrableOn (fun x : ℝ ↦ 1 / ((k : ℝ) + 1) * ∑ j ∈ Finset.range (k + 1), x ^ j)
      (Ioo 0 1) := ((continuous_sum_range_pow (k + 1)).continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self).const_mul _
  have hftc := integral_Ioo_eq_sub_of_hasDerivAt zero_le_one hB_cont hB_deriv (hint.sub hs_int)
  rw [show B 1 - B 0 = 0 by simp [B]] at hftc; dsimp only [B'] at hftc
  rw [integral_sub hint hs_int, integral_const_mul,
    integral_finsetSum _ fun j _ ↦ (continuous_pow j).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self,
    show (∑ j ∈ Finset.range (k + 1), ∫ x in Ioo (0 : ℝ) 1, x ^ j) = genHarmonic (k + 1) 1 by
      rw [genHarmonic_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simpa only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one,
          Real.rpow_neg_one, one_div] using
            (integrableOn_and_integral_Ioo_neg_log_pow_mul_pow 0 j).2] at hftc
  refine ⟨hint, by rw [one_div, mul_comm] at hftc; rw [div_eq_mul_inv]; linarith⟩

private lemma integrableOn_and_integral_Ioo_pow_mul_log_one_sub_sq (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * Real.log (1 - x) ^ 2) (Ioo 0 1) ∧
      (∫ x in Ioo (0 : ℝ) 1, x ^ n * Real.log (1 - x) ^ 2) =
        (genHarmonic (n + 1) 1 ^ 2 + genHarmonic (n + 1) 2) / ((n : ℝ) + 1) := by
  have hgeom : ∀ x : ℝ, x ^ (n + 1) - 1 = -(1 - x) * ∑ k ∈ Finset.range (n + 1), x ^ k :=
    fun x ↦ by linarith [geom_sum_mul_neg x (n + 1)]
  have hint : IntegrableOn (fun x : ℝ ↦ x ^ n * Real.log (1 - x) ^ 2) (Ioo 0 1) := by
    simpa only [neg_sq] using integrableOn_Ioo_pow_mul_log_one_sub_pow n 2
  refine ⟨hint, ?_⟩
  let A : ℝ → ℝ := fun x ↦ (x ^ (n + 1) - 1) / ((n : ℝ) + 1) * Real.log (1 - x) ^ 2
  let A' : ℝ → ℝ := fun x ↦ x ^ n * Real.log (1 - x) ^ 2 -
    2 / ((n : ℝ) + 1) * ∑ k ∈ Finset.range (n + 1), x ^ k * (-Real.log (1 - x))
  have hA_cont : ContinuousOn A (Icc 0 1) := by
    let C : ℝ → ℝ := fun x ↦ -((∑ k ∈ Finset.range (n + 1), x ^ k) / ((n : ℝ) + 1)) *
      (4 * (Real.sqrt (1 - x) * Real.log (Real.sqrt (1 - x))) ^ 2)
    have hC_cont : Continuous C := (((continuous_sum_range_pow (n + 1)).div_const _).neg).mul
      (continuous_const.mul
        ((Real.continuous_mul_log.comp (continuous_const.sub continuous_id').sqrt).pow 2))
    refine hC_cont.continuousOn.congr fun x hx ↦ ?_
    dsimp only [A, C]; by_cases hx1 : x = 1
    · subst hx1; simp
    · have hsq : Real.sqrt (1 - x) ^ 2 = 1 - x :=
        Real.sq_sqrt (sub_pos.mpr (lt_of_le_of_ne hx.2 hx1)).le
      have hlog : Real.log (1 - x) = 2 * Real.log (Real.sqrt (1 - x)) := by
        conv_lhs => rw [← hsq, Real.log_pow]; norm_num
      rw [hgeom x, hlog]; simp only [mul_pow, hsq]; ring
  have hA_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt A (A' x) x := fun x hx ↦ by
    have h1mx : 1 - x ≠ 0 := by linarith [hx.2]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hd1 : HasDerivAt (fun y : ℝ ↦ (y ^ (n + 1) - 1) / ((n : ℝ) + 1)) (x ^ n) x :=
      (((hasDerivAt_pow (n + 1) x).sub_const 1).div_const ((n : ℝ) + 1)).congr_deriv
        (by push_cast; field_simp [hn1])
    have hd2 : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y) ^ 2)
        (-2 * Real.log (1 - x) / (1 - x)) x :=
      ((((hasDerivAt_id' x).const_sub 1).log h1mx).fun_pow 2).congr_deriv (by ring)
    refine (hd1.mul hd2).congr_deriv ?_; dsimp only [A']
    rw [show (x ^ (n + 1) - 1) / ((n : ℝ) + 1) * (-2 * Real.log (1 - x) / (1 - x)) =
      -(2 / ((n : ℝ) + 1) * ((∑ k ∈ Finset.range (n + 1), x ^ k) * (-Real.log (1 - x)))) by
        rw [hgeom x]; field_simp [hn1, h1mx], Finset.sum_mul]; ring
  have hsum_int : IntegrableOn
      (fun x : ℝ ↦ ∑ k ∈ Finset.range (n + 1), x ^ k * (-Real.log (1 - x))) (Ioo 0 1) :=
    integrable_finsetSum _ fun k _ ↦ (integral_Ioo_pow_mul_neg_log_one_sub k).1
  have hftc := integral_Ioo_eq_sub_of_hasDerivAt zero_le_one hA_cont hA_deriv
    (hint.sub (hsum_int.const_mul _))
  rw [show A 1 - A 0 = 0 by simp [A]] at hftc; dsimp only [A'] at hftc
  rw [integral_sub hint (hsum_int.const_mul _), integral_const_mul,
    integral_finsetSum _ fun k _ ↦ (integral_Ioo_pow_mul_neg_log_one_sub k).1] at hftc
  have hsum_ev : 2 * (∑ k ∈ Finset.range (n + 1), ∫ x in Ioo (0 : ℝ) 1,
      x ^ k * (-Real.log (1 - x))) = genHarmonic (n + 1) 1 ^ 2 + genHarmonic (n + 1) 2 := by
    simp_rw [(integral_Ioo_pow_mul_neg_log_one_sub _).2]
    have h2 := genHarmonic_natCast_eq_sum_range (n + 1) 2; simp only [Nat.cast_ofNat] at h2
    rw [show (∑ k ∈ Finset.range (n + 1), genHarmonic (k + 1) 1 / ((k : ℝ) + 1)) =
      (∑ k ∈ Finset.range (n + 1), genHarmonic k 1 / ((k : ℝ) + 1)) + genHarmonic (n + 1) 2 by
        rw [h2, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [genHarmonic_succ k 1, Real.rpow_neg_one]; push_cast
          field_simp [show (k : ℝ) + 1 ≠ 0 by positivity],
      mul_add, two_mul_sum_genHarmonic_div_succ (n + 1)]; ring
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [show (∫ x in Ioo (0 : ℝ) 1, x ^ n * Real.log (1 - x) ^ 2) =
    (2 * ∑ k ∈ Finset.range (n + 1), ∫ x in Ioo (0 : ℝ) 1, x ^ k * (-Real.log (1 - x))) /
      ((n : ℝ) + 1) by field_simp [hn1] at hftc ⊢; linarith, hsum_ev]

private lemma integrableOn_and_integral_I_B_sub_third_M :
    IntegrableOn (fun x : ℝ ↦ Real.log (1 - x) ^ 2 * polylog 2 (-x) / x) (Ioo 0 1) ∧
    (∫ x in Ioo (0 : ℝ) 1, Real.log (1 - x) ^ 2 * polylog 2 (-x) / x) -
      1 / 3 * (∫ v in Ioo (0 : ℝ) 1, Real.log v * Real.log (1 + v) ^ 3 / v) =
      -(1 / 4) * (riemannZeta 2).re * (riemannZeta 3).re - 9 / 8 * (riemannZeta 5).re := by
  have hs_sq := summable_genHarmonic_sq_div_pow_of_lt (q := 3) (s := 1) (by omega) (by norm_num)
  have hs_h2 : Summable (fun n : ℕ ↦ genHarmonic (n + 1) 2 / ((n : ℝ) + 1) ^ 3) :=
    Summable.of_nonneg_of_le (fun _ ↦ div_nonneg (genHarmonic_nonneg _ _) (by positivity))
      (fun n ↦ by
        have hpow := (pow_le_pow_left₀ (by positivity)
          (show ((n + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) by push_cast; linarith) 3).trans
          (le_of_eq (by ring : (2 * ((n : ℝ) + 1)) ^ 3 = 8 * ((n : ℝ) + 1) ^ 3))
        rw [show 8 * (genHarmonic (n + 1) (2 : ℕ) / (((n + 1 : ℕ) : ℝ) + 1) ^ 3) =
          8 * genHarmonic (n + 1) 2 / (((n + 1 : ℕ) : ℝ) + 1) ^ 3 by norm_num; ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [genHarmonic_nonneg (n + 1) 2])
      (((summable_nat_add_iff 1).mpr (summable_genHarmonic_sub_one_div_pow (n := 2) (m := 3)
        (by omega) (by omega))).mul_left 8)
  obtain ⟨hIB_int, hs1, hIB_tsum⟩ := integrableOn_and_integral_Ioo_of_tsum_alt
    (g := fun x ↦ Real.log (1 - x) ^ 2 * polylog 2 (-x) / x) (s := fun n ↦ (-1 : ℝ) ^ (n + 1))
    (G := fun n x ↦ (1 / ((n : ℝ) + 1) ^ 2) * (x ^ n * Real.log (1 - x) ^ 2))
    (a := fun n ↦ (genHarmonic (n + 1) 1 ^ 2 + genHarmonic (n + 1) 2) / ((n : ℝ) + 1) ^ 3)
    (((cont_log_one_sub_Ioo.pow 2).mul cont_polylog_two_neg_Ioo).div
      continuousOn_id fun _ hx ↦ hx.1.ne')
    (fun _ ↦ by simp)
    (fun x hx ↦ by
      dsimp only; rw [polylog_def, mul_div_assoc, div_eq_mul_inv, ← tsum_mul_right,
        ← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      rw [← div_eq_mul_inv, show (-x) ^ (n + 1) = (-1 : ℝ) ^ (n + 1) * (x ^ n * x) by
        rw [neg_eq_neg_one_mul x, mul_pow, pow_succ, pow_succ]]
      field_simp [hx.1.ne'])
    (fun n ↦ (integrableOn_and_integral_Ioo_pow_mul_log_one_sub_sq n).1.const_mul _)
    (fun _ _ hx ↦ mul_nonneg (by positivity) (mul_nonneg (pow_nonneg hx.1.le _) (sq_nonneg _)))
    (fun n ↦ by
      rw [integral_const_mul, (integrableOn_and_integral_Ioo_pow_mul_log_one_sub_sq n).2]
      field_simp [show (n : ℝ) + 1 ≠ 0 by positivity])
    ((hs_sq.add hs_h2).congr fun _ ↦ by ring)
  refine ⟨hIB_int, ?_⟩
  obtain ⟨_, hs2, hM_tsum⟩ := integrableOn_and_integral_log_mul_log_one_add_cube_div_tsum
  have hs_a23 : Summable (fun n : ℕ ↦
      (-1 : ℝ) ^ (n + 1) * genHarmonic (n + 1) 2 / ((n : ℝ) + 1) ^ 3) :=
    ((summable_altEulerSum (p := 2) (q := 3) (by omega) (by omega)).neg).congr fun n ↦ by
      rw [pow_succ]; norm_num; ring
  have hs_a14 : Summable (fun n : ℕ ↦
      (-1 : ℝ) ^ (n + 1) * genHarmonic (n + 1) 1 / ((n : ℝ) + 1) ^ 4) :=
    ((summable_altEulerSum (p := 1) (q := 4) le_rfl (by omega)).neg).congr fun n ↦ by
      rw [pow_succ]; norm_num; ring
  have hs_z5 := summable_polylog_of_abs_le_one (k := 5) (by omega) (z := -1) (by norm_num)
  have hterm : (fun n : ℕ ↦ (-1 : ℝ) ^ (n + 1) *
        ((genHarmonic (n + 1) 1 ^ 2 + genHarmonic (n + 1) 2) / ((n : ℝ) + 1) ^ 3) -
      (-1 : ℝ) ^ (n + 1) * ((genHarmonic n 1 ^ 2 - genHarmonic n 2) / ((n : ℝ) + 1) ^ 3)) =
      fun n : ℕ ↦ (2 * ((-1 : ℝ) ^ (n + 1) * genHarmonic (n + 1) 2 / ((n : ℝ) + 1) ^ 3) +
        2 * ((-1 : ℝ) ^ (n + 1) * genHarmonic (n + 1) 1 / ((n : ℝ) + 1) ^ 4)) -
        2 * ((-1 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 5) := by
    ext n
    have hgh1 : genHarmonic n 1 = genHarmonic (n + 1) 1 - 1 / ((n : ℝ) + 1) := by
      rw [genHarmonic_succ n 1, Real.rpow_neg_one]; push_cast; ring
    have hgh2 : genHarmonic n 2 = genHarmonic (n + 1) 2 - 1 / ((n : ℝ) + 1) ^ 2 := by
      rw [genHarmonic_succ n 2, show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (by positivity), Real.rpow_natCast]; push_cast; ring
    rw [hgh1, hgh2]; field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]; ring
  rw [hIB_tsum, hM_tsum, show 1 / 3 * (3 * ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) *
    ((genHarmonic n 1 ^ 2 - genHarmonic n 2) / ((n : ℝ) + 1) ^ 3)) =
    ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) *
      ((genHarmonic n 1 ^ 2 - genHarmonic n 2) / ((n : ℝ) + 1) ^ 3) by ring,
    ← hs1.tsum_sub hs2, hterm,
    ((hs_a23.mul_left 2).add (hs_a14.mul_left 2)).tsum_sub (hs_z5.mul_left 2),
    (hs_a23.mul_left 2).tsum_add (hs_a14.mul_left 2), tsum_mul_left, tsum_mul_left, tsum_mul_left]
  have htsum : ∀ {p q : ℕ}, 1 ≤ p → 2 ≤ q →
      (∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * genHarmonic (n + 1) (p : ℝ) / ((n : ℝ) + 1) ^ q) =
        -altEulerSum p q := by
    intro p q hp hq
    have hsum := (summable_altEulerSum hp hq).hasSum.neg
    rw [← altEulerSum_def] at hsum
    exact (hsum.congr_fun fun n ↦ by rw [pow_succ]; ring).tsum_eq
  have ha23 := htsum (p := 2) (q := 3) (by omega) (by omega)
  have ha14 := htsum (p := 1) (q := 4) le_rfl (by omega)
  have halt23 : altEulerSum 2 3 =
      -(11 / 32) * (riemannZeta 5).re + 5 / 8 * (riemannZeta 2).re * (riemannZeta 3).re := by
    rw [altEulerSum_eq_dyadic (by omega) (by omega), linearEulerSum_two_three,
      oddHarmonicEulerSum_two_three]
    norm_num; ring
  have halt14 : altEulerSum 1 4 =
      59 / 32 * (riemannZeta 5).re - 1 / 2 * (riemannZeta 2).re * (riemannZeta 3).re := by
    rw [altEulerSum_eq_dyadic le_rfl (by omega), linearEulerSum_one_four,
      oddHarmonicEulerSum_one_four]
    norm_num; ring
  simp only [Nat.cast_one, Nat.cast_ofNat] at ha23 ha14
  rw [ha23, ha14, ← polylog_def, polylog_neg_one_eq (by omega), halt23, halt14]; norm_num; ring

private lemma integral_I_B_add_I_D :
    (∫ x in Ioo (0 : ℝ) 1, Real.log (1 - x) ^ 2 * polylog 2 (-x) / x) +
      (∫ x in Ioo (0 : ℝ) 1, Real.log (1 + x) ^ 2 * polylog 2 (-x) / x) =
      5 / 8 * (riemannZeta 2).re * (riemannZeta 3).re - 95 / 32 * (riemannZeta 5).re := by
  obtain ⟨hIB_int, _⟩ := integrableOn_and_integral_I_B_sub_third_M
  have hID_int := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    intervalIntegrable_log_one_add_sq_mul_polylog_two_neg_div
  obtain ⟨hEp_int, hEp_ev⟩ := integrableOn_and_integral_E_plus
  obtain ⟨hJ_int, hJ_ev⟩ := integrableOn_and_integral_J_chi
  obtain ⟨hK_int, hEm_int, hKE_ev⟩ := integrableOn_and_integral_K_sub_quarter_E
  rw [← integral_add hIB_int hID_int]
  let P1 : ℝ → ℝ := fun x ↦
    (1 / 4 : ℝ) * (Real.log (1 - x ^ 2) ^ 2 * (polylog 2 x + polylog 2 (-x)) / x)
  let P2 : ℝ → ℝ := fun x ↦ Real.artanh x ^ 2 * (polylog 2 x + polylog 2 (-x)) / x
  let P3 : ℝ → ℝ := fun x ↦
    (1 / 4 : ℝ) * (Real.log (1 - x ^ 2) ^ 2 * (polylog 2 x - polylog 2 (-x)) / x)
  let P4 : ℝ → ℝ := fun x ↦ Real.artanh x ^ 2 * (polylog 2 x - polylog 2 (-x)) / x
  have hcongr : EqOn (fun x : ℝ ↦ Real.log (1 - x) ^ 2 * polylog 2 (-x) / x +
      Real.log (1 + x) ^ 2 * polylog 2 (-x) / x) (fun x ↦ (P1 x + (P2 x - P3 x)) - P4 x)
      (Ioo 0 1) := fun x hx ↦ by
    have hl2 : Real.log (1 - x ^ 2) = Real.log (1 + x) + Real.log (1 - x) := by
      rw [show 1 - x ^ 2 = (1 + x) * (1 - x) by ring,
        Real.log_mul (by linarith [hx.1]) (by linarith [hx.2])]
    simp only [P1, P2, P3, P4]; rw [artanh_eq_sub_log (abs_lt_one_Ioo hx), hl2]; ring
  have hP1 : IntegrableOn P1 (Ioo 0 1) := hEp_int.const_mul _
  have hP3 : IntegrableOn P3 (Ioo 0 1) := hEm_int.const_mul _
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
    integral_sub (f := fun x ↦ P1 x + (P2 x - P3 x)) (hP1.add (hK_int.sub hP3)) hJ_int,
    integral_add (g := fun x ↦ P2 x - P3 x) hP1 (hK_int.sub hP3), integral_sub hK_int hP3]
  dsimp only [P1, P2, P3, P4]
  rw [integral_const_mul, integral_const_mul, hEp_ev, hJ_ev]; linarith

/-- Closed-form evaluation of the weight-five logarithmic-dilogarithm integral
`\int_0^1 \frac{\log(1 + x)^2\,\mathrm{Li}_2(-x)}{x}\,dx`. -/
theorem integral_log_one_add_sq_mul_polylog_two_neg_div :
    ∫ x in (0 : ℝ)..1, Real.log (1 + x) ^ 2 * polylog 2 (-x) / x =
      2 / 15 * Real.log 2 ^ 5 - 2 / 3 * Real.log 2 ^ 3 * (riemannZeta 2).re +
        7 / 4 * Real.log 2 ^ 2 * (riemannZeta 3).re -
        1 / 8 * (riemannZeta 2).re * (riemannZeta 3).re -
        125 / 32 * (riemannZeta 5).re +
        4 * Real.log 2 * polylog 4 (1 / 2) +
        4 * polylog 5 (1 / 2) := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hsum := integral_I_B_add_I_D
  have hdiff := integrableOn_and_integral_I_B_sub_third_M.2
  have hM := integral_log_mul_log_one_add_cube_div
  linarith

end Papers.arxiv_2304_11614
