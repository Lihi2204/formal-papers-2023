module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Necdet Batir, "Logarithmic integrals with
   applications to BBP and Euler-type sums", arXiv:2302.06640 (v1),
   https://arxiv.org/abs/2302.06640. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06640.ParametricLogIntegrals

import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Calculus.RealCharts

/-!
# Higher-Denominator Logarithmic Integral Families for `1 / 2 < q`

This module formalizes under standard Lean axioms the higher-denominator digamma-series
evaluations of `∫ x in 0..1, (x ^ (p * q - 2) + 1) * log (x ^ q + 1) / (x ^ (p * q) + 1)` for
`p = 2` and `p = 3` and `1 / 2 < q` from Section 2 of Necdet Batir, *Logarithmic integrals with
applications to BBP and Euler-type sums* (`arXiv:2302.06640v1`).

## Main declarations

* `intervalIntegrable_rpow_two_mul_log_div_rpow_two_mul_add_one`,
  `summable_batir_two_mul_digamma_series`,
  `integral_unit_rpow_two_mul_log_div_rpow_two_mul_add_one`.
* `intervalIntegrable_rpow_three_mul_log_div_rpow_three_mul_add_one`,
  `summable_batir_three_mul_digamma_series`,
  `integral_unit_rpow_three_mul_log_div_rpow_three_mul_add_one`.

## Source correspondence

* `\label{Theorem2.7}`: `intervalIntegrable_rpow_two_mul_log_div_rpow_two_mul_add_one`,
  `summable_batir_two_mul_digamma_series`,
  `integral_unit_rpow_two_mul_log_div_rpow_two_mul_add_one`.
* `\label{Theorem2.8}`: `intervalIntegrable_rpow_three_mul_log_div_rpow_three_mul_add_one`,
  `summable_batir_three_mul_digamma_series`,
  `integral_unit_rpow_three_mul_log_div_rpow_three_mul_add_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_06640

open Filter MeasureTheory Real Set
open scoped Nat Topology

/-! ### Higher-denominator logarithmic families for `1 / 2 < q` -/

private lemma mul_one_sub_le_quarter (s : ℝ) : s * (1 - s) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (s - 1 / 2)]

private lemma integral_batirCompKernel_mul {q : ℝ} (hq : 0 < q) (k : ℕ) :
    (∫ u in Ioi (0 : ℝ), batirCompKernel q ((k : ℝ) * q) u) =
      -(1 / q) * ∫ t in Ioo (0 : ℝ) 1,
        t ^ (((k : ℝ) - 1 / q) - 1) * (1 - t) ^ (1 / q - 1) * log t /
          (t ^ k + (1 - t) ^ k) := by
  have hrpow : (∫ u in Ioi (0 : ℝ), batirCompKernel q ((k : ℝ) * q) u) =
      (1 / q) * ∫ y in Ioi (0 : ℝ),
        y ^ ((k : ℝ) - 1 - 1 / q) * (log (y + 1) - log y) / (y ^ k + 1) := by
    rw [← integral_comp_rpow_Ioi_of_pos
      (g := fun y : ℝ ↦ y ^ ((k : ℝ) - 1 - 1 / q) * (log (y + 1) - log y) / (y ^ k + 1)) hq,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    have hu_pow : u ^ (q - 1) * (u ^ q) ^ ((k : ℝ) - 1 - 1 / q) = u ^ ((k : ℝ) * q - 2) := by
      rw [← rpow_mul hu.le, ← rpow_add hu]; congr 1; field_simp [hq.ne']; ring
    have hu_kq : (u ^ q) ^ k = u ^ ((k : ℝ) * q) := by
      rw [← rpow_natCast, ← rpow_mul hu.le, mul_comm]
    rw [smul_eq_mul, batirCompKernel_def, log_rpow hu, hu_kq]
    calc u ^ ((k : ℝ) * q - 2) * (log (u ^ q + 1) - q * log u) / (u ^ ((k : ℝ) * q) + 1)
        = (1 / q) * (q * (u ^ (q - 1) * (u ^ q) ^ ((k : ℝ) - 1 - 1 / q)) *
            (log (u ^ q + 1) - q * log u) / (u ^ ((k : ℝ) * q) + 1)) := by
              rw [hu_pow]; field_simp [hq.ne']
      _ = 1 / q * (q * u ^ (q - 1) *
            ((u ^ q) ^ ((k : ℝ) - 1 - 1 / q) * (log (u ^ q + 1) - q * log u) /
              (u ^ ((k : ℝ) * q) + 1))) := by ring
  have hchart : (fun t : ℝ ↦ t / (1 - t)) '' Ioo (0 : ℝ) 1 = Ioi (0 : ℝ) := by
    rw [TauCeti.image_div_one_sub_Ioo (u0 := 0) zero_lt_one]; norm_num
  have hpull : (∫ y in Ioi (0 : ℝ),
      y ^ ((k : ℝ) - 1 - 1 / q) * (log (y + 1) - log y) / (y ^ k + 1)) =
      -∫ t in Ioo (0 : ℝ) 1,
        t ^ (((k : ℝ) - 1 / q) - 1) * (1 - t) ^ (1 / q - 1) * log t /
          (t ^ k + (1 - t) ^ k) := by
    rw [← hchart, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun t ht ↦ (TauCeti.hasDerivAt_div_one_sub (ne_of_lt ht.2)).hasDerivWithinAt)
      (TauCeti.strictMonoOn_div_one_sub.injOn.mono Ioo_subset_Iio_self), ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    have hlog : log (t / (1 - t) + 1) - log (t / (1 - t)) = -log t := by
      have hadd : t / (1 - t) + 1 = (1 - t)⁻¹ := by field_simp [ht1.ne']; ring
      rw [hadd, log_inv, log_div ht.1.ne' ht1.ne']; ring
    have hden : (t / (1 - t)) ^ k + 1 = (t ^ k + (1 - t) ^ k) / (1 - t) ^ k := by
      rw [div_pow]; field_simp [(pow_pos ht1 k).ne']
    have h1t_pow : (1 - t) ^ k / ((1 - t) ^ 2 * (1 - t) ^ ((k : ℝ) - 1 - 1 / q)) =
        (1 - t) ^ (1 / q - 1) := by
      rw [← rpow_natCast (1 - t) k, ← rpow_natCast (1 - t) 2, Nat.cast_ofNat, ← rpow_add ht1,
        ← rpow_sub ht1]
      congr 1; ring
    have hpos_den : 0 < t ^ k + (1 - t) ^ k := add_pos (pow_pos ht.1 k) (pow_pos ht1 k)
    rw [smul_eq_mul, abs_of_pos (inv_pos.mpr (pow_pos ht1 2)), div_rpow ht.1.le ht1.le,
      hlog, hden, show (k : ℝ) - 1 - 1 / q = ((k : ℝ) - 1 / q) - 1 by ring]
    calc ((1 - t) ^ 2)⁻¹ * (t ^ (((k : ℝ) - 1 / q) - 1) / (1 - t) ^ (((k : ℝ) - 1 / q) - 1) *
          -log t / ((t ^ k + (1 - t) ^ k) / (1 - t) ^ k))
        = -(t ^ (((k : ℝ) - 1 / q) - 1) *
            ((1 - t) ^ k / ((1 - t) ^ 2 * (1 - t) ^ (((k : ℝ) - 1 / q) - 1))) * log t /
            (t ^ k + (1 - t) ^ k)) := by
              field_simp [ht1.ne', (pow_pos ht1 k).ne',
                (rpow_pos_of_pos ht1 (((k : ℝ) - 1 / q) - 1)).ne', hpos_den.ne']
      _ = -(t ^ (((k : ℝ) - 1 / q) - 1) * (1 - t) ^ (1 / q - 1) * log t /
            (t ^ k + (1 - t) ^ k)) := by
              rw [show ((k : ℝ) - 1 / q) - 1 = (k : ℝ) - 1 - 1 / q by ring, h1t_pow]
  rw [hrpow, hpull]; ring

private lemma summable_and_integral_beta_log_geom {a₀ b₀ c : ℝ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀)
    (hc0 : 0 ≤ c) (hc4 : c < 4) :
    Summable (fun n : ℕ ↦
      c ^ n * (Gamma (a₀ + (n : ℝ)) * Gamma (b₀ + (n : ℝ)) /
        Gamma ((a₀ + (n : ℝ)) + (b₀ + (n : ℝ))) *
        (digamma (a₀ + (n : ℝ)) - digamma ((a₀ + (n : ℝ)) + (b₀ + (n : ℝ)))))) ∧
      (∫ t in Ioo (0 : ℝ) 1,
        t ^ (a₀ - 1) * (1 - t) ^ (b₀ - 1) * log t / (1 - c * t * (1 - t))) =
        ∑' n : ℕ,
          c ^ n * (Gamma (a₀ + (n : ℝ)) * Gamma (b₀ + (n : ℝ)) /
            Gamma ((a₀ + (n : ℝ)) + (b₀ + (n : ℝ))) *
            (digamma (a₀ + (n : ℝ)) - digamma ((a₀ + (n : ℝ)) + (b₀ + (n : ℝ))))) := by
  let F : ℕ → ℝ → ℝ := fun n t ↦
    c ^ n * (t ^ ((a₀ + (n : ℝ)) - 1) * (1 - t) ^ ((b₀ + (n : ℝ)) - 1) * log t)
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Ioo (0 : ℝ) 1)) := fun n ↦
    (integrableOn_Ioo_rpow_mul_one_sub_rpow_mul_log
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (by linarith [Nat.cast_nonneg (α := ℝ) n])).const_mul _
  have hF_val : ∀ n : ℕ, (∫ t in Ioo (0 : ℝ) 1, F n t) =
      c ^ n * (Gamma (a₀ + (n : ℝ)) * Gamma (b₀ + (n : ℝ)) /
        Gamma ((a₀ + (n : ℝ)) + (b₀ + (n : ℝ))) *
        (digamma (a₀ + (n : ℝ)) - digamma ((a₀ + (n : ℝ)) + (b₀ + (n : ℝ))))) := fun n ↦ by
    dsimp only [F]
    rw [integral_const_mul, integral_Ioo_rpow_mul_one_sub_rpow_mul_log
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith [Nat.cast_nonneg (α := ℝ) n])]
  have hF_pt : ∀ n : ℕ, ∀ t ∈ Ioo (0 : ℝ) 1,
      F n t = (c * t * (1 - t)) ^ n * (t ^ (a₀ - 1) * (1 - t) ^ (b₀ - 1) * log t) := fun n t ht ↦ by
    have ht_pow : t ^ ((a₀ + (n : ℝ)) - 1) = t ^ (a₀ - 1) * t ^ n := by
      rw [← rpow_natCast, ← rpow_add ht.1]; congr 1; ring
    have h1t_pow : (1 - t) ^ ((b₀ + (n : ℝ)) - 1) = (1 - t) ^ (b₀ - 1) * (1 - t) ^ n := by
      rw [← rpow_natCast, ← rpow_add (sub_pos.mpr ht.2)]; congr 1; ring
    dsimp [F]; rw [ht_pow, h1t_pow, mul_pow, mul_pow]; ring
  have hF_nonpos : ∀ n : ℕ, ∀ t ∈ Ioo (0 : ℝ) 1, F n t ≤ 0 := fun n t ht ↦ by
    rw [hF_pt n t ht]
    have hpos1 : 0 ≤ (c * t * (1 - t)) ^ n * (t ^ (a₀ - 1) * (1 - t) ^ (b₀ - 1)) :=
      mul_nonneg (pow_nonneg (mul_nonneg (mul_nonneg hc0 ht.1.le) (sub_nonneg.mpr ht.2.le)) n)
        (mul_nonneg (rpow_nonneg ht.1.le _) (rpow_nonneg (sub_nonneg.mpr ht.2.le) _))
    rw [← mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos hpos1 (log_neg ht.1 ht.2).le
  have hF_norm : ∀ n : ℕ, (∫ t in Ioo (0 : ℝ) 1, ‖F n t‖) = -(∫ t in Ioo (0 : ℝ) 1, F n t) :=
    fun n ↦ by
      rw [← integral_neg]
      exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
        Real.norm_of_nonpos (hF_nonpos n t ht)
  have hbase_int : IntegrableOn
      (fun t : ℝ ↦ -(t ^ (a₀ - 1) * (1 - t) ^ (b₀ - 1) * log t)) (Ioo 0 1) :=
    (integrableOn_Ioo_rpow_mul_one_sub_rpow_mul_log ha₀ hb₀).neg
  have hsum_norm : Summable fun n : ℕ ↦ ∫ t in Ioo (0 : ℝ) 1, ‖F n t‖ := by
    set B₀ : ℝ := ∫ t in Ioo (0 : ℝ) 1, -(t ^ (a₀ - 1) * (1 - t) ^ (b₀ - 1) * log t)
    refine ((summable_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ c / 4)
      (by linarith)).mul_right B₀).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hF_int n).norm (hbase_int.const_mul _) measurableSet_Ioo
      fun t ht ↦ ?_
    rw [Real.norm_of_nonpos (hF_nonpos n t ht), hF_pt n t ht,
      show -((c * t * (1 - t)) ^ n * (t ^ (a₀ - 1) * (1 - t) ^ (b₀ - 1) * log t)) =
        (c * t * (1 - t)) ^ n * -(t ^ (a₀ - 1) * (1 - t) ^ (b₀ - 1) * log t) by ring]
    have hct_le : c * t * (1 - t) ≤ c / 4 := by
      rw [mul_assoc]; nlinarith [mul_one_sub_le_quarter t, hc0]
    have hlog_nn : 0 ≤ -(t ^ (a₀ - 1) * (1 - t) ^ (b₀ - 1) * log t) :=
      neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (rpow_nonneg ht.1.le _) (rpow_nonneg (sub_nonneg.mpr ht.2.le) _))
        (log_neg ht.1 ht.2).le)
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg (mul_nonneg hc0 ht.1.le) (sub_nonneg.mpr ht.2.le)) hct_le n)
      hlog_nn
  have hsum_series : Summable fun n : ℕ ↦
      c ^ n * (Gamma (a₀ + (n : ℝ)) * Gamma (b₀ + (n : ℝ)) /
        Gamma ((a₀ + (n : ℝ)) + (b₀ + (n : ℝ))) *
        (digamma (a₀ + (n : ℝ)) - digamma ((a₀ + (n : ℝ)) + (b₀ + (n : ℝ))))) :=
    (hsum_norm.neg).congr fun n ↦ by rw [← hF_val, hF_norm, neg_neg]
  refine ⟨hsum_series, ?_⟩
  have hhas := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hsum_norm
  have htsum_eq := hhas.tsum_eq
  simp_rw [hF_val] at htsum_eq
  rw [htsum_eq]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hct_lt : c * t * (1 - t) < 1 := by
    rw [mul_assoc]; nlinarith [mul_one_sub_le_quarter t, hc0, hc4]
  have hgeom := ((hasSum_geometric_of_lt_one
    (mul_nonneg (mul_nonneg hc0 ht.1.le) (sub_nonneg.mpr ht.2.le)) hct_lt).mul_right
    (t ^ (a₀ - 1) * (1 - t) ^ (b₀ - 1) * log t)).congr_fun (g := fun n ↦ F n t)
    fun n ↦ hF_pt n t ht
  rw [hgeom.tsum_eq, div_eq_inv_mul]

/-- Interval integrability of `(x ^ (2 * q - 2) + 1) * log (x ^ q + 1) / (x ^ (2 * q) + 1)` on
`[0, 1]` for `1 / 2 < q`. -/
theorem intervalIntegrable_rpow_two_mul_log_div_rpow_two_mul_add_one {q : ℝ} (hq : 1 / 2 < q) :
    IntervalIntegrable
      (fun x : ℝ ↦ (x ^ (2 * q - 2) + 1) * log (x ^ q + 1) / (x ^ (2 * q) + 1))
      MeasureTheory.volume 0 1 :=
  intervalIntegrable_rpow_sub_two_add_one_mul_log_div (by linarith) (by linarith)

/-- Summability of the Gamma–digamma series associated with the `(2 * q)`-denominator logarithmic
integral for `1 / 2 < q`. -/
theorem summable_batir_two_mul_digamma_series {q : ℝ} (hq : 1 / 2 < q) :
    Summable fun n : ℕ ↦
      (2 : ℝ) ^ n * Gamma ((n : ℝ) + 2 - 1 / q) * Gamma ((n : ℝ) + 1 / q) /
        ((2 * n + 1).factorial : ℝ) *
        (digamma ((n : ℝ) + 2 - 1 / q) - digamma (2 * (n : ℝ) + 2)) := by
  have hq0 : 0 < q := by linarith
  have ha₀ : 0 < 2 - 1 / q := sub_pos.mpr ((div_lt_iff₀ hq0).mpr (by linarith))
  refine (summable_and_integral_beta_log_geom ha₀ (by positivity : 0 < 1 / q)
    zero_le_two (by norm_num)).1.congr fun n ↦ ?_
  have hab : (2 - 1 / q + (n : ℝ)) + (1 / q + (n : ℝ)) = (((2 * n + 1 : ℕ) : ℝ) + 1) := by
    push_cast; ring
  rw [hab, Gamma_nat_eq_factorial,
    show (((2 * n + 1 : ℕ) : ℝ) + 1) = 2 * (n : ℝ) + 2 by push_cast; ring,
    show 2 - 1 / q + (n : ℝ) = (n : ℝ) + 2 - 1 / q by ring,
    show 1 / q + (n : ℝ) = (n : ℝ) + 1 / q by ring]
  ring

/-- Evaluation of `∫ x in 0..1, (x ^ (2 * q - 2) + 1) * log (x ^ q + 1) / (x ^ (2 * q) + 1)`
for all `1 / 2 < q`. -/
theorem integral_unit_rpow_two_mul_log_div_rpow_two_mul_add_one {q : ℝ} (hq : 1 / 2 < q) :
    (∫ x in (0 : ℝ)..1, (x ^ (2 * q - 2) + 1) * log (x ^ q + 1) / (x ^ (2 * q) + 1)) =
      1 / (16 * q) * (polygamma 1 ((4 * q - 1) / (4 * q)) -
          polygamma 1 ((2 * q - 1) / (4 * q))) -
        1 / q *
          ∑' n : ℕ,
            (2 : ℝ) ^ n * Gamma ((n : ℝ) + 2 - 1 / q) * Gamma ((n : ℝ) + 1 / q) /
              ((2 * n + 1).factorial : ℝ) *
              (digamma ((n : ℝ) + 2 - 1 / q) - digamma (2 * (n : ℝ) + 2)) := by
  have hq0 : 0 < q := by linarith
  have ha₀ : 0 < 2 - 1 / q := sub_pos.mpr ((div_lt_iff₀ hq0).mpr (by linarith))
  have hmain := (integrableOn_and_integral_batirCompKernel (α := q) (β := 2 * q)
    hq0.le (by linarith)).2
  have hK := integral_batirCompKernel_mul hq0 2
  simp only [Nat.cast_ofNat] at hK
  have hden : (∫ t in Ioo (0 : ℝ) 1,
      t ^ ((2 - 1 / q) - 1) * (1 - t) ^ (1 / q - 1) * log t / (t ^ 2 + (1 - t) ^ 2)) =
      ∫ t in Ioo (0 : ℝ) 1,
        t ^ ((2 - 1 / q) - 1) * (1 - t) ^ (1 / q - 1) * log t / (1 - 2 * t * (1 - t)) :=
    setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
      rw [show t ^ 2 + (1 - t) ^ 2 = 1 - 2 * t * (1 - t) by ring]
  have hser := (summable_and_integral_beta_log_geom ha₀ (by positivity : 0 < 1 / q)
    zero_le_two (by norm_num)).2
  set S : ℝ := ∑' n : ℕ,
    (2 : ℝ) ^ n * Gamma ((n : ℝ) + 2 - 1 / q) * Gamma ((n : ℝ) + 1 / q) /
      ((2 * n + 1).factorial : ℝ) *
      (digamma ((n : ℝ) + 2 - 1 / q) - digamma (2 * (n : ℝ) + 2))
  have htsum : (∑' n : ℕ,
      (2 : ℝ) ^ n * (Gamma (2 - 1 / q + (n : ℝ)) * Gamma (1 / q + (n : ℝ)) /
        Gamma ((2 - 1 / q + (n : ℝ)) + (1 / q + (n : ℝ))) *
        (digamma (2 - 1 / q + (n : ℝ)) -
          digamma ((2 - 1 / q + (n : ℝ)) + (1 / q + (n : ℝ)))))) = S :=
    tsum_congr fun n ↦ by
      have hab : (2 - 1 / q + (n : ℝ)) + (1 / q + (n : ℝ)) = (((2 * n + 1 : ℕ) : ℝ) + 1) := by
        push_cast; ring
      rw [hab, Gamma_nat_eq_factorial,
        show (((2 * n + 1 : ℕ) : ℝ) + 1) = 2 * (n : ℝ) + 2 by push_cast; ring,
        show 2 - 1 / q + (n : ℝ) = (n : ℝ) + 2 - 1 / q by ring,
        show 1 / q + (n : ℝ) = (n : ℝ) + 1 / q by ring]
      ring
  rw [hmain, hK, hden, hser, htsum,
    show 2 * (2 * q) - 1 = 4 * q - 1 by ring, show 2 * (2 * q) = 4 * q by ring,
    show 4 * (2 * q) ^ 2 = 16 * q ^ 2 by ring]
  set P : ℝ := polygamma 1 ((4 * q - 1) / (4 * q)) - polygamma 1 ((2 * q - 1) / (4 * q))
  field_simp [hq0.ne']; ring

/-- Interval integrability of `(x ^ (3 * q - 2) + 1) * log (x ^ q + 1) / (x ^ (3 * q) + 1)` on
`[0, 1]` for `1 / 2 < q`. -/
theorem intervalIntegrable_rpow_three_mul_log_div_rpow_three_mul_add_one {q : ℝ}
    (hq : 1 / 2 < q) :
    IntervalIntegrable
      (fun x : ℝ ↦ (x ^ (3 * q - 2) + 1) * log (x ^ q + 1) / (x ^ (3 * q) + 1))
      MeasureTheory.volume 0 1 :=
  intervalIntegrable_rpow_sub_two_add_one_mul_log_div (by linarith) (by linarith)

/-- Summability of the Gamma–digamma series associated with the `(3 * q)`-denominator logarithmic
integral for `1 / 2 < q`. -/
theorem summable_batir_three_mul_digamma_series {q : ℝ} (hq : 1 / 2 < q) :
    Summable fun n : ℕ ↦
      (3 : ℝ) ^ n * Gamma ((n : ℝ) + 3 - 1 / q) * Gamma ((n : ℝ) + 1 / q) /
        ((2 * n + 2).factorial : ℝ) *
        (digamma (2 * (n : ℝ) + 3) - digamma ((n : ℝ) + 3 - 1 / q)) := by
  have hq0 : 0 < q := by linarith
  have ha₀ : 0 < 3 - 1 / q := sub_pos.mpr ((div_lt_iff₀ hq0).mpr (by linarith))
  refine ((summable_and_integral_beta_log_geom ha₀ (by positivity : 0 < 1 / q)
    (by norm_num : (0 : ℝ) ≤ 3) (by norm_num)).1.neg).congr fun n ↦ ?_
  have hab : (3 - 1 / q + (n : ℝ)) + (1 / q + (n : ℝ)) = (((2 * n + 2 : ℕ) : ℝ) + 1) := by
    push_cast; ring
  rw [hab, Gamma_nat_eq_factorial,
    show (((2 * n + 2 : ℕ) : ℝ) + 1) = 2 * (n : ℝ) + 3 by push_cast; ring,
    show 3 - 1 / q + (n : ℝ) = (n : ℝ) + 3 - 1 / q by ring,
    show 1 / q + (n : ℝ) = (n : ℝ) + 1 / q by ring]
  ring

/-- Evaluation of `∫ x in 0..1, (x ^ (3 * q - 2) + 1) * log (x ^ q + 1) / (x ^ (3 * q) + 1)`
for all `1 / 2 < q`. -/
theorem integral_unit_rpow_three_mul_log_div_rpow_three_mul_add_one {q : ℝ} (hq : 1 / 2 < q) :
    (∫ x in (0 : ℝ)..1, (x ^ (3 * q - 2) + 1) * log (x ^ q + 1) / (x ^ (3 * q) + 1)) =
      1 / (36 * q) * (polygamma 1 ((6 * q - 1) / (6 * q)) -
          polygamma 1 ((3 * q - 1) / (6 * q))) +
        1 / q *
          ∑' n : ℕ,
            (3 : ℝ) ^ n * Gamma ((n : ℝ) + 3 - 1 / q) * Gamma ((n : ℝ) + 1 / q) /
              ((2 * n + 2).factorial : ℝ) *
              (digamma (2 * (n : ℝ) + 3) - digamma ((n : ℝ) + 3 - 1 / q)) := by
  have hq0 : 0 < q := by linarith
  have ha₀ : 0 < 3 - 1 / q := sub_pos.mpr ((div_lt_iff₀ hq0).mpr (by linarith))
  have hmain := (integrableOn_and_integral_batirCompKernel (α := q) (β := 3 * q)
    hq0.le (by linarith)).2
  have hK := integral_batirCompKernel_mul hq0 3
  simp only [Nat.cast_ofNat] at hK
  have hden : (∫ t in Ioo (0 : ℝ) 1,
      t ^ ((3 - 1 / q) - 1) * (1 - t) ^ (1 / q - 1) * log t / (t ^ 3 + (1 - t) ^ 3)) =
      ∫ t in Ioo (0 : ℝ) 1,
        t ^ ((3 - 1 / q) - 1) * (1 - t) ^ (1 / q - 1) * log t / (1 - 3 * t * (1 - t)) :=
    setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
      rw [show t ^ 3 + (1 - t) ^ 3 = 1 - 3 * t * (1 - t) by ring]
  have hser := (summable_and_integral_beta_log_geom ha₀ (by positivity : 0 < 1 / q)
    (by norm_num : (0 : ℝ) ≤ 3) (by norm_num)).2
  set S : ℝ := ∑' n : ℕ,
    (3 : ℝ) ^ n * Gamma ((n : ℝ) + 3 - 1 / q) * Gamma ((n : ℝ) + 1 / q) /
      ((2 * n + 2).factorial : ℝ) *
      (digamma (2 * (n : ℝ) + 3) - digamma ((n : ℝ) + 3 - 1 / q))
  have htsum : (∑' n : ℕ,
      (3 : ℝ) ^ n * (Gamma (3 - 1 / q + (n : ℝ)) * Gamma (1 / q + (n : ℝ)) /
        Gamma ((3 - 1 / q + (n : ℝ)) + (1 / q + (n : ℝ))) *
        (digamma (3 - 1 / q + (n : ℝ)) -
          digamma ((3 - 1 / q + (n : ℝ)) + (1 / q + (n : ℝ)))))) = -S := by
    dsimp only [S]
    rw [← tsum_neg]
    refine tsum_congr fun n ↦ ?_
    have hab : (3 - 1 / q + (n : ℝ)) + (1 / q + (n : ℝ)) = (((2 * n + 2 : ℕ) : ℝ) + 1) := by
      push_cast; ring
    rw [hab, Gamma_nat_eq_factorial,
      show (((2 * n + 2 : ℕ) : ℝ) + 1) = 2 * (n : ℝ) + 3 by push_cast; ring,
      show 3 - 1 / q + (n : ℝ) = (n : ℝ) + 3 - 1 / q by ring,
      show 1 / q + (n : ℝ) = (n : ℝ) + 1 / q by ring]
    ring
  rw [hmain, hK, hden, hser, htsum,
    show 2 * (3 * q) - 1 = 6 * q - 1 by ring, show 2 * (3 * q) = 6 * q by ring,
    show 4 * (3 * q) ^ 2 = 36 * q ^ 2 by ring]
  set P : ℝ := polygamma 1 ((6 * q - 1) / (6 * q)) - polygamma 1 ((3 * q - 1) / (6 * q))
  field_simp [hq0.ne']; ring


end Papers.arxiv_2302_06640
