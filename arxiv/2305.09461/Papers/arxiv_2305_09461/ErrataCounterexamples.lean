module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Li, Zunwei Fu, Zhongci Hang, "Sharp
   constants for a class of linear integral operators on higher-dimensional product spaces",
   arXiv:2305.09461, https://arxiv.org/abs/2305.09461. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import TauCeti.Analysis.InnerProductSpace.SpecialOrthogonal

import PaperLib.Analysis.IntegralOperator.WeightedSchur
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Count

/-!
# Counterexamples for compiled-source statement discrepancies

This module provides self-contained Lean 4 counterexamples on canonical carriers satisfying the
standing hypotheses of Xiang Li, Zunwei Fu, and Zhongci Hang, *Sharp constants for a class of
linear integral operators on higher-dimensional product spaces*, `arXiv:2305.09461`, documenting
four statement discrepancies in the compiled source:

1. `erratum_steinWeiss_exponent_counterexample`: in Lemma 1 (`\label{main_1}`, eq. (69)), the
   radial weight exponent in the one-factor Stein–Weiss constant is written `|y|^{-n/p'}` rather
   than `|y|^{-n/p}`. For `n = 1`, `p = 4` (`p' = 4/3`), and `K(x, y) = 𝟙_{|y| < |x|} |x|^{-1}`,
   the true constant is `8/3` whereas eq. (69) evaluates to `8`.
2. `erratum_so1_nontransitivity_counterexample`: in Lemma 1 and Theorem 1
   (`\label{main_2}`, eq. (295)), invariance under the special orthogonal group `\mathrm{SO}(n)`
   rather than the full orthogonal group `\mathrm{O}(n)` fails to force spherical transitivity at
   `n = 1`, since `\mathrm{SO}(1) = \{1\}` does not identify `+1` and `-1` on `S^0`.
3. `erratum_real_rieszThorin_counterexample`: in Lemma 6, the Riesz–Thorin
   interpolation inequality over real scalars is stated with constant `1` without restricting to
   `p \le q`; for `p = 3 > 3/2 = q` on a two-point counting space, the sharp constant strictly
   exceeds `1`.
4. `erratum_hilbert_constant_counterexample`: in Theorem 2 (`\label{main_111}`, eq. (409)), the
   product-space Hilbert-type sharp constant has a linear factor `m` instead of the `m`-fold power
   `(\Gamma(1 - 1/p) \Gamma(1/p))^m`; at `m = 2`, `n_1 = n_2 = 1`, `p = 2`, the true constant is
   `4\pi^2` whereas the printed formula gives `8\pi`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2305_09461

/-! ### 1. Weight exponent in the one-factor Stein–Weiss constant -/

/-- The nonnegative homogeneous degree-`-1` kernel `K(x, y) = 𝟙_{|y| < |x|} |x|^{-1}` on `ℝ × ℝ`,
invariant under the full orthogonal group `O(1) = {±1}`. -/
def steinWeissExponentKernel (x y : ℝ) : ℝ :=
  if |y| < |x| then |x|⁻¹ else 0

theorem steinWeissExponentKernel_nonneg (x y : ℝ) :
    0 ≤ steinWeissExponentKernel x y := by
  unfold steinWeissExponentKernel
  split_ifs <;> positivity

theorem steinWeissExponentKernel_homog {δ : ℝ} (hδ : 0 < δ) (x y : ℝ) :
    steinWeissExponentKernel (δ * x) (δ * y) = δ⁻¹ * steinWeissExponentKernel x y := by
  unfold steinWeissExponentKernel
  rw [abs_mul, abs_mul, abs_of_pos hδ]
  split_ifs with h1 h2 h2
  · rw [mul_inv, mul_comm]
  · exfalso; exact h2 ((mul_lt_mul_iff_right₀ hδ).mp h1)
  · exfalso; exact h1 ((mul_lt_mul_iff_right₀ hδ).mpr h2)
  · ring

theorem steinWeissExponentKernel_neg_neg (x y : ℝ) :
    steinWeissExponentKernel (-x) (-y) = steinWeissExponentKernel x y := by
  simp [steinWeissExponentKernel]

private lemma intervalIntegrable_abs_rpow_zero_one {α : ℝ} (hα : -1 < α) :
    IntervalIntegrable (fun y : ℝ => |y| ^ α) volume 0 1 := by
  refine ⟨?_, by simp⟩
  exact ((intervalIntegral.intervalIntegrable_rpow' hα).1).congr_fun
    (fun y hy => by rw [abs_of_pos hy.1]) measurableSet_Ioc

private lemma intervalIntegrable_abs_rpow_neg_one_zero {α : ℝ} (hα : -1 < α) :
    IntervalIntegrable (fun y : ℝ => |y| ^ α) volume (-1) 0 := by
  have h := ((intervalIntegrable_abs_rpow_zero_one hα).comp_sub_left 0).symm
  simpa [abs_neg] using h

private lemma integrable_indicator_Ioo_abs_rpow {α : ℝ} (hα : -1 < α) :
    Integrable (fun y : ℝ => (if |y| < 1 then (1 : ℝ) else 0) * |y| ^ α) := by
  have h_eq : (fun y : ℝ => (if |y| < 1 then (1 : ℝ) else 0) * |y| ^ α) =
      (Set.Ioo (-1 : ℝ) 1).indicator (fun y => |y| ^ α) := by
    ext y
    simp only [Set.indicator, Set.mem_Ioo, abs_lt]
    split_ifs <;> ring
  rw [h_eq, integrable_indicator_iff measurableSet_Ioo, ← integrableOn_Ioc_iff_integrableOn_Ioo,
    ← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  exact (intervalIntegrable_abs_rpow_neg_one_zero hα).trans
    (intervalIntegrable_abs_rpow_zero_one hα)

private lemma integral_indicator_Ioo_abs_rpow {α : ℝ} (hα : -1 < α) :
    (∫ y : ℝ, (if |y| < 1 then (1 : ℝ) else 0) * |y| ^ α) = 2 / (α + 1) := by
  have h_eq : (fun y : ℝ => (if |y| < 1 then (1 : ℝ) else 0) * |y| ^ α) =
      (Set.Ioo (-1 : ℝ) 1).indicator (fun y => |y| ^ α) := by
    ext y
    simp only [Set.indicator, Set.mem_Ioo, abs_lt]
    split_ifs <;> ring
  rw [h_eq, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_abs_rpow_neg_one_zero hα)
      (intervalIntegrable_abs_rpow_zero_one hα)]
  have h_pos : (∫ y in (0 : ℝ)..1, |y| ^ α) = 1 / (α + 1) := by
    have hcongr : EqOn (fun y : ℝ => |y| ^ α) (fun y : ℝ => y ^ α) (Set.uIcc 0 1) := by
      intro y hy
      rw [Set.uIcc_of_le zero_le_one] at hy
      dsimp only
      rw [abs_of_nonneg hy.1]
    rw [intervalIntegral.integral_congr hcongr, integral_rpow (Or.inl hα)]
    have hα1 : α + 1 ≠ 0 := by linarith
    simp [Real.zero_rpow hα1]
  have h_neg : (∫ y in (-1 : ℝ)..0, |y| ^ α) = 1 / (α + 1) := by
    have hsub := intervalIntegral.integral_comp_neg (fun y : ℝ => |y| ^ α) (a := -1) (b := 0)
    simp only [neg_zero, neg_neg, abs_neg] at hsub
    rw [hsub, h_pos]
  rw [h_neg, h_pos]
  ring

private lemma steinWeissExponentKernel_row_scale {x : ℝ} (hx : x ≠ 0) :
    (fun y : ℝ => steinWeissExponentKernel x y * |y| ^ (-(1 / 4 : ℝ))) =
      fun y : ℝ => |x| ^ (-(5 / 4 : ℝ)) *
        ((if |(y / |x|)| < 1 then (1 : ℝ) else 0) * |(y / |x|)| ^ (-(1 / 4 : ℝ))) := by
  have habs : 0 < |x| := abs_pos.mpr hx
  ext y
  dsimp only [steinWeissExponentKernel]
  rw [abs_div, abs_abs]
  split_ifs with h1 h2 h2
  · rw [div_eq_mul_inv |y| |x|, Real.mul_rpow (abs_nonneg y) (inv_nonneg.mpr (abs_nonneg x)),
      ← Real.rpow_neg_one, ← Real.rpow_mul (abs_nonneg x)]
    have hexp : (-1 : ℝ) * -(1 / 4 : ℝ) = 1 / 4 := by norm_num
    rw [hexp]
    have hpow : |x| ^ (-(5 / 4 : ℝ)) * (1 * (|y| ^ (-(1 / 4 : ℝ)) * |x| ^ (1 / 4 : ℝ))) =
        |x| ^ (-(5 / 4 : ℝ) + 1 / 4) * |y| ^ (-(1 / 4 : ℝ)) := by
      rw [Real.rpow_add habs]; ring
    rw [hpow]
    norm_num
  · exfalso; exact h2 ((div_lt_one habs).mpr h1)
  · exfalso; exact h1 ((div_lt_one habs).mp h2)
  · ring

private lemma steinWeissExponentKernel_row_integrable {x : ℝ} (hx : x ≠ 0) :
    Integrable (fun y : ℝ => steinWeissExponentKernel x y * |y| ^ (-(1 / 4 : ℝ))) := by
  rw [steinWeissExponentKernel_row_scale hx]
  exact ((integrable_indicator_Ioo_abs_rpow (by norm_num : (-1 : ℝ) < -(1 / 4 : ℝ))).comp_div
    (abs_pos.mpr hx).ne').const_mul _

private lemma steinWeissExponentKernel_row_integral {x : ℝ} (hx : x ≠ 0) :
    (∫ y : ℝ, steinWeissExponentKernel x y * |y| ^ (-(1 / 4 : ℝ))) =
      (8 / 3 : ℝ) * |x| ^ (-(1 / 4 : ℝ)) := by
  have habs : 0 < |x| := abs_pos.mpr hx
  rw [steinWeissExponentKernel_row_scale hx, integral_const_mul,
    Measure.integral_comp_div
      (fun t : ℝ => (if |t| < 1 then (1 : ℝ) else 0) * |t| ^ (-(1 / 4 : ℝ))) |x|,
    smul_eq_mul, abs_abs,
    integral_indicator_Ioo_abs_rpow (by norm_num : (-1 : ℝ) < -(1 / 4 : ℝ))]
  have h1 : |x| * (2 / (-(1 / 4 : ℝ) + 1)) = (8 / 3 : ℝ) * |x| ^ (1 : ℝ) := by
    rw [Real.rpow_one]; ring
  rw [h1, ← mul_assoc, mul_comm (|x| ^ (-(5 / 4 : ℝ))) (8 / 3 : ℝ), mul_assoc,
    ← Real.rpow_add habs]
  norm_num

private lemma integrableOn_Ioi_abs_rpow_seven_fourths :
    IntegrableOn (fun x : ℝ => |x| ^ (-(7 / 4 : ℝ))) (Set.Ioi (1 : ℝ)) :=
  (integrableOn_Ioi_rpow_of_lt (by norm_num : -(7 / 4 : ℝ) < -1) zero_lt_one).congr_fun
    (fun x hx => by rw [abs_of_pos (lt_trans zero_lt_one hx)]) measurableSet_Ioi

private lemma integrableOn_Iio_abs_rpow_seven_fourths :
    IntegrableOn (fun x : ℝ => |x| ^ (-(7 / 4 : ℝ))) (Set.Iio (-1 : ℝ)) := by
  have hpre : Set.Iio (-1 : ℝ) = Neg.neg ⁻¹' Set.Ioi (1 : ℝ) := by
    ext x; simp [lt_neg]
  rw [hpre]
  have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun x : ℝ => |x| ^ (-(7 / 4 : ℝ)))
    (s := Set.Ioi (1 : ℝ))
  exact (hcomp.mpr integrableOn_Ioi_abs_rpow_seven_fourths).congr_fun
    (fun x _ => by simp [Function.comp]) (measurableSet_Ioi.preimage measurable_neg)

private lemma indicator_outside_eq_rpow :
    (fun t : ℝ => (if 1 < |t| then |t|⁻¹ else 0) * |t| ^ (-(3 / 4 : ℝ))) =
      (Set.Iio (-1 : ℝ) ∪ Set.Ioi (1 : ℝ)).indicator (fun t => |t| ^ (-(7 / 4 : ℝ))) := by
  ext t
  simp only [Set.indicator, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
  split_ifs with h1 h2 h2
  · have ht0 : t ≠ 0 := by rcases h2 with hlt | hgt <;> linarith
    rw [← Real.rpow_neg_one, ← Real.rpow_add (abs_pos.mpr ht0)]
    norm_num
  · exfalso
    rw [lt_abs] at h1
    rcases h1 with hgt | hlt
    · exact h2 (Or.inr hgt)
    · exact h2 (Or.inl (lt_neg.mp hlt))
  · exfalso
    rw [lt_abs] at h1
    apply h1
    rcases h2 with hlt | hgt
    · exact Or.inr (lt_neg.mpr hlt)
    · exact Or.inl hgt
  · ring

private lemma integrable_indicator_outside_abs_rpow :
    Integrable (fun t : ℝ => (if 1 < |t| then |t|⁻¹ else 0) * |t| ^ (-(3 / 4 : ℝ))) := by
  rw [indicator_outside_eq_rpow,
    integrable_indicator_iff (measurableSet_Iio.union measurableSet_Ioi)]
  exact integrableOn_Iio_abs_rpow_seven_fourths.union integrableOn_Ioi_abs_rpow_seven_fourths

private lemma integral_indicator_outside_abs_rpow :
    (∫ t : ℝ, (if 1 < |t| then |t|⁻¹ else 0) * |t| ^ (-(3 / 4 : ℝ))) = 8 / 3 := by
  have hdisj : Disjoint (Set.Iio (-1 : ℝ)) (Set.Ioi (1 : ℝ)) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    simp only [Set.mem_Iio] at ht1
    simp only [Set.mem_Ioi] at ht2
    linarith
  have h_pos : (∫ t in Set.Ioi (1 : ℝ), |t| ^ (-(7 / 4 : ℝ))) = 4 / 3 := by
    rw [setIntegral_congr_fun measurableSet_Ioi
      (fun t ht => by rw [abs_of_pos (lt_trans zero_lt_one ht)]),
      integral_Ioi_rpow_of_lt (by norm_num : -(7 / 4 : ℝ) < -1) zero_lt_one]
    norm_num
  have h_neg : (∫ t in Set.Iio (-1 : ℝ), |t| ^ (-(7 / 4 : ℝ))) = 4 / 3 := by
    have hpre : Set.Iio (-1 : ℝ) = Neg.neg ⁻¹' Set.Ioi (1 : ℝ) := by
      ext t; simp [lt_neg]
    rw [hpre]
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (fun t : ℝ => |t| ^ (-(7 / 4 : ℝ))) (Set.Ioi 1)
    simpa [Function.comp, abs_neg, h_pos] using hmp
  rw [indicator_outside_eq_rpow, integral_indicator (measurableSet_Iio.union measurableSet_Ioi),
    setIntegral_union hdisj measurableSet_Ioi
      integrableOn_Iio_abs_rpow_seven_fourths integrableOn_Ioi_abs_rpow_seven_fourths,
    h_neg, h_pos]
  norm_num

private lemma steinWeissExponentKernel_col_scale {y : ℝ} (hy : y ≠ 0) :
    (fun x : ℝ => steinWeissExponentKernel x y * |x| ^ (-(3 / 4 : ℝ))) =
      fun x : ℝ => |y| ^ (-(7 / 4 : ℝ)) *
        ((if 1 < |(x / |y|)| then |(x / |y|)|⁻¹ else 0) * |(x / |y|)| ^ (-(3 / 4 : ℝ))) := by
  have habs : 0 < |y| := abs_pos.mpr hy
  ext x
  dsimp only [steinWeissExponentKernel]
  rw [abs_div, abs_abs]
  split_ifs with h1 h2 h2
  · rw [div_eq_mul_inv |x| |y|, Real.mul_rpow (abs_nonneg x) (inv_nonneg.mpr (abs_nonneg y)),
      ← Real.rpow_neg_one |y|, ← Real.rpow_mul (abs_nonneg y)]
    have hexp : (-1 : ℝ) * -(3 / 4 : ℝ) = 3 / 4 := by norm_num
    rw [hexp]
    have hpow : |y| ^ (-(7 / 4 : ℝ)) *
        ((|x| * |y| ^ (-1 : ℝ))⁻¹ * (|x| ^ (-(3 / 4 : ℝ)) * |y| ^ (3 / 4 : ℝ))) =
        |y| ^ (-(7 / 4 : ℝ) + 3 / 4) * ((|x| * |y| ^ (-1 : ℝ))⁻¹ * |x| ^ (-(3 / 4 : ℝ))) := by
      rw [Real.rpow_add habs]; ring
    rw [hpow]
    norm_num
    rw [Real.rpow_neg_one, inv_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ habs.ne', one_mul]
  · exfalso; exact h2 ((one_lt_div habs).mpr h1)
  · exfalso; exact h1 ((one_lt_div habs).mp h2)
  · ring

private lemma steinWeissExponentKernel_col_integrable {y : ℝ} (hy : y ≠ 0) :
    Integrable (fun x : ℝ => steinWeissExponentKernel x y * |x| ^ (-(3 / 4 : ℝ))) := by
  rw [steinWeissExponentKernel_col_scale hy]
  exact (integrable_indicator_outside_abs_rpow.comp_div (abs_pos.mpr hy).ne').const_mul _

private lemma steinWeissExponentKernel_col_integral {y : ℝ} (hy : y ≠ 0) :
    (∫ x : ℝ, steinWeissExponentKernel x y * |x| ^ (-(3 / 4 : ℝ))) =
      (8 / 3 : ℝ) * |y| ^ (-(3 / 4 : ℝ)) := by
  have habs : 0 < |y| := abs_pos.mpr hy
  rw [steinWeissExponentKernel_col_scale hy, integral_const_mul,
    Measure.integral_comp_div
      (fun t : ℝ => (if 1 < |t| then |t|⁻¹ else 0) * |t| ^ (-(3 / 4 : ℝ))) |y|,
    smul_eq_mul, abs_abs, integral_indicator_outside_abs_rpow]
  have h1 : |y| * (8 / 3 : ℝ) = (8 / 3 : ℝ) * |y| ^ (1 : ℝ) := by
    rw [Real.rpow_one]; ring
  rw [h1, ← mul_assoc, mul_comm (|y| ^ (-(7 / 4 : ℝ))) (8 / 3 : ℝ), mul_assoc,
    ← Real.rpow_add habs]
  norm_num

private lemma steinWeissExponentKernel_L4_bound {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm (fun x => ∫ y, steinWeissExponentKernel x y * f y) 4 volume ≤
      ENNReal.ofReal (8 / 3) * eLpNorm f 4 volume := by
  have hK_meas : Measurable (uncurry steinWeissExponentKernel) :=
    Measurable.ite (measurableSet_lt (continuous_abs.comp continuous_snd).measurable
      (continuous_abs.comp continuous_fst).measurable)
      (continuous_abs.comp continuous_fst).measurable.inv measurable_const
  have hp4 : (1 : ℝ≥0∞) < 4 := by norm_num
  have hconj : ((4 : ℝ≥0∞)).HolderConjugate (ENNReal.ofReal (4 / 3)) := by
    rw [ENNReal.holderConjugate_iff]
    have h4eq : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
    rw [h4eq, ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.ofReal_eq_one]
    norm_num
  have h4_toReal : (4 : ℝ≥0∞).toReal = 4 := by norm_num
  have hp'_toReal : (ENNReal.ofReal (4 / 3)).toReal = 4 / 3 := ENNReal.toReal_ofReal (by norm_num)
  have hne0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    rw [ae_iff]; simp
  have hschur := MeasureTheory.eLpNorm_integral_mul_le_weighted
    (μ := volume) (ν := volume) (K := steinWeissExponentKernel)
    hK_meas.aestronglyMeasurable
    (ae_of_all _ fun p => steinWeissExponentKernel_nonneg p.1 p.2)
    (p := 4) (p' := ENNReal.ofReal (4 / 3)) (q := 4) hp4 le_rfl (by norm_num)
    (δ₁ := 3 / 4) (δ₂ := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
    (h₁ := fun y : ℝ => |y| ^ (-(3 / 16 : ℝ)))
    ((continuous_abs.measurable.pow_const _).aestronglyMeasurable)
    (hne0.mono fun y hy => Real.rpow_pos_of_pos (abs_pos.mpr hy) _)
    (h₂ := fun x : ℝ => |x| ^ (-(3 / 16 : ℝ)))
    ((continuous_abs.measurable.pow_const _).aestronglyMeasurable)
    (ae_of_all _ fun x => Real.rpow_nonneg (abs_nonneg x) _)
    (C₁ := 8 / 3) (C₂ := 8 / 3) (by norm_num) (by norm_num)
    (hrow_int := hne0.mono fun x hx => by
      have hexp1 : (3 / 4 : ℝ) * (ENNReal.ofReal (4 / 3)).toReal = 1 := by
        rw [hp'_toReal]; norm_num
      rw [hexp1]
      simpa only [Real.rpow_one, ← Real.rpow_mul (abs_nonneg _),
        show (-(3 / 16 : ℝ)) * (ENNReal.ofReal (4 / 3)).toReal = -(1 / 4 : ℝ) by
          rw [hp'_toReal]; norm_num] using steinWeissExponentKernel_row_integrable hx)
    (hrow := hne0.mono fun x hx => by
      have hexp1 : (3 / 4 : ℝ) * (ENNReal.ofReal (4 / 3)).toReal = 1 := by
        rw [hp'_toReal]; norm_num
      rw [hexp1]
      have h_eq := steinWeissExponentKernel_row_integral hx
      simpa only [Real.rpow_one, ← Real.rpow_mul (abs_nonneg _),
        show (-(3 / 16 : ℝ)) * (ENNReal.ofReal (4 / 3)).toReal = -(1 / 4 : ℝ) by
          rw [hp'_toReal]; norm_num] using h_eq.le)
    (hcol_int := hne0.mono fun y hy => by
      have hexp2 : (1 / 4 : ℝ) * (4 : ℝ≥0∞).toReal = 1 := by
        rw [h4_toReal]; norm_num
      rw [hexp2]
      simpa only [Real.rpow_one, ← Real.rpow_mul (abs_nonneg _),
        show (-(3 / 16 : ℝ)) * (4 : ℝ≥0∞).toReal = -(3 / 4 : ℝ) by
          rw [h4_toReal]; norm_num] using steinWeissExponentKernel_col_integrable hy)
    (hcol := hne0.mono fun y hy => by
      have hexp2 : (1 / 4 : ℝ) * (4 : ℝ≥0∞).toReal = 1 := by
        rw [h4_toReal]; norm_num
      rw [hexp2]
      have h_eq := steinWeissExponentKernel_col_integral hy
      simpa only [Real.rpow_one, ← Real.rpow_mul (abs_nonneg _),
        show (-(3 / 16 : ℝ)) * (4 : ℝ≥0∞).toReal = -(3 / 4 : ℝ) by
          rw [h4_toReal]; norm_num] using h_eq.le)
    hf
  have hconst : (8 / 3 : ℝ) ^ (ENNReal.ofReal (4 / 3)).toReal⁻¹ *
      (8 / 3 : ℝ) ^ (4 : ℝ≥0∞).toReal⁻¹ = 8 / 3 := by
    rw [hp'_toReal, h4_toReal, ← Real.rpow_add (by norm_num : (0 : ℝ) < 8 / 3)]
    norm_num
  simpa only [one_div, hconst] using hschur

/-- For `n = 1`, `p = 4` (`p' = 4/3`), and `K(x, y) = 𝟙_{|y| < |x|} |x|^{-1}`, the true
one-factor Stein–Weiss constant `∫_ℝ K(1, y) |y|^{-1/4} dy = 8/3` differs from the value
`∫_ℝ K(1, y) |y|^{-3/4} dy = 8` obtained from the printed exponent `|y|^{-n/p'}` in eq. (69) of
`arXiv:2305.09461`, and the sharp `L^4(ℝ) → L^4(ℝ)` operator norm is bounded by `8/3 < 8`. -/
theorem erratum_steinWeiss_exponent_counterexample :
    (∫ y : ℝ, steinWeissExponentKernel 1 y * |y| ^ (-(1 / 4 : ℝ))) = 8 / 3 ∧
    (∫ y : ℝ, steinWeissExponentKernel 1 y * |y| ^ (-(3 / 4 : ℝ))) = 8 ∧
    (8 : ℝ) ≠ 8 / 3 ∧
    ∀ {f : ℝ → ℝ}, AEStronglyMeasurable f volume →
      eLpNorm (fun x => ∫ y, steinWeissExponentKernel x y * f y) 4 volume ≤
        ENNReal.ofReal (8 / 3) * eLpNorm f 4 volume := by
  refine ⟨?_, ?_, by norm_num, fun hf => steinWeissExponentKernel_L4_bound hf⟩
  · simpa using steinWeissExponentKernel_row_integral (one_ne_zero)
  · have h_eq : (fun y : ℝ => steinWeissExponentKernel 1 y * |y| ^ (-(3 / 4 : ℝ))) =
        fun y : ℝ => (if |y| < 1 then (1 : ℝ) else 0) * |y| ^ (-(3 / 4 : ℝ)) := by
      ext y; simp [steinWeissExponentKernel]
    rw [h_eq, integral_indicator_Ioo_abs_rpow (by norm_num : (-1 : ℝ) < -(3 / 4 : ℝ))]
    norm_num

/-! ### 2. `SO(n)` vs `O(n)` spherical transitivity at `n = 1` -/

/-- The nonnegative homogeneous degree-`-1` kernel `K(x, y) = 𝟙_{x > 0, y > 0} |x|^{-1}` on
`ℝ × ℝ`, which is invariant under `SO(1) = {1}` yet fails to be `O(1)`-invariant. -/
def so1NontransitiveKernel (x y : ℝ) : ℝ :=
  if 0 < x ∧ 0 < y then |x|⁻¹ else 0

theorem so1NontransitiveKernel_nonneg (x y : ℝ) :
    0 ≤ so1NontransitiveKernel x y := by
  unfold so1NontransitiveKernel
  split_ifs <;> positivity

theorem so1NontransitiveKernel_homog {δ : ℝ} (hδ : 0 < δ) (x y : ℝ) :
    so1NontransitiveKernel (δ * x) (δ * y) = δ⁻¹ * so1NontransitiveKernel x y := by
  unfold so1NontransitiveKernel
  rw [abs_mul, abs_of_pos hδ]
  split_ifs with h1 h2 h2
  · rw [mul_inv, mul_comm]
  · exfalso
    exact h2 ⟨(mul_pos_iff_of_pos_left hδ).mp h1.1, (mul_pos_iff_of_pos_left hδ).mp h1.2⟩
  · exfalso
    exact h1 ⟨(mul_pos_iff_of_pos_left hδ).mpr h2.1, (mul_pos_iff_of_pos_left hδ).mpr h2.2⟩
  · ring

theorem specialOrthogonalGroup_fin1_eq_one
    (R : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin 1))) :
    (R.1.1 : (EuclideanSpace ℝ (Fin 1)) →L[ℝ] (EuclideanSpace ℝ (Fin 1))) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  set L : (EuclideanSpace ℝ (Fin 1)) →L[ℝ] (EuclideanSpace ℝ (Fin 1)) := R.1.1
  have hdet : L.det = 1 := TauCeti.mem_specialOrthogonalGroup_iff.mp R.2
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hscal : L.toLinearMap = (L e0 0) • LinearMap.id := by
    ext v i
    fin_cases i
    have hv : v = (v 0) • e0 := by
      ext j; fin_cases j; simp [e0]
    conv_lhs => rw [hv]
    simp [map_smul, mul_comm]
  have hdet_val : L.det = L e0 0 := by
    rw [ContinuousLinearMap.det, hscal, LinearMap.det_smul, LinearMap.det_id]
    simp [finrank_euclideanSpace]
  have hc : L e0 0 = 1 := hdet_val.symm.trans hdet
  ext v i
  fin_cases i
  have hv : v = (v 0) • e0 := by
    ext j; fin_cases j; simp [e0]
  conv_lhs => rw [hv]
  simp [map_smul, hc]

/-- At `n = 1` and `p = 2`, the kernel `K(x, y) = 𝟙_{x > 0, y > 0} |x|^{-1}` is nonnegative,
homogeneous of degree `-1`, and invariant under all of `SO(1)`, yet its radial integral at
`e_1 = +1` diverges to `+∞` while its radial integral at `e_{-1} = -1` vanishes. -/
theorem erratum_so1_nontransitivity_counterexample :
    (∀ R : TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin 1)),
      ∀ u v : EuclideanSpace ℝ (Fin 1),
        so1NontransitiveKernel
          ((R.1.1 : (EuclideanSpace ℝ (Fin 1)) →L[ℝ] (EuclideanSpace ℝ (Fin 1))) u 0)
          ((R.1.1 : (EuclideanSpace ℝ (Fin 1)) →L[ℝ] (EuclideanSpace ℝ (Fin 1))) v 0) =
        so1NontransitiveKernel (u 0) (v 0)) ∧
    (∫⁻ y : ℝ in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (so1NontransitiveKernel 1 y * |y| ^ (-(1 / 2 : ℝ)))) = ⊤ ∧
    (∫⁻ y : ℝ in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (so1NontransitiveKernel (-1) y * |y| ^ (-(1 / 2 : ℝ)))) = 0 ∧
    (⊤ : ℝ≥0∞) ≠ 0 := by
  refine ⟨?_, ?_, ?_, ENNReal.top_ne_zero⟩
  · intro R u v
    rw [specialOrthogonalGroup_fin1_eq_one R]
    rfl
  · refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (((r : ℝ) / 2) ^ 2 + 1)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : (0 : ℝ) ≤ ((r : ℝ) / 2) ^ 2 + 1 := by positivity
      linarith
    have hint_ioc : IntervalIntegrable (fun y : ℝ => y ^ (-(1 / 2 : ℝ))) volume 0 (n : ℝ) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
    have h_ioc_val : (∫ y in Set.Ioc (0 : ℝ) (n : ℝ), y ^ (-(1 / 2 : ℝ))) =
        2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← intervalIntegral.integral_of_le hn_pos.le,
        integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
      have hexp : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
      rw [hexp, Real.zero_rpow (by norm_num)]
      ring
    have h_lint_ioc : ENNReal.ofReal (2 * (n : ℝ) ^ (1 / 2 : ℝ)) =
        ∫⁻ y in Set.Ioc (0 : ℝ) (n : ℝ),
          ENNReal.ofReal (so1NontransitiveKernel 1 y * |y| ^ (-(1 / 2 : ℝ))) := by
      rw [← h_ioc_val, ofReal_integral_eq_lintegral_ofReal
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hn_pos.le |>.mp hint_ioc)
        ((ae_restrict_mem measurableSet_Ioc).mono fun y hy => Real.rpow_nonneg hy.1.le _)]
      refine setLIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
      simp [so1NontransitiveKernel, hy.1, abs_of_pos hy.1]
    have h_mono : ENNReal.ofReal (2 * (n : ℝ) ^ (1 / 2 : ℝ)) ≤
        ∫⁻ y in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (so1NontransitiveKernel 1 y * |y| ^ (-(1 / 2 : ℝ))) := by
      rw [h_lint_ioc]
      exact lintegral_mono_set Set.Ioc_subset_Ioi_self
    have h_bound : (r : ℝ≥0∞) ≤ ENNReal.ofReal (2 * (n : ℝ) ^ (1 / 2 : ℝ)) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq : (n : ℝ) = ((n : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      have hnonneg : 0 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hn_pos.le _
      have hrnonneg : 0 ≤ (r : ℝ) := r.coe_nonneg
      nlinarith [sq_nonneg ((n : ℝ) ^ (1 / 2 : ℝ) - (r : ℝ) / 2)]
    exact h_bound.trans h_mono
  · have hzero : ∀ y : ℝ, so1NontransitiveKernel (-1) y = 0 := by
      intro y; simp [so1NontransitiveKernel]
    simp [hzero]

/-! ### 3. Real-scalar Riesz–Thorin convexity when `p > q` -/

/-- The real linear operator `T(x₀, x₁) = (x₀ + x₁, x₀ - x₁)` on `Fin 2 → ℝ`. -/
def rieszThorinCounterexampleOp : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun x := ![x 0 + x 1, x 0 - x 1]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring

private lemma eLpNorm_fin2_count {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤) (x : Fin 2 → ℝ) :
    eLpNorm x p Measure.count =
      ENNReal.ofReal ((|x 0| ^ p.toReal + |x 1| ^ p.toReal) ^ (1 / p.toReal)) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  rw [MeasureTheory.eLpNorm_count_eq_tsum hp0 hpt, tsum_fintype, Fin.sum_univ_two,
    Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (x 0)) hp_pos.le,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (x 1)) hp_pos.le,
    ← ENNReal.ofReal_add (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _),
    ENNReal.ofReal_rpow_of_nonneg
      (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
      (one_div_nonneg.mpr hp_pos.le)]

private lemma eLpNorm_fin2_count_top (x : Fin 2 → ℝ) :
    eLpNorm x ⊤ Measure.count = ENNReal.ofReal (max |x 0| |x 1|) := by
  rw [MeasureTheory.eLpNorm_count_top]
  have hsup : (⨆ i : Fin 2, ‖x i‖ₑ) = max ‖x 0‖ₑ ‖x 1‖ₑ := by
    refine le_antisymm (iSup_le fun i => ?_) (max_le (le_iSup (fun i : Fin 2 => ‖x i‖ₑ) 0)
      (le_iSup (fun i : Fin 2 => ‖x i‖ₑ) 1))
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  rw [hsup, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_max]

private lemma abs_add_add_abs_sub_le (a b : ℝ) :
    |a + b| + |a - b| ≤ 2 * max |a| |b| := by
  have ha1 : a ≤ max |a| |b| := (le_abs_self a).trans (le_max_left _ _)
  have ha2 : -a ≤ max |a| |b| := (neg_le_abs a).trans (le_max_left _ _)
  have hb1 : b ≤ max |a| |b| := (le_abs_self b).trans (le_max_right _ _)
  have hb2 : -b ≤ max |a| |b| := (neg_le_abs b).trans (le_max_right _ _)
  rcases abs_cases (a + b) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases abs_cases (a - b) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> linarith

/-- Over real scalars on the two-point counting space `Fin 2`, the linear operator
`T(x₀, x₁) = (x₀ + x₁, x₀ - x₁)` satisfies `‖T‖_{ℓ² → ℓ²} ≤ √2` and `‖T‖_{ℓ^∞ → ℓ¹} ≤ 2`, yet
at `θ = 1/3` (`p = 3 > 3/2 = q`) and `x = ![1, 1/2]`, `‖Tx‖_{3/2} > 2^{2/3} ‖x‖_3`, refuting the
constant-`1` real Riesz–Thorin bound without the `p ≤ q` hypothesis. -/
theorem erratum_real_rieszThorin_counterexample :
    (∀ x : Fin 2 → ℝ,
      eLpNorm (rieszThorinCounterexampleOp x) 2 Measure.count ≤
        ENNReal.ofReal (Real.sqrt 2) * eLpNorm x 2 Measure.count) ∧
    (∀ x : Fin 2 → ℝ,
      eLpNorm (rieszThorinCounterexampleOp x) 1 Measure.count ≤
        ENNReal.ofReal 2 * eLpNorm x ⊤ Measure.count) ∧
    (let x : Fin 2 → ℝ := ![1, 1 / 2]
     ENNReal.ofReal (2 ^ (2 / 3 : ℝ)) * eLpNorm x 3 Measure.count <
       eLpNorm (rieszThorinCounterexampleOp x) (ENNReal.ofReal (3 / 2)) Measure.count) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [eLpNorm_fin2_count (by norm_num) (by norm_num),
      eLpNorm_fin2_count (by norm_num) (by norm_num),
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg 2)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [rieszThorinCounterexampleOp, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, ENNReal.toReal_ofNat, Real.rpow_two,
      sq_abs, ← Real.sqrt_eq_rpow]
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    refine Real.sqrt_le_sqrt ?_
    linarith [sq_nonneg (x 0), sq_nonneg (x 1),
      show (x 0 + x 1) ^ 2 + (x 0 - x 1) ^ 2 = 2 * (x 0 ^ 2 + x 1 ^ 2) by ring]
  · intro x
    rw [eLpNorm_fin2_count (by norm_num) (by norm_num), eLpNorm_fin2_count_top,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [rieszThorinCounterexampleOp, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, ENNReal.toReal_one, div_one, Real.rpow_one]
    exact abs_add_add_abs_sub_le (x 0) (x 1)
  · dsimp only
    rw [eLpNorm_fin2_count (by norm_num) (by norm_num),
      eLpNorm_fin2_count (by norm_num) ENNReal.ofReal_ne_top,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
    simp only [rieszThorinCounterexampleOp, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    norm_num only [abs_of_pos]
    set lhs : ℝ := (2 : ℝ) ^ (2 / 3 : ℝ) * (9 / 8 : ℝ) ^ (1 / 3 : ℝ)
    set s : ℝ := (3 / 2 : ℝ) ^ (3 / 2 : ℝ) + (1 / 2 : ℝ) ^ (3 / 2 : ℝ)
    set rhs : ℝ := s ^ (2 / 3 : ℝ)
    have hlhs_pos : 0 < lhs := by positivity
    have hs_pos : 0 < s := by positivity
    have hrhs_pos : 0 < rhs := Real.rpow_pos_of_pos hs_pos _
    refine (ENNReal.ofReal_lt_ofReal_iff hrhs_pos).mpr ?_
    suffices h6 : lhs ^ (6 : ℕ) < rhs ^ (6 : ℕ) by
      by_contra hle
      push Not at hle
      have hpos : 0 < (rhs + lhs) * (rhs ^ 2 + rhs * lhs + lhs ^ 2) *
          (rhs ^ 2 - rhs * lhs + lhs ^ 2) :=
        mul_pos (mul_pos (by positivity) (by positivity)) (by nlinarith [sq_nonneg (rhs - lhs)])
      have hprod : rhs ^ (6 : ℕ) - lhs ^ (6 : ℕ) =
          (rhs - lhs) * ((rhs + lhs) * (rhs ^ 2 + rhs * lhs + lhs ^ 2) *
            (rhs ^ 2 - rhs * lhs + lhs ^ 2)) := by ring
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hpos.le]
    have hlhs6 : lhs ^ (6 : ℕ) = 81 / 4 := by
      have h1 : ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ (6 : ℕ) = 16 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      have h2 : ((9 / 8 : ℝ) ^ (1 / 3 : ℝ)) ^ (6 : ℕ) = 81 / 64 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      have hsplit : lhs ^ (6 : ℕ) = ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ (6 : ℕ) *
          ((9 / 8 : ℝ) ^ (1 / 3 : ℝ)) ^ (6 : ℕ) := by
        dsimp only [lhs]; ring
      rw [hsplit, h1, h2]
      norm_num
    have hrhs6 : rhs ^ (6 : ℕ) = s ^ (4 : ℕ) := by
      dsimp only [rhs]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le, ← Real.rpow_natCast]
      congr 1; norm_num
    have ha_sq : ((3 / 2 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) = 27 / 8 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hb_sq : ((1 / 2 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) = 1 / 8 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hab : (3 / 2 : ℝ) ^ (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ (3 / 2 : ℝ) =
        3 * Real.sqrt 3 / 8 := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num),
        show (3 / 2 : ℝ) * (1 / 2 : ℝ) = 3 * (1 / 4 : ℝ) by norm_num,
        Real.mul_rpow (by norm_num) (by norm_num),
        show (3 : ℝ) ^ (3 / 2 : ℝ) = 3 * Real.sqrt 3 by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (by norm_num) (by norm_num)]; norm_num,
        show (1 / 4 : ℝ) ^ (3 / 2 : ℝ) = 1 / 8 by
          rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num,
            ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num]
      ring
    have hs2 : s ^ (2 : ℕ) = (14 + 3 * Real.sqrt 3) / 4 := by
      have hsplit : s ^ (2 : ℕ) = ((3 / 2 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) +
          2 * ((3 / 2 : ℝ) ^ (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ (3 / 2 : ℝ)) +
          ((1 / 2 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) := by
        dsimp only [s]; ring
      rw [hsplit, ha_sq, hab, hb_sq]
      ring
    have hsqrt3 : (17 / 10 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17 / 10)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsqrt3_sq : Real.sqrt 3 ^ (2 : ℕ) = 3 := Real.sq_sqrt (by norm_num)
    have hs4 : (81 / 4 : ℝ) < s ^ (4 : ℕ) := by
      have hs4_eq : s ^ (4 : ℕ) = (s ^ (2 : ℕ)) ^ (2 : ℕ) := by ring
      rw [hs4_eq, hs2]
      nlinarith [hsqrt3, hsqrt3_sq]
    linarith [hlhs6, hrhs6, hs4]

/-! ### 4. Spurious factor `m` instead of `(\Gamma(1 - 1/p) \Gamma(1/p))^m` in Theorem 2 -/

/-- The true multi-parameter Hilbert-type sharp constant for `m` product factors of dimensions
`n_i` and exponent `p`. -/
def hilbertTrueConstant (m : ℕ) (n : Fin m → ℝ) (p : ℝ) : ℝ :=
  (∏ i : Fin m, (2 * Real.pi ^ (n i / 2)) / (Real.Gamma (n i / 2) * n i)) *
    (Real.Gamma (1 - 1 / p) * Real.Gamma (1 / p)) ^ m

/-- The formula printed in eq. (409) of `arXiv:2305.09461`, where the `m`-th power of the Beta
factor is replaced by a linear factor `m`. -/
def hilbertPrintedConstant (m : ℕ) (n : Fin m → ℝ) (p : ℝ) : ℝ :=
  (∏ i : Fin m, (2 * Real.pi ^ (n i / 2)) / (Real.Gamma (n i / 2) * n i)) *
    (m : ℝ) * (Real.Gamma (1 - 1 / p) * Real.Gamma (1 / p))

/-- At `m = 2`, `n₁ = n₂ = 1`, and `p = 2`, the true Hilbert-type constant is `4π²` whereas the
printed formula in eq. (409) gives `8π`, and `4π² ≠ 8π`. -/
theorem erratum_hilbert_constant_counterexample :
    hilbertTrueConstant 2 (fun _ => 1) 2 = 4 * Real.pi ^ 2 ∧
    hilbertPrintedConstant 2 (fun _ => 1) 2 = 8 * Real.pi ∧
    hilbertTrueConstant 2 (fun _ => 1) 2 ≠ hilbertPrintedConstant 2 (fun _ => 1) 2 := by
  have htrue : hilbertTrueConstant 2 (fun _ => 1) 2 = 4 * Real.pi ^ 2 := by
    simp only [hilbertTrueConstant, Fin.prod_univ_two]
    have hgamma : Real.Gamma (1 / 2 : ℝ) = Real.pi ^ (1 / 2 : ℝ) := by
      rw [Real.Gamma_one_half_eq, Real.sqrt_eq_rpow]
    have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h1, hgamma]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hpi_ne : Real.pi ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hpi _).ne'
    have hsq : Real.pi ^ (1 / 2 : ℝ) * Real.pi ^ (1 / 2 : ℝ) = Real.pi := by
      rw [← Real.rpow_add hpi]; norm_num
    field_simp [hpi_ne]
    nlinarith [hsq]
  have hprinted : hilbertPrintedConstant 2 (fun _ => 1) 2 = 8 * Real.pi := by
    simp only [hilbertPrintedConstant, Fin.prod_univ_two, Nat.cast_ofNat]
    have hgamma : Real.Gamma (1 / 2 : ℝ) = Real.pi ^ (1 / 2 : ℝ) := by
      rw [Real.Gamma_one_half_eq, Real.sqrt_eq_rpow]
    have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h1, hgamma]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hpi_ne : Real.pi ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hpi _).ne'
    have hsq : Real.pi ^ (1 / 2 : ℝ) * Real.pi ^ (1 / 2 : ℝ) = Real.pi := by
      rw [← Real.rpow_add hpi]; norm_num
    field_simp [hpi_ne]
    nlinarith [hsq]
  refine ⟨htrue, hprinted, ?_⟩
  rw [htrue, hprinted]
  intro h
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi0 : 0 < Real.pi := Real.pi_pos
  nlinarith

end Papers.arxiv_2305_09461
