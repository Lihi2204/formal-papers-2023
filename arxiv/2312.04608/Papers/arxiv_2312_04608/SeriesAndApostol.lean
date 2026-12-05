module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. L. Freitas,
   "Solution of the Basel problem using the Feynman integral trick", arXiv:2312.04608 (v1),
   https://arxiv.org/abs/2312.04608. Original paper copyright (c) 2023 F. L. Freitas,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Series-Integral Bridge for the Basel Problem and Apostol's Double Integral

This module develops the elementary power-series and improper-integral identities used in
arXiv:2312.04608v1 to connect the reciprocal-squares series $\sum_{n=1}^\infty \frac{1}{n^2}$ to
the one-dimensional logarithmic integral $-\int_0^\infty \ln(1 - e^{-x})\,\mathrm{d}x$, together
with Apostol's two-dimensional unit-square integral representation
$\int_0^1 \int_0^1 \frac{\mathrm{d}x\,\mathrm{d}y}{1 - xy}$ recalled in the introduction. All
summability, integrability, and sum-integral interchange steps are proved directly from geometric
series, $p$-series convergence, Lebesgue series-integral theorems, and Fubini's theorem, without
invoking any pre-evaluated zeta or polylogarithm constants.

## Main declarations

* `Real.hasSum_geometric_of_abs_lt_one_basel`: geometric series $\sum_{n=0}^\infty x^n =
  \frac{1}{1 - x}$ for $|x| < 1$.
* `Real.tsum_geometric_of_abs_lt_one_basel`: `tsum` form of the geometric series for $|x| < 1$.
* `Real.hasSum_pow_succ_div_succ_eq_neg_log_one_sub`: logarithmic power series
  $\sum_{n=0}^\infty \frac{x^{n+1}}{n+1} = -\ln(1 - x)$ for $|x| < 1$.
* `Real.tsum_pow_succ_div_succ_eq_neg_log_one_sub`: `tsum` form of the logarithmic power series
  indexed by $n + 1$.
* `Real.hasSum_subtype_one_le_pow_div_eq_neg_log_one_sub`: `1`-indexed logarithmic series
  $\sum_{n \ge 1} \frac{x^n}{n} = -\ln(1 - x)$ for $|x| < 1$.
* `Real.tsum_subtype_one_le_pow_div_eq_neg_log_one_sub`: `tsum` form of the `1`-indexed
  logarithmic series.
* `Real.hasSum_exp_neg_mul_div_eq_neg_log_one_sub_exp_neg`: exponential specialization
  $\sum_{n=0}^\infty \frac{e^{-(n+1)t}}{n+1} = -\ln(1 - e^{-t})$ for $t > 0$.
* `Real.tsum_exp_neg_mul_div_eq_neg_log_one_sub_exp_neg`: `tsum` form of the exponential
  specialization for $t > 0$.
* `Real.integrableOn_Ioi_exp_neg_nat_succ_mul_div`: integrability of
  $x \mapsto \frac{e^{-(n+1)x}}{n+1}$ on $(0, \infty)$.
* `Real.integral_Ioi_exp_neg_nat_succ_mul_div`: evaluation
  $\int_0^\infty \frac{e^{-(n+1)x}}{n+1}\,\mathrm{d}x = \frac{1}{(n+1)^2}$.
* `Real.summable_one_div_nat_succ_sq`: elementary summability of
  $n \mapsto \frac{1}{(n+1)^2}$ via $p$-series convergence at $p = 2$.
* `Real.integrableOn_Ioi_log_one_sub_exp_neg`: integrability of
  $x \mapsto \ln(1 - e^{-x})$ on $(0, \infty)$.
* `Real.hasSum_integral_Ioi_exp_neg_mul_div`: term-by-term integration identity
  $\sum_{n=0}^\infty \int_0^\infty \frac{e^{-(n+1)x}}{n+1}\,\mathrm{d}x =
  -\int_0^\infty \ln(1 - e^{-x})\,\mathrm{d}x$.
* `Real.hasSum_one_div_nat_succ_sq_eq_neg_integral_log_one_sub_exp_neg`:
  $\sum_{n=0}^\infty \frac{1}{(n+1)^2} = -\int_0^\infty \ln(1 - e^{-x})\,\mathrm{d}x$.
* `Real.neg_integral_Ioi_log_one_sub_exp_neg_eq_tsum`: equality
  $-\int_0^\infty \ln(1 - e^{-x})\,\mathrm{d}x = \sum_{n=0}^\infty \frac{1}{(n+1)^2}$.
* `Real.hasSum_one_div_nat_sq_eq_neg_integral_log_one_sub_exp_neg`: `ℕ`-indexed version
  `HasSum (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) (-∫ x in Set.Ioi 0, Real.log (1 - Real.exp (-x)))`.
* `Real.hasSum_subtype_one_le_one_div_sq_eq_neg_integral_log_one_sub_exp_neg`: `1`-indexed
  subtype version of the reciprocal-squares integral identity.
* `Real.integrableOn_unitSquare_Ioo_one_div_one_sub_mul`: integrability of
  $(x, y) \mapsto \frac{1}{1 - xy}$ on $(0, 1) \times (0, 1)$.
* `Real.integrableOn_unitSquare_Ioc_one_div_one_sub_mul`: integrability of
  $(x, y) \mapsto \frac{1}{1 - xy}$ on $(0, 1] \times (0, 1]$.
* `Real.setIntegral_unitSquare_one_div_one_sub_mul_eq_tsum`: product-measure Apostol identity
  $\int_{(0,1)^2} \frac{1}{1 - xy} = \sum_{n=0}^\infty \frac{1}{(n+1)^2}$.
* `Real.hasSum_one_div_nat_succ_sq_eq_setIntegral_unitSquare`: `HasSum` form of the
  product-measure Apostol identity on $(0, 1) \times (0, 1)$.
* `Real.double_intervalIntegral_one_div_one_sub_mul_symm`: symmetry of the iterated unit-square
  integral of $\frac{1}{1 - xy}$ under exchanging integration variables.
* `Real.integral_unit_square_one_div_one_sub_mul_eq_tsum`: Apostol's iterated interval-integral
  identity $\int_0^1 \int_0^1 \frac{1}{1 - xy}\,\mathrm{d}x\,\mathrm{d}y =
  \sum_{n=0}^\infty \frac{1}{(n+1)^2}$.
* `Real.hasSum_one_div_nat_succ_sq_eq_double_intervalIntegral`: `HasSum` form of Apostol's
  iterated interval-integral identity.
* `Real.integral_unit_square_dx_dy_one_div_one_sub_mul_eq_tsum`: outer-$x$, inner-$y$ iterated
  interval-integral form of Apostol's identity.
* `Real.hasSum_one_div_nat_succ_sq_eq_double_intervalIntegral_dx_dy`: `HasSum` form of the
  outer-$x$, inner-$y$ iterated interval-integral identity.
* `Real.hasSum_one_div_nat_sq_eq_double_intervalIntegral`: `ℕ`-indexed `HasSum` form of
  Apostol's double interval-integral identity.

## Source correspondence

* Section 1, unlabelled display (line 31): Apostol's reduction
  $\sum_{n=1}^\infty \frac{1}{n^2} = \int_0^1 \int_0^1 \frac{\mathrm{d}x\,\mathrm{d}y}{1 - xy}$ is
  formalized by `Real.integral_unit_square_one_div_one_sub_mul_eq_tsum`,
  `Real.integral_unit_square_dx_dy_one_div_one_sub_mul_eq_tsum`,
  `Real.hasSum_one_div_nat_succ_sq_eq_double_intervalIntegral`, and
  `Real.setIntegral_unitSquare_one_div_one_sub_mul_eq_tsum`.
* Section 2, `\label{eq:geom}` (line 140): geometric series expansion
  $\frac{1}{1 - x} = \sum_{n=0}^\infty x^n$ for $|x| < 1$ is formalized by
  `Real.hasSum_geometric_of_abs_lt_one_basel` and `Real.tsum_geometric_of_abs_lt_one_basel`.
* Section 2, unlabelled display (line 146): logarithmic power series
  $-\ln(1 - x) = \sum_{n=1}^\infty \frac{x^n}{n}$ for $|x| < 1$, together with the substitution
  $x \mapsto e^{-t}$ ($t > 0$), is formalized by
  `Real.hasSum_pow_succ_div_succ_eq_neg_log_one_sub`,
  `Real.hasSum_subtype_one_le_pow_div_eq_neg_log_one_sub`, and
  `Real.hasSum_exp_neg_mul_div_eq_neg_log_one_sub_exp_neg`.
* Section 2, `\label{eq:baselexp}` (line 152): term-by-term improper integration
  $-\int_0^\infty \ln(1 - e^{-x})\,\mathrm{d}x =
  \sum_{n=1}^\infty \int_0^\infty \frac{e^{-nx}}{n}\,\mathrm{d}x = \sum_{n=1}^\infty \frac{1}{n^2}$
  is formalized by `Real.integral_Ioi_exp_neg_nat_succ_mul_div`,
  `Real.hasSum_integral_Ioi_exp_neg_mul_div`,
  `Real.hasSum_one_div_nat_succ_sq_eq_neg_integral_log_one_sub_exp_neg`,
  `Real.neg_integral_Ioi_log_one_sub_exp_neg_eq_tsum`, and
  `Real.hasSum_one_div_nat_sq_eq_neg_integral_log_one_sub_exp_neg`.

-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2312_04608

open Real

/-! ### Private Helpers -/

/-- Equivalence between `0`-based natural indices and `1`-based positive indices `{n : ℕ // 1 ≤ n}`
via `n ↦ n + 1`. -/
private def natSuccEquivSubtypeOneLe : ℕ ≃ {n : ℕ // 1 ≤ n} where
  toFun n := ⟨n + 1, Nat.le_add_left 1 n⟩
  invFun m := m.1 - 1
  left_inv n := Nat.add_sub_cancel n 1
  right_inv m := Subtype.ext (Nat.sub_add_cancel m.2)

/-- If a countable family of integrable real-valued functions has summable $L^1$ norms, then its
pointwise `tsum` is integrable. -/
private lemma integrable_tsum_of_summable_integral_norm {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : ℕ → α → ℝ} (hF_int : ∀ n, Integrable (F n) μ)
    (hF_sum : Summable fun n ↦ ∫ a, ‖F n a‖ ∂μ) :
    Integrable (fun a ↦ ∑' n, F n a) μ := by
  refine ⟨(AEMeasurable.tsum fun n ↦ (hF_int n).1.aemeasurable).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun a ↦ eNorm_tsum_le_tsum_eNorm) ?_
  rw [lintegral_tsum fun n ↦ (hF_int n).1.eNorm]
  have hF_enorm (n : ℕ) : ∫⁻ a, ‖F n a‖ₑ ∂μ = (‖∫ a, ‖F n a‖ ∂μ‖₊ : ℝ≥0∞) := by
    have h_coe : (fun a ↦ ‖F n a‖ₑ) = fun a ↦ (‖F n a‖₊ : ℝ≥0∞) := rfl
    rw [h_coe, lintegral_coe_eq_integral _ (hF_int n).norm, ENNReal.coe_nnreal_eq]
    congr 1
    simp_rw [coe_nnNorm, Real.norm_eq_abs]
    exact (abs_of_nonneg (integral_nonneg fun a ↦ abs_nonneg (F n a))).symm
  rw [funext hF_enorm, lt_top_iff_ne_top]
  exact ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hF_sum.abs)

private lemma integrableOn_Ioo_pow (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ n) (Ioo (0 : ℝ) 1) :=
  (((continuous_pow n).intervalIntegrable (0 : ℝ) 1).1).mono_set Ioo_subset_Ioc_self

private lemma setIntegral_Ioo_pow (n : ℕ) :
    (∫ x in Ioo (0 : ℝ) 1, x ^ n) = 1 / (n + 1 : ℝ) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_pow, one_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]

private lemma restrict_unitSquare_Ioo_eq_Ioc :
    (volume : Measure (ℝ × ℝ)).restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) =
      (volume : Measure (ℝ × ℝ)).restrict (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  exact Measure.restrict_congr_set (Measure.set_prod_ae_eq Ioo_ae_eq_Ioc Ioo_ae_eq_Ioc)

/-! ### 1. Geometric and Logarithmic Power Series -/

/-- Geometric series identity $\sum_{n=0}^\infty x^n = \frac{1}{1 - x}$ for $|x| < 1$. -/
theorem hasSum_geometric_of_abs_lt_one_basel {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ x ^ n) (1 / (1 - x)) :=
  one_div (1 - x) ▸ hasSum_geometric_of_abs_lt_one hx

/-- `tsum` evaluation $\sum_{n=0}^\infty x^n = \frac{1}{1 - x}$ for $|x| < 1$. -/
theorem tsum_geometric_of_abs_lt_one_basel {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ, x ^ n) = 1 / (1 - x) :=
  (hasSum_geometric_of_abs_lt_one_basel hx).tsum_eq

/-- Power series expansion $\sum_{n=0}^\infty \frac{x^{n+1}}{n+1} = -\ln(1 - x)$ for $|x| < 1$. -/
theorem hasSum_pow_succ_div_succ_eq_neg_log_one_sub {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ x ^ (n + 1) / (n + 1 : ℝ)) (-Real.log (1 - x)) :=
  hasSum_pow_div_log_of_abs_lt_one hx

/-- `tsum` evaluation $\sum_{n=0}^\infty \frac{x^{n+1}}{n+1} = -\ln(1 - x)$ for $|x| < 1$. -/
theorem tsum_pow_succ_div_succ_eq_neg_log_one_sub {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ, x ^ (n + 1) / (n + 1 : ℝ)) = -Real.log (1 - x) :=
  (hasSum_pow_succ_div_succ_eq_neg_log_one_sub hx).tsum_eq

/-- `1`-indexed power series expansion $\sum_{n \ge 1} \frac{x^n}{n} = -\ln(1 - x)$ for
$|x| < 1$. -/
theorem hasSum_subtype_one_le_pow_div_eq_neg_log_one_sub {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : {n : ℕ // 1 ≤ n} ↦ x ^ (n : ℕ) / (n : ℝ)) (-Real.log (1 - x)) := by
  rw [← natSuccEquivSubtypeOneLe.hasSum_iff]
  simpa [natSuccEquivSubtypeOneLe, Function.comp_def, Nat.cast_add_one] using
    hasSum_pow_succ_div_succ_eq_neg_log_one_sub hx

/-- `1`-indexed `tsum` evaluation $\sum_{n \ge 1} \frac{x^n}{n} = -\ln(1 - x)$ for $|x| < 1$. -/
theorem tsum_subtype_one_le_pow_div_eq_neg_log_one_sub {x : ℝ} (hx : |x| < 1) :
    (∑' n : {n : ℕ // 1 ≤ n}, x ^ (n : ℕ) / (n : ℝ)) = -Real.log (1 - x) :=
  (hasSum_subtype_one_le_pow_div_eq_neg_log_one_sub hx).tsum_eq

/-- Pointwise substitution $x = e^{-t}$ into the logarithmic series: for $t > 0$,
$\sum_{n=0}^\infty \frac{e^{-(n+1)t}}{n+1} = -\ln(1 - e^{-t})$. -/
theorem hasSum_exp_neg_mul_div_eq_neg_log_one_sub_exp_neg {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ ↦ Real.exp (-((n + 1 : ℝ) * t)) / (n + 1 : ℝ))
      (-Real.log (1 - Real.exp (-t))) := by
  have habs : |Real.exp (-t)| < 1 := by
    rw [abs_of_pos (Real.exp_pos (-t)), Real.exp_lt_one_iff]
    exact neg_lt_zero.mpr ht
  refine (hasSum_pow_succ_div_succ_eq_neg_log_one_sub habs).congr_fun fun n ↦ ?_
  rw [← Real.exp_nat_mul (-t) (n + 1), Nat.cast_add_one, mul_neg]

/-- `tsum` form of the exponential logarithmic series: for $t > 0$,
$\sum_{n=0}^\infty \frac{e^{-(n+1)t}}{n+1} = -\ln(1 - e^{-t})$. -/
theorem tsum_exp_neg_mul_div_eq_neg_log_one_sub_exp_neg {t : ℝ} (ht : 0 < t) :
    (∑' n : ℕ, Real.exp (-((n + 1 : ℝ) * t)) / (n + 1 : ℝ)) = -Real.log (1 - Real.exp (-t)) :=
  (hasSum_exp_neg_mul_div_eq_neg_log_one_sub_exp_neg ht).tsum_eq

/-! ### 2. Term-by-Term Exponential Integral Evaluation -/

/-- For every $n \in \mathbb{N}$, $x \mapsto \frac{e^{-(n+1)x}}{n+1}$ is integrable on
$(0, \infty)$. -/
theorem integrableOn_Ioi_exp_neg_nat_succ_mul_div (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-((n + 1 : ℝ) * x)) / (n + 1 : ℝ)) (Ioi 0) := by
  have ha : -((n : ℝ) + 1) < 0 := neg_lt_zero.mpr (Nat.cast_add_one_pos n)
  simpa only [IntegrableOn, neg_mul] using (integrableOn_exp_mul_Ioi ha 0).div_const ((n : ℝ) + 1)

/-- For every $n \in \mathbb{N}$,
$\int_0^\infty \frac{e^{-(n+1)x}}{n+1}\,\mathrm{d}x = \frac{1}{(n+1)^2}$. -/
theorem integral_Ioi_exp_neg_nat_succ_mul_div (n : ℕ) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-((n + 1 : ℝ) * x)) / (n + 1 : ℝ)) =
      1 / (n + 1 : ℝ) ^ 2 := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
  have ha : -((n : ℝ) + 1) < 0 := neg_lt_zero.mpr hpos
  simp_rw [← neg_mul, integral_div]
  rw [integral_exp_mul_Ioi ha 0, mul_zero, Real.exp_zero]
  have hne : (n : ℝ) + 1 ≠ 0 := hpos.ne'
  field_simp

/-- Elementary summability of $n \mapsto \frac{1}{(n+1)^2}$ from $p$-series convergence at
$p = 2$. -/
theorem summable_one_div_nat_succ_sq :
    Summable (fun n : ℕ ↦ 1 / (n + 1 : ℝ) ^ 2) := by
  have h2 : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
    summable_one_div_nat_pow.mpr one_lt_two
  simpa only [Nat.cast_add_one] using (summable_nat_add_iff 1).mpr h2

/-- Integrability of $x \mapsto \ln(1 - e^{-x})$ on $(0, \infty)$. -/
theorem integrableOn_Ioi_log_one_sub_exp_neg :
    IntegrableOn (fun x : ℝ ↦ Real.log (1 - Real.exp (-x))) (Ioi (0 : ℝ)) := by
  let F : ℕ → ℝ → ℝ := fun n x ↦ Real.exp (-((n + 1 : ℝ) * x)) / (n + 1 : ℝ)
  have h_norm_sum : Summable (fun n : ℕ ↦ ∫ x in Ioi (0 : ℝ), ‖F n x‖) := by
    refine summable_one_div_nat_succ_sq.congr fun n ↦ ?_
    have h_nonneg : ∀ x : ℝ, 0 ≤ F n x := fun x ↦
      div_nonneg (Real.exp_pos _).le (Nat.cast_add_one_pos n).le
    simp_rw [Real.norm_of_nonneg (h_nonneg _)]
    exact (integral_Ioi_exp_neg_nat_succ_mul_div n).symm
  have h_tsum_int : IntegrableOn (fun x : ℝ ↦ ∑' n : ℕ, F n x) (Ioi (0 : ℝ)) :=
    integrable_tsum_of_summable_integral_norm integrableOn_Ioi_exp_neg_nat_succ_mul_div h_norm_sum
  have h_neg_int : IntegrableOn (fun x : ℝ ↦ -Real.log (1 - Real.exp (-x))) (Ioi (0 : ℝ)) := by
    refine h_tsum_int.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact tsum_exp_neg_mul_div_eq_neg_log_one_sub_exp_neg hx
  simpa only [Pi.neg_def, neg_neg] using h_neg_int.neg

/-- Term-by-term integration of the exponential series over $(0, \infty)$:
$\sum_{n=0}^\infty \int_0^\infty \frac{e^{-(n+1)x}}{n+1}\,\mathrm{d}x =
-\int_0^\infty \ln(1 - e^{-x})\,\mathrm{d}x$. -/
theorem hasSum_integral_Ioi_exp_neg_mul_div :
    HasSum (fun n : ℕ ↦ ∫ x in Ioi (0 : ℝ), Real.exp (-((n + 1 : ℝ) * x)) / (n + 1 : ℝ))
      (-∫ x in Ioi (0 : ℝ), Real.log (1 - Real.exp (-x))) := by
  let F : ℕ → ℝ → ℝ := fun n x ↦ Real.exp (-((n + 1 : ℝ) * x)) / (n + 1 : ℝ)
  have h_norm_sum : Summable (fun n : ℕ ↦ ∫ x in Ioi (0 : ℝ), ‖F n x‖) := by
    refine summable_one_div_nat_succ_sq.congr fun n ↦ ?_
    have h_nonneg : ∀ x : ℝ, 0 ≤ F n x := fun x ↦
      div_nonneg (Real.exp_pos _).le (Nat.cast_add_one_pos n).le
    simp_rw [Real.norm_of_nonneg (h_nonneg _)]
    exact (integral_Ioi_exp_neg_nat_succ_mul_div n).symm
  have h_sum :=
    hasSum_integral_of_summable_integral_norm integrableOn_Ioi_exp_neg_nat_succ_mul_div h_norm_sum
  have h_congr :
      (∫ x in Ioi (0 : ℝ), ∑' n : ℕ, F n x) =
        -∫ x in Ioi (0 : ℝ), Real.log (1 - Real.exp (-x)) := by
    calc
      (∫ x in Ioi (0 : ℝ), ∑' n : ℕ, F n x)
          = ∫ x in Ioi (0 : ℝ), -Real.log (1 - Real.exp (-x)) :=
        setIntegral_congr_fun measurableSet_Ioi fun x hx ↦
          tsum_exp_neg_mul_div_eq_neg_log_one_sub_exp_neg hx
      _ = -∫ x in Ioi (0 : ℝ), Real.log (1 - Real.exp (-x)) := integral_neg _
  exact h_congr ▸ h_sum

/-- Series-integral representation of the Basel sum:
$\sum_{n=0}^\infty \frac{1}{(n+1)^2} = -\int_0^\infty \ln(1 - e^{-x})\,\mathrm{d}x$. -/
theorem hasSum_one_div_nat_succ_sq_eq_neg_integral_log_one_sub_exp_neg :
    HasSum (fun n : ℕ ↦ 1 / (n + 1 : ℝ) ^ 2)
      (-∫ x in Ioi (0 : ℝ), Real.log (1 - Real.exp (-x))) :=
  hasSum_integral_Ioi_exp_neg_mul_div.congr_fun fun n ↦
    (integral_Ioi_exp_neg_nat_succ_mul_div n).symm

/-- `tsum` form of the series-integral bridge:
$-\int_0^\infty \ln(1 - e^{-x})\,\mathrm{d}x = \sum_{n=0}^\infty \frac{1}{(n+1)^2}$. -/
theorem neg_integral_Ioi_log_one_sub_exp_neg_eq_tsum :
    -(∫ x in Ioi (0 : ℝ), Real.log (1 - Real.exp (-x))) = ∑' n : ℕ, 1 / (n + 1 : ℝ) ^ 2 :=
  hasSum_one_div_nat_succ_sq_eq_neg_integral_log_one_sub_exp_neg.tsum_eq.symm

/-- `ℕ`-indexed `HasSum` version of the series-integral bridge (with $n = 0$ contributing
$1 / 0^2 = 0$). -/
theorem hasSum_one_div_nat_sq_eq_neg_integral_log_one_sub_exp_neg :
    HasSum (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2)
      (-∫ x in Ioi (0 : ℝ), Real.log (1 - Real.exp (-x))) := by
  rw [← hasSum_nat_add_iff' 1]
  simpa [Finset.sum_range_one] using hasSum_one_div_nat_succ_sq_eq_neg_integral_log_one_sub_exp_neg

/-- `1`-indexed subtype `HasSum` version of the series-integral bridge on `{n : ℕ // 1 ≤ n}`. -/
theorem hasSum_subtype_one_le_one_div_sq_eq_neg_integral_log_one_sub_exp_neg :
    HasSum (fun n : {n : ℕ // 1 ≤ n} ↦ 1 / (n : ℝ) ^ 2)
      (-∫ x in Ioi (0 : ℝ), Real.log (1 - Real.exp (-x))) := by
  rw [← natSuccEquivSubtypeOneLe.hasSum_iff]
  simpa [natSuccEquivSubtypeOneLe, Function.comp_def, Nat.cast_add_one] using
    hasSum_one_div_nat_succ_sq_eq_neg_integral_log_one_sub_exp_neg

/-! ### 3. Apostol's Two-Dimensional Unit-Square Integral Identity -/

private lemma integrableOn_unitSquare_Ioo_pow_mul_pow (n : ℕ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ p.1 ^ n * p.2 ^ n) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
  rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
  exact (integrableOn_Ioo_pow n).mul_prod (integrableOn_Ioo_pow n)

private lemma setIntegral_unitSquare_Ioo_pow_mul_pow (n : ℕ) :
    (∫ p : ℝ × ℝ in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, p.1 ^ n * p.2 ^ n) =
      1 / (n + 1 : ℝ) ^ 2 := by
  rw [Measure.volume_eq_prod ℝ ℝ,
    setIntegral_prod_mul (fun x : ℝ ↦ x ^ n) (fun y : ℝ ↦ y ^ n),
    setIntegral_Ioo_pow n, div_mul_div_comm, one_mul, sq]

private lemma summable_setIntegral_unitSquare_norm_pow_mul_pow :
    Summable (fun n : ℕ ↦ ∫ p : ℝ × ℝ in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, ‖p.1 ^ n * p.2 ^ n‖) := by
  refine summable_one_div_nat_succ_sq.congr fun n ↦ ?_
  have h_eq :
      (∫ p : ℝ × ℝ in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, ‖p.1 ^ n * p.2 ^ n‖) =
        ∫ p : ℝ × ℝ in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, p.1 ^ n * p.2 ^ n := by
    refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp ↦ ?_
    exact Real.norm_of_nonneg (mul_nonneg (pow_nonneg hp.1.1.le n) (pow_nonneg hp.2.1.le n))
  rw [h_eq, setIntegral_unitSquare_Ioo_pow_mul_pow]

private lemma tsum_pow_mul_pow_eq_one_div_one_sub_mul {p : ℝ × ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    (∑' n : ℕ, p.1 ^ n * p.2 ^ n) = 1 / (1 - p.1 * p.2) := by
  have hmul_pos : 0 < p.1 * p.2 := mul_pos hp.1.1 hp.2.1
  have hmul_lt : p.1 * p.2 < 1 :=
    (mul_lt_mul_of_pos_left hp.2.2 hp.1.1).trans (by simpa only [mul_one] using hp.1.2)
  have habs : |p.1 * p.2| < 1 := by rwa [abs_of_pos hmul_pos]
  simpa only [mul_pow] using tsum_geometric_of_abs_lt_one_basel habs

/-- Integrability of $(x, y) \mapsto \frac{1}{1 - xy}$ on the open unit square
$(0, 1) \times (0, 1)$. -/
theorem integrableOn_unitSquare_Ioo_one_div_one_sub_mul :
    IntegrableOn (fun p : ℝ × ℝ ↦ 1 / (1 - p.1 * p.2)) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
  have h_tsum :
      IntegrableOn (fun p : ℝ × ℝ ↦ ∑' n : ℕ, p.1 ^ n * p.2 ^ n)
        (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :=
    integrable_tsum_of_summable_integral_norm integrableOn_unitSquare_Ioo_pow_mul_pow
      summable_setIntegral_unitSquare_norm_pow_mul_pow
  refine h_tsum.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
  exact tsum_pow_mul_pow_eq_one_div_one_sub_mul hp

/-- Integrability of $(x, y) \mapsto \frac{1}{1 - xy}$ on the half-open unit square
$(0, 1] \times (0, 1]$. -/
theorem integrableOn_unitSquare_Ioc_one_div_one_sub_mul :
    IntegrableOn (fun p : ℝ × ℝ ↦ 1 / (1 - p.1 * p.2)) (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) := by
  rw [IntegrableOn, ← restrict_unitSquare_Ioo_eq_Ioc]
  exact integrableOn_unitSquare_Ioo_one_div_one_sub_mul

/-- `HasSum` form of Apostol's product-measure unit-square identity:
$\sum_{n=0}^\infty \frac{1}{(n+1)^2} = \int_{(0,1)^2} \frac{1}{1 - xy}$. -/
theorem hasSum_one_div_nat_succ_sq_eq_setIntegral_unitSquare :
    HasSum (fun n : ℕ ↦ 1 / (n + 1 : ℝ) ^ 2)
      (∫ p : ℝ × ℝ in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 1 / (1 - p.1 * p.2)) := by
  have h_sum :=
    hasSum_integral_of_summable_integral_norm integrableOn_unitSquare_Ioo_pow_mul_pow
      summable_setIntegral_unitSquare_norm_pow_mul_pow
  have h_rhs :
      (∫ p : ℝ × ℝ in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, ∑' n : ℕ, p.1 ^ n * p.2 ^ n) =
        ∫ p : ℝ × ℝ in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 1 / (1 - p.1 * p.2) :=
    setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp ↦
      tsum_pow_mul_pow_eq_one_div_one_sub_mul hp
  exact (h_rhs ▸ h_sum).congr_fun fun n ↦ (setIntegral_unitSquare_Ioo_pow_mul_pow n).symm

/-- Product-measure form of Apostol's unit-square identity:
$\int_{(0,1)^2} \frac{1}{1 - xy} = \sum_{n=0}^\infty \frac{1}{(n+1)^2}$. -/
theorem setIntegral_unitSquare_one_div_one_sub_mul_eq_tsum :
    (∫ p : ℝ × ℝ in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 1 / (1 - p.1 * p.2)) =
      ∑' n : ℕ, 1 / (n + 1 : ℝ) ^ 2 :=
  hasSum_one_div_nat_succ_sq_eq_setIntegral_unitSquare.tsum_eq.symm

/-- Symmetry of the iterated interval integral of $\frac{1}{1 - xy}$ over $[0, 1]^2$ under
exchanging the inner and outer variable names. -/
theorem double_intervalIntegral_one_div_one_sub_mul_symm :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, 1 / (1 - x * y)) =
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, 1 / (1 - x * y) := by
  simp_rw [mul_comm]

/-- Outer-$x$, inner-$y$ iterated interval-integral form of Apostol's identity:
$\int_0^1 \left(\int_0^1 \frac{1}{1 - xy}\,\mathrm{d}y\right)\mathrm{d}x =
\sum_{n=0}^\infty \frac{1}{(n+1)^2}$. -/
theorem integral_unit_square_dx_dy_one_div_one_sub_mul_eq_tsum :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, 1 / (1 - x * y)) =
      ∑' n : ℕ, 1 / (n + 1 : ℝ) ^ 2 := by
  have h_prod :
      (∫ p : ℝ × ℝ in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, 1 / (1 - p.1 * p.2)) =
        ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, 1 / (1 - x * y) := by
    rw [restrict_unitSquare_Ioo_eq_Ioc]
    have h_int :
        IntegrableOn (fun p : ℝ × ℝ ↦ 1 / (1 - p.1 * p.2)) (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1)
          (volume.prod volume) := by
      simpa only [← Measure.volume_eq_prod ℝ ℝ] using
        integrableOn_unitSquare_Ioc_one_div_one_sub_mul
    rw [Measure.volume_eq_prod ℝ ℝ, setIntegral_prod _ h_int]
    simp_rw [← intervalIntegral.integral_of_le zero_le_one]
  rw [← h_prod, setIntegral_unitSquare_one_div_one_sub_mul_eq_tsum]

/-- Apostol's two-dimensional interval-integral identity:
$\int_0^1 \int_0^1 \frac{1}{1 - xy}\,\mathrm{d}x\,\mathrm{d}y =
\sum_{n=0}^\infty \frac{1}{(n+1)^2}$. -/
theorem integral_unit_square_one_div_one_sub_mul_eq_tsum :
    (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, 1 / (1 - x * y)) =
      ∑' n : ℕ, 1 / (n + 1 : ℝ) ^ 2 := by
  rw [← double_intervalIntegral_one_div_one_sub_mul_symm,
    integral_unit_square_dx_dy_one_div_one_sub_mul_eq_tsum]

/-- `HasSum` form of Apostol's two-dimensional interval-integral identity:
$\sum_{n=0}^\infty \frac{1}{(n+1)^2} =
\int_0^1 \int_0^1 \frac{1}{1 - xy}\,\mathrm{d}x\,\mathrm{d}y$. -/
theorem hasSum_one_div_nat_succ_sq_eq_double_intervalIntegral :
    HasSum (fun n : ℕ ↦ 1 / (n + 1 : ℝ) ^ 2)
      (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, 1 / (1 - x * y)) := by
  rw [integral_unit_square_one_div_one_sub_mul_eq_tsum]
  exact summable_one_div_nat_succ_sq.hasSum

/-- Outer-$x$, inner-$y$ `HasSum` form of Apostol's two-dimensional interval-integral identity. -/
theorem hasSum_one_div_nat_succ_sq_eq_double_intervalIntegral_dx_dy :
    HasSum (fun n : ℕ ↦ 1 / (n + 1 : ℝ) ^ 2)
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, 1 / (1 - x * y)) := by
  rw [double_intervalIntegral_one_div_one_sub_mul_symm]
  exact hasSum_one_div_nat_succ_sq_eq_double_intervalIntegral

/-- `ℕ`-indexed `HasSum` form of Apostol's two-dimensional interval-integral identity (with
$n = 0$ contributing $1 / 0^2 = 0$). -/
theorem hasSum_one_div_nat_sq_eq_double_intervalIntegral :
    HasSum (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2)
      (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, 1 / (1 - x * y)) := by
  rw [← hasSum_nat_add_iff' 1]
  simpa [Finset.sum_range_one] using hasSum_one_div_nat_succ_sq_eq_double_intervalIntegral

end Papers.arxiv_2312_04608

end
