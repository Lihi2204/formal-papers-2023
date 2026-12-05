module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hongjiang Lei, Jiacheng Jiang, Haosi Yang, Ki-Hong Park, Imran Shafique Ansari, Gaofeng Pan, and
Mohamed-Slim Alouini, "Trajectory and Power Design for Aerial CRNs with Colluding Eavesdroppers",
arXiv:2310.13931 (v1), https://arxiv.org/abs/2310.13931v1. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Convexity and First-Order Taylor Surrogate Inequalities

This module establishes the convex-analytic and first-order Taylor inequalities used in the
rate lower bounds and successive convex approximation (SCA) subproblems of
`arXiv:2310.13931v1`.

## Main declarations

- `AerialCRN.one_add_sum_div_convex_comb_le`: weighted geometric-mean bound for sums of
  reciprocals `1 + ∑ i, c i / (a * x i + b * y i)` on the positive orthant.
- `AerialCRN.convexOn_logb_one_add_sum_div`: convexity of `x ↦ Real.logb 2 (1 + ∑ i, c i / x i)`
  on `{x | ∀ i, 0 < x i}` for nonnegative weights `c`.
- `AerialCRN.convexOn_logb_one_add_sum_linear_div`: convexity of the multi-user expected-rate
  integrand with respect to nonnegative fading realizations.
- `AerialCRN.logb_one_add_sum_div_taylor_le`: multivariable first-order Taylor lower bound for
  `ζ ↦ Real.logb 2 (1 + ∑ k, f k / ζ k)` on `{ζ | ∀ k, 0 < ζ k}`.
- `AerialCRN.logb_one_add_mul_le_taylor` and `AerialCRN.concaveOn_logb_one_add_mul`: first-order
  Taylor upper bound and concavity of `p ↦ Real.logb 2 (1 + B * p)` on `[0, ∞)` for `B ≥ 0`.
- `AerialCRN.norm_sq_taylor_le`, `AerialCRN.eavesdropper_ball_sq_taylor_le`, and
  `AerialCRN.concaveOn_eavesdropper_ball_surrogate`: first-order quadratic lower bounds and
  concavity for Euclidean distance-squared expressions in inner-product spaces.
-/

@[expose] public section

open Filter Finset Real Set
open scoped Topology

namespace AerialCRN

private lemma inv_convex_comb_le_rpow {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * x + b * y)⁻¹ ≤ x⁻¹ ^ a * y⁻¹ ^ b := by
  have hgm : x ^ a * y ^ b ≤ a * x + b * y :=
    Real.geom_mean_le_arith_mean2_weighted ha hb hx.le hy.le hab
  have hpos : 0 < x ^ a * y ^ b := mul_pos (Real.rpow_pos_of_pos hx a) (Real.rpow_pos_of_pos hy b)
  have hinv := inv_anti₀ hpos hgm
  rwa [mul_inv, ← Real.inv_rpow hx.le a, ← Real.inv_rpow hy.le b] at hinv

private lemma rpow_mul_inv_rpow_eq {c x y a b : ℝ} (hc : 0 ≤ c) (hx : 0 < x) (hy : 0 < y)
    (hab : a + b = 1) :
    c * (x⁻¹ ^ a * y⁻¹ ^ b) = (c / x) ^ a * (c / y) ^ b := by
  have h1 : (c / x) ^ a = c ^ a * x⁻¹ ^ a := by
    rw [div_eq_mul_inv, Real.mul_rpow hc (inv_nonneg.mpr hx.le)]
  have h2 : (c / y) ^ b = c ^ b * y⁻¹ ^ b := by
    rw [div_eq_mul_inv, Real.mul_rpow hc (inv_nonneg.mpr hy.le)]
  have hcab : c ^ a * c ^ b = c := by
    rw [← Real.rpow_add' hc (by rw [hab]; exact one_ne_zero), hab, Real.rpow_one]
  rw [h1, h2]
  calc
    c * (x⁻¹ ^ a * y⁻¹ ^ b) = (c ^ a * c ^ b) * (x⁻¹ ^ a * y⁻¹ ^ b) := by rw [hcab]
    _ = (c ^ a * x⁻¹ ^ a) * (c ^ b * y⁻¹ ^ b) := by ring

private lemma convex_comb_pos_of_pos {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    0 < a * x + b * y := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    rw [hb1, zero_mul, zero_add, one_mul]
    exact hy
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx) (mul_nonneg hb hy.le)

/-- Weighted geometric-mean bound for `1 + ∑ i, c i / (a * x i + b * y i)` on the positive
orthant. -/
theorem one_add_sum_div_convex_comb_le {ι : Type*} [Fintype ι]
    {c x y : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    1 + ∑ i, c i / (a * x i + b * y i) ≤
      (1 + ∑ i, c i / x i) ^ a * (1 + ∑ i, c i / y i) ^ b := by
  set X : ℝ := 1 + ∑ i, c i / x i
  set Y : ℝ := 1 + ∑ i, c i / y i
  have hsumX : 0 ≤ ∑ i, c i / x i := sum_nonneg fun i _ ↦ div_nonneg (hc i) (hx i).le
  have hsumY : 0 ≤ ∑ i, c i / y i := sum_nonneg fun i _ ↦ div_nonneg (hc i) (hy i).le
  have hX : 0 < X := by positivity
  have hY : 0 < Y := by positivity
  have hXY : 0 < X ^ a * Y ^ b := mul_pos (Real.rpow_pos_of_pos hX a) (Real.rpow_pos_of_pos hY b)
  have hterm : ∀ i, c i / (a * x i + b * y i) ≤ (c i / x i) ^ a * (c i / y i) ^ b := by
    intro i
    rw [div_eq_mul_inv, ← rpow_mul_inv_rpow_eq (hc i) (hx i) (hy i) hab]
    exact mul_le_mul_of_nonneg_left (inv_convex_comb_le_rpow (hx i) (hy i) ha hb hab) (hc i)
  have h0 : (1 / X) ^ a * (1 / Y) ^ b ≤ a * (1 / X) + b * (1 / Y) :=
    Real.geom_mean_le_arith_mean2_weighted ha hb
      (one_div_nonneg.mpr hX.le) (one_div_nonneg.mpr hY.le) hab
  have hi : ∀ i, ((c i / x i) / X) ^ a * ((c i / y i) / Y) ^ b ≤
      a * ((c i / x i) / X) + b * ((c i / y i) / Y) := fun i ↦
    Real.geom_mean_le_arith_mean2_weighted ha hb
      (div_nonneg (div_nonneg (hc i) (hx i).le) hX.le)
      (div_nonneg (div_nonneg (hc i) (hy i).le) hY.le) hab
  have hdiv_term : ∀ i, ((c i / x i) ^ a * (c i / y i) ^ b) / (X ^ a * Y ^ b) =
      ((c i / x i) / X) ^ a * ((c i / y i) / Y) ^ b := by
    intro i
    rw [Real.div_rpow (div_nonneg (hc i) (hx i).le) hX.le,
      Real.div_rpow (div_nonneg (hc i) (hy i).le) hY.le]
    ring
  have hdiv_one : (1 : ℝ) / (X ^ a * Y ^ b) = (1 / X) ^ a * (1 / Y) ^ b := by
    rw [Real.div_rpow zero_le_one hX.le, Real.div_rpow zero_le_one hY.le,
      Real.one_rpow, Real.one_rpow]
    ring
  have hnorm : (1 + ∑ i, (c i / x i) ^ a * (c i / y i) ^ b) / (X ^ a * Y ^ b) ≤ 1 := by
    calc
      (1 + ∑ i, (c i / x i) ^ a * (c i / y i) ^ b) / (X ^ a * Y ^ b)
        = (1 : ℝ) / (X ^ a * Y ^ b) +
            ∑ i, ((c i / x i) ^ a * (c i / y i) ^ b) / (X ^ a * Y ^ b) := by
          rw [add_div, sum_div]
      _ = (1 / X) ^ a * (1 / Y) ^ b +
            ∑ i, ((c i / x i) / X) ^ a * ((c i / y i) / Y) ^ b := by
          rw [hdiv_one]
          refine congrArg (_ + ·) (sum_congr rfl fun i _ ↦ hdiv_term i)
      _ ≤ (a * (1 / X) + b * (1 / Y)) +
            ∑ i, (a * ((c i / x i) / X) + b * ((c i / y i) / Y)) :=
          add_le_add h0 (sum_le_sum fun i _ ↦ hi i)
      _ = a * ((1 + ∑ i, c i / x i) / X) + b * ((1 + ∑ i, c i / y i) / Y) := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_div, ← sum_div]
          ring
      _ = a * 1 + b * 1 := by
          have hXX : (1 + ∑ i, c i / x i) / X = 1 := div_self hX.ne'
          have hYY : (1 + ∑ i, c i / y i) / Y = 1 := div_self hY.ne'
          rw [hXX, hYY]
      _ = 1 := by rw [mul_one, mul_one, hab]
  calc
    1 + ∑ i, c i / (a * x i + b * y i)
      ≤ 1 + ∑ i, (c i / x i) ^ a * (c i / y i) ^ b :=
        add_le_add_right (sum_le_sum fun i _ ↦ hterm i) 1
    _ ≤ X ^ a * Y ^ b := (div_le_one hXY).mp hnorm

/-- Convexity of `x ↦ Real.logb 2 (1 + ∑ i, c i / x i)` on the strictly positive orthant
`{x : ι → ℝ | ∀ i, 0 < x i}` for nonnegative weights `c`. -/
theorem convexOn_logb_one_add_sum_div {ι : Type*} [Fintype ι]
    {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) :
    ConvexOn ℝ {x : ι → ℝ | ∀ i, 0 < x i}
      (fun x ↦ Real.logb 2 (1 + ∑ i, c i / x i)) := by
  refine ⟨fun x hx y hy a b ha hb hab i ↦ convex_comb_pos_of_pos (hx i) (hy i) ha hb hab, ?_⟩
  intro x hx y hy a b ha hb hab
  have hcomb : 1 + ∑ i, c i / (a * x i + b * y i) ≤
      (1 + ∑ i, c i / x i) ^ a * (1 + ∑ i, c i / y i) ^ b :=
    one_add_sum_div_convex_comb_le hc hx hy ha hb hab
  have hpos_comb : 0 < 1 + ∑ i, c i / (a * x i + b * y i) := by
    have : 0 ≤ ∑ i, c i / (a * x i + b * y i) :=
      sum_nonneg fun i _ ↦ div_nonneg (hc i) (convex_comb_pos_of_pos (hx i) (hy i) ha hb hab).le
    linarith
  have hX : 0 < 1 + ∑ i, c i / x i := by
    have : 0 ≤ ∑ i, c i / x i := sum_nonneg fun i _ ↦ div_nonneg (hc i) (hx i).le
    linarith
  have hY : 0 < 1 + ∑ i, c i / y i := by
    have : 0 ≤ ∑ i, c i / y i := sum_nonneg fun i _ ↦ div_nonneg (hc i) (hy i).le
    linarith
  have hlog : Real.log (1 + ∑ i, c i / (a * x i + b * y i)) ≤
      a * Real.log (1 + ∑ i, c i / x i) + b * Real.log (1 + ∑ i, c i / y i) := by
    calc
      Real.log (1 + ∑ i, c i / (a * x i + b * y i))
        ≤ Real.log ((1 + ∑ i, c i / x i) ^ a * (1 + ∑ i, c i / y i) ^ b) :=
          Real.log_le_log hpos_comb hcomb
      _ = Real.log ((1 + ∑ i, c i / x i) ^ a) + Real.log ((1 + ∑ i, c i / y i) ^ b) :=
          Real.log_mul (Real.rpow_pos_of_pos hX a).ne' (Real.rpow_pos_of_pos hY b).ne'
      _ = a * Real.log (1 + ∑ i, c i / x i) + b * Real.log (1 + ∑ i, c i / y i) := by
          rw [Real.log_rpow hX, Real.log_rpow hY]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [Real.logb, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  rw [div_le_iff₀ hlog2]
  calc
    Real.log (1 + ∑ i, c i / (a * x i + b * y i))
      ≤ a * Real.log (1 + ∑ i, c i / x i) + b * Real.log (1 + ∑ i, c i / y i) := hlog
    _ = (a * (Real.log (1 + ∑ i, c i / x i) / Real.log 2) +
          b * (Real.log (1 + ∑ i, c i / y i) / Real.log 2)) * Real.log 2 := by
        field_simp [hlog2.ne']

/-- Convexity of the multi-user expected-rate integrand
`v ↦ Real.logb 2 (1 + ∑ k, a k / (∑ m, b k m * max (v (k, m)) 0 + σSq))` on the nonnegative
cone `{v : K × M → ℝ | ∀ p, 0 ≤ v p}` for nonnegative `a`, `b` and `0 < σSq`. -/
theorem convexOn_logb_one_add_sum_linear_div {K M : Type*} [Fintype K] [Fintype M]
    {a : K → ℝ} (ha : ∀ k, 0 ≤ a k) {b : K → M → ℝ} (hb : ∀ k m, 0 ≤ b k m)
    {σSq : ℝ} (hσ : 0 < σSq) :
    ConvexOn ℝ {v : K × M → ℝ | ∀ p, 0 ≤ v p}
      (fun v ↦ Real.logb 2 (1 + ∑ k, a k / (∑ m, b k m * max (v (k, m)) 0 + σSq))) := by
  have hconv_set : Convex ℝ {v : K × M → ℝ | ∀ p, 0 ≤ v p} :=
    fun u hu v hv α β hα hβ _ p ↦ add_nonneg (mul_nonneg hα (hu p)) (mul_nonneg hβ (hv p))
  refine ⟨hconv_set, ?_⟩
  intro u hu v hv α β hα hβ hαβ
  have hbase := convexOn_logb_one_add_sum_div ha
  let x : K → ℝ := fun k ↦ ∑ m, b k m * u (k, m) + σSq
  let y : K → ℝ := fun k ↦ ∑ m, b k m * v (k, m) + σSq
  have hx : ∀ k, 0 < x k := fun k ↦ by
    have : 0 ≤ ∑ m, b k m * u (k, m) := sum_nonneg fun m _ ↦ mul_nonneg (hb k m) (hu (k, m))
    dsimp [x]
    linarith
  have hy : ∀ k, 0 < y k := fun k ↦ by
    have : 0 ≤ ∑ m, b k m * v (k, m) := sum_nonneg fun m _ ↦ mul_nonneg (hb k m) (hv (k, m))
    dsimp [y]
    linarith
  have hcomb_eq : ∀ k, ∑ m, b k m * max (α * u (k, m) + β * v (k, m)) 0 + σSq =
      α * x k + β * y k := by
    intro k
    have hnonneg : ∀ m, 0 ≤ α * u (k, m) + β * v (k, m) :=
      fun m ↦ add_nonneg (mul_nonneg hα (hu (k, m))) (mul_nonneg hβ (hv (k, m)))
    simp only [max_eq_left (hnonneg _), mul_add, sum_add_distrib,
      mul_left_comm _ α, mul_left_comm _ β, ← mul_sum]
    dsimp [x, y]
    calc
      α * ∑ m, b k m * u (k, m) + β * ∑ m, b k m * v (k, m) + σSq
        = α * ∑ m, b k m * u (k, m) + β * ∑ m, b k m * v (k, m) + (α + β) * σSq := by
          rw [hαβ, one_mul]
      _ = α * (∑ m, b k m * u (k, m) + σSq) + β * (∑ m, b k m * v (k, m) + σSq) := by ring
  have hu_eq : ∀ k, ∑ m, b k m * max (u (k, m)) 0 + σSq = x k := fun k ↦ by
    dsimp [x]
    congr 1
    exact sum_congr rfl fun m _ ↦ by rw [max_eq_left (hu (k, m))]
  have hv_eq : ∀ k, ∑ m, b k m * max (v (k, m)) 0 + σSq = y k := fun k ↦ by
    dsimp [y]
    congr 1
    exact sum_congr rfl fun m _ ↦ by rw [max_eq_left (hv (k, m))]
  have hmain := hbase.2 hx hy hα hβ hαβ
  simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply] at hmain ⊢
  simpa only [hcomb_eq, hu_eq, hv_eq] using hmain

private lemma hasDerivAt_one_add_sum_div_line {K : Type*} [Fintype K]
    (f ζ ζ₀ : K → ℝ) (hζ₀ : ∀ k, 0 < ζ₀ k) :
    HasDerivAt
      (fun t : ℝ ↦ 1 + ∑ k, f k / ((1 - t) * ζ₀ k + t * ζ k))
      (- ∑ k, f k * (ζ k - ζ₀ k) / (ζ₀ k) ^ 2) 0 := by
  have hterm : ∀ k, HasDerivAt (fun t : ℝ ↦ f k / ((1 - t) * ζ₀ k + t * ζ k))
      (-(f k * (ζ k - ζ₀ k)) / (ζ₀ k) ^ 2) 0 := by
    intro k
    have hlin : HasDerivAt (fun t : ℝ ↦ (1 - t) * ζ₀ k + t * ζ k) (ζ k - ζ₀ k) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) * ζ₀ k) (-ζ₀ k) 0 := by
        simpa using ((hasDerivAt_const 0 (1 : ℝ)).sub (hasDerivAt_id 0)).mul_const (ζ₀ k)
      have h2 : HasDerivAt (fun t : ℝ ↦ t * ζ k) (ζ k) 0 := by
        simpa using (hasDerivAt_id 0).mul_const (ζ k)
      convert h1.add h2 using 1
      ring
    have hval0 : (1 - (0 : ℝ)) * ζ₀ k + (0 : ℝ) * ζ k = ζ₀ k := by ring
    have hdiv := (hasDerivAt_const 0 (f k)).div hlin (by rw [hval0]; exact (hζ₀ k).ne')
    convert hdiv using 1
    rw [hval0]
    ring
  have hsum : HasDerivAt (fun t : ℝ ↦ ∑ k : K, f k / ((1 - t) * ζ₀ k + t * ζ k))
      (∑ k : K, -(f k * (ζ k - ζ₀ k)) / (ζ₀ k) ^ 2) 0 := by
    convert HasDerivAt.sum fun k (_ : k ∈ (Finset.univ : Finset K)) ↦ hterm k using 1
    ext t
    simp
  have hfull := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add hsum
  convert hfull using 1
  rw [zero_add, ← sum_neg_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  ring

/-- Multivariable first-order Taylor lower bound for `ζ ↦ Real.logb 2 (1 + ∑ k, f k / ζ k)`
on `{ζ : K → ℝ | ∀ k, 0 < ζ k}` for nonnegative `f`. -/
theorem logb_one_add_sum_div_taylor_le {K : Type*} [Fintype K]
    {f ζ ζ₀ : K → ℝ} (hf : ∀ k, 0 ≤ f k) (hζ : ∀ k, 0 < ζ k) (hζ₀ : ∀ k, 0 < ζ₀ k) :
    Real.logb 2 (1 + ∑ k, f k / ζ₀ k) -
        (∑ k, (f k / (ζ₀ k) ^ 2) * (ζ k - ζ₀ k)) /
          (Real.log 2 * (1 + ∑ k, f k / ζ₀ k)) ≤
      Real.logb 2 (1 + ∑ k, f k / ζ k) := by
  let S : ℝ := 1 + ∑ k, f k / ζ₀ k
  have hS : 0 < S := by
    have : 0 ≤ ∑ k, f k / ζ₀ k := sum_nonneg fun k _ ↦ div_nonneg (hf k) (hζ₀ k).le
    dsimp [S]
    linarith
  let φ : ℝ → ℝ := fun t ↦ Real.logb 2 (1 + ∑ k, f k / ((1 - t) * ζ₀ k + t * ζ k))
  let deriv₀ : ℝ := (- ∑ k, f k * (ζ k - ζ₀ k) / (ζ₀ k) ^ 2) / (Real.log 2 * S)
  have hline_deriv : HasDerivAt (fun t : ℝ ↦ 1 + ∑ k, f k / ((1 - t) * ζ₀ k + t * ζ k))
      (- ∑ k, f k * (ζ k - ζ₀ k) / (ζ₀ k) ^ 2) 0 :=
    hasDerivAt_one_add_sum_div_line f ζ ζ₀ hζ₀
  have hval0 : 1 + ∑ k, f k / ((1 - (0 : ℝ)) * ζ₀ k + (0 : ℝ) * ζ k) = S := by
    simp [S]
  have hlog_deriv : HasDerivAt (fun t : ℝ ↦ Real.log (1 + ∑ k, f k / ((1 - t) * ζ₀ k + t * ζ k)))
      ((- ∑ k, f k * (ζ k - ζ₀ k) / (ζ₀ k) ^ 2) / S) 0 := by
    have := hline_deriv.log (by rw [hval0]; exact hS.ne')
    rwa [hval0] at this
  have hφ_deriv : HasDerivAt φ deriv₀ 0 := by
    simpa only [φ, deriv₀, Real.logb, div_div, mul_comm S (Real.log 2)] using
      hlog_deriv.div_const (Real.log 2)
  have hslope_tendsto : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ t - φ 0)) (𝓝[>] 0) (𝓝 deriv₀) := by
    simpa [smul_eq_mul, zero_add] using hφ_deriv.tendsto_slope_zero_right
  have hconv := convexOn_logb_one_add_sum_div hf
  have hslope_le : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (φ t - φ 0) ≤ φ 1 - φ 0 := by
    have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
    filter_upwards [hIoo] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1.le
    have hsec := hconv.2 hζ₀ hζ h1t ht0.le (sub_add_cancel 1 t)
    have hφt_le : φ t ≤ (1 - t) * φ 0 + t * φ 1 := by
      simpa [φ, smul_eq_mul, Pi.add_apply, Pi.smul_apply] using hsec
    have hdiff_le : φ t - φ 0 ≤ t * (φ 1 - φ 0) := by linarith
    calc
      t⁻¹ * (φ t - φ 0) ≤ t⁻¹ * (t * (φ 1 - φ 0)) :=
        mul_le_mul_of_nonneg_left hdiff_le (inv_nonneg.mpr ht0.le)
      _ = φ 1 - φ 0 := by rw [← mul_assoc, inv_mul_cancel₀ ht0.ne', one_mul]
  have hderiv_le : deriv₀ ≤ φ 1 - φ 0 := le_of_tendsto hslope_tendsto hslope_le
  have hφ0 : φ 0 = Real.logb 2 (1 + ∑ k, f k / ζ₀ k) := by simp [φ]
  have hφ1 : φ 1 = Real.logb 2 (1 + ∑ k, f k / ζ k) := by simp [φ]
  have hterm_eq : (- ∑ k, f k * (ζ k - ζ₀ k) / (ζ₀ k) ^ 2) / (Real.log 2 * S) =
      - ((∑ k, (f k / (ζ₀ k) ^ 2) * (ζ k - ζ₀ k)) /
          (Real.log 2 * (1 + ∑ k, f k / ζ₀ k))) := by
    dsimp [S]
    rw [neg_div]
    refine congrArg (fun x ↦ -(x / _)) (sum_congr rfl fun k _ ↦ ?_)
    ring
  rw [hφ0, hφ1] at hderiv_le
  change deriv₀ ≤ Real.logb 2 (1 + ∑ k, f k / ζ k) - Real.logb 2 (1 + ∑ k, f k / ζ₀ k) at hderiv_le
  have hderiv_eq : deriv₀ =
      - ((∑ k, (f k / (ζ₀ k) ^ 2) * (ζ k - ζ₀ k)) /
          (Real.log 2 * (1 + ∑ k, f k / ζ₀ k))) := hterm_eq
  rw [hderiv_eq] at hderiv_le
  linarith

/-- First-order Taylor upper bound for `p ↦ Real.logb 2 (1 + B * p)` on `[0, ∞)` when
`0 ≤ B`. -/
theorem logb_one_add_mul_le_taylor {B p p₀ : ℝ} (hB : 0 ≤ B) (hp : 0 ≤ p) (hp₀ : 0 ≤ p₀) :
    Real.logb 2 (1 + B * p) ≤
      Real.logb 2 (1 + B * p₀) + B / (Real.log 2 * (1 + B * p₀)) * (p - p₀) := by
  have h1p : 0 < 1 + B * p := by positivity
  have h1p₀ : 0 < 1 + B * p₀ := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hratio : 0 < (1 + B * p) / (1 + B * p₀) := div_pos h1p h1p₀
  have hlog_le : Real.log ((1 + B * p) / (1 + B * p₀)) ≤ B * (p - p₀) / (1 + B * p₀) := by
    have h := Real.log_le_sub_one_of_pos hratio
    have heq : (1 + B * p) / (1 + B * p₀) - 1 = B * (p - p₀) / (1 + B * p₀) := by
      field_simp [h1p₀.ne']
      ring
    rwa [heq] at h
  have hsub : Real.logb 2 (1 + B * p) - Real.logb 2 (1 + B * p₀) =
      Real.log ((1 + B * p) / (1 + B * p₀)) / Real.log 2 := by
    simp only [Real.logb]
    rw [Real.log_div h1p.ne' h1p₀.ne', sub_div]
  have hdiv_le : Real.log ((1 + B * p) / (1 + B * p₀)) / Real.log 2 ≤
      B / (Real.log 2 * (1 + B * p₀)) * (p - p₀) := by
    calc
      Real.log ((1 + B * p) / (1 + B * p₀)) / Real.log 2
        ≤ (B * (p - p₀) / (1 + B * p₀)) / Real.log 2 :=
          div_le_div_of_nonneg_right hlog_le hlog2.le
      _ = B / (Real.log 2 * (1 + B * p₀)) * (p - p₀) := by
          field_simp [hlog2.ne', h1p₀.ne']
  linarith

/-- Concavity of `p ↦ Real.logb 2 (1 + B * p)` on `[0, ∞)` when `0 ≤ B`. -/
theorem concaveOn_logb_one_add_mul {B : ℝ} (hB : 0 ≤ B) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun p ↦ Real.logb 2 (1 + B * p)) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy a b ha hb hab
  have hp : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have h1 := logb_one_add_mul_le_taylor hB hx hp
  have h2 := logb_one_add_mul_le_taylor hB hy hp
  set m : ℝ := B / (Real.log 2 * (1 + B * (a * x + b * y)))
  have ha1 : a * Real.logb 2 (1 + B * x) ≤
      a * Real.logb 2 (1 + B * (a * x + b * y)) + a * (m * (x - (a * x + b * y))) := by
    simpa [mul_add] using mul_le_mul_of_nonneg_left h1 ha
  have hb2 : b * Real.logb 2 (1 + B * y) ≤
      b * Real.logb 2 (1 + B * (a * x + b * y)) + b * (m * (y - (a * x + b * y))) := by
    simpa [mul_add] using mul_le_mul_of_nonneg_left h2 hb
  have hcomb : a * Real.logb 2 (1 + B * x) + b * Real.logb 2 (1 + B * y) ≤
      (a + b) * Real.logb 2 (1 + B * (a * x + b * y)) +
        m * (a * x + b * y - (a + b) * (a * x + b * y)) := by
    linarith
  rw [hab, one_mul, one_mul, sub_self, mul_zero, add_zero] at hcomb
  simpa [smul_eq_mul] using hcomb

/-- First-order quadratic lower bound `‖u₀‖ ^ 2 + 2 * inner ℝ u₀ (u - u₀) ≤ ‖u‖ ^ 2` in any real
inner-product space. -/
theorem norm_sq_taylor_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u u₀ : E) :
    ‖u₀‖ ^ 2 + 2 * inner ℝ u₀ (u - u₀) ≤ ‖u‖ ^ 2 := by
  have h : ‖u‖ ^ 2 = ‖u₀‖ ^ 2 + 2 * inner ℝ u₀ (u - u₀) + ‖u - u₀‖ ^ 2 := by
    rw [← norm_add_sq_real u₀ (u - u₀), add_sub_cancel]
  linarith [sq_nonneg ‖u - u₀‖]

/-- First-order lower bound for the eavesdropper uncertainty-ball squared distance
`(‖q - w‖ - r) ^ 2 + H ^ 2` in a real inner-product space. -/
theorem eavesdropper_ball_sq_taylor_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q q₀ w : E) (r H : ℝ) :
    H ^ 2 - 2 * r * ‖q - w‖ + r ^ 2 + 2 * inner ℝ (q₀ - w) (q - q₀) + ‖q₀ - w‖ ^ 2 ≤
      (‖q - w‖ - r) ^ 2 + H ^ 2 := by
  have hquad := norm_sq_taylor_le (q - w) (q₀ - w)
  have hsub : (q - w) - (q₀ - w) = q - q₀ := by abel
  rw [hsub] at hquad
  have hexp : (‖q - w‖ - r) ^ 2 + H ^ 2 = H ^ 2 - 2 * r * ‖q - w‖ + r ^ 2 + ‖q - w‖ ^ 2 := by
    ring
  linarith

/-- Concavity of the linearized eavesdropper uncertainty-ball surrogate
`q ↦ H ^ 2 - 2 * r * ‖q - w‖ + r ^ 2 + 2 * inner ℝ (q₀ - w) (q - q₀) + ‖q₀ - w‖ ^ 2`
for `0 ≤ r`. -/
theorem concaveOn_eavesdropper_ball_surrogate
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q₀ w : E) (r H : ℝ) (hr : 0 ≤ r) :
    ConcaveOn ℝ Set.univ
      (fun q ↦ H ^ 2 - 2 * r * ‖q - w‖ + r ^ 2 + 2 * inner ℝ (q₀ - w) (q - q₀) + ‖q₀ - w‖ ^ 2) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hnorm : ‖(a • x + b • y) - w‖ ≤ a * ‖x - w‖ + b * ‖y - w‖ := by
    have hsplit : (a • x + b • y) - w = a • (x - w) + b • (y - w) := by
      calc
        (a • x + b • y) - w = (a • x + b • y) - (a + b) • w := by rw [hab, one_smul]
        _ = a • (x - w) + b • (y - w) := by simp only [add_smul, smul_sub]; abel
    rw [hsplit]
    calc
      ‖a • (x - w) + b • (y - w)‖ ≤ ‖a • (x - w)‖ + ‖b • (y - w)‖ := norm_add_le _ _
      _ = a * ‖x - w‖ + b * ‖y - w‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hinner : inner ℝ (q₀ - w) ((a • x + b • y) - q₀) =
      a * inner ℝ (q₀ - w) (x - q₀) + b * inner ℝ (q₀ - w) (y - q₀) := by
    have hsplit : (a • x + b • y) - q₀ = a • (x - q₀) + b • (y - q₀) := by
      calc
        (a • x + b • y) - q₀ = (a • x + b • y) - (a + b) • q₀ := by rw [hab, one_smul]
        _ = a • (x - q₀) + b • (y - q₀) := by simp only [add_smul, smul_sub]; abel
    rw [hsplit, inner_add_right, inner_smul_right, inner_smul_right]
  have hrnorm : -2 * r * (a * ‖x - w‖ + b * ‖y - w‖) ≤ -2 * r * ‖(a • x + b • y) - w‖ := by
    have h2r : 0 ≤ 2 * r := by linarith
    linarith [mul_le_mul_of_nonneg_left hnorm h2r]
  have hconst : (a + b) * (H ^ 2 + r ^ 2 + ‖q₀ - w‖ ^ 2) = H ^ 2 + r ^ 2 + ‖q₀ - w‖ ^ 2 := by
    rw [hab, one_mul]
  simp only [smul_eq_mul]
  linarith

end AerialCRN
