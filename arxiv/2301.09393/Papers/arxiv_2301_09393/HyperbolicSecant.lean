module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lev B. Klebanov, Yulia V. Kuvaeva,
   "Heavy-tailed probability distributions in social sciences", arXiv:2301.09393 (v1),
   https://arxiv.org/abs/2301.09393v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.HyperbolicSecant.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

import Mathlib.Analysis.Complex.IntegerCompl
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Scaled Hyperbolic Secant Distribution (`arXiv:2301.09393v1`)

This module defines the scale-`σ` hyperbolic secant probability measure on `ℝ` arising as the
logarithmic limit law in Theorem 2.3 (`\label{th3}`, `main.tex:159-166`) of Klebanov and Kuvaeva,
*Heavy-tailed probability distributions in social sciences* (`arXiv:2301.09393v1`), as the
pushforward of `ProbabilityTheory.hyperbolicSecantMeasure` under `x ↦ (2 * σ / π) * x`, and
evaluates its characteristic function `ξ ↦ (cosh (σ * ξ))⁻¹`.

## Main declarations

- `Papers.arxiv_2301_09393.scaledHyperbolicSecantMeasure`: scale-`σ` hyperbolic secant measure
  `ProbabilityTheory.hyperbolicSecantMeasure.map (fun x ↦ (2 * σ / Real.pi) * x)`.
- `Papers.arxiv_2301_09393.isProbabilityMeasure_scaledHyperbolicSecantMeasure`: proof that
  `scaledHyperbolicSecantMeasure σ` is a probability measure.
- `Papers.arxiv_2301_09393.nullSingletonClass_scaledHyperbolicSecantMeasure`: atomlessness of
  `scaledHyperbolicSecantMeasure σ` for `0 < σ`.
- `Papers.arxiv_2301_09393.scaledHyperbolicSecantMeasure_apply_Iio`: cumulative distribution
  function `(2 / π) * arctan (exp (π * u / (2 * σ)))` derived from
  `ProbabilityTheory.cdf_hyperbolicSecantMeasure`.
- `Papers.arxiv_2301_09393.charFun_scaledHyperbolicSecantMeasure`: characteristic function
  `charFun (scaledHyperbolicSecantMeasure σ) ξ = (1 / cosh (σ * ξ) : ℂ)`.

## Source correspondence

- `main.tex` (`\label{sec2}`, Theorem 2.3 `\label{th3}`,
  lines 159–166).
-/

public section

namespace Papers.arxiv_2301_09393

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Real Complex

section HyperbolicSecant

/-- Scale-`σ` hyperbolic secant probability measure on `ℝ`, obtained by pushing forward the
standard `ProbabilityTheory.hyperbolicSecantMeasure` under `x ↦ (2 * σ / π) * x`. -/
@[expose]
noncomputable def scaledHyperbolicSecantMeasure (σ : ℝ) : Measure ℝ :=
  ProbabilityTheory.hyperbolicSecantMeasure.map (fun x : ℝ ↦ (2 * σ / Real.pi) * x)

/-- Definition unfolding lemma for `scaledHyperbolicSecantMeasure`. -/
theorem scaledHyperbolicSecantMeasure_def (σ : ℝ) :
    scaledHyperbolicSecantMeasure σ =
      ProbabilityTheory.hyperbolicSecantMeasure.map (fun x : ℝ ↦ (2 * σ / Real.pi) * x) :=
  rfl

/-- `scaledHyperbolicSecantMeasure σ` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_scaledHyperbolicSecantMeasure (σ : ℝ) :
    IsProbabilityMeasure (scaledHyperbolicSecantMeasure σ) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- `scaledHyperbolicSecantMeasure σ` is atomless for `0 < σ`. -/
theorem nullSingletonClass_scaledHyperbolicSecantMeasure {σ : ℝ} (hσ : 0 < σ) :
    NullSingletonClass (scaledHyperbolicSecantMeasure σ) where
  measure_singleton u := by
    have hc : 2 * σ / Real.pi ≠ 0 := by positivity
    rw [scaledHyperbolicSecantMeasure_def,
      Measure.map_apply (by fun_prop) (measurableSet_singleton u)]
    have hpre : (fun x : ℝ ↦ (2 * σ / Real.pi) * x) ⁻¹' {u} = {u / (2 * σ / Real.pi)} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun hx ↦ (eq_div_iff hc).mpr (mul_comm x _ ▸ hx),
        fun hx ↦ by rw [hx, mul_div_cancel₀ _ hc]⟩
    rw [hpre, measure_singleton]

/-- Cumulative distribution function of `scaledHyperbolicSecantMeasure σ` for `0 < σ`:
`μ(-∞, u) = (2 / π) * arctan (exp (π * u / (2 * σ)))`. -/
theorem scaledHyperbolicSecantMeasure_apply_Iio {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    (scaledHyperbolicSecantMeasure σ).real (Set.Iio u) =
      (2 / Real.pi) * Real.arctan (Real.exp (Real.pi * u / (2 * σ))) := by
  have hc : 0 < 2 * σ / Real.pi := by positivity
  have : NullSingletonClass (scaledHyperbolicSecantMeasure σ) :=
    nullSingletonClass_scaledHyperbolicSecantMeasure hσ
  have hIio_eq_Iic : (scaledHyperbolicSecantMeasure σ) (Set.Iio u) =
      (scaledHyperbolicSecantMeasure σ) (Set.Iic u) := by
    rw [← Set.Iio_union_right, measure_union (Set.disjoint_singleton_right.mpr (lt_irrefl u))
      (measurableSet_singleton u), measure_singleton u, add_zero]
  have hpre : (fun x : ℝ ↦ (2 * σ / Real.pi) * x) ⁻¹' Set.Iic u =
      Set.Iic (Real.pi * u / (2 * σ)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic]
    rw [← le_div_iff₀' hc]
    have hdiv : u / (2 * σ / Real.pi) = Real.pi * u / (2 * σ) := by
      field_simp [Real.pi_ne_zero, hσ.ne']
    rw [hdiv]
  rw [Measure.real, hIio_eq_Iic, scaledHyperbolicSecantMeasure_def,
    Measure.map_apply (by fun_prop) measurableSet_Iic, hpre, ← Measure.real,
    ← cdf_eq_real, ProbabilityTheory.cdf_hyperbolicSecantMeasure]

end HyperbolicSecant

section HyperbolicSecantCharFun

private lemma dyadic_add_mul_I_mem_integerComplement (m : ℤ) (hm : m ≠ 0) (y : ℝ) :
    (1 + (y : ℂ) * Complex.I) / (2 * (m : ℂ)) ∈ Complex.integerComplement := by
  rw [Complex.mem_integerComplement_iff]
  rintro ⟨n, hn⟩
  have h2m : (2 * (m : ℂ)) ≠ 0 := by exact_mod_cast mul_ne_zero two_ne_zero hm
  have heq : 1 + (y : ℂ) * Complex.I = (n : ℂ) * (2 * (m : ℂ)) := (div_eq_iff h2m).mp hn.symm
  have hre := congrArg Complex.re heq
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
    Complex.intCast_re, Complex.re_ofNat, Complex.intCast_im, Complex.im_ofNat, sub_zero] at hre
  ring_nf at hre
  have h2z : (1 : ℤ) = n * m * 2 := by exact_mod_cast hre
  omega

private lemma odd_add_mul_I_ne_zero (m : ℕ) (s y : ℝ) :
    (2 * (m : ℂ) + 1) + (s : ℂ) * (y : ℂ) * Complex.I ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.natCast_re,
    Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero, Complex.one_re, Complex.ofReal_re,
    Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_one, Complex.zero_re] at hre
  have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith

private lemma complex_cot_half_sub_cot (z : ℂ) (hz1 : Complex.sin (z / 2) ≠ 0)
    (hz2 : Complex.sin z ≠ 0) :
    Complex.cot (z / 2) - Complex.cot z = 1 / Complex.sin z := by
  rw [Complex.cot, Complex.cot]
  have hsin : Complex.sin z = 2 * Complex.sin (z / 2) * Complex.cos (z / 2) := by
    simpa [mul_div_cancel₀ z (two_ne_zero : (2 : ℂ) ≠ 0)] using Complex.sin_two_mul (z / 2)
  have hcos : Complex.cos z = 2 * (Complex.cos (z / 2)) ^ 2 - 1 := by
    simpa [mul_div_cancel₀ z (two_ne_zero : (2 : ℂ) ≠ 0)] using Complex.cos_two_mul (z / 2)
  rw [hsin, hcos]
  have hpyth : (Complex.sin (z / 2)) ^ 2 + (Complex.cos (z / 2)) ^ 2 = 1 :=
    Complex.sin_sq_add_cos_sq (z / 2)
  have hcos_ne : Complex.cos (z / 2) ≠ 0 := by
    intro h0
    apply hz2
    rw [hsin, h0]
    ring
  have hcos_sq : Complex.cos (z / 2) ^ 2 = 1 - Complex.sin (z / 2) ^ 2 :=
    eq_sub_of_add_eq' hpyth
  field_simp [hz1, hcos_ne]
  rw [hcos_sq]
  ring

private noncomputable def cotSeriesTerm (z : ℂ) (n : ℕ) : ℂ :=
  1 / (z - ((n : ℂ) + 1)) + 1 / (z + ((n : ℂ) + 1))

private lemma cot_series_rep_opaque {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) - 1 / z = ∑' n : ℕ, cotSeriesTerm z n :=
  cot_series_rep' hz

private lemma summable_cotSeriesTerm {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    Summable fun n : ℕ ↦ cotSeriesTerm z n :=
  summable_cotTerm hz

private lemma summable_norm_cotSeriesTerm {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    Summable fun n : ℕ ↦ ‖cotSeriesTerm z n‖ := by
  have h_p : Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ 2)⁻¹ := by
    have h2 : Summable fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ :=
      Real.summable_nat_pow_inv.mpr (by norm_num)
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h2
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * ‖z‖)
  have h_ge : ∀ n ≥ N, ‖cotSeriesTerm z n‖ ≤ 8 * ‖z‖ * ((n + 1 : ℝ) ^ 2)⁻¹ := by
    intro n hn
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2z : 2 * ‖z‖ ≤ (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    have hcast : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
      rw [← Nat.cast_one, ← Nat.cast_add, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
    have hsub_ge : ((n : ℝ) + 1) / 2 ≤ ‖z - ((n : ℂ) + 1)‖ := by
      have htri : ‖((n : ℂ) + 1)‖ - ‖z‖ ≤ ‖((n : ℂ) + 1) - z‖ := norm_sub_norm_le _ _
      rw [norm_sub_rev, hcast] at htri
      linarith
    have hadd_ge : ((n : ℝ) + 1) / 2 ≤ ‖z + ((n : ℂ) + 1)‖ := by
      have htri : ‖((n : ℂ) + 1)‖ - ‖-z‖ ≤ ‖((n : ℂ) + 1) - (-z)‖ := norm_sub_norm_le _ _
      rw [norm_neg, sub_neg_eq_add, hcast, add_comm ((n : ℂ) + 1)] at htri
      linarith
    have hhalf_pos : (0 : ℝ) < ((n : ℝ) + 1) / 2 := by positivity
    change ‖cotTerm z n‖ ≤ _
    rw [cotTerm_identity hz n, norm_mul, norm_mul, Complex.norm_ofNat, norm_div, norm_one,
      norm_mul, one_div, mul_inv]
    have hinv1 : ‖z + ((n : ℂ) + 1)‖⁻¹ ≤ (((n : ℝ) + 1) / 2)⁻¹ :=
      inv_anti₀ hhalf_pos hadd_ge
    have hinv2 : ‖z - ((n : ℂ) + 1)‖⁻¹ ≤ (((n : ℝ) + 1) / 2)⁻¹ :=
      inv_anti₀ hhalf_pos hsub_ge
    calc
      2 * ‖z‖ * (‖z + ((n : ℂ) + 1)‖⁻¹ * ‖z - ((n : ℂ) + 1)‖⁻¹)
        ≤ 2 * ‖z‖ * ((((n : ℝ) + 1) / 2)⁻¹ * (((n : ℝ) + 1) / 2)⁻¹) := by
          gcongr
      _ = 8 * ‖z‖ * ((n + 1 : ℝ) ^ 2)⁻¹ := by
          field_simp [hn1_pos.ne']
          ring
  rw [← summable_nat_add_iff N]
  exact ((summable_nat_add_iff N).mpr (h_p.mul_left (8 * ‖z‖))).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun m ↦ h_ge (m + N) (Nat.le_add_left N m)

private lemma even_injective : Function.Injective (fun k : ℕ ↦ 2 * k) := fun _ _ h ↦ by
  dsimp at h; omega

private lemma odd_injective : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun _ _ h ↦ by
  dsimp at h; omega

private lemma cotSeriesTerm_half (z : ℂ) (n : ℕ) :
    cotSeriesTerm (z / 2) n = 2 * cotSeriesTerm z (2 * n + 1) := by
  simp only [cotSeriesTerm, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hsub1 : z / 2 - ((n : ℂ) + 1) = (z - (2 * (n : ℂ) + 1 + 1)) / 2 := by ring
  have hsub2 : z / 2 + ((n : ℂ) + 1) = (z + (2 * (n : ℂ) + 1 + 1)) / 2 := by ring
  rw [hsub1, hsub2, one_div_div, one_div_div]
  ring

private lemma cot_half_sub_cot_eq_tsum_alt (z : ℂ)
    (hz : z ∈ Complex.integerComplement) (hz2 : z / 2 ∈ Complex.integerComplement) :
    (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (z / 2)) -
      (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) =
      1 / z + ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * cotSeriesTerm z n := by
  let f : ℕ → ℂ := cotSeriesTerm z
  have hcot1 : (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) - 1 / z = ∑' n : ℕ, f n :=
    cot_series_rep_opaque hz
  have hcot2 := cot_series_rep_opaque hz2
  have hsum1 : Summable f := summable_cotSeriesTerm hz
  have hterm2_tsum : ∑' n : ℕ, cotSeriesTerm (z / 2) n = 2 * ∑' k : ℕ, f (2 * k + 1) := by
    rw [← tsum_mul_left]
    exact tsum_congr (cotSeriesTerm_half z)
  have hsum1_even : Summable fun k : ℕ ↦ f (2 * k) := hsum1.comp_injective even_injective
  have hsum1_odd : Summable fun k : ℕ ↦ f (2 * k + 1) := hsum1.comp_injective odd_injective
  have heven_odd : (∑' k : ℕ, f (2 * k)) + (∑' k : ℕ, f (2 * k + 1)) = ∑' n : ℕ, f n :=
    tsum_even_add_odd hsum1_even hsum1_odd
  have hsum_alt : Summable fun n : ℕ ↦ (-1 : ℂ) ^ (n + 1) * f n := by
    refine Summable.of_norm ?_
    refine (summable_norm_cotSeriesTerm hz).congr fun n ↦ ?_
    dsimp only [f]
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hsum_alt_even : Summable fun k : ℕ ↦ (-1 : ℂ) ^ (2 * k + 1) * f (2 * k) := by
    simpa [Function.comp_def] using hsum_alt.comp_injective even_injective
  have hsum_alt_odd : Summable fun k : ℕ ↦ (-1 : ℂ) ^ (2 * k + 1 + 1) * f (2 * k + 1) := by
    simpa [Function.comp_def] using hsum_alt.comp_injective odd_injective
  have heven_odd_alt :
      (∑' k : ℕ, (-1 : ℂ) ^ (2 * k + 1) * f (2 * k)) +
        (∑' k : ℕ, (-1 : ℂ) ^ (2 * k + 1 + 1) * f (2 * k + 1)) =
      ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * f n :=
    tsum_even_add_odd (f := fun n : ℕ ↦ (-1 : ℂ) ^ (n + 1) * f n) hsum_alt_even hsum_alt_odd
  have h1 : ∑' k : ℕ, (-1 : ℂ) ^ (2 * k + 1) * f (2 * k) = -∑' k : ℕ, f (2 * k) := by
    rw [← (hsum1_even.hasSum.neg).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, neg_one_mul]
  have h2 : ∑' k : ℕ, (-1 : ℂ) ^ (2 * k + 1 + 1) * f (2 * k + 1) = ∑' k : ℕ, f (2 * k + 1) := by
    refine tsum_congr fun k ↦ ?_
    have hexp : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
    rw [hexp, pow_mul, neg_one_sq, one_pow, one_mul]
  have hdiv : 1 / (z / 2) - 1 / z = 1 / z := by
    rw [one_div_div]
    ring
  have h1_eq : (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) =
      1 / z + (∑' k : ℕ, f (2 * k)) + ∑' k : ℕ, f (2 * k + 1) := by
    rw [sub_eq_iff_eq_add.mp hcot1, ← heven_odd]
    ring
  have h2_eq : (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (z / 2)) =
      1 / (z / 2) + 2 * ∑' k : ℕ, f (2 * k + 1) := by
    rw [sub_eq_iff_eq_add.mp hcot2, hterm2_tsum]
    ring
  have h3_eq : ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * f n =
      -(∑' k : ℕ, f (2 * k)) + ∑' k : ℕ, f (2 * k + 1) := by
    rw [← heven_odd_alt, h1, h2]
  change (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (z / 2)) -
      (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) =
    1 / z + ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * f n
  rw [h2_eq, h1_eq, h3_eq]
  linear_combination hdiv

private lemma tendsto_alternating_odd_inv_sq (y : ℝ) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
      (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) / ((2 * (k : ℝ) + 1) ^ 2 + y ^ 2)) atTop
      (𝓝 (Real.pi / (4 * Real.cosh (y * Real.pi / 2)))) := by
  let z : ℂ := (1 + (y : ℂ) * Complex.I) / 2
  have hz : z ∈ Complex.integerComplement := by
    simpa [z] using dyadic_add_mul_I_mem_integerComplement 1 one_ne_zero y
  have hz2 : z / 2 ∈ Complex.integerComplement := by
    have hdiv : z / 2 = (1 + (y : ℂ) * Complex.I) / (2 * (2 : ℤ)) := by
      dsimp [z]
      push_cast
      ring
    rw [hdiv]
    exact dyadic_add_mul_I_mem_integerComplement 2 (by norm_num) y
  have hdiff_cot := cot_half_sub_cot_eq_tsum_alt z hz hz2
  have hsum_alt : Summable fun n : ℕ ↦ (-1 : ℂ) ^ (n + 1) * cotSeriesTerm z n := by
    refine Summable.of_norm ?_
    refine (summable_norm_cotSeriesTerm hz).congr fun n ↦ ?_
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  let u : ℕ → ℂ := fun k ↦ (-1 : ℂ) ^ k * 2 / ((2 * (k : ℂ) + 1) + (y : ℂ) * Complex.I)
  let v : ℕ → ℂ := fun k ↦ (-1 : ℂ) ^ k * 2 / ((2 * (k : ℂ) + 1) - (y : ℂ) * Complex.I)
  have hu0 : u 0 = 1 / z := by
    have hne : (1 + (y : ℂ) * Complex.I) ≠ 0 := by
      simpa using odd_add_mul_I_ne_zero 0 1 y
    simp only [u, z, pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_add]
    field_simp [hne]
  have htele : ∀ n : ℕ, (-1 : ℂ) ^ (n + 1) * cotSeriesTerm z n = v n + u (n + 1) := by
    intro n
    have hd1 : (2 * (n : ℂ) + 1) - (y : ℂ) * Complex.I ≠ 0 := by
      simpa [sub_eq_add_neg, neg_mul] using odd_add_mul_I_ne_zero n (-1) y
    have hd2 : (2 * ((n : ℂ) + 1) + 1) + (y : ℂ) * Complex.I ≠ 0 := by
      simpa [Nat.cast_add, Nat.cast_one] using odd_add_mul_I_ne_zero (n + 1) 1 y
    have hd3 : z - ((n : ℂ) + 1) ≠ 0 := by
      intro h0
      apply hd1
      dsimp [z] at h0
      linear_combination -2 * h0
    have hd4 : z + ((n : ℂ) + 1) ≠ 0 := by
      intro h0
      apply hd2
      dsimp [z] at h0
      linear_combination 2 * h0
    have hv_eq : v n = (-1 : ℂ) ^ (n + 1) / (z - ((n : ℂ) + 1)) := by
      have hden : (2 * (n : ℂ) + 1) - (y : ℂ) * Complex.I = -2 * (z - ((n : ℂ) + 1)) := by
        dsimp [z]; ring
      dsimp [v]
      rw [hden, pow_succ']
      field_simp [hd3]
    have hu_eq : u (n + 1) = (-1 : ℂ) ^ (n + 1) / (z + ((n : ℂ) + 1)) := by
      have hden : (2 * ((n : ℂ) + 1) + 1) + (y : ℂ) * Complex.I = 2 * (z + ((n : ℂ) + 1)) := by
        dsimp [z]; ring
      simp only [u, Nat.cast_add, Nat.cast_one]
      rw [hden]
      field_simp [hd4]
    rw [hv_eq, hu_eq, cotSeriesTerm, mul_add]
    ring
  have hpartial : ∀ N : ℕ,
      u 0 + ∑ n ∈ Finset.range N, (-1 : ℂ) ^ (n + 1) * cotSeriesTerm z n =
        (∑ k ∈ Finset.range N, (u k + v k)) + u N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih, htele N, Finset.sum_range_succ]
      ring
  have hu_tendsto : Tendsto u atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ k : ℕ, ‖u k‖ ≤ 2 / (2 * (k : ℝ) + 1) := by
      intro k
      simp only [u, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_ofNat]
      gcongr
      have hre : ((2 * (k : ℂ) + 1) + (y : ℂ) * Complex.I).re = 2 * (k : ℝ) + 1 := by simp
      calc
        2 * (k : ℝ) + 1 = |((2 * (k : ℂ) + 1) + (y : ℂ) * Complex.I).re| := by
          rw [hre, abs_of_pos (by positivity)]
        _ ≤ ‖(2 * (k : ℂ) + 1) + (y : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ ↦ norm_nonneg _) hbound
    have hden : Tendsto (fun k : ℕ ↦ 2 * (k : ℝ) + 1) atTop atTop :=
      Tendsto.atTop_add (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two) tendsto_const_nhds
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hden).const_mul 2
  have huv_eq : ∀ k : ℕ, u k + v k =
      ((4 * (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) / ((2 * (k : ℝ) + 1) ^ 2 + y ^ 2) : ℝ) : ℂ) := by
    intro k
    simp only [u, v]
    have hd1 : (2 * (k : ℂ) + 1) + (y : ℂ) * Complex.I ≠ 0 := by
      simpa using odd_add_mul_I_ne_zero k 1 y
    have hd2 : (2 * (k : ℂ) + 1) - (y : ℂ) * Complex.I ≠ 0 := by
      simpa [sub_eq_add_neg, neg_mul] using odd_add_mul_I_ne_zero k (-1) y
    have hd3 : ((2 * (k : ℝ) + 1) ^ 2 + y ^ 2 : ℝ) ≠ 0 := by positivity
    have hd3c : ((2 * (k : ℂ) + 1) ^ 2 + (y : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hd3
    push_cast
    field_simp [hd1, hd2, hd3c]
    linear_combination 4 * (2 * (k : ℂ) + 1) * (y : ℂ) ^ 2 * Complex.I_mul_I
  have htend_lhs : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (u k + v k)) atTop
      (𝓝 ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (z / 2)) -
        (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z))) := by
    have ht1 : Tendsto (fun N : ℕ ↦
        u 0 + ∑ n ∈ Finset.range N, (-1 : ℂ) ^ (n + 1) * cotSeriesTerm z n - u N) atTop
        (𝓝 (u 0 + ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * cotSeriesTerm z n - 0)) :=
      (tendsto_const_nhds.add hsum_alt.hasSum.tendsto_sum_nat).sub hu_tendsto
    have hlim_eq : u 0 + ∑' n : ℕ, (-1 : ℂ) ^ (n + 1) * cotSeriesTerm z n - 0 =
        (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (z / 2)) -
          (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) := by
      rw [sub_zero, hu0, ← hdiff_cot]
    rw [hlim_eq] at ht1
    refine ht1.congr fun N ↦ ?_
    rw [hpartial N, add_sub_cancel_right]
  have hcot_val : (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (z / 2)) -
      (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) =
      ((Real.pi / Real.cosh (y * Real.pi / 2) : ℝ) : ℂ) := by
    have hsin1 : Complex.sin (((Real.pi : ℂ) * z) / 2) ≠ 0 := by
      have heq : ((Real.pi : ℂ) * z) / 2 = (Real.pi : ℂ) * (z / 2) := by ring
      rw [heq]
      exact sin_pi_mul_ne_zero hz2
    have hsin2 : Complex.sin ((Real.pi : ℂ) * z) ≠ 0 := sin_pi_mul_ne_zero hz
    have h1 := complex_cot_half_sub_cot ((Real.pi : ℂ) * z) hsin1 hsin2
    have heq2 : ((Real.pi : ℂ) * z) / 2 = (Real.pi : ℂ) * (z / 2) := by ring
    rw [heq2] at h1
    have hsin_val : Complex.sin ((Real.pi : ℂ) * z) = (Real.cosh (y * Real.pi / 2) : ℂ) := by
      have harg : (Real.pi : ℂ) * z =
          (Real.pi : ℂ) / 2 + ((y * Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
        dsimp [z]
        push_cast
        ring
      rw [harg, Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two,
        Complex.cos_mul_I, Complex.ofReal_cosh]
      ring
    calc
      (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (z / 2)) -
          (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z)
        = (Real.pi : ℂ) * (Complex.cot ((Real.pi : ℂ) * (z / 2)) -
            Complex.cot ((Real.pi : ℂ) * z)) := by ring
      _ = (Real.pi : ℂ) * (1 / Complex.sin ((Real.pi : ℂ) * z)) := by rw [h1]
      _ = ((Real.pi / Real.cosh (y * Real.pi / 2) : ℝ) : ℂ) := by
          rw [hsin_val]
          push_cast
          ring
  rw [hcot_val] at htend_lhs
  have htend_real : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
      4 * (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) / ((2 * (k : ℝ) + 1) ^ 2 + y ^ 2)) atTop
      (𝓝 (Real.pi / Real.cosh (y * Real.pi / 2))) := by
    have hre := (Complex.reCLM.continuous.tendsto _).comp htend_lhs
    refine hre.congr' ?_
    refine Eventually.of_forall fun N ↦ ?_
    simp only [Function.comp_def, Complex.reCLM_apply, map_sum, huv_eq, Complex.ofReal_re]
  have hdiv4 := htend_real.div_const 4
  have hlim4 : (Real.pi / Real.cosh (y * Real.pi / 2)) / 4 =
      Real.pi / (4 * Real.cosh (y * Real.pi / 2)) := by ring
  rw [hlim4] at hdiv4
  refine hdiv4.congr fun N ↦ ?_
  rw [Finset.sum_div]
  congr 1 with k
  ring

private noncomputable def expCosTerm (y : ℝ) (k : ℕ) (v : ℝ) : ℝ :=
  2 * (-1 : ℝ) ^ k * Real.exp (-(2 * (k : ℝ) + 1) * v) * Real.cos (y * v)

private noncomputable def expCosAnti (y : ℝ) (k : ℕ) (v : ℝ) : ℝ :=
  2 * (-1 : ℝ) ^ k * Real.exp (-(2 * (k : ℝ) + 1) * v) *
    (-(2 * (k : ℝ) + 1) * Real.cos (y * v) + y * Real.sin (y * v)) /
    ((2 * (k : ℝ) + 1) ^ 2 + y ^ 2)

private lemma hasDerivAt_expCosAnti (y : ℝ) (k : ℕ) (v : ℝ) :
    HasDerivAt (expCosAnti y k) (expCosTerm y k v) v := by
  let a : ℝ := 2 * (k : ℝ) + 1
  have hden : a ^ 2 + y ^ 2 ≠ 0 := by positivity
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-a * t)) (Real.exp (-a * v) * (-a)) v := by
    convert (Real.hasDerivAt_exp (-a * v)).comp v ((hasDerivAt_id v).const_mul (-a)) using 1
    · ext t; simp
    · simp
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (y * t)) (-Real.sin (y * v) * y) v := by
    convert (Real.hasDerivAt_cos (y * v)).comp v ((hasDerivAt_id v).const_mul y) using 1
    · ext t; simp
    · simp
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (y * t)) (Real.cos (y * v) * y) v := by
    convert (Real.hasDerivAt_sin (y * v)).comp v ((hasDerivAt_id v).const_mul y) using 1
    · ext t; simp
    · simp
  have htrig : HasDerivAt (fun t : ℝ ↦ -a * Real.cos (y * t) + y * Real.sin (y * t))
      (-a * (-Real.sin (y * v) * y) + y * (Real.cos (y * v) * y)) v :=
    (hcos.const_mul (-a)).add (hsin.const_mul y)
  have hprod := ((hexp.fun_mul htrig).const_mul (2 * (-1 : ℝ) ^ k)).div_const (a ^ 2 + y ^ 2)
  convert hprod.congr_deriv ?_ using 1
  · ext t; dsimp [expCosAnti, a]; ring
  · dsimp [expCosTerm, a]; field_simp [hden]; ring

private lemma tendsto_expCosAnti_atTop (y : ℝ) (k : ℕ) :
    Tendsto (expCosAnti y k) atTop (𝓝 0) := by
  let a : ℝ := 2 * (k : ℝ) + 1
  have ha_pos : 0 < a := by positivity
  have hden : 0 < a ^ 2 + y ^ 2 := by positivity
  let C : ℝ := 2 * (a + |y|) / (a ^ 2 + y ^ 2)
  have hbound : ∀ v : ℝ, ‖expCosAnti y k v‖ ≤ C * Real.exp (-a * v) := by
    intro v
    dsimp [expCosAnti]
    rw [abs_div, abs_of_pos hden, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2), abs_pow, abs_neg, abs_one, one_pow, mul_one,
      abs_of_pos (Real.exp_pos _)]
    have htrig_le : |-a * Real.cos (y * v) + y * Real.sin (y * v)| ≤ a + |y| := by
      calc
        |-a * Real.cos (y * v) + y * Real.sin (y * v)|
          ≤ |-a * Real.cos (y * v)| + |y * Real.sin (y * v)| := abs_add_le _ _
        _ = a * |Real.cos (y * v)| + |y| * |Real.sin (y * v)| := by
            rw [abs_mul, abs_neg, abs_of_pos ha_pos, abs_mul]
        _ ≤ a * 1 + |y| * 1 := by
            gcongr
            · exact Real.abs_cos_le_one _
            · exact Real.abs_sin_le_one _
        _ = a + |y| := by ring
    dsimp [C, a]
    calc
      2 * Real.exp (-(2 * (k : ℝ) + 1) * v) *
          |-(2 * (k : ℝ) + 1) * Real.cos (y * v) + y * Real.sin (y * v)| /
          ((2 * (k : ℝ) + 1) ^ 2 + y ^ 2)
        ≤ 2 * Real.exp (-(2 * (k : ℝ) + 1) * v) * (2 * (k : ℝ) + 1 + |y|) /
            ((2 * (k : ℝ) + 1) ^ 2 + y ^ 2) := by gcongr
      _ = 2 * (2 * (k : ℝ) + 1 + |y|) / ((2 * (k : ℝ) + 1) ^ 2 + y ^ 2) *
            Real.exp (-(2 * (k : ℝ) + 1) * v) := by ring
  have hexp_lim : Tendsto (fun v : ℝ ↦ C * Real.exp (-a * v)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun v : ℝ ↦ -a * v) atTop atBot := by
      have ha_neg : -a < 0 := by linarith
      simpa using Tendsto.const_mul_atTop_of_neg ha_neg tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp_lim
    (fun _ ↦ norm_nonneg _) hbound

private lemma integrableOn_expCosTerm (y : ℝ) (k : ℕ) :
    IntegrableOn (expCosTerm y k) (Set.Ioi 0) := by
  let a : ℝ := 2 * (k : ℝ) + 1
  have ha_pos : 0 < a := by positivity
  have hexp_int : IntegrableOn (fun v : ℝ ↦ 2 * Real.exp (-a * v)) (Set.Ioi 0) := by
    have hderiv : ∀ v ∈ Set.Ioi (0 : ℝ),
        HasDerivAt (fun t : ℝ ↦ -(2 / a) * Real.exp (-a * t)) (2 * Real.exp (-a * v)) v := by
      intro v _
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-a * t)) (Real.exp (-a * v) * (-a)) v := by
        convert (Real.hasDerivAt_exp (-a * v)).comp v ((hasDerivAt_id v).const_mul (-a)) using 1
        · ext t; simp
        · simp
      refine (hexp.const_mul (-(2 / a))).congr_deriv ?_
      field_simp [ha_pos.ne']
    have htend : Tendsto (fun t : ℝ ↦ -(2 / a) * Real.exp (-a * t)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ -a * t) atTop atBot := by
        have ha_neg : -a < 0 := by linarith
        simpa using Tendsto.const_mul_atTop_of_neg ha_neg tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (-(2 / a))
    exact integrableOn_Ioi_deriv_of_nonneg (by fun_prop) hderiv
      (fun v _ ↦ by positivity) htend
  refine Integrable.mono' hexp_int
    (by unfold expCosTerm; fun_prop) (ae_of_all _ fun v ↦ ?_)
  dsimp [expCosTerm]
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
    abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_of_pos (Real.exp_pos _)]
  calc
    2 * Real.exp (-(2 * (k : ℝ) + 1) * v) * |Real.cos (y * v)|
      ≤ 2 * Real.exp (-(2 * (k : ℝ) + 1) * v) * 1 := by
        gcongr
        exact Real.abs_cos_le_one _
    _ = 2 * Real.exp (-a * v) := by dsimp [a]; ring

private lemma setIntegral_Ioi_expCosTerm (y : ℝ) (k : ℕ) :
    ∫ v in Set.Ioi 0, expCosTerm y k v =
      2 * (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) / ((2 * (k : ℝ) + 1) ^ 2 + y ^ 2) := by
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun v _ ↦ hasDerivAt_expCosAnti y k v) (integrableOn_expCosTerm y k)
    (tendsto_expCosAnti_atTop y k)
  rw [hftc, zero_sub]
  simp only [expCosAnti, mul_zero, Real.exp_zero, mul_one, Real.cos_zero, Real.sin_zero,
    add_zero]
  ring

private lemma cosh_eq_one_add_exp_neg_two_mul (v : ℝ) :
    Real.cosh v = (1 + Real.exp (-2 * v)) / (2 * Real.exp (-v)) := by
  rw [Real.cosh_eq, Real.exp_neg]
  have hexp_ne : Real.exp v ≠ 0 := (Real.exp_pos v).ne'
  have hexp2 : Real.exp (-2 * v) = (Real.exp v)⁻¹ ^ 2 := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp2]
  field_simp [hexp_ne]

private lemma setIntegral_Ioi_cos_div_cosh (y : ℝ) :
    ∫ v in Set.Ioi 0, Real.cos (y * v) / Real.cosh v =
      Real.pi / (2 * Real.cosh (y * Real.pi / 2)) := by
  let S : ℕ → ℝ → ℝ := fun N v ↦ ∑ k ∈ Finset.range N, expCosTerm y k v
  have hS_eq : ∀ (N : ℕ) (v : ℝ),
      S N v = 2 * Real.exp (-v) * Real.cos (y * v) *
        ((1 - (-Real.exp (-2 * v)) ^ N) / (1 + Real.exp (-2 * v))) := by
    intro N v
    dsimp [S, expCosTerm]
    have hterm : ∀ k : ℕ,
        2 * (-1 : ℝ) ^ k * Real.exp (-(2 * (k : ℝ) + 1) * v) * Real.cos (y * v) =
          (2 * Real.exp (-v) * Real.cos (y * v)) * (-Real.exp (-2 * v)) ^ k := by
      intro k
      have hexp : Real.exp (-(2 * (k : ℝ) + 1) * v) = Real.exp (-v) * (Real.exp (-2 * v)) ^ k := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring
      rw [hexp, neg_pow]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hne : -Real.exp (-2 * v) ≠ 1 := by linarith [Real.exp_pos (-2 * v)]
    rw [geom_sum_eq hne]
    have h1 : (-Real.exp (-2 * v) - 1) = -(1 + Real.exp (-2 * v)) := by ring
    rw [h1, div_neg]
    ring
  have hbound_int : IntegrableOn (fun v : ℝ ↦ 2 / Real.cosh v) (Set.Ioi 0) := by
    have h1 : IntegrableOn ProbabilityTheory.hyperbolicSecantPDFReal (Set.Ioi 0) :=
      ProbabilityTheory.integrable_hyperbolicSecantPDFReal.integrableOn
    have h2 : IntegrableOn (fun v ↦ (2 * Real.pi) * ProbabilityTheory.hyperbolicSecantPDFReal v)
        (Set.Ioi 0) := h1.const_mul (2 * Real.pi)
    refine h2.congr_fun (fun v _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [ProbabilityTheory.hyperbolicSecantPDFReal_def]
    field_simp [Real.pi_ne_zero]
  have hdom : ∀ N : ℕ, ∀ᵐ v ∂volume.restrict (Set.Ioi 0), ‖S N v‖ ≤ 2 / Real.cosh v := by
    intro N
    refine (ae_restrict_mem measurableSet_Ioi).mono fun v (hv : 0 < v) ↦ ?_
    rw [hS_eq N v, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos (Real.exp_pos (-v)),
      abs_div, abs_of_pos (by positivity : 0 < 1 + Real.exp (-2 * v))]
    have hexp_lt : Real.exp (-2 * v) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hnum_le : |1 - (-Real.exp (-2 * v)) ^ N| ≤ 2 := by
      calc
        |1 - (-Real.exp (-2 * v)) ^ N|
          ≤ |1| + |(-Real.exp (-2 * v)) ^ N| := abs_sub _ _
        _ = 1 + (Real.exp (-2 * v)) ^ N := by
            rw [abs_one, abs_pow, abs_neg, abs_of_pos (Real.exp_pos _)]
        _ ≤ 1 + 1 := by
            gcongr
            exact pow_le_one₀ (Real.exp_pos _).le hexp_lt.le
        _ = 2 := by norm_num
    calc
      2 * Real.exp (-v) * |Real.cos (y * v)| *
          (|1 - (-Real.exp (-2 * v)) ^ N| / (1 + Real.exp (-2 * v)))
        ≤ 2 * Real.exp (-v) * 1 * (2 / (1 + Real.exp (-2 * v))) := by
          gcongr
          exact Real.abs_cos_le_one _
      _ = 2 / Real.cosh v := by
          rw [cosh_eq_one_add_exp_neg_two_mul]
          have hexp_ne : Real.exp (-v) ≠ 0 := (Real.exp_pos (-v)).ne'
          have hden_ne : 1 + Real.exp (-2 * v) ≠ 0 := by positivity
          field_simp [hexp_ne, hden_ne]
  have hlim_ae : ∀ᵐ v ∂volume.restrict (Set.Ioi 0),
      Tendsto (fun N : ℕ ↦ S N v) atTop (𝓝 (Real.cos (y * v) / Real.cosh v)) := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun v (hv : 0 < v) ↦ ?_
    have hexp_lt : Real.exp (-2 * v) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hpow_lim : Tendsto (fun N : ℕ ↦ (-Real.exp (-2 * v)) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
        rw [Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _)]
        exact hexp_lt)
    have hfrac : Tendsto (fun N : ℕ ↦
        2 * Real.exp (-v) * Real.cos (y * v) *
          ((1 - (-Real.exp (-2 * v)) ^ N) / (1 + Real.exp (-2 * v)))) atTop
        (𝓝 (2 * Real.exp (-v) * Real.cos (y * v) * ((1 - 0) / (1 + Real.exp (-2 * v))))) :=
      ((tendsto_const_nhds.sub hpow_lim).div_const _).const_mul _
    have hval : 2 * Real.exp (-v) * Real.cos (y * v) * ((1 - 0) / (1 + Real.exp (-2 * v))) =
        Real.cos (y * v) / Real.cosh v := by
      rw [cosh_eq_one_add_exp_neg_two_mul]
      have hexp_ne : Real.exp (-v) ≠ 0 := (Real.exp_pos (-v)).ne'
      have hden_ne : 1 + Real.exp (-2 * v) ≠ 0 := by positivity
      field_simp [hexp_ne, hden_ne]
      ring
    rw [hval] at hfrac
    exact hfrac.congr fun N ↦ (hS_eq N v).symm
  have hS_meas : ∀ N : ℕ, AEStronglyMeasurable (S N) (volume.restrict (Set.Ioi 0)) := fun N ↦
    Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
      (integrableOn_expCosTerm y k).aestronglyMeasurable
  have hdom_conv := tendsto_integral_of_dominated_convergence (fun v ↦ 2 / Real.cosh v)
    hS_meas hbound_int hdom hlim_ae
  have hsum_int : ∀ N : ℕ, ∫ v in Set.Ioi 0, S N v =
      ∑ k ∈ Finset.range N,
        2 * (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) / ((2 * (k : ℝ) + 1) ^ 2 + y ^ 2) := by
    intro N
    dsimp [S]
    rw [integral_finsetSum _ fun k _ ↦ integrableOn_expCosTerm y k]
    simp_rw [setIntegral_Ioi_expCosTerm y]
  simp_rw [hsum_int] at hdom_conv
  have hlim_tsum : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
      2 * (-1 : ℝ) ^ k * (2 * (k : ℝ) + 1) / ((2 * (k : ℝ) + 1) ^ 2 + y ^ 2)) atTop
      (𝓝 (Real.pi / (2 * Real.cosh (y * Real.pi / 2)))) := by
    have hmul := (tendsto_alternating_odd_inv_sq y).const_mul 2
    have hval : 2 * (Real.pi / (4 * Real.cosh (y * Real.pi / 2))) =
        Real.pi / (2 * Real.cosh (y * Real.pi / 2)) := by ring
    rw [hval] at hmul
    refine hmul.congr fun N ↦ ?_
    rw [Finset.mul_sum]
    congr 1 with k
    ring
  exact tendsto_nhds_unique hdom_conv hlim_tsum

/-- Characteristic function of the scale-`σ` hyperbolic secant distribution (`0 < σ`):
`𝔼_{μ_σ}[e^{i ξ U}] = 1 / cosh (σ * ξ)`. -/
theorem charFun_scaledHyperbolicSecantMeasure {σ : ℝ} (hσ : 0 < σ) (ξ : ℝ) :
    charFun (scaledHyperbolicSecantMeasure σ) ξ = (1 / Real.cosh (σ * ξ) : ℂ) := by
  let c : ℝ := 2 * σ / Real.pi
  let y : ℝ := c * ξ
  have hmap : charFun (scaledHyperbolicSecantMeasure σ) ξ =
      charFun ProbabilityTheory.hyperbolicSecantMeasure y := by
    rw [scaledHyperbolicSecantMeasure_def, charFun_apply_real, charFun_apply_real,
      integral_map (by fun_prop) (by fun_prop)]
    congr 1 with v
    congr 1
    dsimp [c, y]
    push_cast
    ring
  rw [hmap, charFun_apply_real, ProbabilityTheory.hyperbolicSecantMeasure_def,
    funext ProbabilityTheory.hyperbolicSecantPDF_eq_ofReal]
  have hmeas_dens : Measurable fun v : ℝ ↦
      ENNReal.ofReal (ProbabilityTheory.hyperbolicSecantPDFReal v) :=
    ENNReal.measurable_ofReal.comp ProbabilityTheory.measurable_hyperbolicSecantPDFReal
  rw [integral_withDensity_eq_integral_toReal_smul hmeas_dens
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have h_eq : ∀ v : ℝ,
      (ENNReal.ofReal (ProbabilityTheory.hyperbolicSecantPDFReal v)).toReal •
          Complex.exp ((y : ℂ) * (v : ℂ) * Complex.I) =
        (1 / (Real.pi : ℂ)) *
          (((1 / Real.cosh v : ℝ) : ℂ) * Complex.exp ((y : ℂ) * (v : ℂ) * Complex.I)) := by
    intro v
    rw [ENNReal.toReal_ofReal (ProbabilityTheory.hyperbolicSecantPDFReal_nonneg v),
      Complex.real_smul, ProbabilityTheory.hyperbolicSecantPDFReal_def]
    push_cast
    field_simp [Real.pi_ne_zero]
  simp_rw [h_eq, integral_const_mul]
  let g : ℝ → ℂ := fun v ↦
    ((1 / Real.cosh v : ℝ) : ℂ) * Complex.exp ((y : ℂ) * (v : ℂ) * Complex.I)
  have hg_int : Integrable g volume := by
    have h1 := ProbabilityTheory.integrable_hyperbolicSecantPDFReal.const_mul Real.pi
    refine h1.mono' (by dsimp [g]; fun_prop) (ae_of_all _ fun v ↦ ?_)
    dsimp [g]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one, abs_of_pos (by
        have : 0 < Real.cosh v := lt_of_lt_of_le zero_lt_one (by
          rw [Real.cosh_eq]
          linarith [Real.add_one_le_exp v, Real.add_one_le_exp (-v)])
        positivity)]
    rw [ProbabilityTheory.hyperbolicSecantPDFReal_def]
    field_simp [Real.pi_ne_zero]
    exact le_rfl
  have hsplit : ∫ v, g v = (∫ v in Set.Iic 0, g v) + (∫ v in Set.Ioi 0, g v) := by
    simpa [Set.compl_Iic] using (integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hg_int).symm
  have hIic_eq : ∫ v in Set.Iic 0, g v = ∫ v in Set.Ioi 0, g (-v) := by
    rw [integral_Iic_eq_integral_Iio]
    have hemb := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (fun v ↦ g (-v)) (Set.Ioi 0)
    have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by ext v; simp
    simpa [hpre] using hemb
  rw [hsplit, hIic_eq, add_comm, ← integral_add hg_int.integrableOn hg_int.comp_neg.integrableOn]
  have hsymm : ∀ v : ℝ, g v + g (-v) =
      (2 : ℂ) * ((Real.cos (y * v) / Real.cosh v : ℝ) : ℂ) := by
    intro v
    have hcos_c : Complex.exp ((y : ℂ) * (v : ℂ) * Complex.I) +
        Complex.exp ((y : ℂ) * ((-v : ℝ) : ℂ) * Complex.I) =
        (2 : ℂ) * ((Real.cos (y * v) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cos, Complex.cos, Complex.ofReal_mul, Complex.ofReal_neg]
      dsimp [y, c]
      push_cast
      rw [mul_div_cancel₀ _ two_ne_zero]
      congr 1; congr 1; ring
    dsimp [g]
    rw [Real.cosh_neg, ← mul_add, hcos_c]
    push_cast
    ring
  simp_rw [hsymm]
  rw [integral_const_mul, integral_complex_ofReal, setIntegral_Ioi_cos_div_cosh y]
  have hy_arg : y * Real.pi / 2 = σ * ξ := by
    dsimp [y, c]
    field_simp [Real.pi_ne_zero]
  rw [hy_arg]
  push_cast
  field_simp [Real.pi_ne_zero]

end HyperbolicSecantCharFun

end Papers.arxiv_2301_09393

end
