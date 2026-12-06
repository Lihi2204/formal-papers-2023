module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Capacity of the treelike
   sign perceptrons neural networks with one hidden layer – RDT based upper bounds",
   arXiv:2312.08244, https://arxiv.org/abs/2312.08244, DOI:
   https://doi.org/10.1109/tit.2026.3732615. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08244.Defs

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Gaussian Error-Function Moments and Quadrature Helpers

Exact evaluations of the half-line Gaussian error-function moments
`erfMoment k = (2 / √(2 * π)) * ∫_{0}^∞ g^2 * erf(g / √2)^k * exp(-g^2 / 2) dg` for
`k = 0, 1, 2, 3, 4`, together with integration-by-parts reductions for `phiThree`, Taylor
brackets for `Real.arctan`, and rational square-root bounds for `√3` and `√15`.

## Main declarations

* `erfMoment`, `erfMoment_zero`, `erfMoment_one`, `erfMoment_two`, `erfMoment_three`,
  `erfMoment_four`.
* `integral_phiThree_mul_eq`, `integral_even_eq_two_mul_Ioi`.
* `arctan_taylor_bounds`, `sqrt_three_bounds`, `sqrt_fifteen_bounds`.
-/

public section

namespace Papers.arxiv_2312_08244

open MeasureTheory Filter
open scoped Topology

/-- Half-line Gaussian moment `(2 / √(2 * π)) * ∫_{Ioi 0} g^2 * erf(g / √2)^k * exp(-g^2 / 2)`. -/
noncomputable def erfMoment (k : ℕ) : ℝ :=
  (2 / √(2 * Real.pi)) * ∫ g in Set.Ioi (0 : ℝ),
    g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ k * Real.exp (-g ^ 2 / 2)

/-- Defining equation for `erfMoment`. -/
theorem erfMoment_def (k : ℕ) :
    erfMoment k = (2 / √(2 * Real.pi)) * ∫ g in Set.Ioi (0 : ℝ),
      g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ k * Real.exp (-g ^ 2 / 2) := by rfl

/-- Evenness reduction `∫ g, f g = 2 * ∫_{Ioi 0} f g`. -/
theorem integral_even_eq_two_mul_Ioi {f : ℝ → ℝ} (hf : Integrable f)
    (heven : ∀ x : ℝ, f (-x) = f x) :
    ∫ x : ℝ, f x = 2 * ∫ x in Set.Ioi (0 : ℝ), f x := by
  have hcompl : ∫ x in Set.Iic (0 : ℝ), f x = ∫ x in Set.Ioi (0 : ℝ), f x := by
    have h0 := integral_comp_neg_Ioi (0 : ℝ) f
    rw [neg_zero] at h0
    rw [← h0]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ heven x
  have hadd := integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hf
  rw [Set.compl_Ioi, hcompl] at hadd
  linarith

private lemma hasDerivAt_erf_div_sqrt_two (g : ℝ) :
    HasDerivAt (fun t ↦ TauCeti.Real.erf (t / √2))
      (√(2 / Real.pi) * Real.exp (-g ^ 2 / 2)) g := by
  have h := (TauCeti.Real.hasDerivAt_erf (g / √2)).comp g ((hasDerivAt_id g).div_const √2)
  refine h.congr_deriv ?_
  rw [div_pow, Real.sq_sqrt zero_le_two, Real.sqrt_div zero_le_two Real.pi]
  have h2 : (√2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr zero_lt_two)
  have hpi : (√Real.pi : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  field_simp
  rw [Real.sq_sqrt zero_le_two]

private lemma tendsto_erf_div_sqrt_two_atTop :
    Tendsto (fun g : ℝ ↦ TauCeti.Real.erf (g / √2)) atTop (𝓝 1) :=
  TauCeti.Real.tendsto_erf_atTop.comp
    (tendsto_id.atTop_div_const (Real.sqrt_pos.mpr zero_lt_two))

private lemma tendsto_exp_neg_sq_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun g : ℝ ↦ Real.exp (-c * g ^ 2)) atTop (𝓝 0) := by
  refine Real.tendsto_exp_atBot.comp ?_
  have hsq : Tendsto (fun g : ℝ ↦ g ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  simpa only [neg_mul, Function.comp_def] using
    tendsto_neg_atTop_atBot.comp (hsq.const_mul_atTop hc)

private lemma tendsto_mul_exp_neg_sq_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun g : ℝ ↦ g * Real.exp (-c * g ^ 2)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun g : ℝ ↦ 1 / (c * g)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with g hg
    exact mul_nonneg (by linarith) (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with g hg
    have hg0 : 0 < g := by linarith
    have hexp : c * g ^ 2 ≤ Real.exp (c * g ^ 2) := by
      linarith [Real.add_one_le_exp (c * g ^ 2)]
    rw [neg_mul, Real.exp_neg]
    calc g * (Real.exp (c * g ^ 2))⁻¹
        ≤ g * (c * g ^ 2)⁻¹ := by gcongr
      _ = 1 / (c * g) := by field_simp

/-- Polynomial-growth times Gaussian integrability on `ℝ`. -/
theorem integrable_poly_mul_exp_neg_sq {p : ℝ → ℝ} (hp : Continuous p) {C c : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c) (hbound : ∀ g : ℝ, |p g| ≤ C * (1 + g ^ 2)) :
    Integrable (fun g : ℝ ↦ p g * Real.exp (-c * g ^ 2)) := by
  let M : ℝ := max 1 (2 / c)
  have hM : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
  have hc2 : Continuous (fun g : ℝ ↦ p g * Real.exp (-c * g ^ 2)) :=
    hp.mul (Real.continuous_exp.comp ((continuous_pow 2).const_mul (-c)))
  refine ((integrable_exp_neg_mul_sq (half_pos hc)).const_mul (C * M)).mono'
    hc2.aestronglyMeasurable (Filter.Eventually.of_forall fun g ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp : 1 + (c / 2) * g ^ 2 ≤ Real.exp ((c / 2) * g ^ 2) := by
    linarith [Real.add_one_le_exp ((c / 2) * g ^ 2)]
  have h1g : 1 + g ^ 2 ≤ M * (1 + (c / 2) * g ^ 2) := by
    have h1 : 1 ≤ M := le_max_left _ _
    have h2 : 1 ≤ M * (c / 2) := by
      calc (1 : ℝ) = (2 / c) * (c / 2) := by field_simp
        _ ≤ M * (c / 2) := mul_le_mul_of_nonneg_right (le_max_right _ _) (half_pos hc).le
    nlinarith [sq_nonneg g]
  have hle : (1 + g ^ 2) * Real.exp (-c * g ^ 2) ≤ M * Real.exp (-(c / 2) * g ^ 2) := by
    calc (1 + g ^ 2) * Real.exp (-c * g ^ 2)
        ≤ (M * Real.exp ((c / 2) * g ^ 2)) * Real.exp (-c * g ^ 2) :=
          mul_le_mul_of_nonneg_right (h1g.trans (mul_le_mul_of_nonneg_left hexp hM))
            (Real.exp_pos _).le
      _ = M * Real.exp (-(c / 2) * g ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  calc |p g| * Real.exp (-c * g ^ 2)
      ≤ C * ((1 + g ^ 2) * Real.exp (-c * g ^ 2)) := by
        nlinarith [hbound g, Real.exp_pos (-c * g ^ 2)]
    _ ≤ C * (M * Real.exp (-(c / 2) * g ^ 2)) := mul_le_mul_of_nonneg_left hle hC
    _ = C * M * Real.exp (-(c / 2) * g ^ 2) := by ring

/-- Integrability of `p g * erf(g / √2)^k * exp(-c * g^2)` under quadratic growth on `p`. -/
theorem integrable_erf_pow_mul_exp (p : ℝ → ℝ) (hp : Continuous p) {C c : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c) (hbound : ∀ g : ℝ, |p g| ≤ C * (1 + g ^ 2)) (k : ℕ) :
    Integrable (fun g : ℝ ↦ p g * (TauCeti.Real.erf (g / √2)) ^ k * Real.exp (-c * g ^ 2)) := by
  have herf_c : Continuous (fun g : ℝ ↦ TauCeti.Real.erf (g / √2)) :=
    TauCeti.Real.continuous_erf.comp (continuous_id.div_const √2)
  refine integrable_poly_mul_exp_neg_sq (hp.mul (herf_c.pow k)) hC hc fun g ↦ ?_
  dsimp only [Pi.mul_apply, Pi.pow_apply]
  rw [abs_mul, abs_pow]
  have h1 : |TauCeti.Real.erf (g / √2)| ^ k ≤ 1 :=
    pow_le_one₀ (abs_nonneg _) (TauCeti.Real.abs_erf_lt_one (g / √2)).le
  calc |p g| * |TauCeti.Real.erf (g / √2)| ^ k
      ≤ |p g| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ ≤ C * (1 + g ^ 2) := by simpa using hbound g

/-- Half-line integrability of `g^2 * erf(g / √2)^k * exp(-g^2 / 2)`. -/
theorem integrableOn_Ioi_g_sq_erf_pow (k : ℕ) :
    IntegrableOn (fun g : ℝ ↦
      g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ k * Real.exp (-g ^ 2 / 2)) (Set.Ioi 0) :=
  (integrable_erf_pow_mul_exp (fun g ↦ g ^ 2) (continuous_pow 2) zero_le_one
    (by norm_num : (0 : ℝ) < 1 / 2)
    (fun g ↦ by rw [abs_of_nonneg (sq_nonneg g)]; linarith) k).integrableOn.congr_fun
    (fun _ _ ↦ by ring_nf) (by simp)

/-- Quadratic growth bound on `|phiThree g|`. -/
theorem abs_phiThree_le (g : ℝ) :
    |phiThree g| ≤ (1 + 2 / √(2 * Real.pi)) * (1 + g ^ 2) := by
  have herf : |TauCeti.Real.erf (|g| / √2)| ≤ 1 := (TauCeti.Real.abs_erf_lt_one _).le
  have hexp1 : Real.exp (-|g| ^ 2 / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg |g|])
  have habs : |g| ≤ 1 + g ^ 2 := by nlinarith [sq_nonneg (|g| - 1), sq_abs g]
  have hmid : |2 * Real.exp (-|g| ^ 2 / 2) * |g| / √(2 * Real.pi)| ≤
      (2 / √(2 * Real.pi)) * (1 + g ^ 2) := by
    rw [abs_div, abs_mul, abs_mul, abs_two, abs_of_pos (Real.exp_pos _), abs_abs,
      abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
    exact (div_le_div_of_nonneg_right (show 2 * Real.exp (-|g| ^ 2 / 2) * |g| ≤ 2 * (1 + g ^ 2) by
      nlinarith [abs_nonneg g]) (by positivity)).trans_eq (by ring)
  rw [phiThree_def]
  calc |TauCeti.Real.erf (|g| / √2) - 2 * Real.exp (-|g| ^ 2 / 2) * |g| / √(2 * Real.pi)|
      ≤ |TauCeti.Real.erf (|g| / √2)| + |2 * Real.exp (-|g| ^ 2 / 2) * |g| / √(2 * Real.pi)| :=
        abs_sub _ _
    _ ≤ 1 + (2 / √(2 * Real.pi)) * (1 + g ^ 2) := add_le_add herf hmid
    _ ≤ (1 + 2 / √(2 * Real.pi)) * (1 + g ^ 2) := by nlinarith [sq_nonneg g]

/-- Continuity of `phiThree`. -/
theorem continuous_phiThree : Continuous phiThree := by
  rw [show phiThree = fun g : ℝ ↦ TauCeti.Real.erf (|g| / √2) -
      2 * Real.exp (-|g| ^ 2 / 2) * |g| / √(2 * Real.pi) from funext phiThree_def]
  have h_erf : Continuous (fun g : ℝ ↦ TauCeti.Real.erf (|g| / √2)) :=
    TauCeti.Real.continuous_erf.comp (continuous_abs.div_const √2)
  have h_tail : Continuous (fun g : ℝ ↦ 2 * Real.exp (-|g| ^ 2 / 2) * |g| / √(2 * Real.pi)) := by
    fun_prop
  exact h_erf.sub h_tail

/-- Zeroth moment `erfMoment 0 = 1`. -/
theorem erfMoment_zero : erfMoment 0 = 1 := by
  rw [erfMoment]
  simp only [pow_zero, mul_one]
  have hf_deriv : ∀ g ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ -x * Real.exp (-x ^ 2 / 2))
        ((g ^ 2 - 1) * Real.exp (-g ^ 2 / 2)) g := fun g _ ↦ by
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2))
        (-g * Real.exp (-g ^ 2 / 2)) g := by
      have harg : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / 2) (-g) g :=
        (((hasDerivAt_pow 2 g).neg).div_const 2).congr_deriv (by ring)
      exact ((Real.hasDerivAt_exp _).comp g harg).congr_deriv (by ring)
    refine ((hasDerivAt_id g).neg.mul hexp).congr_deriv ?_
    simp only [Pi.neg_apply, id_eq]; ring
  have hint : IntegrableOn (fun g : ℝ ↦ (g ^ 2 - 1) * Real.exp (-g ^ 2 / 2)) (Set.Ioi 0) :=
    (integrable_poly_mul_exp_neg_sq (p := fun g : ℝ ↦ g ^ 2 - 1) (by fun_prop) zero_le_one
      (by norm_num : (0 : ℝ) < 1 / 2)
      fun g ↦ abs_le.mpr ⟨by nlinarith [sq_nonneg g], by nlinarith [sq_nonneg g]⟩).integrableOn
      |>.congr_fun (fun g _ ↦ by ring_nf) (by simp)
  have hlim : Tendsto (fun x : ℝ ↦ -x * Real.exp (-x ^ 2 / 2)) atTop (𝓝 0) := by
    simpa using (tendsto_mul_exp_neg_sq_zero (by norm_num : (0 : ℝ) < 1 / 2)).neg.congr
      fun x ↦ by ring_nf
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hf_deriv hint hlim
  simp only [neg_zero, zero_mul, sub_zero] at hftc
  have hi1 : IntegrableOn (fun g : ℝ ↦ g ^ 2 * Real.exp (-g ^ 2 / 2)) (Set.Ioi 0) :=
    (integrable_poly_mul_exp_neg_sq (continuous_pow 2) zero_le_one (by norm_num : (0 : ℝ) < 1 / 2)
      fun g ↦ by rw [abs_of_nonneg (sq_nonneg g)]; linarith).integrableOn.congr_fun
      (fun g _ ↦ by ring_nf) (by simp)
  have hi2 : IntegrableOn (fun g : ℝ ↦ Real.exp (-g ^ 2 / 2)) (Set.Ioi 0) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn.congr_fun
      (fun g _ ↦ by ring_nf) (by simp)
  have hsub : ∫ g in Set.Ioi (0 : ℝ), (g ^ 2 - 1) * Real.exp (-g ^ 2 / 2) =
      (∫ g in Set.Ioi (0 : ℝ), g ^ 2 * Real.exp (-g ^ 2 / 2)) -
        ∫ g in Set.Ioi (0 : ℝ), Real.exp (-g ^ 2 / 2) := by
    rw [← integral_sub hi1 hi2]
    refine setIntegral_congr_fun measurableSet_Ioi fun g _ ↦ by ring
  have hgaus : ∫ g in Set.Ioi (0 : ℝ), Real.exp (-g ^ 2 / 2) = √(2 * Real.pi) / 2 := by
    have h0 := integral_gaussian_Ioi (1 / 2 : ℝ)
    simp_rw [show ∀ x : ℝ, -(1 / 2 : ℝ) * x ^ 2 = -x ^ 2 / 2 from fun x ↦ by ring] at h0
    rw [h0, div_div_eq_mul_div, div_one, mul_comm Real.pi 2]
  have hsq : ∫ g in Set.Ioi (0 : ℝ), g ^ 2 * Real.exp (-g ^ 2 / 2) = √(2 * Real.pi) / 2 := by
    linarith
  rw [hsq]
  have hpi : (0 : ℝ) < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  field_simp

private lemma erfMoment_succ (k : ℕ) :
    erfMoment (k + 1) = 1 / ((k : ℝ) + 2) +
      (2 * ((k : ℝ) + 1) / Real.pi) * ∫ g in Set.Ioi (0 : ℝ),
        g * (TauCeti.Real.erf (g / √2)) ^ k * Real.exp (-g ^ 2) := by
  have hc_eq : (2 / √(2 * Real.pi)) = √(2 / Real.pi) := by
    rw [Real.sqrt_mul zero_le_two Real.pi, Real.sqrt_div zero_le_two Real.pi]
    have h2 : (√2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr zero_lt_two)
    have hpi : (√Real.pi : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
    field_simp
    rw [Real.sq_sqrt zero_le_two]
  have h_one : (2 / √(2 * Real.pi)) * ∫ g in Set.Ioi (0 : ℝ),
      (TauCeti.Real.erf (g / √2)) ^ (k + 1) * Real.exp (-g ^ 2 / 2) = 1 / ((k : ℝ) + 2) := by
    have hd : ∀ g ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun x : ℝ ↦ (TauCeti.Real.erf (x / √2)) ^ (k + 2) / ((k : ℝ) + 2))
          (√(2 / Real.pi) *
            ((TauCeti.Real.erf (g / √2)) ^ (k + 1) * Real.exp (-g ^ 2 / 2))) g :=
      fun g _ ↦ by
        have h1 := ((hasDerivAt_erf_div_sqrt_two g).pow (k + 2)).div_const ((k : ℝ) + 2)
        refine h1.congr_deriv ?_
        simp only [Nat.cast_add, Nat.cast_ofNat]
        rw [show k + 2 - 1 = k + 1 by omega]
        have hk : ((k : ℝ) + 2) ≠ 0 := by positivity
        field_simp
    have hint : IntegrableOn (fun g : ℝ ↦ √(2 / Real.pi) *
        ((TauCeti.Real.erf (g / √2)) ^ (k + 1) * Real.exp (-g ^ 2 / 2))) (Set.Ioi 0) := by
      have hi := (integrable_erf_pow_mul_exp (fun _ ↦ 1) continuous_const zero_le_one
        (by norm_num : (0 : ℝ) < 1 / 2) (fun g ↦ by simpa using sq_nonneg g) (k + 1)).const_mul
        √(2 / Real.pi)
      refine hi.integrableOn.congr_fun (fun g _ ↦ ?_) (by simp)
      simp only [one_mul, neg_mul]; ring_nf
    have hlim : Tendsto (fun x : ℝ ↦
        (TauCeti.Real.erf (x / √2)) ^ (k + 2) / ((k : ℝ) + 2))
        atTop (𝓝 (1 / ((k : ℝ) + 2))) := by
      simpa using (tendsto_erf_div_sqrt_two_atTop.pow (k + 2)).div_const ((k : ℝ) + 2)
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim
    simp only [zero_div, TauCeti.Real.erf_zero, ne_eq, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero,
      and_false, not_false_eq_true, zero_pow, sub_zero] at hftc
    rwa [integral_const_mul, ← hc_eq] at hftc
  have hd2 : ∀ g ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ -x * (TauCeti.Real.erf (x / √2)) ^ (k + 1) * Real.exp (-x ^ 2 / 2))
        ((g ^ 2 - 1) * (TauCeti.Real.erf (g / √2)) ^ (k + 1) * Real.exp (-g ^ 2 / 2) -
          ((k : ℝ) + 1) * √(2 / Real.pi) *
            (g * (TauCeti.Real.erf (g / √2)) ^ k * Real.exp (-g ^ 2))) g := fun g _ ↦ by
    have hp := (hasDerivAt_id g).neg.mul ((hasDerivAt_erf_div_sqrt_two g).pow (k + 1))
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2))
        (-g * Real.exp (-g ^ 2 / 2)) g := by
      have harg : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / 2) (-g) g :=
        (((hasDerivAt_pow 2 g).neg).div_const 2).congr_deriv (by ring)
      exact ((Real.hasDerivAt_exp _).comp g harg).congr_deriv (by ring)
    refine (hp.mul hexp).congr_deriv ?_
    simp only [Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, id_eq, Nat.cast_add, Nat.cast_one,
      Nat.add_sub_cancel]
    have hexp2 : Real.exp (-g ^ 2 / 2) ^ 2 = Real.exp (-g ^ 2) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    linear_combination -((k : ℝ) + 1) * √(2 / Real.pi) * g *
      TauCeti.Real.erf (g / √2) ^ k * hexp2
  have hi_g2 := integrableOn_Ioi_g_sq_erf_pow (k + 1)
  have hi_1 : IntegrableOn (fun g : ℝ ↦ (TauCeti.Real.erf (g / √2)) ^ (k + 1) *
      Real.exp (-g ^ 2 / 2)) (Set.Ioi 0) :=
    (integrable_erf_pow_mul_exp (fun _ ↦ 1) continuous_const zero_le_one
      (by norm_num : (0 : ℝ) < 1 / 2) (fun g ↦ by simpa using sq_nonneg g)
      (k + 1)).integrableOn.congr_fun (fun g _ ↦ by ring_nf) (by simp)
  have hi_g : IntegrableOn (fun g : ℝ ↦ g * (TauCeti.Real.erf (g / √2)) ^ k *
      Real.exp (-g ^ 2)) (Set.Ioi 0) :=
    (integrable_erf_pow_mul_exp (fun g ↦ g) continuous_id zero_le_one zero_lt_one
      (fun g ↦ by simpa using show |g| ≤ 1 + g ^ 2 by nlinarith [sq_nonneg (|g| - 1), sq_abs g])
      k).integrableOn.congr_fun (fun g _ ↦ by ring_nf) (by simp)
  have hint2 : IntegrableOn (fun g : ℝ ↦
      (g ^ 2 - 1) * (TauCeti.Real.erf (g / √2)) ^ (k + 1) * Real.exp (-g ^ 2 / 2) -
        ((k : ℝ) + 1) * √(2 / Real.pi) *
          (g * (TauCeti.Real.erf (g / √2)) ^ k * Real.exp (-g ^ 2))) (Set.Ioi 0) := by
    refine ((hi_g2.sub hi_1).sub (hi_g.const_mul (((k : ℝ) + 1) * √(2 / Real.pi)))).congr_fun
      (fun g _ ↦ by dsimp only [Pi.sub_apply]; ring) (by simp)
  have hlim2 : Tendsto (fun x : ℝ ↦
      -x * (TauCeti.Real.erf (x / √2)) ^ (k + 1) * Real.exp (-x ^ 2 / 2)) atTop (𝓝 0) := by
    have h1 := (tendsto_mul_exp_neg_sq_zero (by norm_num : (0 : ℝ) < 1 / 2)).neg
    have h2 : Tendsto (fun x : ℝ ↦ (TauCeti.Real.erf (x / √2)) ^ (k + 1)) atTop (𝓝 1) := by
      simpa using tendsto_erf_div_sqrt_two_atTop.pow (k + 1)
    simpa using (h1.mul h2).congr fun x ↦ by ring_nf
  have hftc2 := integral_Ioi_of_hasDerivAt_of_tendsto' hd2 hint2 hlim2
  simp only [neg_zero, zero_mul, sub_zero] at hftc2
  have hsplit : ∫ g in Set.Ioi (0 : ℝ),
      ((g ^ 2 - 1) * (TauCeti.Real.erf (g / √2)) ^ (k + 1) * Real.exp (-g ^ 2 / 2) -
        ((k : ℝ) + 1) * √(2 / Real.pi) *
          (g * (TauCeti.Real.erf (g / √2)) ^ k * Real.exp (-g ^ 2))) =
      (∫ g in Set.Ioi (0 : ℝ),
        g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ (k + 1) * Real.exp (-g ^ 2 / 2)) -
      (∫ g in Set.Ioi (0 : ℝ), (TauCeti.Real.erf (g / √2)) ^ (k + 1) * Real.exp (-g ^ 2 / 2)) -
      ((k : ℝ) + 1) * √(2 / Real.pi) *
        ∫ g in Set.Ioi (0 : ℝ), g * (TauCeti.Real.erf (g / √2)) ^ k * Real.exp (-g ^ 2) := by
    have h12 : IntegrableOn (fun g : ℝ ↦
        g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ (k + 1) * Real.exp (-g ^ 2 / 2) -
        (TauCeti.Real.erf (g / √2)) ^ (k + 1) * Real.exp (-g ^ 2 / 2)) (Set.Ioi 0) :=
      (hi_g2.sub hi_1).congr_fun (fun _ _ ↦ rfl) (by simp)
    rw [setIntegral_congr_fun measurableSet_Ioi (fun g _ ↦ show
        (g ^ 2 - 1) * (TauCeti.Real.erf (g / √2)) ^ (k + 1) * Real.exp (-g ^ 2 / 2) -
          ((k : ℝ) + 1) * √(2 / Real.pi) *
            (g * (TauCeti.Real.erf (g / √2)) ^ k * Real.exp (-g ^ 2)) =
        (g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ (k + 1) * Real.exp (-g ^ 2 / 2) -
          (TauCeti.Real.erf (g / √2)) ^ (k + 1) * Real.exp (-g ^ 2 / 2)) -
          ((k : ℝ) + 1) * √(2 / Real.pi) *
            (g * (TauCeti.Real.erf (g / √2)) ^ k * Real.exp (-g ^ 2)) by ring)]
    rw [integral_sub h12 (hi_g.const_mul _), integral_sub hi_g2 hi_1, integral_const_mul]
  rw [hsplit] at hftc2
  have heq : ∫ g in Set.Ioi (0 : ℝ),
      g ^ 2 * (TauCeti.Real.erf (g / √2)) ^ (k + 1) * Real.exp (-g ^ 2 / 2) =
      (∫ g in Set.Ioi (0 : ℝ), (TauCeti.Real.erf (g / √2)) ^ (k + 1) * Real.exp (-g ^ 2 / 2)) +
      ((k : ℝ) + 1) * √(2 / Real.pi) *
        ∫ g in Set.Ioi (0 : ℝ), g * (TauCeti.Real.erf (g / √2)) ^ k * Real.exp (-g ^ 2) := by
    linarith
  rw [erfMoment, heq, mul_add, h_one]
  have hconst : (2 / √(2 * Real.pi)) * (((k : ℝ) + 1) * √(2 / Real.pi)) =
      2 * ((k : ℝ) + 1) / Real.pi := by
    rw [hc_eq, ← mul_assoc, mul_comm (√(2 / Real.pi)) ((k : ℝ) + 1), mul_assoc,
      Real.mul_self_sqrt (by positivity)]; ring
  rw [← mul_assoc, hconst]

private lemma integral_Ioi_mul_erf_pow_exp_neg_sq (k : ℕ) :
    ∫ g in Set.Ioi (0 : ℝ), g * (TauCeti.Real.erf (g / √2)) ^ (k + 1) * Real.exp (-g ^ 2) =
      ((k : ℝ) + 1) / 2 * √(2 / Real.pi) *
        ∫ g in Set.Ioi (0 : ℝ), (TauCeti.Real.erf (g / √2)) ^ k * Real.exp (-(3 / 2) * g ^ 2) := by
  have hd : ∀ g ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ -(TauCeti.Real.erf (x / √2)) ^ (k + 1) * Real.exp (-x ^ 2) / 2)
        (g * (TauCeti.Real.erf (g / √2)) ^ (k + 1) * Real.exp (-g ^ 2) -
          ((k : ℝ) + 1) / 2 * √(2 / Real.pi) *
            ((TauCeti.Real.erf (g / √2)) ^ k * Real.exp (-(3 / 2) * g ^ 2))) g := fun g _ ↦ by
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2)) (-2 * g * Real.exp (-g ^ 2)) g := by
      have harg : HasDerivAt (fun x : ℝ ↦ -x ^ 2) (-2 * g) g :=
        ((hasDerivAt_pow 2 g).neg).congr_deriv (by ring)
      exact ((Real.hasDerivAt_exp _).comp g harg).congr_deriv (by ring)
    have h1 := ((hasDerivAt_erf_div_sqrt_two g).pow (k + 1)).neg.mul hexp |>.div_const 2
    refine h1.congr_deriv ?_
    simp only [Pi.neg_apply, Pi.pow_apply, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    have hexp2 : Real.exp (-g ^ 2 / 2) * Real.exp (-g ^ 2) = Real.exp (-(3 / 2) * g ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination -(((k : ℝ) + 1) / 2) * √(2 / Real.pi) *
      TauCeti.Real.erf (g / √2) ^ k * hexp2
  have hi1 : IntegrableOn (fun g : ℝ ↦
      g * (TauCeti.Real.erf (g / √2)) ^ (k + 1) * Real.exp (-g ^ 2)) (Set.Ioi 0) :=
    (integrable_erf_pow_mul_exp (fun g ↦ g) continuous_id zero_le_one zero_lt_one
      (fun g ↦ by simpa using show |g| ≤ 1 + g ^ 2 by nlinarith [sq_nonneg (|g| - 1), sq_abs g])
      (k + 1)).integrableOn.congr_fun (fun g _ ↦ by ring_nf) (by simp)
  have hi2 : IntegrableOn (fun g : ℝ ↦
      (TauCeti.Real.erf (g / √2)) ^ k * Real.exp (-(3 / 2) * g ^ 2)) (Set.Ioi 0) :=
    (integrable_erf_pow_mul_exp (fun _ ↦ 1) continuous_const zero_le_one
      (by norm_num : (0 : ℝ) < 3 / 2) (fun g ↦ by simpa using sq_nonneg g)
      k).integrableOn.congr_fun (fun g _ ↦ by ring_nf) (by simp)
  have hint : IntegrableOn (fun g : ℝ ↦
      g * (TauCeti.Real.erf (g / √2)) ^ (k + 1) * Real.exp (-g ^ 2) -
        ((k : ℝ) + 1) / 2 * √(2 / Real.pi) *
          ((TauCeti.Real.erf (g / √2)) ^ k * Real.exp (-(3 / 2) * g ^ 2))) (Set.Ioi 0) :=
    hi1.sub (hi2.const_mul _)
  have hlim : Tendsto (fun x : ℝ ↦
      -(TauCeti.Real.erf (x / √2)) ^ (k + 1) * Real.exp (-x ^ 2) / 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ -(TauCeti.Real.erf (x / √2)) ^ (k + 1)) atTop (𝓝 (-1)) := by
      simpa using (tendsto_erf_div_sqrt_two_atTop.pow (k + 1)).neg
    simpa using ((h1.mul (tendsto_exp_neg_sq_zero zero_lt_one)).div_const 2).congr
      fun x ↦ by simp only [neg_mul, one_mul]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim
  simp only [zero_div, TauCeti.Real.erf_zero, ne_eq, Nat.add_one_ne_zero, not_false_eq_true,
    zero_pow, neg_zero, zero_mul, sub_zero] at hftc
  rw [integral_sub hi1 (hi2.const_mul _), integral_const_mul] at hftc
  linarith

/-- First moment `erfMoment 1 = 1 / 2 + 1 / π`. -/
theorem erfMoment_one : erfMoment 1 = 1 / 2 + 1 / Real.pi := by
  rw [erfMoment_succ 0]
  simp only [Nat.cast_zero, zero_add, mul_one, pow_zero]
  have hd : ∀ g ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ -Real.exp (-x ^ 2) / 2) (g * Real.exp (-g ^ 2)) g := fun g _ ↦ by
    have harg : HasDerivAt (fun x : ℝ ↦ -x ^ 2) (-2 * g) g :=
      ((hasDerivAt_pow 2 g).neg).congr_deriv (by ring)
    exact (((Real.hasDerivAt_exp _).comp g harg).neg.div_const 2).congr_deriv (by ring)
  have hint : IntegrableOn (fun g : ℝ ↦ g * Real.exp (-g ^ 2)) (Set.Ioi 0) :=
    (integrable_mul_exp_neg_mul_sq zero_lt_one).integrableOn.congr_fun
      (fun g _ ↦ by ring_nf) (by simp)
  have hlim : Tendsto (fun x : ℝ ↦ -Real.exp (-x ^ 2) / 2) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_sq_zero zero_lt_one).neg.div_const 2
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, Real.exp_zero,
    zero_sub] at hftc
  rw [hftc]; ring

/-- Second moment `erfMoment 2 = 1 / 3 + 2 / (π * √3)`. -/
theorem erfMoment_two : erfMoment 2 = 1 / 3 + 2 / (Real.pi * √3) := by
  rw [erfMoment_succ 1, integral_Ioi_mul_erf_pow_exp_neg_sq 0]
  simp only [Nat.cast_zero, zero_add, Nat.cast_one, pow_zero, one_mul]
  have hgaus := integral_gaussian_Ioi (3 / 2 : ℝ)
  rw [hgaus, show Real.pi / (3 / 2 : ℝ) = 2 * Real.pi / 3 by ring]
  rw [Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2 * Real.pi) 3,
    Real.sqrt_mul zero_le_two Real.pi, Real.sqrt_div zero_le_two Real.pi]
  have h2 : (√2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr zero_lt_two)
  have h3 : (√3 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hpi0 : (√Real.pi : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  field_simp
  rw [Real.sq_sqrt zero_le_two]
  ring

private lemma erf_div_sqrt_two_eq_integral (g : ℝ) :
    TauCeti.Real.erf (g / √2) =
      (2 / √Real.pi) * ∫ t in (0 : ℝ)..(1 / √2), g * Real.exp (-t ^ 2 * g ^ 2) := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / √2),
      HasDerivAt (fun s : ℝ ↦ TauCeti.Real.erf (s * g))
        ((2 / √Real.pi) * (g * Real.exp (-t ^ 2 * g ^ 2))) t := fun t _ ↦ by
    have harg : HasDerivAt (fun s : ℝ ↦ s * g) g t := by simpa using (hasDerivAt_id t).mul_const g
    refine ((TauCeti.Real.hasDerivAt_erf (t * g)).comp t harg).congr_deriv ?_
    ring_nf
  have hcont : Continuous (fun t : ℝ ↦ (2 / √Real.pi) * (g * Real.exp (-t ^ 2 * g ^ 2))) := by
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)
  simp only [zero_mul, TauCeti.Real.erf_zero, sub_zero] at hftc
  rw [show (1 / √2 : ℝ) * g = g / √2 by ring] at hftc
  rw [← hftc, intervalIntegral.integral_const_mul]

private lemma erf_div_sqrt_two_sq_eq_integral (g : ℝ) :
    (TauCeti.Real.erf (g / √2)) ^ 2 =
      (4 / √Real.pi) * ∫ t in (0 : ℝ)..(1 / √2),
        g * TauCeti.Real.erf (t * g) * Real.exp (-t ^ 2 * g ^ 2) := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / √2),
      HasDerivAt (fun s : ℝ ↦ (TauCeti.Real.erf (s * g)) ^ 2)
        ((4 / √Real.pi) * (g * TauCeti.Real.erf (t * g) * Real.exp (-t ^ 2 * g ^ 2))) t :=
    fun t _ ↦ by
      have harg : HasDerivAt (fun s : ℝ ↦ s * g) g t := by simpa using (hasDerivAt_id t).mul_const g
      refine (((TauCeti.Real.hasDerivAt_erf (t * g)).comp t harg).pow 2).congr_deriv ?_
      dsimp only [Function.comp_apply]
      ring_nf
  have hcont : Continuous (fun t : ℝ ↦
      (4 / √Real.pi) * (g * TauCeti.Real.erf (t * g) * Real.exp (-t ^ 2 * g ^ 2))) := by
    have h1 : Continuous (fun t : ℝ ↦ TauCeti.Real.erf (t * g)) :=
      TauCeti.Real.continuous_erf.comp (continuous_id.mul continuous_const)
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)
  simp only [zero_mul, TauCeti.Real.erf_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero] at hftc
  rw [show (1 / √2 : ℝ) * g = g / √2 by ring] at hftc
  rw [← hftc, intervalIntegral.integral_const_mul]

private lemma integral_Ioi_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    ∫ g in Set.Ioi (0 : ℝ), g * Real.exp (-a * g ^ 2) = 1 / (2 * a) := by
  have hd : ∀ g ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ -Real.exp (-a * x ^ 2) / (2 * a))
        (g * Real.exp (-a * g ^ 2)) g := fun g _ ↦ by
    have harg : HasDerivAt (fun x : ℝ ↦ -a * x ^ 2) (-2 * a * g) g :=
      ((hasDerivAt_pow 2 g).const_mul (-a)).congr_deriv (by ring)
    refine (((Real.hasDerivAt_exp _).comp g harg).neg.div_const (2 * a)).congr_deriv ?_
    have ha0 : a ≠ 0 := ha.ne'
    field_simp
  have hint : IntegrableOn (fun g : ℝ ↦ g * Real.exp (-a * g ^ 2)) (Set.Ioi 0) :=
    (integrable_mul_exp_neg_mul_sq ha).integrableOn
  have hlim : Tendsto (fun x : ℝ ↦ -Real.exp (-a * x ^ 2) / (2 * a)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_sq_zero ha).neg.div_const (2 * a)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Real.exp_zero, zero_sub, neg_div, neg_neg, one_div] at hftc
  simpa [one_div] using hftc

private lemma integral_Ioi_mul_erf_mul_exp_neg_mul_sq {a t : ℝ} (ha : 0 < a) (_ht : 0 ≤ t) :
    ∫ g in Set.Ioi (0 : ℝ), g * TauCeti.Real.erf (t * g) * Real.exp (-a * g ^ 2) =
      t / (2 * a * √(a + t ^ 2)) := by
  have hd : ∀ g ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ -TauCeti.Real.erf (t * x) * Real.exp (-a * x ^ 2) / (2 * a))
        (g * TauCeti.Real.erf (t * g) * Real.exp (-a * g ^ 2) -
          (t / (a * √Real.pi)) * Real.exp (-(a + t ^ 2) * g ^ 2)) g := fun g _ ↦ by
    have herf : HasDerivAt (fun x : ℝ ↦ TauCeti.Real.erf (t * x))
        (2 * t / √Real.pi * Real.exp (-t ^ 2 * g ^ 2)) g := by
      have harg : HasDerivAt (fun x : ℝ ↦ t * x) t g := by simpa using (hasDerivAt_id g).const_mul t
      refine ((TauCeti.Real.hasDerivAt_erf (t * g)).comp g harg).congr_deriv ?_
      rw [show -(t * g) ^ 2 = -t ^ 2 * g ^ 2 by ring]; ring
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-a * x ^ 2))
        (-2 * a * g * Real.exp (-a * g ^ 2)) g := by
      have harg : HasDerivAt (fun x : ℝ ↦ -a * x ^ 2) (-2 * a * g) g :=
        ((hasDerivAt_pow 2 g).const_mul (-a)).congr_deriv (by ring)
      exact ((Real.hasDerivAt_exp _).comp g harg).congr_deriv (by ring)
    refine (((herf.neg).mul hexp).div_const (2 * a)).congr_deriv ?_
    simp only [Pi.neg_apply]
    have ha0 : a ≠ 0 := ha.ne'
    have hprod : -(2 * t / √Real.pi * Real.exp (-t ^ 2 * g ^ 2)) * Real.exp (-a * g ^ 2) =
        -(2 * t / √Real.pi) * Real.exp (-(a + t ^ 2) * g ^ 2) := by
      rw [← neg_mul, mul_assoc, ← Real.exp_add,
        show -t ^ 2 * g ^ 2 + -a * g ^ 2 = -(a + t ^ 2) * g ^ 2 by ring]
    calc (-(2 * t / √Real.pi * Real.exp (-t ^ 2 * g ^ 2)) * Real.exp (-a * g ^ 2) +
          -TauCeti.Real.erf (t * g) * (-2 * a * g * Real.exp (-a * g ^ 2))) / (2 * a)
        = (-(2 * t / √Real.pi) * Real.exp (-(a + t ^ 2) * g ^ 2) +
          -TauCeti.Real.erf (t * g) * (-2 * a * g * Real.exp (-a * g ^ 2))) / (2 * a) := by
          rw [hprod]
      _ = g * TauCeti.Real.erf (t * g) * Real.exp (-a * g ^ 2) -
          t / (a * √Real.pi) * Real.exp (-(a + t ^ 2) * g ^ 2) := by
          field_simp; ring
  have hi1 : IntegrableOn (fun g : ℝ ↦
      g * TauCeti.Real.erf (t * g) * Real.exp (-a * g ^ 2)) (Set.Ioi 0) := by
    have herf_c : Continuous (fun g : ℝ ↦ TauCeti.Real.erf (t * g)) :=
      TauCeti.Real.continuous_erf.comp (continuous_const.mul continuous_id)
    refine (integrable_poly_mul_exp_neg_sq (continuous_id.mul herf_c) zero_le_one ha
      fun g ↦ ?_).integrableOn
    dsimp only [Pi.mul_apply, id_eq]
    rw [abs_mul]
    have h1 : |TauCeti.Real.erf (t * g)| ≤ 1 := (TauCeti.Real.abs_erf_lt_one _).le
    calc |g| * |TauCeti.Real.erf (t * g)| ≤ |g| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ 1 * (1 + g ^ 2) := by
          simpa using show |g| ≤ 1 + g ^ 2 by nlinarith [sq_nonneg (|g| - 1), sq_abs g]
  have hat : 0 < a + t ^ 2 := by positivity
  have hi2 : IntegrableOn (fun g : ℝ ↦ Real.exp (-(a + t ^ 2) * g ^ 2)) (Set.Ioi 0) :=
    (integrable_exp_neg_mul_sq hat).integrableOn
  have hlim : Tendsto (fun x : ℝ ↦
      -TauCeti.Real.erf (t * x) * Real.exp (-a * x ^ 2) / (2 * a)) atTop (𝓝 0) := by
    have hbd : ∀ x : ℝ, |-TauCeti.Real.erf (t * x) * Real.exp (-a * x ^ 2) / (2 * a)| ≤
        (1 / (2 * a)) * Real.exp (-a * x ^ 2) := fun x ↦ by
      rw [abs_div, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _),
        abs_of_pos (by positivity : 0 < 2 * a)]
      have h1 : |TauCeti.Real.erf (t * x)| ≤ 1 := (TauCeti.Real.abs_erf_lt_one _).le
      calc |TauCeti.Real.erf (t * x)| * Real.exp (-a * x ^ 2) / (2 * a)
          ≤ 1 * Real.exp (-a * x ^ 2) / (2 * a) := by gcongr
        _ = 1 / (2 * a) * Real.exp (-a * x ^ 2) := by ring
    exact squeeze_zero_norm (fun x ↦ hbd x)
      (by simpa using (tendsto_exp_neg_sq_zero ha).const_mul (1 / (2 * a)))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hd (hi1.sub (hi2.const_mul _)) hlim
  simp only [mul_zero, TauCeti.Real.erf_zero, neg_zero, zero_mul, zero_div, sub_zero] at hftc
  rw [integral_sub hi1 (hi2.const_mul _), integral_const_mul,
    integral_gaussian_Ioi (a + t ^ 2)] at hftc
  have hmain : ∫ g in Set.Ioi (0 : ℝ), g * TauCeti.Real.erf (t * g) * Real.exp (-a * g ^ 2) =
      (t / (a * √Real.pi)) * (√(Real.pi / (a + t ^ 2)) / 2) := by linarith
  rw [hmain, Real.sqrt_div Real.pi_pos.le]
  have ha0 : a ≠ 0 := ha.ne'
  have hpi0 : (√Real.pi : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  have hat0 : (√(a + t ^ 2) : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hat)
  field_simp

/-- Third moment `erfMoment 3 = 1 / 4 + 2 / (π * √3)`. -/
theorem erfMoment_three : erfMoment 3 = 1 / 4 + 2 / (Real.pi * √3) := by
  rw [erfMoment_succ 2, integral_Ioi_mul_erf_pow_exp_neg_sq 1]
  simp only [Nat.cast_one, one_add_one_eq_two, div_self (two_ne_zero : (2 : ℝ) ≠ 0), one_mul,
    pow_one]
  have h_eq : ∫ g in Set.Ioi (0 : ℝ), TauCeti.Real.erf (g / √2) * Real.exp (-(3 / 2) * g ^ 2) =
      (2 / √Real.pi) * ∫ t in (0 : ℝ)..(1 / √2),
        ∫ g in Set.Ioi (0 : ℝ), g * Real.exp (-(3 / 2 + t ^ 2) * g ^ 2) := by
    have hpt : ∫ g in Set.Ioi (0 : ℝ), TauCeti.Real.erf (g / √2) * Real.exp (-(3 / 2) * g ^ 2) =
        (2 / √Real.pi) * ∫ g in Set.Ioi (0 : ℝ),
          ∫ t in (0 : ℝ)..(1 / √2), g * Real.exp (-(3 / 2 + t ^ 2) * g ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun g _ ↦ ?_
      calc TauCeti.Real.erf (g / √2) * Real.exp (-(3 / 2) * g ^ 2)
          = ((2 / √Real.pi) * ∫ t in (0 : ℝ)..(1 / √2), g * Real.exp (-t ^ 2 * g ^ 2)) *
              Real.exp (-(3 / 2) * g ^ 2) := by rw [erf_div_sqrt_two_eq_integral]
        _ = (2 / √Real.pi) * ∫ t in (0 : ℝ)..(1 / √2),
              (g * Real.exp (-t ^ 2 * g ^ 2)) * Real.exp (-(3 / 2) * g ^ 2) := by
            rw [mul_assoc, intervalIntegral.integral_mul_const]
        _ = (2 / √Real.pi) * ∫ t in (0 : ℝ)..(1 / √2),
              g * Real.exp (-(3 / 2 + t ^ 2) * g ^ 2) := by
            congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have h_int : Integrable (Function.uncurry fun t g : ℝ ↦
        g * Real.exp (-(3 / 2 + t ^ 2) * g ^ 2))
        ((volume.restrict (Set.uIoc (0 : ℝ) (1 / √2))).prod
          (volume.restrict (Set.Ioi (0 : ℝ)))) := by
      have hm1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Set.uIoc (0 : ℝ) (1 / √2))) :=
        integrableOn_const (by simp)
      have hm2 : Integrable (fun g : ℝ ↦ g * Real.exp (-(3 / 2) * g ^ 2))
          (volume.restrict (Set.Ioi (0 : ℝ))) :=
        (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 3 / 2)).integrableOn
      refine (hm1.mul_prod hm2).mono' (by fun_prop) ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae
        (ae_restrict_mem measurableSet_Ioi)] with p hp
      have hg0 : 0 < p.2 := hp
      dsimp only [Function.uncurry]
      rw [Real.norm_of_nonneg (mul_nonneg hg0.le (Real.exp_pos _).le), one_mul]
      gcongr
      nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    rw [hpt, intervalIntegral_integral_swap h_int]
  have h_in : ∀ t : ℝ, ∫ g in Set.Ioi (0 : ℝ), g * Real.exp (-(3 / 2 + t ^ 2) * g ^ 2) =
      1 / (2 * (3 / 2 + t ^ 2)) := fun t ↦
    integral_Ioi_mul_exp_neg_mul_sq (by positivity : 0 < 3 / 2 + t ^ 2)
  rw [h_eq]
  simp_rw [h_in]
  have h_out : ∫ t in (0 : ℝ)..(1 / √2), 1 / (2 * (3 / 2 + t ^ 2)) =
      (1 / 2) * (√(2 / 3) * (Real.pi / 6)) := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / √2),
        HasDerivAt (fun s : ℝ ↦ (1 / 2) * (√(2 / 3) * Real.arctan (√(2 / 3) * s)))
          (1 / (2 * (3 / 2 + t ^ 2))) t := fun t _ ↦ by
      have harg : HasDerivAt (fun s : ℝ ↦ √(2 / 3) * s) √(2 / 3) t := by
        simpa using (hasDerivAt_id t).const_mul √(2 / 3)
      refine ((((Real.hasDerivAt_arctan _).comp t harg).const_mul √(2 / 3)).const_mul
        (1 / 2)).congr_deriv ?_
      have hsq : √(2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
      have hden : 1 + (√(2 / 3) * t) ^ 2 ≠ 0 := by positivity
      calc (1 / 2 : ℝ) * (√(2 / 3) * (1 / (1 + (√(2 / 3) * t) ^ 2) * √(2 / 3)))
          = (1 / 2) * (√(2 / 3) ^ 2 / (1 + √(2 / 3) ^ 2 * t ^ 2)) := by ring
        _ = (1 / 2) * ((2 / 3) / (1 + (2 / 3) * t ^ 2)) := by rw [hsq]
        _ = 1 / (2 * (3 / 2 + t ^ 2)) := by
            have hne : (1 : ℝ) + 2 / 3 * t ^ 2 ≠ 0 := by positivity
            have hne2 : (3 / 2 : ℝ) + t ^ 2 ≠ 0 := by positivity
            field_simp
    have hcont : Continuous (fun t : ℝ ↦ 1 / (2 * (3 / 2 + t ^ 2))) :=
      continuous_const.div (continuous_const.mul (continuous_const.add (continuous_pow 2)))
        fun t ↦ by positivity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
    simp only [mul_zero, Real.arctan_zero, sub_zero]
    have hprod : √(2 / 3) * (1 / √2) = (√3)⁻¹ := by
      rw [Real.sqrt_div zero_le_two 3]
      have h2 : (√2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr zero_lt_two)
      field_simp
    rw [hprod, Real.arctan_inv_sqrt_three]
  rw [h_out]
  have h2 : (√2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr zero_lt_two)
  have h3 : (√3 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hpi : (√Real.pi : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  rw [Real.sqrt_div zero_le_two 3, Real.sqrt_div zero_le_two Real.pi]
  field_simp
  rw [Real.sq_sqrt zero_le_two, Real.sq_sqrt Real.pi_pos.le]
  ring

private lemma arctan_sqrt_five_thirds_sub_pi_div_four :
    Real.arctan √(5 / 3) - Real.pi / 4 = Real.arctan (4 - √15) := by
  have hmul : √(5 / 3) * (-1 : ℝ) < 1 := by
    have : 0 ≤ √(5 / 3) := Real.sqrt_nonneg _
    linarith
  rw [← Real.arctan_one, sub_eq_add_neg, ← Real.arctan_neg, Real.arctan_add hmul]
  congr 1
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have h15 : √(5 / 3) = √15 / 3 := by
    rw [Real.sqrt_div (by norm_num), show (15 : ℝ) = 5 * 3 by norm_num,
      Real.sqrt_mul (by norm_num)]
    have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    field_simp; linarith
  rw [h15]
  have hsq15 : √15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have h15pos : (0 : ℝ) ≤ √15 := Real.sqrt_nonneg _
  have hden1 : (1 : ℝ) - √15 / 3 * (-1) ≠ 0 := by linarith
  have hden2 : (3 : ℝ) - -√15 ≠ 0 := by linarith
  field_simp
  nlinarith

/-- Fourth moment `erfMoment 4 = 1 / 5 + 48 / (π^2 * √3) * arctan (4 - √15)`. -/
theorem erfMoment_four :
    erfMoment 4 = 1 / 5 + 48 / (Real.pi ^ 2 * √3) * Real.arctan (4 - √15) := by
  rw [erfMoment_succ 3, integral_Ioi_mul_erf_pow_exp_neg_sq 2]
  simp only [Nat.cast_ofNat]
  have h_eq : ∫ g in Set.Ioi (0 : ℝ),
        (TauCeti.Real.erf (g / √2)) ^ 2 * Real.exp (-(3 / 2) * g ^ 2) =
      (4 / √Real.pi) * ∫ t in (0 : ℝ)..(1 / √2),
        ∫ g in Set.Ioi (0 : ℝ),
          g * TauCeti.Real.erf (t * g) * Real.exp (-(3 / 2 + t ^ 2) * g ^ 2) := by
    have hpt : ∫ g in Set.Ioi (0 : ℝ),
        (TauCeti.Real.erf (g / √2)) ^ 2 * Real.exp (-(3 / 2) * g ^ 2) =
        (4 / √Real.pi) * ∫ g in Set.Ioi (0 : ℝ),
          ∫ t in (0 : ℝ)..(1 / √2),
            g * TauCeti.Real.erf (t * g) * Real.exp (-(3 / 2 + t ^ 2) * g ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun g _ ↦ ?_
      rw [erf_div_sqrt_two_sq_eq_integral g, mul_assoc, ← intervalIntegral.integral_mul_const]
      congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have harg : Real.exp (-t ^ 2 * g ^ 2) * Real.exp (-(3 / 2) * g ^ 2) =
          Real.exp (-(3 / 2 + t ^ 2) * g ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination (g * TauCeti.Real.erf (t * g)) * harg
    have h_int : Integrable (Function.uncurry fun t g : ℝ ↦
        g * TauCeti.Real.erf (t * g) * Real.exp (-(3 / 2 + t ^ 2) * g ^ 2))
        ((volume.restrict (Set.uIoc (0 : ℝ) (1 / √2))).prod
          (volume.restrict (Set.Ioi (0 : ℝ)))) := by
      have hm1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Set.uIoc (0 : ℝ) (1 / √2))) :=
        integrableOn_const (by simp)
      have hm2 : Integrable (fun g : ℝ ↦ g * Real.exp (-(3 / 2) * g ^ 2))
          (volume.restrict (Set.Ioi (0 : ℝ))) :=
        (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 3 / 2)).integrableOn
      have hcont : Continuous (Function.uncurry fun t g : ℝ ↦
          g * TauCeti.Real.erf (t * g) * Real.exp (-(3 / 2 + t ^ 2) * g ^ 2)) := by
        have h1 : Continuous (fun p : ℝ × ℝ ↦ TauCeti.Real.erf (p.1 * p.2)) :=
          TauCeti.Real.continuous_erf.comp (continuous_fst.mul continuous_snd)
        exact ((continuous_snd.mul h1).mul
          (Real.continuous_exp.comp (((continuous_const.add (continuous_fst.pow 2)).neg).mul
            (continuous_snd.pow 2))))
      refine (hm1.mul_prod hm2).mono' hcont.aestronglyMeasurable ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae
        (ae_restrict_mem measurableSet_Ioi)] with p hp
      have hg0 : 0 < p.2 := hp
      dsimp only [Function.uncurry]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hg0.le,
        abs_of_pos (Real.exp_pos _), one_mul]
      have herf1 : |TauCeti.Real.erf (p.1 * p.2)| ≤ 1 := (TauCeti.Real.abs_erf_lt_one _).le
      have hexp1 : Real.exp (-(3 / 2 + p.1 ^ 2) * p.2 ^ 2) ≤ Real.exp (-(3 / 2) * p.2 ^ 2) := by
        gcongr; nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      calc p.2 * |TauCeti.Real.erf (p.1 * p.2)| * Real.exp (-(3 / 2 + p.1 ^ 2) * p.2 ^ 2)
          ≤ p.2 * 1 * Real.exp (-(3 / 2) * p.2 ^ 2) := by gcongr
        _ = p.2 * Real.exp (-(3 / 2) * p.2 ^ 2) := by ring
    rw [hpt, intervalIntegral_integral_swap h_int]
  have h_in : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / √2),
      ∫ g in Set.Ioi (0 : ℝ), g * TauCeti.Real.erf (t * g) * Real.exp (-(3 / 2 + t ^ 2) * g ^ 2) =
        t / (2 * (3 / 2 + t ^ 2) * √(3 / 2 + 2 * t ^ 2)) := fun t ht ↦ by
    have ht0 : 0 ≤ t := by
      rcases Set.mem_uIcc.mp ht with h | h
      · exact h.1
      · linarith [show (0 : ℝ) ≤ 1 / √2 by positivity]
    simpa [show 3 / 2 + t ^ 2 + t ^ 2 = 3 / 2 + 2 * t ^ 2 by ring] using
      integral_Ioi_mul_erf_mul_exp_neg_mul_sq (by positivity : 0 < 3 / 2 + t ^ 2) ht0
  have h_out : ∫ t in (0 : ℝ)..(1 / √2),
      ∫ g in Set.Ioi (0 : ℝ), g * TauCeti.Real.erf (t * g) * Real.exp (-(3 / 2 + t ^ 2) * g ^ 2) =
      (1 / 2) * (√(2 / 3) * (Real.arctan √(5 / 3) - Real.pi / 4)) := by
    rw [intervalIntegral.integral_congr h_in]
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / √2),
        HasDerivAt (fun s : ℝ ↦ (1 / 2) * (√(2 / 3) *
            Real.arctan (√(2 / 3) * √(3 / 2 + 2 * s ^ 2))))
          (t / (2 * (3 / 2 + t ^ 2) * √(3 / 2 + 2 * t ^ 2))) t := fun t _ ↦ by
      have hpos : 0 < 3 / 2 + 2 * t ^ 2 := by positivity
      have hw : HasDerivAt (fun s : ℝ ↦ √(3 / 2 + 2 * s ^ 2))
          (2 * t / √(3 / 2 + 2 * t ^ 2)) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ 3 / 2 + 2 * s ^ 2) (4 * t) t :=
          (((hasDerivAt_pow 2 t).const_mul 2).const_add (3 / 2)).congr_deriv (by ring)
        refine (h1.sqrt hpos.ne').congr_deriv ?_
        ring
      have hat : HasDerivAt (fun s : ℝ ↦ √(2 / 3) * √(3 / 2 + 2 * s ^ 2))
          (√(2 / 3) * (2 * t / √(3 / 2 + 2 * t ^ 2))) t := hw.const_mul _
      refine ((((Real.hasDerivAt_arctan _).comp t hat).const_mul √(2 / 3)).const_mul
        (1 / 2)).congr_deriv ?_
      have hsq23 : √(2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
      have hsqw : √(3 / 2 + 2 * t ^ 2) ^ 2 = 3 / 2 + 2 * t ^ 2 := Real.sq_sqrt hpos.le
      have hw0 : √(3 / 2 + 2 * t ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
      have hden1 : 1 + (√(2 / 3) * √(3 / 2 + 2 * t ^ 2)) ^ 2 ≠ 0 := by positivity
      have hden2 : 3 / 2 + t ^ 2 ≠ 0 := by positivity
      calc (1 / 2 : ℝ) * (√(2 / 3) * (1 / (1 + (√(2 / 3) * √(3 / 2 + 2 * t ^ 2)) ^ 2) *
            (√(2 / 3) * (2 * t / √(3 / 2 + 2 * t ^ 2)))))
          = t * √(2 / 3) ^ 2 / ((1 + √(2 / 3) ^ 2 * √(3 / 2 + 2 * t ^ 2) ^ 2) *
              √(3 / 2 + 2 * t ^ 2)) := by field_simp
        _ = t * (2 / 3) / ((1 + (2 / 3) * (3 / 2 + 2 * t ^ 2)) *
              √(3 / 2 + 2 * t ^ 2)) := by rw [hsq23, hsqw]
        _ = t / (2 * (3 / 2 + t ^ 2) * √(3 / 2 + 2 * t ^ 2)) := by
            have hlin : (1 : ℝ) + (2 / 3) * (3 / 2 + 2 * t ^ 2) = 4 / 3 * (3 / 2 + t ^ 2) := by
              ring
            rw [hlin]
            field_simp; ring
    have hcont : Continuous (fun t : ℝ ↦ t / (2 * (3 / 2 + t ^ 2) * √(3 / 2 + 2 * t ^ 2))) :=
      continuous_id.div ((continuous_const.mul (continuous_const.add (continuous_pow 2))).mul
        ((continuous_const.add ((continuous_pow 2).const_mul 2)).sqrt))
        fun t ↦ by positivity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
    have ha1 : √(2 / 3) * √(3 / 2 + 2 * (1 / √2) ^ 2) = √(5 / 3) := by
      rw [div_pow, one_pow, Real.sq_sqrt zero_le_two,
        show (3 / 2 : ℝ) + 2 * (1 / 2) = 5 / 2 by norm_num,
        ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 / 3),
        show (2 / 3 : ℝ) * (5 / 2) = 5 / 3 by norm_num]
    have ha0 : √(2 / 3) * √(3 / 2 + 2 * (0 : ℝ) ^ 2) = 1 := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 / 3)]
      norm_num
    rw [ha1, ha0, Real.arctan_one]
    ring
  rw [h_eq, h_out, arctan_sqrt_five_thirds_sub_pi_div_four]
  have h2 : (√2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr zero_lt_two)
  have h3 : (√3 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hpi : (√Real.pi : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  rw [Real.sqrt_div zero_le_two 3, Real.sqrt_div zero_le_two Real.pi]
  field_simp
  rw [Real.sq_sqrt zero_le_two, Real.sq_sqrt Real.pi_pos.le]
  ring

/-- Integration-by-parts reduction for `phiThree g * Q (erf (g / √2))` on `Ioi 0`. -/
theorem integral_phiThree_mul_eq (Q R : ℝ → ℝ) (hQ : Continuous Q) (hR : Continuous R)
    (hRQ : ∀ p : ℝ, HasDerivAt R (Q p) p) (hR1 : R 1 = 0)
    (hQb : ∃ C ≥ 0, ∀ p : ℝ, |p| ≤ 1 → |Q p| ≤ C)
    (hRb : ∃ C ≥ 0, ∀ p : ℝ, |p| ≤ 1 → |R p| ≤ C) :
    (2 / √(2 * Real.pi)) * ∫ g in Set.Ioi (0 : ℝ),
        phiThree g * Q (TauCeti.Real.erf (g / √2)) * Real.exp (-g ^ 2 / 2) =
      -(2 / √(2 * Real.pi)) * ∫ g in Set.Ioi (0 : ℝ),
        g ^ 2 * R (TauCeti.Real.erf (g / √2)) * Real.exp (-g ^ 2 / 2) := by
  let phiThreePos : ℝ → ℝ := fun g ↦
    TauCeti.Real.erf (g / √2) - 2 * Real.exp (-g ^ 2 / 2) * g / √(2 * Real.pi)
  have hpt : ∀ g ∈ Set.Ioi (0 : ℝ),
      phiThree g * Q (TauCeti.Real.erf (g / √2)) * Real.exp (-g ^ 2 / 2) =
        phiThreePos g * Q (TauCeti.Real.erf (g / √2)) * Real.exp (-g ^ 2 / 2) := fun g hg ↦ by
    rw [phiThree_def, abs_of_pos hg]
  have hphi_d : ∀ g : ℝ,
      HasDerivAt phiThreePos (√(2 / Real.pi) * g ^ 2 * Real.exp (-g ^ 2 / 2)) g := fun g ↦ by
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2)) (-g * Real.exp (-g ^ 2 / 2)) g := by
      have harg : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / 2) (-g) g :=
        (((hasDerivAt_pow 2 g).neg).div_const 2).congr_deriv (by ring)
      exact ((Real.hasDerivAt_exp _).comp g harg).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ ↦ 2 * Real.exp (-x ^ 2 / 2) * x / √(2 * Real.pi))
        (√(2 / Real.pi) * (1 - g ^ 2) * Real.exp (-g ^ 2 / 2)) g := by
      refine (((hexp.const_mul 2).mul (hasDerivAt_id g)).div_const √(2 * Real.pi)).congr_deriv ?_
      simp only [id_eq]
      rw [Real.sqrt_mul zero_le_two Real.pi, Real.sqrt_div zero_le_two Real.pi]
      have h20 : (√2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr zero_lt_two)
      have hpi0 : (√Real.pi : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
      field_simp; rw [Real.sq_sqrt zero_le_two]; ring
    exact ((hasDerivAt_erf_div_sqrt_two g).sub h2).congr_deriv (by ring)
  have hd : ∀ g ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ phiThreePos x * R (TauCeti.Real.erf (x / √2)))
        (√(2 / Real.pi) * (g ^ 2 * R (TauCeti.Real.erf (g / √2)) * Real.exp (-g ^ 2 / 2) +
          phiThreePos g * Q (TauCeti.Real.erf (g / √2)) * Real.exp (-g ^ 2 / 2))) g :=
    fun g _ ↦ by
      have hRc : HasDerivAt (fun x : ℝ ↦ R (TauCeti.Real.erf (x / √2)))
          (Q (TauCeti.Real.erf (g / √2)) * (√(2 / Real.pi) * Real.exp (-g ^ 2 / 2))) g :=
        (hRQ _).comp g (hasDerivAt_erf_div_sqrt_two g)
      exact ((hphi_d g).mul hRc).congr_deriv (by ring)
  rcases hQb with ⟨CQ, hCQ0, hCQ⟩
  rcases hRb with ⟨CR, hCR0, hCR⟩
  have herf_c : Continuous (fun g : ℝ ↦ TauCeti.Real.erf (g / √2)) :=
    TauCeti.Real.continuous_erf.comp (continuous_id.div_const √2)
  have hiR : IntegrableOn (fun g : ℝ ↦
      g ^ 2 * R (TauCeti.Real.erf (g / √2)) * Real.exp (-g ^ 2 / 2)) (Set.Ioi 0) :=
    (integrable_poly_mul_exp_neg_sq (p := fun g : ℝ ↦ g ^ 2 * R (TauCeti.Real.erf (g / √2)))
      ((continuous_pow 2).mul (hR.comp herf_c)) hCR0 (by norm_num : (0 : ℝ) < 1 / 2) fun g ↦ by
        rw [abs_mul, abs_of_nonneg (sq_nonneg g)]
        have hRbd := hCR _ (TauCeti.Real.abs_erf_lt_one (g / √2)).le
        calc g ^ 2 * |R (TauCeti.Real.erf (g / √2))|
            ≤ g ^ 2 * CR := mul_le_mul_of_nonneg_left hRbd (sq_nonneg g)
          _ ≤ CR * (1 + g ^ 2) := by nlinarith).integrableOn.congr_fun
      (fun g _ ↦ by ring_nf) (by simp)
  have hiQ : IntegrableOn (fun g : ℝ ↦
      phiThreePos g * Q (TauCeti.Real.erf (g / √2)) * Real.exp (-g ^ 2 / 2)) (Set.Ioi 0) := by
    have hphi_c : Continuous phiThreePos := by
      have : Continuous (fun g : ℝ ↦ Real.exp (-g ^ 2 / 2)) := by fun_prop
      exact herf_c.sub (((this.const_mul 2).mul continuous_id).div_const _)
    have hbd : ∀ g : ℝ, |phiThreePos g * Q (TauCeti.Real.erf (g / √2))| ≤
        ((1 + 2 / √(2 * Real.pi)) * CQ) * (1 + g ^ 2) := fun g ↦ by
      rw [abs_mul]
      have h1 : |TauCeti.Real.erf (g / √2)| ≤ 1 := (TauCeti.Real.abs_erf_lt_one _).le
      have hexp1 : Real.exp (-g ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg g])
      have habs : |g| ≤ 1 + g ^ 2 := by nlinarith [sq_nonneg (|g| - 1), sq_abs g]
      have hmid : |2 * Real.exp (-g ^ 2 / 2) * g / √(2 * Real.pi)| ≤
          (2 / √(2 * Real.pi)) * (1 + g ^ 2) := by
        rw [abs_div, abs_mul, abs_mul, abs_two, abs_of_pos (Real.exp_pos _),
          abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
        have hle : 2 * Real.exp (-g ^ 2 / 2) * |g| ≤ 2 * (1 + g ^ 2) := by
          nlinarith [abs_nonneg g]
        exact (div_le_div_of_nonneg_right hle (by positivity)).trans_eq (by ring)
      have hphi_bd : |phiThreePos g| ≤ (1 + 2 / √(2 * Real.pi)) * (1 + g ^ 2) := by
        calc |phiThreePos g|
            ≤ |TauCeti.Real.erf (g / √2)| + |2 * Real.exp (-g ^ 2 / 2) * g / √(2 * Real.pi)| :=
              abs_sub _ _
          _ ≤ 1 + (2 / √(2 * Real.pi)) * (1 + g ^ 2) := add_le_add h1 hmid
          _ ≤ (1 + 2 / √(2 * Real.pi)) * (1 + g ^ 2) := by nlinarith [sq_nonneg g]
      calc |phiThreePos g| * |Q (TauCeti.Real.erf (g / √2))|
          ≤ ((1 + 2 / √(2 * Real.pi)) * (1 + g ^ 2)) * CQ :=
            mul_le_mul hphi_bd (hCQ _ h1) (abs_nonneg _) (by positivity)
        _ = ((1 + 2 / √(2 * Real.pi)) * CQ) * (1 + g ^ 2) := by ring
    exact (integrable_poly_mul_exp_neg_sq (p := fun g : ℝ ↦
        phiThreePos g * Q (TauCeti.Real.erf (g / √2))) (hphi_c.mul (hQ.comp herf_c))
      (by positivity) (by norm_num : (0 : ℝ) < 1 / 2) hbd).integrableOn.congr_fun
      (fun g _ ↦ by ring_nf) (by simp)
  have hlim : Tendsto (fun x : ℝ ↦ phiThreePos x * R (TauCeti.Real.erf (x / √2))) atTop (𝓝 0) := by
    have hphi_lim : Tendsto phiThreePos atTop (𝓝 1) := by
      have hlim0 := (tendsto_mul_exp_neg_sq_zero (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
        (2 / √(2 * Real.pi))
      have htail : Tendsto (fun x : ℝ ↦ 2 * Real.exp (-x ^ 2 / 2) * x / √(2 * Real.pi))
          atTop (𝓝 0) := by
        have hlim1 : Tendsto (fun x : ℝ ↦ 2 * Real.exp (-x ^ 2 / 2) * x / √(2 * Real.pi))
            atTop (𝓝 (2 / √(2 * Real.pi) * 0)) := hlim0.congr fun x ↦ by
          rw [show (2 / √(2 * Real.pi)) * (x * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) =
            2 * Real.exp (-x ^ 2 / 2) * x / √(2 * Real.pi) by
              rw [show -(1 / 2 : ℝ) * x ^ 2 = -x ^ 2 / 2 by ring]; ring]
        simpa only [mul_zero] using hlim1
      dsimp only [phiThreePos]
      simpa using tendsto_erf_div_sqrt_two_atTop.sub htail
    have hR_lim : Tendsto (fun x : ℝ ↦ R (TauCeti.Real.erf (x / √2))) atTop (𝓝 0) :=
      hR1 ▸ hR.continuousAt.tendsto.comp tendsto_erf_div_sqrt_two_atTop
    simpa using hphi_lim.mul hR_lim
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hd ((hiR.add hiQ).const_mul _) hlim
  simp only [phiThreePos, zero_div, TauCeti.Real.erf_zero, mul_zero,
    sub_self, zero_mul] at hftc
  rw [integral_const_mul, integral_add hiR hiQ] at hftc
  have hpos : √(2 / Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hsum_zero : (∫ g in Set.Ioi (0 : ℝ),
        g ^ 2 * R (TauCeti.Real.erf (g / √2)) * Real.exp (-g ^ 2 / 2)) +
      (∫ g in Set.Ioi (0 : ℝ),
        phiThreePos g * Q (TauCeti.Real.erf (g / √2)) * Real.exp (-g ^ 2 / 2)) = 0 :=
    (mul_eq_zero.mp hftc).resolve_left hpos
  have hneg_eq : ∫ g in Set.Ioi (0 : ℝ),
      phiThreePos g * Q (TauCeti.Real.erf (g / √2)) * Real.exp (-g ^ 2 / 2) =
      -∫ g in Set.Ioi (0 : ℝ),
        g ^ 2 * R (TauCeti.Real.erf (g / √2)) * Real.exp (-g ^ 2 / 2) := by
    linarith
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, hneg_eq]
  ring

/-- Two-sided fifth-order Taylor bracket for `Real.arctan u` when `0 ≤ u`. -/
theorem arctan_taylor_bounds {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 3 / 3 ≤ Real.arctan u ∧ Real.arctan u ≤ u - u ^ 3 / 3 + u ^ 5 / 5 := by
  have hd_lo : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ Real.arctan x - (x - x ^ 3 / 3))
      (1 / (1 + t ^ 2) - (1 - t ^ 2)) t := fun t ↦ by
    have hd1 : HasDerivAt (fun x : ℝ ↦ x - x ^ 3 / 3) (1 - t ^ 2) t :=
      ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 3)).congr_deriv (by ring)
    exact (Real.hasDerivAt_arctan t).sub hd1
  have h_lo_mono : Monotone (fun t : ℝ ↦ Real.arctan t - (t - t ^ 3 / 3)) := by
    refine monotone_of_hasDerivAt_nonneg hd_lo fun t ↦ ?_
    rw [show 1 / (1 + t ^ 2) - (1 - t ^ 2) = t ^ 4 / (1 + t ^ 2) by
      have h : 1 + t ^ 2 ≠ 0 := by positivity
      field_simp; ring]
    positivity
  have hd_hi : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ (x - x ^ 3 / 3 + x ^ 5 / 5) - Real.arctan x)
      ((1 - t ^ 2 + t ^ 4) - 1 / (1 + t ^ 2)) t := fun t ↦ by
    have hd1 : HasDerivAt (fun x : ℝ ↦ x - x ^ 3 / 3 + x ^ 5 / 5) (1 - t ^ 2 + t ^ 4) t :=
      ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 3)).add
        ((hasDerivAt_pow 5 t).div_const 5))).congr_deriv (by ring)
    exact hd1.sub (Real.hasDerivAt_arctan t)
  have h_hi_mono : Monotone (fun t : ℝ ↦ (t - t ^ 3 / 3 + t ^ 5 / 5) - Real.arctan t) := by
    refine monotone_of_hasDerivAt_nonneg hd_hi fun t ↦ ?_
    rw [show (1 - t ^ 2 + t ^ 4) - 1 / (1 + t ^ 2) = t ^ 6 / (1 + t ^ 2) by
      have h : 1 + t ^ 2 ≠ 0 := by positivity
      field_simp; ring]
    positivity
  have h0_lo := h_lo_mono hu
  have h0_hi := h_hi_mono hu
  simp only [Real.arctan_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_self] at h0_lo h0_hi
  exact ⟨by linarith, by linarith⟩

/-- Rational bracket `1.73205 < √3 < 1.73206`. -/
theorem sqrt_three_bounds : (1.73205 : ℝ) < √3 ∧ √3 < 1.73206 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

/-- Rational bracket `3.87298 < √15 < 3.87299`. -/
theorem sqrt_fifteen_bounds : (3.87298 : ℝ) < √15 ∧ √15 < 3.87299 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

end Papers.arxiv_2312_08244
