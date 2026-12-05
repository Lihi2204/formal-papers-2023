module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Yu. Panov, "On solutions of an
   ill-posed Stefan problem", arXiv:2308.07055, https://arxiv.org/abs/2308.07055. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import PaperLib.Analysis.SpecialFunctions.Mehler
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Self-Similar Gaussian Kernel and Ratio Identities

This module defines the normalized Gaussian cumulative kernel
`F(ξ) = (1 / (2√π)) ∫_{-∞}^ξ exp (-s^2 / 4) ds = (1 + erf (ξ / 2)) / 2`, establishes its
smoothness, derivative formulas `F'(ξ) = exp (-ξ^2 / 4) / (2√π)` and `F''(ξ) = -(ξ / 2) F'(ξ)`,
reflection symmetry, asymptotic tail behavior, and proves the Cauchy mean-value identities for
the logarithmic tail slopes on finite and semi-infinite intervals.

## Main declarations

* `Papers.arxiv_2308_07055.stefanCDF`: normalized Gaussian kernel `F`.
* `Papers.arxiv_2308_07055.stefanCDF_def`, `stefanCDF_eq_one_sub_erfc_div_two`,
  `stefanCDF_neg`, `stefanCDF_zero`, `stefanCDF_pos`, `stefanCDF_lt_one`,
  `stefanCDF_strictMono`, `contDiff_stefanCDF`, `hasDerivAt_stefanCDF`,
  `deriv_stefanCDF_pos`, `deriv_stefanCDF_lt_one`, `hasDerivAt_deriv_stefanCDF`:
  basic identities, derivatives, regularity, and monotonicity.
* `Papers.arxiv_2308_07055.tendsto_stefanCDF_atTop`,
  `Papers.arxiv_2308_07055.tendsto_stefanCDF_atBot`,
  `Papers.arxiv_2308_07055.tendsto_one_sub_stefanCDF_ratio_atTop`,
  `Papers.arxiv_2308_07055.tendsto_stefanCDF_ratio_atBot`,
  `Papers.arxiv_2308_07055.tendsto_neg_log_one_sub_stefanCDF_sub_atTop`,
  `Papers.arxiv_2308_07055.tendsto_neg_log_stefanCDF_sub_atBot`:
  asymptotic tail estimates.
* `Papers.arxiv_2308_07055.exists_ratio_stefanCDF_left_eq`,
  `Papers.arxiv_2308_07055.exists_ratio_stefanCDF_right_eq`,
  `Papers.arxiv_2308_07055.exists_ratio_stefanCDF_left_top_eq`,
  `Papers.arxiv_2308_07055.exists_ratio_stefanCDF_right_bot_eq`:
  Cauchy mean-value identities for finite and infinite endpoints.

## Source correspondence (`main.tex`, `arXiv:2308.07055`)

* Section 1 (p. 2): `stefanCDF` (`F(\xi)`) and its ODE / integral representation.
* Section 2: `tendsto_one_sub_stefanCDF_ratio_atTop`,
  `tendsto_stefanCDF_ratio_atBot`, `tendsto_neg_log_one_sub_stefanCDF_sub_atTop`,
  `tendsto_neg_log_stefanCDF_sub_atBot`.
* Section 3, `Lemma 2`:
  `exists_ratio_stefanCDF_left_eq`, `exists_ratio_stefanCDF_right_eq`.
* Section 3, `Remark 1`:
  `exists_ratio_stefanCDF_left_top_eq`, `exists_ratio_stefanCDF_right_bot_eq`.

## Formalization Notes

None (the minor typo `F''(x) = -\xi F'(\xi)/2` in the proof of Lemma 1 on line 100 is an obvious
typographical slip in the variable name).
-/

public section

noncomputable section

namespace Papers.arxiv_2308_07055

open Filter MeasureTheory Set
open scoped ContDiff Topology

/-- Normalized Gaussian cumulative distribution kernel
$F(\xi) = \frac{1}{2\sqrt{\pi}} \int_{-\infty}^\xi e^{-s^2 / 4}\,ds$. -/
def stefanCDF (ξ : ℝ) : ℝ := (1 + TauCeti.Real.erf (ξ / 2)) / 2

/-- Unfolding formula for `stefanCDF`. -/
theorem stefanCDF_def (ξ : ℝ) : stefanCDF ξ = (1 + TauCeti.Real.erf (ξ / 2)) / 2 := by
  rw [stefanCDF]

/-- Representation of `stefanCDF` in terms of `TauCeti.Real.erfc`:
`F(ξ) = 1 - erfc (ξ / 2) / 2`. -/
theorem stefanCDF_eq_one_sub_erfc_div_two (ξ : ℝ) :
    stefanCDF ξ = 1 - TauCeti.Real.erfc (ξ / 2) / 2 := by
  rw [stefanCDF_def, TauCeti.Real.erfc_def]; ring

/-- Representation of `stefanCDF (-ξ)` in terms of `TauCeti.Real.erfc`:
`F(-ξ) = erfc (ξ / 2) / 2`. -/
theorem stefanCDF_neg_eq_erfc_div_two (ξ : ℝ) :
    stefanCDF (-ξ) = TauCeti.Real.erfc (ξ / 2) / 2 := by
  rw [stefanCDF_def, neg_div, TauCeti.Real.erf_neg, TauCeti.Real.erfc_def]; ring

/-- Symmetry relation `F(-ξ) = 1 - F(ξ)`. -/
@[simp, grind =]
theorem stefanCDF_neg (ξ : ℝ) : stefanCDF (-ξ) = 1 - stefanCDF ξ := by
  rw [stefanCDF_neg_eq_erfc_div_two, stefanCDF_eq_one_sub_erfc_div_two]; ring

/-- Value of `stefanCDF` at the origin: `F(0) = 1 / 2`. -/
@[simp, grind =]
theorem stefanCDF_zero : stefanCDF 0 = 1 / 2 := by
  simp [stefanCDF_def]

/-- Strict positivity `0 < F(ξ)` for every `ξ : ℝ`. -/
theorem stefanCDF_pos (ξ : ℝ) : 0 < stefanCDF ξ := by
  rw [stefanCDF_def]
  linarith [TauCeti.Real.neg_one_lt_erf (ξ / 2)]

/-- Strict upper bound `F(ξ) < 1` for every `ξ : ℝ`. -/
theorem stefanCDF_lt_one (ξ : ℝ) : stefanCDF ξ < 1 := by
  rw [stefanCDF_def]
  linarith [TauCeti.Real.erf_lt_one (ξ / 2)]

/-- Strict monotonicity of `stefanCDF` on `ℝ`. -/
theorem stefanCDF_strictMono : StrictMono stefanCDF := fun x y hxy ↦ by
  rw [stefanCDF_def, stefanCDF_def]
  have hlt : TauCeti.Real.erf (x / 2) < TauCeti.Real.erf (y / 2) :=
    TauCeti.Real.strictMono_erf (by linarith)
  linarith

/-- Explicit derivative formula `F'(ξ) = exp (-ξ^2 / 4) / (2 * √π)`. -/
theorem hasDerivAt_stefanCDF (ξ : ℝ) :
    HasDerivAt stefanCDF (Real.exp (-ξ ^ 2 / 4) / (2 * Real.sqrt Real.pi)) ξ := by
  rw [funext stefanCDF_def]
  have hhalf : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) ξ := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id ξ).mul_const ((2 : ℝ)⁻¹)
  have h1 := ((TauCeti.Real.hasDerivAt_erf (ξ / 2)).comp ξ hhalf).const_add 1 |>.div_const 2
  refine h1.congr_deriv ?_
  have hexp : -(ξ / 2) ^ 2 = -ξ ^ 2 / 4 := by ring
  rw [hexp]; ring

/-- Strictly differentiable version of `hasDerivAt_stefanCDF`. -/
theorem hasStrictDerivAt_stefanCDF (ξ : ℝ) :
    HasStrictDerivAt stefanCDF (Real.exp (-ξ ^ 2 / 4) / (2 * Real.sqrt Real.pi)) ξ := by
  rw [funext stefanCDF_def]
  have hhalf : HasStrictDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) ξ := by
    simpa [div_eq_mul_inv] using (hasStrictDerivAt_id ξ).mul_const ((2 : ℝ)⁻¹)
  have h1 :=
    ((TauCeti.Real.hasStrictDerivAt_erf (ξ / 2)).comp ξ hhalf).const_add 1 |>.div_const 2
  refine h1.congr_deriv ?_
  have hexp : -(ξ / 2) ^ 2 = -ξ ^ 2 / 4 := by ring
  rw [hexp]; ring

/-- Pointwise derivative `deriv stefanCDF ξ`. -/
@[simp]
theorem deriv_stefanCDF (ξ : ℝ) :
    deriv stefanCDF ξ = Real.exp (-ξ ^ 2 / 4) / (2 * Real.sqrt Real.pi) :=
  (hasDerivAt_stefanCDF ξ).deriv

/-- Differentiability of `stefanCDF`. -/
theorem differentiable_stefanCDF : Differentiable ℝ stefanCDF :=
  fun ξ ↦ (hasDerivAt_stefanCDF ξ).differentiableAt

/-- Infinite smoothness (`ContDiff ℝ n`) of `stefanCDF` on `ℝ` for every `n : ℕ∞`. -/
@[fun_prop]
theorem contDiff_stefanCDF {n : ℕ∞} : ContDiff ℝ n stefanCDF := by
  have hinf : ContDiff ℝ (⊤ : ℕ∞) stefanCDF := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨differentiable_stefanCDF, ?_⟩
    rw [funext deriv_stefanCDF]
    fun_prop
  exact hinf.of_le (WithTop.coe_le_coe.mpr le_top)

/-- Continuity of `stefanCDF`. -/
@[fun_prop]
theorem continuous_stefanCDF : Continuous stefanCDF :=
  differentiable_stefanCDF.continuous

/-- Strict positivity of `deriv stefanCDF ξ` on `ℝ`. -/
theorem deriv_stefanCDF_pos (ξ : ℝ) : 0 < deriv stefanCDF ξ := by
  rw [deriv_stefanCDF]
  positivity

/-- Uniform upper bound `deriv stefanCDF ξ < 1` on `ℝ` (hence `1`-Lipschitz). -/
theorem deriv_stefanCDF_lt_one (ξ : ℝ) : deriv stefanCDF ξ < 1 := by
  rw [deriv_stefanCDF]
  have hexp : Real.exp (-ξ ^ 2 / 4) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ξ])
  have hpi : 1 < 2 * Real.sqrt Real.pi := by
    have h1 : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    have hsqrt : (1 : ℝ) < Real.sqrt Real.pi := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one h1
    linarith
  exact (div_le_div_of_nonneg_right hexp (by positivity)).trans_lt
    ((div_lt_one (by positivity)).mpr hpi)

/-- Lipschitz-`1` increment bound `F x - F y ≤ x - y` for `y ≤ x`. -/
theorem stefanCDF_sub_le {x y : ℝ} (hyx : y ≤ x) :
    stefanCDF x - stefanCDF y ≤ x - y := by
  have hmv := Convex.image_sub_le_mul_sub_of_deriv_le convex_univ
    continuous_stefanCDF.continuousOn differentiable_stefanCDF.differentiableOn
    (fun z _ ↦ (deriv_stefanCDF_lt_one z).le) y (Set.mem_univ y) x (Set.mem_univ x) hyx
  simpa using hmv

/-- Second derivative identity `F''(ξ) = -(ξ / 2) * F'(ξ)`. -/
theorem hasDerivAt_deriv_stefanCDF (ξ : ℝ) :
    HasDerivAt (deriv stefanCDF) (-(ξ / 2) * deriv stefanCDF ξ) ξ := by
  rw [deriv_stefanCDF, funext deriv_stefanCDF]
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 / 4))
      ((-(2 * ξ) / 4) * Real.exp (-ξ ^ 2 / 4)) ξ :=
    (((hasDerivAt_pow 2 ξ).fun_neg.div_const 4).exp).congr_deriv (by ring)
  refine (hexp.div_const (2 * Real.sqrt Real.pi)).congr_deriv ?_
  ring

/-- Pointwise second derivative formula `deriv (deriv stefanCDF) ξ = -(ξ / 2) * deriv stefanCDF ξ`.
-/
@[simp]
theorem deriv_deriv_stefanCDF (ξ : ℝ) :
    deriv (deriv stefanCDF) ξ = -(ξ / 2) * deriv stefanCDF ξ :=
  (hasDerivAt_deriv_stefanCDF ξ).deriv

/-- Improper integral identity `∫ s in Set.Ioi ξ, exp (-s^2 / 4) = 2 * √π * (1 - F ξ)`. -/
theorem integral_Ioi_exp_neg_sq_div_four (ξ : ℝ) :
    ∫ s in Set.Ioi ξ, Real.exp (-s ^ 2 / 4) = 2 * Real.sqrt Real.pi * (1 - stefanCDF ξ) := by
  let G : ℝ → ℝ := fun s ↦ 2 * Real.sqrt Real.pi * stefanCDF s
  have hG_deriv : ∀ s ∈ Set.Ici ξ, HasDerivAt G (Real.exp (-s ^ 2 / 4)) s := fun s _ ↦ by
    refine ((hasDerivAt_stefanCDF s).const_mul (2 * Real.sqrt Real.pi)).congr_deriv ?_
    have hpi : 2 * Real.sqrt Real.pi ≠ 0 := by positivity
    field_simp [hpi]
  have hint : IntegrableOn (fun s : ℝ ↦ Real.exp (-s ^ 2 / 4)) (Set.Ioi ξ) := by
    have h : Integrable (fun s : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * s ^ 2)) :=
      integrable_exp_neg_mul_sq (by norm_num)
    exact (h.congr (Eventually.of_forall fun s ↦ by ring_nf)).integrableOn
  have htop : Tendsto G atTop (𝓝 (2 * Real.sqrt Real.pi)) := by
    have ht : Tendsto stefanCDF atTop (𝓝 1) := by
      have h : Tendsto (fun t : ℝ ↦ (1 + TauCeti.Real.erf (t / 2)) / 2) atTop
          (𝓝 ((1 + 1) / 2)) :=
        (tendsto_const_nhds.add
          (TauCeti.Real.tendsto_erf_atTop.comp
            (tendsto_id.atTop_div_const two_pos))).div_const 2
      norm_num at h
      exact h.congr fun t ↦ (stefanCDF_def t).symm
    simpa [G] using ht.const_mul (2 * Real.sqrt Real.pi)
  have heq := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hG_deriv hint htop
  rw [heq]; dsimp [G]; ring

/-- Interval integral representation `F b - F a = (2 * √π)⁻¹ * ∫ s in a..b, exp (-s^2 / 4)`. -/
theorem stefanCDF_sub_eq_intervalIntegral (a b : ℝ) :
    stefanCDF b - stefanCDF a =
      (2 * Real.sqrt Real.pi)⁻¹ * ∫ s in a..b, Real.exp (-s ^ 2 / 4) := by
  have hint : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-s ^ 2 / 4)) volume a b :=
    (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-s ^ 2 / 4)).intervalIntegrable a b
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s ↦ 2 * Real.sqrt Real.pi * stefanCDF s)
    (fun s _ ↦ ((hasDerivAt_stefanCDF s).const_mul (2 * Real.sqrt Real.pi)).congr_deriv (by
      have hpi : 2 * Real.sqrt Real.pi ≠ 0 := by positivity
      field_simp [hpi]))
    hint
  rw [hftc]
  have hpi : 2 * Real.sqrt Real.pi ≠ 0 := by positivity
  field_simp [hpi]

/-- Lower bound `F b - F a ≥ (b - a) * F'(a)` for `a ≤ b ≤ 0`. -/
theorem mul_deriv_stefanCDF_le_sub {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 0) :
    (b - a) * deriv stefanCDF a ≤ stefanCDF b - stefanCDF a := by
  have h1 := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc a b)
    continuous_stefanCDF.continuousOn differentiable_stefanCDF.differentiableOn
    (C := deriv stefanCDF a) (fun x hx ↦ ?_) a (Set.left_mem_Icc.mpr hab)
    b (Set.right_mem_Icc.mpr hab) hab
  · simpa [mul_comm] using h1
  · have hx' := interior_subset hx
    rw [deriv_stefanCDF, deriv_stefanCDF]
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
    have hxa : a ^ 2 ≥ x ^ 2 := by nlinarith [hx'.1, hx'.2, hb]
    linarith

/-- Lower bound `F b - F a ≥ (b - a) * F'(b)` for `0 ≤ a ≤ b`. -/
theorem mul_deriv_stefanCDF_right_le_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (b - a) * deriv stefanCDF b ≤ stefanCDF b - stefanCDF a := by
  have h1 := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc a b)
    continuous_stefanCDF.continuousOn differentiable_stefanCDF.differentiableOn
    (C := deriv stefanCDF b) (fun x hx ↦ ?_) a (Set.left_mem_Icc.mpr hab)
    b (Set.right_mem_Icc.mpr hab) hab
  · simpa [mul_comm] using h1
  · have hx' := interior_subset hx
    rw [deriv_stefanCDF, deriv_stefanCDF]
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
    have hbx : b ^ 2 ≥ x ^ 2 := by nlinarith [hx'.1, hx'.2, ha]
    linarith

/-- Limit `F(ξ) → 1` as `ξ → +∞`. -/
theorem tendsto_stefanCDF_atTop : Tendsto stefanCDF atTop (𝓝 1) := by
  have h : Tendsto (fun t : ℝ ↦ (1 + TauCeti.Real.erf (t / 2)) / 2) atTop (𝓝 ((1 + 1) / 2)) :=
    (tendsto_const_nhds.add
      (TauCeti.Real.tendsto_erf_atTop.comp (tendsto_id.atTop_div_const two_pos))).div_const 2
  norm_num at h
  exact h.congr fun t ↦ (stefanCDF_def t).symm

/-- Limit `F(ξ) → 0` as `ξ → -∞`. -/
theorem tendsto_stefanCDF_atBot : Tendsto stefanCDF atBot (𝓝 0) := by
  have h : Tendsto (fun t : ℝ ↦ 1 - stefanCDF (-t)) atBot (𝓝 (1 - 1)) :=
    tendsto_const_nhds.sub (tendsto_stefanCDF_atTop.comp tendsto_neg_atBot_atTop)
  rw [sub_self] at h
  exact h.congr fun t ↦ by simp

/-- Asymptotic tail ratio `(1 - F ξ) / (2 * F'(ξ) / ξ) → 1` as `ξ → +∞`. -/
theorem tendsto_one_sub_stefanCDF_ratio_atTop :
    Tendsto (fun ξ : ℝ ↦ (1 - stefanCDF ξ) / (2 * deriv stefanCDF ξ / ξ)) atTop (𝓝 1) := by
  have hexpr : ∀ᶠ ξ : ℝ in atTop,
      (1 - stefanCDF ξ) / (2 * deriv stefanCDF ξ / ξ) =
        TauCeti.Real.erfc (ξ / 2) /
          (Real.exp (-(ξ / 2) ^ 2) / (Real.sqrt Real.pi * (ξ / 2))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ξ hξ
    rw [stefanCDF_eq_one_sub_erfc_div_two, deriv_stefanCDF]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hrexp : Real.exp (-(ξ / 2) ^ 2) = Real.exp (-ξ ^ 2 / 4) := by congr 1; ring
    rw [hrexp, sub_sub_cancel]
    field_simp [hpi, hξ.ne', (Real.exp_pos (-ξ ^ 2 / 4)).ne']
  have hlower_x : ∀ᶠ x : ℝ in atTop,
      2 * x / (x + Real.sqrt (x ^ 2 + 2)) ≤
        TauCeti.Real.erfc x / (Real.exp (-x ^ 2) / (Real.sqrt Real.pi * x)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hkom := TauCeti.Real.le_erfc_komatsu hx.le
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hden : 0 < x + Real.sqrt (x ^ 2 + 2) := by positivity
    have hfac : 0 < Real.exp (-x ^ 2) / (Real.sqrt Real.pi * x) := by positivity
    rw [le_div_iff₀ hfac]
    refine le_trans (le_of_eq ?_) hkom
    field_simp [hpi.ne', hden.ne', hx.ne']
  have hupper_x : ∀ᶠ x : ℝ in atTop,
      TauCeti.Real.erfc x / (Real.exp (-x ^ 2) / (Real.sqrt Real.pi * x)) ≤
        2 * x / (x + Real.sqrt (x ^ 2 + 4 / Real.pi)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hkom := TauCeti.Real.erfc_le_komatsu hx.le
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hden : 0 < x + Real.sqrt (x ^ 2 + 4 / Real.pi) := by positivity
    have hfac : 0 < Real.exp (-x ^ 2) / (Real.sqrt Real.pi * x) := by positivity
    rw [div_le_iff₀ hfac]
    refine le_trans hkom (le_of_eq ?_)
    field_simp [hpi.ne', hden.ne', hx.ne']
  have hlim_rad (c : ℝ) (hc : 0 ≤ c) :
      Tendsto (fun x : ℝ ↦ 2 * x / (x + Real.sqrt (x ^ 2 + c))) atTop (𝓝 1) := by
    have hsq : Tendsto (fun x : ℝ ↦ Real.sqrt (1 + c / x ^ 2)) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun x : ℝ ↦ 1 + c / x ^ 2) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num)))
      rw [add_zero] at hdiv
      have h : Tendsto (fun x : ℝ ↦ Real.sqrt (1 + c / x ^ 2)) atTop (𝓝 (Real.sqrt 1)) :=
        (Real.continuous_sqrt.tendsto 1).comp hdiv
      rwa [Real.sqrt_one] at h
    have hden : Tendsto (fun x : ℝ ↦ 2 / (1 + Real.sqrt (1 + c / x ^ 2))) atTop (𝓝 (2 / (1 + 1))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add hsq) (by norm_num)
    norm_num at hden
    refine hden.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hs : Real.sqrt (x ^ 2 + c) = x * Real.sqrt (1 + c / x ^ 2) := by
      calc Real.sqrt (x ^ 2 + c)
          = Real.sqrt (x ^ 2 * (1 + c / x ^ 2)) := by
              congr 1; field_simp [hx.ne']
        _ = Real.sqrt (x ^ 2) * Real.sqrt (1 + c / x ^ 2) :=
              Real.sqrt_mul (sq_nonneg x) _
        _ = x * Real.sqrt (1 + c / x ^ 2) := by
              rw [Real.sqrt_sq hx.le]
    rw [hs]
    have hpos_r : 0 < 1 + Real.sqrt (1 + c / x ^ 2) := by positivity
    have hpos_x : x + x * Real.sqrt (1 + c / x ^ 2) ≠ 0 := by positivity
    field_simp [hx.ne', hpos_r.ne', hpos_x]
  have hsqueeze_x :
      Tendsto (fun x : ℝ ↦ TauCeti.Real.erfc x / (Real.exp (-x ^ 2) / (Real.sqrt Real.pi * x)))
        atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim_rad 2 (by positivity))
      (hlim_rad (4 / Real.pi) (by positivity)) hlower_x hupper_x
  have hcomp := hsqueeze_x.comp (tendsto_id.atTop_div_const two_pos)
  exact hcomp.congr' (hexpr.mono fun ξ h ↦ h.symm)

/-- Asymptotic tail ratio `(-F ξ) / (2 * F'(ξ) / ξ) → 1` as `ξ → -∞`. -/
theorem tendsto_stefanCDF_ratio_atBot :
    Tendsto (fun ξ : ℝ ↦ (-stefanCDF ξ) / (2 * deriv stefanCDF ξ / ξ)) atBot (𝓝 1) := by
  have hcomp := tendsto_one_sub_stefanCDF_ratio_atTop.comp tendsto_neg_atBot_atTop
  refine hcomp.congr' (Eventually.of_forall fun ξ ↦ ?_)
  simp only [Function.comp_apply, stefanCDF_neg, deriv_stefanCDF, neg_sq]
  ring

/-- Asymptotic tail ratio `F(-ξ) / (exp (-ξ^2 / 4) / (√π * ξ)) → 1` as `ξ → +∞`. -/
theorem tendsto_stefanCDF_neg_mul_atTop :
    Tendsto (fun ξ : ℝ ↦ stefanCDF (-ξ) / (Real.exp (-ξ ^ 2 / 4) / (Real.sqrt Real.pi * ξ)))
      atTop (𝓝 1) := by
  refine tendsto_one_sub_stefanCDF_ratio_atTop.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ξ hξ
  rw [stefanCDF_neg, deriv_stefanCDF]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi, hξ.ne']

/-- Logarithmic tail asymptotic at `+∞`:
`-log (1 - F ξ) - (ξ^2 / 4 + log (√π * ξ)) → 0` as `ξ → +∞`. -/
theorem tendsto_neg_log_one_sub_stefanCDF_sub_atTop :
    Tendsto
      (fun ξ : ℝ ↦ -Real.log (1 - stefanCDF ξ) - (ξ ^ 2 / 4 + Real.log (Real.sqrt Real.pi * ξ)))
      atTop (𝓝 0) := by
  have hlog : Tendsto
      (fun ξ : ℝ ↦
        Real.log ((1 - stefanCDF ξ) / (Real.exp (-ξ ^ 2 / 4) / (Real.sqrt Real.pi * ξ))))
      atTop (𝓝 (Real.log 1)) := by
    refine (Real.continuousAt_log one_ne_zero).tendsto.comp ?_
    refine tendsto_stefanCDF_neg_mul_atTop.congr (fun ξ ↦ ?_)
    rw [stefanCDF_neg]
  rw [Real.log_one] at hlog
  have hneg := hlog.neg
  rw [neg_zero] at hneg
  refine hneg.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ξ hξ
  have h1F : 0 < 1 - stefanCDF ξ := sub_pos.mpr (stefanCDF_lt_one ξ)
  have hden : 0 < Real.exp (-ξ ^ 2 / 4) / (Real.sqrt Real.pi * ξ) := by positivity
  rw [Real.log_div h1F.ne' hden.ne',
    Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp]
  ring

/-- Logarithmic tail asymptotic at `-∞`:
`-log (F ξ) - (ξ^2 / 4 + log (√π * (-ξ))) → 0` as `ξ → -∞`. -/
theorem tendsto_neg_log_stefanCDF_sub_atBot :
    Tendsto
      (fun ξ : ℝ ↦ -Real.log (stefanCDF ξ) - (ξ ^ 2 / 4 + Real.log (Real.sqrt Real.pi * (-ξ))))
      atBot (𝓝 0) := by
  have hcomp := tendsto_neg_log_one_sub_stefanCDF_sub_atTop.comp tendsto_neg_atBot_atTop
  refine hcomp.congr' (Eventually.of_forall fun ξ ↦ ?_)
  simp only [Function.comp_apply, stefanCDF_neg, sub_sub_cancel, neg_sq]

/-- Helper for `Lemma 2`: `g_x(y) = -(y/2)*(F x - F y) - (F' x - F' y)`. -/
private def leftRatioAux (x y : ℝ) : ℝ :=
  -(y / 2) * (stefanCDF x - stefanCDF y) - (deriv stefanCDF x - deriv stefanCDF y)

private lemma hasDerivAt_leftRatioAux (x y : ℝ) :
    HasDerivAt (leftRatioAux x) (-(stefanCDF x - stefanCDF y) / 2) y := by
  rw [show leftRatioAux x = fun t ↦ -(t / 2) * (stefanCDF x - stefanCDF t) -
      (deriv stefanCDF x - deriv stefanCDF t) from rfl]
  have h1 : HasDerivAt (fun t : ℝ ↦ -(t / 2)) (-(1 / 2)) y := by
    simpa [neg_div] using ((hasDerivAt_id y).div_const 2).fun_neg
  have h2 : HasDerivAt (fun t : ℝ ↦ stefanCDF x - stefanCDF t) (-deriv stefanCDF y) y :=
    (hasDerivAt_stefanCDF y).const_sub _ |>.congr_deriv (by rw [deriv_stefanCDF])
  have h3 : HasDerivAt (fun t : ℝ ↦ deriv stefanCDF x - deriv stefanCDF t)
      (-(-(y / 2) * deriv stefanCDF y)) y :=
    (hasDerivAt_deriv_stefanCDF y).const_sub _
  refine ((h1.mul h2).sub h3).congr_deriv ?_
  ring

private lemma hasDerivAt_sq_sub_stefanCDF (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (stefanCDF x - stefanCDF t) ^ 2)
      (-2 * (stefanCDF x - stefanCDF y) * deriv stefanCDF y) y := by
  have h2 : HasDerivAt (fun t : ℝ ↦ stefanCDF x - stefanCDF t) (-deriv stefanCDF y) y :=
    (hasDerivAt_stefanCDF y).const_sub _ |>.congr_deriv (by rw [deriv_stefanCDF])
  refine (h2.pow 2).congr_deriv ?_
  ring

/-- `Lemma 2`: for every `y < x`, there exists `θ₁ ∈ (y, x)` such
that `(F(x) - F(y))⁻¹ * (-y / 2 - (F'(x) - F'(y)) / (F(x) - F(y))) = (4 * F'(θ₁))⁻¹`. -/
theorem exists_ratio_stefanCDF_left_eq {x y : ℝ} (hyx : y < x) :
    ∃ θ₁ ∈ Set.Ioo y x,
      (stefanCDF x - stefanCDF y)⁻¹ *
          (-y / 2 - (deriv stefanCDF x - deriv stefanCDF y) / (stefanCDF x - stefanCDF y)) =
        (4 * deriv stefanCDF θ₁)⁻¹ := by
  let g : ℝ → ℝ := leftRatioAux x
  let g' : ℝ → ℝ := fun t ↦ -(stefanCDF x - stefanCDF t) / 2
  let h : ℝ → ℝ := fun t ↦ (stefanCDF x - stefanCDF t) ^ 2
  let h' : ℝ → ℝ := fun t ↦ -2 * (stefanCDF x - stefanCDF t) * deriv stefanCDF t
  have hg_cont : ContinuousOn g (Set.Icc y x) :=
    (continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_leftRatioAux x t).continuousAt).continuousOn
  have hh_cont : ContinuousOn h (Set.Icc y x) :=
    (continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_sq_sub_stefanCDF x t).continuousAt).continuousOn
  obtain ⟨θ, hθ, hcauchy⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g g' hyx hg_cont
    (fun t _ ↦ hasDerivAt_leftRatioAux x t) h h' hh_cont (fun t _ ↦ hasDerivAt_sq_sub_stefanCDF x t)
  have hgx : g x = 0 := by simp [g, leftRatioAux]
  have hhx : h x = 0 := by simp [h]
  have hdiffF : stefanCDF x - stefanCDF y ≠ 0 :=
    sub_ne_zero.mpr (stefanCDF_strictMono hyx).ne'
  have hdiffθ : stefanCDF x - stefanCDF θ ≠ 0 :=
    sub_ne_zero.mpr (stefanCDF_strictMono hθ.2).ne'
  have hF'θ : deriv stefanCDF θ ≠ 0 := (deriv_stefanCDF_pos θ).ne'
  rw [hgx, hhx, zero_sub, zero_sub] at hcauchy
  have hmul : (stefanCDF x - stefanCDF y) ^ 2 * (stefanCDF x - stefanCDF θ) / 2 =
      g y * (2 * (stefanCDF x - stefanCDF θ) * deriv stefanCDF θ) := by
    dsimp [g', h, h'] at hcauchy
    linarith
  have hcancel : (stefanCDF x - stefanCDF y) ^ 2 = 4 * deriv stefanCDF θ * g y := by
    have hdiv := congrArg (· / (stefanCDF x - stefanCDF θ)) hmul
    have h1 : (stefanCDF x - stefanCDF y) ^ 2 * (stefanCDF x - stefanCDF θ) / 2 /
        (stefanCDF x - stefanCDF θ) = (stefanCDF x - stefanCDF y) ^ 2 / 2 := by
      field_simp [hdiffθ]
    have h2 : g y * (2 * (stefanCDF x - stefanCDF θ) * deriv stefanCDF θ) /
        (stefanCDF x - stefanCDF θ) = 2 * deriv stefanCDF θ * g y := by
      field_simp [hdiffθ]
    rw [h1, h2] at hdiv
    linarith
  refine ⟨θ, hθ, ?_⟩
  have hg_y : g y = -y / 2 * (stefanCDF x - stefanCDF y) -
      (deriv stefanCDF x - deriv stefanCDF y) := by
    simp [g, leftRatioAux, neg_div]
  have hlhs : (stefanCDF x - stefanCDF y)⁻¹ *
      (-y / 2 - (deriv stefanCDF x - deriv stefanCDF y) / (stefanCDF x - stefanCDF y)) =
      g y / (stefanCDF x - stefanCDF y) ^ 2 := by
    rw [hg_y]
    field_simp [hdiffF]
  rw [hlhs, hcancel]
  have hgy_pos : g y ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hcancel
    exact pow_ne_zero 2 hdiffF hcancel
  field_simp [hF'θ, hgy_pos]

/-- `Lemma 2`: for every `y < x`, there exists `θ₂ ∈ (y, x)` such
that `(F(x) - F(y))⁻¹ * (x / 2 + (F'(x) - F'(y)) / (F(x) - F(y))) = (4 * F'(θ₂))⁻¹`. -/
theorem exists_ratio_stefanCDF_right_eq {x y : ℝ} (hyx : y < x) :
    ∃ θ₂ ∈ Set.Ioo y x,
      (stefanCDF x - stefanCDF y)⁻¹ *
          (x / 2 + (deriv stefanCDF x - deriv stefanCDF y) / (stefanCDF x - stefanCDF y)) =
        (4 * deriv stefanCDF θ₂)⁻¹ := by
  obtain ⟨θ, hθ, hid⟩ := exists_ratio_stefanCDF_left_eq (x := -y) (y := -x) (by linarith)
  refine ⟨-θ, ⟨by linarith [hθ.2], by linarith [hθ.1]⟩, ?_⟩
  have hid' : (stefanCDF x - stefanCDF y)⁻¹ *
      (x / 2 + (deriv stefanCDF x - deriv stefanCDF y) / (stefanCDF x - stefanCDF y)) =
      (stefanCDF (-y) - stefanCDF (-x))⁻¹ *
        (-(-x) / 2 - (deriv stefanCDF (-y) - deriv stefanCDF (-x)) /
          (stefanCDF (-y) - stefanCDF (-x))) := by
    simp only [stefanCDF_neg, deriv_stefanCDF, neg_sq, neg_neg]
    ring
  rw [hid', hid]
  simp only [deriv_stefanCDF, neg_sq]

/-- `Remark 1` (`\label{rem1}`, `x = +∞` case of `\label{15a}`): for every `y : ℝ`, there exists
`θ₁ > y` such that `(1 - F(y))⁻¹ * (-y / 2 + F'(y) / (1 - F(y))) = (4 * F'(θ₁))⁻¹`. -/
theorem exists_ratio_stefanCDF_left_top_eq (y : ℝ) :
    ∃ θ₁ > y,
      (1 - stefanCDF y)⁻¹ * (-y / 2 + deriv stefanCDF y / (1 - stefanCDF y)) =
        (4 * deriv stefanCDF θ₁)⁻¹ := by
  let g : ℝ → ℝ := fun t ↦ -(t / 2) * (1 - stefanCDF t) + deriv stefanCDF t
  let h : ℝ → ℝ := fun t ↦ (1 - stefanCDF t) ^ 2
  have h1F_pos : 0 < 1 - stefanCDF y := sub_pos.mpr (stefanCDF_lt_one y)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (-(1 - stefanCDF t) / 2) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -(s / 2)) (-(1 / 2)) t := by
      simpa [neg_div] using ((hasDerivAt_id t).div_const 2).fun_neg
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 - stefanCDF s) (-deriv stefanCDF t) t :=
      (hasDerivAt_stefanCDF t).const_sub 1 |>.congr_deriv (by rw [deriv_stefanCDF])
    have h3 : HasDerivAt (deriv stefanCDF) (-(t / 2) * deriv stefanCDF t) t :=
      hasDerivAt_deriv_stefanCDF t
    refine ((h1.mul h2).add h3).congr_deriv ?_
    ring
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (-2 * (1 - stefanCDF t) * deriv stefanCDF t) t := fun t ↦ by
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 - stefanCDF s) (-deriv stefanCDF t) t :=
      (hasDerivAt_stefanCDF t).const_sub 1 |>.congr_deriv (by rw [deriv_stefanCDF])
    refine (h2.pow 2).congr_deriv ?_
    ring
  have hg_top : Tendsto g atTop (𝓝 0) := by
    have hF'_top : Tendsto (deriv stefanCDF) atTop (𝓝 0) := by
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-t ^ 2 / 4)) atTop (𝓝 0) := by
        have hsq : Tendsto (fun t : ℝ ↦ t ^ 2 / 4) atTop atTop :=
          (tendsto_pow_atTop (by norm_num)).atTop_div_const (by norm_num)
        have hneg : Tendsto (fun t : ℝ ↦ -t ^ 2 / 4) atTop atBot := by
          simpa only [Function.comp_def, neg_div] using tendsto_neg_atTop_atBot.comp hsq
        exact Real.tendsto_exp_atBot.comp hneg
      rw [funext deriv_stefanCDF]
      simpa using hexp.div_const (2 * Real.sqrt Real.pi)
    have hterm1 : Tendsto (fun t : ℝ ↦ -(t / 2) * (1 - stefanCDF t)) atTop (𝓝 0) := by
      have hratio : Tendsto (fun t : ℝ ↦ (1 - stefanCDF t) / (2 * deriv stefanCDF t / t))
          atTop (𝓝 1) := tendsto_one_sub_stefanCDF_ratio_atTop
      have hprod : Tendsto (fun t : ℝ ↦ -(deriv stefanCDF t) *
          ((1 - stefanCDF t) / (2 * deriv stefanCDF t / t))) atTop (𝓝 ((-0) * 1)) :=
        hF'_top.neg.mul hratio
      rw [neg_zero, zero_mul] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hF'ne : deriv stefanCDF t ≠ 0 := (deriv_stefanCDF_pos t).ne'
      field_simp [hF'ne, ht.ne']
    simpa [g] using hterm1.add hF'_top
  have hh_top : Tendsto h atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ 1 - stefanCDF t) atTop (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub tendsto_stefanCDF_atTop
    rw [sub_self] at h1
    simpa [h] using h1.pow 2
  let φ : ℝ → ℝ := fun t ↦ h y * g t - g y * h t
  have hφy : φ y = 0 := by simp [φ]; ring
  have hφ_top : Tendsto φ atTop (𝓝 0) := by
    have h0 : Tendsto (fun t ↦ h y * g t - g y * h t) atTop (𝓝 (h y * 0 - g y * 0)) :=
      (tendsto_const_nhds.mul hg_top).sub (tendsto_const_nhds.mul hh_top)
    simpa [φ] using h0
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ
      (h y * (-(1 - stefanCDF t) / 2) - g y * (-2 * (1 - stefanCDF t) * deriv stefanCDF t)) t :=
    fun t ↦ ((hg_deriv t).const_mul (h y)).sub ((hh_deriv t).const_mul (g y))
  have hφ_cont : Continuous φ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hφ_deriv t).continuousAt
  obtain ⟨θ, hθ_gt, hθ_deriv⟩ : ∃ θ > y,
      h y * (-(1 - stefanCDF θ) / 2) - g y * (-2 * (1 - stefanCDF θ) * deriv stefanCDF θ) = 0 := by
    by_cases hzero : ∀ t ≥ y, φ t = 0
    · refine ⟨y + 1, lt_add_one y, ?_⟩
      have hev : φ =ᶠ[𝓝 (y + 1)] fun _ ↦ 0 := by
        filter_upwards [Ici_mem_nhds (by linarith : y < y + 1)] with t ht using hzero t ht
      exact (hφ_deriv (y + 1)).unique ((hasDerivAt_const (y + 1) 0).congr_of_eventuallyEq hev)
    · push Not at hzero
      obtain ⟨z, hz_ge, hz_ne⟩ := hzero
      have hz_gt : y < z := lt_of_le_of_ne hz_ge fun heq ↦ hz_ne (heq ▸ hφy)
      obtain ⟨M1, hM1⟩ := eventually_atTop.mp <|
        hφ_top.eventually (Ioo_mem_nhds (neg_lt_zero.mpr (abs_pos.mpr hz_ne)) (abs_pos.mpr hz_ne))
      let M : ℝ := max (z + 1) M1
      have hzM : z < M := lt_of_lt_of_le (lt_add_one z) (le_max_left _ _)
      have hyM : y < M := hz_gt.trans hzM
      rcases lt_or_gt_of_ne hz_ne with hz_neg | hz_pos
      · obtain ⟨θ, hθ_mem, hθ_min⟩ := isCompact_Icc.exists_isMinOn
          ⟨y, left_mem_Icc.mpr hyM.le⟩ hφ_cont.continuousOn
        have hθ_le : φ θ ≤ φ z := hθ_min ⟨hz_gt.le, hzM.le⟩
        have hθ_ne_y : θ ≠ y := fun h0 ↦ by rw [h0, hφy] at hθ_le; linarith
        have hθ_ne_M : θ ≠ M := fun h0 ↦ by
          have hM_mem := hM1 M (le_max_right _ _)
          rw [h0] at hθ_le
          have habs : -|φ z| = φ z := neg_eq_iff_eq_neg.mpr (abs_of_neg hz_neg)
          linarith [hM_mem.1]
        have hθ_oo : θ ∈ Set.Ioo y M :=
          ⟨lt_of_le_of_ne hθ_mem.1 (Ne.symm hθ_ne_y), lt_of_le_of_ne hθ_mem.2 hθ_ne_M⟩
        have hloc : IsLocalMin φ θ := hθ_min.isLocalMin (Icc_mem_nhds hθ_oo.1 hθ_oo.2)
        exact ⟨θ, hθ_oo.1, hloc.hasDerivAt_eq_zero (hφ_deriv θ)⟩
      · obtain ⟨θ, hθ_mem, hθ_max⟩ := isCompact_Icc.exists_isMaxOn
          ⟨y, left_mem_Icc.mpr hyM.le⟩ hφ_cont.continuousOn
        have hθ_ge : φ z ≤ φ θ := hθ_max ⟨hz_gt.le, hzM.le⟩
        have hθ_ne_y : θ ≠ y := fun h0 ↦ by rw [h0, hφy] at hθ_ge; linarith
        have hθ_ne_M : θ ≠ M := fun h0 ↦ by
          have hM_mem := hM1 M (le_max_right _ _)
          rw [h0] at hθ_ge
          have habs : |φ z| = φ z := abs_of_pos hz_pos
          linarith [hM_mem.2]
        have hθ_oo : θ ∈ Set.Ioo y M :=
          ⟨lt_of_le_of_ne hθ_mem.1 (Ne.symm hθ_ne_y), lt_of_le_of_ne hθ_mem.2 hθ_ne_M⟩
        have hloc : IsLocalMax φ θ := hθ_max.isLocalMax (Icc_mem_nhds hθ_oo.1 hθ_oo.2)
        exact ⟨θ, hθ_oo.1, hloc.hasDerivAt_eq_zero (hφ_deriv θ)⟩
  have h1Fθ : 0 < 1 - stefanCDF θ := sub_pos.mpr (stefanCDF_lt_one θ)
  have hF'θ : 0 < deriv stefanCDF θ := deriv_stefanCDF_pos θ
  have hhy_ne : h y ≠ 0 := pow_ne_zero 2 h1F_pos.ne'
  have hcancel : h y = 4 * deriv stefanCDF θ * g y := by
    have hmul : h y * (1 - stefanCDF θ) / 2 =
        g y * (2 * (1 - stefanCDF θ) * deriv stefanCDF θ) := by linarith
    have hdiv := congrArg (· / (1 - stefanCDF θ)) hmul
    have h1 : h y * (1 - stefanCDF θ) / 2 / (1 - stefanCDF θ) = h y / 2 := by
      field_simp [h1Fθ.ne']
    have h2 : g y * (2 * (1 - stefanCDF θ) * deriv stefanCDF θ) / (1 - stefanCDF θ) =
        2 * deriv stefanCDF θ * g y := by
      field_simp [h1Fθ.ne']
    rw [h1, h2] at hdiv
    linarith
  have hgy_ne : g y ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hcancel
    exact hhy_ne hcancel
  refine ⟨θ, hθ_gt, ?_⟩
  have hlhs : (1 - stefanCDF y)⁻¹ * (-y / 2 + deriv stefanCDF y / (1 - stefanCDF y)) =
      g y / h y := by
    dsimp [g, h]
    field_simp [h1F_pos.ne']
  rw [hlhs, hcancel]
  field_simp [hF'θ.ne', hgy_ne]

/-- `Remark 1` (`\label{rem1}`, `y = -∞` case of `\label{15b}`): for every `x : ℝ`, there exists
`θ₂ < x` such that `F(x)⁻¹ * (x / 2 + F'(x) / F(x)) = (4 * F'(θ₂))⁻¹`. -/
theorem exists_ratio_stefanCDF_right_bot_eq (x : ℝ) :
    ∃ θ₂ < x,
      (stefanCDF x)⁻¹ * (x / 2 + deriv stefanCDF x / stefanCDF x) =
        (4 * deriv stefanCDF θ₂)⁻¹ := by
  obtain ⟨θ, hθ, hid⟩ := exists_ratio_stefanCDF_left_top_eq (-x)
  refine ⟨-θ, by linarith, ?_⟩
  have hid' : (stefanCDF x)⁻¹ * (x / 2 + deriv stefanCDF x / stefanCDF x) =
      (1 - stefanCDF (-x))⁻¹ * (-(-x) / 2 + deriv stefanCDF (-x) / (1 - stefanCDF (-x))) := by
    simp only [stefanCDF_neg, sub_sub_cancel, deriv_stefanCDF, neg_sq, neg_neg]
  rw [hid', hid]
  simp only [deriv_stefanCDF, neg_sq]

end Papers.arxiv_2308_07055

end
