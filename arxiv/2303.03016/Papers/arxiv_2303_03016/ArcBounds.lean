module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viacheslav V. Saenko, "The calculation of
   the probability density of a strictly stable law at large $X$", arXiv:2303.03016,
   https://arxiv.org/abs/2303.03016v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03016.Inversion

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Circular-Arc Contour Bounds

Formalizes all six cases of Lemma `\ref{lem:I_GammaR}` (`arcIntegral α θ x R φ₁ φ₂ → 0`) from
`norm_arcIntegral_le`, explicit uniform bounds for `0 < α < 1`, fixed-`x` variants for `α = 1`,
a counterexample refuting Item 3 as stated when `x → ∞` with `(R / x) ^ α / R → 0`, and two
sharp repairs for Item 3 (`1 < α ≤ 2`).

## Source correspondence (`arXiv:2303.03016`, `pdf_x2inf_eng.tex:66-276`)

* Item 1 (`0 < α < 1`): `arcMajorant_le_of_lt_one`, `norm_arcIntegral_le_of_lt_one`,
  `tendsto_arcIntegral_item1_of_le`, `tendsto_arcIntegral_item1`,
  `tendsto_arcIntegral_item1_of_pos`.
* Item 2 (`α = 1`, `|θ| < 1`): `tendsto_arcIntegral_item2_of_le`,
  `tendsto_arcIntegral_item2_fixed_x_of_le`, `tendsto_arcIntegral_item2_of_gt`,
  `tendsto_arcIntegral_item2_fixed_x`, `tendsto_arcIntegral_item2`.
* Item 3 (`1 < α ≤ 2`): `not_tendsto_arcIntegral_item3_counterexample`
  (`tendsto_norm_arcIntegral_item3_counterexample`), `tendsto_arcIntegral_item3_nonneg`,
  `tendsto_arcIntegral_item3_rpow_growth`, `tendsto_arcIntegral_item3_fixed_x`.
* Items 4–6 (`0 < α ≤ 2`): `tendsto_arcIntegral_item4`, `tendsto_arcIntegral_item5`,
  `tendsto_arcIntegral_item6_of_mem_Icc`, `tendsto_arcIntegral_item6_of_div`,
  `tendsto_arcIntegral_item6`.

## Formalization Notes

Item 3 (`pdf_x2inf_eng.tex:72-73, 150-156`) claims `1 < α ≤ 2` and `R / x → ∞` imply `(R / x)^α`
dominates `R` on `φ < 0`. For `α = 2, θ = 0`, `x_n = (n + 1)^2, R_n = (n + 1)^3`, `-R sin φ`
diverges positively on `φ < 0` and `‖I(Γ_R)‖ → ∞`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Set
open scoped Topology

namespace Papers.arxiv_2303_03016

/-! ### Elementary trigonometric, integral, and asymptotic helpers -/

private lemma sin_ge_min_endpoints {a b φ : ℝ} (ha : 0 ≤ a) (haφ : a ≤ φ) (hφb : φ ≤ b)
    (hb : b ≤ π) : min (Real.sin a) (Real.sin b) ≤ Real.sin φ := by
  rcases le_total φ (π / 2) with hle | hge
  · exact (min_le_left _ _).trans
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hle haφ)
  · rw [← Real.sin_pi_sub b, ← Real.sin_pi_sub φ]
    exact (min_le_right _ _).trans
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith))

private lemma cos_ge_min_endpoints {a b u : ℝ} (ha : -(π / 2) ≤ a) (hau : a ≤ u) (hub : u ≤ b)
    (hb : b ≤ π / 2) : min (Real.cos a) (Real.cos b) ≤ Real.cos u := by
  rcases le_total u 0 with hu0 | hu0
  · rw [← Real.cos_neg a, ← Real.cos_neg u]
    exact (min_le_left _ _).trans
      (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) (by linarith))
  · exact (min_le_right _ _).trans
      (Real.cos_le_cos_of_nonneg_of_le_pi hu0 (by linarith [pi_pos]) hub)

private lemma continuous_arcMajorant (r ξ α θ : ℝ) :
    Continuous fun φ ↦ arcMajorant φ r ξ α θ := by
  simp only [arcMajorant_def]; fun_prop

private lemma norm_arcIntegral_le_const_mul {α θ x R φ₁ φ₂ C : ℝ} (hR : 0 < R) (hx : 0 < x)
    (hφ : φ₁ ≤ φ₂) (hbound : ∀ φ ∈ Icc φ₁ φ₂, arcMajorant φ R x α θ ≤ C) :
    ‖arcIntegral α θ x R φ₁ φ₂‖ ≤ (φ₂ - φ₁) * C :=
  (norm_arcIntegral_le hR hx hφ).trans ((intervalIntegral.integral_mono_on hφ
    ((continuous_arcMajorant R x α θ).intervalIntegrable φ₁ φ₂)
    intervalIntegrable_const hbound).trans_eq (by simp [smul_eq_mul]))

private lemma tendsto_of_norm_le_eventually {ι : Type*} {l : Filter ι} {f : ι → ℂ} {g : ι → ℝ}
    (hg : Tendsto g l (𝓝 0)) (hle : ∀ᶠ i in l, ‖f i‖ ≤ g i) : Tendsto f l (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hg (Eventually.of_forall fun _ ↦ norm_nonneg _) hle)

private lemma integral_exp_neg_sub_left_le {a b c : ℝ} (hc : 0 < c) :
    ∫ φ in a..b, Real.exp (-(c * (φ - a))) ≤ c⁻¹ := by
  have hd : ∀ φ ∈ uIcc a b, HasDerivAt (fun u : ℝ ↦ -c⁻¹ * Real.exp (-(c * (u - a))))
      (Real.exp (-(c * (φ - a)))) φ := fun φ _ ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ -(c * (u - a))) (-c) φ := by
      simpa [neg_mul] using ((hasDerivAt_id φ).sub_const a).const_mul (-c)
    convert (h1.exp).const_mul (-c⁻¹) using 1; field_simp [hc.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) a b)]
  simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, mul_one]
  linarith [mul_pos (inv_pos.mpr hc) (Real.exp_pos (-(c * (b - a))))]

private lemma integral_exp_neg_sub_right_le {a b c : ℝ} (hc : 0 < c) :
    ∫ φ in a..b, Real.exp (-(c * (b - φ))) ≤ c⁻¹ := by
  rw [intervalIntegral.integral_comp_sub_left (fun t ↦ Real.exp (-(c * t))) b, sub_self]
  simpa only [sub_zero] using integral_exp_neg_sub_left_le (a := 0) (b := b - a) hc

private lemma tendsto_self_mul_exp_neg_rpow {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    Tendsto (fun u : ℝ ↦ u * Real.exp (-c * u ^ α)) atTop (𝓝 0) := by
  refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / α) c hc).comp
    (tendsto_rpow_atTop hα)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  dsimp only [Function.comp_def]
  rw [← Real.rpow_mul hu.le, mul_one_div_cancel hα.ne', Real.rpow_one]

private lemma arcMajorant_le_of_cos_nonneg {φ r ξ α θ c : ℝ} (hr : 0 ≤ r) (hξ : 0 < ξ)
    (hsin : 0 ≤ Real.sin φ) (hcos : c ≤ Real.cos (α * (φ + π / 2 * θ))) :
    arcMajorant φ r ξ α θ ≤ r / (π * ξ) * Real.exp (-(c * (r / ξ) ^ α)) := by
  rw [arcMajorant_def]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (div_nonneg hr (mul_pos pi_pos hξ).le)
  have h2 := mul_le_mul_of_nonneg_left hcos (Real.rpow_nonneg (div_nonneg hr hξ.le) α)
  linarith [mul_nonneg hr hsin]

private lemma arcMajorant_le_of_sin_ge {φ r ξ α θ s : ℝ} (hr : 0 ≤ r) (hξ : 0 < ξ)
    (hsin : s ≤ Real.sin φ) :
    arcMajorant φ r ξ α θ ≤ r / (π * ξ) * Real.exp (-(r * s) + (r / ξ) ^ α) := by
  rw [arcMajorant_def]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (div_nonneg hr (mul_pos pi_pos hξ).le)
  have hpow := Real.rpow_nonneg (div_nonneg hr hξ.le) α
  nlinarith [mul_le_mul_of_nonneg_left hsin hr, Real.neg_one_le_cos (α * (φ + π / 2 * θ))]

private lemma tendsto_arcIntegral_of_two_exp {ι : Type*} {l : Filter ι} {α θ φ₁ φ₂ c s x₀ : ℝ}
    (hα : 0 < α) (hφ : φ₁ ≤ φ₂) (hc : 0 < c) (hs : 0 < s) (hx₀ : 0 < x₀) {x R : ι → ℝ}
    (hR : Tendsto R l atTop) (hx_ge : ∀ᶠ i in l, x₀ ≤ x i)
    (hRx : Tendsto (fun i ↦ R i / x i) l atTop)
    (hbd : ∀ᶠ i in l, ∀ φ ∈ Icc φ₁ φ₂, arcMajorant φ (R i) (x i) α θ ≤
      R i / (π * x i) * (Real.exp (-(c * (R i / x i) ^ α)) + Real.exp (-(s * R i)))) :
    Tendsto (fun i ↦ arcIntegral α θ (x i) (R i) φ₁ φ₂) l (𝓝 0) := by
  have ht1 : Tendsto (fun i ↦ π⁻¹ * ((R i / x i) * Real.exp (-c * (R i / x i) ^ α))) l (𝓝 0) :=
    by simpa only [Function.comp_def, mul_zero] using
      tendsto_const_nhds.mul ((tendsto_self_mul_exp_neg_rpow hα hc).comp hRx)
  have ht2 : Tendsto (fun i ↦ (π * x₀)⁻¹ * (R i * Real.exp (-s * R i))) l (𝓝 0) := by
    have hexp : Tendsto (fun r : ℝ ↦ r * Real.exp (-s * r)) atTop (𝓝 0) := by
      simpa [Real.rpow_one] using tendsto_self_mul_exp_neg_rpow zero_lt_one hs
    simpa only [Function.comp_def, mul_zero] using tendsto_const_nhds.mul (hexp.comp hR)
  refine tendsto_of_norm_le_eventually
    (by simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := φ₂ - φ₁)).mul (ht1.add ht2)) ?_
  filter_upwards [hx_ge, hR.eventually_gt_atTop 0, hbd] with i hxi hRi hi
  have hxi_pos := lt_of_lt_of_le hx₀ hxi
  refine (norm_arcIntegral_le_const_mul hRi hxi_pos hφ hi).trans
    (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hφ))
  rw [mul_add]; refine add_le_add ?_ ?_
  · rw [show R i / (π * x i) = π⁻¹ * (R i / x i) by ring, neg_mul, mul_assoc]
  · have hp := div_le_div_of_nonneg_left hRi.le (mul_pos pi_pos hx₀)
      (mul_le_mul_of_nonneg_left hxi pi_pos.le)
    exact (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le).trans_eq (by rw [neg_mul]; ring)

private lemma tendsto_arcIntegral_of_cos_split {ι : Type*} {l : Filter ι}
    {α θ φ₁ φ₂ δ c₁ s₁ : ℝ} (hα : 0 < α) (hφ₁ : 0 ≤ φ₁) (hφ : φ₁ ≤ φ₂) (hδπ : δ ≤ π)
    (hc₁ : 0 < c₁) (hs₁ : 0 < s₁) (hcos1 : ∀ φ ∈ Icc 0 δ, c₁ ≤ Real.cos (α * (φ + π / 2 * θ)))
    (hcos2 : ∀ φ ∈ Icc δ φ₂, 0 ≤ Real.cos (α * (φ + π / 2 * θ)))
    (hsin2 : ∀ φ ∈ Icc δ φ₂, s₁ ≤ Real.sin φ) {x R : ι → ℝ} (hR : Tendsto R l atTop)
    (hx₀ : ∃ x₀ > 0, ∀ᶠ i in l, x₀ ≤ x i) (hRx : Tendsto (fun i ↦ R i / x i) l atTop) :
    Tendsto (fun i ↦ arcIntegral α θ (x i) (R i) φ₁ φ₂) l (𝓝 0) := by
  rcases hx₀ with ⟨x₀, hx₀_pos, hx₀_ev⟩
  refine tendsto_arcIntegral_of_two_exp hα hφ hc₁ hs₁ hx₀_pos hR hx₀_ev hRx ?_
  filter_upwards [hx₀_ev, hR.eventually_gt_atTop 0] with i hxi hRi φ hmem
  have hxi_pos := lt_of_lt_of_le hx₀_pos hxi
  have hpref := div_nonneg hRi.le (mul_pos pi_pos hxi_pos).le
  rcases le_or_gt φ δ with hle | hgt
  · exact (arcMajorant_le_of_cos_nonneg hRi.le hxi_pos
      (Real.sin_nonneg_of_nonneg_of_le_pi (hφ₁.trans hmem.1) (hle.trans hδπ))
      (hcos1 φ ⟨hφ₁.trans hmem.1, hle⟩)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_pos _).le) hpref)
  · rw [arcMajorant_def]
    refine mul_le_mul_of_nonneg_left
      ((Real.exp_le_exp.mpr ?_).trans (le_add_of_nonneg_left (Real.exp_pos _).le)) hpref
    have h1 := mul_le_mul_of_nonneg_left (hsin2 φ ⟨hgt.le, hmem.2⟩) hRi.le
    have h2 := mul_nonneg (Real.rpow_nonneg (div_nonneg hRi.le hxi_pos.le) α)
      (hcos2 φ ⟨hgt.le, hmem.2⟩)
    linarith

private lemma item3_angle_bounds {α θ : ℝ} (hα1 : 1 < α) (hθ : |θ| ≤ 2 / α - 1) :
    -(2 - α) ≤ α * θ ∧ α * θ ≤ 2 - α ∧
      0 < π / (2 * α) - π / 2 * θ ∧ π / (2 * α) - π / 2 * θ < π := by
  have hα0 := zero_lt_one.trans hα1
  have hαθ_abs : α * |θ| ≤ 2 - α :=
    (mul_le_mul_of_nonneg_left hθ hα0.le).trans_eq (by field_simp [hα0.ne'])
  have hle := (mul_le_mul_of_nonneg_left (le_abs_self θ) hα0.le).trans hαθ_abs
  have hge : -(2 - α) ≤ α * θ := by
    have := mul_le_mul_of_nonneg_left (neg_le_abs θ) hα0.le; linarith
  have hαb : α * (π / (2 * α) - π / 2 * θ) = π / 2 - π / 2 * (α * θ) := by field_simp [hα0.ne']
  have hpi : -π + π / 2 * α ≤ π / 2 * (α * θ) := by nlinarith [pi_pos, hge]
  exact ⟨hge, hle, pos_of_mul_pos_right (by nlinarith [pi_pos, hle, hαb]) hα0.le,
    lt_of_mul_lt_mul_left (by nlinarith [pi_pos, hα1, hαb, hpi]) hα0.le⟩

/-! ### Subexponential regime `0 < α < 1`, `|θ| ≤ 1`, `0 ≤ φ ≤ φ₂ < π` -/

/-- Explicit uniform pointwise bound on `arcMajorant` over `0 ≤ φ ≤ φ₂` when `0 < α < 1`,
`|θ| ≤ 1`, and `φ₂ < π`. -/
theorem arcMajorant_le_of_lt_one {α θ φ₂ R x φ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : |θ| ≤ 1) (hφ₂π : φ₂ < π) (hR : 0 < R) (hx : 0 < x) (hφ : φ ∈ Icc 0 φ₂) :
    arcMajorant φ R x α θ ≤ R / (π * x) *
      (Real.exp (-(Real.cos (π / 4 * (1 + α)) * (R / x) ^ α)) + Real.exp (-(R *
        min (Real.sin (min (π / 2) (π * (1 - α) / (4 * α)))) (Real.sin φ₂)) + (R / x) ^ α)) := by
  set δ := min (π / 2) (π * (1 - α) / (4 * α))
  have hδ0 : 0 < δ :=
    lt_min (by positivity) (div_pos (mul_pos pi_pos (sub_pos.mpr hα1)) (by positivity))
  have hpref : 0 ≤ R / (π * x) := div_nonneg hR.le (mul_pos pi_pos hx).le
  rcases le_or_gt φ δ with hle | hgt
  · have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hφ.1
      (hle.trans ((min_le_left _ _).trans (by linarith [pi_pos])))
    have hθ_bd := abs_le.mp hθ
    have h1 : α * φ ≤ π / 4 * (1 - α) :=
      (mul_le_mul_of_nonneg_left (hle.trans (min_le_right _ _)) hα0.le).trans_eq
        (by field_simp [hα0.ne'])
    have hαθ1 : α * θ ≤ α := by nlinarith [hα0.le, hθ_bd.2]
    have hαθ2 : -α ≤ α * θ := by nlinarith [hα0.le, hθ_bd.1]
    have hcos : Real.cos (π / 4 * (1 + α)) ≤ Real.cos (α * (φ + π / 2 * θ)) := by
      rw [← Real.cos_abs (α * (φ + π / 2 * θ))]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by nlinarith [pi_pos])
        (abs_le.mpr ⟨by nlinarith [pi_pos, hφ.1, hα0, hα1, hαθ2], by nlinarith [pi_pos, h1, hαθ1]⟩)
    exact (arcMajorant_le_of_cos_nonneg hR.le hx hsin hcos).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_pos _).le) hpref)
  · exact (arcMajorant_le_of_sin_ge hR.le hx
      (sin_ge_min_endpoints hδ0.le hgt.le hφ.2 hφ₂π.le)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.exp_pos _).le) hpref)

/-- Explicit uniform norm bound on `arcIntegral α θ x R φ₁ φ₂` for `0 ≤ φ₁ ≤ φ₂ < π` and
`0 < α < 1`, `|θ| ≤ 1`. -/
theorem norm_arcIntegral_le_of_lt_one {α θ φ₁ φ₂ R x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : |θ| ≤ 1) (hφ₁ : 0 ≤ φ₁) (hφ : φ₁ ≤ φ₂) (hφ₂ : φ₂ < π) (hR : 0 < R) (hx : 0 < x) :
    ‖arcIntegral α θ x R φ₁ φ₂‖ ≤ (φ₂ - φ₁) * (R / (π * x) *
      (Real.exp (-(Real.cos (π / 4 * (1 + α)) * (R / x) ^ α)) + Real.exp (-(R *
        min (Real.sin (min (π / 2) (π * (1 - α) / (4 * α)))) (Real.sin φ₂)) + (R / x) ^ α))) :=
  norm_arcIntegral_le_const_mul hR hx hφ fun _ hmem ↦
    arcMajorant_le_of_lt_one hα0 hα1 hθ hφ₂ hR hx ⟨hφ₁.trans hmem.1, hmem.2⟩

/-- Circular-arc vanishing on any subarc `[φ₁, φ₂] ⊆ [0, π)` when `0 < α < 1`, `|θ| ≤ 1`,
`R → ∞`, `x ≥ x₀ > 0` eventually, and `R / x → ∞`. -/
theorem tendsto_arcIntegral_item1_of_le {ι : Type*} {l : Filter ι} {α θ φ₁ φ₂ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : |θ| ≤ 1) (hφ₁ : 0 ≤ φ₁) (hφ : φ₁ ≤ φ₂) (hφ₂ : φ₂ < π)
    {x R : ι → ℝ} (hR : Tendsto R l atTop) (hx₀ : ∃ x₀ > 0, ∀ᶠ i in l, x₀ ≤ x i)
    (hRx : Tendsto (fun i ↦ R i / x i) l atTop) :
    Tendsto (fun i ↦ arcIntegral α θ (x i) (R i) φ₁ φ₂) l (𝓝 0) := by
  rcases eq_or_lt_of_le hφ with rfl | hlt
  · simp [arcIntegral_def, tendsto_const_nhds]
  · rcases hx₀ with ⟨x₀, hx₀_pos, hx₀_ev⟩
    set δ := min (π / 2) (π * (1 - α) / (4 * α))
    set s₁ := min (Real.sin δ) (Real.sin φ₂)
    have hδ0 : 0 < δ :=
      lt_min (by positivity) (div_pos (mul_pos pi_pos (sub_pos.mpr hα1)) (by positivity))
    have hc₁ : 0 < Real.cos (π / 4 * (1 + α)) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
    have hs₁ : 0 < s₁ := lt_min
      (Real.sin_pos_of_pos_of_lt_pi hδ0 ((min_le_left _ _).trans_lt (by linarith [pi_pos])))
      (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_lt hφ₁ hlt) hφ₂)
    have hratio : ∀ᶠ i in l, x₀ ^ (-α) * (R i) ^ (α - 1) ≤ s₁ / 2 :=
      ((by simpa [mul_zero, neg_sub] using (tendsto_rpow_neg_atTop
        (sub_pos.mpr hα1)).const_mul (x₀ ^ (-α)) : Tendsto (fun r : ℝ ↦ x₀ ^ (-α) *
        r ^ (α - 1)) atTop (𝓝 0)).comp hR).eventually (ge_mem_nhds (half_pos hs₁))
    refine tendsto_arcIntegral_of_two_exp hα0 hφ hc₁ (half_pos hs₁) hx₀_pos hR hx₀_ev hRx ?_
    filter_upwards [hx₀_ev, hR.eventually_gt_atTop 0, hratio] with i hxi hRi hrat φ hmem
    have hxi_pos := lt_of_lt_of_le hx₀_pos hxi
    have hrx_pow : (R i / x i) ^ α ≤ s₁ / 2 * R i := by
      calc (R i / x i) ^ α ≤ (R i / x₀) ^ α := Real.rpow_le_rpow
            (div_nonneg hRi.le hxi_pos.le) (div_le_div_of_nonneg_left hRi.le hx₀_pos hxi) hα0.le
        _ = R i * (x₀ ^ (-α) * (R i) ^ (α - 1)) := by
            rw [Real.div_rpow hRi.le hx₀_pos.le, Real.rpow_neg hx₀_pos.le,
              Real.rpow_sub hRi, Real.rpow_one]
            field_simp [hRi.ne']
        _ ≤ s₁ / 2 * R i := by linarith [mul_le_mul_of_nonneg_left hrat hRi.le]
    have hexp : Real.exp (-(R i * s₁) + (R i / x i) ^ α) ≤ Real.exp (-(s₁ / 2 * R i)) :=
      Real.exp_le_exp.mpr (by linarith)
    exact (arcMajorant_le_of_lt_one hα0 hα1 hθ hφ₂ hRi hxi_pos
      ⟨hφ₁.trans hmem.1, hmem.2⟩).trans (mul_le_mul_of_nonneg_left (add_le_add_right hexp _)
      (div_nonneg hRi.le (mul_pos pi_pos hxi_pos).le))

/-- Circular-arc vanishing on `[0, π - ε]` for `0 < α < 1`, `|θ| ≤ 1`, `0 < ε < π`, when
`R → ∞`, `x ≥ x₀ > 0` eventually, and `R / x → ∞`. -/
theorem tendsto_arcIntegral_item1 {ι : Type*} {l : Filter ι} {α θ ε : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hθ : |θ| ≤ 1) (hε0 : 0 < ε) (hεπ : ε < π) {x R : ι → ℝ}
    (hR : Tendsto R l atTop) (hx₀ : ∃ x₀ > 0, ∀ᶠ i in l, x₀ ≤ x i)
    (hRx : Tendsto (fun i ↦ R i / x i) l atTop) :
    Tendsto (fun i ↦ arcIntegral α θ (x i) (R i) 0 (π - ε)) l (𝓝 0) :=
  tendsto_arcIntegral_item1_of_le hα0 hα1 hθ le_rfl (sub_nonneg.mpr hεπ.le) (by linarith)
    hR hx₀ hRx

/-- Circular-arc vanishing on `[0, π - ε]` for `0 < α < 1`, `|θ| ≤ 1`, `0 < ε < π`, when
`R → ∞`, `x → ∞`, and `R / x → ∞`. -/
theorem tendsto_arcIntegral_item1_of_pos {ι : Type*} {l : Filter ι} {α θ ε : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hθ : |θ| ≤ 1) (hε0 : 0 < ε) (hεπ : ε < π) {x R : ι → ℝ}
    (hR : Tendsto R l atTop) (hx : Tendsto x l atTop)
    (hRx : Tendsto (fun i ↦ R i / x i) l atTop) :
    Tendsto (fun i ↦ arcIntegral α θ (x i) (R i) 0 (π - ε)) l (𝓝 0) :=
  tendsto_arcIntegral_item1 hα0 hα1 hθ hε0 hεπ hR ⟨1, zero_lt_one, hx.eventually_ge_atTop 1⟩ hRx

/-! ### Critical regime `α = 1`, `|θ| < 1` -/

private lemma item2_split_consts {θ : ℝ} (hθ : |θ| < 1) :
    0 < π / 4 * (1 - θ) ∧ π / 4 * (1 - θ) < π ∧
      0 < min (Real.cos (π / 2 * θ)) (Real.cos (π / 4 * (1 + θ))) ∧
      ∀ φ ∈ Icc 0 (π / 4 * (1 - θ)),
        min (Real.cos (π / 2 * θ)) (Real.cos (π / 4 * (1 + θ))) ≤ Real.cos (φ + π / 2 * θ) := by
  have hθ_lt := abs_lt.mp hθ
  refine ⟨mul_pos (div_pos pi_pos (by norm_num)) (sub_pos.mpr hθ_lt.2),
    by nlinarith [pi_pos, hθ_lt.1], lt_min
      (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩)
      (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩), fun φ hφ ↦ ?_⟩
  exact cos_ge_min_endpoints (by nlinarith [pi_pos]) (by linarith [hφ.1])
    (by linarith [hφ.2]) (by nlinarith [pi_pos])

/-- Circular-arc vanishing for `α = 1`, `|θ| < 1` on `[φ₁, φ₂] ⊆ [0, π / 2 - π / 2 * θ]`,
where `cos (φ + π / 2 * θ) ≥ 0` everywhere, valid whenever `x ≥ x₀ > 0` eventually. -/
theorem tendsto_arcIntegral_item2_of_le {ι : Type*} {l : Filter ι} {θ φ₁ φ₂ : ℝ} (hθ : |θ| < 1)
    (hφ₁ : 0 ≤ φ₁) (hφ : φ₁ ≤ φ₂) (hφ₂ : φ₂ ≤ π / 2 - π / 2 * θ) {x R : ι → ℝ}
    (hR : Tendsto R l atTop) (hx₀ : ∃ x₀ > 0, ∀ᶠ i in l, x₀ ≤ x i)
    (hRx : Tendsto (fun i ↦ R i / x i) l atTop) :
    Tendsto (fun i ↦ arcIntegral 1 θ (x i) (R i) φ₁ φ₂) l (𝓝 0) := by
  rcases eq_or_lt_of_le hφ with rfl | hlt
  · simp [arcIntegral_def, tendsto_const_nhds]
  · obtain ⟨hδ0, hδπ, hc₁, hcos1⟩ := item2_split_consts hθ
    have hφ₂π : φ₂ < π := hφ₂.trans_lt (by nlinarith [pi_pos, (abs_lt.mp hθ).1])
    have hs₁ : 0 < min (Real.sin (π / 4 * (1 - θ))) (Real.sin φ₂) :=
      lt_min (Real.sin_pos_of_pos_of_lt_pi hδ0 hδπ)
        (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_lt hφ₁ hlt) hφ₂π)
    refine tendsto_arcIntegral_of_cos_split (α := 1) (θ := θ) (δ := π / 4 * (1 - θ))
      zero_lt_one hφ₁ hφ hδπ.le hc₁ hs₁ (fun φ hmem ↦ by rw [one_mul]; exact hcos1 φ hmem)
      (fun φ hmem ↦ by
        rw [one_mul]
        exact Real.cos_nonneg_of_mem_Icc
          ⟨by nlinarith [pi_pos, hδ0, hmem.1], by linarith [hmem.2, hφ₂]⟩)
      (fun _ hmem ↦ sin_ge_min_endpoints hδ0.le hmem.1 hmem.2 hφ₂π.le) hR hx₀ hRx

/-- Fixed-`x` corollary for `α = 1`, `|θ| < 1` on `[0, φ₂]` whenever
`0 ≤ φ₂ ≤ π / 2 - π / 2 * θ`, valid for all `x > 0`. -/
theorem tendsto_arcIntegral_item2_fixed_x_of_le {ι : Type*} {l : Filter ι} {θ φ₂ x : ℝ}
    (hθ : |θ| < 1) (hx : 0 < x) (hφ₂0 : 0 ≤ φ₂) (hφ₂ : φ₂ ≤ π / 2 - π / 2 * θ) {R : ι → ℝ}
    (hR : Tendsto R l atTop) :
    Tendsto (fun i ↦ arcIntegral 1 θ x (R i) 0 φ₂) l (𝓝 0) :=
  tendsto_arcIntegral_item2_of_le hθ le_rfl hφ₂0 hφ₂ hR ⟨x, hx, Eventually.of_forall fun _ ↦ le_rfl⟩
    (hR.atTop_div_const hx)

/-- Circular-arc vanishing for `α = 1`, `|θ| < 1`, `0 < ε < π` on `[φ₁, φ₂] ⊆ [0, π - ε]`,
assuming `x ≥ x₀ > (min (sin (π / 4 * (1 - θ))) (sin ε))⁻¹` eventually. -/
theorem tendsto_arcIntegral_item2_of_gt {ι : Type*} {l : Filter ι} {θ ε φ₁ φ₂ : ℝ} (hθ : |θ| < 1)
    (hε0 : 0 < ε) (hεπ : ε < π) (hφ₁ : 0 ≤ φ₁) (hφ : φ₁ ≤ φ₂) (hφ₂ : φ₂ ≤ π - ε) {x R : ι → ℝ}
    (hR : Tendsto R l atTop)
    (hx₀ : ∃ x₀ > (min (Real.sin (π / 4 * (1 - θ))) (Real.sin ε))⁻¹, ∀ᶠ i in l, x₀ ≤ x i)
    (hRx : Tendsto (fun i ↦ R i / x i) l atTop) :
    Tendsto (fun i ↦ arcIntegral 1 θ (x i) (R i) φ₁ φ₂) l (𝓝 0) := by
  rcases hx₀ with ⟨x₀, hx₀_gt, hx₀_ev⟩
  obtain ⟨hδ0, hδπ, hc₁, hcos1⟩ := item2_split_consts hθ
  set δ := π / 4 * (1 - θ)
  set s₁ := min (Real.sin δ) (Real.sin ε)
  have hs₁ : 0 < s₁ :=
    lt_min (Real.sin_pos_of_pos_of_lt_pi hδ0 hδπ) (Real.sin_pos_of_pos_of_lt_pi hε0 hεπ)
  have hx₀_pos : 0 < x₀ := lt_trans (inv_pos.mpr hs₁) hx₀_gt
  refine tendsto_arcIntegral_of_two_exp zero_lt_one hφ hc₁
    (sub_pos.mpr ((inv_lt_comm₀ hs₁ hx₀_pos).mp hx₀_gt)) hx₀_pos hR hx₀_ev hRx ?_
  filter_upwards [hx₀_ev, hR.eventually_gt_atTop 0] with i hxi hRi φ hmem
  have hxi_pos := lt_of_lt_of_le hx₀_pos hxi
  have hpref := div_nonneg hRi.le (mul_pos pi_pos hxi_pos).le
  rcases le_or_gt φ δ with hle | hgt
  · have hcos : min (Real.cos (π / 2 * θ)) (Real.cos (π / 4 * (1 + θ))) ≤
        Real.cos (1 * (φ + π / 2 * θ)) := by
      rw [one_mul]; exact hcos1 φ ⟨hφ₁.trans hmem.1, hle⟩
    exact (arcMajorant_le_of_cos_nonneg hRi.le hxi_pos
      (Real.sin_nonneg_of_nonneg_of_le_pi (hφ₁.trans hmem.1) (hle.trans hδπ.le)) hcos).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.exp_pos _).le) hpref)
  · have hsin : s₁ ≤ Real.sin φ := by
      have hm := sin_ge_min_endpoints hδ0.le hgt.le (hmem.2.trans hφ₂) (by linarith)
      rwa [Real.sin_pi_sub] at hm
    have hbd := arcMajorant_le_of_sin_ge (α := 1) (θ := θ) hRi.le hxi_pos hsin
    rw [Real.rpow_one] at hbd
    have hexp : Real.exp (-(R i * s₁) + R i / x i) ≤ Real.exp (-((s₁ - x₀⁻¹) * R i)) :=
      Real.exp_le_exp.mpr (by rw [div_eq_mul_inv]; nlinarith [hRi.le, inv_anti₀ hx₀_pos hxi])
    exact hbd.trans (mul_le_mul_of_nonneg_left
      (hexp.trans (le_add_of_nonneg_left (Real.exp_pos _).le)) hpref)

/-- Fixed-`x` corollary for `α = 1`, `|θ| < 1` on `[0, π - ε]` whenever
`x > (min (sin (π / 4 * (1 - θ))) (sin ε))⁻¹`. -/
theorem tendsto_arcIntegral_item2_fixed_x {ι : Type*} {l : Filter ι} {θ ε x : ℝ} (hθ : |θ| < 1)
    (hε0 : 0 < ε) (hεπ : ε < π)
    (hx : (min (Real.sin (π / 4 * (1 - θ))) (Real.sin ε))⁻¹ < x) {R : ι → ℝ}
    (hR : Tendsto R l atTop) :
    Tendsto (fun i ↦ arcIntegral 1 θ x (R i) 0 (π - ε)) l (𝓝 0) := by
  obtain ⟨hδ0, hδπ, _, _⟩ := item2_split_consts hθ
  have hs₁ := lt_min (Real.sin_pos_of_pos_of_lt_pi hδ0 hδπ) (Real.sin_pos_of_pos_of_lt_pi hε0 hεπ)
  exact tendsto_arcIntegral_item2_of_gt hθ hε0 hεπ le_rfl (sub_nonneg.mpr hεπ.le) le_rfl hR
    ⟨x, hx, Eventually.of_forall fun _ ↦ le_rfl⟩
    (hR.atTop_div_const (lt_trans (inv_pos.mpr hs₁) hx))

/-- Circular-arc vanishing on `[0, π - ε]` for `α = 1`, `|θ| < 1`, `0 < ε < π`, when
`R → ∞`, `x → ∞`, and `R / x → ∞`. -/
theorem tendsto_arcIntegral_item2 {ι : Type*} {l : Filter ι} {θ ε : ℝ} (hθ : |θ| < 1)
    (hε0 : 0 < ε) (hεπ : ε < π) {x R : ι → ℝ} (hR : Tendsto R l atTop) (hx : Tendsto x l atTop)
    (hRx : Tendsto (fun i ↦ R i / x i) l atTop) :
    Tendsto (fun i ↦ arcIntegral 1 θ (x i) (R i) 0 (π - ε)) l (𝓝 0) :=
  tendsto_arcIntegral_item2_of_gt hθ hε0 hεπ le_rfl (sub_nonneg.mpr hεπ.le) le_rfl hR
    ⟨(min (Real.sin (π / 4 * (1 - θ))) (Real.sin ε))⁻¹ + 1, by linarith,
      hx.eventually_ge_atTop _⟩ hRx

/-! ### Superlinear regime `1 < α ≤ 2`: Counterexample and Sharp Repairs -/

private lemma sin_ge_linear_on_neg_pi_div_six {φ : ℝ} (hφ1 : -(π / 6) ≤ φ) (hφ2 : φ ≤ 0) :
    -(1 / 2 : ℝ) + √3 / 2 * (φ + π / 6) ≤ Real.sin φ := by
  let g : ℝ → ℝ := fun t ↦ Real.sin t - (-(1 / 2 : ℝ) + √3 / 2 * (t + π / 6))
  have hg_deriv : ∀ t ∈ interior (Icc (-(π / 6)) 0), 0 ≤ deriv g t := fun t ht ↦ by
    rw [interior_Icc] at ht
    have hdg : HasDerivAt g (Real.cos t - √3 / 2) t := (Real.hasDerivAt_sin t).sub (by
      simpa using (((hasDerivAt_id t).add_const (π / 6)).const_mul (√3 / 2)).const_add
        (-(1 / 2 : ℝ)))
    rw [hdg.deriv, sub_nonneg, ← Real.cos_pi_div_six, ← Real.cos_neg t]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (neg_nonneg.mpr ht.2.le)
      (by linarith [pi_pos]) (by linarith [ht.1])
  have h0 : g (-(π / 6)) = 0 := by simp [g, Real.sin_neg, Real.sin_pi_div_six]
  have hle := monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by fun_prop) (by fun_prop) hg_deriv
    ⟨le_rfl, by linarith [pi_pos]⟩ ⟨hφ1, hφ2⟩ hφ1
  dsimp only [g] at hle h0; linarith

private lemma norm_exp_I_mul_mul_cexp (R φ : ℝ) :
    ‖cexp (I * (R : ℂ) * cexp (I * (φ : ℂ)))‖ = Real.exp (-(R * Real.sin φ)) := by
  rw [Complex.norm_exp, mul_comm I (φ : ℂ), show I * (R : ℂ) * cexp ((φ : ℂ) * I) =
    (R : ℂ) * (I * cexp ((φ : ℂ) * I)) by ring, Complex.re_ofReal_mul, Complex.I_mul_re,
    Complex.exp_ofReal_mul_I_im, mul_neg]

private lemma norm_exp_neg_mul_cexp_two (q φ : ℝ) :
    ‖cexp (-(q : ℂ) * cexp (I * ((2 * φ : ℝ) : ℂ)))‖ = Real.exp (-(q * Real.cos (2 * φ))) := by
  rw [Complex.norm_exp, mul_comm I ((2 * φ : ℝ) : ℂ), show -(q : ℂ) * cexp (((2 * φ : ℝ) : ℂ) * I) =
    ((-q : ℝ) : ℂ) * cexp (((2 * φ : ℝ) : ℂ) * I) by push_cast; ring, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, neg_mul]

private lemma norm_arcIntegral_two_zero_lower {x R : ℝ} (hx : 0 < x) (hR : 1 ≤ R)
    (hle : 4 * (R / x) ^ 2 / (R * √3) ≤ 1 / 2) :
    (1 / 2 * Real.exp (R / 2 - (R / x) ^ 2 / 2) - 1 - π / 2 * (R / x) ^ 2) / (π * x) ≤
      ‖arcIntegral 2 0 x R (-(π / 6)) (π / 4)‖ := by
  set q := (R / x) ^ 2
  have hq : 0 ≤ q := sq_nonneg _
  have hRpos : 0 < R := by linarith
  let F : ℝ → ℂ := fun φ ↦ cexp (I * (R : ℂ) * cexp (I * (φ : ℂ)))
  let F' : ℝ → ℂ := fun φ ↦ -(R : ℂ) * cexp (I * (φ : ℂ)) * F φ
  let G : ℝ → ℂ := fun φ ↦ cexp (-(q : ℂ) * cexp (I * ((2 * φ : ℝ) : ℂ)))
  let G' : ℝ → ℂ := fun φ ↦ (-2 * I * (q : ℂ) * cexp (I * ((2 * φ : ℝ) : ℂ))) * G φ
  have hF : ∀ φ : ℝ, HasDerivAt F (F' φ) φ := fun φ ↦ by
    have he : HasDerivAt (fun u : ℝ ↦ cexp (I * (u : ℂ))) (cexp (I * (φ : ℂ)) * I) φ := by
      simpa using (Complex.ofRealCLM.hasDerivAt.const_mul I).cexp
    convert (he.const_mul (I * (R : ℂ))).cexp using 1
    dsimp only [F, F']; ring_nf; rw [Complex.I_sq]; ring
  have hG : ∀ φ : ℝ, HasDerivAt G (G' φ) φ := fun φ ↦ by
    have h0 : HasDerivAt (fun u : ℝ ↦ ((2 * u : ℝ) : ℂ)) 2 φ := by
      simpa using (Complex.ofRealCLM.hasDerivAt.const_mul (2 : ℂ))
    convert (((h0.const_mul I).cexp).const_mul (-(q : ℂ))).cexp using 1
    dsimp only [G, G']; ring
  have hcont1 : Continuous (fun φ ↦ F' φ * G φ) := by dsimp only [F', F, G]; fun_prop
  have hcont2 : Continuous (fun φ ↦ F φ * G' φ) := by dsimp only [F, G', G]; fun_prop
  have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ ↦ (hF φ).mul (hG φ))
    ((hcont1.add hcont2).intervalIntegrable (-(π / 6)) (π / 4))
  rw [intervalIntegral.integral_add (hcont1.intervalIntegrable _ _)
    (hcont2.intervalIntegrable _ _)] at hibp
  dsimp only [Pi.mul_apply] at hibp
  set A := F (-(π / 6)) * G (-(π / 6))
  set B := F (π / 4) * G (π / 4)
  set J := ∫ φ in (-(π / 6))..(π / 4), F φ * G' φ
  have hint_eq : ∫ φ in (-(π / 6))..(π / 4), arcIntegrand 2 0 x R φ = (-I) * (B - A - J) := by
    rw [← eq_sub_of_add_eq hibp, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    rw [arcIntegrand_def, show (2 : ℝ) * (φ + π / 2 * 0) = 2 * φ by ring, sub_eq_add_neg,
      Complex.exp_add, show ((R / x : ℝ) ^ (2 : ℝ) : ℝ) = q by simp [q], neg_mul]
    dsimp only [F, F', G]; ring_nf
  have hnorm_a : ‖A‖ = Real.exp (R / 2 - q / 2) := by
    rw [norm_mul, norm_exp_I_mul_mul_cexp, norm_exp_neg_mul_cexp_two, ← Real.exp_add]
    congr 1; rw [Real.sin_neg, Real.sin_pi_div_six, show (2 : ℝ) * -(π / 6) = -(π / 3) by ring,
      Real.cos_neg, Real.cos_pi_div_three]; ring
  have hnorm_b : ‖B‖ ≤ 1 := by
    rw [norm_mul, norm_exp_I_mul_mul_cexp, norm_exp_neg_mul_cexp_two, ← Real.exp_add,
      Real.exp_le_one_iff, Real.sin_pi_div_four, show (2 : ℝ) * (π / 4) = π / 2 by ring,
      Real.cos_pi_div_two]
    nlinarith [Real.sqrt_nonneg 2]
  have hG'_norm : ∀ φ : ℝ, ‖G' φ‖ = 2 * q * ‖G φ‖ := fun φ ↦ by
    dsimp only [G']
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq,
      show I * ((2 * φ : ℝ) : ℂ) = ((2 * φ : ℝ) : ℂ) * I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hJ : ‖J‖ ≤ 1 / 2 * Real.exp (R / 2 - q / 2) + π / 2 * q := by
    have hsplit : ‖J‖ ≤
        (∫ φ in (-(π / 6))..0, ‖F φ * G' φ‖) + ∫ φ in 0..(π / 4), ‖F φ * G' φ‖ := by
      dsimp only [J]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont2.intervalIntegrable (-(π / 6)) 0) (hcont2.intervalIntegrable 0 (π / 4))]
      exact (norm_add_le _ _).trans (add_le_add
        (intervalIntegral.norm_integral_le_integral_norm (by linarith [pi_pos]))
        (intervalIntegral.norm_integral_le_integral_norm (by linarith [pi_pos])))
    have hint_pos : ∫ φ in 0..(π / 4), ‖F φ * G' φ‖ ≤ π / 2 * q := by
      refine (intervalIntegral.integral_mono_on (by linarith [pi_pos])
        (hcont2.norm.intervalIntegrable _ _) (intervalIntegrable_const (c := 2 * q))
        fun φ hφ ↦ ?_).trans_eq (by simp [smul_eq_mul]; ring)
      rw [norm_mul, hG'_norm, norm_exp_I_mul_mul_cexp, norm_exp_neg_mul_cexp_two]
      have h1 : Real.exp (-(R * Real.sin φ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (mul_nonneg hRpos.le
          (Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [pi_pos, hφ.2]))))
      have h2 : Real.exp (-(q * Real.cos (2 * φ))) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (mul_nonneg hq
          (Real.cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, hφ.1], by linarith [hφ.2]⟩)))
      exact (mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
        (by positivity) zero_le_one).trans_eq (by ring)
    have hint_neg : ∫ φ in (-(π / 6))..0, ‖F φ * G' φ‖ ≤ 1 / 2 * Real.exp (R / 2 - q / 2) := by
      have hmono : ∫ φ in (-(π / 6))..0, ‖F φ * G' φ‖ ≤ (2 * q * Real.exp (R / 2 - q / 2)) *
          ∫ φ in (-(π / 6))..0, Real.exp (-(R * √3 / 2 * (φ - -(π / 6)))) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (by linarith [pi_pos])
          (hcont2.norm.intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
          fun φ hφ ↦ ?_
        rw [norm_mul, hG'_norm, norm_exp_I_mul_mul_cexp, norm_exp_neg_mul_cexp_two]
        have hsin_φ := sin_ge_linear_on_neg_pi_div_six hφ.1 hφ.2
        have hcos_φ : 1 / 2 ≤ Real.cos (2 * φ) := by
          rw [← Real.cos_pi_div_three, ← Real.cos_neg (2 * φ)]
          exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [hφ.2])
            (by linarith [pi_pos]) (by linarith [hφ.1])
        rw [mul_comm _ (2 * q * _), mul_assoc, ← Real.exp_add, mul_assoc (2 * q), ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [hRpos.le, hq, hsin_φ, hcos_φ])) (by positivity)
      calc ∫ φ in (-(π / 6))..0, ‖F φ * G' φ‖
          ≤ 2 * q * Real.exp (R / 2 - q / 2) * (R * √3 / 2)⁻¹ :=
              hmono.trans (mul_le_mul_of_nonneg_left
                (integral_exp_neg_sub_left_le (by positivity)) (by positivity))
        _ = 4 * q / (R * √3) * Real.exp (R / 2 - q / 2) := by field_simp; ring
        _ ≤ 1 / 2 * Real.exp (R / 2 - q / 2) := mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    linarith
  have htri : ‖A‖ ≤ ‖B‖ + ‖J‖ + ‖B - A - J‖ := by
    have h1 : ‖A‖ = ‖(B - J) - (B - A - J)‖ := by congr 1; ring
    linarith [norm_sub_le (B - J) (B - A - J), norm_sub_le B J]
  rw [arcIntegral_def, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (mul_pos pi_pos hx), inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (mul_pos pi_pos hx).le
  rw [hint_eq, norm_mul, norm_neg, Complex.norm_I, one_mul]
  linarith

/-- Sharp growth of the counterexample for `α = 2, θ = 0, ε = π / 12`, `x_n = (n + 1)^2`,
`R_n = (n + 1)^3`: `‖arcIntegral ...‖ → ∞`. -/
theorem tendsto_norm_arcIntegral_item3_counterexample :
    Tendsto (fun n : ℕ ↦ ‖arcIntegral 2 0 ((n + 1 : ℝ) ^ 2) ((n + 1 : ℝ) ^ 3)
      (-π / 4 + π / 12) (π / 4)‖) atTop atTop := by
  rw [show (-π / 4 + π / 12 : ℝ) = -(π / 6) by ring]
  have h1 : Tendsto (fun n : ℕ ↦ Real.exp (n + 1 : ℝ) / (n + 1 : ℝ) ^ 2) atTop atTop := by
    have hinv := Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2)
        ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ mul_pos (sq_pos_of_pos ht) (Real.exp_pos _)))
    refine (hinv.comp (tendsto_natCast_atTop_atTop.atTop_add
      (tendsto_const_nhds (x := (1 : ℝ))))).congr' (Eventually.of_forall fun n ↦ ?_)
    dsimp only [Function.comp_def]
    rw [Pi.inv_apply, Real.exp_neg, mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
  refine tendsto_atTop_mono' atTop ?_
    ((h1.const_mul_atTop (by positivity : (0 : ℝ) < 1 / (2 * π))).atTop_add
      (tendsto_const_nhds (x := -(1 / π + 1 / 2))))
  filter_upwards [eventually_ge_atTop 7] with n hn
  have hm1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.le_add_left 1 n
  have hm8 : (8 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right hn 1
  set m : ℝ := (n + 1 : ℝ)
  have hm_pos : 0 < m := by linarith
  have hdiv : m ^ 3 / m ^ 2 = m := by field_simp [hm_pos.ne']
  have hle : 4 * (m ^ 3 / m ^ 2) ^ 2 / (m ^ 3 * √3) ≤ 1 / 2 := by
    rw [hdiv, show 4 * m ^ 2 / (m ^ 3 * √3) = 4 / (m * √3) by field_simp [hm_pos.ne'],
      div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hm8, Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 3)]
  have hbd := norm_arcIntegral_two_zero_lower (sq_pos_of_pos hm_pos) (one_le_pow₀ hm1) hle
  rw [hdiv] at hbd
  have hexp_ge : Real.exp m ≤ Real.exp (m ^ 3 / 2 - m ^ 2 / 2) :=
    Real.exp_le_exp.mpr (by nlinarith [hm8, sq_nonneg (m - 4)])
  have h1x : 1 / (π * m ^ 2) ≤ 1 / π := div_le_div_of_nonneg_left zero_le_one pi_pos
    (le_mul_of_one_le_right pi_pos.le (one_le_pow₀ hm1))
  have hterm : 1 / (2 * π) * (Real.exp m / m ^ 2) ≤
      1 / 2 * Real.exp (m ^ 3 / 2 - m ^ 2 / 2) / (π * m ^ 2) := by
    rw [show 1 / (2 * π) * (Real.exp m / m ^ 2) = 1 / 2 * Real.exp m / (π * m ^ 2) by field_simp]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp_ge (by norm_num)) (by positivity)
  have hrhs : (1 / 2 * Real.exp (m ^ 3 / 2 - m ^ 2 / 2) - 1 - π / 2 * m ^ 2) / (π * m ^ 2) =
      1 / 2 * Real.exp (m ^ 3 / 2 - m ^ 2 / 2) / (π * m ^ 2) - 1 / (π * m ^ 2) - 1 / 2 := by
    field_simp [pi_ne_zero, hm_pos.ne']
  linarith

/-- Counterexample refuting the superlinear arc claim as stated for `1 < α ≤ 2`: at `α = 2`,
`θ = 0`, `ε = π / 12`, `x_n = (n + 1)^2 → ∞`, `R_n = (n + 1)^3 → ∞` with `R_n / x_n → ∞`,
`arcIntegral` does not converge to `0`. -/
theorem not_tendsto_arcIntegral_item3_counterexample :
    ¬ Tendsto (fun n : ℕ ↦ arcIntegral 2 0 ((n + 1 : ℝ) ^ 2) ((n + 1 : ℝ) ^ 3)
      (-π / 4 + π / 12) (π / 4)) atTop (𝓝 0) := by
  intro h
  rcases ((tendsto_norm_arcIntegral_item3_counterexample.eventually_ge_atTop 1).and
    ((tendsto_zero_iff_norm_tendsto_zero.mp h).eventually (gt_mem_nhds zero_lt_one))).exists with
    ⟨_, h1, h2⟩
  linarith

/-- Sharp repair on nonnegative angles for `1 < α ≤ 2`, `|θ| ≤ 2 / α - 1`: restricting the arc
to `0 ≤ φ₁ ≤ φ₂ ≤ π / (2 * α) - π / 2 * θ` recovers `arcIntegral → 0` under `R → ∞`,
`x ≥ x₀ > 0`, and `R / x → ∞`. -/
theorem tendsto_arcIntegral_item3_nonneg {ι : Type*} {l : Filter ι} {α θ φ₁ φ₂ : ℝ}
    (hα1 : 1 < α) (hα2 : α ≤ 2) (hθ : |θ| ≤ 2 / α - 1) (hφ₁ : 0 ≤ φ₁) (hφ : φ₁ ≤ φ₂)
    (hφ₂ : φ₂ ≤ π / (2 * α) - π / 2 * θ) {x R : ι → ℝ} (hR : Tendsto R l atTop)
    (hx₀ : ∃ x₀ > 0, ∀ᶠ i in l, x₀ ≤ x i) (hRx : Tendsto (fun i ↦ R i / x i) l atTop) :
    Tendsto (fun i ↦ arcIntegral α θ (x i) (R i) φ₁ φ₂) l (𝓝 0) := by
  rcases eq_or_lt_of_le hφ with rfl | hlt
  · simp [arcIntegral_def, tendsto_const_nhds]
  · have hα0 : 0 < α := zero_lt_one.trans hα1
    obtain ⟨hαθ_ge, hαθ_le, hb_pos, hb_lt⟩ := item3_angle_bounds hα1 hθ
    set b := π / (2 * α) - π / 2 * θ
    set δ := b / 2
    set M := max (π / 2 * (2 - α)) (π / 4 * (3 - α))
    have hαb : α * b = π / 2 - π / 2 * (α * θ) := by simp only [b]; field_simp [hα0.ne']
    have hδ0 : 0 < δ := half_pos hb_pos
    have hδπ : δ < π := by dsimp only [δ]; linarith
    have hφ₂π : φ₂ < π := hφ₂.trans_lt hb_lt
    have hM_nn : 0 ≤ M := le_max_of_le_left (by nlinarith [pi_pos, hα2])
    have hM_lt : M < π / 2 := max_lt (by nlinarith [pi_pos, hα1]) (by nlinarith [pi_pos, hα1])
    have hc₁ : 0 < Real.cos M := Real.cos_pos_of_mem_Ioo ⟨by linarith, hM_lt⟩
    have hs₁ : 0 < min (Real.sin δ) (Real.sin φ₂) := lt_min
      (Real.sin_pos_of_pos_of_lt_pi hδ0 hδπ)
      (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_lt hφ₁ hlt) hφ₂π)
    refine tendsto_arcIntegral_of_cos_split hα0 hφ₁ hφ hδπ.le hc₁ hs₁
      (fun φ hmem ↦ ?_) (fun φ hmem ↦ ?_)
      (fun _ hmem ↦ sin_ge_min_endpoints hδ0.le hmem.1 hmem.2 hφ₂π.le) hR hx₀ hRx
    · have h2 : α * (δ + π / 2 * θ) = π / 4 + π / 4 * (α * θ) := by dsimp only [δ]; linarith [hαb]
      have h1 := mul_le_mul_of_nonneg_left (by linarith [hmem.2] : φ + π / 2 * θ ≤ δ + π / 2 * θ)
        hα0.le
      rw [← Real.cos_abs (α * (φ + π / 2 * θ))]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
        (hM_lt.le.trans (by linarith [pi_pos])) (abs_le.mpr
          ⟨by nlinarith [pi_pos, hα0, hmem.1, hαθ_ge,
                le_max_left (π / 2 * (2 - α)) (π / 4 * (3 - α))],
            by nlinarith [pi_pos, h1, h2, hαθ_le,
                le_max_right (π / 2 * (2 - α)) (π / 4 * (3 - α))]⟩)
    · have h1 := mul_le_mul_of_nonneg_left
        (by linarith [hmem.2, hφ₂] : φ + π / 2 * θ ≤ b + π / 2 * θ) hα0.le
      exact Real.cos_nonneg_of_mem_Icc
        ⟨by nlinarith [pi_pos, hα0, hα1, hδ0, hmem.1, hαθ_ge], by linarith [hαb]⟩

private lemma tendsto_integral_arcMajorant_item3_rpow_growth {ι : Type*} {l : Filter ι}
    {α θ ε : ℝ} (hα1 : 1 < α) (hθ : |θ| ≤ 2 / α - 1) (hε0 : 0 < ε) (hε : ε ≤ π / α)
    {x R : ι → ℝ} (hR : Tendsto R l atTop) (hx : ∀ᶠ i in l, 0 < x i)
    (hRx : Tendsto (fun i ↦ R i / x i) l atTop)
    (hgrowth : Tendsto (fun i ↦ (R i / x i) ^ α / R i) l atTop) :
    Tendsto (fun i ↦ ∫ φ in (-π / (2 * α) - π / 2 * θ + ε)..(π / (2 * α) - π / 2 * θ),
      arcMajorant φ (R i) (x i) α θ) l (𝓝 0) := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  obtain ⟨_, _, hb_pos, hb_lt⟩ := item3_angle_bounds hα1 hθ
  set a := -π / (2 * α) - π / 2 * θ + ε
  set b := π / (2 * α) - π / 2 * θ
  have hba_eq : α * (b - a) = π - α * ε := by simp only [a, b]; field_simp [hα0.ne']; ring
  have hab : a ≤ b := by
    have hε_le : α * ε ≤ π :=
      (mul_le_mul_of_nonneg_left hε hα0.le).trans_eq (mul_div_cancel₀ _ hα0.ne')
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (by linarith) hα0)
  set δ := min (b / 2) (π / (4 * α))
  set m := max a (b - δ)
  have hδ0 : 0 < δ := lt_min (half_pos hb_pos) (div_pos pi_pos (by positivity))
  have hαδ : α * δ ≤ π / 4 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hα0.le).trans_eq (by field_simp [hα0.ne'])
  have hm_le : m ≤ b := max_le hab (by linarith)
  have ham : a ≤ m := le_max_left a (b - δ)
  have ht_right : Tendsto (fun i ↦ (2 * α)⁻¹ * (R i / x i) ^ (1 - α)) l (𝓝 0) := by
    simpa [neg_sub] using
      tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop (sub_pos.mpr hα1)).comp hRx)
  have ht_right_int : Tendsto (fun i ↦ ∫ φ in m..b, arcMajorant φ (R i) (x i) α θ) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_right ?_ ?_
    · filter_upwards [hx, hR.eventually_gt_atTop 0] with i hxi hRi
      exact intervalIntegral.integral_nonneg hm_le fun _ _ ↦ arcMajorant_nonneg hRi.le hxi
    · filter_upwards [hx, hR.eventually_gt_atTop 0, hRx.eventually_gt_atTop 0] with i hxi hRi hRxi
      set K := 2 * α / π * (R i / x i) ^ α
      have hK : 0 < K := by positivity
      have hpt : ∀ φ ∈ Icc m b, arcMajorant φ (R i) (x i) α θ ≤
          R i / (π * x i) * Real.exp (-(K * (b - φ))) := fun φ hφ ↦ by
        have hsin := Real.sin_nonneg_of_nonneg_of_le_pi
          (by linarith [hφ.1, le_max_right a (b - δ), min_le_left (b / 2) (π / (4 * α))])
          (hφ.2.trans hb_lt.le)
        have hjordan : 2 * α / π * (b - φ) ≤ Real.cos (α * (φ + π / 2 * θ)) := by
          rw [show Real.cos (α * (φ + π / 2 * θ)) = Real.sin (α * (b - φ)) by
            rw [← Real.sin_pi_div_two_sub]; congr 1; simp only [b]; field_simp [hα0.ne']; ring]
          exact (Real.mul_le_sin (mul_nonneg hα0.le (sub_nonneg.mpr hφ.2))
            (by nlinarith [pi_pos, hα0, show b - φ ≤ δ by linarith [hφ.1, le_max_right a (b - δ)]])
            ).trans_eq' (by ring)
        rw [arcMajorant_def]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
          (div_nonneg hRi.le (mul_pos pi_pos hxi).le)
        have h2 : K * (b - φ) ≤ (R i / x i) ^ α * Real.cos (α * (φ + π / 2 * θ)) :=
          (show K * (b - φ) = (R i / x i) ^ α * (2 * α / π * (b - φ)) by simp only [K]; ring
            ).trans_le (mul_le_mul_of_nonneg_left hjordan (Real.rpow_nonneg hRxi.le _))
        linarith [neg_nonpos.mpr (mul_nonneg hRi.le hsin)]
      calc ∫ φ in m..b, arcMajorant φ (R i) (x i) α θ
          ≤ R i / (π * x i) * ∫ φ in m..b, Real.exp (-(K * (b - φ))) := by
              rw [← intervalIntegral.integral_const_mul]
              exact intervalIntegral.integral_mono_on hm_le
                ((continuous_arcMajorant (R i) (x i) α θ).intervalIntegrable m b)
                (Continuous.intervalIntegrable (by fun_prop) m b) hpt
        _ ≤ R i / (π * x i) * K⁻¹ := mul_le_mul_of_nonneg_left (integral_exp_neg_sub_right_le hK)
              (div_nonneg hRi.le (mul_pos pi_pos hxi).le)
        _ = (2 * α)⁻¹ * (R i / x i) ^ (1 - α) := by
              simp only [K]; rw [Real.rpow_sub hRxi, Real.rpow_one]
              field_simp [pi_ne_zero, hα0.ne', hRxi.ne', hxi.ne']
  have ht_left : Tendsto (fun i ↦ ∫ φ in a..m, arcMajorant φ (R i) (x i) α θ) l (𝓝 0) := by
    rcases eq_or_lt_of_le ham with h_eq | h_lt
    · simp [← h_eq, tendsto_const_nhds]
    · have hm_eq : m = b - δ := max_eq_right (le_of_not_gt fun hba ↦ by
        have := max_eq_left hba.le; linarith)
      set c₁ := min (Real.cos (-π / 2 + α * ε)) (Real.cos (π / 2 - α * δ))
      have hlt_b : α * ε < π - α * δ := by
        have := mul_lt_mul_of_pos_left (show δ < b - a by linarith [hm_eq]) hα0; linarith
      have hc₁ : 0 < c₁ := lt_min
        (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [hα0, hε0], by linarith [mul_pos hα0 hδ0]⟩)
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by nlinarith [hα0, hδ0]⟩)
      have ht_bd : Tendsto (fun i ↦ (m - a) * (π⁻¹ * ((R i / x i) *
          Real.exp (-(c₁ / 2 * (R i / x i) ^ α))))) l (𝓝 0) := by
        simpa [neg_mul] using tendsto_const_nhds.mul
          (tendsto_const_nhds.mul ((tendsto_self_mul_exp_neg_rpow hα0 (half_pos hc₁)).comp hRx))
      have hrec : Tendsto (fun i ↦ R i / (R i / x i) ^ α) l (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp hgrowth).congr' (Eventually.of_forall fun i ↦ by
          dsimp only [Function.comp_def]; rw [inv_div])
      have hαa : α * (a + π / 2 * θ) = -π / 2 + α * ε := by
        simp only [a]; field_simp [hα0.ne']; ring
      have hαb' : α * (b - δ + π / 2 * θ) = π / 2 - α * δ := by
        simp only [b]; field_simp [hα0.ne']; ring
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_bd ?_ ?_
      · filter_upwards [hx, hR.eventually_gt_atTop 0] with i hxi hRi
        exact intervalIntegral.integral_nonneg ham fun _ _ ↦ arcMajorant_nonneg hRi.le hxi
      · filter_upwards [hx, hR.eventually_gt_atTop 0, hRx.eventually_gt_atTop 0,
          hrec.eventually (ge_mem_nhds (half_pos hc₁))] with i hxi hRi hRxi hrec_i
        have hbd : ∀ φ ∈ Icc a m, arcMajorant φ (R i) (x i) α θ ≤
            π⁻¹ * ((R i / x i) * Real.exp (-(c₁ / 2 * (R i / x i) ^ α))) := fun φ hφ ↦ by
          have harg_ge := mul_le_mul_of_nonneg_left
            (by linarith [hφ.1] : a + π / 2 * θ ≤ φ + π / 2 * θ) hα0.le
          have harg_le := mul_le_mul_of_nonneg_left
            (by linarith [hm_eq, hφ.2] : φ + π / 2 * θ ≤ b - δ + π / 2 * θ) hα0.le
          have hcos : c₁ ≤ Real.cos (α * (φ + π / 2 * θ)) :=
            cos_ge_min_endpoints (a := -π / 2 + α * ε) (b := π / 2 - α * δ)
              (u := α * (φ + π / 2 * θ)) (by nlinarith [hα0, hε0]) (by linarith) (by linarith)
              (by nlinarith [hα0, hδ0])
          have hp := Real.rpow_pos_of_pos hRxi α
          have h1 : -(R i * Real.sin φ) ≤ R i := by nlinarith [hRi.le, Real.neg_one_le_sin φ]
          have h2 : c₁ * (R i / x i) ^ α ≤ (R i / x i) ^ α * Real.cos (α * (φ + π / 2 * θ)) := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left hcos hp.le
          have h3 : R i ≤ c₁ / 2 * (R i / x i) ^ α :=
            calc R i = R i / (R i / x i) ^ α * (R i / x i) ^ α := by field_simp [hp.ne']
              _ ≤ c₁ / 2 * (R i / x i) ^ α := mul_le_mul_of_nonneg_right hrec_i hp.le
          have hexp : Real.exp (-(R i * Real.sin φ) - (R i / x i) ^ α *
              Real.cos (α * (φ + π / 2 * θ))) ≤ Real.exp (-(c₁ / 2 * (R i / x i) ^ α)) :=
            Real.exp_le_exp.mpr (by linarith)
          rw [arcMajorant_def]
          exact (mul_le_mul_of_nonneg_left hexp
            (div_nonneg hRi.le (mul_pos pi_pos hxi).le)).trans_eq (by ring)
        exact (intervalIntegral.integral_mono_on ham
          ((continuous_arcMajorant (R i) (x i) α θ).intervalIntegrable a m)
          intervalIntegrable_const hbd).trans_eq (by simp [smul_eq_mul]; ring)
  simpa only [add_zero] using (ht_left.add ht_right_int).congr' (Eventually.of_forall fun i ↦
    intervalIntegral.integral_add_adjacent_intervals
      ((continuous_arcMajorant (R i) (x i) α θ).intervalIntegrable a m)
      ((continuous_arcMajorant (R i) (x i) α θ).intervalIntegrable m b))

/-- Sharp growth-rate repair on the full symmetric-offset arc
`[-π / (2 * α) - π / 2 * θ + ε, π / (2 * α) - π / 2 * θ]` (`1 < α ≤ 2`, `|θ| ≤ 2 / α - 1`,
`0 < ε ≤ π / α`): `arcIntegral → 0` whenever `R → ∞`, `R / x → ∞`, and `(R / x) ^ α / R → ∞`
with `x > 0` eventually. -/
theorem tendsto_arcIntegral_item3_rpow_growth {ι : Type*} {l : Filter ι} {α θ ε : ℝ}
    (hα1 : 1 < α) (_hα2 : α ≤ 2) (hθ : |θ| ≤ 2 / α - 1) (hε0 : 0 < ε) (hε : ε ≤ π / α)
    {x R : ι → ℝ} (hR : Tendsto R l atTop) (hx : ∀ᶠ i in l, 0 < x i)
    (hRx : Tendsto (fun i ↦ R i / x i) l atTop)
    (hgrowth : Tendsto (fun i ↦ (R i / x i) ^ α / R i) l atTop) :
    Tendsto (fun i ↦ arcIntegral α θ (x i) (R i) (-π / (2 * α) - π / 2 * θ + ε)
      (π / (2 * α) - π / 2 * θ)) l (𝓝 0) := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hab : -π / (2 * α) - π / 2 * θ + ε ≤ π / (2 * α) - π / 2 * θ := by
    have h1 : α * ε ≤ π :=
      (mul_le_mul_of_nonneg_left hε hα0.le).trans_eq (mul_div_cancel₀ _ hα0.ne')
    have h3 : α * (-π / (2 * α) - π / 2 * θ + ε) = -π / 2 - π / 2 * (α * θ) + α * ε := by
      field_simp [hα0.ne']
    have h4 : α * (π / (2 * α) - π / 2 * θ) = π / 2 - π / 2 * (α * θ) := by field_simp [hα0.ne']
    exact le_of_mul_le_mul_left (by linarith) hα0
  refine tendsto_of_norm_le_eventually
    (tendsto_integral_arcMajorant_item3_rpow_growth hα1 hθ hε0 hε hR hx hRx hgrowth) ?_
  filter_upwards [hx, hR.eventually_gt_atTop 0] with i hxi hRi
  exact norm_arcIntegral_le hRi hxi hab

/-- Fixed-`x` corollary for `1 < α ≤ 2`, `|θ| ≤ 2 / α - 1`, and any `φ₁ ≤ φ₂` in
`(-π / (2 * α) - π / 2 * θ, π / (2 * α) - π / 2 * θ]`: `arcIntegral → 0` automatically as
`R → ∞`. -/
theorem tendsto_arcIntegral_item3_fixed_x {ι : Type*} {l : Filter ι} {α θ φ₁ φ₂ x : ℝ}
    (hα1 : 1 < α) (_hα2 : α ≤ 2) (hθ : |θ| ≤ 2 / α - 1) (hx : 0 < x)
    (hφ₁ : -π / (2 * α) - π / 2 * θ < φ₁) (hφ : φ₁ ≤ φ₂)
    (hφ₂ : φ₂ ≤ π / (2 * α) - π / 2 * θ) {R : ι → ℝ} (hR : Tendsto R l atTop) :
    Tendsto (fun i ↦ arcIntegral α θ x (R i) φ₁ φ₂) l (𝓝 0) := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  set ε : ℝ := φ₁ - (-π / (2 * α) - π / 2 * θ)
  have hε : ε ≤ π / α := by
    have h3 : π / (2 * α) - π / 2 * θ - (-π / (2 * α) - π / 2 * θ) = π / α := by
      field_simp [hα0.ne']; ring
    have : φ₁ ≤ π / (2 * α) - π / 2 * θ := hφ.trans hφ₂
    dsimp only [ε]; linarith
  have hgrowth : Tendsto (fun i ↦ (R i / x) ^ α / R i) l atTop := by
    refine (((tendsto_rpow_atTop (sub_pos.mpr hα1)).const_mul_atTop
      (Real.rpow_pos_of_pos hx (-α))).comp hR).congr' ?_
    filter_upwards [hR.eventually_gt_atTop 0] with i hRi
    dsimp only [Function.comp_def]
    rw [Real.div_rpow hRi.le hx.le, Real.rpow_neg hx.le, Real.rpow_sub hRi, Real.rpow_one]; ring
  have hm := tendsto_integral_arcMajorant_item3_rpow_growth hα1 hθ (sub_pos.mpr hφ₁) hε hR
    (Eventually.of_forall fun _ ↦ hx) (hR.atTop_div_const hx) hgrowth
  rw [show -π / (2 * α) - π / 2 * θ + ε = φ₁ by simp only [ε]; ring] at hm
  refine tendsto_of_norm_le_eventually hm ?_
  filter_upwards [hR.eventually_gt_atTop 0] with i hRi
  refine (norm_arcIntegral_le hRi hx hφ).trans ?_
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((continuous_arcMajorant (R i) x α θ).intervalIntegrable φ₁ φ₂)
    ((continuous_arcMajorant (R i) x α θ).intervalIntegrable φ₂ (π / (2 * α) - π / 2 * θ))]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hφ₂
    fun _ _ ↦ arcMajorant_nonneg hRi.le hx)

/-! ### Bounded ratio, vanishing ratio, and small-radius regimes (`0 < α ≤ 2`) -/

private lemma tendsto_arcIntegral_of_sin_ge_exp {ι : Type*} {l : Filter ι} {α θ φ₁ φ₂ s : ℝ}
    (hα0 : 0 < α) (hφ : φ₁ ≤ φ₂) {x R : ι → ℝ} (hpos : ∀ᶠ i in l, 0 < R i ∧ 0 < x i)
    (hsin : ∀ φ ∈ Icc φ₁ φ₂, s ≤ Real.sin φ) (hRx : Tendsto (fun i ↦ R i / x i) l (𝓝 0))
    (hRs : Tendsto (fun i ↦ -(R i * s)) l (𝓝 0)) :
    Tendsto (fun i ↦ arcIntegral α θ (x i) (R i) φ₁ φ₂) l (𝓝 0) := by
  have hlim : Tendsto (fun i ↦ (φ₂ - φ₁) / π *
      ((R i / x i) * Real.exp (-(R i * s) + (R i / x i) ^ α))) l (𝓝 0) := by
    have hpow : Tendsto (fun i ↦ (R i / x i) ^ α) l (𝓝 0) := by
      simpa [Real.zero_rpow hα0.ne'] using (hRx.rpow_const (Or.inr hα0.le))
    have hexp : Tendsto (fun i ↦ Real.exp (-(R i * s) + (R i / x i) ^ α)) l (𝓝 1) := by
      simpa [Function.comp_def, add_zero, Real.exp_zero] using
        (Real.continuous_exp.tendsto 0).comp (by simpa using hRs.add hpow)
    simpa [mul_zero] using tendsto_const_nhds.mul (hRx.mul hexp)
  refine tendsto_of_norm_le_eventually hlim ?_
  filter_upwards [hpos] with i ⟨hRi, hxi⟩
  exact (norm_arcIntegral_le_const_mul hRi hxi hφ fun φ hmem ↦
    arcMajorant_le_of_sin_ge hRi.le hxi (hsin φ hmem)).trans_eq (by ring)

/-- Circular-arc vanishing for `0 < α ≤ 2`, `0 < ε < π / 2` on `[ε, π - ε]` when `R → ∞` and
`c₁ ≤ R / x ≤ c₂` eventually with `0 < c₁`. -/
theorem tendsto_arcIntegral_item4 {ι : Type*} {l : Filter ι} {α θ ε c₁ c₂ : ℝ} (hα0 : 0 < α)
    (_hα2 : α ≤ 2) (hε0 : 0 < ε) (hε2 : ε < π / 2) (hc₁ : 0 < c₁) {x R : ι → ℝ}
    (hR : Tendsto R l atTop) (hratio : ∀ᶠ i in l, c₁ ≤ R i / x i ∧ R i / x i ≤ c₂) :
    Tendsto (fun i ↦ arcIntegral α θ (x i) (R i) ε (π - ε)) l (𝓝 0) := by
  set M := max c₂ 0
  have hs : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith [pi_pos])
  have hlim : Tendsto (fun i ↦ (π - 2 * ε) * (M / π * Real.exp (-(R i * Real.sin ε) + M ^ α)))
      l (𝓝 0) := by
    have hexp : Tendsto (fun r : ℝ ↦ Real.exp (-Real.sin ε * r + M ^ α)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hs)).atBot_add tendsto_const_nhds)
    simpa [mul_zero, mul_comm (Real.sin ε), neg_mul] using
      ((hexp.comp hR).const_mul (M / π)).const_mul (π - 2 * ε)
  refine tendsto_of_norm_le_eventually hlim ?_
  filter_upwards [hratio, hR.eventually_gt_atTop 0] with i hi hRi
  have hxi_pos : 0 < x i := by
    by_contra hxle; push Not at hxle
    linarith [div_nonpos_of_nonneg_of_nonpos hRi.le hxle, hi.1]
  have hbd : ∀ φ ∈ Icc ε (π - ε), arcMajorant φ (R i) (x i) α θ ≤
      M / π * Real.exp (-(R i * Real.sin ε) + M ^ α) := fun φ hφ ↦ by
    have hsin : Real.sin ε ≤ Real.sin φ := by
      have hm := sin_ge_min_endpoints hε0.le hφ.1 hφ.2 (by linarith)
      rwa [Real.sin_pi_sub, min_self] at hm
    have hiM : R i / x i ≤ M := hi.2.trans (le_max_left _ _)
    have hpref : R i / (π * x i) ≤ M / π := by
      rw [show R i / (π * x i) = R i / x i / π by ring]
      exact div_le_div_of_nonneg_right hiM pi_pos.le
    have hpow : (R i / x i) ^ α ≤ M ^ α := Real.rpow_le_rpow (hc₁.le.trans hi.1) hiM hα0.le
    exact (arcMajorant_le_of_sin_ge hRi.le hxi_pos hsin).trans
      (mul_le_mul hpref ((Real.exp_le_exp (y := -(R i * Real.sin ε) + M ^ α)).mpr (by linarith))
        (Real.exp_pos _).le (div_nonneg (le_max_right c₂ 0) pi_pos.le))
  exact (norm_arcIntegral_le_const_mul hRi hxi_pos (by linarith) hbd).trans_eq (by ring)

/-- Circular-arc vanishing on `[0, π]` for `0 < α ≤ 2` when `0 < R, 0 < x` eventually and
`R / x → 0`. -/
theorem tendsto_arcIntegral_item5 {ι : Type*} {l : Filter ι} {α θ : ℝ} (hα0 : 0 < α)
    (_hα2 : α ≤ 2) {x R : ι → ℝ} (hpos : ∀ᶠ i in l, 0 < R i ∧ 0 < x i)
    (hRx : Tendsto (fun i ↦ R i / x i) l (𝓝 0)) :
    Tendsto (fun i ↦ arcIntegral α θ (x i) (R i) 0 π) l (𝓝 0) :=
  tendsto_arcIntegral_of_sin_ge_exp hα0 pi_pos.le hpos
    (fun _ hφ ↦ Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2) hRx
    (by simpa [mul_zero, neg_zero] using tendsto_const_nhds (x := (0 : ℝ)))

/-- Circular-arc vanishing on any subarc `[φ₁, φ₂] ⊆ [-π, π]` for `0 < α ≤ 2` when
`0 < R, 0 < x` eventually, `R → 0`, and `R / x → 0`. -/
theorem tendsto_arcIntegral_item6_of_mem_Icc {ι : Type*} {l : Filter ι} {α θ φ₁ φ₂ : ℝ}
    (hα0 : 0 < α) (_hα2 : α ≤ 2) (_hφ₁ : -π ≤ φ₁) (hφ : φ₁ ≤ φ₂) (_hφ₂ : φ₂ ≤ π) {x R : ι → ℝ}
    (hpos : ∀ᶠ i in l, 0 < R i ∧ 0 < x i) (hR : Tendsto R l (𝓝 0))
    (hRx : Tendsto (fun i ↦ R i / x i) l (𝓝 0)) :
    Tendsto (fun i ↦ arcIntegral α θ (x i) (R i) φ₁ φ₂) l (𝓝 0) :=
  tendsto_arcIntegral_of_sin_ge_exp hα0 hφ hpos (fun φ _ ↦ Real.neg_one_le_sin φ) hRx
    (by simpa [mul_neg_one, neg_neg] using hR)

/-- Full-circle arc vanishing on `[-π, π]` for `0 < α ≤ 2` when `0 < R, 0 < x` eventually,
`R → 0`, and `R / x → 0`. -/
theorem tendsto_arcIntegral_item6_of_div {ι : Type*} {l : Filter ι} {α θ : ℝ} (hα0 : 0 < α)
    (hα2 : α ≤ 2) {x R : ι → ℝ} (hpos : ∀ᶠ i in l, 0 < R i ∧ 0 < x i) (hR : Tendsto R l (𝓝 0))
    (hRx : Tendsto (fun i ↦ R i / x i) l (𝓝 0)) :
    Tendsto (fun i ↦ arcIntegral α θ (x i) (R i) (-π) π) l (𝓝 0) :=
  tendsto_arcIntegral_item6_of_mem_Icc hα0 hα2 le_rfl (by linarith [pi_pos]) le_rfl hpos hR hRx

/-- Full-circle arc vanishing on `[-π, π]` for `0 < α ≤ 2` when `0 < R, 0 < x` eventually,
`R → 0`, and `x ≥ x₀ > 0` eventually. -/
theorem tendsto_arcIntegral_item6 {ι : Type*} {l : Filter ι} {α θ : ℝ} (hα0 : 0 < α)
    (hα2 : α ≤ 2) {x R : ι → ℝ} (hpos : ∀ᶠ i in l, 0 < R i ∧ 0 < x i) (hR : Tendsto R l (𝓝 0))
    (hx₀ : ∃ x₀ > 0, ∀ᶠ i in l, x₀ ≤ x i) :
    Tendsto (fun i ↦ arcIntegral α θ (x i) (R i) (-π) π) l (𝓝 0) := by
  rcases hx₀ with ⟨x₀, hx₀_pos, hx₀_ev⟩
  have hRx : Tendsto (fun i ↦ R i / x i) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa [zero_div] using hR.div_const x₀) ?_ ?_
    · filter_upwards [hpos] with i ⟨hRi, hxi⟩; exact div_nonneg hRi.le hxi.le
    · filter_upwards [hpos, hx₀_ev] with i ⟨hRi, _⟩ hxi
      exact div_le_div_of_nonneg_left hRi.le hx₀_pos hxi
  exact tendsto_arcIntegral_item6_of_div hα0 hα2 hpos hR hRx

end Papers.arxiv_2303_03016

end
