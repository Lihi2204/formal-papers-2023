module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghna Sharma, Naveen Kumar Jain, Sushil
   Kumar, "Constrained Radius Estimates Of Certain Analytic Functions", arXiv:2305.16210,
   https://arxiv.org/abs/2305.16210. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16210.Theorem1

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Boundary Rigidity, Non-Vacuity, and Refutation of Theorem 1 Left-Boundary Sharpness

Carathéodory boundary rigidity (`‖b‖ = 1`) via Schwarz's lemma and the maximum modulus principle,
explicit class characterizations on the unit disc at the boundary points `b = -1` for `InClassK1`,
`(b, c) = (0, 1)` for `InClassK2`, and `(b, c) = (1 / 3, 1)` for `InClassK3`, standing
non-vacuity witnesses, Cayley real-part helpers, and formal disproofs under standard Lean axioms of
the `"All estimates are sharp."` claim in Theorem 1 (`L259`) at `b = -1` for all six left-boundary
subclasses (`parabolicKernel`, `starlikeOrderKernel α` for `α ∈ [0, 1)`, `exponentialKernel`,
`cardioidKernel`, `luneKernel`, and `rationalStarKernel`). The interior Theorem 1(ii) refutation at
`b = -1 / 2`, `α = 0` lives in `Papers/arxiv_2305_16210/Theorem1Interior.lean`.

## Main declarations

- Boundary rigidity and class collapse: `inClassK1_neg_one_logDerivNormalized_eq`,
  `inClassK2_zero_one_logDerivNormalized_eq`, `inClassK3_one_third_one_logDerivNormalized_eq`.
- Standing non-vacuity witnesses: `inClassK1_nonempty_neg_one`, `inClassK1_nonempty_neg_half`,
  `inClassK2_nonempty_zero_one`, `inClassK3_nonempty_one_third_one`.
- Cayley transform real-part estimates: `cayley_re_eq_one_sub_norm_pow_four_div`,
  `cayley_re_ge_one_sub_sq_div`.
- Theorem 1 left-boundary refutations (`b = -1`):
  `thm1RadiusParabolic_lt_starlikeRadius_neg_one`,
  `thm1RadiusStarlikeOrder_lt_starlikeRadius_neg_one`,
  `thm1RadiusExponential_lt_starlikeRadius_neg_one`,
  `thm1RadiusCardioid_lt_starlikeRadius_neg_one`,
  `thm1RadiusLune_lt_starlikeRadius_neg_one`,
  `thm1RadiusRational_lt_starlikeRadius_neg_one`, plus `not_forall_thm1_*_sharp`.

## Source correspondence

In `2022-RadiusEstimates-Meghna.tex` (`arXiv:2305.16210`):

- Theorem 1 (`\label{Theorem 1}`, `L198-260`, specifically `"All estimates are sharp."` at `L259`,
  items `(i)`, `(ii)`, `(iv)`, `(v)`, `(vii)`, `(viii)`, and `Figure 1` at `L330-344`). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2305_16210

open Complex Filter Metric PaperLib.Complex Set Topology

/-! ### Carathéodory boundary rigidity and class collapse -/

section BoundaryRigidity

private lemma isSchwarzMap_dslope_const_of_norm_deriv_eq {ω : ℂ → ℂ} {b : ℂ} (hω : IsSchwarzMap ω)
    (hd : deriv ω 0 = b) (hb : ‖b‖ = 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope ω 0 z = b ∧ deriv (dslope ω 0) z = 0 ∧ ω z = b * z := by
  let ψ : ℂ → ℂ := dslope ω 0
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hω.differentiableOn
  have hψ0 : ψ 0 = b := (dslope_same ω 0).trans hd
  have hismax : IsMaxOn (norm ∘ ψ) (Metric.ball 0 1) 0 := fun w hw ↦ by
    simp only [Function.comp_apply, hψ0, hb]
    exact hω.norm_dslope_le_one hw
  have hconst : EqOn ψ (Function.const ℂ (ψ 0)) (Metric.ball 0 1) :=
    eq_const_of_exists_max hψ_diff (mem_ball_self one_pos) hismax
  have hψz : ψ z = b := (hconst hz).trans hψ0
  have hψ'z : deriv ψ z = 0 := by
    rw [(hconst.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]
    exact deriv_const z (ψ 0)
  have hωz : ω z = b * z := by
    have h := sub_smul_dslope ω 0 z
    rw [sub_zero, smul_eq_mul, hω.map_zero, sub_zero] at h
    dsimp only [ψ] at hψz; rw [← h, hψz, mul_comm]
  exact ⟨hψz, hψ'z, hωz⟩

private lemma isNormalizedCaratheodory_eq_of_norm_deriv_eq {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) {b : ℂ} (hderiv : deriv p 0 = 2 * b) (hb : ‖b‖ = 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    p z = (1 + b * z) / (1 - b * z) ∧
      z * deriv p z / p z = 2 * b * z / (1 - (b * z) ^ 2) := by
  have hp0 : IsCaratheodoryOrder 0 p :=
    isCaratheodoryOrder_zero_iff_isNormalizedCaratheodory.mpr hp
  obtain ⟨ω, hω, hω_d0, hp_eq⟩ := hp0.exists_schwarzMap
  have hω0 : deriv ω 0 = b := by
    rw [hω_d0, hderiv]
    push_cast
    ring
  have hrig : ∀ w ∈ Metric.ball (0 : ℂ) 1, ω w = b * w :=
    fun w hw ↦ (isSchwarzMap_dslope_const_of_norm_deriv_eq hω hω0 hb hw).2.2
  have hbz_norm : ‖b * z‖ < 1 := by
    rw [norm_mul, hb, one_mul]
    exact mem_ball_zero_iff.mp hz
  have h1m : 1 - b * z ≠ 0 := (isUnit_one_sub_of_norm_lt_one hbz_norm).ne_zero
  have h1p : 1 + b * z ≠ 0 := by
    have hneg : ‖-(b * z)‖ < 1 := by simpa [norm_neg] using hbz_norm
    simpa [sub_neg_eq_add] using (isUnit_one_sub_of_norm_lt_one hneg).ne_zero
  have hp_ball : ∀ w ∈ Metric.ball (0 : ℂ) 1, p w = (1 + b * w) / (1 - b * w) := by
    intro w hw
    simpa [hrig w hw] using hp_eq w hw
  have hev : p =ᶠ[𝓝 z] fun w ↦ (1 + b * w) / (1 - b * w) :=
    eventually_of_mem (isOpen_ball.mem_nhds hz) hp_ball
  have hnum : HasDerivAt (fun w ↦ 1 + b * w) b z := by
    simpa using ((hasDerivAt_id' z).const_mul b).const_add 1
  have hden : HasDerivAt (fun w ↦ 1 - b * w) (-b) z := by
    simpa using ((hasDerivAt_id' z).const_mul b).const_sub 1
  have hdiv : HasDerivAt (fun w ↦ (1 + b * w) / (1 - b * w))
      ((b * (1 - b * z) - (1 + b * z) * (-b)) / (1 - b * z) ^ 2) z :=
    hnum.fun_div hden h1m
  have hpd : deriv p z = (b * (1 - b * z) - (1 + b * z) * (-b)) / (1 - b * z) ^ 2 := by
    rw [hev.deriv_eq, hdiv.deriv]
  refine ⟨hp_ball z hz, ?_⟩
  rw [hpd, hp_ball z hz]
  field_simp [h1m, h1p]
  ring

private lemma isCaratheodoryOrder_half_eq_of_deriv_eq {p : ℂ → ℂ}
    (hp : IsCaratheodoryOrder (1 / 2) p) (hderiv : deriv p 0 = 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    p z = 1 / (1 - z) ∧ z * deriv p z / p z = z / (1 - z) := by
  obtain ⟨ω, hω, hω_d0, hp_eq⟩ := hp.exists_schwarzMap
  have hω0 : deriv ω 0 = 1 := by
    rw [hω_d0, hderiv]
    norm_num
  have hrig : ∀ w ∈ Metric.ball (0 : ℂ) 1, ω w = w := fun w hw ↦ by
    simpa using (isSchwarzMap_dslope_const_of_norm_deriv_eq hω hω0 norm_one hw).2.2
  have h1z : 1 - z ≠ 0 :=
    (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz)).ne_zero
  have hp_ball : ∀ w ∈ Metric.ball (0 : ℂ) 1, p w = 1 / (1 - w) := fun w hw ↦ by
    have h := hp_eq w hw
    rw [hrig w hw, show ((1 - 2 * (1 / 2 : ℝ) : ℝ) : ℂ) = 0 by norm_num, zero_mul, add_zero] at h
    exact h
  have hev : p =ᶠ[𝓝 z] fun w ↦ 1 / (1 - w) :=
    eventually_of_mem (isOpen_ball.mem_nhds hz) hp_ball
  have hden : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
    simpa using (hasDerivAt_id' z).const_sub 1
  have hdiv : HasDerivAt (fun w : ℂ ↦ 1 / (1 - w)) (1 / (1 - z) ^ 2) z := by
    simpa using ((hasDerivAt_const z (1 : ℂ)).fun_div hden h1z)
  have hpd : deriv p z = 1 / (1 - z) ^ 2 := by
    rw [hev.deriv_eq, hdiv.deriv]
  refine ⟨hp_ball z hz, ?_⟩
  rw [hpd, hp_ball z hz]
  field_simp [h1z]

/-- Every `f ∈ InClassK1 (-1)` collapses uniquely on `Metric.ball (0 : ℂ) 1` to
`z ↦ z / (1 + z) ^ 2`, with `logDerivNormalized f z = (1 - z) / (1 + z)`. -/
theorem inClassK1_neg_one_logDerivNormalized_eq {f : ℂ → ℂ} (hf : InClassK1 (-1) f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    logDerivNormalized f z = (1 - z) / (1 + z) := by
  obtain ⟨hp, hderiv⟩ := hf.isNormalizedCaratheodory
  have hder : deriv (fun w ↦ dslope f 0 w * (1 - w ^ 2)) 0 = 2 * (-1 : ℂ) := hderiv
  have hrig := isNormalizedCaratheodory_eq_of_norm_deriv_eq hp hder (by norm_num) hz
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1pz : 1 + z ≠ 0 := by
    have hneg : ‖-z‖ < 1 := by simpa [norm_neg] using hz1
    simpa [sub_neg_eq_add] using (isUnit_one_sub_of_norm_lt_one hneg).ne_zero
  have h1mz : 1 - z ≠ 0 := (isUnit_one_sub_of_norm_lt_one hz1).ne_zero
  have h1z2 : 1 - z ^ 2 ≠ 0 := one_sub_sq_ne_zero hz
  rw [hf.logDerivNormalized_eq hz, hrig.2]
  field_simp [h1pz, h1mz, h1z2]
  ring

/-- Every `f ∈ InClassK2 0 1` collapses uniquely on `Metric.ball (0 : ℂ) 1` to
`z ↦ z / (1 - z ^ 2)`, with `logDerivNormalized f z = (1 + z ^ 2) / (1 - z ^ 2)`. -/
theorem inClassK2_zero_one_logDerivNormalized_eq {f : ℂ → ℂ} (hf : InClassK2 0 1 f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    logDerivNormalized f z = (1 + z ^ 2) / (1 - z ^ 2) := by
  obtain ⟨p₁, p₂, hp₁, hp₂, hp₁_d, hp₂_d, -, -, hlog⟩ := hf.exists_caratheodory
  have hp₁_der : deriv p₁ 0 = 2 * (-1 : ℂ) := by rw [hp₁_d]; ring
  have hp₂_der : deriv p₂ 0 = 2 * (1 : ℂ) := hp₂_d
  have h1 := (isNormalizedCaratheodory_eq_of_norm_deriv_eq hp₁ hp₁_der (by norm_num) hz).2
  have h2 := (isNormalizedCaratheodory_eq_of_norm_deriv_eq hp₂ hp₂_der (by norm_num) hz).2
  have h1z2 : 1 - z ^ 2 ≠ 0 := one_sub_sq_ne_zero hz
  rw [hlog z hz, h1, h2]
  field_simp [h1z2]
  ring

/-- Every `f ∈ InClassK3 (1 / 3) 1` collapses uniquely on `Metric.ball (0 : ℂ) 1` to
`z ↦ z / (1 - z)`, with `logDerivNormalized f z = 1 / (1 - z)`. -/
theorem inClassK3_one_third_one_logDerivNormalized_eq {f : ℂ → ℂ} (hf : InClassK3 (1 / 3) 1 f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    logDerivNormalized f z = 1 / (1 - z) := by
  obtain ⟨p₁, p₂, hp₁, hp₂, hp₁_d, hp₂_d, -, -, hlog⟩ := hf.exists_caratheodory
  have hp₁_der : deriv p₁ 0 = 2 * (1 : ℂ) := hp₁_d
  have hp₂_der : deriv p₂ 0 = 1 := by rw [hp₂_d]; ring
  have h1 := (isNormalizedCaratheodory_eq_of_norm_deriv_eq hp₁ hp₁_der (by norm_num) hz).2
  have h2 := (isCaratheodoryOrder_half_eq_of_deriv_eq hp₂ hp₂_der hz).2
  have h1mz : 1 - z ≠ 0 := (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz)).ne_zero
  have h1z2 : 1 - z ^ 2 ≠ 0 := one_sub_sq_ne_zero hz
  rw [hlog z hz, h1, h2]
  field_simp [h1mz, h1z2]
  ring

end BoundaryRigidity

/-! ### Standing non-vacuity witnesses and Cayley transform real-part estimates -/

section NonVacuityAndCayley

/-- Standing non-vacuity: `InClassK1 (-1)` is non-empty (with `‖(-1 : ℂ)‖ ≤ 1`). -/
theorem inClassK1_nonempty_neg_one : ∃ f : ℂ → ℂ, InClassK1 (-1) f :=
  nonempty_inClassK1 (by norm_num)

/-- Standing non-vacuity: `InClassK1 (-1 / 2)` is non-empty (with `‖(-1 / 2 : ℂ)‖ ≤ 1`). -/
theorem inClassK1_nonempty_neg_half : ∃ f : ℂ → ℂ, InClassK1 (-1 / 2) f :=
  nonempty_inClassK1 (by norm_num)

/-- Standing non-vacuity: `InClassK2 0 1` is non-empty (with `‖(0 : ℂ)‖ ≤ 1`, `‖(1 : ℂ)‖ ≤ 1`,
and `‖4 * (0 : ℂ) - 2 * 1‖ ≤ 2`). -/
theorem inClassK2_nonempty_zero_one : ∃ f : ℂ → ℂ, InClassK2 0 1 f :=
  nonempty_inClassK2 (by norm_num) (by norm_num)

/-- Standing non-vacuity: `InClassK3 (1 / 3) 1` is non-empty (with `‖(1 / 3 : ℂ)‖ ≤ 1`,
`‖(1 : ℂ)‖ ≤ 1`, and `‖2 * (1 : ℂ) - 3 * (1 / 3)‖ ≤ 1`). -/
theorem inClassK3_nonempty_one_third_one : ∃ f : ℂ → ℂ, InClassK3 (1 / 3) 1 f :=
  nonempty_inClassK3 (by norm_num) (by norm_num)

/-- Exact real part and denominator norm identity for `(1 + z ^ 2) / (1 - z ^ 2)`. -/
theorem cayley_re_eq_one_sub_norm_pow_four_div (z : ℂ) (hz : 1 - z ^ 2 ≠ 0) :
    ((1 + z ^ 2) / (1 - z ^ 2)).re = (1 - ‖z‖ ^ 4) / ‖1 - z ^ 2‖ ^ 2 ∧
      ‖1 - z ^ 2‖ ^ 2 = (1 + ‖z‖ ^ 2) ^ 2 - 4 * z.re ^ 2 := by
  have hzn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, normSq_apply]; ring
  have hzn4 : ‖z‖ ^ 4 = (z.re ^ 2 + z.im ^ 2) ^ 2 := by rw [← hzn]; ring
  have h1z2 : normSq (1 - z ^ 2) ≠ 0 := (normSq_pos.mpr hz).ne'
  have hnorm_sq : ‖1 - z ^ 2‖ ^ 2 = (1 + ‖z‖ ^ 2) ^ 2 - 4 * z.re ^ 2 := by
    rw [Complex.sq_norm, normSq_apply, hzn]
    simp only [sub_re, one_re, sub_im, one_im, sq, mul_re, mul_im]
    ring
  have hre : ((1 + z ^ 2) / (1 - z ^ 2)).re = (1 - ‖z‖ ^ 4) / ‖1 - z ^ 2‖ ^ 2 := by
    rw [div_re, Complex.sq_norm, hzn4]
    simp only [normSq_apply, add_re, sub_re, add_im, sub_im, one_re, one_im, sq, mul_re, mul_im]
    rw [normSq_apply] at h1z2
    simp only [sub_re, one_re, sub_im, one_im, sq, mul_re, mul_im] at h1z2
    field_simp [h1z2]
    ring
  exact ⟨hre, hnorm_sq⟩

/-- Lower bound `((1 + z ^ 2) / (1 - z ^ 2)).re ≥ (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2)` on the open
unit disc `Metric.ball 0 1`. -/
theorem cayley_re_ge_one_sub_sq_div {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) ≤ ((1 + z ^ 2) / (1 - z ^ 2)).re := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z2 : 1 - z ^ 2 ≠ 0 := one_sub_sq_ne_zero hz
  obtain ⟨hre, hnorm_sq⟩ := cayley_re_eq_one_sub_norm_pow_four_div z h1z2
  have hnorm_le : ‖1 - z ^ 2‖ ^ 2 ≤ (1 + ‖z‖ ^ 2) ^ 2 := by
    rw [hnorm_sq]; nlinarith [sq_nonneg z.re]
  have hpos : 0 < ‖1 - z ^ 2‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1z2)
  have h1mz2 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rw [hre, div_le_div_iff₀ (by positivity) hpos,
    show 1 - ‖z‖ ^ 4 = (1 - ‖z‖ ^ 2) * (1 + ‖z‖ ^ 2) by ring]
  nlinarith

end NonVacuityAndCayley

/-! ### Theorem 1 left-boundary refutations (`b = -1`) -/

section Theorem1NegOne

private lemma norm_one_sub_div_one_add_sub_lt {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r) :
    ‖(1 - z) / (1 + z) - (((1 + r ^ 2) / (1 - r ^ 2) : ℝ) : ℂ)‖ < 2 * r / (1 - r ^ 2) := by
  have hz_lt : ‖z‖ < r := mem_ball_zero_iff.mp hz
  have hz1 : ‖z‖ < 1 := hz_lt.trans hr1
  have h1pz : 1 + z ≠ 0 := by
    have hneg : ‖-z‖ < 1 := by simpa [norm_neg] using hz1
    simpa [sub_neg_eq_add] using (isUnit_one_sub_of_norm_lt_one hneg).ne_zero
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have h1r2_ne' : (1 : ℂ) - (r : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h1r2_pos.ne'
  have hdiff : (1 - z) / (1 + z) - (((1 + r ^ 2) / (1 - r ^ 2) : ℝ) : ℂ) =
      (-2 * ((r ^ 2 : ℝ) : ℂ) - 2 * z) / ((1 + z) * ((1 - r ^ 2 : ℝ) : ℂ)) := by
    have hcast : (((1 + r ^ 2) / (1 - r ^ 2) : ℝ) : ℂ) = (1 + (r : ℂ) ^ 2) / (1 - (r : ℂ) ^ 2) := by
      push_cast; rfl
    rw [hcast, div_sub_div _ _ h1pz h1r2_ne']
    push_cast
    rw [div_eq_div_iff (mul_ne_zero h1pz h1r2_ne') (mul_ne_zero h1pz h1r2_ne')]
    ring
  have hzn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, normSq_apply]; ring
  have hnum_sq : ‖-2 * ((r ^ 2 : ℝ) : ℂ) - 2 * z‖ ^ 2 < (2 * r * ‖1 + z‖) ^ 2 := by
    have hL : ‖-2 * ((r ^ 2 : ℝ) : ℂ) - 2 * z‖ ^ 2 =
        4 * (r ^ 4 + 2 * r ^ 2 * z.re + ‖z‖ ^ 2) := by
      rw [Complex.sq_norm, normSq_apply, hzn]
      simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im]
      norm_num
      ring
    have hR : (2 * r * ‖1 + z‖) ^ 2 = 4 * r ^ 2 * (1 + 2 * z.re + ‖z‖ ^ 2) := by
      rw [mul_pow, Complex.sq_norm, normSq_apply, hzn]
      simp only [add_re, one_re, add_im, one_im, zero_add]
      ring
    have hsq_lt : ‖z‖ ^ 2 < r ^ 2 := sq_lt_sq' (by linarith [norm_nonneg z]) hz_lt
    nlinarith
  have hnum : ‖-2 * ((r ^ 2 : ℝ) : ℂ) - 2 * z‖ < 2 * r * ‖1 + z‖ :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) hnum_sq
  have hden_pos : 0 < ‖1 + z‖ * (1 - r ^ 2) := mul_pos (norm_pos_iff.mpr h1pz) h1r2_pos
  rw [hdiff, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1r2_pos.le]
  calc ‖-2 * ((r ^ 2 : ℝ) : ℂ) - 2 * z‖ / (‖1 + z‖ * (1 - r ^ 2))
      < (2 * r * ‖1 + z‖) / (‖1 + z‖ * (1 - r ^ 2)) := div_lt_div_of_pos_right hnum hden_pos
    _ = 2 * r / (1 - r ^ 2) := by
        have h1n : ‖1 + z‖ ≠ 0 := norm_ne_zero_iff.mpr h1pz
        field_simp [h1n, h1r2_pos.ne']

private lemma le_starlikeRadius_neg_one_of_mapsTo {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hφ_inj : InjOn φ (Metric.ball 0 1)) (hφ0 : φ 0 = 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hmap : ∀ z ∈ Metric.ball (0 : ℂ) r, (1 - z) / (1 + z) ∈ φ '' Metric.ball 0 1) :
    r ≤ starlikeRadius φ {f | InClassK1 (-1) f} := by
  refine le_starlikeRadius_of_forall hr0 hr1 fun f hf ↦ ?_
  refine (isMaMindaStarlikeOnBall_iff_mapsTo hφ_diff hφ_inj hφ0).mpr
    ⟨hr0, hr1, hf.isNormalizedAnalytic,
     fun z hz ↦ hf.dslope_ne_zero (ball_subset_ball hr1 hz), fun z hz ↦ ?_⟩
  rw [inClassK1_neg_one_logDerivNormalized_eq hf (ball_subset_ball hr1 hz)]
  exact hmap z hz

private lemma thm1_pos_neg_lt {P : ℝ → ℝ} (hcont : Continuous P) (h0 : 0 < P 0)
    (h1 : P 1 < 0) {r : ℝ} (hr0 : 0 ≤ r) (hPr : P r < 0) :
    smallestRootInUnitInterval P < r := by
  have hle := smallestRootInUnitInterval_le_of_nonpos hcont.continuousOn h0 hr0 hPr.le
  have hz := smallestRootInUnitInterval_eq_zero_of_pos_neg hcont.continuousOn h0 h1
  exact lt_of_le_of_ne hle fun heq ↦ by rw [heq] at hz; linarith

private lemma thm1_neg_pos_lt {P : ℝ → ℝ} (hcont : Continuous P) (h0 : P 0 < 0)
    (h1 : 0 < P 1) {r : ℝ} (hr0 : 0 ≤ r) (hPr : 0 < P r) :
    smallestRootInUnitInterval P < r := by
  have hle := smallestRootInUnitInterval_le_of_nonneg hcont.continuousOn h0 hr0 hPr.le
  have hz := smallestRootInUnitInterval_eq_zero hcont.continuousOn h0 h1
  exact lt_of_le_of_ne hle fun heq ↦ by rw [heq] at hz; linarith

private lemma thm1_neg_one_three_tenths_lt {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hφ_inj : InjOn φ (Metric.ball 0 1)) (hφ0 : φ 0 = 1)
    (hdisc : ∀ w : ℂ, ‖w - ((109 / 91 : ℝ) : ℂ)‖ < 60 / 91 → w ∈ φ '' Metric.ball 0 1) :
    (3 / 10 : ℝ) ≤ starlikeRadius φ {f | InClassK1 (-1) f} :=
  le_starlikeRadius_neg_one_of_mapsTo hφ_diff hφ_inj hφ0 (by norm_num) (by norm_num)
    fun z hz ↦ hdisc _ <| by
      have hb := norm_one_sub_div_one_add_sub_lt (r := 3 / 10) (by norm_num) (by norm_num) hz
      rwa [show (1 + (3 / 10 : ℝ) ^ 2) / (1 - (3 / 10) ^ 2) = 109 / 91 by norm_num,
        show 2 * (3 / 10 : ℝ) / (1 - (3 / 10) ^ 2) = 60 / 91 by norm_num] at hb

/-- **Theorem 1(i) refutation (`b = -1`):** `thm1RadiusParabolic 2` is strictly smaller than the
`S*_P` radius of `InClassK1 (-1)`. -/
theorem thm1RadiusParabolic_lt_starlikeRadius_neg_one :
    thm1RadiusParabolic ‖2 * (-1 : ℂ)‖ < starlikeRadius parabolicKernel {f | InClassK1 (-1) f} := by
  have hn : ‖2 * (-1 : ℂ)‖ = 2 := by norm_num
  rw [hn, thm1RadiusParabolic_def]
  have hlt : smallestRootInUnitInterval (thm1PolyParabolic 2) < 3 / 10 :=
    thm1_pos_neg_lt (by rw [funext (thm1PolyParabolic_apply 2)]; fun_prop)
      (by rw [thm1PolyParabolic_apply]; norm_num) (by rw [thm1PolyParabolic_apply]; norm_num)
      (by norm_num) (by rw [thm1PolyParabolic_apply]; norm_num)
  refine hlt.trans_le (thm1_neg_one_three_tenths_lt differentiableOn_parabolicKernel
    injOn_parabolicKernel parabolicKernel_zero fun w hw ↦ ?_)
  exact mem_image_parabolicKernel_of_norm_sub_lt (by norm_num) (by norm_num) (by norm_num) hw

/-- **Theorem 1(ii) refutation (`b = -1`, all `α ∈ [0, 1)`):** `thm1RadiusStarlikeOrder α 2` is
strictly smaller than the `S*(α)` radius of `InClassK1 (-1)`. -/
theorem thm1RadiusStarlikeOrder_lt_starlikeRadius_neg_one {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    thm1RadiusStarlikeOrder α ‖2 * (-1 : ℂ)‖ <
      starlikeRadius (starlikeOrderKernel α) {f | InClassK1 (-1) f} := by
  have hn : ‖2 * (-1 : ℂ)‖ = 2 := by norm_num
  rw [hn]
  let r₀ : ℝ := thm1RadiusStarlikeOrder α 2
  have hm := thm1RadiusStarlikeOrder_mem hα1 (by norm_num : (0 : ℝ) ≤ 2)
  have hr₀_pos : 0 < r₀ := hm.1
  have hpoly : thm1PolyStarlikeOrder α 2 r₀ = 0 :=
    thm1RadiusStarlikeOrder_eq_zero hα1 (by norm_num : (0 : ℝ) ≤ 2)
  have h1r04 : 0 < 1 - r₀ ^ 4 := by
    have : r₀ ^ 4 < 1 := pow_lt_one₀ hm.1.le hm.2 (by norm_num)
    linarith
  have h1pr0 : 0 < 1 + r₀ := by linarith [hm.1]
  have hid :
      (1 + r₀) ^ 2 * (1 - r₀ ^ 4) * ((1 - r₀) / (1 + r₀) - 4 * r₀ ^ 2 / (1 - r₀ ^ 4) - α) =
        thm1PolyStarlikeOrder α 2 r₀ := by
    rw [thm1PolyStarlikeOrder_apply]
    field_simp [h1pr0.ne', h1r04.ne']
    ring
  have hgap : (1 - r₀) / (1 + r₀) - α = 4 * r₀ ^ 2 / (1 - r₀ ^ 4) := by
    have hmul : (1 - r₀) / (1 + r₀) - 4 * r₀ ^ 2 / (1 - r₀ ^ 4) - α = 0 :=
      (mul_eq_zero.mp (by rw [hid, hpoly])).resolve_left
        (mul_ne_zero (pow_ne_zero 2 h1pr0.ne') h1r04.ne')
    linarith
  have hdiff_pos : 0 < (1 - r₀) / (1 + r₀) - α := by
    rw [hgap]
    exact div_pos (mul_pos (by norm_num) (sq_pos_of_pos hr₀_pos)) h1r04
  have h1pα : 0 < 1 + α := by linarith
  let bnd : ℝ := (1 - α) / (1 + α)
  have hbnd_le : bnd ≤ 1 := (div_le_one h1pα).mpr (by linarith)
  have hr0_lt_bnd : r₀ < bnd := by
    rw [lt_div_iff₀ h1pα]
    have h1 := (lt_div_iff₀ h1pr0).mp (sub_pos.mp hdiff_pos)
    linarith
  let r₁ : ℝ := (r₀ + bnd) / 2
  have hr1_gt : r₀ < r₁ := by dsimp [r₁]; linarith
  have hr1_lt : r₁ < bnd := by dsimp [r₁]; linarith
  have hr1_pos : 0 < r₁ := hr₀_pos.trans hr1_gt
  have hr1_le : r₁ ≤ 1 := hr1_lt.le.trans hbnd_le
  refine hr1_gt.trans_le (le_starlikeRadius_neg_one_of_mapsTo
    (differentiableOn_starlikeOrderKernel α) (injOn_starlikeOrderKernel hα1)
    (starlikeOrderKernel_zero α) hr1_pos hr1_le fun z hz ↦ ?_)
  rw [image_starlikeOrderKernel_ball hα1, Set.mem_ofPred_eq]
  have hzr : ‖z‖ < r₁ := mem_ball_zero_iff.mp hz
  have hz1 : ‖z‖ < 1 := hzr.trans_le hr1_le
  have h1pz : 1 + z ≠ 0 := by
    have hneg : ‖-z‖ < 1 := by simpa [norm_neg] using hz1
    simpa [sub_neg_eq_add] using (isUnit_one_sub_of_norm_lt_one hneg).ne_zero
  have hre : (1 - ‖z‖) / (1 + ‖z‖) ≤ ((1 - z) / (1 + z)).re := by
    have hnum_sq : (1 - ‖z‖) * ‖1 + z‖ ^ 2 ≤ (1 - ‖z‖ ^ 2) * (1 + ‖z‖) := by
      have htri : ‖1 + z‖ ≤ 1 + ‖z‖ := by
        simpa [norm_one] using norm_add_le (1 : ℂ) z
      have hsq : ‖1 + z‖ ^ 2 ≤ (1 + ‖z‖) ^ 2 := by
        nlinarith [norm_nonneg (1 + z), norm_nonneg z]
      have hfac : (1 - ‖z‖ ^ 2) * (1 + ‖z‖) = (1 - ‖z‖) * (1 + ‖z‖) ^ 2 := by ring
      rw [hfac]
      exact mul_le_mul_of_nonneg_left hsq (by linarith)
    have hre_id : ((1 - z) / (1 + z)).re = (1 - ‖z‖ ^ 2) / ‖1 + z‖ ^ 2 := by
      rw [div_re, Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
      simp only [sub_re, one_re, add_re, sub_im, one_im, add_im, zero_sub, zero_add]
      field_simp [show (1 + z.re) ^ 2 + z.im ^ 2 ≠ 0 by
        simpa [normSq_apply, add_re, add_im, sq] using (normSq_pos.mpr h1pz).ne']
      ring
    rw [hre_id, div_le_div_iff₀ (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr h1pz))]
    exact hnum_sq
  have hα_lt : α < (1 - ‖z‖) / (1 + ‖z‖) := by
    rw [lt_div_iff₀ (by positivity)]
    have hzb : ‖z‖ < bnd := hzr.trans hr1_lt
    have h1 := (lt_div_iff₀ h1pα).mp hzb
    linarith
  exact hα_lt.trans_le hre

/-- **Theorem 1(iv) refutation (`b = -1`):** `thm1RadiusExponential 2` is strictly smaller than
the `S*_e` radius of `InClassK1 (-1)`. -/
theorem thm1RadiusExponential_lt_starlikeRadius_neg_one :
    thm1RadiusExponential ‖2 * (-1 : ℂ)‖ <
      starlikeRadius exponentialKernel {f | InClassK1 (-1) f} := by
  have hn : ‖2 * (-1 : ℂ)‖ = 2 := by norm_num
  rw [hn, thm1RadiusExponential_def]
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hlt : smallestRootInUnitInterval (thm1PolyExponential 2) < 3 / 10 :=
    thm1_neg_pos_lt (by rw [funext (thm1PolyExponential_apply 2)]; fun_prop)
      (by rw [thm1PolyExponential_apply]; ring_nf; linarith)
      (by rw [thm1PolyExponential_apply]; ring_nf; linarith) (by norm_num)
      (by rw [thm1PolyExponential_apply]; linarith [Real.exp_one_lt_d9])
  refine hlt.trans_le (thm1_neg_one_three_tenths_lt differentiableOn_exponentialKernel
    injOn_exponentialKernel exponentialKernel_zero fun w hw ↦ ?_)
  exact mem_image_exponentialKernel_of_norm_sub_lt
    (lt_trans Real.exp_neg_one_lt_half (by norm_num))
    (by linarith [Real.exp_one_gt_d9, Real.exp_neg_one_gt_d9])
    (by linarith [Real.exp_neg_one_lt_half]) hw

/-- **Theorem 1(v) refutation (`b = -1`):** `thm1RadiusCardioid 2` is strictly smaller than the
`S*_c` radius of `InClassK1 (-1)`. -/
theorem thm1RadiusCardioid_lt_starlikeRadius_neg_one :
    thm1RadiusCardioid ‖2 * (-1 : ℂ)‖ < starlikeRadius cardioidKernel {f | InClassK1 (-1) f} := by
  have hn : ‖2 * (-1 : ℂ)‖ = 2 := by norm_num
  rw [hn, thm1RadiusCardioid_def]
  have hlt : smallestRootInUnitInterval (thm1PolyCardioid 2) < 3 / 10 :=
    thm1_pos_neg_lt (by rw [funext (thm1PolyCardioid_apply 2)]; fun_prop)
      (by rw [thm1PolyCardioid_apply]; norm_num) (by rw [thm1PolyCardioid_apply]; norm_num)
      (by norm_num) (by rw [thm1PolyCardioid_apply]; norm_num)
  refine hlt.trans_le (thm1_neg_one_three_tenths_lt differentiableOn_cardioidKernel
    injOn_cardioidKernel cardioidKernel_zero fun w hw ↦ ?_)
  exact mem_image_cardioidKernel_of_norm_sub_lt (by norm_num) (by norm_num) hw

/-- **Theorem 1(vii) refutation (`b = -1`):** `thm1RadiusLune 2` is strictly smaller than the
`S*_{\leftmoon}` radius of `InClassK1 (-1)`. -/
theorem thm1RadiusLune_lt_starlikeRadius_neg_one :
    thm1RadiusLune ‖2 * (-1 : ℂ)‖ < starlikeRadius luneKernel {f | InClassK1 (-1) f} := by
  have hn : ‖2 * (-1 : ℂ)‖ = 2 := by norm_num
  rw [hn, thm1RadiusLune_def]
  have hs14 : (7 / 5 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hs15 : Real.sqrt 2 < 3 / 2 := Real.sqrt_two_lt_three_halves
  have hlt : smallestRootInUnitInterval (thm1PolyLune 2) < 3 / 10 :=
    thm1_pos_neg_lt (by rw [funext (thm1PolyLune_apply 2)]; fun_prop)
      (by rw [thm1PolyLune_apply]; ring_nf; linarith)
      (by rw [thm1PolyLune_apply]; ring_nf; norm_num) (by norm_num)
      (by rw [thm1PolyLune_apply]; linarith)
  refine hlt.trans_le (thm1_neg_one_three_tenths_lt differentiableOn_luneKernel
    injOn_luneKernel luneKernel_zero fun w hw ↦ ?_)
  exact mem_image_luneKernel_of_norm_sub_lt (by norm_num)
    (by linarith [seventeen_div_fifteen_lt_sqrt_two]) (by linarith) hw

/-- **Theorem 1(viii) refutation (`b = -1`):** `thm1RadiusRational 2` is strictly smaller than the
`S*_R` radius of `InClassK1 (-1)`. -/
theorem thm1RadiusRational_lt_starlikeRadius_neg_one :
    thm1RadiusRational ‖2 * (-1 : ℂ)‖ <
      starlikeRadius rationalStarKernel {f | InClassK1 (-1) f} := by
  have hn : ‖2 * (-1 : ℂ)‖ = 2 := by norm_num
  rw [hn, thm1RadiusRational_def]
  have hs_lo : (1414 / 1000 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1414 / 1000)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hs_hi : Real.sqrt 2 < 1415 / 1000 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1415 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt : smallestRootInUnitInterval (thm1PolyRational 2) < 1 / 11 :=
    thm1_pos_neg_lt (by rw [funext (thm1PolyRational_apply 2)]; fun_prop)
      (by rw [thm1PolyRational_apply]; ring_nf; linarith)
      (by rw [thm1PolyRational_apply]; ring_nf; norm_num) (by norm_num)
      (by rw [thm1PolyRational_apply]; linarith)
  refine hlt.trans_le (le_starlikeRadius_neg_one_of_mapsTo differentiableOn_rationalStarKernel
    injOn_rationalStarKernel rationalStarKernel_zero (by norm_num) (by norm_num) fun z hz ↦ ?_)
  have hb := norm_one_sub_div_one_add_sub_lt (r := 1 / 11) (by norm_num) (by norm_num) hz
  rw [show (1 + (1 / 11 : ℝ) ^ 2) / (1 - (1 / 11) ^ 2) = 61 / 60 by norm_num,
    show 2 * (1 / 11 : ℝ) / (1 - (1 / 11) ^ 2) = 11 / 60 by norm_num] at hb
  exact mem_image_rationalStarKernel_of_norm_sub_lt (by linarith) (by linarith) hb

/-- Negation of universal sharpness for Theorem 1(i) (`parabolicKernel`). -/
theorem not_forall_thm1_parabolic_sharp :
    ¬ ∀ b : ℂ, ‖b‖ ≤ 1 →
      starlikeRadius parabolicKernel {f | InClassK1 b f} = thm1RadiusParabolic ‖2 * b‖ :=
  fun h ↦ thm1RadiusParabolic_lt_starlikeRadius_neg_one.ne' (h (-1) (by norm_num))

/-- Negation of universal sharpness for Theorem 1(ii) (`starlikeOrderKernel α`, `0 ≤ α < 1`). -/
theorem not_forall_thm1_starlikeOrder_sharp {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ¬ ∀ b : ℂ, ‖b‖ ≤ 1 →
      starlikeRadius (starlikeOrderKernel α) {f | InClassK1 b f} =
        thm1RadiusStarlikeOrder α ‖2 * b‖ :=
  fun h ↦ (thm1RadiusStarlikeOrder_lt_starlikeRadius_neg_one hα0 hα1).ne' (h (-1) (by norm_num))

/-- Negation of universal sharpness for Theorem 1(iv) (`exponentialKernel`). -/
theorem not_forall_thm1_exponential_sharp :
    ¬ ∀ b : ℂ, ‖b‖ ≤ 1 →
      starlikeRadius exponentialKernel {f | InClassK1 b f} = thm1RadiusExponential ‖2 * b‖ :=
  fun h ↦ thm1RadiusExponential_lt_starlikeRadius_neg_one.ne' (h (-1) (by norm_num))

/-- Negation of universal sharpness for Theorem 1(v) (`cardioidKernel`). -/
theorem not_forall_thm1_cardioid_sharp :
    ¬ ∀ b : ℂ, ‖b‖ ≤ 1 →
      starlikeRadius cardioidKernel {f | InClassK1 b f} = thm1RadiusCardioid ‖2 * b‖ :=
  fun h ↦ thm1RadiusCardioid_lt_starlikeRadius_neg_one.ne' (h (-1) (by norm_num))

/-- Negation of universal sharpness for Theorem 1(vii) (`luneKernel`). -/
theorem not_forall_thm1_lune_sharp :
    ¬ ∀ b : ℂ, ‖b‖ ≤ 1 →
      starlikeRadius luneKernel {f | InClassK1 b f} = thm1RadiusLune ‖2 * b‖ :=
  fun h ↦ thm1RadiusLune_lt_starlikeRadius_neg_one.ne' (h (-1) (by norm_num))

/-- Negation of universal sharpness for Theorem 1(viii) (`rationalStarKernel`). -/
theorem not_forall_thm1_rational_sharp :
    ¬ ∀ b : ℂ, ‖b‖ ≤ 1 →
      starlikeRadius rationalStarKernel {f | InClassK1 b f} = thm1RadiusRational ‖2 * b‖ :=
  fun h ↦ thm1RadiusRational_lt_starlikeRadius_neg_one.ne' (h (-1) (by norm_num))

end Theorem1NegOne

end Papers.arxiv_2305_16210
