module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanju Mandal, Molla Basir Ahamed, "Second
   Hankel determinant of Logarithmic coefficients for Starlike and Convex functions associated
   with lune", arXiv:2307.02741 (v1), https://arxiv.org/abs/2307.02741. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02741.LuneClasses

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Closed-Form Lune Square-Kernel Integral and Exponential Derivatives

Constructs under standard Lean axioms the closed-form holomorphic primitive on
`Metric.ball (0 : ℂ) 1` of `dslope (fun x ↦ luneKernel (x ^ 2)) 0`, matching the integral
$\int_0^z \frac{x^2 + \sqrt{1 + x^4} - 1}{x}\, dx$ in `\label{th-2.1}` and `\label{eq-4.7}` of
Mandal and Ahamed (`arXiv:2307.02741v1`), and computes the derivatives at `0` up to order `4` of
$\exp(c \cdot G(z))$ for arbitrary $c \in \mathbb{C}$.

## Main declarations

* `Papers.arxiv_2307_02741.luneSqIntegral`: closed-form primitive
  $G(z) = \frac{1}{2}\left(z^2 + \sqrt{1 + z^4} - 1 - \log\frac{1 + \sqrt{1 + z^4}}{2}\right)$.
* `Papers.arxiv_2307_02741.hasDerivAt_luneSqIntegral`: exact derivative
  `dslope (fun x ↦ luneKernel (x ^ 2)) 0 z` on `Metric.ball (0 : ℂ) 1`.
* `Papers.arxiv_2307_02741.exp_mul_luneSqIntegral_derivs`: origin derivatives up to order `4` of
  `fun z ↦ Complex.exp (c * luneSqIntegral z)`.

## Source correspondence

In `main.tex` (Sections 3 and 4):

* `\label{th-2.1}` (p. 5), `\label{eq-4.7}` (p. 7): `luneSqIntegral`, `luneSqIntegral_zero`,
  `hasDerivAt_luneSqIntegral`, `differentiableOn_luneSqIntegral`, `exp_mul_luneSqIntegral_derivs`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_02741

open Complex Filter Metric Set Topology

private lemma leibniz_one_two_three_zero {f g h : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (hev : (f * g) =ᶠ[𝓝 (0 : ℂ)] h) :
    (deriv f 0 * g 0 + f 0 * deriv g 0 = deriv h 0) ∧
      (iteratedDeriv 2 f 0 * g 0 + 2 * deriv f 0 * deriv g 0 + f 0 * iteratedDeriv 2 g 0 =
        iteratedDeriv 2 h 0) ∧
      (iteratedDeriv 3 f 0 * g 0 + 3 * iteratedDeriv 2 f 0 * deriv g 0 +
        3 * deriv f 0 * iteratedDeriv 2 g 0 + f 0 * iteratedDeriv 3 g 0 = iteratedDeriv 3 h 0) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hev.deriv_eq
    rwa [(hf.differentiableAt.hasDerivAt.mul hg.differentiableAt.hasDerivAt).deriv] at h1
  · have h2 := hev.iteratedDeriv_eq 2
    rw [iteratedDeriv_mul hf.contDiffAt hg.contDiffAt, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one] at h2
    simp only [iteratedDeriv_zero, iteratedDeriv_one] at h2
    norm_num [Nat.choose] at h2; linear_combination h2
  · have h3 := hev.iteratedDeriv_eq 3
    rw [iteratedDeriv_mul hf.contDiffAt hg.contDiffAt, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h3
    simp only [iteratedDeriv_zero, iteratedDeriv_one] at h3
    norm_num [Nat.choose] at h3; linear_combination h3

/-- Holomorphic primitive on `Metric.ball (0 : ℂ) 1` of $(x^2 + \sqrt{1 + x^4} - 1) / x$ vanishing
at `0`, given in closed form by
$G(z) = \frac{1}{2}\left(z^2 + \sqrt{1 + z^4} - 1 - \log\frac{1 + \sqrt{1 + z^4}}{2}\right)$. -/
noncomputable def luneSqIntegral (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (z ^ 2 + (1 + z ^ 4) ^ (1 / 2 : ℂ) - 1 -
    Complex.log ((1 + (1 + z ^ 4) ^ (1 / 2 : ℂ)) / 2))

/-- Definitional formula for `luneSqIntegral`. -/
theorem luneSqIntegral_def :
    luneSqIntegral = fun z ↦
      (1 / 2 : ℂ) * (z ^ 2 + (1 + z ^ 4) ^ (1 / 2 : ℂ) - 1 -
        Complex.log ((1 + (1 + z ^ 4) ^ (1 / 2 : ℂ)) / 2)) := by
  ext z; dsimp only [luneSqIntegral]

/-- Normalization `luneSqIntegral 0 = 0`. -/
theorem luneSqIntegral_zero : luneSqIntegral 0 = 0 := by
  dsimp only [luneSqIntegral]
  norm_num

private lemma one_add_pow_four_props {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + z ^ 4 ∈ Complex.slitPlane ∧
      ((1 + z ^ 4) ^ (1 / 2 : ℂ)) ^ 2 = 1 + z ^ 4 ∧
      0 < ((1 + z ^ 4) ^ (1 / 2 : ℂ)).re ∧
      (1 + (1 + z ^ 4) ^ (1 / 2 : ℂ)) / 2 ∈ Complex.slitPlane := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hz2 : z ^ 2 ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_pow]; nlinarith [norm_nonneg z]
  have hz4_lt : ‖z ^ 4‖ < 1 := by
    rw [norm_pow]
    have h2 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    nlinarith [sq_nonneg (‖z‖ ^ 2)]
  have hw_re : 0 < (1 + z ^ 4).re := by
    have hre := (abs_le.mp (Complex.abs_re_le_norm (z ^ 4))).1
    simp only [add_re, one_re]; linarith
  have hw_slit : 1 + z ^ 4 ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl hw_re)
  have hsq : ((1 + z ^ 4) ^ (1 / 2 : ℂ)) ^ 2 = 1 + z ^ 4 := by
    have h := luneKernel_sub_sq hz2
    rw [luneKernel_apply, add_sub_cancel_left, show (z ^ 2) ^ 2 = z ^ 4 by ring] at h
    exact h
  have hs_re : 0 < ((1 + z ^ 4) ^ (1 / 2 : ℂ)).re := by
    have hw_ne := Complex.slitPlane_ne_zero hw_slit
    have harg := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re)
    rw [Complex.cpow_def_of_ne_zero hw_ne, Complex.exp_re]
    have him : (Complex.log (1 + z ^ 4) * (1 / 2 : ℂ)).im = (1 + z ^ 4).arg / 2 := by
      simp only [one_div, mul_im, log_re, inv_im, im_ofNat, neg_zero, zero_div, mul_zero,
        log_im, inv_re, re_ofNat, normSq_ofNat, zero_add]
      ring
    rw [him]
    rcases abs_lt.mp harg with ⟨hlo, hhi⟩
    have hcos : 0 < Real.cos ((1 + z ^ 4).arg / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    positivity
  have hhalf_re : 0 < ((1 + (1 + z ^ 4) ^ (1 / 2 : ℂ)) / 2).re := by
    simp only [div_ofNat_re, add_re, one_re]; linarith
  exact ⟨hw_slit, hsq, hs_re, Complex.mem_slitPlane_iff.mpr (Or.inl hhalf_re)⟩

private lemma hasDerivAt_luneSqIntegral_rational {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt luneSqIntegral (z + z ^ 3 / (1 + (1 + z ^ 4) ^ (1 / 2 : ℂ))) z := by
  obtain ⟨hw_slit, _, hs_re, hhalf_slit⟩ := one_add_pow_four_props hz
  let s : ℂ → ℂ := fun w ↦ (1 + w ^ 4) ^ (1 / 2 : ℂ)
  have hs_ne : s z ≠ 0 := fun h0 ↦ by dsimp [s] at h0; rw [h0] at hs_re; norm_num at hs_re
  have h1s_ne : 1 + s z ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [s, add_re, one_re, zero_re] at hre; linarith
  have hw_ne : 1 + z ^ 4 ≠ 0 := Complex.slitPlane_ne_zero hw_slit
  have hpow_mul : (1 + z ^ 4) ^ ((1 / 2 : ℂ) - 1) * s z = 1 := by
    dsimp only [s]
    rw [← Complex.cpow_add _ _ hw_ne, show (1 / 2 : ℂ) - 1 + (1 / 2 : ℂ) = 0 by ring,
      Complex.cpow_zero]
  have hpow_eq : (1 + z ^ 4) ^ ((1 / 2 : ℂ) - 1) = (s z)⁻¹ :=
    eq_inv_of_mul_eq_one_left hpow_mul
  have hs_deriv : HasDerivAt s (2 * z ^ 3 / s z) z := by
    have h1 : HasDerivAt (fun w : ℂ ↦ 1 + w ^ 4) (4 * z ^ 3) z :=
      (((hasDerivAt_id' z).fun_pow 4).const_add (1 : ℂ)).congr_deriv (by push_cast; ring)
    refine (h1.cpow_const (c := (1 / 2 : ℂ)) hw_slit).congr_deriv ?_
    rw [hpow_eq]; field_simp [hs_ne]; ring
  have hhalf_deriv : HasDerivAt (fun w ↦ (1 + s w) / 2) ((2 * z ^ 3 / s z) / 2) z :=
    (hs_deriv.const_add 1).div_const 2
  have hlog_deriv := hhalf_deriv.clog hhalf_slit
  have hmain := ((((hasDerivAt_id' z).fun_pow 2).fun_add hs_deriv).sub_const 1
    |>.fun_sub hlog_deriv).const_mul (1 / 2 : ℂ)
  rw [← luneSqIntegral_def] at hmain
  refine hmain.congr_deriv ?_
  dsimp only [s] at hs_ne h1s_ne ⊢
  field_simp [hs_ne, h1s_ne]
  ring

/-- `luneSqIntegral` is the exact holomorphic primitive on `Metric.ball (0 : ℂ) 1` of
`dslope (fun x ↦ luneKernel (x ^ 2)) 0`, matching
$\int_0^z \frac{x^2 + \sqrt{1 + x^4} - 1}{x}\, dx$. -/
theorem hasDerivAt_luneSqIntegral {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt luneSqIntegral (dslope (fun x ↦ luneKernel (x ^ 2)) 0 z) z := by
  obtain ⟨_, hsq, hs_re, _⟩ := one_add_pow_four_props hz
  have h1s_ne : 1 + (1 + z ^ 4) ^ (1 / 2 : ℂ) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [add_re, one_re, zero_re] at hre; linarith
  refine (hasDerivAt_luneSqIntegral_rational hz).congr_deriv ?_
  by_cases hz0 : z = 0
  · subst hz0
    have hd0 : HasDerivAt (fun x : ℂ ↦ luneKernel (x ^ 2)) 0 0 := by
      have hl : HasDerivAt luneKernel (deriv luneKernel 0) ((fun x : ℂ ↦ x ^ 2) 0) := by
        dsimp only; rw [zero_pow two_ne_zero]
        exact (differentiableOn_luneKernel.differentiableAt
          (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
      exact (HasDerivAt.comp (h := fun x : ℂ ↦ x ^ 2) (0 : ℂ) hl
        ((hasDerivAt_id' (0 : ℂ)).fun_pow 2)).congr_deriv (by ring)
    rw [dslope_same, hd0.deriv]
    norm_num
  · rw [dslope_of_ne _ hz0, slope_def_field]
    simp only [zero_pow two_ne_zero, luneKernel_zero, sub_zero]
    rw [luneKernel_apply, show (z ^ 2) ^ 2 = z ^ 4 by ring]
    field_simp [h1s_ne, hz0]
    linear_combination -hsq

/-- `luneSqIntegral` is differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_luneSqIntegral : DifferentiableOn ℂ luneSqIntegral (Metric.ball 0 1) :=
  fun _ hz ↦ (hasDerivAt_luneSqIntegral hz).differentiableAt.differentiableWithinAt

/-- Derivatives up to order `4` at `0` of `fun z ↦ Complex.exp (c * luneSqIntegral z)` for any
complex scalar `c : ℂ`. -/
theorem exp_mul_luneSqIntegral_derivs (c : ℂ) :
    let E : ℂ → ℂ := fun z ↦ Complex.exp (c * luneSqIntegral z)
    E 0 = 1 ∧ deriv E 0 = 0 ∧ iteratedDeriv 2 E 0 = c ∧ iteratedDeriv 3 E 0 = 0 ∧
      iteratedDeriv 4 E 0 = 3 * c + 3 * c ^ 2 := by
  intro E
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hG_an : AnalyticAt ℂ luneSqIntegral 0 :=
    differentiableOn_luneSqIntegral.analyticAt (isOpen_ball.mem_nhds h0)
  let s : ℂ → ℂ := fun z ↦ (1 + z ^ 4) ^ (1 / 2 : ℂ)
  have hs_diff : DifferentiableOn ℂ s (Metric.ball 0 1) := fun z hz ↦ by
    obtain ⟨hw_slit, _, _, _⟩ := one_add_pow_four_props hz
    have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ 1 + w ^ 4) z :=
      (differentiableAt_const (1 : ℂ)).fun_add (differentiableAt_id.fun_pow 4)
    exact (h1.cpow_const hw_slit).differentiableWithinAt
  have hs_an : AnalyticAt ℂ s 0 := hs_diff.analyticAt (isOpen_ball.mem_nhds h0)
  have hs0 : s 0 = 1 := by simp [s]
  have hs1 : deriv s 0 = 0 := by
    have h1 : HasDerivAt (fun w : ℂ ↦ 1 + w ^ 4) 0 0 :=
      (((hasDerivAt_id' (0 : ℂ)).fun_pow 4).const_add (1 : ℂ)).congr_deriv (by simp)
    exact ((h1.cpow_const (c := (1 / 2 : ℂ)) (one_add_pow_four_props h0).1).congr_deriv
      (by ring)).deriv
  let φ : ℂ → ℂ := deriv luneSqIntegral
  have hφ_an : AnalyticAt ℂ φ 0 := hG_an.deriv
  have hφ_ev : φ =ᶠ[𝓝 (0 : ℂ)] fun z ↦ z + z ^ 3 / (1 + s z) := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    exact (hasDerivAt_luneSqIntegral_rational hz).deriv
  have hφ0 : φ 0 = 0 := by rw [hφ_ev.self_of_nhds]; simp [hs0]
  have hrel_φ : ((fun z ↦ 1 + s z) * (fun z ↦ φ z - z)) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ z ^ 3 := by
    filter_upwards [isOpen_ball.mem_nhds h0, hφ_ev] with z hz hφz
    obtain ⟨_, _, hs_re, _⟩ := one_add_pow_four_props hz
    have h1s_ne : 1 + s z ≠ 0 := fun h0' ↦ by
      have hre := congrArg Complex.re h0'
      simp only [s, add_re, one_re, zero_re] at hre; linarith
    change (1 + s z) * (φ z - z) = z ^ 3
    rw [hφz, add_sub_cancel_left, mul_div_cancel₀ _ h1s_ne]
  obtain ⟨hlφ1, hlφ2, hlφ3⟩ :=
    leibniz_one_two_three_zero (analyticAt_const.add hs_an) (hφ_an.sub analyticAt_id) hrel_φ
  have hds1 : deriv (fun z ↦ 1 + s z) 0 = 0 := by simp [hs1]
  have hd_φz_ev : deriv (fun z ↦ φ z - z) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ deriv φ z - 1 := by
    filter_upwards [hφ_an.eventually_analyticAt] with z hz
    exact (hz.differentiableAt.hasDerivAt.fun_sub (hasDerivAt_id' z)).deriv
  have hd_φz1 : deriv (fun z ↦ φ z - z) 0 = deriv φ 0 - 1 := hd_φz_ev.self_of_nhds
  have hd_φz2 : iteratedDeriv 2 (fun z ↦ φ z - z) 0 = iteratedDeriv 2 φ 0 := by
    rw [iteratedDeriv_succ', hd_φz_ev.iteratedDeriv_eq 1, iteratedDeriv_one, deriv_sub_const,
      ← iteratedDeriv_one, ← iteratedDeriv_succ']
  have hd_φz3 : iteratedDeriv 3 (fun z ↦ φ z - z) 0 = iteratedDeriv 3 φ 0 := by
    rw [iteratedDeriv_succ', hd_φz_ev.iteratedDeriv_eq 2, iteratedDeriv_succ',
      show deriv (fun z ↦ deriv φ z - 1) = deriv (deriv φ) from funext fun _ ↦ deriv_sub_const _,
      ← iteratedDeriv_succ', ← iteratedDeriv_succ']
  have hd_cube1 : deriv (fun z : ℂ ↦ z ^ 3) = fun z ↦ 3 * z ^ 2 := funext fun z ↦
    (((hasDerivAt_id' z).fun_pow 3).congr_deriv (by push_cast; ring)).deriv
  have hd_cube2 : deriv (fun z : ℂ ↦ 3 * z ^ 2) = fun z ↦ 6 * z := funext fun z ↦
    ((((hasDerivAt_id' z).fun_pow 2).const_mul (3 : ℂ)).congr_deriv (by push_cast; ring)).deriv
  have hcube1 : deriv (fun z : ℂ ↦ z ^ 3) 0 = 0 := by rw [hd_cube1]; norm_num
  have hcube2 : iteratedDeriv 2 (fun z : ℂ ↦ z ^ 3) 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd_cube1, hd_cube2]; norm_num
  have hcube3 : iteratedDeriv 3 (fun z : ℂ ↦ z ^ 3) 0 = 6 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd_cube1, hd_cube2]
    exact (((hasDerivAt_id' (0 : ℂ)).const_mul (6 : ℂ)).congr_deriv (mul_one _)).deriv
  change deriv (fun z ↦ 1 + s z) 0 * (φ 0 - 0) + (1 + s 0) * deriv (fun z ↦ φ z - z) 0 =
    deriv (fun z : ℂ ↦ z ^ 3) 0 at hlφ1
  rw [hds1, hφ0, hs0, hd_φz1, hcube1] at hlφ1
  have hφ1 : deriv φ 0 = 1 := by linear_combination hlφ1 / 2
  change iteratedDeriv 2 (fun z ↦ 1 + s z) 0 * (φ 0 - 0) +
      2 * deriv (fun z ↦ 1 + s z) 0 * deriv (fun z ↦ φ z - z) 0 +
      (1 + s 0) * iteratedDeriv 2 (fun z ↦ φ z - z) 0 =
      iteratedDeriv 2 (fun z : ℂ ↦ z ^ 3) 0 at hlφ2
  rw [hds1, hφ0, hs0, hd_φz1, hd_φz2, hφ1, hcube2] at hlφ2
  have hφ2 : iteratedDeriv 2 φ 0 = 0 := by linear_combination hlφ2 / 2
  change iteratedDeriv 3 (fun z ↦ 1 + s z) 0 * (φ 0 - 0) +
      3 * iteratedDeriv 2 (fun z ↦ 1 + s z) 0 * deriv (fun z ↦ φ z - z) 0 +
      3 * deriv (fun z ↦ 1 + s z) 0 * iteratedDeriv 2 (fun z ↦ φ z - z) 0 +
      (1 + s 0) * iteratedDeriv 3 (fun z ↦ φ z - z) 0 =
      iteratedDeriv 3 (fun z : ℂ ↦ z ^ 3) 0 at hlφ3
  rw [hds1, hφ0, hs0, hd_φz1, hd_φz2, hd_φz3, hφ1, hφ2, hcube3] at hlφ3
  have hφ3 : iteratedDeriv 3 φ 0 = 3 := by linear_combination hlφ3 / 2
  have hE_an : AnalyticAt ℂ E 0 := (analyticAt_const.mul hG_an).cexp
  have hE0 : E 0 = 1 := by simp [E, luneSqIntegral_zero]
  have hdE_ev : ((fun z ↦ c * φ z) * E) =ᶠ[𝓝 (0 : ℂ)] deriv E := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    have hd := (((hasDerivAt_luneSqIntegral hz).const_mul c).cexp).deriv
    change c * φ z * E z = deriv E z
    rw [hd]
    have hEq := (hasDerivAt_luneSqIntegral hz).deriv
    change φ z = dslope (fun x ↦ luneKernel (x ^ 2)) 0 z at hEq
    rw [← hEq]
    ring
  have hdE0 : deriv E 0 = 0 := by
    have h := hdE_ev.self_of_nhds
    change c * φ 0 * E 0 = deriv E 0 at h
    rw [← h, hφ0, mul_zero, zero_mul]
  obtain ⟨hlE1, hlE2, hlE3⟩ :=
    leibniz_one_two_three_zero (analyticAt_const.mul hφ_an) hE_an hdE_ev
  have hdcφ : ∀ k : ℕ, iteratedDeriv k (fun z ↦ c * φ z) 0 = c * iteratedDeriv k φ 0 := fun k ↦ by
    rw [show (fun z ↦ c * φ z) = c • φ from funext fun _ ↦ by simp [smul_eq_mul],
      iteratedDeriv_const_smul_field, smul_eq_mul]
  have hdcφ1 : deriv (fun z ↦ c * φ z) 0 = c * deriv φ 0 := by
    have h := hdcφ 1
    rwa [iteratedDeriv_one, iteratedDeriv_one] at h
  change deriv (fun z ↦ c * φ z) 0 * E 0 + (c * φ 0) * deriv E 0 = deriv (deriv E) 0 at hlE1
  rw [hdcφ1, hE0, hφ0, hdE0, hφ1, ← iteratedDeriv_one, ← iteratedDeriv_succ'] at hlE1
  have hE2 : iteratedDeriv 2 E 0 = c := by linear_combination -hlE1
  change iteratedDeriv 2 (fun z ↦ c * φ z) 0 * E 0 +
      2 * deriv (fun z ↦ c * φ z) 0 * deriv E 0 + (c * φ 0) * iteratedDeriv 2 E 0 =
      iteratedDeriv 2 (deriv E) 0 at hlE2
  rw [hdcφ 2, hdcφ1, hE0, hφ0, hdE0, hφ1, hφ2, ← iteratedDeriv_succ'] at hlE2
  have hE3 : iteratedDeriv 3 E 0 = 0 := by linear_combination -hlE2
  change iteratedDeriv 3 (fun z ↦ c * φ z) 0 * E 0 +
      3 * iteratedDeriv 2 (fun z ↦ c * φ z) 0 * deriv E 0 +
      3 * deriv (fun z ↦ c * φ z) 0 * iteratedDeriv 2 E 0 +
      (c * φ 0) * iteratedDeriv 3 E 0 = iteratedDeriv 3 (deriv E) 0 at hlE3
  rw [hdcφ 3, hdcφ 2, hdcφ1, hE0, hφ0, hdE0, hφ1, hφ2, hφ3, hE2, hE3,
    ← iteratedDeriv_succ'] at hlE3
  have hE4 : iteratedDeriv 4 E 0 = 3 * c + 3 * c ^ 2 := by linear_combination -hlE3
  exact ⟨hE0, hdE0, hE2, hE3, hE4⟩

end Papers.arxiv_2307_02741
