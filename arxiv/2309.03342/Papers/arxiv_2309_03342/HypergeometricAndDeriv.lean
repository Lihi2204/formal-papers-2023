module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Reynolds, "A note on a generalized
   double series", arXiv:2309.03342 (v1), https://arxiv.org/abs/2309.03342. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.CutPlaneContinuation
public import Papers.arxiv_2309_03342.GammaQuotients

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Hypergeometric Reciprocal Angles and First Partial Derivatives of the Hurwitz–Lerch Function

Formalizes Section 7 Example 7.1 and Section 8 Examples 8.1–8.2 of
`arXiv:2309.03342v1` under standard Lean axioms: `exp_eulerHypergeometric_reciprocal_angles`,
`gamma_quotient_complex_pow_prod`, and `lerchZetaDeriv_neg_cube_root_five_fourths`.
-/

public section

namespace Papers.arxiv_2309_03342

open Asymptotics Complex Filter MeasureTheory Set
open scoped Nat Topology

/-! ### Shared Helpers -/

private lemma add_natCast_ne_of_re_pos {w : ℂ} (hw : 0 < w.re) (n : ℕ) : w + n ≠ 0 := fun h ↦ by
  have hr := congrArg re h; simp at hr; linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma gamma_ne_zero_of_im_ne {w : ℂ} (hw : w.im ≠ 0) : Gamma w ≠ 0 :=
  Gamma_ne_zero fun _ hm ↦ hw (by simpa using congrArg im hm)

private lemma arg_mem_Ioo_zero_pi_of_im_pos {w : ℂ} (hw : 0 < w.im) : w.arg ∈ Ioo 0 Real.pi :=
  ⟨lt_of_le_of_ne (arg_nonneg_iff.mpr hw.le) (fun h ↦ hw.ne' (arg_eq_zero_iff.mp h.symm).2),
    arg_lt_pi_iff.mpr (Or.inr hw.ne')⟩

private lemma log_div_of_same_im_sign {a b : ℂ}
    (h : (a.im < 0 ∧ b.im < 0) ∨ (0 < a.im ∧ 0 < b.im)) : log (a / b) = log a - log b := by
  have ha0 : a ≠ 0 := fun e ↦ by rcases h with ⟨h', _⟩ | ⟨h', _⟩ <;> simp [e] at h'
  have hb0 : b ≠ 0 := fun e ↦ by rcases h with ⟨_, h'⟩ | ⟨_, h'⟩ <;> simp [e] at h'
  refine Complex.ext (by rw [sub_re, log_re, log_re, log_re, norm_div,
    Real.log_div (norm_pos_iff.mpr ha0).ne' (norm_pos_iff.mpr hb0).ne']) ?_
  rw [sub_im, log_im, log_im, log_im]
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩; exacts [arg_div_of_im_neg ha hb, arg_div_of_im_pos ha hb]

private lemma sqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
private lemma sqrt2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
private lemma norm_exp_neg_ofReal (u : ℝ) : ‖exp (-(u : ℂ))‖ = Real.exp (-u) := by
  rw [norm_exp, neg_re, ofReal_re]
private lemma two_mul_add_one_ne_zero (z : ℕ) : (2 * (z : ℂ) + 1) ≠ 0 := by
  exact_mod_cast (Nat.succ_pos (2 * z)).ne'

/-! ### 5. Exponential of the Hypergeometric Function for Reciprocal Angles (Example 7.1) -/

private lemma isOpen_slitOne : IsOpen (ofReal '' Ici (1 : ℝ))ᶜ :=
  (show (ofReal '' Ici (1 : ℝ))ᶜ = {z : ℂ | z.im ≠ 0 ∨ z.re < 1} by
    ext z; rw [mem_compl_iff, mem_ofReal_Ici_one_iff, not_and_or, not_le]; rfl) ▸
    (isOpen_ne.preimage continuous_im).union (isOpen_lt continuous_re continuous_const)

private lemma differentiableOn_lerchZeta_one_fst {a : ℝ} (ha : 0 < a) :
    DifferentiableOn ℂ (fun z : ℂ ↦ lerchZeta z 1 (a : ℂ)) (ofReal '' Ici (1 : ℝ))ᶜ := by
  intro z₀ hz₀; obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_slitOne z₀ hz₀
  let δ := ε / 2; have hδ : 0 < δ := half_pos hε
  let R := Real.log (2 * (‖z₀‖ + δ) + 1) + 1; let c := min (Real.exp (-R) * δ) (1 / 2)
  have hc_pos : 0 < c := lt_min (mul_pos (Real.exp_pos _) hδ) (by norm_num)
  have h1z (u : ℝ) (z : ℂ) : 1 - z * exp (-(u : ℂ)) = exp (-(u : ℂ)) * (exp (u : ℂ) - z) := by
    rw [mul_sub, ← exp_add, neg_add_cancel, exp_zero, mul_comm z]
  have hden_ge (u : ℝ) (hu : 0 < u) (z : ℂ) (hz : z ∈ Metric.ball z₀ δ) :
      c ≤ ‖1 - z * exp (-(u : ℂ))‖ := by
    have hlt : ‖z - z₀‖ < δ := mem_ball_iff_norm.mp hz
    have hz_norm : ‖z‖ ≤ ‖z₀‖ + δ := by
      have := norm_add_le z₀ (z - z₀); rw [add_sub_cancel] at this; linarith
    by_cases huR : u ≤ R
    · have hge_ε : ε ≤ ‖(Real.exp u : ℂ) - z₀‖ := by
        simpa [Metric.mem_ball, dist_eq_norm, not_lt] using
          fun hm ↦ hball hm ⟨Real.exp u, Real.one_le_exp hu.le, rfl⟩
      have hge_δ : δ ≤ ‖exp (u : ℂ) - z‖ := by
        rw [← ofReal_exp]; have := norm_add_le ((Real.exp u : ℂ) - z) (z - z₀)
        rw [sub_add_sub_cancel] at this; dsimp [δ] at hlt ⊢; linarith
      rw [h1z, norm_mul, norm_exp_neg_ofReal]
      exact (min_le_left _ _).trans
        (mul_le_mul (Real.exp_le_exp.mpr (by linarith)) hge_δ hδ.le (Real.exp_pos _).le)
    · push Not at huR
      have hle_exp : 2 * (‖z₀‖ + δ) + 1 < Real.exp u := (Real.exp_log (by positivity :
        0 < 2 * (‖z₀‖ + δ) + 1)).symm ▸ Real.exp_lt_exp.mpr (by dsimp [R] at huR; linarith)
      have hle_half : ‖z * exp (-(u : ℂ))‖ ≤ 1 / 2 := by
        rw [norm_mul, norm_exp_neg_ofReal, Real.exp_neg, ← div_eq_mul_inv,
          div_le_iff₀ (Real.exp_pos u)]; linarith
      exact (min_le_right _ _).trans
        (by linarith [norm_sub_norm_le (1 : ℂ) (z * exp (-(u : ℂ))), norm_one (α := ℂ)])
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℂ → ℝ → ℂ := fun z u ↦ exp (-(a : ℂ) * u) * (1 - z * exp (-(u : ℂ)))⁻¹
  let F' : ℂ → ℝ → ℂ := fun z u ↦ exp (-((a + 1 : ℝ) : ℂ) * u) * ((1 - z * exp (-(u : ℂ))) ^ 2)⁻¹
  have hden_ne (u : ℝ) (hu : 0 < u) (z : ℂ) (hz : z ∈ Metric.ball z₀ δ) :
      1 - z * exp (-(u : ℂ)) ≠ 0 :=
    fun h0 ↦ by have h := hden_ge u hu z hz; rw [h0, norm_zero] at h; linarith
  have hF_cont (z : ℂ) (hz : z ∈ Metric.ball z₀ δ) : ContinuousOn (F z) (Ioi (0 : ℝ)) :=
    ContinuousOn.mul (by fun_prop) (ContinuousOn.inv₀ (by fun_prop) fun u hu ↦ hden_ne u hu z hz)
  have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (Metric.ball_mem_nhds z₀ hδ)
    (by filter_upwards [Metric.ball_mem_nhds z₀ hδ] with z hz
        exact (hF_cont z hz).aestronglyMeasurable measurableSet_Ioi)
    (by refine Integrable.mono' ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).const_mul c⁻¹)
          ((hF_cont z₀ (Metric.mem_ball_self hδ)).aestronglyMeasurable measurableSet_Ioi) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
        dsimp [F]; rw [norm_mul, norm_inv, norm_exp, show (-(a : ℂ) * (u : ℂ)).re = -a * u by simp,
          mul_comm c⁻¹]
        exact mul_le_mul_of_nonneg_left
          (inv_anti₀ hc_pos (hden_ge u hu z₀ (Metric.mem_ball_self hδ))) (Real.exp_pos _).le)
    ((ContinuousOn.mul (by fun_prop) (ContinuousOn.inv₀ (ContinuousOn.pow (by fun_prop) 2)
      fun u hu h0 ↦ hden_ne u hu z₀ (Metric.mem_ball_self hδ) (sq_eq_zero_iff.mp h0))
      ).aestronglyMeasurable measurableSet_Ioi)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u) z hz
        dsimp [F']; rw [norm_mul, norm_inv, norm_pow, norm_exp,
          show (-((a + 1 : ℝ) : ℂ) * (u : ℂ)).re = -(a + 1) * u by simp,
          mul_comm (c⁻¹ ^ 2), ← inv_pow]
        exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith))
          (pow_le_pow_left₀ (by positivity) (inv_anti₀ hc_pos (hden_ge u hu z hz)) 2)
          (by positivity) (Real.exp_pos _).le)
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).const_mul _)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u) z hz
        have hd1 : HasDerivAt (fun w : ℂ ↦ 1 - w * exp (-(u : ℂ))) (-exp (-(u : ℂ))) z := by
          simpa using ((hasDerivAt_id' z).mul_const (exp (-(u : ℂ)))).const_sub 1
        refine ((hd1.inv (hden_ne u hu z hz)).const_mul (exp (-(a : ℂ) * u))).congr_deriv ?_
        dsimp [F']; rw [neg_neg, mul_div_assoc', div_eq_mul_inv, ← exp_add]; congr 2
        push_cast; ring)).2
  have hev : (fun z : ℂ ↦ lerchZeta z 1 (a : ℂ)) =ᶠ[𝓝 z₀] fun z ↦ ∫ u, F z u ∂μ := by
    filter_upwards [Metric.ball_mem_nhds z₀ hδ] with z hz
    rw [lerchZeta_eq_integral_of_not_mem_Ici
      (hball (Metric.ball_subset_ball (by dsimp [δ]; linarith) hz))
      (by simpa using ha) (by norm_num : (0 : ℝ) < (1 : ℂ).re), Gamma_one, inv_one, one_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    have hne1 : exp (u : ℂ) - z ≠ 0 := fun h0 ↦ hden_ne u hu z hz (by rw [h1z, h0, mul_zero])
    have hexp_u : exp (u : ℂ) * exp (-(u : ℂ)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    dsimp [F]; rw [sub_self, cpow_zero, one_mul, ← div_eq_mul_inv,
      div_eq_div_iff hne1 (hden_ne u hu z hz), show exp (-((a : ℂ) - 1) * u) =
      exp (-(a : ℂ) * u) * exp (u : ℂ) by rw [← exp_add]; congr 1; ring]
    linear_combination -z * exp (-(a : ℂ) * u) * hexp_u
  exact (hd_int.congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt

private lemma trig_ne_zero_of_not_mem_Ici {w : ℂ}
    (hw : -exp (2 * I * w) ∉ ofReal '' Ici (1 : ℝ)) :
    Complex.sin ((2 * w + Real.pi) / 4) ≠ 0 ∧ Complex.cos ((2 * w + Real.pi) / 4) ≠ 0 ∧
      Complex.sin ((2 * w + 3 * Real.pi) / 12) ≠ 0 ∧
      Complex.cos ((2 * w + 3 * Real.pi) / 12) ≠ 0 := by
  have hsin (α : ℂ) (hs : Complex.sin α = 0) : exp (2 * α * I) = 1 := by
    rw [Complex.sin, div_eq_zero_iff] at hs
    have hsub := sub_eq_zero.mp ((mul_eq_zero.mp (hs.resolve_right two_ne_zero)).resolve_right
      I_ne_zero)
    rw [show 2 * α * I = α * I + α * I by ring, exp_add]; nth_rw 1 [← hsub]
    rw [← exp_add, neg_mul, neg_add_cancel, exp_zero]
  have hcos (α : ℂ) (hc : Complex.cos α = 0) : exp (2 * α * I) = -1 := by
    rw [Complex.cos, div_eq_zero_iff] at hc
    rw [show 2 * α * I = α * I + α * I by ring, exp_add]
    nth_rw 1 [eq_neg_of_add_eq_zero_left (hc.resolve_right two_ne_zero)]
    rw [neg_mul, ← exp_add, show -α * I + α * I = 0 by ring, exp_zero]
  have hk (α : ℂ) (k : ℕ) (hk0 : (k : ℂ) * (I * w / k) = I * w) (hkI : I ^ (2 * k) = -1)
      (h : exp (2 * α * I) = 1 ∨ exp (2 * α * I) = -1)
      (hα : 2 * α * I = I * w / k + (Real.pi : ℂ) / 2 * I) : False := by
    rw [hα, exp_add, exp_pi_div_two_mul_I] at h
    have hp : (exp (I * w / k) * I) ^ (2 * k) = 1 := by
      rcases h with h | h <;> rw [h, pow_mul] <;> simp
    rw [mul_pow, hkI, mul_neg_one, ← exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat, mul_assoc (2 : ℂ),
      hk0, ← mul_assoc] at hp; exact hw (hp ▸ ⟨1, le_rfl, rfl⟩)
  refine ⟨fun hs ↦ hk _ 1 (by simp) (by simp [I_sq]) (Or.inl (hsin _ hs)) (by simp; ring),
    fun hc ↦ hk _ 1 (by simp) (by simp [I_sq]) (Or.inr (hcos _ hc)) (by simp; ring),
    fun hs ↦ hk _ 3 (by push_cast; ring) (by rw [pow_mul, I_sq]; norm_num)
      (Or.inl (hsin _ hs)) (by push_cast; ring),
    fun hc ↦ hk _ 3 (by push_cast; ring) (by rw [pow_mul, I_sq]; norm_num)
      (Or.inr (hcos _ hc)) (by push_cast; ring)⟩

private lemma one_sub_mem_slitPlane_iff_not_mem_Ici (z : ℂ) :
    1 - z ∈ slitPlane ↔ z ∉ ofReal '' Ici (1 : ℝ) := by
  rw [mem_slitPlane_iff, mem_ofReal_Ici_one_iff, sub_re, one_re, sub_im, one_im, zero_sub,
    neg_ne_zero, sub_pos, not_and_or, not_le, or_comm]

private lemma eulerHypergeometric_one_right_eq_lerchZeta {a z : ℂ} (ha : 0 < a.re)
    (hz : z ∉ ofReal '' Ici (1 : ℝ)) :
    eulerHypergeometric a 1 (a + 1) z = a * lerchZeta z 1 a := by
  have hz_slit : 1 - z ∈ slitPlane := (one_sub_mem_slitPlane_iff_not_mem_Ici z).mpr hz
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at ha
  have hga0 : Gamma a ≠ 0 := Gamma_ne_zero_of_re_pos ha
  rw [eulerHypergeometric_symm ha (by simp) (by simp) (by simpa using ha) hz_slit,
    eulerHypergeometric_def, show a + 1 - a = 1 by ring, Gamma_add_one a ha0, Gamma_one,
    mul_one, mul_div_cancel_right₀ _ hga0,
    lerchZeta_eq_integral_of_not_mem_Ici hz ha (by simp : (0 : ℝ) < (1 : ℂ).re),
    Gamma_one, inv_one, one_mul]
  have hIoo : (fun u : ℝ ↦ Real.exp (-u)) '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext t; simp only [mem_image, mem_Ioi, mem_Ioo]
    refine ⟨?_, fun ⟨ht0, ht1⟩ ↦ ⟨-Real.log t, neg_pos.mpr (Real.log_neg ht0 ht1), ?_⟩⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨Real.exp_pos (-u), Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)⟩
    · rw [neg_neg, Real.exp_log ht0]
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))
    (fun u _ ↦ ((hasDerivAt_neg' u).exp).hasDerivWithinAt)
    (fun u _ v _ h ↦ by linarith [Real.exp_injective h])
    (fun t : ℝ ↦ (t : ℂ) ^ (a - 1) * (1 - (t : ℂ) * z)⁻¹)
  rw [hIoo] at hsub
  congr 1
  rw [setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
      rw [sub_self, cpow_zero, mul_one, cpow_neg_one],
    hsub]
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
  have hexp_im : Complex.exp (u : ℂ) - z ≠ 0 := fun h0 ↦
    hz ⟨Real.exp u, Real.one_le_exp hu.le, by
      rw [ofReal_exp]; exact sub_eq_zero.mp h0⟩
  have hden : 1 - Complex.exp (-(u : ℂ)) * z ≠ 0 := by
    have hmul : Complex.exp (-(u : ℂ)) * (Complex.exp (u : ℂ) - z) =
        1 - Complex.exp (-(u : ℂ)) * z := by
      rw [mul_sub, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    rw [← hmul]; exact mul_ne_zero (Complex.exp_ne_zero _) hexp_im
  rw [sub_self, cpow_zero, one_mul, abs_mul, abs_neg, abs_one, mul_one,
    abs_of_pos (Real.exp_pos (-u)), real_smul,
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos (-u)).ne'),
    ← ofReal_log (Real.exp_pos (-u)).le, Real.log_exp, ofReal_neg, ofReal_exp, ofReal_neg,
    ← mul_assoc, mul_comm (Complex.exp (-(u : ℂ))) (Complex.exp (-(u : ℂ) * (a - 1))),
    ← Complex.exp_add, ← div_eq_mul_inv, div_eq_div_iff hden hexp_im]
  have hcancel : Complex.exp (-(u : ℂ)) * Complex.exp (u : ℂ) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [show Complex.exp (-(u : ℂ) * (a - 1) + -(u : ℂ)) =
      Complex.exp (-(a - 1) * (u : ℂ)) * Complex.exp (-(u : ℂ)) by
    rw [← Complex.exp_add]; congr 1; ring]
  calc
    Complex.exp (-(a - 1) * (u : ℂ)) * Complex.exp (-(u : ℂ)) * (Complex.exp (u : ℂ) - z)
      = Complex.exp (-(a - 1) * (u : ℂ)) * (Complex.exp (-(u : ℂ)) * Complex.exp (u : ℂ)) -
          Complex.exp (-(a - 1) * (u : ℂ)) * (Complex.exp (-(u : ℂ)) * z) := by ring
    _ = Complex.exp (-(a - 1) * (u : ℂ)) * 1 -
          Complex.exp (-(a - 1) * (u : ℂ)) * (Complex.exp (-(u : ℂ)) * z) := by rw [hcancel]
    _ = Complex.exp (-(a - 1) * (u : ℂ)) * (1 - Complex.exp (-(u : ℂ)) * z) := by ring

private lemma exp_eulerHypergeometric_single_angle {θ : ℂ}
    (hθ : -exp (2 * I * θ) ∉ ofReal '' Ici (1 : ℝ)) :
    Complex.sin ((2 * θ + Real.pi) / 4) ≠ 0 ∧ Complex.cos ((2 * θ + Real.pi) / 4) ≠ 0 ∧
      Complex.sin ((2 * θ + 3 * Real.pi) / 12) ≠ 0 ∧
      Complex.cos ((2 * θ + 3 * Real.pi) / 12) ≠ 0 ∧
      exp (I * (6 * exp (I * θ / 3) *
            eulerHypergeometric (1 / 6) 1 (7 / 6) (-exp (2 * I * θ)) +
          (6 / 5 : ℂ) * exp (5 * I * θ / 3) *
            eulerHypergeometric (5 / 6) 1 (11 / 6) (-exp (2 * I * θ)))) =
        cot ((2 * θ + Real.pi) / 4) * cot ((2 * θ + 3 * Real.pi) / 12) ^ 3 := by
  obtain ⟨hs1, hc1, hs2, hc2⟩ := trig_ne_zero_of_not_mem_Ici hθ
  refine ⟨hs1, hc1, hs2, hc2, ?_⟩
  let Ω : Set ℂ := {w : ℂ | -exp (2 * I * w) ∉ ofReal '' Ici (1 : ℝ)}
  have hΩ_open : IsOpen Ω := isOpen_slitOne.preimage (by fun_prop)
  let g₁ : ℂ → ℂ := fun w ↦ exp (I * (6 * exp (I * w / 3) *
      eulerHypergeometric (1 / 6) 1 (7 / 6) (-exp (2 * I * w)) + (6 / 5 : ℂ) * exp (5 * I * w / 3) *
      eulerHypergeometric (5 / 6) 1 (11 / 6) (-exp (2 * I * w))))
  let g₁' : ℂ → ℂ := fun w ↦ exp (I * (exp (I * w / 3) * lerchZeta (-exp (2 * I * w)) 1 (1 / 6) +
    exp (5 * I * w / 3) * lerchZeta (-exp (2 * I * w)) 1 (5 / 6)))
  let g₂ : ℂ → ℂ := fun w ↦ cot ((2 * w + Real.pi) / 4) * cot ((2 * w + 3 * Real.pi) / 12) ^ 3
  have hg₁_eq (w : ℂ) (hw : w ∈ Ω) : g₁ w = g₁' w := by
    have hhg (a c : ℂ) (ha : 0 < a.re) (hac : a + 1 = c) :
        eulerHypergeometric a 1 c (-exp (2 * I * w)) = a * lerchZeta (-exp (2 * I * w)) 1 a :=
      hac ▸ eulerHypergeometric_one_right_eq_lerchZeta ha hw
    dsimp only [g₁, g₁']; rw [hhg (1 / 6) (7 / 6) (by norm_num) (by norm_num),
      hhg (5 / 6) (11 / 6) (by norm_num) (by norm_num)]; congr 1; ring
  have hstrip_eq : ∀ w : ℂ, |w.re| < Real.pi / 2 → g₁' w = g₂ w := fun w hw ↦ by
    obtain ⟨hws1, hwc1, hws2, hwc2⟩ :=
      trig_ne_zero_of_not_mem_Ici (neg_exp_two_I_mul_not_mem_of_abs_re_lt hw)
    have hprod := lerchZeta_tan_quotient_prod w 0 1 hw (by simp [Real.pi_pos])
    rw [show Finset.Icc 1 1 = {1} by decide, Finset.prod_singleton] at hprod
    have hsymm := lerchZeta_neg_one_one_symm (x := 1 / 3) (by norm_num)
    rw [show ((1 / 2 : ℂ) - ((1 / 3 : ℝ) : ℂ)) = 1 / 6 by push_cast; ring,
      show ((1 / 2 : ℂ) + ((1 / 3 : ℝ) : ℂ)) = 5 / 6 by push_cast; ring,
      show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.cos_pi_div_three,
      show (Real.pi : ℂ) / ((1 / 2 : ℝ) : ℂ) = 2 * (Real.pi : ℂ) by push_cast; field_simp] at hsymm
    have htan_pi4 : tan ((Real.pi : ℂ) / 4) = 1 := by
      rw [show (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl,
        ← ofReal_tan, Real.tan_pi_div_four, ofReal_one]
    simp only [Nat.cast_one, mul_zero, zero_mul, exp_zero, one_mul] at hprod
    rw [show (-1 : ℂ) ^ (1 + 1) = 1 by ring, show (1 / 2 : ℂ) - 1 / (1 + 2 * 1) = 1 / 6 by norm_num,
      show (1 / 2 : ℂ) + 1 / (1 + 2 * 1) = 5 / 6 by norm_num,
      show I * w * (1 - 2 * 1 / (1 + 2 * 1)) = I * w / 3 by ring,
      show I * w * (1 + 2 * 1 / (1 + 2 * 1)) = 5 * I * w / 3 by ring,
      show I * 1 * (exp (I * w / 3) * lerchZeta (-exp (2 * I * w)) 1 (1 / 6) + exp (5 * I * w / 3) *
        lerchZeta (-exp (2 * I * w)) 1 (5 / 6) - lerchZeta (-1) 1 (1 / 6) -
        lerchZeta (-1) 1 (5 / 6)) =
        I * (exp (I * w / 3) * lerchZeta (-exp (2 * I * w)) 1 (1 / 6) + exp (5 * I * w / 3) *
        lerchZeta (-exp (2 * I * w)) 1 (5 / 6)) - 2 * (Real.pi : ℂ) * I by
        linear_combination -I * hsymm,
      exp_sub, show exp (2 * (Real.pi : ℂ) * I) = 1 by simpa [mul_assoc] using exp_two_pi_mul_I,
      div_one, show ((Real.pi : ℂ) + 0) / 4 = Real.pi / 4 by ring,
      show ((Real.pi : ℂ) + 0 + 2 * Real.pi * 1) / (4 + 8 * 1) = Real.pi / 4 by ring,
      htan_pi4, one_mul, div_one, div_one,
      show (1 : ℂ) - (-1 : ℂ) ^ (1 : ℕ) = (2 : ℕ) by norm_num, cpow_natCast,
      show (-1 : ℂ) - 2 * 1 = ((-3 : ℤ) : ℂ) by norm_num, cpow_intCast,
      show (2 * w + (Real.pi : ℂ) + 2 * (Real.pi : ℂ) * 1) / (4 + 8 * 1) =
        (2 * w + 3 * Real.pi) / 12 by ring,
      zpow_neg, show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast] at hprod
    dsimp only [g₁', g₂]; rw [hprod, tan_eq_sin_div_cos, tan_eq_sin_div_cos,
      cot_eq_cos_div_sin, cot_eq_cos_div_sin]; field_simp [hws1, hwc1, hws2, hwc2]
  have hg₁_ana : AnalyticOnNhd ℂ g₁' Ω := DifferentiableOn.analyticOnNhd (fun w hw ↦ by
    have hd (a : ℝ) (ha : 0 < a) : DifferentiableAt ℂ
        (fun u : ℂ ↦ lerchZeta (-exp (2 * I * u)) 1 (a : ℂ)) w :=
      ((differentiableOn_lerchZeta_one_fst ha).differentiableAt
        (isOpen_slitOne.mem_nhds hw)).comp w ((differentiableAt_id.const_mul (2 * I)).cexp.neg)
    exact ((((by fun_prop : DifferentiableAt ℂ (fun u ↦ exp (I * u / 3)) w).mul
        (by simpa using hd (1 / 6) (by norm_num))).add
      ((by fun_prop : DifferentiableAt ℂ (fun u ↦ exp (5 * I * u / 3)) w).mul
        (by simpa using hd (5 / 6) (by norm_num)))).const_mul I).cexp.differentiableWithinAt)
    hΩ_open
  have hg₂_ana : AnalyticOnNhd ℂ g₂ Ω := DifferentiableOn.analyticOnNhd (fun w hw ↦ by
    obtain ⟨hws1, _, hws2, _⟩ := trig_ne_zero_of_not_mem_Ici hw
    have hcot (c d : ℂ) (hs : Complex.sin ((2 * w + c) / d) ≠ 0) :
        DifferentiableAt ℂ (fun x : ℂ ↦ cot ((2 * x + c) / d)) w :=
      (funext fun x ↦ cot_eq_cos_div_sin _ : (fun x ↦ cot _) = _) ▸
        DifferentiableAt.div (by fun_prop) (by fun_prop) hs
    exact ((hcot Real.pi 4 hws1).mul ((hcot (3 * Real.pi) 12 hws2).pow 3)).differentiableWithinAt)
    hΩ_open
  let H : Set ℂ := {w : ℂ | 0 < w.im}; let S : Set ℂ := (fun t : ℝ ↦ θ + I * (t : ℂ)) '' Ici 0
  have hHS_sub : H ∪ S ⊆ Ω := union_subset (fun w (hw : 0 < w.im) ↦
    not_mem_ofReal_Ici_one_of_norm_lt_one (by
      rw [norm_neg, norm_exp, show (2 * I * w).re = -2 * w.im by simp]
      exact Real.exp_lt_one_iff.mpr (by linarith)))
    (by rintro _ ⟨t, ht : 0 ≤ t, rfl⟩ ⟨x, hx : 1 ≤ x, hxeq⟩; apply hθ
        refine ⟨Real.exp (2 * t) * x,
          one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by linarith)) hx, ?_⟩
        have hexp_t : -exp (2 * I * θ) =
            ((Real.exp (2 * t) : ℝ) : ℂ) * (-exp (2 * I * (θ + I * (t : ℂ)))) := by
          rw [show 2 * I * (θ + I * (t : ℂ)) = ((-2 * t : ℝ) : ℂ) + 2 * I * θ by
              rw [mul_add, ← mul_assoc, mul_assoc 2 I I, I_mul_I]; push_cast; ring,
            exp_add, ← ofReal_exp, mul_neg, ← mul_assoc, ← ofReal_mul, ← Real.exp_add,
            show 2 * t + -2 * t = 0 by ring, Real.exp_zero, ofReal_one, one_mul]
        change (x : ℂ) = -exp (2 * I * (θ + I * (t : ℂ))) at hxeq
        rw [← hxeq, ← ofReal_mul] at hexp_t; exact hexp_t.symm)
  have hHS_pre : IsPreconnected (H ∪ S) :=
    (convex_halfSpace_im_gt 0).isPreconnected.union' ⟨θ + I * ((|θ.im| + 1 : ℝ) : ℂ),
      by change 0 < (θ + I * ((|θ.im| + 1 : ℝ) : ℂ)).im; simp; linarith [neg_le_abs θ.im],
      ⟨|θ.im| + 1, add_nonneg (abs_nonneg _) zero_le_one, rfl⟩⟩
      (isPreconnected_Ici.image _
        (by fun_prop : Continuous fun t : ℝ ↦ θ + I * (t : ℂ)).continuousOn)
  have hfreq : ∃ᶠ z in 𝓝[≠] (I : ℂ), g₁' z = g₂ z := ((Eventually.mono ((isOpen_lt
    (continuous_abs.comp continuous_re) continuous_const).mem_nhds (by simp [Real.pi_pos]))
    hstrip_eq).filter_mono nhdsWithin_le_nhds).frequently
  change g₁ θ = g₂ θ; rw [hg₁_eq θ hθ]
  exact (hg₁_ana.mono hHS_sub).eqOn_of_preconnected_of_frequently_eq (hg₂_ana.mono hHS_sub)
    hHS_pre (Or.inl (show (0 : ℝ) < I.im by simp)) hfreq (Or.inr ⟨0, le_rfl, by simp⟩)

/-- Exponential of the linear combination of Gauss hypergeometric functions ${}_2F_1$ at
reciprocal complex angles `r` and `1 / r` across the slit domain `-exp(2ir), -exp(2i/r) ∉ [1, ∞)`.
-/
theorem exp_eulerHypergeometric_reciprocal_angles {r : ℂ} (hr0 : r ≠ 0)
    (hr : -Complex.exp (2 * I * r) ∉ Complex.ofReal '' Ici (1 : ℝ))
    (hr_inv : -Complex.exp (2 * I / r) ∉ Complex.ofReal '' Ici (1 : ℝ)) :
    Complex.exp (I *
        (6 * Complex.exp (I / 3 / r) *
            Complex.eulerHypergeometric (1 / 6) 1 (7 / 6) (-Complex.exp (2 * I / r)) -
          6 * Complex.exp (I * r / 3) *
            Complex.eulerHypergeometric (1 / 6) 1 (7 / 6) (-Complex.exp (2 * I * r)) +
          (6 / 5 : ℂ) * Complex.exp (5 * I / 3 / r) *
            Complex.eulerHypergeometric (5 / 6) 1 (11 / 6) (-Complex.exp (2 * I / r)) -
          (6 / 5 : ℂ) * Complex.exp (5 * I * r / 3) *
            Complex.eulerHypergeometric (5 / 6) 1 (11 / 6) (-Complex.exp (2 * I * r)))) =
      Complex.tan ((2 * r + Real.pi) / 4) * Complex.tan ((2 * r + 3 * Real.pi) / 12) ^ 3 *
        Complex.cot ((2 / r + Real.pi) / 4) * Complex.cot ((2 / r + 3 * Real.pi) / 12) ^ 3 := by
  obtain ⟨hs1, hc1, hs2, hc2, heq_r⟩ := exp_eulerHypergeometric_single_angle hr
  obtain ⟨_, _, _, _, heq_inv⟩ := exp_eulerHypergeometric_single_angle
    (by rwa [mul_one_div] : -exp (2 * I * (1 / r)) ∉ ofReal '' Ici (1 : ℝ))
  have hdiv := congrArg₂ (· / ·) heq_inv heq_r
  rw [← exp_sub, show (2 * (1 / r) + (Real.pi : ℂ)) / 4 = (2 / r + Real.pi) / 4 by ring,
    show (2 * (1 / r) + 3 * (Real.pi : ℂ)) / 12 = (2 / r + 3 * Real.pi) / 12 by ring] at hdiv
  refine (congrArg exp ?_).trans (hdiv.trans ?_)
  · rw [show I * (1 / r) / 3 = I / 3 / r by ring, show 5 * I * (1 / r) / 3 = 5 * I / 3 / r by ring,
      show 2 * I * (1 / r) = 2 * I / r by ring]; ring
  · simp only [tan_eq_sin_div_cos, cot_eq_cos_div_sin]; field_simp [hs1, hc1, hs2, hc2, hr0]

/-! ### 6. Complex-Power Quotient Gamma Product and $\Phi'$ Evaluation (Examples 8.1 & 8.2) -/

private noncomputable def lerchZeroKernelGen (z v : ℂ) (t : ℝ) : ℂ :=
  exp (-v * t) / (1 - z * exp (-(t : ℂ))) - (1 - z)⁻¹ * exp (-(t : ℂ))

private lemma norm_exp_neg_sub_one_le {u : ℝ} (hu : 0 ≤ u) : ‖exp (-(u : ℂ)) - 1‖ ≤ u := by
  rw [← ofReal_neg, ← ofReal_exp, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonpos
    (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by linarith)))]; linarith [Real.add_one_le_exp (-u)]

private lemma norm_one_sub_mul_exp_neg_ge_half {z : ℂ} (hz : z.re ≤ 1 / 2) {t : ℝ} (ht : 0 ≤ t) :
    1 / 2 ≤ ‖1 - z * exp (-(t : ℂ))‖ := by
  refine le_trans ?_ (re_le_norm _)
  rw [sub_re, one_re, ← ofReal_neg, ← ofReal_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  by_cases hzr : 0 ≤ z.re <;>
    nlinarith [Real.exp_pos (-t), Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)]

private lemma one_sub_mul_exp_neg_ne_zero {z : ℂ} (hz : z.re ≤ 1 / 2) {t : ℝ} (ht : 0 ≤ t) :
    1 - z * exp (-(t : ℂ)) ≠ 0 :=
  fun h0 ↦ by have h := norm_one_sub_mul_exp_neg_ge_half hz ht; rw [h0, norm_zero] at h; linarith

private lemma inv_norm_one_sub_mul_exp_neg_le {z : ℂ} (hz : z.re ≤ 1 / 2) {t : ℝ} (ht : 0 ≤ t) :
    ‖1 - z * exp (-(t : ℂ))‖⁻¹ ≤ 2 :=
  inv_le_of_inv_le₀ (by norm_num) (by simpa using norm_one_sub_mul_exp_neg_ge_half hz ht)

private lemma lerchZeroKernelGen_eq {z v : ℂ} (hz : z.re ≤ 1 / 2) {t : ℝ} (ht : 0 ≤ t) :
    lerchZeroKernelGen z v t = (exp (-v * t) - exp (-(t : ℂ))) / (1 - z * exp (-(t : ℂ))) +
      z * exp (-(t : ℂ)) * (exp (-(t : ℂ)) - 1) / ((1 - z * exp (-(t : ℂ))) * (1 - z)) := by
  have hz1 : 1 - z ≠ 0 := fun h ↦ by have := congrArg re h; simp at this; linarith
  dsimp [lerchZeroKernelGen]; simp only [div_eq_mul_inv, mul_inv]
  linear_combination (exp (-(t : ℂ)) * (1 - z)⁻¹) * mul_inv_cancel₀
    (one_sub_mul_exp_neg_ne_zero hz ht) -
    (exp (-(t : ℂ)) * (1 - z * exp (-(t : ℂ)))⁻¹) * mul_inv_cancel₀ hz1

private lemma norm_lerchZeroKernelGen_le_linear {z v : ℂ} (hz : z.re ≤ 1 / 2) (hv : 0 ≤ v.re)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖lerchZeroKernelGen z v t‖ ≤ (2 * (‖v‖ + 1) + 2 * ‖z‖ * ‖(1 - z)⁻¹‖) * t := by
  have hinv := inv_norm_one_sub_mul_exp_neg_le hz ht
  have hdiff_v : ‖exp (-v * t) - 1‖ ≤ ‖v‖ * t := by
    simpa [Real.norm_of_nonneg ht] using
      (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun u : ℝ ↦ -v * exp (-v * u)) (fun u _ ↦ (((hasDerivAt_id' u).ofReal_comp.const_mul
        (-v)).cexp.congr_deriv (by push_cast; ring)).hasDerivWithinAt) (fun u (hu : 0 ≤ u) ↦ by
        rw [norm_mul, norm_neg, norm_exp, show (-v * (u : ℂ)).re = -v.re * u by simp]
        exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith)))
      self_mem_Ici ht
  have hdiff : ‖exp (-v * t) - exp (-(t : ℂ))‖ ≤ (‖v‖ + 1) * t := by
    have := norm_sub_le (exp (-v * t) - 1) (exp (-(t : ℂ)) - 1)
    rw [sub_sub_sub_cancel_right] at this; linarith [norm_exp_neg_sub_one_le ht]
  have heu : ‖exp (-(t : ℂ))‖ ≤ 1 :=
    (norm_exp_neg_ofReal t).trans_le (Real.exp_le_one_iff.mpr (by linarith))
  rw [lerchZeroKernelGen_eq hz ht, show (2 * (‖v‖ + 1) + 2 * ‖z‖ * ‖(1 - z)⁻¹‖) * t =
    2 * (‖v‖ + 1) * t + 2 * ‖z‖ * ‖(1 - z)⁻¹‖ * t by ring]
  refine (norm_add_le _ _).trans (add_le_add (by rw [norm_div, div_eq_mul_inv]; exact
    (mul_le_mul hdiff hinv (by positivity) (by positivity)).trans_eq (by ring)) (by
    rw [norm_div, norm_mul, norm_mul, norm_mul, div_eq_mul_inv, mul_inv, ← norm_inv (1 - z)]
    have := norm_exp_neg_sub_one_le ht
    exact (by gcongr : ‖z‖ * ‖exp (-(t : ℂ))‖ * ‖exp (-(t : ℂ)) - 1‖ *
      (‖1 - z * exp (-(t : ℂ))‖⁻¹ * ‖(1 - z)⁻¹‖) ≤ ‖z‖ * 1 * t * (2 * ‖(1 - z)⁻¹‖)).trans_eq
      (by ring)))

private lemma lerchZetaDeriv_zero_eq_integral {z v : ℂ} (hz : z.re ≤ 1 / 2) (hv : 0 < v.re) :
    lerchZetaDeriv z 0 v = ∫ t in Ioi (0 : ℝ), lerchZeroKernelGen z v t / t := by
  have hz_cut : z ∉ ofReal '' Ici (1 : ℝ) := by rintro ⟨x, (hx : 1 ≤ x), rfl⟩; simp at hz; linarith
  have hv_ne := add_natCast_ne_of_re_pos hv
  have hloc : LocallyIntegrableOn (lerchZeroKernelGen z v) (Ioi 0) :=
    ((ContinuousOn.sub (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦
      one_sub_mul_exp_neg_ne_zero hz ht) (by fun_prop)).mono
      Ioi_subset_Ici_self).locallyIntegrableOn
      measurableSet_Ioi
  have h_zero : lerchZeroKernelGen z v =O[𝓝[>] 0] fun t : ℝ ↦ t ^ (-(-1 : ℝ)) :=
    isBigO_iff.mpr ⟨2 * (‖v‖ + 1) + 2 * ‖z‖ * ‖(1 - z)⁻¹‖, by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [neg_neg, Real.rpow_one, Real.norm_of_nonneg ht.le]
      exact norm_lerchZeroKernelGen_le_linear hz hv.le ht.le⟩
  have h_top : lerchZeroKernelGen z v =O[atTop] fun t : ℝ ↦ Real.exp (-min v.re 1 * t) :=
    isBigO_iff.mpr ⟨2 + ‖(1 - z)⁻¹‖, by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; dsimp [lerchZeroKernelGen]
      have h1 : ‖exp (-v * t)‖ ≤ Real.exp (-min v.re 1 * t) := by
        rw [norm_exp, show (-v * (t : ℂ)).re = -v.re * t by simp]
        exact Real.exp_le_exp.mpr (by nlinarith [min_le_left v.re 1])
      have h2 : ‖exp (-(t : ℂ))‖ ≤ Real.exp (-min v.re 1 * t) :=
        (norm_exp_neg_ofReal t).trans_le (Real.exp_le_exp.mpr (by nlinarith [min_le_right v.re 1]))
      refine (norm_sub_le _ _).trans ?_; rw [norm_div, norm_mul, div_eq_mul_inv]
      nlinarith [mul_le_mul h1 (inv_norm_one_sub_mul_exp_neg_le hz ht) (by positivity)
        (Real.exp_pos _).le, mul_le_mul_of_nonneg_left h2 (norm_nonneg (1 - z)⁻¹)]⟩
  let U : Set ℂ := {s : ℂ | -1 < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hm_diff : ∀ s ∈ U, DifferentiableAt ℂ (mellin (lerchZeroKernelGen z v)) s := fun s hs ↦
    mellin_differentiableAt_of_isBigO_rpow_exp (lt_min hv zero_lt_one) hloc h_top h_zero hs
  let g₁ : ℂ → ℂ := fun s ↦ lerchZeta z s v - (1 - z)⁻¹
  let g₂ : ℂ → ℂ := fun s ↦ (Gamma s)⁻¹ * mellin (lerchZeroKernelGen z v) s
  have heq_pos : ∀ s : ℂ, 0 < s.re → g₁ s = g₂ s := fun s hs ↦ by
    let f₁ : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (s - 1) * (exp (-v * t) / (1 - z * exp (-(t : ℂ))))
    let f₂ : ℝ → ℂ := fun t ↦ (1 - z)⁻¹ * ((t : ℂ) ^ (s - 1) * exp (-(t : ℂ)))
    have hf₁ : IntegrableOn f₁ (Ioi 0) := by
      refine ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hs hv).const_mul 2).mono'
        (((continuousOn_of_forall_continuousAt fun t (ht : 0 < t) ↦ continuousAt_ofReal_cpow_const
          t (s - 1) (Or.inr ht.ne')).mul (ContinuousOn.div (by fun_prop) (by fun_prop) fun t
          (ht : 0 < t) ↦ one_sub_mul_exp_neg_ne_zero hz ht.le)).aestronglyMeasurable
          measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      dsimp [f₁]; rw [norm_mul, norm_div, div_eq_mul_inv, norm_cpow_eq_rpow_re_of_pos ht, sub_re,
        one_re, norm_exp, show (-v * (t : ℂ)).re = -(v.re * t) by simp, mul_comm 2, mul_assoc]
      have := inv_norm_one_sub_mul_exp_neg_le hz ht.le; gcongr
    have hf₂ : IntegrableOn f₂ (Ioi 0) := ((GammaIntegral_convergent hs).congr_fun
      (fun t _ ↦ by rw [← ofReal_neg, ← ofReal_exp, mul_comm]) measurableSet_Ioi).const_mul _
    dsimp [g₁, g₂]; rw [mellin,
      show ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) • lerchZeroKernelGen z v t =
        (∫ t in Ioi (0 : ℝ), f₁ t) - ∫ t in Ioi (0 : ℝ), f₂ t from by
        rw [← integral_sub hf₁ hf₂]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
          dsimp [lerchZeroKernelGen, f₁, f₂]; ring,
      show ∫ t in Ioi (0 : ℝ), f₁ t =
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * exp (-(v - 1) * t) / (exp t - z) from
        setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
          dsimp only [f₁]; rw [← mul_div_assoc, ← mul_div_mul_right _ _ (exp_ne_zero (t : ℂ)),
            mul_assoc ((t : ℂ) ^ _), ← exp_add, show -v * (t : ℂ) + (t : ℂ) = -(v - 1) * t by ring,
            sub_mul, one_mul, mul_assoc z, ← exp_add, neg_add_cancel, exp_zero, mul_one],
      show ∫ t in Ioi (0 : ℝ), f₂ t = (1 - z)⁻¹ * Gamma s from by
        dsimp only [f₂]; rw [integral_const_mul, Gamma_eq_integral hs, GammaIntegral]
        exact congrArg _ (setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
          rw [← ofReal_neg, ← ofReal_exp, mul_comm]),
      lerchZeta_eq_integral_of_not_mem_Ici hz_cut hv hs, mul_sub, mul_left_comm (Gamma s)⁻¹
      (1 - z)⁻¹, inv_mul_cancel₀ (Gamma_ne_zero_of_re_pos hs), mul_one]
  have hfreq : ∃ᶠ s in 𝓝[≠] (1 : ℂ), g₁ s = g₂ s := ((Eventually.mono ((isOpen_lt continuous_const
    continuous_re).mem_nhds (by norm_num : (0 : ℝ) < (1 : ℂ).re)) heq_pos).filter_mono
    nhdsWithin_le_nhds).frequently
  have hev0 : g₁ =ᶠ[𝓝 (0 : ℂ)] g₂ := eventually_of_mem (hU.mem_nhds (by norm_num :
    (-1 : ℝ) < (0 : ℂ).re)) ((DifferentiableOn.analyticOnNhd (fun s _ ↦
    ((differentiableAt_lerchZeta_snd hz_cut hv_ne s).sub_const _).differentiableWithinAt) hU
    ).eqOn_of_preconnected_of_frequently_eq (DifferentiableOn.analyticOnNhd (fun s hs ↦
    (differentiable_one_div_Gamma.differentiableAt.mul (hm_diff s hs)).differentiableWithinAt) hU)
    (convex_halfSpace_re_gt (-1)).isPreconnected (by norm_num : (-1 : ℝ) < (1 : ℂ).re) hfreq)
  have hd_inv : HasDerivAt (fun s : ℂ ↦ (Gamma s)⁻¹) 1 0 := (((hasDerivAt_id 0).mul
    (differentiable_one_div_Gamma.differentiableAt.hasDerivAt.comp 0 ((hasDerivAt_id 0).add_const
    1))).congr_of_eventuallyEq (Eventually.of_forall
    one_div_Gamma_eq_self_mul_one_div_Gamma_add_one)).congr_deriv (by simp [Gamma_one])
  have hd₂ : HasDerivAt g₂ (mellin (lerchZeroKernelGen z v) 0) 0 := by
    have hp := hd_inv.mul (hm_diff 0 (by norm_num : (-1 : ℝ) < (0 : ℂ).re)).hasDerivAt
    rwa [Gamma_zero, inv_zero, zero_mul, add_zero, one_mul] at hp
  rw [(((hasDerivAt_lerchZeta_snd hz_cut hv_ne 0).sub_const _).congr_of_eventuallyEq
    hev0.symm).unique hd₂, mellin]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
    rw [zero_sub, smul_eq_mul, cpow_neg_one, inv_mul_eq_div]

private lemma continuousOn_lerchZetaDeriv_neg_one_zero_re_pos :
    ContinuousOn (fun w : ℂ ↦ lerchZetaDeriv (-1) 0 w) {w : ℂ | 0 < w.re} := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun ⟨w₀, (hw₀ : 0 < w₀.re)⟩ ↦ ?_
  let δ : ℝ := w₀.re / 2; have hδ : 0 < δ := half_pos hw₀
  let m : ℝ := min δ 1; have hm_pos : 0 < m := lt_min hδ zero_lt_one
  let C : ℝ := 3 * (2 * (‖w₀‖ + δ) + 3); let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℂ → ℝ → ℂ := fun w t ↦ lerchZeroKernelGen (-1) w t / t
  have hden_ne (t : ℝ) (ht : 0 ≤ t) : 1 - (-1 : ℂ) * exp (-(t : ℂ)) ≠ 0 :=
    one_sub_mul_exp_neg_ne_zero (by norm_num) ht
  have hball_re {w : ℂ} (hw : w ∈ Metric.ball w₀ δ) : δ ≤ w.re := by
    have h := (abs_lt.mp ((abs_re_le_norm (w - w₀)).trans_lt (mem_ball_iff_norm.mp hw))).1
    rw [sub_re] at h; dsimp [δ] at h ⊢; linarith
  have hcont_int : ContinuousOn (fun w : ℂ ↦ ∫ t, F w t ∂μ) (Metric.ball w₀ δ) :=
    continuousOn_of_dominated (μ := μ)
      (fun w _ ↦ (ContinuousOn.div (ContinuousOn.sub (ContinuousOn.div (by fun_prop) (by fun_prop)
        fun t (ht : 0 < t) ↦ hden_ne t ht.le) (by fun_prop)) continuous_ofReal.continuousOn
        fun t (ht : 0 < t) ↦ ofReal_ne_zero.mpr ht.ne').aestronglyMeasurable measurableSet_Ioi)
      (fun w hw ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        have hlt : ‖w - w₀‖ < δ := mem_ball_iff_norm.mp hw
        have hw_norm : ‖w‖ ≤ ‖w₀‖ + δ := by
          have := norm_add_le w₀ (w - w₀); rw [add_sub_cancel] at this; linarith
        have hw_re := hball_re hw; dsimp [F]; rw [norm_div, norm_real, Real.norm_of_nonneg ht.le]
        rcases le_or_gt t 1 with ht1 | ht1
        · have hlin := norm_lerchZeroKernelGen_le_linear (z := -1) (by norm_num) (by linarith) ht.le
          rw [norm_neg, norm_one, show ‖(1 - (-1 : ℂ))⁻¹‖ = (1 / 2 : ℝ) by norm_num] at hlin
          have h1 : (1 : ℝ) ≤ 3 * Real.exp (-m * t) := by
            have := Real.exp_le_exp.mpr (by nlinarith [min_le_right δ 1] : -1 ≤ -m * t)
            have : (1 : ℝ) < 3 * Real.exp (-1) := by
              rw [Real.exp_neg, ← div_eq_mul_inv, one_lt_div (Real.exp_pos 1)]
              exact Real.exp_one_lt_three
            nlinarith
          have hc_le : 2 * (‖w‖ + 1) + 2 * 1 * (1 / 2) ≤ C * Real.exp (-m * t) := by
            dsimp [C]; have hC0 : (0 : ℝ) ≤ 2 * (‖w₀‖ + δ) + 3 := by positivity
            nlinarith
          exact (div_le_iff₀ ht).mpr (hlin.trans (mul_le_mul_of_nonneg_right hc_le ht.le))
        · have hinv_le : ‖1 - (-1 : ℂ) * exp (-(t : ℂ))‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀
            ((by simp [← ofReal_neg, ← ofReal_exp]; linarith [Real.exp_pos (-t)] :
              (1 : ℝ) ≤ (1 - (-1 : ℂ) * exp (-(t : ℂ))).re).trans (re_le_norm _))
          have hker : ‖lerchZeroKernelGen (-1) w t‖ ≤ (3 / 2 : ℝ) * Real.exp (-m * t) := by
            dsimp [lerchZeroKernelGen]; refine (norm_sub_le _ _).trans ?_
            rw [norm_div, norm_mul, div_eq_mul_inv,
              show ‖(1 - (-1 : ℂ))⁻¹‖ = (1 / 2 : ℝ) by norm_num]
            have h1 : ‖exp (-w * t)‖ ≤ Real.exp (-m * t) := by
              rw [norm_exp, show (-w * (t : ℂ)).re = -w.re * t by simp]
              exact Real.exp_le_exp.mpr (by nlinarith [min_le_left δ 1])
            have h2 : ‖exp (-(t : ℂ))‖ ≤ Real.exp (-m * t) := (norm_exp_neg_ofReal t).trans_le
              (Real.exp_le_exp.mpr (by nlinarith [min_le_right δ 1]))
            linarith [mul_le_mul h1 hinv_le (by positivity) (Real.exp_pos _).le]
          exact (div_le_self (norm_nonneg _) ht1.le).trans
            (hker.trans (by dsimp [C]; gcongr; linarith [norm_nonneg w₀])))
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hm_pos) 0).const_mul C)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
          dsimp [F, lerchZeroKernelGen]; fun_prop (disch := intro _; exact hden_ne t ht.le))
  exact ((hcont_int.congr fun w hw ↦ lerchZetaDeriv_zero_eq_integral (by norm_num)
    (by linarith [hball_re hw])).continuousAt (Metric.ball_mem_nhds w₀ hδ)).comp
    continuous_subtype_val.continuousAt

private lemma im_gamma_div_gamma_neg_of_im_pos {v : ℂ} (hv : 0 < v.im) :
    (Gamma (v / 2) / (Real.sqrt 2 * Gamma ((v + 1) / 2))).im < 0 := by
  let u (r : ℝ) : ℂ := v + (r : ℂ); have hu_im (r : ℝ) : 0 < (u r).im := by simp [u, hv]
  have hu_ne (r : ℝ) : u r ≠ 0 := fun h ↦ (hu_im r).ne' (by simp [h])
  have harg_bnd (r : ℝ) : (u r).arg ∈ Ioo 0 Real.pi := arg_mem_Ioo_zero_pi_of_im_pos (hu_im r)
  have harg_anti {r₁ r₂ : ℝ} (h12 : r₁ < r₂) : (u r₂).arg < (u r₁).arg := by
    by_contra hle; push Not at hle
    have hsn := Real.sin_nonneg_of_nonneg_of_le_pi (x := (u r₂).arg - (u r₁).arg)
      (sub_nonneg.mpr hle) (by linarith [(harg_bnd r₁).1, (harg_bnd r₂).2])
    have hsp : 0 < Real.sin ((u r₁).arg - (u r₂).arg) := by
      rw [Real.sin_sub, sin_arg, cos_arg (hu_ne r₁), sin_arg, cos_arg (hu_ne r₂), div_mul_div_comm,
        div_mul_div_comm, ← sub_div, show (u r₁).im * (u r₂).re - (u r₁).re * (u r₂).im =
          v.im * (r₂ - r₁) by simp only [u, add_re, add_im, ofReal_re, ofReal_im, add_zero]; ring]
      exact div_pos (mul_pos hv (sub_pos.mpr h12))
        (mul_pos (norm_pos_iff.mpr (hu_ne r₁)) (norm_pos_iff.mpr (hu_ne r₂)))
    rw [← neg_sub, Real.sin_neg] at hsn; linarith
  let psi (k : ℕ) : ℝ := (u (k : ℝ)).arg
  let Θ (N : ℕ) : ℝ := ∑ k ∈ Finset.range (N + 1), (psi (2 * k + 1) - psi (2 * k))
  let a : ℝ := -psi 0; let b : ℝ := psi 1 - psi 0
  have ha_mem : a ∈ Ioo (-Real.pi) 0 := by
    dsimp [a, psi]; push_cast; exact ⟨by linarith [(harg_bnd 0).2], by linarith [(harg_bnd 0).1]⟩
  have hb_mem : b ∈ Ioo (-Real.pi) 0 := by
    have := harg_anti (show (0 : ℝ) < 1 by norm_num); dsimp [b, psi]; push_cast
    exact ⟨by linarith [(harg_bnd 1).1, (harg_bnd 0).2], by linarith⟩
  have hΘ_mem (N : ℕ) : Θ N ∈ Icc a b := ⟨by
    have htel : psi (2 * (N + 1)) - psi 0 ≤ Θ N := by
      rw [← Finset.sum_range_sub (fun k ↦ psi (2 * k)) (N + 1)]
      exact Finset.sum_le_sum fun k _ ↦ sub_le_sub_right (harg_anti (by push_cast; linarith :
        ((2 * k + 1 : ℕ) : ℝ) < ((2 * (k + 1) : ℕ) : ℝ))).le _
    have hb0 := (harg_bnd (2 * (N + 1) : ℕ)).1
    dsimp [a, psi] at htel ⊢; push_cast at htel hb0 ⊢; linarith, by
    dsimp [Θ]; rw [Finset.sum_range_succ']
    have hnp : ∑ k ∈ Finset.range N, (psi (2 * (k + 1) + 1) - psi (2 * (k + 1))) ≤ 0 :=
      Finset.sum_nonpos fun k _ ↦ sub_nonpos.mpr (harg_anti (by push_cast; linarith :
        ((2 * (k + 1) : ℕ) : ℝ) < ((2 * (k + 1) + 1 : ℕ) : ℝ))).le
    dsimp [psi, b]; linarith⟩
  let M : ℝ := max (Real.sin a) (Real.sin b)
  have hM_neg : M < 0 := by
    have hsn {t : ℝ} (ht : t ∈ Ioo (-Real.pi) 0) : Real.sin t < 0 := by
      have hp := Real.sin_pos_of_pos_of_lt_pi (x := -t) (by linarith [ht.2]) (by linarith [ht.1])
      rwa [Real.sin_neg, neg_pos] at hp
    exact max_lt (hsn ha_mem) (hsn hb_mem)
  let Q (N : ℕ) : ℂ := GammaSeq (v / 2) N / GammaSeq ((v + 1) / 2) N
  let r (N : ℕ) : ℝ :=
    (Real.sqrt N)⁻¹ * ∏ k ∈ Finset.range (N + 1), (‖u (2 * k + 1 : ℕ)‖ / ‖u (2 * k : ℕ)‖)
  have hr_nn (N : ℕ) : 0 ≤ r N :=
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Finset.prod_nonneg fun _ _ ↦ by positivity)
  have hQ_im : ∀ᶠ N in atTop, (Q N).im ≤ M * ‖Q N‖ := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
    have hterm (k : ℕ) : ((v + 1) / 2 + k) / (v / 2 + k) =
        ((‖u (2 * k + 1 : ℕ)‖ / ‖u (2 * k : ℕ)‖ : ℝ) : ℂ) *
          exp (((psi (2 * k + 1) - psi (2 * k) : ℝ) : ℂ) * I) := by
      have hk0 : u (2 * k : ℕ) ≠ 0 := hu_ne _
      rw [show ((v + 1) / 2 + (k : ℂ)) / (v / 2 + (k : ℂ)) = u (2 * k + 1 : ℕ) / u (2 * k : ℕ) by
        rw [div_eq_div_iff (fun h ↦ hk0 (by dsimp [u]; push_cast; linear_combination 2 * h)) hk0]
        dsimp [u]; push_cast; ring]
      nth_rw 1 [← norm_mul_exp_arg_mul_I (u (2 * k + 1 : ℕ)),
        ← norm_mul_exp_arg_mul_I (u (2 * k : ℕ))]
      rw [div_eq_mul_inv, mul_inv, ← exp_neg, mul_mul_mul_comm, ← exp_add]; dsimp [psi]
      exact congrArg₂ (· * ·) (by push_cast; ring) (congrArg exp (by push_cast; ring))
    have hprod_ne : (∏ j ∈ Finset.range (N + 1), (v / 2 + (j : ℂ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ h ↦ hu_ne (2 * j : ℕ)
        (by dsimp [u]; push_cast; linear_combination 2 * h)
    have hQN : Q N = (r N : ℂ) * exp ((Θ N : ℝ) * I) := by
      rw [show Q N = ((N : ℂ) ^ (v / 2) / (N : ℂ) ^ ((v + 1) / 2)) *
          ∏ j ∈ Finset.range (N + 1), (((v + 1) / 2 + j) / (v / 2 + j)) from by
          dsimp only [Q, GammaSeq]; rw [Finset.prod_div_distrib]
          field_simp [hprod_ne, (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N) : (N ! : ℂ) ≠ 0)],
        show (N : ℂ) ^ (v / 2) / (N : ℂ) ^ ((v + 1) / 2) = ((Real.sqrt N : ℝ)⁻¹ : ℂ) by
          rw [← cpow_sub _ _ (by exact_mod_cast hN_pos.ne'), show v / 2 - (v + 1) / 2 =
            -((1 / 2 : ℝ) : ℂ) by push_cast; ring, cpow_neg, ← ofReal_natCast,
            ← ofReal_cpow hN_pos.le, ← Real.sqrt_eq_rpow, ← ofReal_inv]]
      simp_rw [hterm, Finset.prod_mul_distrib, ← exp_sum]
      dsimp only [r, Θ]; push_cast; simp_rw [Finset.sum_mul]; ring
    have hsin_le : Real.sin (Θ N) ≤ M := by
      rcases le_or_gt (Θ N) (-(Real.pi / 2)) with hpi | hpi
      · have hle := Real.sin_le_sin_of_le_of_le_pi_div_two (x := a + Real.pi) (y := Θ N + Real.pi)
          (by linarith [ha_mem.1, Real.pi_pos]) (by linarith) (by linarith [(hΘ_mem N).1])
        rw [Real.sin_add_pi, Real.sin_add_pi] at hle; exact le_trans (by linarith) (le_max_left _ _)
      · exact le_trans (Real.sin_le_sin_of_le_of_le_pi_div_two (x := Θ N) (y := b) hpi.le
          (by linarith [hb_mem.2, Real.pi_pos]) (hΘ_mem N).2) (le_max_right _ _)
    rw [hQN, norm_mul, norm_real, Real.norm_of_nonneg (hr_nn N), norm_exp,
      show ((Θ N : ℝ) * I).re = 0 by simp, Real.exp_zero, mul_one, im_ofReal_mul, exp_mul_I,
      add_im, mul_im, I_re, I_im, mul_one, mul_zero, add_zero, cos_ofReal_im, sin_ofReal_re,
      zero_add, mul_comm M]; exact mul_le_mul_of_nonneg_left hsin_le (hr_nn N)
  have hg_ne (w : ℂ) (hw : w.im = v.im) : Gamma (w / 2) ≠ 0 := gamma_ne_zero_of_im_ne (by
    rw [show w / 2 = w * ((2⁻¹ : ℝ) : ℂ) by push_cast; ring, im_mul_ofReal, hw]
    exact mul_ne_zero hv.ne' (by norm_num))
  have hQ_tend : Tendsto Q atTop (𝓝 (Gamma (v / 2) / Gamma ((v + 1) / 2))) :=
    (GammaSeq_tendsto_Gamma _).div (GammaSeq_tendsto_Gamma _) (hg_ne (v + 1) (by simp))
  have hneg_im : (Gamma (v / 2) / Gamma ((v + 1) / 2)).im < 0 :=
    (le_of_tendsto_of_tendsto (continuous_im.continuousAt.tendsto.comp hQ_tend)
      ((continuous_const_mul M).continuousAt.tendsto.comp
        (continuous_norm.continuousAt.tendsto.comp hQ_tend)) hQ_im).trans_lt
      (mul_neg_of_neg_of_pos hM_neg (norm_pos_iff.mpr (div_ne_zero (hg_ne v rfl)
        (hg_ne (v + 1) (by simp)))))
  rw [show Gamma (v / 2) / (Real.sqrt 2 * Gamma ((v + 1) / 2)) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
    (Gamma (v / 2) / Gamma ((v + 1) / 2)) by push_cast; ring, im_ofReal_mul]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)) hneg_im

private noncomputable def gammaQuot (v : ℂ) : ℂ := Real.sqrt 2 * Gamma ((v + 1) / 2) / Gamma (v / 2)

private lemma gamma_half_ne {v : ℂ} (hv : ∀ n : ℕ, v + n ≠ 0) : Gamma (v / 2) ≠ 0 :=
  Gamma_ne_zero fun m h ↦ hv (2 * m) (by push_cast; linear_combination 2 * h)

private lemma gamma_succ_half_ne {v : ℂ} (hv : ∀ n : ℕ, v + n ≠ 0) : Gamma ((v + 1) / 2) ≠ 0 :=
  Gamma_ne_zero fun m h ↦ hv (2 * m + 1) (by push_cast; linear_combination 2 * h)

private lemma gammaQuot_ne_zero {v : ℂ} (hv : ∀ n : ℕ, v + n ≠ 0) : gammaQuot v ≠ 0 :=
  div_ne_zero (mul_ne_zero sqrt2_ne (gamma_succ_half_ne hv)) (gamma_half_ne hv)

private lemma im_gammaQuot_pos_of_im_pos {w : ℂ} (hw : 0 < w.im) : 0 < (gammaQuot w).im := by
  have hneg : ((gammaQuot w)⁻¹).im < 0 := (show (gammaQuot w)⁻¹ = Gamma (w / 2) /
    (Real.sqrt 2 * Gamma ((w + 1) / 2)) by dsimp [gammaQuot]; rw [inv_div]) ▸
    im_gamma_div_gamma_neg_of_im_pos hw
  rw [inv_def, mul_im, conj_im, conj_re, ofReal_re, ofReal_im, mul_zero, zero_add, neg_mul] at hneg
  nlinarith [inv_pos.mpr (normSq_pos.mpr
    (gammaQuot_ne_zero fun _ h ↦ hw.ne' (by simpa using congrArg im h)))]

private lemma gammaQuot_conj (v : ℂ) :
    starRingEnd ℂ (gammaQuot v) = gammaQuot (starRingEnd ℂ v) := by
  dsimp only [gammaQuot]; rw [map_div₀, map_mul, conj_ofReal, ← Gamma_conj, ← Gamma_conj,
    map_div₀, map_div₀, map_add, map_one, map_ofNat]

private lemma gammaQuot_slit_of_re_pos {v : ℂ} (hv : 0 < v.re) : gammaQuot v ∈ slitPlane := by
  rcases lt_trichotomy v.im 0 with hlt | heq | hgt
  · have hp := im_gammaQuot_pos_of_im_pos (w := starRingEnd ℂ v) (by simpa using hlt)
    rw [← gammaQuot_conj, conj_im] at hp; exact mem_slitPlane_iff.mpr (Or.inr (by linarith))
  · obtain ⟨x, rfl⟩ : ∃ x : ℝ, v = x := ⟨v.re, Complex.ext rfl heq⟩
    have hx : 0 < x := by simpa using hv
    rw [mem_slitPlane_iff]; left; dsimp [gammaQuot]
    rw [show ((x : ℂ) + 1) / 2 = (((x + 1) / 2 : ℝ) : ℂ) by push_cast; rfl,
      show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; rfl, Gamma_ofReal, Gamma_ofReal,
      ← ofReal_mul, ← ofReal_div, ofReal_re]
    exact div_pos (mul_pos (Real.sqrt_pos.mpr zero_lt_two) (Real.Gamma_pos_of_pos (by linarith)))
      (Real.Gamma_pos_of_pos (by linarith))
  · exact mem_slitPlane_iff.mpr (Or.inr (im_gammaQuot_pos_of_im_pos hgt).ne')

private lemma complex_log_ofReal_neg {r : ℝ} (hr : r < 0) :
    log (r : ℂ) = ((Real.log (-r) : ℝ) : ℂ) + Real.pi * I := by
  rw [show (r : ℂ) = (((-r : ℝ) : ℂ)) * (-1 : ℂ) by push_cast; ring,
    log_ofReal_mul (neg_pos.mpr hr) (by norm_num), log_neg_one]

private lemma log_gamma_quot_eq_neg_lerchZetaDeriv_neg_one_zero {v : ℂ} (hv : ∀ n : ℕ, v + n ≠ 0) :
    log (Real.sqrt 2 * Gamma ((v + 1) / 2) / Gamma (v / 2)) = -lerchZetaDeriv (-1) 0 v := by
  have hre_pos : ∀ w : ℂ, 0 < w.re → log (gammaQuot w) + lerchZetaDeriv (-1) 0 w = 0 := by
    let Ω : Set ℂ := {w : ℂ | 0 < w.re}
    let F : ℂ → ℂ := fun w ↦ log (gammaQuot w) + lerchZetaDeriv (-1) 0 w
    have hg (c : ℂ) (hc : 0 ≤ c.re) : ContinuousOn (fun w : ℂ ↦ Gamma ((w + c) / 2)) Ω :=
      fun w hw ↦ ((differentiableAt_Gamma _ fun m hm ↦ by
        have := congrArg re hm; simp at this
        linarith [Nat.cast_nonneg (α := ℝ) m, show 0 < w.re from hw]).continuousAt.comp
        ((continuous_id.add continuous_const).div_const 2).continuousAt).continuousWithinAt
    have hF_cont : ContinuousOn F Ω := by
      refine ContinuousOn.add (ContinuousOn.clog ?_ fun _ hw ↦ gammaQuot_slit_of_re_pos hw)
        continuousOn_lerchZetaDeriv_neg_one_zero_re_pos
      exact (continuousOn_const.mul (hg 1 (by simp))).div (by simpa using hg 0 (by simp))
        fun w hw ↦ Gamma_ne_zero_of_re_pos (by simp [show 0 < w.re from hw])
    have hF_exp (w : ℂ) (hw : 0 < w.re) : exp (F w) = 1 := by
      have hw_ne := add_natCast_ne_of_re_pos hw; dsimp only [F]
      rw [exp_add, exp_log (gammaQuot_ne_zero hw_ne), exp_lerchZetaDeriv_neg_one_zero hw_ne]
      dsimp only [gammaQuot]; field_simp [Gamma_ne_zero_of_re_pos
        (by simp; linarith : 0 < ((w + 1) / 2).re), Gamma_ne_zero_of_re_pos
        (by simp; linarith : 0 < (w / 2).re), sqrt2_ne]
    have hF_one : F 1 = 0 := by
      obtain ⟨k, hk⟩ := exp_eq_one_iff.mp (hF_exp 1 one_pos)
      have hlog_im : (log (gammaQuot 1)).im = 0 := by
        have hgq : gammaQuot 1 = ((Real.sqrt 2 * Real.Gamma 1 / Real.Gamma (1 / 2) : ℝ) : ℂ) := by
          dsimp [gammaQuot]; norm_num [← Gamma_ofReal]
        rw [hgq, ← ofReal_log (by positivity), ofReal_im]
      have hphi_im : (lerchZetaDeriv (-1) 0 1).im = 0 := by
        rw [lerchZetaDeriv_zero_eq_integral (by norm_num) (by norm_num),
          show (∫ t in Ioi (0 : ℝ), lerchZeroKernelGen (-1) 1 t / t) = ((∫ t in Ioi (0 : ℝ),
            (Real.exp (-t) / (1 + Real.exp (-t)) - 1 / 2 * Real.exp (-t)) / t : ℝ) : ℂ) by
            rw [← integral_complex_ofReal]
            exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
              dsimp [lerchZeroKernelGen]; norm_num, ofReal_im]
      have him1 := congrArg im hk; rw [show (F 1).im = 0 by simp [F, hlog_im, hphi_im]] at him1
      simp only [mul_im, intCast_re, intCast_im, zero_mul, add_zero,
        show ((2 : ℂ) * Real.pi * I).im = 2 * Real.pi by simp] at him1
      obtain rfl : k = 0 := Int.cast_eq_zero.mp ((mul_eq_zero.mp him1.symm).resolve_right
        (by positivity))
      simpa using hk
    intro w hw; have hFw := congrArg (· * (2 * Real.pi * I))
      ((convex_halfSpace_re_gt 0).isPreconnected.constant_of_mapsTo
        Complex.isClosedEmbedding_intCast.isInducing.isDiscrete_range
        (hF_cont.div_const (2 * Real.pi * I)) (fun u hu ↦ by
          obtain ⟨k, hk⟩ := exp_eq_one_iff.mp (hF_exp u hu)
          exact ⟨k, by dsimp; rw [hk, mul_div_cancel_right₀ _ two_pi_I_ne_zero]⟩)
        hw (show (1 : ℂ) ∈ Ω by norm_num [Ω]))
    rwa [div_mul_cancel₀ _ two_pi_I_ne_zero, div_mul_cancel₀ _ two_pi_I_ne_zero, hF_one] at hFw
  suffices hrec : ∀ (k : ℕ) (w : ℂ), -(k : ℝ) < w.re → (∀ n : ℕ, w + n ≠ 0) →
      log (gammaQuot w) = -lerchZetaDeriv (-1) 0 w from
    hrec (Nat.floor (-v.re) + 1) v (by have := Nat.lt_floor_add_one (-v.re); push_cast; linarith) hv
  intro k; induction k with
  | zero => intro w hk _; exact eq_neg_of_add_eq_zero_left (hre_pos w (by simpa using hk))
  | succ k ih =>
    intro w hk hw; by_cases hre : 0 < w.re
    · exact eq_neg_of_add_eq_zero_left (hre_pos w hre)
    · have hk1 : -(k : ℝ) < (w + 1).re := by rw [add_re, one_re]; push_cast at hk; linarith
      have hw1_ne : ∀ n : ℕ, (w + 1) + n ≠ 0 := fun n ↦ by
        simpa [add_assoc, add_comm (1 : ℂ)] using hw (n + 1)
      have hw0 : w ≠ 0 := by simpa using hw 0
      have hgq_shift : gammaQuot w = w / gammaQuot (w + 1) := by
        dsimp [gammaQuot]; rw [show (w + 1 + 1) / 2 = w / 2 + 1 by ring,
          Gamma_add_one (w / 2) (div_ne_zero hw0 two_ne_zero)]
        field_simp [hw0, gamma_succ_half_ne hw, gamma_half_ne hw, sqrt2_ne]; rw [sqrt2_sq]
      have hlog_div : log (w / gammaQuot (w + 1)) = log w - log (gammaQuot (w + 1)) := by
        have hq1_ne : gammaQuot (w + 1) ≠ 0 := gammaQuot_ne_zero hw1_ne
        rcases lt_trichotomy w.im 0 with hlt | heq | hgt
        · have hp := im_gammaQuot_pos_of_im_pos (w := starRingEnd ℂ (w + 1)) (by simpa using hlt)
          rw [← gammaQuot_conj, conj_im] at hp
          exact log_div_of_same_im_sign (Or.inl ⟨hlt, by linarith⟩)
        · obtain ⟨x, rfl⟩ : ∃ x : ℝ, w = x := ⟨w.re, Complex.ext rfl heq⟩
          have hx : x < 0 := lt_of_le_of_ne (by simpa using not_lt.mp hre) (by simpa using hw0)
          let y : ℝ := Real.sqrt 2 * Real.Gamma ((x + 2) / 2) / Real.Gamma ((x + 1) / 2)
          have hq1_real : gammaQuot ((x : ℂ) + 1) = (y : ℂ) := by
            dsimp [gammaQuot, y]; rw [show ((x : ℂ) + 1 + 1) / 2 = (((x + 2) / 2 : ℝ) : ℂ) by
              push_cast; ring, show ((x : ℂ) + 1) / 2 = (((x + 1) / 2 : ℝ) : ℂ) by push_cast; rfl,
              Gamma_ofReal, Gamma_ofReal]; push_cast; rfl
          have hy0 : y ≠ 0 := fun h ↦ hq1_ne (by rw [hq1_real, h, ofReal_zero])
          rw [hq1_real, ← ofReal_div, complex_log_ofReal_neg hx]
          rcases lt_or_gt_of_ne hy0 with hy | hy
          · rw [← ofReal_log (div_pos_of_neg_of_neg hx hy).le, complex_log_ofReal_neg hy,
              show x / y = (-x) / (-y) by ring,
              Real.log_div (neg_pos.mpr hx).ne' (neg_pos.mpr hy).ne']; push_cast; ring
          · rw [complex_log_ofReal_neg (div_neg_of_neg_of_pos hx hy), ← ofReal_log hy.le,
              show -(x / y) = (-x) / y by ring,
              Real.log_div (neg_pos.mpr hx).ne' hy.ne']; push_cast; ring
        · exact log_div_of_same_im_sign
            (Or.inr ⟨hgt, im_gammaQuot_pos_of_im_pos (by simpa using hgt)⟩)
      rw [hgq_shift, hlog_div, ih (w + 1) hk1 hw1_ne,
        lerchZetaDeriv_shift neg_one_not_mem_ofReal_Ici_one hw, neg_zero, cpow_zero, mul_one]; ring

private lemma sum_range_two_mul_add_one_aux {α : Type*} [AddCommMonoid α] (z : ℕ) (f : ℕ → α) :
    (∑ r ∈ Finset.range (2 * z + 1), f r) =
      f z + ∑ j ∈ Finset.Icc 1 z, (f (z - j) + f (z + j)) := by
  induction z generalizing f with
  | zero => simp
  | succ z ih =>
    have hc : (∑ j ∈ Finset.Icc 1 z, (f (z - j + 1) + f (z + j + 1))) =
        ∑ j ∈ Finset.Icc 1 z, (f (z + 1 - j) + f (z + 1 + j)) := Finset.sum_congr rfl fun j hj ↦ by
      have := (Finset.mem_Icc.mp hj).2
      rw [show z + 1 - j = z - j + 1 by omega, show z + 1 + j = z + j + 1 by omega]
    rw [show 2 * (z + 1) + 1 = (2 * z + 1) + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ', ih (fun r ↦ f (r + 1)), Finset.sum_Icc_succ_top (by omega), hc,
      Nat.sub_self, show z + 1 + (z + 1) = 2 * z + 1 + 1 by omega]; abel

private lemma one_add_exp_two_I_mul (θ : ℂ) : 1 + exp (2 * I * θ) = 2 * exp (I * θ) * cos θ := by
  rw [Complex.cos, show 2 * I * θ = I * θ + I * θ by ring, exp_add,
    show θ * I = I * θ by ring, show -θ * I = -(I * θ) by ring]
  linear_combination -(by rw [← exp_add, neg_add_cancel, exp_zero] :
    exp (-(I * θ)) * exp (I * θ) = 1)

private lemma sum_cos_eq_neg_inv_cos (z : ℕ) :
    ((-1 : ℂ) ^ z + ∑ j ∈ Finset.Icc 1 z, (-1 : ℂ) ^ (j + z) *
        (exp (-2 * I * Real.pi * j / (2 * z + 1)) + exp (2 * I * Real.pi * j / (2 * z + 1)))) =
      -(cos (Real.pi / (2 * z + 1)))⁻¹ := by
  have hq_ne := two_mul_add_one_ne_zero z; let θ : ℂ := Real.pi / (2 * z + 1)
  let q : ℂ := -exp (2 * I * θ)
  let S : ℂ := ∑ r ∈ Finset.range (2 * z + 1), exp (-2 * I * z * θ) * q ^ r
  have hpow (r : ℕ) : exp (-2 * I * z * θ) * q ^ r =
      (-1 : ℂ) ^ r * exp (2 * I * ((r : ℂ) - z) * θ) := by
    rw [show q = (-1 : ℂ) * exp (2 * I * θ) by dsimp [q]; ring, mul_pow, ← exp_nat_mul,
      mul_left_comm (exp _), ← exp_add]; congr 2; ring
  have hS_eq : S = (-1 : ℂ) ^ z + ∑ j ∈ Finset.Icc 1 z, (-1 : ℂ) ^ (j + z) *
      (exp (-2 * I * Real.pi * j / (2 * z + 1)) + exp (2 * I * Real.pi * j / (2 * z + 1))) := by
    dsimp only [S]; rw [sum_range_two_mul_add_one_aux z fun r ↦ exp (-2 * I * z * θ) * q ^ r]
    refine congrArg₂ (· + ·) (by simpa [neg_mul] using hpow z) (Finset.sum_congr rfl fun j hj ↦ ?_)
    have hjz := (Finset.mem_Icc.mp hj).2
    have hs1 : (-1 : ℂ) ^ (z - j) = (-1 : ℂ) ^ (j + z) := by
      rw [show j + z = (z - j) + 2 * j by omega, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    rw [hpow (z - j), hpow (z + j), Nat.cast_sub hjz, Nat.cast_add, hs1, add_comm z j, ← mul_add]
    exact congrArg ((-1 : ℂ) ^ (j + z) * ·) (congrArg₂ (· + ·)
      (congrArg exp (by dsimp [θ]; ring)) (congrArg exp (by dsimp [θ]; ring)))
  have hq_pow : q ^ (2 * z + 1) = -1 := by
    rw [show q = (-1 : ℂ) * exp (2 * I * θ) by dsimp [q]; ring, mul_pow, Odd.neg_one_pow ⟨z, rfl⟩,
      neg_one_mul, ← exp_nat_mul, show (((2 * z + 1 : ℕ) : ℂ) * (2 * I * θ)) = 2 * Real.pi * I by
        dsimp [θ]; push_cast; field_simp [hq_ne], exp_two_pi_mul_I]
  have hmul : S * (q - 1) = 2 * exp (I * θ) := by
    have hexp_z : exp (-2 * I * z * θ) = -exp (I * θ) := by
      rw [show -2 * I * (z : ℂ) * θ = I * θ - Real.pi * I by dsimp [θ]; field_simp [hq_ne]; ring,
        exp_sub, exp_pi_mul_I, div_neg, div_one]
    dsimp [S]; rw [← Finset.mul_sum, mul_assoc, geom_sum_mul q _, hq_pow, hexp_z]; ring
  have hcos_ne : cos θ ≠ 0 := by
    rcases eq_or_ne z 0 with rfl | hz
    · simp [θ]
    · have hz1 : (1 : ℝ) ≤ z := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
      rw [show θ = ((Real.pi / (2 * (z : ℝ) + 1) : ℝ) : ℂ) by dsimp [θ]; push_cast; rfl,
        ← ofReal_cos]
      exact ofReal_ne_zero.mpr (Real.cos_pos_of_mem_Ioo ⟨lt_trans (neg_lt_zero.mpr
        (half_pos Real.pi_pos)) (by positivity),
        div_lt_div_of_pos_left Real.pi_pos zero_lt_two (by linarith)⟩).ne'
  rw [← hS_eq, eq_neg_iff_add_eq_zero]
  refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (-2 : ℂ) ≠ 0)
    (exp_ne_zero (I * θ))) hcos_ne) ?_
  rw [zero_mul, add_mul]; nth_rw 1 [← (by linear_combination -one_add_exp_two_I_mul θ :
    q - 1 = -2 * exp (I * θ) * cos θ)]; rw [hmul]; dsimp [θ] at hcos_ne ⊢
  field_simp [hcos_ne]; ring

/-- Finite product of quotient Gamma functions raised to complex exponential powers, evaluating
$\Phi'(-e^{2\pi i/(2z+1)}, 0, \frac{1}{2}(2az + a + 1))$ (`Example 8.1`). -/
theorem gamma_quotient_complex_pow_prod {a : ℂ} {z : ℕ} (hz : 1 ≤ z)
    (ha : ∀ l : ℕ, (2 * (z : ℂ) + 1) * a + (2 * (l : ℂ) + 1) ≠ 0) :
    (∏ j ∈ Finset.Icc 1 z,
        (Complex.Gamma ((a - 2 * (j : ℂ) / (2 * z + 1) + 3) / 4) /
            Complex.Gamma ((a - 2 * (j : ℂ) / (2 * z + 1) + 1) / 4)) ^
          ((-1 : ℂ) ^ (j + z) * Complex.exp (-2 * I * Real.pi * j / (2 * z + 1))) *
          (Complex.Gamma ((a + 2 * (j : ℂ) / (2 * z + 1) + 3) / 4) /
            Complex.Gamma ((a + 2 * (j : ℂ) / (2 * z + 1) + 1) / 4)) ^
            ((-1 : ℂ) ^ (j + z) * Complex.exp (2 * I * Real.pi * j / (2 * z + 1)))) =
      (4 * (z : ℝ) + 2 : ℂ) ^ ((1 / 2 : ℂ) / Complex.cos (Real.pi / (2 * z + 1))) *
        (Complex.Gamma ((a + 1) / 4) / Complex.Gamma ((a + 3) / 4)) ^ ((-1 : ℂ) ^ z) *
        Complex.exp (Complex.exp (I * Real.pi / (2 * z + 1)) *
          Complex.lerchZetaDeriv (-Complex.exp (2 * I * Real.pi / (2 * z + 1))) 0
            ((2 * (z : ℂ) * a + a + 1) / 2)) := by
  have hq_pos : (0 : ℝ) < 2 * (z : ℝ) + 1 := by positivity
  have hq_ne := two_mul_add_one_ne_zero z
  obtain ⟨ha₁, ha₂, ha₃, ha₄⟩ := lerchZeta_third_arg_ne_zero ha
  have hm_bot : -exp (2 * I * Real.pi / (2 * z + 1)) ∉ ofReal '' Ici (1 : ℝ) := by
    rw [show 2 * I * (Real.pi : ℂ) / (2 * z + 1) =
      2 * I * (((Real.pi / (2 * (z : ℝ) + 1) : ℝ) : ℂ)) by push_cast; ring]
    refine neg_exp_two_I_mul_not_mem_of_abs_re_lt ?_
    rw [ofReal_re, abs_of_pos (div_pos Real.pi_pos hq_pos)]
    exact div_lt_div_of_pos_left Real.pi_pos zero_lt_two
      (by linarith [show (1 : ℝ) ≤ z by exact_mod_cast hz])
  have hexp_pi : exp (I * Real.pi) = -1 := by rw [mul_comm]; exact exp_pi_mul_I
  have h0 := deriv_lerchZeta_double_sum 0 a Real.pi 0 z hm_bot (fun p hp ↦ by
    obtain rfl := Nat.le_zero.mp hp; rw [pow_zero, mul_one, mul_right_comm 2 I, exp_two_pi_mul_I]
    exact neg_one_not_mem_ofReal_Ici_one) ha
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, cpow_zero, log_one,
    zero_mul, zero_sub, inv_one, mul_one, one_mul, neg_zero, hexp_pi, Nat.cast_zero, zpow_neg_one,
    show exp (2 * I * Real.pi) = 1 by rw [mul_right_comm]; exact exp_two_pi_mul_I] at h0
  rw [lerchZeta_zero_snd hm_bot ha₄] at h0
  let q : ℂ := 2 * (z : ℂ) + 1; let v₀ : ℂ := (a + 1) / 2
  let vₘ (j : ℕ) : ℂ := (a - 2 * (j : ℂ) / q + 1) / 2
  let vₚ (j : ℕ) : ℂ := (a + 2 * (j : ℂ) / q + 1) / 2
  let eₘ (j : ℕ) : ℂ := exp (-2 * I * Real.pi * j / q)
  let eₚ (j : ℕ) : ℂ := exp (2 * I * Real.pi * j / q)
  let G (v : ℂ) : ℂ := Gamma ((v + 1) / 2) / Gamma (v / 2)
  let R_d : ℂ := exp (I * Real.pi / q) *
    lerchZetaDeriv (-exp (2 * I * Real.pi / q)) 0 ((2 * (z : ℂ) * a + a + 1) / 2)
  have hcos_id : exp (I * Real.pi / q) * (1 - -exp (2 * I * Real.pi / q))⁻¹ =
      (2 * cos (Real.pi / q))⁻¹ := by
    have hcos2 := one_add_exp_two_I_mul (Real.pi / q)
    rw [show 2 * I * ((Real.pi : ℂ) / q) = 2 * I * Real.pi / q by ring,
      show I * ((Real.pi : ℂ) / q) = I * Real.pi / q by ring] at hcos2
    rw [sub_neg_eq_add, ← div_eq_mul_inv, eq_comm, inv_eq_iff_eq_inv, inv_div,
      eq_div_iff (exp_ne_zero _), hcos2]; ring
  have h0_simp : (∑ j ∈ Finset.Icc 1 z, (-1 : ℂ) ^ (j + z) *
        (eₘ j * lerchZetaDeriv (-1) 0 (vₘ j) + eₚ j * lerchZetaDeriv (-1) 0 (vₚ j))) =
      -((-1 : ℂ) ^ z * lerchZetaDeriv (-1) 0 v₀) - log q / (2 * cos (Real.pi / q)) - R_d := by
    have hsum_j (j : ℕ) : (-1 : ℂ) ^ (j + z + 1) *
          exp (I * Real.pi * (-2 * (j : ℂ) + 2 * z + 1) * q⁻¹) *
          -(lerchZetaDeriv (-1) 0 ((a + 1 - 2 * (j : ℂ) / q) / 2) + exp (4 * I * (j : ℂ) *
            Real.pi * q⁻¹) * lerchZetaDeriv (-1) 0 ((j : ℂ) / q + (a + 1) / 2)) =
        -((-1 : ℂ) ^ (j + z) * (eₘ j * lerchZetaDeriv (-1) 0 (vₘ j) +
          eₚ j * lerchZetaDeriv (-1) 0 (vₚ j))) := by
      have he1 : exp (I * Real.pi * (-2 * (j : ℂ) + 2 * z + 1) * q⁻¹) = -eₘ j := by
        rw [show I * Real.pi * (-2 * (j : ℂ) + 2 * z + 1) * q⁻¹ = I * Real.pi +
          (-2 * I * Real.pi * j / q) by dsimp [q]; field_simp [hq_ne]; ring,
          exp_add, hexp_pi, neg_one_mul]
      have he2 : eₘ j * exp (4 * I * (j : ℂ) * Real.pi * q⁻¹) = eₚ j := by
        dsimp [eₘ, eₚ]; rw [← exp_add]; congr 1; field_simp [hq_ne]; ring
      rw [pow_succ (-1 : ℂ), he1, show (a + 1 - 2 * (j : ℂ) / q) / 2 = vₘ j by dsimp [vₘ]; ring,
        show (j : ℂ) / q + (a + 1) / 2 = vₚ j by dsimp [vₚ]; ring]
      linear_combination -(-1 : ℂ) ^ (j + z) * lerchZetaDeriv (-1) 0 (vₚ j) * he2
    dsimp only [q, v₀, R_d] at *
    rw [show ((-1 : ℂ) ^ (z + 1) + 1) * -1 * -lerchZetaDeriv (-1) 0 ((a + 1) / 2) =
        lerchZetaDeriv (-1) 0 ((a + 1) / 2) - (-1 : ℂ) ^ z * lerchZetaDeriv (-1) 0 ((a + 1) / 2)
        by rw [pow_succ]; ring, Finset.sum_congr rfl fun j _ ↦ hsum_j j, Finset.sum_neg_distrib,
      one_div, log_inv _ (by rw [show (2 * (z : ℂ) + 1) = ((2 * (z : ℝ) + 1 : ℝ) : ℂ) by
        push_cast; rfl, arg_ofReal_of_nonneg hq_pos.le]; exact Real.pi_pos.ne), mul_sub] at h0
    simp only [neg_mul, mul_neg] at h0; rw [mul_comm (log _), ← mul_assoc, hcos_id] at h0
    linear_combination -h0
  have hgam_ne : ∀ {v : ℂ}, (∀ l : ℕ, v + l ≠ 0) → G v ≠ 0 :=
    fun hv ↦ div_ne_zero (gamma_succ_half_ne hv) (gamma_half_ne hv)
  have hphi {v : ℂ} (hv : ∀ l : ℕ, v + l ≠ 0) :
      lerchZetaDeriv (-1) 0 v = -((Real.log (Real.sqrt 2) : ℂ) + log (G v)) := by
    have h := log_gamma_quot_eq_neg_lerchZetaDeriv_neg_one_zero hv
    rw [mul_div_assoc, log_ofReal_mul (Real.sqrt_pos.mpr zero_lt_two) (hgam_ne hv)] at h
    linear_combination h
  have ha0 : ∀ l : ℕ, v₀ + l ≠ 0 := by simpa [v₀] using ha₁ 0
  have hv₁ (j : ℕ) (hj : j ∈ Finset.Icc 1 z) (l : ℕ) : vₘ j + l ≠ 0 := by
    convert ha₂ 0 j hj l using 2; dsimp [vₘ, q]; ring
  have hv₂ (j : ℕ) (hj : j ∈ Finset.Icc 1 z) (l : ℕ) : vₚ j + l ≠ 0 := by
    convert ha₃ 0 j hj l using 2; dsimp [vₚ, q]; ring
  have hlog42 : (Real.log (Real.sqrt 2) : ℂ) / cos (Real.pi / q) + log q / (2 * cos (Real.pi / q)) =
      ((1 / 2 : ℂ) / cos (Real.pi / q)) * log (4 * (z : ℝ) + 2 : ℂ) := by
    rw [Real.log_sqrt zero_le_two,
      show q = ((2 * (z : ℝ) + 1 : ℝ) : ℂ) by dsimp [q]; push_cast; rfl,
      show (4 * (z : ℝ) + 2 : ℂ) = ((4 * (z : ℝ) + 2 : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_log hq_pos.le, ← ofReal_log (by positivity : 0 ≤ 4 * (z : ℝ) + 2),
      show (4 * (z : ℝ) + 2 : ℝ) = 2 * (2 * (z : ℝ) + 1) by ring,
      Real.log_mul two_ne_zero hq_pos.ne']; push_cast; ring
  have hlog_eq : (∑ j ∈ Finset.Icc 1 z, (((-1 : ℂ) ^ (j + z) * eₘ j) * log (G (vₘ j)) +
        ((-1 : ℂ) ^ (j + z) * eₚ j) * log (G (vₚ j)))) =
      ((1 / 2 : ℂ) / cos (Real.pi / q)) * log (4 * (z : ℝ) + 2 : ℂ) +
        ((-1 : ℂ) ^ z * (-log (G v₀))) + R_d := by
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [hphi (hv₁ j hj), hphi (hv₂ j hj)],
      hphi ha0] at h0_simp
    have hsplit : (∑ j ∈ Finset.Icc 1 z, (-1 : ℂ) ^ (j + z) *
          (eₘ j * -((Real.log (Real.sqrt 2) : ℂ) + log (G (vₘ j))) + eₚ j *
            -((Real.log (Real.sqrt 2) : ℂ) + log (G (vₚ j))))) + (∑ j ∈ Finset.Icc 1 z,
          (-1 : ℂ) ^ (j + z) * (eₘ j + eₚ j)) * (Real.log (Real.sqrt 2) : ℂ) +
        ∑ j ∈ Finset.Icc 1 z, (((-1 : ℂ) ^ (j + z) * eₘ j) * log (G (vₘ j)) +
          ((-1 : ℂ) ^ (j + z) * eₚ j) * log (G (vₚ j))) = 0 := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun _ _ ↦ by ring
    linear_combination hsplit - h0_simp + hlog42 -
      (Real.log (Real.sqrt 2) : ℂ) * sum_cos_eq_neg_inv_cos z
  have hexp := congrArg exp hlog_eq; rw [exp_sum, exp_add, exp_add] at hexp
  refine Eq.trans ?_ (hexp.trans ?_)
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hG1 : G (vₘ j) = Gamma ((a - 2 * (j : ℂ) / (2 * z + 1) + 3) / 4) /
        Gamma ((a - 2 * (j : ℂ) / (2 * z + 1) + 1) / 4) := by dsimp [G, vₘ, q]; congr 2 <;> ring
    have hG2 : G (vₚ j) = Gamma ((a + 2 * (j : ℂ) / (2 * z + 1) + 3) / 4) /
        Gamma ((a + 2 * (j : ℂ) / (2 * z + 1) + 1) / 4) := by dsimp [G, vₚ, q]; congr 2 <;> ring
    rw [exp_add, ← hG1, ← hG2, cpow_def_of_ne_zero (hgam_ne (hv₁ j hj)),
      cpow_def_of_ne_zero (hgam_ne (hv₂ j hj)), mul_comm (log _), mul_comm (log _)]
  · congr 1; congr 1
    · rw [mul_comm ((1 / 2 : ℂ) / _), ← cpow_def_of_ne_zero
        (by exact_mod_cast (by positivity : (0 : ℝ) < 4 * z + 2).ne')]
    · rw [show (-1 : ℂ) ^ z = (((-1 : ℤ) ^ z : ℤ) : ℂ) by push_cast; rfl, cpow_intCast,
        exp_int_mul, exp_neg, exp_log (hgam_ne ha0), show G v₀ = Gamma ((a + 3) / 4) /
          Gamma ((a + 1) / 4) by dsimp [G, v₀]; congr 2 <;> ring, inv_div]

/-- Explicit log-Gamma evaluation of $\Phi'(-(-1)^{2/3}, 0, 5/4)$ (`Example 8.2`). -/
theorem lerchZetaDeriv_neg_cube_root_five_fourths :
    -(-1 : ℂ) ^ (2 / 3 : ℂ) *
        Complex.log ((Complex.Gamma (3 / 8) *
            (Complex.Gamma (5 / 24) / Complex.Gamma (17 / 24)) ^ ((-1 : ℂ) ^ (1 / 3 : ℂ)) *
            (Complex.Gamma (25 / 24) / Complex.Gamma (13 / 24)) ^ ((-1 : ℂ) ^ (2 / 3 : ℂ))) /
          (6 * Complex.Gamma (7 / 8))) =
      Complex.lerchZetaDeriv (-((-1 : ℂ) ^ (2 / 3 : ℂ))) 0 (5 / 4) := by
  have h81 := gamma_quotient_complex_pow_prod (a := 1 / 2) (z := 1) le_rfl fun l h ↦ by
    have hr := congrArg re h; simp at hr; linarith [Nat.cast_nonneg (α := ℝ) l]
  have hc13 : (-1 : ℂ) ^ (1 / 3 : ℂ) = exp (I * Real.pi / 3) := by
    rw [cpow_def_of_ne_zero (by norm_num), log_neg_one]; congr 1; ring
  have hc23 : (-1 : ℂ) ^ (2 / 3 : ℂ) = exp (2 * I * Real.pi / 3) := by
    rw [cpow_def_of_ne_zero (by norm_num), log_neg_one]; congr 1; ring
  have hpow_inv : (Gamma (17 / 24) / Gamma (5 / 24)) ^ exp (-2 * I * Real.pi / 3) =
      (Gamma (5 / 24) / Gamma (17 / 24)) ^ ((-1 : ℂ) ^ (1 / 3 : ℂ)) := by
    let r₁ : ℝ := Real.Gamma (5 / 24) / Real.Gamma (17 / 24)
    have hr1 : 0 < r₁ :=
      div_pos (Real.Gamma_pos_of_pos (by norm_num)) (Real.Gamma_pos_of_pos (by norm_num))
    have hr1c : Gamma (5 / 24) / Gamma (17 / 24) = (r₁ : ℂ) := by
      dsimp [r₁]; norm_num [← Gamma_ofReal]
    rw [show exp (-2 * I * Real.pi / 3) = -((-1 : ℂ) ^ (1 / 3 : ℂ)) by rw [hc13, show -2 * I *
        (Real.pi : ℂ) / 3 = I * Real.pi / 3 - Real.pi * I by ring, exp_sub, exp_pi_mul_I,
        div_neg, div_one], ← inv_div, hr1c, cpow_def_of_ne_zero (inv_ne_zero (ofReal_ne_zero.mpr
        hr1.ne')), cpow_def_of_ne_zero (ofReal_ne_zero.mpr hr1.ne'), log_inv _ (by
        rw [arg_ofReal_of_nonneg hr1.le]; exact Real.pi_pos.ne)]; congr 1; ring
  have hg38 : Gamma (3 / 8) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  have hg78 : Gamma (7 / 8) ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  have hcos3 : cos (Real.pi / 3) = 1 / 2 := by rw [show (Real.pi : ℂ) / 3 =
    ((Real.pi / 3 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cos, Real.cos_pi_div_three]; norm_num
  rw [show Finset.Icc 1 1 = {1} by decide, Finset.prod_singleton] at h81; norm_num [hcos3] at h81
  rw [cpow_neg_one, inv_div, show -(2 * I * (Real.pi : ℂ)) / 3 = -2 * I * Real.pi / 3 by ring,
    hpow_inv, show (2 : ℂ) * I * Real.pi / 3 = 2 * I * Real.pi / 3 by rfl, ← hc13, ← hc23] at h81
  have hexp_eq : (Gamma (3 / 8) * (Gamma (5 / 24) / Gamma (17 / 24)) ^ ((-1 : ℂ) ^ (1 / 3 : ℂ)) *
        (Gamma (25 / 24) / Gamma (13 / 24)) ^ ((-1 : ℂ) ^ (2 / 3 : ℂ))) / (6 * Gamma (7 / 8)) =
      exp ((-1 : ℂ) ^ (1 / 3 : ℂ) * lerchZetaDeriv (-((-1 : ℂ) ^ (2 / 3 : ℂ))) 0 (5 / 4)) := by
    rw [div_eq_iff (mul_ne_zero (by norm_num) hg78), mul_assoc (Gamma (3 / 8)), h81]
    field_simp [hg38, hg78]
  let z₀ : ℂ := -((-1 : ℂ) ^ (2 / 3 : ℂ))
  have hz₀_val : z₀ = 1 / 2 - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * I := by
    dsimp [z₀]; rw [hc23, show 2 * I * (Real.pi : ℂ) / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * I by
        push_cast; ring, exp_mul_I, ← ofReal_cos, ← ofReal_sin, show 2 * Real.pi / 3 =
        Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three,
      Real.sin_pi_div_three]; push_cast; ring
  have hz₀_re : z₀.re = 1 / 2 := by rw [hz₀_val]; simp
  have hz₀_norm : ‖z₀‖ = 1 := by dsimp [z₀]; rw [norm_neg, hc23, norm_exp,
    show (2 * I * (Real.pi : ℂ) / 3).re = 0 by simp, Real.exp_zero]
  have h1z₀_norm : ‖1 - z₀‖ = 1 := by
    have : ‖1 - z₀‖ ^ 2 = 1 := by
      rw [← normSq_eq_norm_sq, normSq_apply, hz₀_val]; simp [sub_re, sub_im]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    nlinarith [norm_nonneg (1 - z₀)]
  have hnorm_deriv : ‖lerchZetaDeriv z₀ 0 (5 / 4)‖ ≤ 5 / 2 := by
    rw [lerchZetaDeriv_zero_eq_integral hz₀_re.le (by norm_num)]
    refine (norm_integral_le_of_norm_le ((integrableOn_exp_neg_Ioi 0).const_mul _) ?_).trans_eq
      (by rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one])
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hinv := inv_norm_one_sub_mul_exp_neg_le hz₀_re.le ht.le
    have h1 : ‖(exp (-((t / 4 : ℝ) : ℂ)) - 1) / (1 - z₀ * exp (-(t : ℂ)))‖ ≤ t / 2 := by
      rw [norm_div, div_eq_mul_inv]; exact (mul_le_mul (norm_exp_neg_sub_one_le (by linarith)) hinv
        (by positivity) (by positivity)).trans_eq (by ring)
    have h2 : ‖z₀ * (exp (-(t : ℂ)) - 1) / ((1 - z₀ * exp (-(t : ℂ))) * (1 - z₀))‖ ≤ 2 * t := by
      rw [norm_div, norm_mul, norm_mul, hz₀_norm, one_mul, h1z₀_norm, mul_one, div_eq_mul_inv]
      exact (mul_le_mul (norm_exp_neg_sub_one_le ht.le) hinv (by positivity)
        (by positivity)).trans_eq (by ring)
    rw [norm_div, norm_real, Real.norm_of_nonneg ht.le, show lerchZeroKernelGen z₀ (5 / 4) t =
        exp (-(t : ℂ)) * ((exp (-((t / 4 : ℝ) : ℂ)) - 1) / (1 - z₀ * exp (-(t : ℂ))) +
          z₀ * (exp (-(t : ℂ)) - 1) / ((1 - z₀ * exp (-(t : ℂ))) * (1 - z₀))) by
        rw [lerchZeroKernelGen_eq hz₀_re.le ht.le, show exp (-(5 / 4 : ℂ) * t) =
          exp (-(t : ℂ)) * exp (-((t / 4 : ℝ) : ℂ)) by rw [← exp_add]; congr 1; push_cast; ring]
        ring, norm_mul, norm_exp_neg_ofReal, div_le_iff₀ ht]
    exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1 h2))
      (Real.exp_pos _).le).trans_eq (by ring)
  have hw_norm : ‖(-1 : ℂ) ^ (1 / 3 : ℂ) * lerchZetaDeriv z₀ 0 (5 / 4)‖ < Real.pi := by
    rw [norm_mul, hc13, norm_exp, show (I * (Real.pi : ℂ) / 3).re = 0 by simp, Real.exp_zero,
      one_mul]; exact hnorm_deriv.trans_lt (by linarith [Real.pi_gt_three])
  have hlog := congrArg log hexp_eq; have him_abs := (abs_im_le_norm _).trans_lt hw_norm
  rw [log_exp (abs_lt.mp him_abs).1 (abs_lt.mp him_abs).2.le] at hlog
  have hmul_c : -(-1 : ℂ) ^ (2 / 3 : ℂ) * (-1 : ℂ) ^ (1 / 3 : ℂ) = 1 := by
    rw [hc23, hc13, neg_mul, ← exp_add, show 2 * I * (Real.pi : ℂ) / 3 + I * Real.pi / 3 =
      Real.pi * I by ring, exp_pi_mul_I, neg_neg]
  rw [show -(-1 : ℂ) ^ (2 / 3 : ℂ) * log _ = (-(-1 : ℂ) ^ (2 / 3 : ℂ) * (-1 : ℂ) ^ (1 / 3 : ℂ)) *
    lerchZetaDeriv z₀ 0 (5 / 4) by rw [hlog]; ring, hmul_c, one_mul]

end Papers.arxiv_2309_03342
