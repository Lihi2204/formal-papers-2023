module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Eterović, Adele Padgett, "Some
   equations involving the gamma function", arXiv:2310.01658, https://arxiv.org/abs/2310.01658,
   DOI: https://doi.org/10.1090/tran/9361. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01658.BoxBounds
public import Papers.arxiv_2310_01658.Polydisks

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Stirling Calibration and Sector-Polydisk Containment for Conformal Boxes

Formalization of the circular-arc Stirling intermediate-value point selection and containment of
uniform-shift conformal boxes `closure (gammaBox β_i R_i)` inside `sectorPolydisk` (Section 4.2,
lines 1053–1095) of Sebastian Eterović and Adele Padgett, *Some equations involving the gamma
function*, `arXiv:2310.01658` (`transAMS.tex`), under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2310.01658».exists_arc_point_norm_Gamma_eq`: locates `ξ_i ∈ Q_{α,0}` of norm `r`
  near ray angle `θ₀` with prescribed `‖Γ(ξ_i)‖ = L` and `Re ξ_i ≥ 2`.
- `Papers.«arxiv-2310.01658».norm_sub_le_four_of_mem_closure_gammaBox`,
  `Papers.«arxiv-2310.01658».mem_sectorPolydisk_of_norm_sub_le_four`: uniform conformal-box diameter
  and sector-polydisk inclusion at large radius `r`.

## Source correspondence

- Proof of Theorem 1.1 (`\label{thm:ecforgamma}`, lines 1053–1095):
  `exists_arc_point_norm_Gamma_eq`, `norm_sub_le_four_of_mem_closure_gammaBox`,
  `mem_sectorPolydisk_of_norm_sub_le_four`.

## Formalization notes

- Uses independent Stirling-calibrated inner levels `r_{in,i} = (a_i / 4) r^{d_i - 1}` and uniform
  conformal-box shift `m = 2` to avoid branch-modulus ties and coupled `ξ` dependence; see
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2310_01658

open Complex Filter Metric MvPolynomial Set Topology
open scoped Real

/-! ### 1. Elementary Arc and Stirling Estimates in `Complex.gammaQuadrant` -/

section ArcHelpers

/-- Elementary inequality `Real.log x ≤ 2 * Real.sqrt x` for `x > 0`. -/
lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at h1
  linarith

/-- Chord-arc bound `‖exp(θ i) - 1‖ ≤ |θ|` for real angles. -/
lemma norm_exp_mul_I_sub_one_le (θ : ℝ) : ‖Complex.exp ((θ : ℂ) * I) - 1‖ ≤ |θ| := by
  let f : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * I)
  have hd (t : ℝ) : HasDerivAt f (Complex.exp ((t : ℂ) * I) * I) t := by
    have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * I) I t := by
      simpa using ((hasDerivAt_id (t : ℂ)).comp_ofReal).mul_const I
    simpa only [Function.comp_def] using h1.cexp
  have hnorm (t : ℝ) : ‖Complex.exp ((t : ℂ) * I) * I‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, norm_I, mul_one]
  simpa [f, Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f)
    (f' := fun t ↦ Complex.exp ((t : ℂ) * I) * I) (C := 1) (s := Set.univ)
    (fun t _ ↦ (hd t).hasDerivWithinAt) (fun t _ ↦ hnorm t) convex_univ (mem_univ 0) (mem_univ θ)

private lemma nonpole_of_re_pos {z : ℂ} (hz : 0 < z.re) (m : ℕ) : z ≠ -(m : ℂ) := fun h ↦ by
  have hr := congrArg Complex.re h
  simp only [neg_re, natCast_re] at hr
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma norm_Gamma_pos_of_re_pos {z : ℂ} (hz : 0 < z.re) : 0 < ‖Complex.Gamma z‖ :=
  norm_pos_iff.mpr (Complex.Gamma_ne_zero (nonpole_of_re_pos hz))

/-- Every point in `Complex.gammaQuadrant` has principal argument in `(0, π / 2)`. -/
lemma arg_mem_Ioo_of_mem_gammaQuadrant {z : ℂ} (hz : z ∈ Complex.gammaQuadrant) :
    0 < z.arg ∧ z.arg < Real.pi / 2 := by
  have hre : 0 < z.re := Real.gammaMinPos_pos.trans (Complex.mem_gammaQuadrant_iff.mp hz).1
  have him : 0 < z.im := (Complex.mem_gammaQuadrant_iff.mp hz).2
  have habs := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have harg_pos : 0 < z.arg := by
    by_contra hle
    push Not at hle
    have hsin_pos : 0 < Real.sin z.arg := by
      rw [Complex.sin_arg]
      exact div_pos him (norm_pos_iff.mpr fun h ↦ by simp [h] at him)
    linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (Complex.neg_pi_lt_arg z).le]
  exact ⟨harg_pos, (abs_lt.mp habs).2⟩

private lemma polar_arc_props {ρ t : ℝ} (hρ : 0 < ρ) (ht0 : 0 < t) (htpi : t < Real.pi / 2) :
    let z : ℂ := (ρ : ℂ) * Complex.exp ((t : ℂ) * I)
    z.re = ρ * Real.cos t ∧ z.im = ρ * Real.sin t ∧
      0 < z.re ∧ 0 < z.im ∧ ‖z‖ = ρ ∧ z.arg = t := by
  intro z
  have hz_eq : z = ((ρ * Real.cos t : ℝ) : ℂ) + ((ρ * Real.sin t : ℝ) : ℂ) * I := by
    dsimp only [z]; rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  have hre : z.re = ρ * Real.cos t := by
    rw [hz_eq]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
  have him : z.im = ρ * Real.sin t := by
    rw [hz_eq]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
  have hcos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], htpi⟩
  have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_pos])
  have hnorm : ‖z‖ = ρ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le, Complex.norm_exp_ofReal_mul_I,
      mul_one]
  have harg : z.arg = t := by
    rw [show z = (ρ : ℂ) * Complex.exp ((t : ℂ) * I) from rfl,
      Complex.arg_real_mul _ hρ, Complex.arg_exp_mul_I,
      (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]
  exact ⟨hre, him, by rw [hre]; positivity, by rw [him]; positivity, hnorm, harg⟩

private lemma cos_ge_half_of_le_half {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) :
    1 / 2 ≤ Real.cos δ := by
  have hanti := Real.strictAntiOn_cos.antitoneOn
    (show δ ∈ Set.Icc 0 Real.pi from ⟨h0, by linarith [Real.pi_gt_three]⟩)
    (show Real.pi / 3 ∈ Set.Icc 0 Real.pi from ⟨by positivity, by linarith [Real.pi_pos]⟩)
    (by linarith [Real.pi_gt_three])
  rwa [Real.cos_pi_div_three] at hanti

/-- Stirling endpoint bounds along the circular arc `t ↦ ρ e^{i t}` for
`t ∈ [π/2 - 8/log r, π/2 - 1/ρ]`. -/
private lemma arc_stirling_endpoints {ρ r r_in X_dig : ℝ}
    (hr_exp : Real.exp 16 ≤ r) (hρ_ge : r ≤ ρ) (hrin_pos : 0 < r_in) (hX_ge : 2 ≤ X_dig)
    (hdom : X_dig * Real.log ρ + 5 + |Real.log r_in| < r / 2) :
    let δ : ℝ := 8 / Real.log r
    let t_lo : ℝ := Real.pi / 2 - δ
    let t_hi : ℝ := Real.pi / 2 - 1 / ρ
    let γ : ℝ → ℂ := fun t ↦ (ρ : ℂ) * Complex.exp ((t : ℂ) * I)
    t_lo ≤ t_hi ∧ 1 < t_lo ∧ t_hi < Real.pi / 2 ∧
    (∀ t ∈ Set.Icc t_lo t_hi,
      |Real.log ‖Complex.Gamma (γ t)‖ -
        ((ρ * Real.cos t - 1 / 2) * Real.log ρ - ρ * Real.sin t * t - ρ * Real.cos t +
          Real.log (2 * Real.pi) / 2)| ≤ 1) ∧
    r_in < ‖Complex.Gamma (γ t_lo)‖ ∧ ‖Complex.Gamma (γ t_hi)‖ < r_in := by
  have hr_gt16 : 16 < r :=
    lt_of_lt_of_le (by linarith [Real.add_one_lt_exp (by norm_num : (16 : ℝ) ≠ 0)]) hr_exp
  have hr_pos : 0 < r := by linarith
  have hρ_pos : 0 < ρ := by linarith
  have hlogr_ge : 16 ≤ Real.log r := (Real.le_log_iff_exp_le hr_pos).mpr hr_exp
  have hlogρ_ge : 16 ≤ Real.log ρ := hlogr_ge.trans (Real.log_le_log hr_pos hρ_ge)
  have hlogr_pos : 0 < Real.log r := by linarith
  have hlogρ_pos : 0 < Real.log ρ := by linarith
  set δ : ℝ := 8 / Real.log r
  set t_lo : ℝ := Real.pi / 2 - δ
  set t_hi : ℝ := Real.pi / 2 - 1 / ρ
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 2 := by rw [div_le_iff₀ hlogr_pos]; linarith
  have hinvρ_le : 1 / ρ ≤ 1 / 2 := by rw [div_le_iff₀ hρ_pos]; linarith
  have hinvρ_lt_δ : 1 / ρ < δ := by
    have hlr : Real.log r ≤ r := (Real.log_le_sub_one_of_pos hr_pos).trans (by linarith)
    rw [div_lt_div_iff₀ hρ_pos hlogr_pos]
    linarith [mul_le_mul_of_nonneg_left hρ_ge (by norm_num : (0 : ℝ) ≤ 8)]
  have ht_le : t_lo ≤ t_hi := by dsimp only [t_lo, t_hi]; linarith
  have ht_lo_gt1 : 1 < t_lo := by dsimp only [t_lo]; linarith [Real.pi_gt_three]
  have ht_hi_lt : t_hi < Real.pi / 2 := by dsimp only [t_hi]; linarith [div_pos one_pos hρ_pos]
  have hlog2pi_pos : 0 < Real.log (2 * Real.pi) / 2 :=
    half_pos (Real.log_pos (by linarith [Real.pi_gt_three]))
  have hlog2pi_lt : Real.log (2 * Real.pi) / 2 < 4 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity),
      Real.pi_lt_four]
  have h2divρ : 2 / ρ ≤ 1 := by rw [div_le_one hρ_pos]; linarith
  let γ : ℝ → ℂ := fun t ↦ (ρ : ℂ) * Complex.exp ((t : ℂ) * I)
  have hstirling (t : ℝ) (ht : t ∈ Set.Icc t_lo t_hi) :
      |Real.log ‖Complex.Gamma (γ t)‖ -
        ((ρ * Real.cos t - 1 / 2) * Real.log ρ - ρ * Real.sin t * t - ρ * Real.cos t +
          Real.log (2 * Real.pi) / 2)| ≤ 1 := by
    have hp := polar_arc_props hρ_pos (by linarith [ht.1]) (lt_of_le_of_lt ht.2 ht_hi_lt)
    have hst := Complex.abs_log_norm_Gamma_sub_stirling_le_of_re_pos hp.2.2.1
    rw [hp.1, hp.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2] at hst
    exact hst.trans h2divρ
  refine ⟨ht_le, ht_lo_gt1, ht_hi_lt, hstirling, ?_, ?_⟩
  · have hst := (abs_le.mp (hstirling t_lo (left_mem_Icc.mpr ht_le))).1
    rw [show Real.cos t_lo = Real.sin δ from Real.cos_pi_div_two_sub δ,
      show Real.sin t_lo = Real.cos δ from Real.sin_pi_div_two_sub δ] at hst
    have hsin_lo : δ / 2 < Real.sin δ := by
      have hcube := Real.sin_gt_sub_cube hδ_pos
      have hδ3 : δ ^ 3 / 6 ≤ δ / 24 := by
        calc δ ^ 3 / 6 = δ * δ ^ 2 / 6 := by ring
          _ ≤ δ * (1 / 4) / 6 := by gcongr; nlinarith
          _ = δ / 24 := by ring
      linarith
    have hsin_hi : Real.sin δ ≤ δ := Real.sin_le hδ_pos.le
    have hterm1 : 4 ≤ Real.sin δ * Real.log ρ := by
      have h1 : (δ / 2) * Real.log r = 4 := by dsimp only [δ]; field_simp [hlogr_pos.ne']; ring
      linarith [mul_le_mul hsin_lo.le (Real.log_le_log hr_pos hρ_ge) hlogr_pos.le (by linarith)]
    have hterm2 : Real.cos δ * t_lo ≤ 2 := by
      calc Real.cos δ * t_lo ≤ 1 * 2 :=
            mul_le_mul (Real.cos_le_one δ) (by dsimp only [t_lo]; linarith [Real.pi_lt_four])
              (by linarith) zero_le_one
        _ = 2 := one_mul 2
    have hmulρ : 3 / 2 * ρ ≤
        ρ * Real.sin δ * Real.log ρ - ρ * Real.cos δ * t_lo - ρ * Real.sin δ := by
      have h := mul_le_mul_of_nonneg_left
        (show 3 / 2 ≤ Real.sin δ * Real.log ρ - Real.cos δ * t_lo - Real.sin δ by linarith)
          hρ_pos.le
      linarith
    have hlogρ_le_ρ : Real.log ρ ≤ ρ := (Real.log_le_sub_one_of_pos hρ_pos).trans (by linarith)
    have hlog_rin_lt : Real.log r_in < r - 1 := by
      have h2 : 0 ≤ X_dig * Real.log ρ := by positivity
      linarith [le_abs_self (Real.log r_in)]
    have hGpos := norm_Gamma_pos_of_re_pos
      (polar_arc_props hρ_pos (by linarith) (lt_of_le_of_lt ht_le ht_hi_lt)).2.2.1
    exact (Real.log_lt_log_iff hrin_pos hGpos).mp (by linarith)
  · have hst := (abs_le.mp (hstirling t_hi (right_mem_Icc.mpr ht_le))).2
    rw [show Real.cos t_hi = Real.sin (1 / ρ) from Real.cos_pi_div_two_sub (1 / ρ),
      show Real.sin t_hi = Real.cos (1 / ρ) from Real.sin_pi_div_two_sub (1 / ρ)] at hst
    have hsin_le : Real.sin (1 / ρ) ≤ 1 / ρ := Real.sin_le (by positivity)
    have hsin_nn : 0 ≤ Real.sin (1 / ρ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_gt_three])
    have hcos_ge : 1 / 2 ≤ Real.cos (1 / ρ) := cos_ge_half_of_le_half (by positivity) hinvρ_le
    have hterm1 : ρ * Real.sin (1 / ρ) * Real.log ρ ≤ Real.log ρ := by
      have h1 : ρ * Real.sin (1 / ρ) ≤ 1 := by
        calc ρ * Real.sin (1 / ρ) ≤ ρ * (1 / ρ) := mul_le_mul_of_nonneg_left hsin_le hρ_pos.le
          _ = 1 := mul_one_div_cancel hρ_pos.ne'
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 hlogρ_pos.le
    have hterm2 : ρ / 2 ≤ ρ * Real.cos (1 / ρ) * t_hi := by
      have ht_hi_gt1 : 1 < t_hi := lt_of_lt_of_le ht_lo_gt1 ht_le
      calc ρ / 2 = ρ * (1 / 2) * 1 := by ring
        _ ≤ ρ * Real.cos (1 / ρ) * t_hi := by gcongr
    have hρsin_nn : 0 ≤ ρ * Real.sin (1 / ρ) := mul_nonneg hρ_pos.le hsin_nn
    have hhalf_le : (1 / 2) * Real.log ρ ≤ X_dig * Real.log ρ :=
      mul_le_mul_of_nonneg_right (by linarith) hlogρ_pos.le
    have hGpos := norm_Gamma_pos_of_re_pos (polar_arc_props hρ_pos (by linarith) ht_hi_lt).2.2.1
    exact (Real.log_lt_log_iff hGpos hrin_pos).mp (by linarith [neg_le_abs (Real.log r_in)])

/-- Existence of a point of modulus `r` near ray angle `θ₀` where `‖Γ(z)‖` attains a prescribed
intermediate level. -/
lemma exists_arc_point_norm_Gamma_eq {ρ r r_in X_dig : ℝ}
    (hr_exp : Real.exp 16 ≤ r) (hρ_ge : r ≤ ρ) (hrin_pos : 0 < r_in) (hX_ge : 2 ≤ X_dig)
    (hdom : X_dig * Real.log ρ + 5 + |Real.log r_in| < r / 2) :
    ∃ t ∈ Set.Icc (Real.pi / 2 - 8 / Real.log r) (Real.pi / 2 - 1 / ρ),
      let z : ℂ := (ρ : ℂ) * Complex.exp ((t : ℂ) * I)
      z ∈ Complex.gammaQuadrant ∧ X_dig ≤ z.re ∧ ‖z‖ = ρ ∧ z.arg = t ∧
        ‖Complex.Gamma z‖ = r_in := by
  have hr_gt16 : 16 < r :=
    lt_of_lt_of_le (by linarith [Real.add_one_lt_exp (by norm_num : (16 : ℝ) ≠ 0)]) hr_exp
  have hr_pos : 0 < r := by linarith
  have hρ_pos : 0 < ρ := by linarith
  have hlogr_ge : 16 ≤ Real.log r := (Real.le_log_iff_exp_le hr_pos).mpr hr_exp
  have hlogρ_pos : 0 < Real.log ρ := by linarith [hlogr_ge.trans (Real.log_le_log hr_pos hρ_ge)]
  set δ : ℝ := 8 / Real.log r
  set t_lo : ℝ := Real.pi / 2 - δ
  set t_hi : ℝ := Real.pi / 2 - 1 / ρ
  let γ : ℝ → ℂ := fun t ↦ (ρ : ℂ) * Complex.exp ((t : ℂ) * I)
  obtain ⟨ht_le, ht_lo_gt1, ht_hi_lt, hstirling, hlo_gt, hhi_lt⟩ :=
    arc_stirling_endpoints hr_exp hρ_ge hrin_pos hX_ge hdom
  have hcont : ContinuousOn (fun t : ℝ ↦ ‖Complex.Gamma (γ t)‖) (Set.Icc t_lo t_hi) := fun t ht ↦ by
    have hp := polar_arc_props hρ_pos (lt_trans zero_lt_one (lt_of_lt_of_le ht_lo_gt1 ht.1))
      (lt_of_le_of_lt ht.2 ht_hi_lt)
    have hγ_cont : ContinuousAt γ t := by dsimp only [γ]; fun_prop
    have hG_cont : ContinuousAt Complex.Gamma (γ t) :=
      (Complex.differentiableAt_Gamma (γ t) (nonpole_of_re_pos hp.2.2.1)).continuousAt
    exact (continuous_norm.continuousAt.comp (hG_cont.comp hγ_cont)).continuousWithinAt
  obtain ⟨t, htIcc, ht_eq⟩ := intermediate_value_Icc' ht_le hcont ⟨hhi_lt.le, hlo_gt.le⟩
  have hp := polar_arc_props hρ_pos (lt_trans zero_lt_one (lt_of_lt_of_le ht_lo_gt1 htIcc.1))
    (lt_of_le_of_lt htIcc.2 ht_hi_lt)
  have hst := (abs_le.mp (hstirling t htIcc)).2
  have hδ_le : δ ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hsin_ge : 1 / 2 ≤ Real.sin t := by
    rw [show Real.sin t = Real.cos (Real.pi / 2 - t) from (Real.cos_pi_div_two_sub t).symm]
    exact cos_ge_half_of_le_half (by linarith [htIcc.2, ht_hi_lt]) (by linarith [htIcc.1])
  have him_t : ρ / 2 ≤ ρ * Real.sin t * t := by
    have ht1 : 1 < t := lt_of_lt_of_le ht_lo_gt1 htIcc.1
    calc ρ / 2 = ρ * (1 / 2) * 1 := by ring
      _ ≤ ρ * Real.sin t * t := by gcongr
  have hlog2pi_lt : Real.log (2 * Real.pi) / 2 < 4 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity),
      Real.pi_lt_four]
  have hlog_rin_eq : Real.log ‖Complex.Gamma (γ t)‖ = Real.log r_in := congrArg Real.log ht_eq
  have hre_mul : X_dig * Real.log ρ < (γ t).re * Real.log ρ := by
    have hre_nn : 0 ≤ ρ * Real.cos t := by rw [← hp.1]; exact hp.2.2.1.le
    rw [hp.1]; linarith [neg_le_abs (Real.log r_in)]
  have hX_le : X_dig ≤ (γ t).re := (lt_of_mul_lt_mul_right hre_mul hlogρ_pos.le).le
  have hQ : γ t ∈ Complex.gammaQuadrant :=
    Complex.mem_gammaQuadrant_iff.mpr ⟨Real.gammaMinPos_lt_two.trans_le (hX_ge.trans hX_le),
      hp.2.2.2.1⟩
  exact ⟨t, htIcc, hQ, hX_le, hp.2.2.2.2.1, hp.2.2.2.2.2, ht_eq⟩

end ArcHelpers

/-! ### 2. Conformal-Box Diameter and Sector-Polydisk Containment -/

section BoxHelpers

/-- Double shift bound `‖Γ(z + 2)‖ ≥ (‖z‖² / 4) ‖Γ(z)‖` on `Complex.gammaQuadrant`. -/
lemma norm_Gamma_add_two_ge {β : ℂ} (hβ : β ∈ Complex.gammaQuadrant) :
    ‖β‖ ^ 2 * ‖Complex.Gamma β‖ ≤ ‖Complex.Gamma (β + 2)‖ := by
  have hβre : 0 < β.re := Real.gammaMinPos_pos.trans (Complex.mem_gammaQuadrant_iff.mp hβ).1
  have hβ0 : β ≠ 0 := fun h ↦ by simp [h] at hβre
  have hβ1 : β + 1 ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
  have hG2 : Complex.Gamma (β + 2) = (β + 1) * β * Complex.Gamma β := by
    rw [show β + 2 = (β + 1) + 1 by ring, Complex.Gamma_add_one _ hβ1,
      Complex.Gamma_add_one _ hβ0, mul_assoc]
  have hge : ‖β‖ ≤ ‖β + 1‖ := by
    have hsq : ‖β‖ ^ 2 ≤ ‖β + 1‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [add_re, one_re, add_im, one_im, add_zero]
      nlinarith
    nlinarith [norm_nonneg β, norm_nonneg (β + 1)]
  rw [hG2, norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg β]) (norm_nonneg _)

/-- Uniform displacement bound `‖z - ξ‖ ≤ 4` across `closure (gammaBox β R)` under Stirling
calibration. -/
lemma norm_sub_le_four_of_mem_closure_gammaBox {ξ β z : ℂ}
    (hβ : β ∈ Complex.gammaQuadrant) (hξre : 2 ≤ ξ.re) (hre_le : ξ.re ≤ β.re)
    (hdigξ : 16 * Real.pi ≤ Real.digamma ξ.re) (hdigβ : 16 * Real.pi ≤ Real.digamma β.re)
    (hβ_dist : ‖β - ξ‖ ≤ 2 * Real.pi / Real.digamma ξ.re)
    (hRgt : ‖Complex.Gamma β‖ < ‖Complex.Gamma (β + 2)‖)
    (hz : z ∈ closure (gammaBox β ‖Complex.Gamma (β + 2)‖)) :
    ‖z - ξ‖ ≤ 4 := by
  have hbox := norm_sub_le_of_mem_closure_gammaBox hβ (by norm_num : (0 : ℝ) < 2)
    hRgt le_rfl hz
  have hβre_ge2 : 2 ≤ β.re := hξre.trans hre_le
  have hinv_le : 1 / (2 * β.re) ≤ Real.pi / 2 := by
    have : 1 / (2 * β.re) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith [Real.pi_gt_three]
  have hfrac1 : (2 * (Real.pi / 2 + 1 / (2 * β.re)) + 2 * Real.pi) / Real.digamma β.re ≤ 1 := by
    rw [div_le_one (by linarith [Real.pi_pos])]; linarith [Real.pi_pos]
  have hfrac2 : 2 * Real.pi / Real.digamma ξ.re ≤ 1 := by
    rw [div_le_one (by linarith [Real.pi_pos])]; linarith [Real.pi_pos]
  have htri : ‖z - ξ‖ ≤ ‖z - β‖ + ‖β - ξ‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (z - β) (β - ξ)
  linarith

/-- Coordinatewise displacement `≤ 4` at large radius stays inside `sectorPolydisk`. -/
lemma mem_sectorPolydisk_of_norm_sub_le_four {n : ℕ} {last : Fin n} {c : Fin n → ℂ}
    {ε r C_max : ℝ} (hε : 0 < ε) (hC_ge : ∀ k, (c k).re ≤ C_max)
    (hr_inv : 1 / ε + 4 < r) (hr_ge8 : 8 ≤ r) (hr_divε : 16 * (1 + C_max) / ε < r)
    {ξ z : Fin n → ℂ} (hξ_last : ‖ξ last‖ = r) (hξ_norm : ∀ k, ‖ξ k‖ = (c k).re * r)
    (hξ_ratio : ∀ k, ‖ξ k / ξ last - c k‖ < ε / 2)
    (hzw : ‖z - ξ‖ ≤ 4) (hzlastQ : z last ∈ Complex.gammaQuadrant) :
    z ∈ sectorPolydisk last c ε 0 (Real.pi / 2) := by
  have hr_pos : 0 < r := by linarith
  have hlast_ge : r - 4 ≤ ‖z last‖ := by
    have h1 : ‖ξ last‖ ≤ ‖z last‖ + ‖z last - ξ last‖ := by
      simpa only [add_sub_cancel, norm_sub_rev] using norm_add_le (z last) (ξ last - z last)
    have h2 : ‖z last - ξ last‖ ≤ 4 := by
      simpa only [Pi.sub_apply] using (norm_le_pi_norm (z - ξ) last).trans hzw
    linarith [hξ_last]
  have hzlast_ge_half : r / 2 ≤ ‖z last‖ := by linarith
  have hzlast_ne : z last ≠ 0 := norm_pos_iff.mp (by linarith)
  have hξlast_ne : ξ last ≠ 0 := norm_pos_iff.mp (by rw [hξ_last]; exact hr_pos)
  rw [mem_sectorPolydisk_iff, mem_projPolydisk_iff]
  refine ⟨⟨by linarith, fun k ↦ ?_⟩, arg_mem_Ioo_of_mem_gammaQuadrant hzlastQ⟩
  have hdiff : z k / z last - ξ k / ξ last =
      ((z k - ξ k) * ξ last - ξ k * (z last - ξ last)) / (z last * ξ last) := by
    field_simp [hzlast_ne, hξlast_ne]; ring
  have hnum : ‖(z k - ξ k) * ξ last - ξ k * (z last - ξ last)‖ ≤ 4 * (1 + C_max) * r := by
    have hwk : ‖z k - ξ k‖ ≤ 4 := (norm_le_pi_norm (z - ξ) k).trans hzw
    have hwl : ‖z last - ξ last‖ ≤ 4 := (norm_le_pi_norm (z - ξ) last).trans hzw
    have hξk_le : ‖ξ k‖ ≤ C_max * r := by
      rw [hξ_norm k]; exact mul_le_mul_of_nonneg_right (hC_ge k) hr_pos.le
    have hC_nn : 0 ≤ C_max * r := (norm_nonneg (ξ k)).trans hξk_le
    calc ‖(z k - ξ k) * ξ last - ξ k * (z last - ξ last)‖
        ≤ ‖z k - ξ k‖ * ‖ξ last‖ + ‖ξ k‖ * ‖z last - ξ last‖ := by
          simpa only [norm_mul] using norm_sub_le ((z k - ξ k) * ξ last) (ξ k * (z last - ξ last))
      _ ≤ 4 * r + (C_max * r) * 4 := by rw [hξ_last]; gcongr
      _ = 4 * (1 + C_max) * r := by ring
  have hden_ge : (r / 2) * r ≤ ‖z last * ξ last‖ := by
    rw [norm_mul, hξ_last]; exact mul_le_mul_of_nonneg_right hzlast_ge_half hr_pos.le
  have hpert : ‖z k / z last - ξ k / ξ last‖ < ε / 2 := by
    rw [hdiff, norm_div, div_lt_iff₀ (norm_pos_iff.mpr (mul_ne_zero hzlast_ne hξlast_ne))]
    have h1 : 16 * (1 + C_max) < ε * r := (div_lt_iff₀' hε).mp hr_divε
    calc ‖(z k - ξ k) * ξ last - ξ k * (z last - ξ last)‖
        ≤ 4 * (1 + C_max) * r := hnum
      _ = (1 / 4) * (16 * (1 + C_max)) * r := by ring
      _ < (1 / 4) * (ε * r) * r := by gcongr
      _ = (ε / 2) * ((r / 2) * r) := by ring
      _ ≤ (ε / 2) * ‖z last * ξ last‖ := mul_le_mul_of_nonneg_left hden_ge (by positivity)
  have htri : ‖z k / z last - c k‖ ≤ ‖z k / z last - ξ k / ξ last‖ + ‖ξ k / ξ last - c k‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (z k / z last - ξ k / ξ last) (ξ k / ξ last - c k)
  linarith [hξ_ratio k]

end BoxHelpers

end Papers.arxiv_2310_01658
