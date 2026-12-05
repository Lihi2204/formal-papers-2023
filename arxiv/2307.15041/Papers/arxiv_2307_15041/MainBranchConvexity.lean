module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander K. Hartmann, Alexandre
   Krajenbrink, Pierre Le Doussal, "Probing the large deviations for the Beta random walk in
   random medium", arXiv:2307.15041 (v1), https://arxiv.org/abs/2307.15041. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15041.ContinuumVariances
public import Papers.arxiv_2307_15041.JumpFunctions

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Main Branch Positivity, Lower Bounds, and Small-Kernel Estimates

This module proves unconditional first-derivative positivity and uniform lower/upper bounds for
`Ψ_ξ'(z)` (`z < 0`) and `deltaRootDeriv`, together with the basic API for the second-derivative
integrand `psiMainSecondIntegrand` of `arXiv:2307.15041v1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2307.15041».psiMainDerivIntegrand_pos_of_two_zCrit_le_neg`,
  `Papers.«arxiv-2307.15041».deriv_psiMainBranch_pos_of_two_zCrit_le_zero`,
  `Papers.«arxiv-2307.15041».two_mul_zCrit_lt_zCrit1`,
  `Papers.«arxiv-2307.15041».deriv_psiMainBranch_pos_of_ge_zCrit1`,
  `Papers.«arxiv-2307.15041».neg_bound_deriv_psiMainBranch_of_le_two_zCrit`,
  `Papers.«arxiv-2307.15041».deltaRootDeriv_ge_half_exp_of_le_two_zCrit`: positivity of
  `Ψ_ξ'(z)` on `[2 z_c(ξ), 0]` (`ξ > 0`) and `[z_{c1}(ξ), +∞)` (`ξ > ξ₁`), plus uniform
  exponential lower bounds for `z ≤ 2 z_c(ξ)`.
* `Papers.«arxiv-2307.15041».abs_deriv_psiMainBranch_le_of_two_le`: quantitative upper bound
  on `|Ψ_ξ'(z)|` for `ξ ≥ 2` and `|z| (ξ / 2) exp(-ξ² / 4) ≤ 1 / 2`.
* `Papers.«arxiv-2307.15041».psiMainSecondIntegrand`,
  `Papers.«arxiv-2307.15041».psiMainSecondIntegrand_nonpos`,
  `Papers.«arxiv-2307.15041».psiMainSecondIntegrand_neg`: second-derivative integrand of
  `Ψ_ξ^0(z)` and its sign properties.

## Source correspondence

* Appendix A.1–A.3 (`\label{app:analytical}`, Tables III–V) and Section V.E (`\xi = 5`):
  analytical positivity, tail bounds, and second-derivative kernel for `Ψ_ξ^0`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology

namespace Papers.arxiv_2307_15041

/-! ### 1. Internal Complex Kernel Helpers and `z < 0` Positivity / Lower Bounds -/

private def kDirM (ξ q : ℝ) : ℂ :=
  (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) * Complex.exp (-((q : ℂ) ^ 2 + (ξ : ℂ) ^ 2 / 4))

private lemma kDirM_eq_ofReal (ξ q : ℝ) :
    kDirM ξ q =
      (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) * ((Real.exp (-q ^ 2 - ξ ^ 2 / 4) : ℝ) : ℂ) := by
  unfold kDirM
  rw [show -((q : ℂ) ^ 2 + (ξ : ℂ) ^ 2 / 4) = ((-q ^ 2 - ξ ^ 2 / 4 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp]

private lemma i_mul_sub_half_eqM (ξ q : ℝ) :
    Complex.I * (q : ℂ) - (ξ : ℂ) / 2 = ((-ξ / 2 : ℝ) : ℂ) + (q : ℂ) * Complex.I := by
  push_cast; ring

private lemma i_mul_sub_half_ne_zeroM {ξ : ℝ} (hξ : ξ ≠ 0) (q : ℝ) :
    Complex.I * (q : ℂ) - (ξ : ℂ) / 2 ≠ 0 := by
  intro h
  have hsq : Complex.normSq (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) = 0 := by
    rw [h, Complex.normSq_zero]
  rw [i_mul_sub_half_eqM, Complex.normSq_add_mul_I] at hsq
  have hpos : 0 < (-ξ / 2) ^ 2 + q ^ 2 := by
    have : 0 < (-ξ / 2) ^ 2 := by rw [neg_div, neg_sq]; positivity
    linarith [sq_nonneg q]
  linarith

private lemma div_ofReal_reM (c : ℂ) (r : ℝ) : (c / (r : ℂ)).re = c.re / r := by
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, div_eq_mul_inv]

private lemma psiMainDerivIntegrand_eq_primitiveM {ξ z q : ℝ} (hξ : 0 < ξ) (hz : z < 0)
    (hq : q ≠ 0) :
    let u : ℝ := ξ / 2
    let s : ℝ := -z
    let a : ℝ := s * Real.exp (-q ^ 2 - ξ ^ 2 / 4)
    let f : ℝ → ℝ := fun t ↦
      (Complex.log (1 + (t : ℂ) * (Complex.I * (q : ℂ) - (ξ : ℂ) / 2)) /
        (-(Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2)).re
    let f' : ℝ → ℝ := fun t ↦
      (u * (1 - t * u) + t * q ^ 2) / ((q ^ 2 + u ^ 2) * ((1 - t * u) ^ 2 + (t * q) ^ 2))
    (∀ t : ℝ, HasDerivAt f (f' t) t) ∧
      Continuous f' ∧ f 0 = 0 ∧ psiMainDerivIntegrand ξ z q = f a / (2 * Real.pi * s) := by
  intro u s a f f'
  let w₀ : ℂ := Complex.I * (q : ℂ) - (ξ : ℂ) / 2
  have hw₀_ne : w₀ ≠ 0 := i_mul_sub_half_ne_zeroM hξ.ne' q
  have hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t := by
    intro t
    have hslit : 1 + (t : ℂ) * w₀ ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      by_cases ht : t = 0
      · left; simp [ht]
      · right
        have him : (1 + (t : ℂ) * w₀).im = t * q := by
          dsimp only [w₀]; rw [i_mul_sub_half_eqM]
          simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im]
          ring
        rw [him]; exact mul_ne_zero ht hq
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 + (x : ℂ) * w₀) w₀ t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt).mul_const w₀).const_add 1
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      (((Complex.hasDerivAt_log hslit).comp t hlin).div_const (-w₀ ^ 2))
    refine hre.congr_deriv ?_
    rw [Complex.reCLM_apply]
    have h1tw_ne : 1 + (t : ℂ) * w₀ ≠ 0 := Complex.slitPlane_ne_zero hslit
    have hsimp : (1 + (t : ℂ) * w₀)⁻¹ * w₀ / (-w₀ ^ 2) = -1 / (w₀ * (1 + (t : ℂ) * w₀)) := by
      field_simp [hw₀_ne, h1tw_ne]
    rw [hsimp]
    let c₁ : ℂ := ((q : ℂ) * Complex.I + ((ξ / 2 : ℝ) : ℂ))
    let c₂ : ℂ := (((1 - t * ξ / 2 : ℝ) : ℂ) - ((t * q : ℝ) : ℂ) * Complex.I)
    have h1w_eq : 1 + (t : ℂ) * w₀ =
        (((1 - t * ξ / 2 : ℝ) : ℂ) + ((t * q : ℝ) : ℂ) * Complex.I) := by
      dsimp only [w₀]; rw [i_mul_sub_half_eqM]; push_cast; ring
    have hc₁ : (-w₀) * c₁ = ((q ^ 2 + u ^ 2 : ℝ) : ℂ) := by
      dsimp only [w₀, c₁, u]; rw [i_mul_sub_half_eqM]
      calc -(((-ξ / 2 : ℝ) : ℂ) + (q : ℂ) * Complex.I) *
            ((q : ℂ) * Complex.I + ((ξ / 2 : ℝ) : ℂ))
          = ((ξ / 2 : ℝ) : ℂ) ^ 2 - (q : ℂ) ^ 2 * Complex.I ^ 2 := by push_cast; ring
        _ = ((q ^ 2 + (ξ / 2) ^ 2 : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
    have hc₂ : (1 + (t : ℂ) * w₀) * c₂ = (((1 - t * u) ^ 2 + (t * q) ^ 2 : ℝ) : ℂ) := by
      rw [h1w_eq]; dsimp only [c₂, u]
      calc (((1 - t * ξ / 2 : ℝ) : ℂ) + ((t * q : ℝ) : ℂ) * Complex.I) *
            (((1 - t * ξ / 2 : ℝ) : ℂ) - ((t * q : ℝ) : ℂ) * Complex.I)
          = ((1 - t * ξ / 2 : ℝ) : ℂ) ^ 2 - ((t * q : ℝ) : ℂ) ^ 2 * Complex.I ^ 2 := by ring
        _ = (((1 - t * (ξ / 2)) ^ 2 + (t * q) ^ 2 : ℝ) : ℂ) := by
            rw [Complex.I_sq]; push_cast; ring
    have hden_pos : 0 < (q ^ 2 + u ^ 2) * ((1 - t * u) ^ 2 + (t * q) ^ 2) := by
      have hden2 : 0 < (1 - t * u) ^ 2 + (t * q) ^ 2 := by
        by_cases ht : t = 0
        · subst ht; norm_num
        · have : 0 < (t * q) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero ht hq); positivity
      have : 0 < q ^ 2 + u ^ 2 := by positivity
      positivity
    have hquot : -1 / (w₀ * (1 + (t : ℂ) * w₀)) =
        (c₁ * c₂) / (((q ^ 2 + u ^ 2) * ((1 - t * u) ^ 2 + (t * q) ^ 2) : ℝ) : ℂ) := by
      have hden_ne : w₀ * (1 + (t : ℂ) * w₀) ≠ 0 := mul_ne_zero hw₀_ne h1tw_ne
      have hdenR_ne : (((q ^ 2 + u ^ 2) * ((1 - t * u) ^ 2 + (t * q) ^ 2) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hden_pos.ne'
      rw [div_eq_div_iff hden_ne hdenR_ne]
      calc -1 * (((q ^ 2 + u ^ 2) * ((1 - t * u) ^ 2 + (t * q) ^ 2) : ℝ) : ℂ)
          = -(((-w₀) * c₁) * ((1 + (t : ℂ) * w₀) * c₂)) := by rw [hc₁, hc₂]; push_cast; ring
        _ = (c₁ * c₂) * (w₀ * (1 + (t : ℂ) * w₀)) := by ring
    rw [hquot, div_ofReal_reM]
    have hnum_re : (c₁ * c₂).re = u * (1 - t * u) + t * q ^ 2 := by
      dsimp only [c₁, c₂, u]
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hnum_re]
  have hcont : Continuous f' := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun t ↦ ?_
    have h1 : 0 < q ^ 2 + u ^ 2 := by positivity
    have h2 : 0 < (1 - t * u) ^ 2 + (t * q) ^ 2 := by
      by_cases ht : t = 0
      · subst ht; norm_num
      · have : 0 < (t * q) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero ht hq); positivity
    positivity
  have hf0 : f 0 = 0 := by simp [f]
  have hfa : psiMainDerivIntegrand ξ z q = f a / (2 * Real.pi * s) := by
    rw [psiMainDerivIntegrand_of_ne_zero hz.ne, ← kDirM]
    have harg : 1 - (z : ℂ) * kDirM ξ q = 1 + (a : ℂ) * w₀ := by
      rw [kDirM_eq_ofReal]; dsimp only [a, s, w₀]; push_cast; ring
    have hden : (z : ℂ) * w₀ ^ 2 * (2 * Real.pi) = (-w₀ ^ 2) * ((2 * Real.pi * s : ℝ) : ℂ) := by
      dsimp only [s]; push_cast; ring
    change (Complex.log (1 - (z : ℂ) * kDirM ξ q) / ((z : ℂ) * w₀ ^ 2 * (2 * Real.pi))).re =
      f a / (2 * Real.pi * s)
    rw [harg, hden, ← div_div, div_ofReal_reM]
  exact ⟨hderiv, hcont, hf0, hfa⟩

private def primIntegrandM (u q t : ℝ) : ℝ :=
  (u * (1 - t * u) + t * q ^ 2) / ((q ^ 2 + u ^ 2) * ((1 - t * u) ^ 2 + (t * q) ^ 2))

private lemma primIntegrandM_nonneg {u q t : ℝ} (hu : 0 < u) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / u) :
    0 ≤ primIntegrandM u q t := by
  have htu : t * u ≤ 1 := (le_div_iff₀ hu).mp ht1
  have hnum : 0 ≤ u * (1 - t * u) + t * q ^ 2 := by nlinarith [sq_nonneg q]
  have hden : 0 ≤ (q ^ 2 + u ^ 2) * ((1 - t * u) ^ 2 + (t * q) ^ 2) := by positivity
  exact div_nonneg hnum hden

private lemma primIntegrandM_pair_pos {u q c t : ℝ} (hu : 0 < u) (hq : q ≠ 0) (hc : 0 ≤ c)
    (ht1 : c ≤ t) (ht2 : t ≤ 1 / u) :
    0 < primIntegrandM u q t + primIntegrandM u q (2 / u - t) := by
  let t₂ : ℝ := 2 / u - t
  have htu : t * u ≤ 1 := (le_div_iff₀ hu).mp ht2
  have ht_nn : 0 ≤ t := hc.trans ht1
  have h2u : 2 / u = 2 * (1 / u) := by ring
  have ht2_ge : 1 / u ≤ t₂ := by dsimp [t₂]; linarith
  have ht_le_t2 : t ≤ t₂ := ht2.trans ht2_ge
  have hD1 : 0 < (q ^ 2 + u ^ 2) * ((1 - t * u) ^ 2 + (t * q) ^ 2) := by
    have : 0 < q ^ 2 + u ^ 2 := by positivity
    have : 0 < (1 - t * u) ^ 2 + (t * q) ^ 2 := by
      by_cases ht0 : t = 0
      · subst ht0; norm_num
      · have : 0 < (t * q) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero ht0 hq); positivity
    positivity
  have hD2 : 0 < (q ^ 2 + u ^ 2) * ((1 - t₂ * u) ^ 2 + (t₂ * q) ^ 2) := by
    have : 0 < q ^ 2 + u ^ 2 := by positivity
    have ht2_pos : 0 < t₂ := lt_of_lt_of_le (one_div_pos.mpr hu) ht2_ge
    have : 0 < (t₂ * q) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero ht2_pos.ne' hq)
    positivity
  have hN1 : 0 ≤ u * (1 - t * u) + t * q ^ 2 := by nlinarith [sq_nonneg q]
  have hD_le : (q ^ 2 + u ^ 2) * ((1 - t * u) ^ 2 + (t * q) ^ 2) ≤
      (q ^ 2 + u ^ 2) * ((1 - t₂ * u) ^ 2 + (t₂ * q) ^ 2) := by
    have h12 : (1 - t₂ * u) ^ 2 = (1 - t * u) ^ 2 := by
      dsimp [t₂]; field_simp [hu.ne']; ring
    have ht_sq : t ^ 2 ≤ t₂ ^ 2 := sq_le_sq' (by linarith) ht_le_t2
    have hsq : (t * q) ^ 2 ≤ (t₂ * q) ^ 2 := by nlinarith [sq_nonneg q]
    have : 0 ≤ q ^ 2 + u ^ 2 := by positivity
    nlinarith
  have hsum_num :
      (u * (1 - t * u) + t * q ^ 2) + (u * (1 - t₂ * u) + t₂ * q ^ 2) = 2 * q ^ 2 / u := by
    dsimp [t₂]; field_simp [hu.ne']; ring
  have hsum_pos : 0 < (u * (1 - t * u) + t * q ^ 2) + (u * (1 - t₂ * u) + t₂ * q ^ 2) := by
    rw [hsum_num]; exact div_pos (mul_pos two_pos (sq_pos_iff.mpr hq)) hu
  have hfrac : (u * (1 - t * u) + t * q ^ 2) /
        ((q ^ 2 + u ^ 2) * ((1 - t₂ * u) ^ 2 + (t₂ * q) ^ 2)) ≤
      (u * (1 - t * u) + t * q ^ 2) /
        ((q ^ 2 + u ^ 2) * ((1 - t * u) ^ 2 + (t * q) ^ 2)) :=
    div_le_div_of_nonneg_left hN1 hD1 hD_le
  have hcomb : 0 < ((u * (1 - t * u) + t * q ^ 2) + (u * (1 - t₂ * u) + t₂ * q ^ 2)) /
      ((q ^ 2 + u ^ 2) * ((1 - t₂ * u) ^ 2 + (t₂ * q) ^ 2)) :=
    div_pos hsum_pos hD2
  rw [add_div] at hcomb
  dsimp only [primIntegrandM]
  linarith

/-- Pointwise positivity of `psiMainDerivIntegrand ξ z q` for all `ξ > 0`, `q ≠ 0`, and
`2 * zCrit ξ ≤ z < 0`. -/
theorem psiMainDerivIntegrand_pos_of_two_zCrit_le_neg {ξ z q : ℝ} (hξ : 0 < ξ)
    (hz1 : 2 * zCrit ξ ≤ z) (hz2 : z < 0) (hq : q ≠ 0) :
    0 < psiMainDerivIntegrand ξ z q := by
  let u : ℝ := ξ / 2
  let s : ℝ := -z
  let a : ℝ := s * Real.exp (-q ^ 2 - ξ ^ 2 / 4)
  have hu_pos : 0 < u := half_pos hξ
  have hs_pos : 0 < s := neg_pos.mpr hz2
  have ha_pos : 0 < a := by positivity
  have ha_le : a ≤ 2 / u := by
    rw [zCrit_apply] at hz1
    have h4 : 2 * (-(2 / ξ) * Real.exp (ξ ^ 2 / 4)) = -((4 / ξ) * Real.exp (ξ ^ 2 / 4)) := by ring
    have hs_le : s ≤ (4 / ξ) * Real.exp (ξ ^ 2 / 4) := by dsimp [s]; linarith
    have hexp_le : Real.exp (-q ^ 2 - ξ ^ 2 / 4) ≤ Real.exp (-ξ ^ 2 / 4) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg q])
    calc a = s * Real.exp (-q ^ 2 - ξ ^ 2 / 4) := rfl
      _ ≤ (4 / ξ) * Real.exp (ξ ^ 2 / 4) * Real.exp (-ξ ^ 2 / 4) := by gcongr
      _ = (4 / ξ) * (Real.exp (ξ ^ 2 / 4) * Real.exp (-ξ ^ 2 / 4)) := by ring
      _ = 2 / u := by
          rw [← Real.exp_add, show ξ ^ 2 / 4 + -ξ ^ 2 / 4 = 0 by ring, Real.exp_zero, mul_one]
          dsimp [u]; field_simp [hξ.ne']; ring
  obtain ⟨hderiv, hcont, hf0, hfa⟩ := psiMainDerivIntegrand_eq_primitiveM hξ hz2 hq
  have hftc : (Complex.log (1 + (a : ℂ) * (Complex.I * (q : ℂ) - (ξ : ℂ) / 2)) /
      (-(Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2)).re =
      ∫ t in (0 : ℝ)..a, primIntegrandM u q t := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := a)
      (fun t _ ↦ hderiv t) (hcont.intervalIntegrable 0 a)
    dsimp only [primIntegrandM] at h ⊢; dsimp only at hf0
    rw [hf0, sub_zero] at h; exact h.symm
  have hfa_pos : 0 < ∫ t in (0 : ℝ)..a, primIntegrandM u q t := by
    by_cases ha1 : a ≤ 1 / u
    · refine intervalIntegral.integral_pos ha_pos hcont.continuousOn
        (fun t ht ↦ primIntegrandM_nonneg hu_pos ht.1.le (ht.2.trans ha1))
        ⟨a, Set.right_mem_Icc.mpr ha_pos.le, ?_⟩
      have hau : a * u ≤ 1 := (le_div_iff₀ hu_pos).mp ha1
      have hden_pos : 0 < (q ^ 2 + u ^ 2) * ((1 - a * u) ^ 2 + (a * q) ^ 2) := by
        have : 0 < (a * q) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero ha_pos.ne' hq)
        positivity
      have hnum : 0 < u * (1 - a * u) + a * q ^ 2 := by
        have : 0 < a * q ^ 2 := mul_pos ha_pos (sq_pos_iff.mpr hq)
        nlinarith [mul_nonneg hu_pos.le (sub_nonneg.mpr hau)]
      exact div_pos hnum hden_pos
    · push Not at ha1
      let c : ℝ := 2 / u - a
      have h2u : 2 / u = 2 * (1 / u) := by ring
      have hc_nn : 0 ≤ c := by dsimp [c]; linarith
      have hc_lt : c < 1 / u := by dsimp [c]; linarith
      have hsplit1 : ∫ t in (0 : ℝ)..a, primIntegrandM u q t =
          (∫ t in (0 : ℝ)..c, primIntegrandM u q t) +
            ∫ t in c..a, primIntegrandM u q t :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable 0 c) (hcont.intervalIntegrable c a)).symm
      have hsplit2 : ∫ t in c..a, primIntegrandM u q t =
          (∫ t in c..(1 / u), primIntegrandM u q t) +
            ∫ t in (1 / u)..a, primIntegrandM u q t :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable c (1 / u)) (hcont.intervalIntegrable (1 / u) a)).symm
      have hcomp : ∫ t in (1 / u)..a, primIntegrandM u q t =
          ∫ t in c..(1 / u), primIntegrandM u q (2 / u - t) := by
        have h := intervalIntegral.integral_comp_sub_left (f := primIntegrandM u q)
          (a := c) (b := 1 / u) (2 / u)
        have ha_eq : 2 / u - c = a := by dsimp [c]; ring
        have h1_eq : 2 / u - 1 / u = 1 / u := by ring
        rw [ha_eq, h1_eq] at h
        exact h.symm
      have hpart1 : 0 ≤ ∫ t in (0 : ℝ)..c, primIntegrandM u q t :=
        intervalIntegral.integral_nonneg hc_nn fun t ht ↦
          primIntegrandM_nonneg hu_pos ht.1 (ht.2.trans hc_lt.le)
      have hcont_pair :
          Continuous (fun t ↦ primIntegrandM u q t + primIntegrandM u q (2 / u - t)) :=
        hcont.add (hcont.comp (continuous_const.sub continuous_id))
      have hpart2 : 0 < ∫ t in c..(1 / u),
          (primIntegrandM u q t + primIntegrandM u q (2 / u - t)) :=
        intervalIntegral.integral_pos hc_lt hcont_pair.continuousOn
          (fun t ht ↦ (primIntegrandM_pair_pos hu_pos hq hc_nn ht.1.le ht.2).le)
          ⟨c, Set.left_mem_Icc.mpr hc_lt.le,
            primIntegrandM_pair_pos hu_pos hq hc_nn le_rfl hc_lt.le⟩
      have hadd : (∫ t in c..(1 / u), primIntegrandM u q t) +
            ∫ t in c..(1 / u), primIntegrandM u q (2 / u - t) =
          ∫ t in c..(1 / u), (primIntegrandM u q t + primIntegrandM u q (2 / u - t)) :=
        (intervalIntegral.integral_add (hcont.intervalIntegrable c (1 / u))
          ((hcont.comp (continuous_const.sub continuous_id)).intervalIntegrable c (1 / u))).symm
      rw [hsplit1, hsplit2, hcomp, hadd]
      linarith
  rw [hfa]; dsimp only; rw [hftc]; exact div_pos hfa_pos (by positivity)

/-- Strict positivity `0 < Ψ_ξ'(z)` for all `ξ > 0` and `2 z_c(ξ) ≤ z ≤ 0`. -/
theorem deriv_psiMainBranch_pos_of_two_zCrit_le_zero {ξ z : ℝ} (hξ : 0 < ξ)
    (hz1 : 2 * zCrit ξ ≤ z) (hz2 : z ≤ 0) : 0 < deriv (psiMainBranch ξ) z := by
  by_cases hzc : zCrit ξ ≤ z
  · exact deriv_psiMainBranch_pos_of_Icc_zero hξ hzc hz2
  · push Not at hzc
    have hz_neg : z < 0 := hzc.trans (zCrit_neg hξ)
    rw [deriv_psiMainBranch_of_pos hξ z]
    have hae : ∀ᵐ q : ℝ ∂volume, q ≠ 0 := by rw [ae_iff]; simp
    have hf_int := integrable_psiMainDerivIntegrand hξ z
    have hpos_ae : ∀ᵐ q : ℝ ∂volume, 0 ≤ psiMainDerivIntegrand ξ z q :=
      hae.mono fun q hq ↦ (psiMainDerivIntegrand_pos_of_two_zCrit_le_neg hξ hz1 hz_neg hq).le
    have hcont : ContinuousOn (psiMainDerivIntegrand ξ z) (Set.Icc 1 2) :=
      (continuousOn_psiMainDerivIntegrand_compl_zero hξ z).mono fun q hq ↦
        Set.mem_compl_singleton_iff.mpr (by linarith [hq.1])
    obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := isCompact_Icc.exists_isMinOn
      (⟨1, by norm_num⟩ : (Set.Icc (1 : ℝ) 2).Nonempty) hcont
    have hm_pos : 0 < psiMainDerivIntegrand ξ z q₀ :=
      psiMainDerivIntegrand_pos_of_two_zCrit_le_neg hξ hz1 hz_neg (by linarith [hq₀_mem.1])
    have hset_ge : psiMainDerivIntegrand ξ z q₀ ≤
        ∫ q in Set.Icc (1 : ℝ) 2, psiMainDerivIntegrand ξ z q := by
      have hconst : ∫ _ in Set.Icc (1 : ℝ) 2, psiMainDerivIntegrand ξ z q₀ =
          psiMainDerivIntegrand ξ z q₀ := by simp; norm_num
      rw [← hconst]
      exact setIntegral_mono_on continuousOn_const.integrableOn_Icc hf_int.integrableOn
        measurableSet_Icc fun q hq ↦ hq₀_min hq
    have hle_univ : ∫ q in Set.Icc (1 : ℝ) 2, psiMainDerivIntegrand ξ z q ≤
        ∫ q : ℝ, psiMainDerivIntegrand ξ z q :=
      setIntegral_le_integral hf_int hpos_ae
    linarith

/-- For all `ξ > ξ₁ = √8`, `2 z_c(ξ) < z_{c1}(ξ)`. -/
theorem two_mul_zCrit_lt_zCrit1 {ξ : ℝ} (hξ : xi1 < ξ) : 2 * zCrit ξ < zCrit1 ξ := by
  have hξ0 : 0 < ξ := xi1_pos.trans hξ
  have hξsq : 8 < ξ ^ 2 := xi1_sq.symm.trans_lt (sq_lt_sq' (by linarith [xi1_pos]) hξ)
  set s : ℝ := Real.sqrt (ξ ^ 2 - 8)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = ξ ^ 2 - 8 := Real.sq_sqrt (by linarith)
  have hdiff_mul : (ξ - s) * (ξ + s) = 8 := by linear_combination -hs_sq
  have hxi_sub_s : ξ - s = 8 / (ξ + s) := eq_div_of_mul_eq (by positivity) hdiff_mul
  have hxs_lt : ξ * s < ξ ^ 2 - 4 := by
    have hsq_lt : (ξ * s) ^ 2 < (ξ ^ 2 - 4) ^ 2 := by
      calc (ξ * s) ^ 2 = ξ ^ 2 * (ξ ^ 2 - 8) := by rw [mul_pow, hs_sq]
        _ < (ξ ^ 2 - 4) ^ 2 := by nlinarith
    have h4_pos : 0 < ξ ^ 2 - 4 := by linarith
    nlinarith [mul_pos hξ0 hs_pos]
  have hexp_lt : Real.exp ((ξ * (ξ + s) + 4) / 8) < Real.exp (ξ ^ 2 / 4) := by
    rw [Real.exp_lt_exp]; linarith
  rw [zCrit_apply, zCrit1_apply]
  have hpos_rhs : (1 / 2) * Real.exp ((ξ * (ξ + s) + 4) / 8) * (ξ - s) <
      (4 / ξ) * Real.exp (ξ ^ 2 / 4) := by
    rw [hxi_sub_s]
    have h4_lt : 4 / (ξ + s) < 4 / ξ := div_lt_div_of_pos_left (by norm_num) hξ0 (by linarith)
    calc (1 / 2) * Real.exp ((ξ * (ξ + s) + 4) / 8) * (8 / (ξ + s))
        = (4 / (ξ + s)) * Real.exp ((ξ * (ξ + s) + 4) / 8) := by ring
      _ < (4 / (ξ + s)) * Real.exp (ξ ^ 2 / 4) :=
          mul_lt_mul_of_pos_left hexp_lt (by positivity)
      _ < (4 / ξ) * Real.exp (ξ ^ 2 / 4) :=
          mul_lt_mul_of_pos_right h4_lt (Real.exp_pos _)
  linarith [show 2 * (-(2 / ξ) * Real.exp (ξ ^ 2 / 4)) = -(4 / ξ * Real.exp (ξ ^ 2 / 4)) by ring,
    show -(1 / 2) * Real.exp ((ξ * (ξ + s) + 4) / 8) * (ξ - s) =
      -((1 / 2) * Real.exp ((ξ * (ξ + s) + 4) / 8) * (ξ - s)) by ring]

/-- Strict positivity `0 < Ψ_ξ'(z)` for all `ξ > ξ₁` and `z ≥ z_{c1}(ξ)`. -/
theorem deriv_psiMainBranch_pos_of_ge_zCrit1 {ξ z : ℝ} (hξ : xi1 < ξ)
    (hz : zCrit1 ξ ≤ z) : 0 < deriv (psiMainBranch ξ) z := by
  by_cases hz0 : z ≤ 0
  · exact deriv_psiMainBranch_pos_of_two_zCrit_le_zero (xi1_pos.trans hξ)
      ((two_mul_zCrit_lt_zCrit1 hξ).le.trans hz) hz0
  · push Not at hz0
    have hsqrt2 : Real.sqrt 2 ≤ ξ := by
      have h1 : Real.sqrt 2 < xi1 := by
        rw [xi1_def]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    exact deriv_psiMainBranch_pos_of_sqrt_two_le hsqrt2
      ((zCrit_neg (xi1_pos.trans hξ)).le.trans hz0.le)

/-- Uniform exponential lower bound `-(1 / 10) exp(-ξ² / 4) ≤ Ψ_ξ'(z)` for all `ξ > 0` and
`z ≤ 2 z_c(ξ)`. -/
theorem neg_bound_deriv_psiMainBranch_of_le_two_zCrit {ξ z : ℝ} (hξ : 0 < ξ)
    (hz : z ≤ 2 * zCrit ξ) :
    -(1 / 10 : ℝ) * Real.exp (-ξ ^ 2 / 4) ≤ deriv (psiMainBranch ξ) z := by
  let u : ℝ := ξ / 2
  let s : ℝ := -z
  have hu_pos : 0 < u := half_pos hξ
  have hzc_neg : zCrit ξ < 0 := zCrit_neg hξ
  have hz_neg : z < 0 := hz.trans_lt (by linarith)
  have hs_pos : 0 < s := neg_pos.mpr hz_neg
  let M : ℝ := s * u * Real.exp (-u ^ 2)
  have hM_ge2 : 2 ≤ M := by
    rw [zCrit_apply] at hz
    have h4 : 2 * (-(2 / ξ) * Real.exp (ξ ^ 2 / 4)) = -((4 / ξ) * Real.exp (ξ ^ 2 / 4)) := by ring
    have hs_ge : (4 / ξ) * Real.exp (ξ ^ 2 / 4) ≤ s := by dsimp [s]; linarith
    have hsu : 2 * Real.exp (u ^ 2) ≤ s * u := by
      calc 2 * Real.exp (u ^ 2) = ((4 / ξ) * Real.exp (ξ ^ 2 / 4)) * u := by
            dsimp [u]; field_simp [hξ.ne']; ring_nf
        _ ≤ s * u := mul_le_mul_of_nonneg_right hs_ge hu_pos.le
    calc (2 : ℝ) = (2 * Real.exp (u ^ 2)) * Real.exp (-u ^ 2) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ M := mul_le_mul_of_nonneg_right hsu (Real.exp_nonneg _)
  have hf_int := integrable_psiMainDerivIntegrand hξ z
  rw [deriv_psiMainBranch_of_pos hξ z]
  have hsplit : ∫ q : ℝ, psiMainDerivIntegrand ξ z q =
      2 * ∫ q in Set.Ioi (0 : ℝ), psiMainDerivIntegrand ξ z q := by
    have hadd := integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hf_int
    have hneg_iic : ∫ q in Set.Iic (0 : ℝ), psiMainDerivIntegrand ξ z q =
        ∫ q in Set.Ioi (0 : ℝ), psiMainDerivIntegrand ξ z q := by
      have hcomp := integral_comp_neg_Iic (0 : ℝ) (psiMainDerivIntegrand ξ z)
      simp only [neg_zero] at hcomp; rw [← hcomp]
      exact setIntegral_congr_fun measurableSet_Iic fun q _ ↦
        (psiMainDerivIntegrand_neg_q ξ z q).symm
    rw [Set.compl_Iic, hneg_iic] at hadd; linarith
  have hIoi_union : ∫ q in Set.Ioi (0 : ℝ), psiMainDerivIntegrand ξ z q =
      (∫ q in Set.Ioc (0 : ℝ) u, psiMainDerivIntegrand ξ z q) +
        ∫ q in Set.Ioi u, psiMainDerivIntegrand ξ z q := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hu_pos.le]
    exact setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      hf_int.integrableOn hf_int.integrableOn
  have htail_nn : 0 ≤ ∫ q in Set.Ioi u, psiMainDerivIntegrand ξ z q := by
    refine setIntegral_nonneg measurableSet_Ioi fun q hq ↦ ?_
    have hq_gt : u < q := hq
    have hq_ne : q ≠ 0 := (hu_pos.trans hq_gt).ne'
    obtain ⟨hderiv, hcont, hf0, hfa⟩ := psiMainDerivIntegrand_eq_primitiveM hξ hz_neg hq_ne
    let a : ℝ := s * Real.exp (-q ^ 2 - ξ ^ 2 / 4)
    have ha_pos : 0 < a := by positivity
    have hftc : (Complex.log (1 + (a : ℂ) * (Complex.I * (q : ℂ) - (ξ : ℂ) / 2)) /
        (-(Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2)).re =
        ∫ t in (0 : ℝ)..a, primIntegrandM u q t := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := a)
        (fun t _ ↦ hderiv t) (hcont.intervalIntegrable 0 a)
      dsimp only [primIntegrandM] at h ⊢; dsimp only at hf0
      rw [hf0, sub_zero] at h; exact h.symm
    have hfa_nn : 0 ≤ ∫ t in (0 : ℝ)..a, primIntegrandM u q t := by
      refine intervalIntegral.integral_nonneg ha_pos.le fun t ht ↦ ?_
      have hq2 : u ^ 2 ≤ q ^ 2 := sq_le_sq' (by linarith) hq_gt.le
      have hnum : 0 ≤ u * (1 - t * u) + t * q ^ 2 := by
        rw [show u * (1 - t * u) + t * q ^ 2 = u + t * (q ^ 2 - u ^ 2) by ring]
        nlinarith [ht.1, sub_nonneg.mpr hq2]
      have hden : 0 ≤ (q ^ 2 + u ^ 2) * ((1 - t * u) ^ 2 + (t * q) ^ 2) := by positivity
      exact div_nonneg hnum hden
    rw [hfa]; dsimp only; rw [hftc]; exact div_nonneg hfa_nn (by positivity)
  let K : ℝ := Real.log (Real.sqrt 2 * M) / (2 * Real.pi * s)
  have hlog_bd : Real.log (Real.sqrt 2 * M) ≤ Real.sqrt 2 * M / Real.exp 1 := by
    have hpos_x : 0 < Real.sqrt 2 * M / Real.exp 1 := by positivity
    have h := Real.log_le_sub_one_of_pos hpos_x
    rw [Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp] at h
    linarith
  have hhead_ge : ∀ q ∈ Set.Ioc (0 : ℝ) u,
      -K * ((u ^ 2 - q ^ 2) / (q ^ 2 + u ^ 2) ^ 2) ≤ psiMainDerivIntegrand ξ z q := by
    intro q hq
    have hq_pos : 0 < q := hq.1
    have hq_le : q ≤ u := hq.2
    let r : ℝ := q ^ 2 + u ^ 2
    let b : ℝ := s * Real.exp (-r)
    have hr_pos : 0 < r := by dsimp [r]; positivity
    have hb_pos : 0 < b := by positivity
    have h1wk : 1 - (z : ℂ) * kDirM ξ q =
        ((1 - b * u : ℝ) : ℂ) + ((b * q : ℝ) : ℂ) * Complex.I := by
      rw [kDirM_eq_ofReal, i_mul_sub_half_eqM]
      have hexp_eq : Real.exp (-q ^ 2 - ξ ^ 2 / 4) = Real.exp (-r) := by
        dsimp [r, u]; congr 1; ring
      rw [hexp_eq]
      have hz_eq : (z : ℂ) = ((-s : ℝ) : ℂ) := by dsimp [s]; push_cast; ring
      rw [hz_eq]
      dsimp only [b, u]
      push_cast; ring
    have him_pos : 0 < (1 - (z : ℂ) * kDirM ξ q).im := by
      rw [h1wk]; simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im]; nlinarith
    have hθ_nn : 0 ≤ Complex.arg (1 - (z : ℂ) * kDirM ξ q) :=
      (Complex.arg_of_im_pos him_pos) ▸ Real.arccos_nonneg _
    have hnsq_le : Complex.normSq (1 - (z : ℂ) * kDirM ξ q) ≤ 2 * M ^ 2 := by
      rw [h1wk, Complex.normSq_add_mul_I]
      have hbu_le : b * u ≤ M := by
        have hexp_le : Real.exp (-r) ≤ Real.exp (-u ^ 2) :=
          Real.exp_le_exp.mpr (by dsimp [r]; nlinarith [sq_nonneg q])
        calc b * u = s * u * Real.exp (-r) := by dsimp [b]; ring
          _ ≤ s * u * Real.exp (-u ^ 2) := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      have hbq_le : b * q ≤ M := (mul_le_mul_of_nonneg_left hq_le hb_pos.le).trans hbu_le
      have habs1 : |1 - b * u| ≤ M := abs_le.mpr ⟨by linarith, by nlinarith⟩
      have hsq1 : (1 - b * u) ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs (1 - b * u)]; exact sq_le_sq' (by linarith [abs_nonneg (1 - b * u)]) habs1
      have hsq2 : (b * q) ^ 2 ≤ M ^ 2 := by nlinarith [mul_nonneg hb_pos.le hq_pos.le]
      linarith
    have hnsq_pos : 0 < Complex.normSq (1 - (z : ℂ) * kDirM ξ q) := by
      rw [h1wk, Complex.normSq_add_mul_I]; positivity
    have hL_le : (Complex.log (1 - (z : ℂ) * kDirM ξ q)).re ≤ Real.log (Real.sqrt 2 * M) := by
      rw [Complex.log_re, Complex.norm_def, Real.log_sqrt (Complex.normSq_nonneg _)]
      have hlog_le : Real.log (Complex.normSq (1 - (z : ℂ) * kDirM ξ q)) ≤
          Real.log (2 * M ^ 2) := Real.log_le_log hnsq_pos hnsq_le
      have h2m : (1 / 2 : ℝ) * Real.log (2 * M ^ 2) = Real.log (Real.sqrt 2 * M) := by
        rw [← Real.log_rpow (by positivity : 0 < 2 * M ^ 2),
          Real.mul_rpow (by norm_num) (sq_nonneg M), Real.sqrt_eq_rpow,
          ← Real.rpow_natCast M 2, ← Real.rpow_mul (by linarith)]
        norm_num
      linarith
    have hid : 2 * Real.pi * s * psiMainDerivIntegrand ξ z q =
        ((2 * u * q) / r ^ 2) * Complex.arg (1 - (z : ℂ) * kDirM ξ q) -
          ((u ^ 2 - q ^ 2) / r ^ 2) * (Complex.log (1 - (z : ℂ) * kDirM ξ q)).re := by
      rw [psiMainDerivIntegrand_of_ne_zero hz_neg.ne, ← kDirM]
      let w₀ : ℂ := Complex.I * (q : ℂ) - (ξ : ℂ) / 2
      have hden_conj : w₀ ^ 2 * (((u ^ 2 - q ^ 2 : ℝ) : ℂ) + ((2 * u * q : ℝ) : ℂ) * Complex.I) =
          ((r ^ 2 : ℝ) : ℂ) := by
        have hw₀_eq : w₀ = ((-u : ℝ) : ℂ) + (q : ℂ) * Complex.I := by
          dsimp [w₀, u]; push_cast; ring
        rw [hw₀_eq]
        have hsq : (((-u : ℝ) : ℂ) + (q : ℂ) * Complex.I) ^ 2 =
            (((u ^ 2 - q ^ 2 : ℝ) : ℂ) - ((2 * u * q : ℝ) : ℂ) * Complex.I) := by
          rw [add_sq, mul_pow, Complex.I_sq]; push_cast; ring
        rw [hsq]
        calc (((u ^ 2 - q ^ 2 : ℝ) : ℂ) - ((2 * u * q : ℝ) : ℂ) * Complex.I) *
              (((u ^ 2 - q ^ 2 : ℝ) : ℂ) + ((2 * u * q : ℝ) : ℂ) * Complex.I)
            = ((u ^ 2 - q ^ 2 : ℝ) : ℂ) ^ 2 - ((2 * u * q : ℝ) : ℂ) ^ 2 * Complex.I ^ 2 := by ring
          _ = ((r ^ 2 : ℝ) : ℂ) := by rw [Complex.I_sq]; dsimp [r]; push_cast; ring
      have h1 : (z : ℂ) * w₀ ^ 2 * (2 * Real.pi) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hz_neg.ne)
          (pow_ne_zero 2 (i_mul_sub_half_ne_zeroM hξ.ne' q)))
          (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      have h2 : (((2 * Real.pi * z * r ^ 2 : ℝ) : ℂ)) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr
          (mul_ne_zero (mul_ne_zero (by positivity) hz_neg.ne) (by positivity))
      have hquot : Complex.log (1 - (z : ℂ) * kDirM ξ q) / ((z : ℂ) * w₀ ^ 2 * (2 * Real.pi)) =
          (Complex.log (1 - (z : ℂ) * kDirM ξ q) *
            (((u ^ 2 - q ^ 2 : ℝ) : ℂ) + ((2 * u * q : ℝ) : ℂ) * Complex.I)) /
          (((2 * Real.pi * z * r ^ 2 : ℝ) : ℂ)) := by
        rw [div_eq_div_iff h1 h2]
        calc Complex.log (1 - (z : ℂ) * kDirM ξ q) * ((2 * Real.pi * z * r ^ 2 : ℝ) : ℂ)
            = Complex.log (1 - (z : ℂ) * kDirM ξ q) * ((2 * Real.pi * z : ℝ) : ℂ) *
                ((r ^ 2 : ℝ) : ℂ) := by push_cast; ring
          _ = Complex.log (1 - (z : ℂ) * kDirM ξ q) * ((2 * Real.pi * z : ℝ) : ℂ) *
                (w₀ ^ 2 * (((u ^ 2 - q ^ 2 : ℝ) : ℂ) + ((2 * u * q : ℝ) : ℂ) * Complex.I)) := by
              rw [hden_conj]
          _ = (Complex.log (1 - (z : ℂ) * kDirM ξ q) *
                (((u ^ 2 - q ^ 2 : ℝ) : ℂ) + ((2 * u * q : ℝ) : ℂ) * Complex.I)) *
                ((z : ℂ) * w₀ ^ 2 * (2 * Real.pi)) := by push_cast; ring
      rw [hquot, div_ofReal_reM, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im]
      simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.log_im]
      have hs_eq : s = -z := rfl
      rw [hs_eq]; field_simp [hz_neg.ne, Real.pi_ne_zero, hr_pos.ne']; ring
    have huq_nn : 0 ≤ (u ^ 2 - q ^ 2) / r ^ 2 := div_nonneg (by nlinarith) (by positivity)
    have hbd1 : 2 * Real.pi * s * psiMainDerivIntegrand ξ z q ≥
        -((u ^ 2 - q ^ 2) / r ^ 2) * Real.log (Real.sqrt 2 * M) := by
      have ht1 : 0 ≤ ((2 * u * q) / r ^ 2) * Complex.arg (1 - (z : ℂ) * kDirM ξ q) :=
        mul_nonneg (div_nonneg (by positivity) (by positivity)) hθ_nn
      have ht2 : ((u ^ 2 - q ^ 2) / r ^ 2) * (Complex.log (1 - (z : ℂ) * kDirM ξ q)).re ≤
          ((u ^ 2 - q ^ 2) / r ^ 2) * Real.log (Real.sqrt 2 * M) :=
        mul_le_mul_of_nonneg_left hL_le huq_nn
      linarith
    have h2pis : 0 < 2 * Real.pi * s := by positivity
    rw [← mul_le_mul_iff_of_pos_left h2pis]
    calc 2 * Real.pi * s * (-K * ((u ^ 2 - q ^ 2) / (q ^ 2 + u ^ 2) ^ 2))
        = -((u ^ 2 - q ^ 2) / r ^ 2) * Real.log (Real.sqrt 2 * M) := by
          dsimp [K, r]; field_simp [Real.pi_ne_zero, hs_pos.ne']
      _ ≤ 2 * Real.pi * s * psiMainDerivIntegrand ξ z q := hbd1
  have hrat_int : ∫ q in Set.Ioc (0 : ℝ) u, ((u ^ 2 - q ^ 2) / (q ^ 2 + u ^ 2) ^ 2) =
      1 / (2 * u) := by
    rw [← intervalIntegral.integral_of_le hu_pos.le]
    have hd : ∀ q ∈ Set.uIcc (0 : ℝ) u,
        HasDerivAt (fun x : ℝ ↦ x / (x ^ 2 + u ^ 2)) ((u ^ 2 - q ^ 2) / (q ^ 2 + u ^ 2) ^ 2) q :=
      fun q _ ↦ by
        have hden : q ^ 2 + u ^ 2 ≠ 0 := by positivity
        refine ((hasDerivAt_id q).div ((hasDerivAt_pow 2 q).add_const (u ^ 2))
          hden).congr_deriv ?_
        simp only [id]; field_simp [hden]; ring
    have hc : Continuous (fun q : ℝ ↦ (u ^ 2 - q ^ 2) / (q ^ 2 + u ^ 2) ^ 2) :=
      (continuous_const.sub (continuous_pow 2)).div
        (((continuous_pow 2).add continuous_const).pow 2) fun q ↦ pow_ne_zero 2 (by positivity)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 u)]
    field_simp [hu_pos.ne']; ring
  have hint_head : -K * (1 / (2 * u)) ≤ ∫ q in Set.Ioc (0 : ℝ) u, psiMainDerivIntegrand ξ z q := by
    have hcont_r : Continuous (fun q : ℝ ↦ -K * ((u ^ 2 - q ^ 2) / (q ^ 2 + u ^ 2) ^ 2)) :=
      continuous_const.mul ((continuous_const.sub (continuous_pow 2)).div
        (((continuous_pow 2).add continuous_const).pow 2) fun q ↦ pow_ne_zero 2 (by positivity))
    have hint_r : IntegrableOn (fun q : ℝ ↦ -K * ((u ^ 2 - q ^ 2) / (q ^ 2 + u ^ 2) ^ 2))
        (Set.Ioc 0 u) :=
      hcont_r.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hval : ∫ q in Set.Ioc (0 : ℝ) u, -K * ((u ^ 2 - q ^ 2) / (q ^ 2 + u ^ 2) ^ 2) =
        -K * (1 / (2 * u)) := by rw [integral_const_mul, hrat_int]
    rw [← hval]
    exact setIntegral_mono_on hint_r hf_int.integrableOn measurableSet_Ioc hhead_ge
  have hK_bd : K / u ≤ (1 / 10 : ℝ) * Real.exp (-ξ ^ 2 / 4) := by
    have hsu_eq : s * u = M * Real.exp (u ^ 2) := by
      dsimp [M]; rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have hsqrt2_lt : Real.sqrt 2 < 3 / 2 :=
      lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
    have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hexp_gt : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hfrac_bd : Real.log (Real.sqrt 2 * M) / (2 * Real.pi * M) ≤ 1 / 10 := by
      have h1 : Real.log (Real.sqrt 2 * M) / (2 * Real.pi * M) ≤
          (Real.sqrt 2 * M / Real.exp 1) / (2 * Real.pi * M) :=
        div_le_div_of_nonneg_right hlog_bd (by positivity)
      have h2 : (Real.sqrt 2 * M / Real.exp 1) / (2 * Real.pi * M) =
          Real.sqrt 2 / (2 * Real.pi * Real.exp 1) := by
        field_simp [(by linarith : M ≠ 0), Real.pi_ne_zero, (Real.exp_pos 1).ne']
      have h3 : Real.sqrt 2 / (2 * Real.pi * Real.exp 1) ≤ (3 / 2) / (2 * 3 * (27 / 10)) :=
        div_le_div₀ (by norm_num) hsqrt2_lt.le (by positivity) (by nlinarith)
      linarith
    have hKu_eq : K / u =
        (Real.log (Real.sqrt 2 * M) / (2 * Real.pi * M)) * Real.exp (-ξ ^ 2 / 4) := by
      have hexp_neg : (Real.exp (u ^ 2))⁻¹ = Real.exp (-ξ ^ 2 / 4) := by
        rw [← Real.exp_neg]; congr 1; dsimp [u]; ring
      calc K / u = Real.log (Real.sqrt 2 * M) / (2 * Real.pi * (s * u)) := by
            dsimp [K]; field_simp [Real.pi_ne_zero, hs_pos.ne', hu_pos.ne']
        _ = Real.log (Real.sqrt 2 * M) / (2 * Real.pi * (M * Real.exp (u ^ 2))) := by rw [hsu_eq]
        _ = (Real.log (Real.sqrt 2 * M) / (2 * Real.pi * M)) * (Real.exp (u ^ 2))⁻¹ := by ring
        _ = (Real.log (Real.sqrt 2 * M) / (2 * Real.pi * M)) * Real.exp (-ξ ^ 2 / 4) := by
            rw [hexp_neg]
    rw [hKu_eq]
    exact mul_le_mul_of_nonneg_right hfrac_bd (Real.exp_nonneg _)
  linarith [show 2 * (-K * (1 / (2 * u))) = -(K / u) by field_simp [hu_pos.ne']]

/-- Uniform exponential lower bound `(1 / 2) exp(-3 ξ² / 16) ≤ deltaRootDeriv ξ p` for all
`ξ > 0`, `z ≤ 2 z_c(ξ)`, and roots `p > -ξ / 2` of `branchCutLHS ξ z p = 0`. -/
theorem deltaRootDeriv_ge_half_exp_of_le_two_zCrit {ξ z p : ℝ} (hξ : 0 < ξ)
    (hz : z ≤ 2 * zCrit ξ) (hp_gt : -ξ / 2 < p)
    (hroot : branchCutLHS ξ z p = 0) :
    (1 / 2 : ℝ) * Real.exp (-(3 / 16 : ℝ) * ξ ^ 2) ≤ deltaRootDeriv ξ p := by
  rw [branchCutLHS_apply] at hroot
  have hexp_eq : -z * (p + ξ / 2) = Real.exp (-p ^ 2 + ξ ^ 2 / 4) := by linarith
  have hexp_le : Real.exp (-p ^ 2 + ξ ^ 2 / 4) ≤ Real.exp (ξ ^ 2 / 4) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg p])
  have hnegz_ge : (4 / ξ) * Real.exp (ξ ^ 2 / 4) ≤ -z := by
    rw [zCrit_apply] at hz
    have h4 : 2 * (-(2 / ξ) * Real.exp (ξ ^ 2 / 4)) = -((4 / ξ) * Real.exp (ξ ^ 2 / 4)) := by ring
    linarith
  have hpxi_le : p + ξ / 2 ≤ ξ / 4 := by
    have h1 : (4 / ξ) * Real.exp (ξ ^ 2 / 4) * (p + ξ / 2) ≤ Real.exp (ξ ^ 2 / 4) := by
      have : (4 / ξ) * Real.exp (ξ ^ 2 / 4) * (p + ξ / 2) ≤ -z * (p + ξ / 2) :=
        mul_le_mul_of_nonneg_right hnegz_ge (by linarith)
      linarith
    have h2 : (4 / ξ) * (p + ξ / 2) ≤ 1 := by
      have hexp_pos := Real.exp_pos (ξ ^ 2 / 4)
      nlinarith [show (4 / ξ) * Real.exp (ξ ^ 2 / 4) * (p + ξ / 2) =
        ((4 / ξ) * (p + ξ / 2)) * Real.exp (ξ ^ 2 / 4) by ring]
    nlinarith [show (4 / ξ) * (p + ξ / 2) * ξ = 4 * (p + ξ / 2) by field_simp [hξ.ne']]
  have hp_le : p ≤ -ξ / 4 := by linarith
  have hratio_ge : 1 / 2 ≤ -(2 * p) / ξ := by rw [le_div_iff₀ hξ]; linarith
  have hexp_ge : Real.exp (-(3 / 16 : ℝ) * ξ ^ 2) ≤ Real.exp (p ^ 2 - ξ ^ 2 / 4) := by
    rw [Real.exp_le_exp]; nlinarith
  have hfmt : deltaRootDeriv ξ p = (-(2 * p) / ξ) * Real.exp (p ^ 2 - ξ ^ 2 / 4) := by
    rw [deltaRootDeriv_apply, show -p ^ 2 + ξ ^ 2 / 4 = -(p ^ 2 - ξ ^ 2 / 4) by ring, Real.exp_neg]
    field_simp [hξ.ne']
  rw [hfmt]
  exact mul_le_mul hratio_ge hexp_ge (Real.exp_nonneg _) (by positivity)

/-! ### 2. Small-Kernel Upper Bound and Second-Derivative Integrand -/

/-- Quantitative upper bound `|Ψ_ξ'(z)| ≤ (2 / (ξ √π)) exp(-ξ² / 4)` when `ξ ≥ 2` and
`|z| (ξ / 2) exp(-ξ² / 4) ≤ 1 / 2`. -/
theorem abs_deriv_psiMainBranch_le_of_two_le {ξ z : ℝ} (hξ : 2 ≤ ξ)
    (hsmall : |z| * (ξ / 2) * Real.exp (-ξ ^ 2 / 4) ≤ 1 / 2) :
    |deriv (psiMainBranch ξ) z| ≤ (2 / (ξ * Real.sqrt Real.pi)) * Real.exp (-ξ ^ 2 / 4) := by
  have hξ0 : 0 < ξ := by linarith
  by_cases hz : z = 0
  · subst hz
    rw [deriv_psiMainBranch_of_pos hξ0 0]
    have hpt0 : ∀ q : ℝ, 0 ≤ psiMainDerivIntegrand ξ 0 q ∧
        psiMainDerivIntegrand ξ 0 q ≤
          (Real.exp (-ξ ^ 2 / 4) / (Real.pi * ξ)) * Real.exp (-q ^ 2) :=
      fun q ↦ by
        rw [psiMainDerivIntegrand_zero_z]
        refine ⟨by positivity, ?_⟩
        have hden : 2 * Real.pi * (ξ / 2) ^ 2 ≤ 2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2) := by
          nlinarith [sq_nonneg q, Real.pi_pos]
        have hexp_eq : Real.exp (-q ^ 2 - ξ ^ 2 / 4) =
            Real.exp (-ξ ^ 2 / 4) * Real.exp (-q ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
        calc (ξ / 2) * Real.exp (-q ^ 2 - ξ ^ 2 / 4) / (2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2))
            ≤ (ξ / 2) * Real.exp (-q ^ 2 - ξ ^ 2 / 4) / (2 * Real.pi * (ξ / 2) ^ 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          _ = (Real.exp (-ξ ^ 2 / 4) / (Real.pi * ξ)) * Real.exp (-q ^ 2) := by
              rw [hexp_eq]; field_simp [hξ0.ne', Real.pi_ne_zero]
    have hint_nn : 0 ≤ ∫ q : ℝ, psiMainDerivIntegrand ξ 0 q :=
      integral_nonneg fun q ↦ (hpt0 q).1
    have hint_g : Integrable (fun q : ℝ ↦
        (Real.exp (-ξ ^ 2 / 4) / (Real.pi * ξ)) * Real.exp (-q ^ 2)) :=
      ((integrable_exp_neg_mul_sq one_pos).const_mul
        (Real.exp (-ξ ^ 2 / 4) / (Real.pi * ξ))).congr
        (Filter.Eventually.of_forall fun q ↦ by simp)
    have hmono := integral_mono (integrable_psiMainDerivIntegrand hξ0 0) hint_g fun q ↦ (hpt0 q).2
    have hg_val : ∫ q : ℝ, (Real.exp (-ξ ^ 2 / 4) / (Real.pi * ξ)) * Real.exp (-q ^ 2) =
        (1 / (ξ * Real.sqrt Real.pi)) * Real.exp (-ξ ^ 2 / 4) := by
      have hgauss : ∫ q : ℝ, Real.exp (-q ^ 2) = Real.sqrt Real.pi := by
        simpa using integral_gaussian (1 : ℝ)
      have hne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hdiv : Real.sqrt Real.pi / Real.pi = 1 / Real.sqrt Real.pi :=
        (div_eq_div_iff Real.pi_ne_zero hne).mpr
          (by rw [one_mul, Real.mul_self_sqrt Real.pi_pos.le])
      rw [integral_const_mul, hgauss]
      calc (Real.exp (-ξ ^ 2 / 4) / (Real.pi * ξ)) * Real.sqrt Real.pi
          = (Real.exp (-ξ ^ 2 / 4) / ξ) * (Real.sqrt Real.pi / Real.pi) := by ring
        _ = (Real.exp (-ξ ^ 2 / 4) / ξ) * (1 / Real.sqrt Real.pi) := by rw [hdiv]
        _ = (1 / (ξ * Real.sqrt Real.pi)) * Real.exp (-ξ ^ 2 / 4) := by ring
    have hle2 : (1 / (ξ * Real.sqrt Real.pi)) * Real.exp (-ξ ^ 2 / 4) ≤
        (2 / (ξ * Real.sqrt Real.pi)) * Real.exp (-ξ ^ 2 / 4) := by
      have hpos : 0 ≤ Real.exp (-ξ ^ 2 / 4) / (ξ * Real.sqrt Real.pi) := by positivity
      linarith [show (1 / (ξ * Real.sqrt Real.pi)) * Real.exp (-ξ ^ 2 / 4) =
          Real.exp (-ξ ^ 2 / 4) / (ξ * Real.sqrt Real.pi) by ring,
        show (2 / (ξ * Real.sqrt Real.pi)) * Real.exp (-ξ ^ 2 / 4) =
          2 * (Real.exp (-ξ ^ 2 / 4) / (ξ * Real.sqrt Real.pi)) by ring]
    rw [abs_of_nonneg hint_nn]
    linarith [hmono, hg_val, hle2]
  · rw [deriv_psiMainBranch_of_pos hξ0 z]
    have hpt : ∀ q : ℝ, |psiMainDerivIntegrand ξ z q| ≤
        (Real.exp (-ξ ^ 2 / 4) / (Real.pi * (ξ / 2))) * Real.exp (-q ^ 2) := by
      intro q
      rw [psiMainDerivIntegrand_of_ne_zero hz, ← kDirM]
      have hk_bd : ‖kDirM ξ q‖ ≤ (ξ / 2) * Real.exp (-ξ ^ 2 / 4) * Real.exp (-q ^ 2 / 2) := by
        rw [kDirM_eq_ofReal, norm_mul, Complex.norm_of_nonneg (Real.exp_nonneg _),
          i_mul_sub_half_eqM, Complex.norm_def, Complex.normSq_add_mul_I]
        have hq2 : Real.sqrt ((-ξ / 2) ^ 2 + q ^ 2) * Real.exp (-q ^ 2 / 2) ≤ ξ / 2 := by
          have hsq : ((-ξ / 2) ^ 2 + q ^ 2) * Real.exp (-q ^ 2) ≤ (ξ / 2) ^ 2 := by
            have he : 1 + q ^ 2 ≤ Real.exp (q ^ 2) := by linarith [Real.add_one_le_exp (q ^ 2)]
            have h1 : (-ξ / 2) ^ 2 + q ^ 2 ≤ (ξ / 2) ^ 2 * (1 + q ^ 2) := by
              have : 1 ≤ (ξ / 2) ^ 2 := by nlinarith
              nlinarith [sq_nonneg q]
            rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
            exact h1.trans (mul_le_mul_of_nonneg_left he (sq_nonneg _))
          have hsqrt := Real.sqrt_le_sqrt hsq
          rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity)] at hsqrt
          have hre : Real.sqrt (Real.exp (-q ^ 2)) = Real.exp (-q ^ 2 / 2) := by
            rw [← Real.sqrt_sq (Real.exp_nonneg (-q ^ 2 / 2)), ← Real.exp_nat_mul]
            ring_nf
          rwa [hre] at hsqrt
        have hexp_eq : Real.exp (-q ^ 2 - ξ ^ 2 / 4) =
            Real.exp (-q ^ 2 / 2) * Real.exp (-ξ ^ 2 / 4) * Real.exp (-q ^ 2 / 2) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [hexp_eq]
        calc Real.sqrt ((-ξ / 2) ^ 2 + q ^ 2) *
              (Real.exp (-q ^ 2 / 2) * Real.exp (-ξ ^ 2 / 4) * Real.exp (-q ^ 2 / 2))
            = (Real.sqrt ((-ξ / 2) ^ 2 + q ^ 2) * Real.exp (-q ^ 2 / 2)) *
                Real.exp (-ξ ^ 2 / 4) * Real.exp (-q ^ 2 / 2) := by ring
          _ ≤ (ξ / 2) * Real.exp (-ξ ^ 2 / 4) * Real.exp (-q ^ 2 / 2) := by gcongr
      have hzk_bd : ‖-((z : ℂ) * kDirM ξ q)‖ ≤ 1 / 2 := by
        rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hexp1 : Real.exp (-q ^ 2 / 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg q])
        calc |z| * ‖kDirM ξ q‖
            ≤ |z| * ((ξ / 2) * Real.exp (-ξ ^ 2 / 4) * Real.exp (-q ^ 2 / 2)) :=
              mul_le_mul_of_nonneg_left hk_bd (abs_nonneg z)
          _ ≤ |z| * ((ξ / 2) * Real.exp (-ξ ^ 2 / 4) * 1) := by gcongr
          _ ≤ 1 / 2 := by linarith
      have hlog_bd : ‖Complex.log (1 - (z : ℂ) * kDirM ξ q)‖ ≤ 2 * |z| * ‖kDirM ξ q‖ := by
        have hlt1 : ‖-((z : ℂ) * kDirM ξ q)‖ < 1 := by linarith
        have h := Complex.norm_log_one_add_le hlt1
        rw [show (1 : ℂ) + -((z : ℂ) * kDirM ξ q) = 1 - (z : ℂ) * kDirM ξ q by ring] at h
        have hnorm : ‖-((z : ℂ) * kDirM ξ q)‖ = |z| * ‖kDirM ξ q‖ := by
          rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h12 : |z| * ‖kDirM ξ q‖ ≤ 1 / 2 := hnorm ▸ hzk_bd
        rw [hnorm] at h
        have hden : 1 - |z| * ‖kDirM ξ q‖ ≥ 1 / 2 := by linarith
        have hinv : (1 - |z| * ‖kDirM ξ q‖)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        have hnn : 0 ≤ |z| * ‖kDirM ξ q‖ := mul_nonneg (abs_nonneg z) (norm_nonneg (kDirM ξ q))
        calc ‖Complex.log (1 - (z : ℂ) * kDirM ξ q)‖
            ≤ (|z| * ‖kDirM ξ q‖) ^ 2 * (1 - |z| * ‖kDirM ξ q‖)⁻¹ / 2 + |z| * ‖kDirM ξ q‖ := h
          _ ≤ (|z| * ‖kDirM ξ q‖) * (1 / 2) * 2 / 2 + |z| * ‖kDirM ξ q‖ := by
              nlinarith [sq_nonneg (|z| * ‖kDirM ξ q‖)]
          _ ≤ 2 * |z| * ‖kDirM ξ q‖ := by linarith
      have hre_le : |(Complex.log (1 - (z : ℂ) * kDirM ξ q) /
          ((z : ℂ) * (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi))).re| ≤
          ‖Complex.log (1 - (z : ℂ) * kDirM ξ q)‖ /
            (|z| * ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ^ 2 * (2 * Real.pi)) := by
        refine (Complex.abs_re_le_norm _).trans_eq ?_
        rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow,
          show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      refine hre_le.trans ?_
      have hw_norm : ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ = Real.sqrt (q ^ 2 + (ξ / 2) ^ 2) := by
        rw [i_mul_sub_half_eqM, Complex.norm_def, Complex.normSq_add_mul_I,
          show (-ξ / 2) ^ 2 + q ^ 2 = q ^ 2 + (ξ / 2) ^ 2 by ring]
      have hk_rw : ‖kDirM ξ q‖ =
          ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ * Real.exp (-q ^ 2 - ξ ^ 2 / 4) := by
        rw [kDirM_eq_ofReal, norm_mul, Complex.norm_of_nonneg (Real.exp_nonneg _)]
      have hw_ge : ξ / 2 ≤ ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ := by
        rw [hw_norm]; exact (Real.sqrt_sq (half_pos hξ0).le).symm.trans_le
          (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg q]))
      have hw_pos : 0 < ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ := by linarith
      have hdiv_eq : 2 * |z| * ‖kDirM ξ q‖ /
            (|z| * ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ^ 2 * (2 * Real.pi)) =
          Real.exp (-q ^ 2 - ξ ^ 2 / 4) / (Real.pi * ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖) := by
        rw [hk_rw]; field_simp [abs_ne_zero.mpr hz, hw_pos.ne', Real.pi_ne_zero]
      calc ‖Complex.log (1 - (z : ℂ) * kDirM ξ q)‖ /
            (|z| * ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ^ 2 * (2 * Real.pi))
          ≤ (2 * |z| * ‖kDirM ξ q‖) /
              (|z| * ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ^ 2 * (2 * Real.pi)) :=
            div_le_div_of_nonneg_right hlog_bd (by positivity)
        _ = Real.exp (-q ^ 2 - ξ ^ 2 / 4) /
              (Real.pi * ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖) := hdiv_eq
        _ ≤ Real.exp (-q ^ 2 - ξ ^ 2 / 4) / (Real.pi * (ξ / 2)) :=
            div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity) (by gcongr)
        _ = (Real.exp (-ξ ^ 2 / 4) / (Real.pi * (ξ / 2))) * Real.exp (-q ^ 2) := by
            rw [show -q ^ 2 - ξ ^ 2 / 4 = -ξ ^ 2 / 4 + -q ^ 2 by ring, Real.exp_add]; ring
    have hint_g : Integrable (fun q : ℝ ↦
        (Real.exp (-ξ ^ 2 / 4) / (Real.pi * (ξ / 2))) * Real.exp (-q ^ 2)) :=
      ((integrable_exp_neg_mul_sq one_pos).const_mul
        (Real.exp (-ξ ^ 2 / 4) / (Real.pi * (ξ / 2)))).congr
        (Filter.Eventually.of_forall fun q ↦ by simp)
    have hnorm := MeasureTheory.norm_integral_le_integral_norm (μ := volume)
      (psiMainDerivIntegrand ξ z)
    have hmono := integral_mono (integrable_psiMainDerivIntegrand hξ0 z).norm hint_g
      fun q ↦ by simpa [Real.norm_eq_abs] using hpt q
    have hg_val : ∫ q : ℝ, (Real.exp (-ξ ^ 2 / 4) / (Real.pi * (ξ / 2))) * Real.exp (-q ^ 2) =
        (Real.exp (-ξ ^ 2 / 4) / (Real.pi * (ξ / 2))) * Real.sqrt Real.pi := by
      rw [integral_const_mul]
      have hgauss : ∫ q : ℝ, Real.exp (-q ^ 2) = Real.sqrt Real.pi := by
        simpa using integral_gaussian (1 : ℝ)
      rw [hgauss]
    have hsimp_rhs : (Real.exp (-ξ ^ 2 / 4) / (Real.pi * (ξ / 2))) * Real.sqrt Real.pi =
        (2 / (ξ * Real.sqrt Real.pi)) * Real.exp (-ξ ^ 2 / 4) := by
      have hne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hdiv : Real.sqrt Real.pi / Real.pi = 1 / Real.sqrt Real.pi :=
        (div_eq_div_iff Real.pi_ne_zero hne).mpr
          (by rw [one_mul, Real.mul_self_sqrt Real.pi_pos.le])
      calc (Real.exp (-ξ ^ 2 / 4) / (Real.pi * (ξ / 2))) * Real.sqrt Real.pi
          = (2 * Real.exp (-ξ ^ 2 / 4) / ξ) * (Real.sqrt Real.pi / Real.pi) := by ring
        _ = (2 * Real.exp (-ξ ^ 2 / 4) / ξ) * (1 / Real.sqrt Real.pi) := by rw [hdiv]
        _ = (2 / (ξ * Real.sqrt Real.pi)) * Real.exp (-ξ ^ 2 / 4) := by ring
    rw [Real.norm_eq_abs] at hnorm
    linarith [hnorm, hmono, hg_val, hsimp_rhs]

/-- Second-derivative integrand
`-q² exp(-2(q² + ξ² / 4)) / (π ‖1 - z (i q - ξ / 2) exp(-q² - ξ² / 4)‖²)` for `Ψ_ξ''(z)`. -/
def psiMainSecondIntegrand (ξ z q : ℝ) : ℝ :=
  -(q ^ 2 * Real.exp (-2 * (q ^ 2 + ξ ^ 2 / 4))) /
    (Real.pi * Complex.normSq (1 - (z : ℂ) * ((Complex.I * q - ξ / 2) *
      Complex.exp (-((q : ℂ) ^ 2 + (ξ : ℂ) ^ 2 / 4)))))

/-- Definitional unfolding of `psiMainSecondIntegrand`. -/
theorem psiMainSecondIntegrand_def : psiMainSecondIntegrand = fun (ξ z q : ℝ) ↦
    -(q ^ 2 * Real.exp (-2 * (q ^ 2 + ξ ^ 2 / 4))) /
      (Real.pi * Complex.normSq (1 - (z : ℂ) * ((Complex.I * q - ξ / 2) *
        Complex.exp (-((q : ℂ) ^ 2 + (ξ : ℂ) ^ 2 / 4))))) := by
  unfold psiMainSecondIntegrand; rfl

/-- Pointwise evaluation identity for `psiMainSecondIntegrand`. -/
@[simp] theorem psiMainSecondIntegrand_apply (ξ z q : ℝ) :
    psiMainSecondIntegrand ξ z q =
      -(q ^ 2 * Real.exp (-2 * (q ^ 2 + ξ ^ 2 / 4))) /
        (Real.pi * Complex.normSq (1 - (z : ℂ) * ((Complex.I * q - ξ / 2) *
          Complex.exp (-((q : ℂ) ^ 2 + (ξ : ℂ) ^ 2 / 4))))) := by
  unfold psiMainSecondIntegrand; rfl

/-- Nonpositivity of `psiMainSecondIntegrand ξ z q` everywhere. -/
theorem psiMainSecondIntegrand_nonpos (ξ z q : ℝ) : psiMainSecondIntegrand ξ z q ≤ 0 := by
  rw [psiMainSecondIntegrand_apply]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
    (mul_nonneg Real.pi_pos.le (Complex.normSq_nonneg _))

/-- Strict negativity of `psiMainSecondIntegrand ξ z q` for all `q ≠ 0`. -/
theorem psiMainSecondIntegrand_neg {ξ z q : ℝ} (hq : q ≠ 0) :
    psiMainSecondIntegrand ξ z q < 0 := by
  rw [psiMainSecondIntegrand_apply]
  change -(q ^ 2 * Real.exp (-2 * (q ^ 2 + ξ ^ 2 / 4))) /
      (Real.pi * Complex.normSq (1 - (z : ℂ) * kDirM ξ q)) < 0
  have hne : 1 - (z : ℂ) * kDirM ξ q ≠ 0 := by
    intro h
    by_cases hz0 : z = 0
    · rw [hz0] at h; simp at h
    · have him : (1 - (z : ℂ) * kDirM ξ q).im = 0 := by rw [h, Complex.zero_im]
      rw [kDirM_eq_ofReal, i_mul_sub_half_eqM] at him
      simp only [Complex.sub_im, Complex.one_im, zero_sub, Complex.mul_im, Complex.mul_re,
        Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_zero, zero_mul, mul_one, add_zero, zero_add, sub_zero] at him
      have hnz : z * q * Real.exp (-q ^ 2 - ξ ^ 2 / 4) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hz0 hq) (Real.exp_ne_zero _)
      exact hnz (by rw [mul_assoc]; linarith)
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (sq_pos_iff.mpr hq) (Real.exp_pos _)))
    (mul_pos Real.pi_pos (Complex.normSq_pos.mpr hne))

end Papers.arxiv_2307_15041
end
