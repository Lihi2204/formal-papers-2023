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

public import Papers.arxiv_2307_15041.MainBranchContinuity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Continuum Main Branch Second Derivative and Strict Concavity on `[z_c, +∞)`

This module extends `Papers.«arxiv-2307.15041».MainBranchContinuity` to prove the exact
second-derivative integral formulas for `Ψ_ξ''(z)` on `(z_c(ξ), +∞)` and `(-∞, z_c(ξ))` via
integration by parts and the Sokhotski–Plemelj `q → 0⁺` residue, together with strict concavity
and unconditional positivity `0 < Ψ_ξ'(z)` on `[z_c(ξ), +∞)` for every `ξ > 0` in
`arXiv:2307.15041v1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2307.15041».psiMainSecondIntegrand_neg_q`,
  `Papers.«arxiv-2307.15041».integral_psiMainSecondIntegrand_neg`: symmetry and strict negativity
  of the second-derivative integral.
* `Papers.«arxiv-2307.15041».hasDerivAt_deriv_psiMainBranch_of_gt_zCrit`,
  `Papers.«arxiv-2307.15041».deriv_deriv_psiMainBranch_of_gt_zCrit`:
  `Ψ_ξ''(z) = ∫ q, psiMainSecondIntegrand ξ z q < 0` on `z > z_c(ξ)` (including `z = 0`).
* `Papers.«arxiv-2307.15041».hasDerivAt_deriv_psiMainBranch_of_lt_zCrit`,
  `Papers.«arxiv-2307.15041».deriv_deriv_psiMainBranch_of_lt_zCrit`:
  `Ψ_ξ''(z) = 2 / (ξ z²) + ∫ q, psiMainSecondIntegrand ξ z q` on `z < z_c(ξ)`.
* `Papers.«arxiv-2307.15041».strictAntiOn_deriv_psiMainBranch_of_Ici_zCrit`,
  `Papers.«arxiv-2307.15041».strictConcaveOn_psiMainBranch_of_Ici_zCrit`,
  `Papers.«arxiv-2307.15041».deriv_psiMainBranch_pos_of_ge_zCrit`: strict concavity of `Ψ_ξ^0`
  and unconditional positivity `0 < Ψ_ξ'(z)` on `[z_c(ξ), +∞)` for all `ξ > 0`.

## Source correspondence

* Appendix A.1–A.3 (`\label{app:analytical}`, Tables III–V) and Fig. 10: analytical second
  derivative, concavity, and monotonicity of the main branch `Ψ_ξ^0`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology

namespace Papers.arxiv_2307_15041

/-! ### 1. Symmetry, Negativity, and Parametric `z`-Derivative of `Ψ_ξ'` -/

private def kDirD (ξ q : ℝ) : ℂ :=
  (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) * Complex.exp (-((q : ℂ) ^ 2 + (ξ : ℂ) ^ 2 / 4))

private lemma kDirD_eq_ofReal (ξ q : ℝ) :
    kDirD ξ q =
      (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) * ((Real.exp (-q ^ 2 - ξ ^ 2 / 4) : ℝ) : ℂ) := by
  unfold kDirD
  rw [show -((q : ℂ) ^ 2 + (ξ : ℂ) ^ 2 / 4) = ((-q ^ 2 - ξ ^ 2 / 4 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp]

private lemma i_mul_sub_half_eqD (ξ q : ℝ) :
    Complex.I * (q : ℂ) - (ξ : ℂ) / 2 = ((-ξ / 2 : ℝ) : ℂ) + (q : ℂ) * Complex.I := by
  push_cast; ring

private lemma norm_i_mul_sub_half_sqD (ξ q : ℝ) :
    ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ^ 2 = q ^ 2 + ξ ^ 2 / 4 := by
  rw [i_mul_sub_half_eqD, Complex.sq_norm, Complex.normSq_add_mul_I]; ring

private lemma i_mul_sub_half_ne_zeroD {ξ : ℝ} (hξ : ξ ≠ 0) (q : ℝ) :
    Complex.I * (q : ℂ) - (ξ : ℂ) / 2 ≠ 0 := by
  intro h
  have hnorm : ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ^ 2 = 0 := by rw [h, norm_zero]; norm_num
  rw [norm_i_mul_sub_half_sqD] at hnorm
  have : 0 < q ^ 2 + ξ ^ 2 / 4 := by positivity
  linarith

private lemma norm_kDirD (ξ q : ℝ) :
    ‖kDirD ξ q‖ = ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ * Real.exp (-q ^ 2 - ξ ^ 2 / 4) := by
  rw [kDirD_eq_ofReal, norm_mul, Complex.norm_of_nonneg (Real.exp_nonneg _)]

private lemma norm_kDirD_le_exp_neg_half_sq (ξ q : ℝ) :
    ‖kDirD ξ q‖ ≤ Real.exp (-q ^ 2 / 2) := by
  have hsq : ‖kDirD ξ q‖ ^ 2 ≤ (Real.exp (-q ^ 2 / 2)) ^ 2 := by
    rw [norm_kDirD, mul_pow, norm_i_mul_sub_half_sqD, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    have h1 : (q ^ 2 + ξ ^ 2 / 4) * Real.exp (2 * (-q ^ 2 - ξ ^ 2 / 4)) ≤
        Real.exp (q ^ 2 + ξ ^ 2 / 4) * Real.exp (2 * (-q ^ 2 - ξ ^ 2 / 4)) := by
      gcongr; linarith [Real.add_one_le_exp (q ^ 2 + ξ ^ 2 / 4)]
    refine h1.trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have : 0 ≤ ξ ^ 2 / 4 := by positivity
    linarith
  nlinarith [norm_nonneg (kDirD ξ q), Real.exp_pos (-q ^ 2 / 2)]

private lemma norm_kDirD_le_one (ξ q : ℝ) : ‖kDirD ξ q‖ ≤ 1 := by
  refine (norm_kDirD_le_exp_neg_half_sq ξ q).trans ?_
  rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg q]

private lemma mul_kDirD_re (ξ z q : ℝ) :
    ((z : ℂ) * kDirD ξ q).re = -z * (ξ / 2) * Real.exp (-q ^ 2 - ξ ^ 2 / 4) := by
  rw [kDirD_eq_ofReal, i_mul_sub_half_eqD, ← mul_assoc]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma mul_kDirD_im (ξ z q : ℝ) :
    ((z : ℂ) * kDirD ξ q).im = z * q * Real.exp (-q ^ 2 - ξ ^ 2 / 4) := by
  rw [kDirD_eq_ofReal, i_mul_sub_half_eqD, ← mul_assoc]
  simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma one_sub_mul_kDirD_mem_slitPlane {q : ℝ} (hq : q ≠ 0) (ξ z : ℝ) :
    1 - (z : ℂ) * kDirD ξ q ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases hz : z = 0
  · left; simp [hz]
  · right
    simp only [Complex.sub_im, Complex.one_im, zero_sub, mul_kDirD_im]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hz hq) (Real.exp_pos _).ne')

private lemma div_ofReal_reD (c : ℂ) (r : ℝ) : (c / (r : ℂ)).re = c.re / r := by
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, div_eq_mul_inv]

private lemma aestronglyMeasurable_of_continuousOn_compl_zeroD {f : ℝ → ℝ}
    (hcont : ContinuousOn f ({0}ᶜ)) : AEStronglyMeasurable f volume := by
  have hvol : volume.restrict ({0}ᶜ : Set ℝ) = volume :=
    Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; simp)
  rw [← hvol]
  exact hcont.aestronglyMeasurable isOpen_compl_singleton.measurableSet

private lemma psiMainSecondIntegrand_eq_kDirD (ξ z q : ℝ) :
    psiMainSecondIntegrand ξ z q =
      -(q ^ 2 * Real.exp (-2 * (q ^ 2 + ξ ^ 2 / 4))) /
        (Real.pi * Complex.normSq (1 - (z : ℂ) * kDirD ξ q)) := by
  rw [psiMainSecondIntegrand_apply, kDirD]

private lemma kDirD_neg_q (ξ q : ℝ) :
    kDirD ξ (-q) = starRingEnd ℂ (kDirD ξ q) := by
  have hden : Complex.I * ((-q : ℝ) : ℂ) - (ξ : ℂ) / 2 =
      starRingEnd ℂ (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) := by
    rw [i_mul_sub_half_eqD, i_mul_sub_half_eqD, map_add, map_mul, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  rw [kDirD_eq_ofReal, kDirD_eq_ofReal, neg_sq, hden, map_mul, Complex.conj_ofReal]

/-- Even symmetry `psiMainSecondIntegrand ξ z (-q) = psiMainSecondIntegrand ξ z q`. -/
theorem psiMainSecondIntegrand_neg_q (ξ z q : ℝ) :
    psiMainSecondIntegrand ξ z (-q) = psiMainSecondIntegrand ξ z q := by
  rw [psiMainSecondIntegrand_eq_kDirD, psiMainSecondIntegrand_eq_kDirD, neg_sq, kDirD_neg_q]
  have hconj : 1 - (z : ℂ) * starRingEnd ℂ (kDirD ξ q) =
      starRingEnd ℂ (1 - (z : ℂ) * kDirD ξ q) := by
    rw [map_sub, map_one, map_mul, Complex.conj_ofReal]
  rw [hconj, Complex.normSq_conj]

private lemma continuousOn_psiMainSecondIntegrand_compl_zeroD (ξ z : ℝ) :
    ContinuousOn (psiMainSecondIntegrand ξ z) ({0}ᶜ) := by
  intro q hq
  have hq0 : q ≠ 0 := Set.mem_compl_singleton_iff.mp hq
  have hfun : psiMainSecondIntegrand ξ z = fun s : ℝ ↦
      -(s ^ 2 * Real.exp (-2 * (s ^ 2 + ξ ^ 2 / 4))) /
        (Real.pi * Complex.normSq (1 - (z : ℂ) * kDirD ξ s)) :=
    funext (psiMainSecondIntegrand_eq_kDirD ξ z)
  rw [hfun]
  have hne : 1 - (z : ℂ) * kDirD ξ q ≠ 0 :=
    Complex.slitPlane_ne_zero (one_sub_mul_kDirD_mem_slitPlane hq0 ξ z)
  have hden_pos : 0 < Real.pi * Complex.normSq (1 - (z : ℂ) * kDirD ξ q) :=
    mul_pos Real.pi_pos (Complex.normSq_pos.mpr hne)
  have hnum_c : Continuous fun s : ℝ ↦ -(s ^ 2 * Real.exp (-2 * (s ^ 2 + ξ ^ 2 / 4))) := by
    fun_prop
  have hk_c : Continuous fun s : ℝ ↦ 1 - (z : ℂ) * kDirD ξ s := by
    unfold kDirD; fun_prop
  have hden_c : Continuous fun s : ℝ ↦ Real.pi * Complex.normSq (1 - (z : ℂ) * kDirD ξ s) :=
    continuous_const.mul (Complex.continuous_normSq.comp hk_c)
  exact (hnum_c.continuousAt.div hden_c.continuousAt hden_pos.ne').continuousWithinAt

/-- Strict negativity of `∫ q, psiMainSecondIntegrand ξ z q` for all `ξ, z : ℝ`. -/
theorem integral_psiMainSecondIntegrand_neg (ξ z : ℝ) :
    ∫ q : ℝ, psiMainSecondIntegrand ξ z q < 0 := by
  have hf_int := integrable_psiMainSecondIntegrand ξ z
  have hcont : ContinuousOn (psiMainSecondIntegrand ξ z) (Set.Icc 1 2) :=
    (continuousOn_psiMainSecondIntegrand_compl_zeroD ξ z).mono fun q hq ↦
      Set.mem_compl_singleton_iff.mpr (by linarith [hq.1])
  obtain ⟨q₀, hq₀_mem, hq₀_max⟩ := isCompact_Icc.exists_isMaxOn
    (⟨1, by norm_num⟩ : (Set.Icc (1 : ℝ) 2).Nonempty) hcont
  have hm_neg : psiMainSecondIntegrand ξ z q₀ < 0 :=
    psiMainSecondIntegrand_neg (by linarith [hq₀_mem.1])
  have hset_le : ∫ q in Set.Icc (1 : ℝ) 2, psiMainSecondIntegrand ξ z q ≤
      psiMainSecondIntegrand ξ z q₀ := by
    have hconst : ∫ _ in Set.Icc (1 : ℝ) 2, psiMainSecondIntegrand ξ z q₀ =
        psiMainSecondIntegrand ξ z q₀ := by simp; norm_num
    rw [← hconst]
    exact setIntegral_mono_on hf_int.integrableOn continuousOn_const.integrableOn_Icc
      measurableSet_Icc fun q hq ↦ hq₀_max hq
  have hle_univ : ∫ q : ℝ, psiMainSecondIntegrand ξ z q ≤
      ∫ q in Set.Icc (1 : ℝ) 2, psiMainSecondIntegrand ξ z q := by
    have hpos_ae : ∀ᵐ q : ℝ ∂volume, 0 ≤ -psiMainSecondIntegrand ξ z q :=
      Filter.Eventually.of_forall fun q ↦ neg_nonneg.mpr (psiMainSecondIntegrand_nonpos ξ z q)
    have h := setIntegral_le_integral (s := Set.Icc (1 : ℝ) 2) hf_int.neg hpos_ae
    change ∫ q in Set.Icc (1 : ℝ) 2, -psiMainSecondIntegrand ξ z q ≤
      ∫ q : ℝ, -psiMainSecondIntegrand ξ z q at h
    rw [integral_neg, integral_neg] at h
    linarith
  linarith

private lemma integral_even_eq_two_mul_IoiD {f : ℝ → ℝ} (hf : Integrable f)
    (heven : ∀ q : ℝ, f (-q) = f q) :
    ∫ q : ℝ, f q = 2 * ∫ q in Set.Ioi (0 : ℝ), f q := by
  have hadd := integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hf
  have hneg_iic : ∫ q in Set.Iic (0 : ℝ), f q = ∫ q in Set.Ioi (0 : ℝ), f q := by
    have hcomp := integral_comp_neg_Iic (0 : ℝ) f
    simp only [neg_zero] at hcomp; rw [← hcomp]
    exact setIntegral_congr_fun measurableSet_Iic fun q _ ↦ (heven q).symm
  rw [Set.compl_Iic, hneg_iic] at hadd; linarith

private def psiMainDerivZDeriv (ξ z q : ℝ) : ℝ :=
  ((-kDirD ξ q / (1 - (z : ℂ) * kDirD ξ q)) /
      ((z : ℂ) * (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi)) -
    Complex.log (1 - (z : ℂ) * kDirD ξ q) /
      ((z : ℂ) ^ 2 * (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi))).re

private lemma psiMainDerivZDeriv_neg_q (ξ z q : ℝ) :
    psiMainDerivZDeriv ξ z (-q) = psiMainDerivZDeriv ξ z q := by
  by_cases hq : q = 0
  · subst hq; simp
  · by_cases hz : z = 0
    · subst hz; simp [psiMainDerivZDeriv]
    · unfold psiMainDerivZDeriv
      have hden_conj_lin : Complex.I * ((-q : ℝ) : ℂ) - (ξ : ℂ) / 2 =
          starRingEnd ℂ (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) := by
        rw [i_mul_sub_half_eqD, i_mul_sub_half_eqD, map_add, map_mul, Complex.conj_ofReal,
          Complex.conj_ofReal, Complex.conj_I]
        push_cast; ring
      have hconj_k : kDirD ξ (-q) = starRingEnd ℂ (kDirD ξ q) := kDirD_neg_q ξ q
      have hconj_arg : 1 - (z : ℂ) * kDirD ξ (-q) =
          starRingEnd ℂ (1 - (z : ℂ) * kDirD ξ q) := by
        rw [hconj_k, map_sub, map_one, map_mul, Complex.conj_ofReal]
      have h1w : 1 - (z : ℂ) * kDirD ξ q ∈ Complex.slitPlane :=
        one_sub_mul_kDirD_mem_slitPlane hq ξ z
      have harg_ne_pi : (1 - (z : ℂ) * kDirD ξ q).arg ≠ Real.pi := by
        intro hpi; rw [Complex.arg_eq_pi_iff] at hpi
        rcases Complex.mem_slitPlane_iff.mp h1w with hre | him
        · linarith [hpi.1]
        · exact him hpi.2
      have hpi : (2 * (Real.pi : ℂ)) = starRingEnd ℂ (2 * (Real.pi : ℂ)) := by
        rw [show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
          Complex.conj_ofReal]
      have hconj_d1 : (z : ℂ) * (Complex.I * ((-q : ℝ) : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi) =
          starRingEnd ℂ ((z : ℂ) * (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi)) := by
        nth_rw 1 [hpi]
        simp only [map_mul, map_pow, Complex.conj_ofReal, hden_conj_lin]
      have hconj_d2 :
          (z : ℂ) ^ 2 * (Complex.I * ((-q : ℝ) : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi) =
          starRingEnd ℂ
            ((z : ℂ) ^ 2 * (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi)) := by
        nth_rw 1 [hpi]
        simp only [map_mul, map_pow, Complex.conj_ofReal, hden_conj_lin]
      rw [hconj_arg, hconj_k, Complex.log_conj _ harg_ne_pi, hconj_d1, hconj_d2,
        ← map_neg (starRingEnd ℂ), ← map_div₀ (starRingEnd ℂ), ← map_div₀ (starRingEnd ℂ),
        ← map_div₀ (starRingEnd ℂ), ← map_sub (starRingEnd ℂ), Complex.conj_re]

private lemma hasDerivAt_psiMainDerivIntegrand_z {ξ z : ℝ} (hξ : 0 < ξ) (hz : z ≠ 0)
    {q : ℝ} (hq : q ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ psiMainDerivIntegrand ξ x q) (psiMainDerivZDeriv ξ z q) z := by
  let C : ℂ := (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi)
  have hev : (fun x : ℝ ↦ psiMainDerivIntegrand ξ x q) =ᶠ[𝓝 z] fun x : ℝ ↦
      (Complex.log (1 - (x : ℂ) * kDirD ξ q) / ((x : ℂ) * C)).re := by
    filter_upwards [isOpen_ne.mem_nhds hz] with x hx
    rw [psiMainDerivIntegrand_of_ne_zero hx, kDirD]; dsimp [C]; rw [mul_assoc]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hC : C ≠ 0 := mul_ne_zero (pow_ne_zero 2 (i_mul_sub_half_ne_zeroD hξ.ne' q))
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have h1w : 1 - (z : ℂ) * kDirD ξ q ∈ Complex.slitPlane :=
    one_sub_mul_kDirD_mem_slitPlane hq ξ z
  have hlin : HasDerivAt (fun x : ℝ ↦ 1 - (x : ℂ) * kDirD ξ q) (-kDirD ξ q) z := by
    simpa using (((Complex.ofRealCLM.hasDerivAt).mul_const (kDirD ξ q)).const_sub 1)
  have hlog := (Complex.hasDerivAt_log h1w).comp z hlin
  have hden : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * C) (1 * C) z :=
    (Complex.ofRealCLM.hasDerivAt).mul_const C
  simp only [one_mul] at hden
  have hdiv := hlog.div hden (mul_ne_zero (Complex.ofReal_ne_zero.mpr hz) hC)
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt z hdiv
  refine hre.congr_deriv ?_
  simp only [Complex.reCLM_apply, Function.comp_apply]
  congr 1
  have h1w_ne : 1 - (z : ℂ) * kDirD ξ q ≠ 0 := Complex.slitPlane_ne_zero h1w
  have hzc : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
  dsimp only [C]
  field_simp [hzc, h1w_ne, hC]

private lemma exists_bound_psiMainDerivZDeriv {ξ z₀ : ℝ} (hξ : 0 < ξ) (hz₀ : z₀ ≠ 0)
    (hzc : z₀ ≠ zCrit ξ) :
    ∃ δ > 0, (∀ z ∈ Metric.ball z₀ δ, z ≠ 0) ∧ ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ q : ℝ ∂volume, ∀ z ∈ Metric.ball z₀ δ, ‖psiMainDerivZDeriv ξ z q‖ ≤ bound q := by
  let δ : ℝ := min (|z₀| / 2) (|z₀ - zCrit ξ| / 2)
  have hδ : 0 < δ := lt_min (half_pos (abs_pos.mpr hz₀))
    (half_pos (abs_pos.mpr (sub_ne_zero.mpr hzc)))
  have hz_ne_on : ∀ z ∈ Metric.ball z₀ δ, z ≠ 0 := fun z hz ↦ by
    have hzd : |z - z₀| < δ := by rw [← Real.dist_eq]; exact Metric.mem_ball.mp hz
    have h1 : |z - z₀| < |z₀| / 2 := hzd.trans_le (min_le_left _ _)
    have hz₀_pos : 0 < |z₀| := abs_pos.mpr hz₀
    have := abs_sub_abs_le_abs_sub z₀ z; rw [abs_sub_comm z₀ z] at this
    exact abs_pos.mp (by linarith)
  let M : ℝ := |z₀| + δ + 1
  have hM_pos : 0 < M := by positivity
  let Δ : ℝ := |z₀ - zCrit ξ| / 2
  have hΔ_pos : 0 < Δ := half_pos (abs_pos.mpr (sub_ne_zero.mpr hzc))
  let ε₀ : ℝ := Δ * (ξ / 2) * Real.exp (-ξ ^ 2 / 4) / 2
  have hε₀_pos : 0 < ε₀ := by positivity
  have hcont_exp : ContinuousAt (fun q : ℝ ↦ Real.exp (-q ^ 2 - ξ ^ 2 / 4)) 0 := by fun_prop
  have hexp0 : Real.exp (-(0 : ℝ) ^ 2 - ξ ^ 2 / 4) = Real.exp (-ξ ^ 2 / 4) := by ring_nf
  have hball_q := Metric.continuousAt_iff.mp hcont_exp
    (ε₀ / (M * (ξ / 2) + 1)) (div_pos hε₀_pos (by positivity))
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := hball_q
  let qMin : ℝ := r₀ / 2
  have hqMin_pos : 0 < qMin := half_pos hr₀_pos
  have hnear : ∀ q, |q| ≤ qMin → ∀ z ∈ Metric.ball z₀ δ,
      ε₀ ≤ ‖1 - (z : ℂ) * kDirD ξ q‖ := by
    intro q hq z hz
    have hzd : |z - z₀| < δ := by simpa [Real.dist_eq] using hz
    have hzc_dist : |z - zCrit ξ| ≥ Δ := by
      have h2 : |z - z₀| < Δ := hzd.trans_le (min_le_right _ _)
      have := abs_sub_abs_le_abs_sub (z₀ - zCrit ξ) (z - zCrit ξ)
      rw [show (z₀ - zCrit ξ) - (z - zCrit ξ) = z₀ - z by ring, abs_sub_comm z₀ z] at this
      dsimp only [Δ] at h2 ⊢; linarith
    have hz_abs : |z| ≤ M := by
      have := abs_sub_abs_le_abs_sub z z₀; dsimp only [M]; linarith
    have hre0 : 2 * ε₀ ≤ |1 + z * (ξ / 2) * Real.exp (-ξ ^ 2 / 4)| := by
      have hid : 1 + z * (ξ / 2) * Real.exp (-ξ ^ 2 / 4) =
          (z - zCrit ξ) * ((ξ / 2) * Real.exp (-ξ ^ 2 / 4)) := by
        rw [zCrit_apply, sub_mul]
        have : zCrit ξ * ((ξ / 2) * Real.exp (-ξ ^ 2 / 4)) = -1 := by
          rw [zCrit_apply, show -ξ ^ 2 / 4 = -(ξ ^ 2 / 4) by ring, Real.exp_neg]
          field_simp [hξ.ne', (Real.exp_pos _).ne']
        rw [zCrit_apply] at this; linarith
      rw [hid, abs_mul, abs_of_pos (by positivity : 0 < (ξ / 2) * Real.exp (-ξ ^ 2 / 4))]
      dsimp only [ε₀]
      calc 2 * (Δ * (ξ / 2) * Real.exp (-ξ ^ 2 / 4) / 2)
          = Δ * ((ξ / 2) * Real.exp (-ξ ^ 2 / 4)) := by ring
        _ ≤ |z - zCrit ξ| * ((ξ / 2) * Real.exp (-ξ ^ 2 / 4)) := by gcongr
    have hqd : dist q 0 < r₀ := by
      simpa [Real.dist_eq] using lt_of_le_of_lt hq (half_lt_self hr₀_pos)
    have hexp_diff : |Real.exp (-q ^ 2 - ξ ^ 2 / 4) - Real.exp (-ξ ^ 2 / 4)| <
        ε₀ / (M * (ξ / 2) + 1) := by
      simpa [Real.dist_eq, hexp0, show -ξ ^ 2 / 4 = -(ξ ^ 2 / 4) by ring] using hr₀ hqd
    have hre_diff : |(1 - (z : ℂ) * kDirD ξ q).re - (1 + z * (ξ / 2) * Real.exp (-ξ ^ 2 / 4))| <
        ε₀ := by
      rw [Complex.sub_re, Complex.one_re, mul_kDirD_re]
      have heq : 1 - (-z * (ξ / 2) * Real.exp (-q ^ 2 - ξ ^ 2 / 4)) -
          (1 + z * (ξ / 2) * Real.exp (-ξ ^ 2 / 4)) =
          z * (ξ / 2) * (Real.exp (-q ^ 2 - ξ ^ 2 / 4) - Real.exp (-ξ ^ 2 / 4)) := by ring
      rw [heq, abs_mul, abs_mul, abs_of_pos (half_pos hξ)]
      calc |z| * (ξ / 2) * |Real.exp (-q ^ 2 - ξ ^ 2 / 4) - Real.exp (-ξ ^ 2 / 4)|
          ≤ M * (ξ / 2) * |Real.exp (-q ^ 2 - ξ ^ 2 / 4) - Real.exp (-ξ ^ 2 / 4)| := by gcongr
        _ < (M * (ξ / 2) + 1) * (ε₀ / (M * (ξ / 2) + 1)) := by
            have h1 : M * (ξ / 2) ≤ M * (ξ / 2) + 1 := by linarith
            calc M * (ξ / 2) * |Real.exp (-q ^ 2 - ξ ^ 2 / 4) - Real.exp (-ξ ^ 2 / 4)|
                ≤ (M * (ξ / 2) + 1) *
                    |Real.exp (-q ^ 2 - ξ ^ 2 / 4) - Real.exp (-ξ ^ 2 / 4)| := by
                  gcongr
              _ < (M * (ξ / 2) + 1) * (ε₀ / (M * (ξ / 2) + 1)) :=
                  mul_lt_mul_of_pos_left hexp_diff (by positivity)
        _ = ε₀ := mul_div_cancel₀ ε₀ (by positivity)
    have hre_ge : ε₀ ≤ |(1 - (z : ℂ) * kDirD ξ q).re| := by
      have := abs_sub_abs_le_abs_sub (1 + z * (ξ / 2) * Real.exp (-ξ ^ 2 / 4))
        (1 - (z : ℂ) * kDirD ξ q).re
      rw [abs_sub_comm] at this; linarith
    exact hre_ge.trans (Complex.abs_re_le_norm _)
  let Q : ℝ := max (max 1 qMin) (Real.sqrt (2 * Real.log (2 * M + 2)))
  have hQ0 : 0 ≤ Q := le_trans zero_le_one ((le_max_left _ _).trans (le_max_left _ _))
  have hQ_exp : M * Real.exp (-Q ^ 2 / 2) ≤ 1 / 2 := by
    have hsq : Real.sqrt (2 * Real.log (2 * M + 2)) ≤ Q := le_max_right _ _
    have h2 : 2 * Real.log (2 * M + 2) ≤ Q ^ 2 := by
      have hlog_nn : 0 ≤ 2 * Real.log (2 * M + 2) :=
        mul_nonneg zero_le_two (Real.log_nonneg (by linarith))
      calc 2 * Real.log (2 * M + 2) = (Real.sqrt (2 * Real.log (2 * M + 2))) ^ 2 :=
            (Real.sq_sqrt hlog_nn).symm
        _ ≤ Q ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (2 * Real.log (2 * M + 2))]) hsq
    have h3 : Real.exp (-Q ^ 2 / 2) ≤ (2 * M + 2)⁻¹ := by
      rw [← Real.exp_log (by linarith : 0 < 2 * M + 2), ← Real.exp_neg, Real.exp_le_exp]; linarith
    calc M * Real.exp (-Q ^ 2 / 2)
        ≤ M * (2 * M + 2)⁻¹ := mul_le_mul_of_nonneg_left h3 hM_pos.le
      _ ≤ 1 / 2 := by rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) two_pos]; linarith
  let cMin : ℝ := min ε₀ (min (1 / 2) ((|z₀| / 2) * qMin * Real.exp (-Q ^ 2 - ξ ^ 2 / 4)))
  have hcMin_pos : 0 < cMin := lt_min hε₀_pos (lt_min (by norm_num) (by positivity))
  let denMin₁ : ℝ := (|z₀| / 2) * (ξ / 2) ^ 2 * (2 * Real.pi)
  let denMin₂ : ℝ := (|z₀| / 2) ^ 2 * (ξ / 2) ^ 2 * (2 * Real.pi)
  have hden₁ : 0 < denMin₁ := by positivity
  have hden₂ : 0 < denMin₂ := by positivity
  let C₁ : ℝ := 1 / (cMin * denMin₁) + (max |Real.log cMin| |Real.log (1 + M)| + Real.pi) / denMin₂
  let C₂ : ℝ := 2 / denMin₁ + (3 / 2) * M / denMin₂
  let bound : ℝ → ℝ := fun q ↦ Set.indicator (Set.Icc (-Q) Q) (fun _ ↦ C₁) q +
    C₂ * Real.exp (-q ^ 2 / 2)
  refine ⟨δ, hδ, hz_ne_on, bound, ?_, ?_⟩
  · refine ((integrable_indicator_iff measurableSet_Icc).mpr
      continuousOn_const.integrableOn_Icc).add ?_
    exact ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).congr
      (Filter.Eventually.of_forall fun q ↦ by ring_nf)).const_mul C₂
  · refine Filter.Eventually.of_forall fun q z hz ↦ ?_
    have hz_dist : |z - z₀| < δ := by simpa [Real.dist_eq] using hz
    have hz_lo : |z₀| / 2 ≤ |z| := by
      have := abs_sub_abs_le_abs_sub z₀ z; rw [abs_sub_comm z₀ z] at this
      have h1 : |z - z₀| < |z₀| / 2 := hz_dist.trans_le (min_le_left _ _)
      linarith
    have hz_hi : |z| ≤ M := by
      have := abs_sub_abs_le_abs_sub z z₀; dsimp only [M]; linarith
    have hwi_ge : (ξ / 2) ^ 2 ≤ ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ^ 2 := by
      rw [norm_i_mul_sub_half_sqD]; nlinarith [sq_nonneg q]
    have h2pi : (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    have hd1_ge : denMin₁ ≤ ‖(z : ℂ) * (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 *
        (2 * Real.pi)‖ := by
      rw [h2pi, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      dsimp only [denMin₁]; gcongr
    have hd2_ge : denMin₂ ≤ ‖(z : ℂ) ^ 2 * (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 *
        (2 * Real.pi)‖ := by
      rw [h2pi, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      have hz2 : (|z₀| / 2) ^ 2 ≤ |z| ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg z₀, abs_nonneg z]) hz_lo
      dsimp only [denMin₂]; gcongr
    have htri : ‖psiMainDerivZDeriv ξ z q‖ ≤
        ‖kDirD ξ q‖ / (‖1 - (z : ℂ) * kDirD ξ q‖ * denMin₁) +
          ‖Complex.log (1 - (z : ℂ) * kDirD ξ q)‖ / denMin₂ := by
      rw [Real.norm_eq_abs, psiMainDerivZDeriv]
      refine (Complex.abs_re_le_norm _).trans ((norm_sub_le _ _).trans ?_)
      rw [norm_div, norm_div, norm_div, norm_neg]
      have hc1 : ‖kDirD ξ q‖ /
            (‖1 - (z : ℂ) * kDirD ξ q‖ *
              ‖(z : ℂ) * (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi)‖) ≤
          ‖kDirD ξ q‖ / (‖1 - (z : ℂ) * kDirD ξ q‖ * denMin₁) := by
        by_cases h1w0 : 1 - (z : ℂ) * kDirD ξ q = 0
        · simp [h1w0]
        · have hpos : 0 < ‖1 - (z : ℂ) * kDirD ξ q‖ * denMin₁ :=
            mul_pos (norm_pos_iff.mpr h1w0) hden₁
          exact div_le_div_of_nonneg_left (norm_nonneg _) hpos
            (mul_le_mul_of_nonneg_left hd1_ge (norm_nonneg _))
      have hc2 : ‖Complex.log (1 - (z : ℂ) * kDirD ξ q)‖ /
            ‖(z : ℂ) ^ 2 * (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi)‖ ≤
          ‖Complex.log (1 - (z : ℂ) * kDirD ξ q)‖ / denMin₂ :=
        div_le_div_of_nonneg_left (norm_nonneg _) hden₂ hd2_ge
      rw [div_div]
      exact add_le_add hc1 hc2
    refine htri.trans ?_
    dsimp only [bound]
    by_cases hq_mem : q ∈ Set.Icc (-Q) Q
    · rw [Set.indicator_of_mem hq_mem]
      have h1w_lo : cMin ≤ ‖1 - (z : ℂ) * kDirD ξ q‖ := by
        by_cases hqm : |q| ≤ qMin
        · exact (min_le_left _ _).trans (hnear q hqm z hz)
        · push Not at hqm
          have him : (|z₀| / 2) * qMin * Real.exp (-Q ^ 2 - ξ ^ 2 / 4) ≤
              |(1 - (z : ℂ) * kDirD ξ q).im| := by
            simp only [Complex.sub_im, Complex.one_im, zero_sub, abs_neg, mul_kDirD_im, abs_mul,
              abs_of_pos (Real.exp_pos _)]
            have hexp : Real.exp (-Q ^ 2 - ξ ^ 2 / 4) ≤ Real.exp (-q ^ 2 - ξ ^ 2 / 4) := by
              rw [Real.exp_le_exp]
              have hq2 : q ^ 2 ≤ Q ^ 2 := by
                rw [← sq_abs q]; exact sq_le_sq' (by linarith [abs_nonneg q]) (abs_le.mpr hq_mem)
              linarith
            exact mul_le_mul (mul_le_mul hz_lo hqm.le (by positivity) (by positivity))
              hexp (Real.exp_nonneg _) (by positivity)
          exact ((min_le_right _ _).trans (min_le_right _ _)).trans
            (him.trans (Complex.abs_im_le_norm _))
      have h1w_hi : ‖1 - (z : ℂ) * kDirD ξ q‖ ≤ 1 + M := by
        calc ‖1 - (z : ℂ) * kDirD ξ q‖ ≤ ‖(1 : ℂ)‖ + ‖(z : ℂ) * kDirD ξ q‖ := norm_sub_le _ _
          _ ≤ 1 + |z| * ‖kDirD ξ q‖ := by
              rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ 1 + M * 1 := by gcongr; exact norm_kDirD_le_one ξ q
          _ = 1 + M := by ring
      have hlog_bd : ‖Complex.log (1 - (z : ℂ) * kDirD ξ q)‖ ≤
          max |Real.log cMin| |Real.log (1 + M)| + Real.pi := by
        have hdecomp : Complex.log (1 - (z : ℂ) * kDirD ξ q) =
            (Real.log ‖1 - (z : ℂ) * kDirD ξ q‖ : ℂ) +
              (Complex.arg (1 - (z : ℂ) * kDirD ξ q) : ℂ) * Complex.I := by
          rw [← Complex.log_re, ← Complex.log_im, Complex.re_add_im]
        have hlr : |Real.log ‖1 - (z : ℂ) * kDirD ξ q‖| ≤
            max |Real.log cMin| |Real.log (1 + M)| := by
          rw [abs_le]
          have hlo := Real.log_le_log hcMin_pos h1w_lo
          have hhi := Real.log_le_log (hcMin_pos.trans_le h1w_lo) h1w_hi
          refine ⟨?_, ?_⟩
          · linarith [neg_abs_le (Real.log cMin), le_max_left |Real.log cMin| |Real.log (1 + M)|]
          · linarith [le_abs_self (Real.log (1 + M)),
              le_max_right |Real.log cMin| |Real.log (1 + M)|]
        calc ‖Complex.log (1 - (z : ℂ) * kDirD ξ q)‖
            ≤ ‖(Real.log ‖1 - (z : ℂ) * kDirD ξ q‖ : ℂ)‖ +
                ‖(Complex.arg (1 - (z : ℂ) * kDirD ξ q) : ℂ) * Complex.I‖ := by
              rw [hdecomp]; exact norm_add_le _ _
          _ = |Real.log ‖1 - (z : ℂ) * kDirD ξ q‖| + |Complex.arg (1 - (z : ℂ) * kDirD ξ q)| := by
              rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
                Complex.norm_real, Real.norm_eq_abs]
          _ ≤ max |Real.log cMin| |Real.log (1 + M)| + Real.pi :=
              add_le_add hlr (Complex.abs_arg_le_pi _)
      have hterm1 : ‖kDirD ξ q‖ / (‖1 - (z : ℂ) * kDirD ξ q‖ * denMin₁) ≤ 1 / (cMin * denMin₁) :=
        div_le_div₀ zero_le_one (norm_kDirD_le_one ξ q) (by positivity)
          (mul_le_mul_of_nonneg_right h1w_lo hden₁.le)
      have hterm2 : ‖Complex.log (1 - (z : ℂ) * kDirD ξ q)‖ / denMin₂ ≤
          (max |Real.log cMin| |Real.log (1 + M)| + Real.pi) / denMin₂ :=
        div_le_div_of_nonneg_right hlog_bd hden₂.le
      have htail_nn : 0 ≤ C₂ * Real.exp (-q ^ 2 / 2) := by positivity
      dsimp only [C₁]; linarith
    · rw [Set.indicator_of_notMem hq_mem, zero_add]
      have hq_gt : Q < |q| := by by_contra hle; exact hq_mem (abs_le.mp (not_lt.mp hle))
      have hzk : ‖-(z : ℂ) * kDirD ξ q‖ ≤ 1 / 2 := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        have hexp_le : Real.exp (-q ^ 2 / 2) ≤ Real.exp (-Q ^ 2 / 2) := by
          rw [Real.exp_le_exp]
          have : Q ^ 2 ≤ q ^ 2 := by rw [← sq_abs q]; exact sq_le_sq' (by linarith) hq_gt.le
          linarith
        calc |z| * ‖kDirD ξ q‖
            ≤ M * Real.exp (-q ^ 2 / 2) :=
              mul_le_mul hz_hi (norm_kDirD_le_exp_neg_half_sq ξ q) (norm_nonneg _) hM_pos.le
          _ ≤ M * Real.exp (-Q ^ 2 / 2) := mul_le_mul_of_nonneg_left hexp_le hM_pos.le
          _ ≤ 1 / 2 := hQ_exp
      have h1w_ge : 1 / 2 ≤ ‖1 - (z : ℂ) * kDirD ξ q‖ := by
        have := norm_sub_norm_le (1 : ℂ) ((z : ℂ) * kDirD ξ q)
        rw [norm_one] at this; rw [neg_mul, norm_neg] at hzk; linarith
      have hlog := Complex.norm_log_one_add_half_le_self hzk
      rw [show (1 : ℂ) + -(z : ℂ) * kDirD ξ q = 1 - (z : ℂ) * kDirD ξ q by ring,
        norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs] at hlog
      have hterm1 : ‖kDirD ξ q‖ / (‖1 - (z : ℂ) * kDirD ξ q‖ * denMin₁) ≤
          (2 / denMin₁) * Real.exp (-q ^ 2 / 2) := by
        calc ‖kDirD ξ q‖ / (‖1 - (z : ℂ) * kDirD ξ q‖ * denMin₁)
            ≤ Real.exp (-q ^ 2 / 2) / ((1 / 2) * denMin₁) :=
              div_le_div₀ (Real.exp_nonneg _) (norm_kDirD_le_exp_neg_half_sq ξ q) (by positivity)
                (mul_le_mul_of_nonneg_right h1w_ge hden₁.le)
          _ = (2 / denMin₁) * Real.exp (-q ^ 2 / 2) := by ring
      have hterm2 : ‖Complex.log (1 - (z : ℂ) * kDirD ξ q)‖ / denMin₂ ≤
          ((3 / 2) * M / denMin₂) * Real.exp (-q ^ 2 / 2) := by
        have h1 : ‖Complex.log (1 - (z : ℂ) * kDirD ξ q)‖ ≤
            (3 / 2) * M * Real.exp (-q ^ 2 / 2) :=
          hlog.trans (by
            calc (3 / 2) * (|z| * ‖kDirD ξ q‖)
                ≤ (3 / 2) * (M * Real.exp (-q ^ 2 / 2)) := by
                  gcongr; exact norm_kDirD_le_exp_neg_half_sq ξ q
              _ = (3 / 2) * M * Real.exp (-q ^ 2 / 2) := by ring)
        calc ‖Complex.log (1 - (z : ℂ) * kDirD ξ q)‖ / denMin₂
            ≤ ((3 / 2) * M * Real.exp (-q ^ 2 / 2)) / denMin₂ :=
              div_le_div_of_nonneg_right h1 hden₂.le
          _ = ((3 / 2) * M / denMin₂) * Real.exp (-q ^ 2 / 2) := by ring
      dsimp only [C₂]; linarith

private lemma aestronglyMeasurable_psiMainDerivZDeriv {ξ z₀ : ℝ} (hξ : 0 < ξ) (hz₀ : z₀ ≠ 0) :
    AEStronglyMeasurable (psiMainDerivZDeriv ξ z₀) volume := by
  have hcont : ContinuousOn (psiMainDerivZDeriv ξ z₀) ({0}ᶜ) := by
    intro q hq
    have hq0 : q ≠ 0 := Set.mem_compl_singleton_iff.mp hq
    have h1w : 1 - (z₀ : ℂ) * kDirD ξ q ∈ Complex.slitPlane :=
      one_sub_mul_kDirD_mem_slitPlane hq0 ξ z₀
    have h1w_ne : 1 - (z₀ : ℂ) * kDirD ξ q ≠ 0 := Complex.slitPlane_ne_zero h1w
    have harg_c : Continuous fun s : ℝ ↦ 1 - (z₀ : ℂ) * kDirD ξ s := by
      unfold kDirD; fun_prop
    have hk_c : Continuous fun s : ℝ ↦ kDirD ξ s := by unfold kDirD; fun_prop
    have hlog_c : ContinuousAt (fun s : ℝ ↦ Complex.log (1 - (z₀ : ℂ) * kDirD ξ s)) q :=
      ContinuousAt.comp (g := Complex.log) (f := fun s : ℝ ↦ 1 - (z₀ : ℂ) * kDirD ξ s)
        (Complex.hasDerivAt_log h1w).continuousAt harg_c.continuousAt
    have hd1_ne : (z₀ : ℂ) * (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hz₀)
        (pow_ne_zero 2 (i_mul_sub_half_ne_zeroD hξ.ne' q)))
        (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    have hd2_ne :
        (z₀ : ℂ) ^ 2 * (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hz₀))
        (pow_ne_zero 2 (i_mul_sub_half_ne_zeroD hξ.ne' q)))
        (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    have hd1_c : Continuous fun s : ℝ ↦
        (z₀ : ℂ) * (Complex.I * (s : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi) := by fun_prop
    have hd2_c : Continuous fun s : ℝ ↦
        (z₀ : ℂ) ^ 2 * (Complex.I * (s : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi) := by fun_prop
    have ht1 := (hk_c.continuousAt.neg.div harg_c.continuousAt h1w_ne).div hd1_c.continuousAt hd1_ne
    have ht2 := hlog_c.div hd2_c.continuousAt hd2_ne
    exact (Complex.continuous_re.continuousAt.comp (ht1.sub ht2)).continuousWithinAt
  exact aestronglyMeasurable_of_continuousOn_compl_zeroD hcont

private lemma integrable_psiMainDerivZDeriv {ξ z₀ : ℝ} (hξ : 0 < ξ) (hz₀ : z₀ ≠ 0)
    (hzc : z₀ ≠ zCrit ξ) : Integrable (psiMainDerivZDeriv ξ z₀) := by
  obtain ⟨δ, hδ, _, bound, hbound_int, hbound_ae⟩ :=
    exists_bound_psiMainDerivZDeriv hξ hz₀ hzc
  exact hbound_int.mono' (aestronglyMeasurable_psiMainDerivZDeriv hξ hz₀)
    (hbound_ae.mono fun q hq ↦ hq z₀ (Metric.mem_ball_self hδ))

private lemma hasDerivAt_deriv_psiMainBranch_eq_zDeriv {ξ z₀ : ℝ} (hξ : 0 < ξ) (hz₀ : z₀ ≠ 0)
    (hzc : z₀ ≠ zCrit ξ) :
    HasDerivAt (deriv (psiMainBranch ξ)) (∫ q : ℝ, psiMainDerivZDeriv ξ z₀ q) z₀ := by
  have hfun : deriv (psiMainBranch ξ) = fun z : ℝ ↦ ∫ q : ℝ, psiMainDerivIntegrand ξ z q :=
    funext (deriv_psiMainBranch_of_pos hξ)
  rw [hfun]
  obtain ⟨δ, hδ, hz_ne_on, bound, hbound_int, hbound_ae⟩ :=
    exists_bound_psiMainDerivZDeriv hξ hz₀ hzc
  have hae : ∀ᵐ q : ℝ ∂volume, q ≠ 0 := by rw [ae_iff]; simp
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x q : ℝ ↦ psiMainDerivIntegrand ξ x q)
    (F' := fun x q : ℝ ↦ psiMainDerivZDeriv ξ x q)
    (bound := bound) (s := Metric.ball z₀ δ) (Metric.ball_mem_nhds z₀ hδ)
    (Filter.Eventually.of_forall fun x ↦
      (integrable_psiMainDerivIntegrand hξ x).aestronglyMeasurable)
    (integrable_psiMainDerivIntegrand hξ z₀)
    (aestronglyMeasurable_psiMainDerivZDeriv hξ hz₀)
    hbound_ae hbound_int
    (hae.mono fun q hq x hx ↦ hasDerivAt_psiMainDerivIntegrand_z hξ (hz_ne_on x hx) hq)).2

/-! ### 2. Integration by Parts and Exact `Ψ_ξ''` Formulas -/

private def ibpAntideriv (ξ z q : ℝ) : ℝ :=
  (Complex.I * Complex.log (1 - (z : ℂ) * kDirD ξ q) /
    ((z : ℂ) ^ 2 * (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) * (2 * Real.pi))).re

private lemma hasDerivAt_ibpAntideriv {ξ z q : ℝ} (hξ : 0 < ξ) (hz : z ≠ 0) (hq : q ≠ 0) :
    HasDerivAt (ibpAntideriv ξ z) (psiMainSecondIntegrand ξ z q - psiMainDerivZDeriv ξ z q) q := by
  let w₀ : ℝ → ℂ := fun s ↦ Complex.I * (s : ℂ) - (ξ : ℂ) / 2
  let E : ℝ → ℂ := fun s ↦ Complex.exp (-((s : ℂ) ^ 2 + (ξ : ℂ) ^ 2 / 4))
  let k : ℝ → ℂ := fun s ↦ w₀ s * E s
  have hk_eq : ∀ s, k s = kDirD ξ s := fun s ↦ rfl
  have hw₀_d : HasDerivAt w₀ Complex.I q := by
    simpa [w₀] using ((Complex.ofRealCLM.hasDerivAt).const_mul Complex.I).sub_const ((ξ : ℂ) / 2)
  have hE_d : HasDerivAt E ((-2 * (q : ℂ)) * E q) q := by
    have hp : HasDerivAt (fun s : ℝ ↦ -((s : ℂ) ^ 2 + (ξ : ℂ) ^ 2 / 4)) (-2 * (q : ℂ)) q := by
      have hs := ((Complex.ofRealCLM.hasDerivAt (x := q)).pow 2).add_const ((ξ : ℂ) ^ 2 / 4)
      refine hs.neg.congr_deriv ?_; simp
    exact (hp.cexp).congr_deriv (by dsimp [E]; ring)
  have hk_d : HasDerivAt k ((Complex.I - 2 * (q : ℂ) * w₀ q) * E q) q :=
    (hw₀_d.mul hE_d).congr_deriv (by ring)
  have h1w : 1 - (z : ℂ) * kDirD ξ q ∈ Complex.slitPlane :=
    one_sub_mul_kDirD_mem_slitPlane hq ξ z
  have h1w_ne : 1 - (z : ℂ) * kDirD ξ q ≠ 0 := Complex.slitPlane_ne_zero h1w
  have harg_d : HasDerivAt (fun s : ℝ ↦ 1 - (z : ℂ) * k s)
      (-(z : ℂ) * ((Complex.I - 2 * (q : ℂ) * w₀ q) * E q)) q := by
    simpa using (hk_d.const_mul (z : ℂ)).const_sub 1
  have hlog_d := (Complex.hasDerivAt_log h1w).comp q harg_d
  have hw_ne : w₀ q ≠ 0 := i_mul_sub_half_ne_zeroD hξ.ne' q
  have hden_ne : (z : ℂ) ^ 2 * w₀ q * (2 * Real.pi) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hz)) hw_ne)
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hden_d : HasDerivAt (fun s : ℝ ↦ (z : ℂ) ^ 2 * w₀ s * (2 * Real.pi))
      ((z : ℂ) ^ 2 * Complex.I * (2 * Real.pi)) q := by
    simpa using (hw₀_d.const_mul ((z : ℂ) ^ 2)).mul_const (2 * (Real.pi : ℂ))
  have hquot_d := ((hlog_d.const_mul Complex.I).div hden_d hden_ne)
  have hre_d := Complex.reCLM.hasFDerivAt.comp_hasDerivAt q hquot_d
  refine hre_d.congr_deriv ?_
  rw [Complex.reCLM_apply]
  have hzc : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hk_rw : kDirD ξ q = w₀ q * E q := rfl
  have h1w_ne' : 1 - (z : ℂ) * w₀ q * E q ≠ 0 := by rw [mul_assoc, ← hk_rw]; exact h1w_ne
  have hC_eq :
      (Complex.I * ((1 - (z : ℂ) * kDirD ξ q)⁻¹ *
          (-(z : ℂ) * ((Complex.I - 2 * (q : ℂ) * w₀ q) * E q))) *
          ((z : ℂ) ^ 2 * w₀ q * (2 * Real.pi)) -
        Complex.I * Complex.log (1 - (z : ℂ) * kDirD ξ q) *
          ((z : ℂ) ^ 2 * Complex.I * (2 * Real.pi))) /
        ((z : ℂ) ^ 2 * w₀ q * (2 * Real.pi)) ^ 2 =
      (Complex.I * (q : ℂ) * E q) / (Real.pi * (z : ℂ) * (1 - (z : ℂ) * kDirD ξ q)) -
        ((-kDirD ξ q / (1 - (z : ℂ) * kDirD ξ q)) / ((z : ℂ) * w₀ q ^ 2 * (2 * Real.pi)) -
          Complex.log (1 - (z : ℂ) * kDirD ξ q) / ((z : ℂ) ^ 2 * w₀ q ^ 2 * (2 * Real.pi))) := by
    rw [hk_rw]
    simp only [← mul_assoc]
    generalize Complex.log (1 - (z : ℂ) * w₀ q * E q) = L
    have hw_ne' : w₀ q ≠ 0 := hw_ne
    have h1w_ne'' : 1 - (z : ℂ) * w₀ q * E q ≠ 0 := h1w_ne'
    generalize w₀ q = w at hw_ne' h1w_ne'' ⊢
    generalize E q = e at h1w_ne'' ⊢
    field_simp [hzc, hw_ne', hpi, h1w_ne'']
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hmain_eq : ((Complex.I * (q : ℂ) * E q) /
      (Real.pi * (z : ℂ) * (1 - (z : ℂ) * kDirD ξ q))).re = psiMainSecondIntegrand ξ z q := by
    have hE_real : E q = ((Real.exp (-q ^ 2 - ξ ^ 2 / 4) : ℝ) : ℂ) := by
      dsimp only [E]
      rw [show -((q : ℂ) ^ 2 + (ξ : ℂ) ^ 2 / 4) = ((-q ^ 2 - ξ ^ 2 / 4 : ℝ) : ℂ) by
        push_cast; ring, ← Complex.ofReal_exp]
    have hns_pos : 0 < Complex.normSq (1 - (z : ℂ) * kDirD ξ q) :=
      Complex.normSq_pos.mpr h1w_ne
    have hid : Complex.I * (q : ℂ) * E q / (Real.pi * (z : ℂ) * (1 - (z : ℂ) * kDirD ξ q)) =
        (Complex.I * (q : ℂ) * E q * starRingEnd ℂ (1 - (z : ℂ) * kDirD ξ q)) /
          (((Real.pi * z * Complex.normSq (1 - (z : ℂ) * kDirD ξ q) : ℝ) : ℂ)) := by
      have h1 : Real.pi * (z : ℂ) * (1 - (z : ℂ) * kDirD ξ q) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hzc) h1w_ne
      have h2 : ((Real.pi * z * Complex.normSq (1 - (z : ℂ) * kDirD ξ q) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero Real.pi_ne_zero hz) hns_pos.ne')
      rw [div_eq_div_iff h1 h2]
      have hmul : (1 - (z : ℂ) * kDirD ξ q) * starRingEnd ℂ (1 - (z : ℂ) * kDirD ξ q) =
          ((Complex.normSq (1 - (z : ℂ) * kDirD ξ q) : ℝ) : ℂ) :=
        Complex.mul_conj _
      calc Complex.I * (q : ℂ) * E q *
            ((Real.pi * z * Complex.normSq (1 - (z : ℂ) * kDirD ξ q) : ℝ) : ℂ)
          = Complex.I * (q : ℂ) * E q * (Real.pi * (z : ℂ)) *
              ((Complex.normSq (1 - (z : ℂ) * kDirD ξ q) : ℝ) : ℂ) := by push_cast; ring
        _ = Complex.I * (q : ℂ) * E q * (Real.pi * (z : ℂ)) *
              ((1 - (z : ℂ) * kDirD ξ q) * starRingEnd ℂ (1 - (z : ℂ) * kDirD ξ q)) := by
              rw [hmul]
        _ = Complex.I * (q : ℂ) * E q * starRingEnd ℂ (1 - (z : ℂ) * kDirD ξ q) *
              (Real.pi * (z : ℂ) * (1 - (z : ℂ) * kDirD ξ q)) := by ring
    rw [hid, div_ofReal_reD, psiMainSecondIntegrand_eq_kDirD, hE_real]
    have him : (1 - (z : ℂ) * kDirD ξ q).im = z * q * Real.exp (-q ^ 2 - ξ ^ 2 / 4) * (-1) := by
      simp only [Complex.sub_im, Complex.one_im, zero_sub, mul_kDirD_im]; ring
    have hnum_re : (Complex.I * (q : ℂ) * ((Real.exp (-q ^ 2 - ξ ^ 2 / 4) : ℝ) : ℂ) *
        starRingEnd ℂ (1 - (z : ℂ) * kDirD ξ q)).re =
        -(z * q ^ 2 * (Real.exp (-q ^ 2 - ξ ^ 2 / 4)) ^ 2) := by
      have hmul1 : Complex.I * (q : ℂ) * ((Real.exp (-q ^ 2 - ξ ^ 2 / 4) : ℝ) : ℂ) =
          ((q * Real.exp (-q ^ 2 - ξ ^ 2 / 4) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hmul1, mul_assoc]
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.conj_im, him]
      ring
    have hexp2 : (Real.exp (-q ^ 2 - ξ ^ 2 / 4)) ^ 2 = Real.exp (-2 * (q ^ 2 + ξ ^ 2 / 4)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hnum_re, hexp2]
    field_simp [Real.pi_ne_zero, hz, hns_pos.ne']
  change ((Complex.I * ((1 - (z : ℂ) * kDirD ξ q)⁻¹ *
      (-(z : ℂ) * ((Complex.I - 2 * (q : ℂ) * w₀ q) * E q))) *
      ((z : ℂ) ^ 2 * w₀ q * (2 * Real.pi)) -
    Complex.I * Complex.log (1 - (z : ℂ) * kDirD ξ q) *
      ((z : ℂ) ^ 2 * Complex.I * (2 * Real.pi))) /
    ((z : ℂ) ^ 2 * w₀ q * (2 * Real.pi)) ^ 2).re =
      psiMainSecondIntegrand ξ z q - psiMainDerivZDeriv ξ z q
  rw [hC_eq, Complex.sub_re, hmain_eq]
  rfl

private lemma tendsto_ibpAntideriv_atTop (ξ : ℝ) {z : ℝ} (hz : z ≠ 0) :
    Tendsto (ibpAntideriv ξ z) atTop (𝓝 0) := by
  let C : ℝ := (3 / 2) / (z ^ 2 * (2 * Real.pi))
  refine squeeze_zero_norm' ?_ (by simpa using (tendsto_const_nhds (x := C)).div_atTop tendsto_id)
  let R : ℝ := Real.sqrt (2 * Real.log (2 * |z| + 2)) + 1
  filter_upwards [eventually_ge_atTop (max 1 R)] with q hq
  have hq1 : 1 ≤ q := le_trans (le_max_left _ _) hq
  have hqR : R ≤ q := le_trans (le_max_right _ _) hq
  have hzk : ‖(z : ℂ) * kDirD ξ q‖ ≤ 1 / 2 := by
    have hq_sq : 2 * Real.log (2 * |z| + 2) ≤ q ^ 2 := by
      have hlog_nn : 0 ≤ 2 * Real.log (2 * |z| + 2) :=
        mul_nonneg zero_le_two (Real.log_nonneg (by linarith [abs_nonneg z]))
      have h1 : Real.sqrt (2 * Real.log (2 * |z| + 2)) < q := by dsimp [R] at hqR; linarith
      nlinarith [Real.sq_sqrt hlog_nn, Real.sqrt_nonneg (2 * Real.log (2 * |z| + 2))]
    have hexp : Real.exp (-q ^ 2 / 2) ≤ (2 * |z| + 2)⁻¹ := by
      rw [← Real.exp_log (by positivity : 0 < 2 * |z| + 2), ← Real.exp_neg, Real.exp_le_exp]
      linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |z| * ‖kDirD ξ q‖
        ≤ |z| * Real.exp (-q ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (norm_kDirD_le_exp_neg_half_sq ξ q) (abs_nonneg z)
      _ ≤ |z| * (2 * |z| + 2)⁻¹ := mul_le_mul_of_nonneg_left hexp (abs_nonneg z)
      _ ≤ 1 / 2 := by rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) two_pos]; linarith
  have hlog : ‖Complex.log (1 - (z : ℂ) * kDirD ξ q)‖ ≤ 3 / 2 := by
    rw [show 1 - (z : ℂ) * kDirD ξ q = 1 + -(z : ℂ) * kDirD ξ q by ring]
    refine (Complex.norm_log_one_add_half_le_self (by simpa using hzk)).trans ?_
    rw [neg_mul, norm_neg]; linarith
  have hw_ge : q ≤ ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ := by
    have : q ^ 2 ≤ ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ^ 2 := by
      rw [norm_i_mul_sub_half_sqD]; nlinarith [sq_nonneg ξ]
    nlinarith [norm_nonneg (Complex.I * (q : ℂ) - (ξ : ℂ) / 2)]
  rw [Real.norm_eq_abs, ibpAntideriv]
  refine (Complex.abs_re_le_norm _).trans ?_
  have h2pi : (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  have hden_eq : ‖(z : ℂ) ^ 2 * (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) * (2 * Real.pi)‖ =
      z ^ 2 * ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ * (2 * Real.pi) := by
    rw [h2pi, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  rw [norm_div, norm_mul, Complex.norm_I, one_mul, hden_eq]
  have hden_pos : 0 < z ^ 2 * q * (2 * Real.pi) := by have := sq_pos_iff.mpr hz; positivity
  have hq_nn : 0 ≤ z ^ 2 := sq_nonneg z
  calc ‖Complex.log (1 - (z : ℂ) * kDirD ξ q)‖ /
        (z ^ 2 * ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ * (2 * Real.pi))
      ≤ (3 / 2) / (z ^ 2 * q * (2 * Real.pi)) :=
        div_le_div₀ (by positivity) hlog hden_pos (by gcongr)
    _ = C / q := by dsimp [C]; ring

private lemma one_sub_mul_kDirD_zero (ξ z : ℝ) :
    1 - (z : ℂ) * kDirD ξ 0 = ((1 + z * (ξ / 2) * Real.exp (-ξ ^ 2 / 4) : ℝ) : ℂ) := by
  rw [kDirD_eq_ofReal, i_mul_sub_half_eqD]
  push_cast; ring

private lemma one_add_mul_exp_eq_sub_zCrit {ξ : ℝ} (hξ : ξ ≠ 0) (z : ℝ) :
    1 + z * (ξ / 2) * Real.exp (-ξ ^ 2 / 4) =
      (z - zCrit ξ) * ((ξ / 2) * Real.exp (-ξ ^ 2 / 4)) := by
  rw [zCrit_apply, sub_mul]
  have h1 : -(2 / ξ) * Real.exp (ξ ^ 2 / 4) * ((ξ / 2) * Real.exp (-ξ ^ 2 / 4)) = -1 := by
    rw [show -ξ ^ 2 / 4 = -(ξ ^ 2 / 4) by ring, Real.exp_neg]
    field_simp [hξ, (Real.exp_pos (ξ ^ 2 / 4)).ne']
  linarith

private lemma ibpAntideriv_zero_of_gt_zCrit {ξ z : ℝ} (hξ : 0 < ξ) (hz : z ≠ 0)
    (hzc : zCrit ξ < z) :
    ibpAntideriv ξ z 0 = 0 ∧ ContinuousWithinAt (ibpAntideriv ξ z) (Ici 0) 0 := by
  let r₀ : ℝ := 1 + z * (ξ / 2) * Real.exp (-ξ ^ 2 / 4)
  have hr₀ : 0 < r₀ := by
    dsimp only [r₀]; rw [one_add_mul_exp_eq_sub_zCrit hξ.ne']
    exact mul_pos (sub_pos.mpr hzc) (by positivity)
  have hval : ibpAntideriv ξ z 0 = 0 := by
    unfold ibpAntideriv
    rw [one_sub_mul_kDirD_zero]
    change (Complex.I * Complex.log (r₀ : ℂ) /
      ((z : ℂ) ^ 2 * (Complex.I * ((0 : ℝ) : ℂ) - (ξ : ℂ) / 2) * (2 * Real.pi))).re = 0
    rw [← Complex.ofReal_log hr₀.le]
    have hden : (z : ℂ) ^ 2 * (Complex.I * ((0 : ℝ) : ℂ) - (ξ : ℂ) / 2) * (2 * Real.pi) =
        ((-(z ^ 2 * (ξ / 2) * (2 * Real.pi)) : ℝ) : ℂ) := by push_cast; ring
    rw [hden, div_ofReal_reD, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hcont : ContinuousAt (ibpAntideriv ξ z) 0 := by
    have h1w : 1 - (z : ℂ) * kDirD ξ 0 ∈ Complex.slitPlane := by
      rw [one_sub_mul_kDirD_zero, Complex.mem_slitPlane_iff]
      exact Or.inl hr₀
    have harg_c : Continuous fun s : ℝ ↦ 1 - (z : ℂ) * kDirD ξ s := by unfold kDirD; fun_prop
    have hlog_c : ContinuousAt (fun s : ℝ ↦ Complex.log (1 - (z : ℂ) * kDirD ξ s)) 0 :=
      ContinuousAt.comp (g := Complex.log) (f := fun s : ℝ ↦ 1 - (z : ℂ) * kDirD ξ s)
        (Complex.hasDerivAt_log h1w).continuousAt harg_c.continuousAt
    have hden_c : Continuous fun s : ℝ ↦
        (z : ℂ) ^ 2 * (Complex.I * (s : ℂ) - (ξ : ℂ) / 2) * (2 * Real.pi) := by fun_prop
    have hden_ne :
        (z : ℂ) ^ 2 * (Complex.I * ((0 : ℝ) : ℂ) - (ξ : ℂ) / 2) * (2 * Real.pi) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hz))
        (i_mul_sub_half_ne_zeroD hξ.ne' 0))
        (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    exact Complex.continuous_re.continuousAt.comp
      ((continuousAt_const.mul hlog_c).div hden_c.continuousAt hden_ne)
  exact ⟨hval, hcont.continuousWithinAt⟩

private lemma ibpAntideriv_zero_of_lt_zCrit {ξ z : ℝ} (hξ : 0 < ξ) (hzc : z < zCrit ξ) :
    ibpAntideriv ξ z 0 = 1 / (ξ * z ^ 2) ∧ ContinuousWithinAt (ibpAntideriv ξ z) (Ici 0) 0 := by
  have hz_neg : z < 0 := hzc.trans (zCrit_neg hξ)
  let r₀ : ℝ := 1 + z * (ξ / 2) * Real.exp (-ξ ^ 2 / 4)
  have hr₀ : r₀ < 0 := by
    dsimp only [r₀]; rw [one_add_mul_exp_eq_sub_zCrit hξ.ne']
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hzc) (by positivity)
  let D : ℝ → ℂ := fun q ↦ (z : ℂ) ^ 2 * (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) * (2 * Real.pi)
  let F : ℝ → ℂ := fun q ↦
    (-(Complex.arg (1 - (z : ℂ) * kDirD ξ q) : ℂ) +
      (Real.log ‖1 - (z : ℂ) * kDirD ξ q‖ : ℂ) * Complex.I) / D q
  have hF_eq : ∀ q : ℝ, ibpAntideriv ξ z q = (F q).re := fun q ↦ by
    have hlog_dec : Complex.log (1 - (z : ℂ) * kDirD ξ q) =
        (Real.log ‖1 - (z : ℂ) * kDirD ξ q‖ : ℂ) +
          (Complex.arg (1 - (z : ℂ) * kDirD ξ q) : ℂ) * Complex.I := by
      rw [← Complex.log_re, ← Complex.log_im, Complex.re_add_im]
    have hmul_I : Complex.I * Complex.log (1 - (z : ℂ) * kDirD ξ q) =
        -(Complex.arg (1 - (z : ℂ) * kDirD ξ q) : ℂ) +
          (Real.log ‖1 - (z : ℂ) * kDirD ξ q‖ : ℂ) * Complex.I := by
      rw [hlog_dec]; linear_combination
        (Complex.arg (1 - (z : ℂ) * kDirD ξ q) : ℂ) * Complex.I_sq
    dsimp only [ibpAntideriv, F, D]; rw [hmul_I]
  have harg0 : Complex.arg (1 - (z : ℂ) * kDirD ξ 0) = Real.pi := by
    rw [one_sub_mul_kDirD_zero, Complex.arg_eq_pi_iff]
    exact ⟨hr₀, rfl⟩
  have hD0_eq : D 0 = ((-(z ^ 2 * (ξ / 2) * (2 * Real.pi)) : ℝ) : ℂ) := by
    dsimp only [D]; push_cast; ring
  have hval0 : (F 0).re = 1 / (ξ * z ^ 2) := by
    dsimp only [F]; rw [harg0, hD0_eq, div_ofReal_reD]
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
    field_simp [hξ.ne', hz_neg.ne, Real.pi_ne_zero]
  have hval : ibpAntideriv ξ z 0 = 1 / (ξ * z ^ 2) := (hF_eq 0).trans hval0
  have hcont_Ioi : Tendsto (ibpAntideriv ξ z) (𝓝[>] 0) (𝓝 (1 / (ξ * z ^ 2))) := by
    have hre_t : Tendsto (fun q : ℝ ↦ (1 - (z : ℂ) * kDirD ξ q).re) (𝓝[>] 0) (𝓝 r₀) := by
      have hc : Continuous fun q : ℝ ↦ (1 - (z : ℂ) * kDirD ξ q).re := by
        unfold kDirD; fun_prop
      have h0 : (1 - (z : ℂ) * kDirD ξ 0).re = r₀ := by
        rw [one_sub_mul_kDirD_zero, Complex.ofReal_re]
      exact h0 ▸ (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have hnorm_t : Tendsto (fun q : ℝ ↦ ‖1 - (z : ℂ) * kDirD ξ q‖) (𝓝[>] 0) (𝓝 (-r₀)) := by
      have hc : Continuous fun q : ℝ ↦ ‖1 - (z : ℂ) * kDirD ξ q‖ := by
        unfold kDirD; fun_prop
      have h0 : ‖1 - (z : ℂ) * kDirD ξ 0‖ = -r₀ := by
        rw [one_sub_mul_kDirD_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hr₀]
      exact h0 ▸ (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have harg_t : Tendsto (fun q : ℝ ↦ Complex.arg (1 - (z : ℂ) * kDirD ξ q))
        (𝓝[>] 0) (𝓝 Real.pi) := by
      have hev : (fun q : ℝ ↦ Complex.arg (1 - (z : ℂ) * kDirD ξ q)) =ᶠ[𝓝[>] 0]
          fun q : ℝ ↦ Real.arccos ((1 - (z : ℂ) * kDirD ξ q).re / ‖1 - (z : ℂ) * kDirD ξ q‖) := by
        filter_upwards [self_mem_nhdsWithin] with q hq
        have him : 0 < (1 - (z : ℂ) * kDirD ξ q).im := by
          rw [Complex.sub_im, Complex.one_im, zero_sub, mul_kDirD_im]
          have hq0 : 0 < q := hq
          have hexp : 0 < Real.exp (-q ^ 2 - ξ ^ 2 / 4) := Real.exp_pos _
          have hzq : z * q < 0 := mul_neg_of_neg_of_pos hz_neg hq0
          exact neg_pos.mpr (mul_neg_of_neg_of_pos hzq hexp)
        exact Complex.arg_of_im_pos him
      rw [tendsto_congr' hev]
      have hdiv : Tendsto
          (fun q : ℝ ↦ (1 - (z : ℂ) * kDirD ξ q).re / ‖1 - (z : ℂ) * kDirD ξ q‖)
          (𝓝[>] 0) (𝓝 (-1)) := by
        have hrat := hre_t.div hnorm_t (neg_ne_zero.mpr hr₀.ne)
        rwa [show r₀ / -r₀ = -1 by field_simp [hr₀.ne]] at hrat
      exact Real.arccos_neg_one ▸ (Real.continuous_arccos.continuousAt.tendsto.comp hdiv)
    have hlog_t : Tendsto (fun q : ℝ ↦ Real.log ‖1 - (z : ℂ) * kDirD ξ q‖)
        (𝓝[>] 0) (𝓝 (Real.log (-r₀))) :=
      (Real.continuousAt_log (neg_ne_zero.mpr hr₀.ne)).tendsto.comp hnorm_t
    have hD_t : Tendsto D (𝓝[>] 0) (𝓝 (D 0)) := by
      have hc : Continuous D := by dsimp [D]; fun_prop
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hD0_ne : D 0 ≠ 0 := by
      rw [hD0_eq]
      have hz2 : 0 < z ^ 2 := sq_pos_iff.mpr hz_neg.ne
      exact Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr (by positivity))
    have hnum_t : Tendsto (fun q : ℝ ↦ -(Complex.arg (1 - (z : ℂ) * kDirD ξ q) : ℂ) +
        (Real.log ‖1 - (z : ℂ) * kDirD ξ q‖ : ℂ) * Complex.I)
        (𝓝[>] 0) (𝓝 (-(Real.pi : ℂ) + (Real.log (-r₀) : ℂ) * Complex.I)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp harg_t).neg.add
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp hlog_t).mul_const Complex.I)
    have hF_t : Tendsto F (𝓝[>] 0)
        (𝓝 ((-(Real.pi : ℂ) + (Real.log (-r₀) : ℂ) * Complex.I) / D 0)) :=
      hnum_t.div hD_t hD0_ne
    have hlim_re : ((-(Real.pi : ℂ) + (Real.log (-r₀) : ℂ) * Complex.I) / D 0).re =
        1 / (ξ * z ^ 2) := by
      rw [hD0_eq, div_ofReal_reD]
      simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
      field_simp [hξ.ne', hz_neg.ne, Real.pi_ne_zero]
    rw [show ibpAntideriv ξ z = fun q ↦ (F q).re from funext hF_eq]
    exact hlim_re ▸ (Complex.continuous_re.continuousAt.tendsto.comp hF_t)
  exact ⟨hval, continuousWithinAt_Ioi_iff_Ici.mp
    (show ContinuousWithinAt (ibpAntideriv ξ z) (Ioi 0) 0 by
      rw [ContinuousWithinAt, hval]; exact hcont_Ioi)⟩

private lemma second_deriv_integral_zero_param (ξ : ℝ) :
    ∫ q : ℝ, psiMainSecondIntegrand ξ 0 q =
      -Real.exp (-ξ ^ 2 / 2) / (4 * Real.sqrt (2 * Real.pi)) := by
  have hfun : ∀ q : ℝ, psiMainSecondIntegrand ξ 0 q =
      -(Real.exp (-ξ ^ 2 / 2) / Real.pi) * (q ^ 2 * Real.exp (-2 * q ^ 2)) := fun q ↦ by
    rw [psiMainSecondIntegrand_apply]
    simp only [Complex.ofReal_zero, zero_mul, sub_zero, Complex.normSq_one, mul_one]
    have hexp : Real.exp (-2 * (q ^ 2 + ξ ^ 2 / 4)) =
        Real.exp (-ξ ^ 2 / 2) * Real.exp (-2 * q ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hfun), integral_const_mul]
  have hint_q2 : Integrable (fun q : ℝ ↦ q ^ 2 * Real.exp (-2 * q ^ 2)) := by
    have hdom : Integrable (fun q : ℝ ↦ Real.exp (-q ^ 2)) :=
      (integrable_exp_neg_mul_sq one_pos).congr (Filter.Eventually.of_forall fun q ↦ by simp)
    refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (Filter.Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hq2 : q ^ 2 ≤ Real.exp (q ^ 2) := by linarith [Real.add_one_le_exp (q ^ 2)]
    calc q ^ 2 * Real.exp (-2 * q ^ 2)
        ≤ Real.exp (q ^ 2) * Real.exp (-2 * q ^ 2) := mul_le_mul_of_nonneg_right hq2
          (Real.exp_nonneg _)
      _ = Real.exp (-q ^ 2) := by rw [← Real.exp_add]; congr 1; ring
  have hint_g : Integrable (fun q : ℝ ↦ Real.exp (-2 * q ^ 2) / 4) :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)).congr
      (Filter.Eventually.of_forall fun q ↦ by ring_nf)).div_const 4
  let F : ℝ → ℝ := fun q ↦ -q * Real.exp (-2 * q ^ 2) / 4
  have hF_deriv : ∀ q : ℝ,
      HasDerivAt F (q ^ 2 * Real.exp (-2 * q ^ 2) - Real.exp (-2 * q ^ 2) / 4) q := by
    intro q
    have h1 : HasDerivAt (fun x : ℝ ↦ -x) (-1) q := (hasDerivAt_id q).neg
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-2 * x ^ 2))
        ((-4 * q) * Real.exp (-2 * q ^ 2)) q := by
      have hp : HasDerivAt (fun x : ℝ ↦ -2 * x ^ 2) (-4 * q) q := by
        simpa using ((hasDerivAt_pow 2 q).const_mul (-2 : ℝ)).congr_deriv (by ring)
      exact (hp.exp).congr_deriv (by ring)
    exact ((h1.mul h2).div_const 4).congr_deriv (by ring)
  have hF_top : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa using (tendsto_const_nhds (x := (8 : ℝ)⁻¹)).div_atTop tendsto_id)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with q hq
    have hq_pos : 0 < q := by linarith
    have hexp_le : Real.exp (-2 * q ^ 2) ≤ (2 * q ^ 2)⁻¹ := by
      rw [show (-2 * q ^ 2 : ℝ) = -(2 * q ^ 2) by ring, Real.exp_neg]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (2 * q ^ 2)])
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_neg, abs_of_pos hq_pos,
      abs_of_pos (Real.exp_pos _), abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    calc q * Real.exp (-2 * q ^ 2) / 4
        ≤ q * (2 * q ^ 2)⁻¹ / 4 := by gcongr
      _ = (8 : ℝ)⁻¹ / q := by field_simp [hq_pos.ne']; ring
  have hF_int := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
    (a := (0 : ℝ)) (f := F) (hF_deriv 0).continuousAt.continuousWithinAt
    (fun q _ ↦ hF_deriv q) (hint_q2.sub hint_g).integrableOn hF_top
  simp only [F, neg_zero, zero_mul, zero_div, sub_zero] at hF_int
  have h_even_diff : ∫ q : ℝ, (q ^ 2 * Real.exp (-2 * q ^ 2) - Real.exp (-2 * q ^ 2) / 4) = 0 := by
    have hint_diff :
        Integrable (fun q : ℝ ↦ q ^ 2 * Real.exp (-2 * q ^ 2) - Real.exp (-2 * q ^ 2) / 4) :=
      hint_q2.sub hint_g
    rw [integral_even_eq_two_mul_IoiD hint_diff fun q ↦ by simp only [neg_sq], hF_int, mul_zero]
  rw [integral_sub hint_q2 hint_g, sub_eq_zero] at h_even_diff
  have hgauss : ∫ q : ℝ, Real.exp (-2 * q ^ 2) = Real.sqrt (Real.pi / 2) := by
    simpa using integral_gaussian (2 : ℝ)
  have hval_q2 : ∫ q : ℝ, q ^ 2 * Real.exp (-2 * q ^ 2) = Real.sqrt (Real.pi / 2) / 4 := by
    rw [h_even_diff, integral_div, hgauss]
  rw [hval_q2]
  have hsq_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hdiv : Real.sqrt (Real.pi / 2) / Real.pi = 1 / Real.sqrt (2 * Real.pi) := by
    rw [div_eq_div_iff Real.pi_ne_zero hsq_pos.ne', one_mul,
      Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    calc (Real.sqrt Real.pi / Real.sqrt 2) * (Real.sqrt 2 * Real.sqrt Real.pi)
        = (Real.sqrt Real.pi * Real.sqrt Real.pi) * (Real.sqrt 2 / Real.sqrt 2) := by ring
      _ = Real.pi * 1 := by
          rw [Real.mul_self_sqrt Real.pi_pos.le, div_self (Real.sqrt_pos.mpr two_pos).ne']
      _ = Real.pi := mul_one _
  calc -(Real.exp (-ξ ^ 2 / 2) / Real.pi) * (Real.sqrt (Real.pi / 2) / 4)
      = -Real.exp (-ξ ^ 2 / 2) / 4 * (Real.sqrt (Real.pi / 2) / Real.pi) := by ring
    _ = -Real.exp (-ξ ^ 2 / 2) / 4 * (1 / Real.sqrt (2 * Real.pi)) := by rw [hdiv]
    _ = -Real.exp (-ξ ^ 2 / 2) / (4 * Real.sqrt (2 * Real.pi)) := by ring

/-- Exact second-derivative identity on `z > zCrit ξ`:
`HasDerivAt (deriv (psiMainBranch ξ)) (∫ q : ℝ, psiMainSecondIntegrand ξ z q) z`. -/
theorem hasDerivAt_deriv_psiMainBranch_of_gt_zCrit {ξ z : ℝ} (hξ : 0 < ξ) (hz : zCrit ξ < z) :
    HasDerivAt (deriv (psiMainBranch ξ)) (∫ q : ℝ, psiMainSecondIntegrand ξ z q) z := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [second_deriv_integral_zero_param ξ]
    exact hasDerivAt_deriv_psiMainBranch_zero hξ.le
  · have hderiv_zd := hasDerivAt_deriv_psiMainBranch_eq_zDeriv hξ hz0 hz.ne'
    have hf2 := integrable_psiMainSecondIntegrand ξ z
    have hfz := integrable_psiMainDerivZDeriv hξ hz0 hz.ne'
    obtain ⟨h0val, h0cont⟩ := ibpAntideriv_zero_of_gt_zCrit hξ hz0 hz
    have hIoi := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto h0cont
      (fun q hq ↦ hasDerivAt_ibpAntideriv hξ hz0 (ne_of_gt hq))
      (hf2.sub hfz).integrableOn (tendsto_ibpAntideriv_atTop ξ hz0)
    rw [h0val, sub_zero] at hIoi
    have hdiff_zero : ∫ q : ℝ, (psiMainSecondIntegrand ξ z q - psiMainDerivZDeriv ξ z q) = 0 := by
      rw [integral_even_eq_two_mul_IoiD
        (f := fun q ↦ psiMainSecondIntegrand ξ z q - psiMainDerivZDeriv ξ z q)
        (hf2.sub hfz) fun q ↦ by rw [psiMainSecondIntegrand_neg_q, psiMainDerivZDeriv_neg_q],
        hIoi, mul_zero]
    rw [integral_sub hf2 hfz, sub_eq_zero] at hdiff_zero
    exact hdiff_zero ▸ hderiv_zd

/-- Evaluation of `deriv (deriv (psiMainBranch ξ)) z` for `z > zCrit ξ`. -/
theorem deriv_deriv_psiMainBranch_of_gt_zCrit {ξ z : ℝ} (hξ : 0 < ξ) (hz : zCrit ξ < z) :
    deriv (deriv (psiMainBranch ξ)) z = ∫ q : ℝ, psiMainSecondIntegrand ξ z q :=
  (hasDerivAt_deriv_psiMainBranch_of_gt_zCrit hξ hz).deriv

/-- Exact second-derivative identity on `z < zCrit ξ` (incorporating the `q → 0⁺` Sokhotski
residue `2 / (ξ * z²)`):
`HasDerivAt (deriv (psiMainBranch ξ)) (2 / (ξ * z ^ 2) + ∫ q, psiMainSecondIntegrand ξ z q) z`. -/
theorem hasDerivAt_deriv_psiMainBranch_of_lt_zCrit {ξ z : ℝ} (hξ : 0 < ξ) (hz : z < zCrit ξ) :
    HasDerivAt (deriv (psiMainBranch ξ))
      (2 / (ξ * z ^ 2) + ∫ q : ℝ, psiMainSecondIntegrand ξ z q) z := by
  have hz0 : z ≠ 0 := (hz.trans (zCrit_neg hξ)).ne
  have hderiv_zd := hasDerivAt_deriv_psiMainBranch_eq_zDeriv hξ hz0 hz.ne
  have hf2 := integrable_psiMainSecondIntegrand ξ z
  have hfz := integrable_psiMainDerivZDeriv hξ hz0 hz.ne
  obtain ⟨h0val, h0cont⟩ := ibpAntideriv_zero_of_lt_zCrit hξ hz
  have hIoi := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto h0cont
    (fun q hq ↦ hasDerivAt_ibpAntideriv hξ hz0 (ne_of_gt hq))
    (hf2.sub hfz).integrableOn (tendsto_ibpAntideriv_atTop ξ hz0)
  rw [h0val, zero_sub] at hIoi
  have hdiff : ∫ q : ℝ, (psiMainSecondIntegrand ξ z q - psiMainDerivZDeriv ξ z q) =
      -(2 / (ξ * z ^ 2)) := by
    rw [integral_even_eq_two_mul_IoiD
      (f := fun q ↦ psiMainSecondIntegrand ξ z q - psiMainDerivZDeriv ξ z q)
      (hf2.sub hfz) fun q ↦ by rw [psiMainSecondIntegrand_neg_q, psiMainDerivZDeriv_neg_q],
      hIoi]
    ring
  rw [integral_sub hf2 hfz] at hdiff
  have heq : ∫ q : ℝ, psiMainDerivZDeriv ξ z q =
      2 / (ξ * z ^ 2) + ∫ q : ℝ, psiMainSecondIntegrand ξ z q := by linarith
  exact heq ▸ hderiv_zd

/-- Evaluation of `deriv (deriv (psiMainBranch ξ)) z` for `z < zCrit ξ`. -/
theorem deriv_deriv_psiMainBranch_of_lt_zCrit {ξ z : ℝ} (hξ : 0 < ξ) (hz : z < zCrit ξ) :
    deriv (deriv (psiMainBranch ξ)) z =
      2 / (ξ * z ^ 2) + ∫ q : ℝ, psiMainSecondIntegrand ξ z q :=
  (hasDerivAt_deriv_psiMainBranch_of_lt_zCrit hξ hz).deriv

/-! ### 3. Strict Concavity and Unconditional Positivity on `[z_c, +∞)` -/

/-- Strict negativity of `Ψ_ξ''(z)` on `(zCrit ξ, +∞)` for every `ξ > 0`. -/
theorem second_deriv_psiMainBranch_neg_of_gt_zCrit {ξ z : ℝ} (hξ : 0 < ξ) (hz : zCrit ξ < z) :
    deriv (deriv (psiMainBranch ξ)) z < 0 := by
  rw [deriv_deriv_psiMainBranch_of_gt_zCrit hξ hz]
  exact integral_psiMainSecondIntegrand_neg ξ z

/-- Strict antitone monotonicity of `Ψ_ξ'` on `[zCrit ξ, +∞)` for every `ξ > 0`. -/
theorem strictAntiOn_deriv_psiMainBranch_of_Ici_zCrit {ξ : ℝ} (hξ : 0 < ξ) :
    StrictAntiOn (deriv (psiMainBranch ξ)) (Ici (zCrit ξ)) :=
  strictAntiOn_of_deriv_neg (convex_Ici (zCrit ξ))
    (continuous_deriv_psiMainBranch_of_pos hξ).continuousOn
    fun z hz ↦ second_deriv_psiMainBranch_neg_of_gt_zCrit hξ (by simpa [interior_Ici] using hz)

/-- Strict concavity of `Ψ_ξ^0` on `[zCrit ξ, +∞)` for every `ξ > 0`. -/
theorem strictConcaveOn_psiMainBranch_of_Ici_zCrit {ξ : ℝ} (hξ : 0 < ξ) :
    StrictConcaveOn ℝ (Ici (zCrit ξ)) (psiMainBranch ξ) :=
  ((strictAntiOn_deriv_psiMainBranch_of_Ici_zCrit hξ).mono
    interior_subset).strictConcaveOn_of_deriv (convex_Ici (zCrit ξ))
    fun z _ ↦ (hasDerivAt_psiMainBranch_of_pos hξ z).continuousAt.continuousWithinAt

/-- Unconditional strict positivity `0 < Ψ_ξ'(z)` on `[zCrit ξ, +∞)` for every `ξ > 0`. -/
theorem deriv_psiMainBranch_pos_of_ge_zCrit {ξ z : ℝ} (hξ : 0 < ξ) (hz : zCrit ξ ≤ z) :
    0 < deriv (psiMainBranch ξ) z := by
  have hanti := strictAntiOn_deriv_psiMainBranch_of_Ici_zCrit hξ
  have hw_gt : z < z + 1 := by linarith
  have hw_lt : deriv (psiMainBranch ξ) (z + 1) < deriv (psiMainBranch ξ) z :=
    hanti hz (hz.trans hw_gt.le) hw_gt
  have hw_nn : 0 ≤ deriv (psiMainBranch ξ) (z + 1) := by
    refine le_of_tendsto (tendsto_deriv_psiMainBranch_atTop hξ) ?_
    filter_upwards [eventually_gt_atTop (z + 1)] with y hy
    exact (hanti (hz.trans hw_gt.le) (hz.trans (hw_gt.trans hy).le) hy).le
  linarith

end Papers.arxiv_2307_15041
end
