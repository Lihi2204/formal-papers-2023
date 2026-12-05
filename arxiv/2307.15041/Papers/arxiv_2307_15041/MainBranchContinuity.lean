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

public import Papers.arxiv_2307_15041.MainBranchConvexity

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuum Main Branch Continuity and Second-Integrand Integrability

This module extends `Papers.«arxiv-2307.15041».MainBranchConvexity` to establish integrability
of the second-derivative kernel `psiMainSecondIntegrand` and global continuity of `Ψ_ξ'` across
all `z ∈ ℝ` (including `z = 0` and `z = z_c(ξ)`) for `arXiv:2307.15041v1` under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2307.15041».integrable_psiMainSecondIntegrand`: integrability of the
  second-derivative kernel `psiMainSecondIntegrand ξ z` on `ℝ` for every `ξ > 0` and `z : ℝ`.
* `Papers.«arxiv-2307.15041».continuous_deriv_psiMainBranch_of_pos`: global continuity of
  `deriv (psiMainBranch ξ)` on `ℝ` for every `ξ > 0`.

## Source correspondence

* Appendix A.1–A.3 (`\label{app:analytical}`, Tables III–V): continuity of `Ψ_ξ'` across `z_c`
  and integrability of the second-derivative kernel.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Pointwise

namespace Papers.arxiv_2307_15041

/-! ### 1. Kernel Integrability and Global Continuity of `Ψ_ξ'` on `ℝ` -/

private def kDirS (ξ q : ℝ) : ℂ :=
  (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) * Complex.exp (-((q : ℂ) ^ 2 + (ξ : ℂ) ^ 2 / 4))

private lemma kDirS_eq_ofReal (ξ q : ℝ) :
    kDirS ξ q =
      (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) * ((Real.exp (-q ^ 2 - ξ ^ 2 / 4) : ℝ) : ℂ) := by
  unfold kDirS
  rw [show -((q : ℂ) ^ 2 + (ξ : ℂ) ^ 2 / 4) = ((-q ^ 2 - ξ ^ 2 / 4 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp]

private lemma i_mul_sub_half_eqS (ξ q : ℝ) :
    Complex.I * (q : ℂ) - (ξ : ℂ) / 2 = ((-ξ / 2 : ℝ) : ℂ) + (q : ℂ) * Complex.I := by
  push_cast; ring

private lemma norm_i_mul_sub_half_sqS (ξ q : ℝ) :
    ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ^ 2 = q ^ 2 + ξ ^ 2 / 4 := by
  rw [i_mul_sub_half_eqS, Complex.sq_norm, Complex.normSq_add_mul_I]; ring

private lemma i_mul_sub_half_ne_zeroS {ξ : ℝ} (hξ : ξ ≠ 0) (q : ℝ) :
    Complex.I * (q : ℂ) - (ξ : ℂ) / 2 ≠ 0 := by
  intro h
  have hnorm : ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ^ 2 = 0 := by rw [h, norm_zero]; norm_num
  rw [norm_i_mul_sub_half_sqS] at hnorm
  have : 0 < q ^ 2 + ξ ^ 2 / 4 := by positivity
  linarith

private lemma norm_kDirS (ξ q : ℝ) :
    ‖kDirS ξ q‖ = ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ * Real.exp (-q ^ 2 - ξ ^ 2 / 4) := by
  rw [kDirS_eq_ofReal, norm_mul, Complex.norm_of_nonneg (Real.exp_nonneg _)]

private lemma norm_kDirS_le_exp_neg_half_sq (ξ q : ℝ) :
    ‖kDirS ξ q‖ ≤ Real.exp (-q ^ 2 / 2) := by
  have hsq : ‖kDirS ξ q‖ ^ 2 ≤ (Real.exp (-q ^ 2 / 2)) ^ 2 := by
    rw [norm_kDirS, mul_pow, norm_i_mul_sub_half_sqS, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    have h1 : (q ^ 2 + ξ ^ 2 / 4) * Real.exp (2 * (-q ^ 2 - ξ ^ 2 / 4)) ≤
        Real.exp (q ^ 2 + ξ ^ 2 / 4) * Real.exp (2 * (-q ^ 2 - ξ ^ 2 / 4)) := by
      gcongr; linarith [Real.add_one_le_exp (q ^ 2 + ξ ^ 2 / 4)]
    refine h1.trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have : 0 ≤ ξ ^ 2 / 4 := by positivity
    linarith
  nlinarith [norm_nonneg (kDirS ξ q), Real.exp_pos (-q ^ 2 / 2)]

private lemma norm_kDirS_le_one (ξ q : ℝ) : ‖kDirS ξ q‖ ≤ 1 := by
  refine (norm_kDirS_le_exp_neg_half_sq ξ q).trans ?_
  rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg q]

private lemma mul_kDirS_re (ξ z q : ℝ) :
    ((z : ℂ) * kDirS ξ q).re = -z * (ξ / 2) * Real.exp (-q ^ 2 - ξ ^ 2 / 4) := by
  rw [kDirS_eq_ofReal, i_mul_sub_half_eqS, ← mul_assoc]
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma mul_kDirS_im (ξ z q : ℝ) :
    ((z : ℂ) * kDirS ξ q).im = z * q * Real.exp (-q ^ 2 - ξ ^ 2 / 4) := by
  rw [kDirS_eq_ofReal, i_mul_sub_half_eqS, ← mul_assoc]
  simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma one_sub_mul_kDirS_mem_slitPlane {q : ℝ} (hq : q ≠ 0) (ξ z : ℝ) :
    1 - (z : ℂ) * kDirS ξ q ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases hz : z = 0
  · left; simp [hz]
  · right
    simp only [Complex.sub_im, Complex.one_im, zero_sub, mul_kDirS_im]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hz hq) (Real.exp_pos _).ne')

private lemma div_ofReal_reS (c : ℂ) (r : ℝ) : (c / (r : ℂ)).re = c.re / r := by
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, div_eq_mul_inv]

private lemma aestronglyMeasurable_of_continuousOn_compl_zeroS {f : ℝ → ℝ}
    (hcont : ContinuousOn f ({0}ᶜ)) : AEStronglyMeasurable f volume := by
  have hvol : volume.restrict ({0}ᶜ : Set ℝ) = volume :=
    Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; simp)
  rw [← hvol]
  exact hcont.aestronglyMeasurable isOpen_compl_singleton.measurableSet

private lemma psiMainSecondIntegrand_eq_kDirS (ξ z q : ℝ) :
    psiMainSecondIntegrand ξ z q =
      -(q ^ 2 * Real.exp (-2 * (q ^ 2 + ξ ^ 2 / 4))) /
        (Real.pi * Complex.normSq (1 - (z : ℂ) * kDirS ξ q)) := by
  rw [psiMainSecondIntegrand_apply, kDirS]

private lemma continuousOn_psiMainSecondIntegrand_compl_zero (ξ z : ℝ) :
    ContinuousOn (psiMainSecondIntegrand ξ z) ({0}ᶜ) := by
  intro q hq
  have hq0 : q ≠ 0 := Set.mem_compl_singleton_iff.mp hq
  have hfun : psiMainSecondIntegrand ξ z = fun s : ℝ ↦
      -(s ^ 2 * Real.exp (-2 * (s ^ 2 + ξ ^ 2 / 4))) /
        (Real.pi * Complex.normSq (1 - (z : ℂ) * kDirS ξ s)) :=
    funext (psiMainSecondIntegrand_eq_kDirS ξ z)
  rw [hfun]
  have hne : 1 - (z : ℂ) * kDirS ξ q ≠ 0 :=
    Complex.slitPlane_ne_zero (one_sub_mul_kDirS_mem_slitPlane hq0 ξ z)
  have hden_pos : 0 < Real.pi * Complex.normSq (1 - (z : ℂ) * kDirS ξ q) :=
    mul_pos Real.pi_pos (Complex.normSq_pos.mpr hne)
  have hnum_c : Continuous fun s : ℝ ↦ -(s ^ 2 * Real.exp (-2 * (s ^ 2 + ξ ^ 2 / 4))) := by
    fun_prop
  have hk_c : Continuous fun s : ℝ ↦ 1 - (z : ℂ) * kDirS ξ s := by
    unfold kDirS; fun_prop
  have hden_c : Continuous fun s : ℝ ↦ Real.pi * Complex.normSq (1 - (z : ℂ) * kDirS ξ s) :=
    continuous_const.mul (Complex.continuous_normSq.comp hk_c)
  exact (hnum_c.continuousAt.div hden_c.continuousAt hden_pos.ne').continuousWithinAt

/-- Uniform integrable domination for `psiMainSecondIntegrand ξ z` on bounded balls. -/
private lemma exists_bound_psiMainSecondIntegrand (ξ z₀ : ℝ) :
    ∃ δ > 0, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ q : ℝ ∂volume, ∀ z ∈ Metric.ball z₀ δ,
        ‖psiMainSecondIntegrand ξ z q‖ ≤ bound q := by
  by_cases hz₀ : z₀ = 0
  · subst hz₀
    refine ⟨1 / 2, by norm_num, fun q ↦ (4 / Real.pi) * Real.exp (-q ^ 2), ?_, ?_⟩
    · exact ((integrable_exp_neg_mul_sq one_pos).congr
        (Filter.Eventually.of_forall fun q ↦ by ring_nf)).const_mul _
    · refine Filter.Eventually.of_forall fun q z hz ↦ ?_
      have hzk : ‖(z : ℂ) * kDirS ξ q‖ ≤ 1 / 2 := by
        have h1 : |z| < 1 / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hz
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        nlinarith [norm_kDirS_le_one ξ q, norm_nonneg (kDirS ξ q)]
      have hns : (1 / 4 : ℝ) ≤ Complex.normSq (1 - (z : ℂ) * kDirS ξ q) := by
        have hn : (1 / 2 : ℝ) ≤ ‖1 - (z : ℂ) * kDirS ξ q‖ := by
          have := norm_sub_norm_le (1 : ℂ) ((z : ℂ) * kDirS ξ q)
          rw [norm_one] at this; linarith
        rw [← Complex.sq_norm]
        nlinarith
      rw [Real.norm_eq_abs, psiMainSecondIntegrand_eq_kDirS, abs_div, abs_neg,
        abs_of_nonneg (by positivity : 0 ≤ q ^ 2 * Real.exp (-2 * (q ^ 2 + ξ ^ 2 / 4))),
        abs_of_nonneg (mul_nonneg Real.pi_pos.le (Complex.normSq_nonneg _))]
      have hq2e : q ^ 2 * Real.exp (-2 * (q ^ 2 + ξ ^ 2 / 4)) ≤ Real.exp (-q ^ 2) := by
        have hq2 : q ^ 2 ≤ Real.exp (q ^ 2) := by linarith [Real.add_one_le_exp (q ^ 2)]
        have hexp : Real.exp (-2 * (q ^ 2 + ξ ^ 2 / 4)) ≤ Real.exp (-2 * q ^ 2) :=
          Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ξ])
        calc q ^ 2 * Real.exp (-2 * (q ^ 2 + ξ ^ 2 / 4))
            ≤ Real.exp (q ^ 2) * Real.exp (-2 * q ^ 2) :=
              mul_le_mul hq2 hexp (Real.exp_nonneg _) (Real.exp_nonneg _)
          _ = Real.exp (-q ^ 2) := by rw [← Real.exp_add]; congr 1; ring
      calc q ^ 2 * Real.exp (-2 * (q ^ 2 + ξ ^ 2 / 4)) /
            (Real.pi * Complex.normSq (1 - (z : ℂ) * kDirS ξ q))
          ≤ Real.exp (-q ^ 2) / (Real.pi * (1 / 4)) :=
            div_le_div₀ (Real.exp_nonneg _) hq2e (by positivity)
              (mul_le_mul_of_nonneg_left hns Real.pi_pos.le)
        _ = (4 / Real.pi) * Real.exp (-q ^ 2) := by ring
  · let δ : ℝ := |z₀| / 2
    have hδ : 0 < δ := half_pos (abs_pos.mpr hz₀)
    let M : ℝ := |z₀| + δ + 1
    have hM_pos : 0 < M := by positivity
    let Q : ℝ := max 1 (Real.sqrt (2 * Real.log (2 * M + 2)))
    have hQ_nn : 0 ≤ Q := le_trans zero_le_one (le_max_left _ _)
    have hQ_exp : M * Real.exp (-Q ^ 2 / 2) ≤ 1 / 2 := by
      have hsq : Real.sqrt (2 * Real.log (2 * M + 2)) ≤ Q := le_max_right _ _
      have h2 : 2 * Real.log (2 * M + 2) ≤ Q ^ 2 := by
        have hlog_nn : 0 ≤ 2 * Real.log (2 * M + 2) :=
          mul_nonneg zero_le_two (Real.log_nonneg (by linarith))
        calc 2 * Real.log (2 * M + 2) = (Real.sqrt (2 * Real.log (2 * M + 2))) ^ 2 :=
              (Real.sq_sqrt hlog_nn).symm
          _ ≤ Q ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (2 * Real.log (2 * M + 2))]) hsq
      have h3 : Real.exp (-Q ^ 2 / 2) ≤ (2 * M + 2)⁻¹ := by
        rw [← Real.exp_log (by linarith : 0 < 2 * M + 2), ← Real.exp_neg, Real.exp_le_exp]
        linarith
      calc M * Real.exp (-Q ^ 2 / 2)
          ≤ M * (2 * M + 2)⁻¹ := mul_le_mul_of_nonneg_left h3 hM_pos.le
        _ ≤ 1 / 2 := by rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) two_pos]; linarith
    let C₁ : ℝ := 1 / (Real.pi * (|z₀| / 2) ^ 2)
    let C₂ : ℝ := 4 / Real.pi
    let bound : ℝ → ℝ := fun q ↦
      Set.indicator (Set.Icc (-Q) Q) (fun _ ↦ C₁) q + C₂ * Real.exp (-q ^ 2)
    refine ⟨δ, hδ, bound, ?_, ?_⟩
    · refine ((integrable_indicator_iff measurableSet_Icc).mpr
        continuousOn_const.integrableOn_Icc).add ?_
      exact ((integrable_exp_neg_mul_sq one_pos).congr
        (Filter.Eventually.of_forall fun q ↦ by ring_nf)).const_mul C₂
    · have hae : ∀ᵐ q : ℝ ∂volume, q ≠ 0 := by rw [ae_iff]; simp
      refine hae.mono fun q hq0 z hz ↦ ?_
      have hz_dist : |z - z₀| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hz
      have hz_lo : |z₀| / 2 ≤ |z| := by
        have := abs_sub_abs_le_abs_sub z₀ z; rw [abs_sub_comm z₀ z] at this
        dsimp only [δ] at hz_dist; linarith
      have hz_hi : |z| ≤ M := by
        have := abs_sub_abs_le_abs_sub z z₀; dsimp only [M]; linarith
      rw [Real.norm_eq_abs, psiMainSecondIntegrand_eq_kDirS, abs_div, abs_neg,
        abs_of_nonneg (by positivity : 0 ≤ q ^ 2 * Real.exp (-2 * (q ^ 2 + ξ ^ 2 / 4))),
        abs_of_nonneg (mul_nonneg Real.pi_pos.le (Complex.normSq_nonneg _))]
      dsimp only [bound]
      by_cases hq_mem : q ∈ Set.Icc (-Q) Q
      · rw [Set.indicator_of_mem hq_mem]
        have hns_ge : z ^ 2 * q ^ 2 * Real.exp (-2 * (q ^ 2 + ξ ^ 2 / 4)) ≤
            Complex.normSq (1 - (z : ℂ) * kDirS ξ q) := by
          have him : ((1 - (z : ℂ) * kDirS ξ q).im) ^ 2 ≤
              Complex.normSq (1 - (z : ℂ) * kDirS ξ q) := by
            rw [Complex.normSq_apply]; nlinarith [sq_nonneg (1 - (z : ℂ) * kDirS ξ q).re]
          refine le_trans ?_ him
          simp only [Complex.sub_im, Complex.one_im, zero_sub, neg_sq, mul_kDirS_im]
          have hexp :
              (Real.exp (-q ^ 2 - ξ ^ 2 / 4)) ^ 2 = Real.exp (-2 * (q ^ 2 + ξ ^ 2 / 4)) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
          rw [mul_pow, mul_pow, hexp]
        have hz_pos_lo : (|z₀| / 2) ^ 2 ≤ z ^ 2 := by
          rw [← sq_abs z]; exact sq_le_sq' (by linarith [abs_nonneg z₀, abs_nonneg z]) hz_lo
        have hnum_pos : 0 < q ^ 2 * Real.exp (-2 * (q ^ 2 + ξ ^ 2 / 4)) := by positivity
        have hz2_pos : 0 < z ^ 2 := by
          have : 0 < |z₀| := abs_pos.mpr hz₀
          exact lt_of_lt_of_le (by positivity : (0 : ℝ) < (|z₀| / 2) ^ 2) hz_pos_lo
        have hden_lo : 0 < Real.pi * (z ^ 2 * q ^ 2 * Real.exp (-2 * (q ^ 2 + ξ ^ 2 / 4))) := by
          positivity
        calc q ^ 2 * Real.exp (-2 * (q ^ 2 + ξ ^ 2 / 4)) /
              (Real.pi * Complex.normSq (1 - (z : ℂ) * kDirS ξ q))
            ≤ q ^ 2 * Real.exp (-2 * (q ^ 2 + ξ ^ 2 / 4)) /
                (Real.pi * (z ^ 2 * q ^ 2 * Real.exp (-2 * (q ^ 2 + ξ ^ 2 / 4)))) :=
              div_le_div_of_nonneg_left hnum_pos.le hden_lo
                (mul_le_mul_of_nonneg_left hns_ge Real.pi_pos.le)
          _ = 1 / (Real.pi * z ^ 2) := by
              field_simp [hq0, Real.pi_ne_zero, (Real.exp_pos _).ne', hz2_pos.ne']
          _ ≤ C₁ := div_le_div_of_nonneg_left zero_le_one (by positivity)
                (mul_le_mul_of_nonneg_left hz_pos_lo Real.pi_pos.le)
          _ ≤ C₁ + C₂ * Real.exp (-q ^ 2) := by
              linarith [show 0 ≤ C₂ * Real.exp (-q ^ 2) by positivity]
      · rw [Set.indicator_of_notMem hq_mem, zero_add]
        have hq_gt : Q < |q| := by by_contra hle; exact hq_mem (abs_le.mp (not_lt.mp hle))
        have hzk : ‖(z : ℂ) * kDirS ξ q‖ ≤ 1 / 2 := by
          have hexp : Real.exp (-q ^ 2 / 2) ≤ Real.exp (-Q ^ 2 / 2) := by
            rw [Real.exp_le_exp]
            have : Q ^ 2 ≤ q ^ 2 := by rw [← sq_abs q]; exact sq_le_sq' (by linarith) hq_gt.le
            linarith
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          calc |z| * ‖kDirS ξ q‖
              ≤ M * Real.exp (-q ^ 2 / 2) :=
                mul_le_mul hz_hi (norm_kDirS_le_exp_neg_half_sq ξ q) (norm_nonneg _) hM_pos.le
            _ ≤ M * Real.exp (-Q ^ 2 / 2) := mul_le_mul_of_nonneg_left hexp hM_pos.le
            _ ≤ 1 / 2 := hQ_exp
        have hns : (1 / 4 : ℝ) ≤ Complex.normSq (1 - (z : ℂ) * kDirS ξ q) := by
          have hn : (1 / 2 : ℝ) ≤ ‖1 - (z : ℂ) * kDirS ξ q‖ := by
            have := norm_sub_norm_le (1 : ℂ) ((z : ℂ) * kDirS ξ q)
            rw [norm_one] at this; linarith
          rw [← Complex.sq_norm]; nlinarith
        have hq2e : q ^ 2 * Real.exp (-2 * (q ^ 2 + ξ ^ 2 / 4)) ≤ Real.exp (-q ^ 2) := by
          have hq2 : q ^ 2 ≤ Real.exp (q ^ 2) := by linarith [Real.add_one_le_exp (q ^ 2)]
          have hexp : Real.exp (-2 * (q ^ 2 + ξ ^ 2 / 4)) ≤ Real.exp (-2 * q ^ 2) :=
            Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ξ])
          calc q ^ 2 * Real.exp (-2 * (q ^ 2 + ξ ^ 2 / 4))
              ≤ Real.exp (q ^ 2) * Real.exp (-2 * q ^ 2) :=
                mul_le_mul hq2 hexp (Real.exp_nonneg _) (Real.exp_nonneg _)
            _ = Real.exp (-q ^ 2) := by rw [← Real.exp_add]; congr 1; ring
        calc q ^ 2 * Real.exp (-2 * (q ^ 2 + ξ ^ 2 / 4)) /
              (Real.pi * Complex.normSq (1 - (z : ℂ) * kDirS ξ q))
            ≤ Real.exp (-q ^ 2) / (Real.pi * (1 / 4)) :=
              div_le_div₀ (Real.exp_nonneg _) hq2e (by positivity)
                (mul_le_mul_of_nonneg_left hns Real.pi_pos.le)
          _ = C₂ * Real.exp (-q ^ 2) := by dsimp [C₂]; ring

/-- Integrability of `psiMainSecondIntegrand ξ z` on `ℝ` for all `ξ, z : ℝ`
(including at `ξ = 0` and at `z = zCrit ξ`). -/
theorem integrable_psiMainSecondIntegrand (ξ z : ℝ) :
    Integrable (psiMainSecondIntegrand ξ z) := by
  obtain ⟨δ, hδ, bound, hbound_int, hbound_ae⟩ := exists_bound_psiMainSecondIntegrand ξ z
  exact hbound_int.mono'
    (aestronglyMeasurable_of_continuousOn_compl_zeroS
      (continuousOn_psiMainSecondIntegrand_compl_zero ξ z))
    (hbound_ae.mono fun q hq ↦ hq z (Metric.mem_ball_self hδ))

private lemma neg_kDirS_div_re {ξ : ℝ} (hξ : 0 < ξ) (q : ℝ) :
    (-kDirS ξ q / ((Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi))).re =
      (ξ / 2) * Real.exp (-q ^ 2 - ξ ^ 2 / 4) / (2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2)) := by
  have hden_ne : (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (i_mul_sub_half_ne_zeroS hξ.ne' q))
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hconj : (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) * (-Complex.I * (q : ℂ) - (ξ : ℂ) / 2) =
      ((q ^ 2 + (ξ / 2) ^ 2 : ℝ) : ℂ) := by
    rw [i_mul_sub_half_eqS]
    calc (((-ξ / 2 : ℝ) : ℂ) + (q : ℂ) * Complex.I) * (-Complex.I * (q : ℂ) - (ξ : ℂ) / 2)
        = (((-ξ / 2 : ℝ) : ℂ) + (q : ℂ) * Complex.I) *
            (((-ξ / 2 : ℝ) : ℂ) - (q : ℂ) * Complex.I) := by congr 1; push_cast; ring
      _ = ((-ξ / 2 : ℝ) : ℂ) ^ 2 - (q : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = ((q ^ 2 + (ξ / 2) ^ 2 : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
  have hquot : -kDirS ξ q / ((Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi)) =
      (-((Real.exp (-q ^ 2 - ξ ^ 2 / 4) : ℝ) : ℂ) * (-Complex.I * (q : ℂ) - (ξ : ℂ) / 2)) /
        ((2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2) : ℝ) : ℂ) := by
    rw [kDirS_eq_ofReal]
    have hden_eq : (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi) *
        (-Complex.I * (q : ℂ) - (ξ : ℂ) / 2) =
        (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) *
          ((2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2) : ℝ) : ℂ) := by
      calc (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi) *
            (-Complex.I * (q : ℂ) - (ξ : ℂ) / 2)
          = (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) *
              ((Complex.I * (q : ℂ) - (ξ : ℂ) / 2) * (-Complex.I * (q : ℂ) - (ξ : ℂ) / 2)) *
              (2 * Real.pi) := by ring
        _ = (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) *
              ((2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2) : ℝ) : ℂ) := by rw [hconj]; push_cast; ring
    have hpi_ne : ((2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    rw [div_eq_div_iff hden_ne hpi_ne]
    calc -((Complex.I * (q : ℂ) - (ξ : ℂ) / 2) * ((Real.exp (-q ^ 2 - ξ ^ 2 / 4) : ℝ) : ℂ)) *
          ((2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2) : ℝ) : ℂ)
        = -((Real.exp (-q ^ 2 - ξ ^ 2 / 4) : ℝ) : ℂ) *
            ((Complex.I * (q : ℂ) - (ξ : ℂ) / 2) *
              ((2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2) : ℝ) : ℂ)) := by ring
      _ = -((Real.exp (-q ^ 2 - ξ ^ 2 / 4) : ℝ) : ℂ) *
            ((Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi) *
              (-Complex.I * (q : ℂ) - (ξ : ℂ) / 2)) := by rw [← hden_eq]
      _ = -((Real.exp (-q ^ 2 - ξ ^ 2 / 4) : ℝ) : ℂ) * (-Complex.I * (q : ℂ) - (ξ : ℂ) / 2) *
            ((Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi)) := by ring
  rw [hquot, div_ofReal_reS]
  have hnum_re : (-((Real.exp (-q ^ 2 - ξ ^ 2 / 4) : ℝ) : ℂ) *
      (-Complex.I * (q : ℂ) - (ξ : ℂ) / 2)).re =
      (ξ / 2) * Real.exp (-q ^ 2 - ξ ^ 2 / 4) := by
    have hrew : -((Real.exp (-q ^ 2 - ξ ^ 2 / 4) : ℝ) : ℂ) *
        (-Complex.I * (q : ℂ) - (ξ : ℂ) / 2) =
        ((Real.exp (-q ^ 2 - ξ ^ 2 / 4) : ℝ) : ℂ) *
          (((ξ / 2 : ℝ) : ℂ) + (q : ℂ) * Complex.I) := by push_cast; ring
    rw [hrew, Complex.mul_re]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hnum_re]

private lemma continuousAt_psiMainDerivIntegrand_z {ξ : ℝ} (hξ : 0 < ξ) {q : ℝ} (hq : q ≠ 0)
    (z₀ : ℝ) : ContinuousAt (fun z : ℝ ↦ psiMainDerivIntegrand ξ z q) z₀ := by
  by_cases hz₀ : z₀ = 0
  · subst hz₀
    rw [ContinuousAt, psiMainDerivIntegrand_zero_z, Metric.tendsto_nhds]
    intro ε hε
    let K : ℝ := ‖kDirS ξ q‖ ^ 2 / (‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ^ 2 * (2 * Real.pi))
    have hK_nn : 0 ≤ K := by positivity
    let δ : ℝ := min (1 / 2) (ε / (2 * K + 1))
    have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with z hz
    have hz_lt : |z| < δ := by simpa [Real.dist_eq] using Metric.mem_ball.mp hz
    have hz_half : |z| ≤ 1 / 2 := hz_lt.le.trans (min_le_left _ _)
    rw [Real.dist_eq]
    by_cases hz0 : z = 0
    · subst hz0; simp [hε]
    · rw [psiMainDerivIntegrand_of_ne_zero hz0, ← kDirS, ← neg_kDirS_div_re hξ q]
      have hsub :
          (Complex.log (1 - (z : ℂ) * kDirS ξ q) /
              ((z : ℂ) * (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi))).re -
            (-kDirS ξ q / ((Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi))).re =
          ((Complex.log (1 + -(z : ℂ) * kDirS ξ q) - (-(z : ℂ) * kDirS ξ q)) /
            ((z : ℂ) * (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi))).re := by
        rw [← Complex.sub_re]; congr 1
        have hzc : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz0
        have hwi : (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi) ≠ 0 :=
          mul_ne_zero (pow_ne_zero 2 (i_mul_sub_half_ne_zeroS hξ.ne' q))
            (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        rw [sub_eq_add_neg (1 : ℂ), ← neg_mul]
        field_simp [hzc, hwi]
      rw [hsub]
      refine (Complex.abs_re_le_norm _).trans_lt ?_
      have hw_le : ‖-(z : ℂ) * kDirS ξ q‖ ≤ 1 / 2 := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        nlinarith [norm_kDirS_le_one ξ q, norm_nonneg (kDirS ξ q)]
      have h1 := Complex.norm_log_one_add_sub_self_le (hw_le.trans_lt (by norm_num))
      have hinv : (1 - ‖-(z : ℂ) * kDirS ξ q‖)⁻¹ ≤ 2 :=
        (inv_le_comm₀ (by linarith) (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
      have hlog : ‖Complex.log (1 + -(z : ℂ) * kDirS ξ q) - -(z : ℂ) * kDirS ξ q‖ ≤
          z ^ 2 * ‖kDirS ξ q‖ ^ 2 := by
        have hsq : ‖-(z : ℂ) * kDirS ξ q‖ ^ 2 = z ^ 2 * ‖kDirS ξ q‖ ^ 2 := by
          rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        nlinarith [h1, hinv, hsq, sq_nonneg ‖-(z : ℂ) * kDirS ξ q‖]
      have hden_eq : ‖(z : ℂ) * (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi)‖ =
          |z| * ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ^ 2 * (2 * Real.pi) := by
        have h2pi : (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
        rw [h2pi, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      have hden_pos : 0 < |z| * ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ^ 2 * (2 * Real.pi) := by
        have := abs_pos.mpr hz0
        have := norm_pos_iff.mpr (i_mul_sub_half_ne_zeroS hξ.ne' q)
        have := Real.pi_pos
        positivity
      rw [norm_div, hden_eq]
      calc ‖Complex.log (1 + -(z : ℂ) * kDirS ξ q) - -(z : ℂ) * kDirS ξ q‖ /
            (|z| * ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ^ 2 * (2 * Real.pi))
          ≤ (z ^ 2 * ‖kDirS ξ q‖ ^ 2) /
              (|z| * ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ^ 2 * (2 * Real.pi)) :=
            div_le_div_of_nonneg_right hlog hden_pos.le
        _ = K * |z| := by
            dsimp only [K]; rw [← sq_abs z]
            have hne := norm_ne_zero_iff.mpr (i_mul_sub_half_ne_zeroS hξ.ne' q)
            field_simp [abs_ne_zero.mpr hz0, hne, Real.pi_ne_zero]
        _ < ε := by
            have h1 : |z| < ε / (2 * K + 1) := hz_lt.trans_le (min_le_right _ _)
            have h2 : (2 * K + 1) * |z| < ε := (lt_div_iff₀' (by positivity)).mp h1
            nlinarith [abs_nonneg z]
  · have hev : (fun z : ℝ ↦ psiMainDerivIntegrand ξ z q) =ᶠ[𝓝 z₀] fun z : ℝ ↦
        (Complex.log (1 - (z : ℂ) * kDirS ξ q) /
          ((z : ℂ) * (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi))).re := by
      filter_upwards [isOpen_ne.mem_nhds hz₀] with z hz
      rw [psiMainDerivIntegrand_of_ne_zero hz, kDirS]
    rw [continuousAt_congr hev]
    have h1w : 1 - (z₀ : ℂ) * kDirS ξ q ∈ Complex.slitPlane :=
      one_sub_mul_kDirS_mem_slitPlane hq ξ z₀
    have harg_c : Continuous fun z : ℝ ↦ 1 - (z : ℂ) * kDirS ξ q := by fun_prop
    have hlog_c : ContinuousAt (fun z : ℝ ↦ Complex.log (1 - (z : ℂ) * kDirS ξ q)) z₀ :=
      ContinuousAt.comp (g := Complex.log) (f := fun z : ℝ ↦ 1 - (z : ℂ) * kDirS ξ q)
        (Complex.hasDerivAt_log h1w).continuousAt harg_c.continuousAt
    have hden_c : Continuous fun z : ℝ ↦
        (z : ℂ) * (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi) := by fun_prop
    have hden_ne : (z₀ : ℂ) * (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hz₀)
        (pow_ne_zero 2 (i_mul_sub_half_ne_zeroS hξ.ne' q)))
        (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    exact Complex.continuous_re.continuousAt.comp (hlog_c.div hden_c.continuousAt hden_ne)

private lemma exists_bound_psiMainDerivIntegrand_near {ξ z₀ : ℝ} (hξ : 0 < ξ) :
    ∃ δ > 0, ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ᵐ q : ℝ ∂volume, ∀ z ∈ Metric.ball z₀ δ, ‖psiMainDerivIntegrand ξ z q‖ ≤ bound q := by
  by_cases hz₀ : z₀ = 0
  · subst hz₀
    let C : ℝ := (3 / 2) / ((ξ / 2) * (2 * Real.pi))
    refine ⟨1 / 2, by norm_num, fun q ↦ C * Real.exp (-q ^ 2 / 2), ?_, ?_⟩
    · exact ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).congr
        (Filter.Eventually.of_forall fun q ↦ by ring_nf)).const_mul C
    · have hae : ∀ᵐ q : ℝ ∂volume, q ≠ 0 := by rw [ae_iff]; simp
      refine hae.mono fun q hq0 z hz ↦ ?_
      have hz_lt : |z| < 1 / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hz
      by_cases hz0 : z = 0
      · subst hz0
        rw [Real.norm_eq_abs, psiMainDerivIntegrand_zero_z, abs_of_pos (by positivity)]
        have hexp : Real.exp (-q ^ 2 - ξ ^ 2 / 4) ≤ Real.exp (-q ^ 2 / 2) := by
          have hxi4 : 0 ≤ ξ ^ 2 / 4 := by positivity
          exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg q])
        have hden : (ξ / 2) ^ 2 * (2 * Real.pi) ≤ 2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2) := by
          nlinarith [sq_nonneg q, Real.pi_pos]
        have h1 : (ξ / 2) * Real.exp (-q ^ 2 - ξ ^ 2 / 4) / (2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2)) ≤
            1 / ((ξ / 2) * (2 * Real.pi)) * Real.exp (-q ^ 2 / 2) := by
          calc (ξ / 2) * Real.exp (-q ^ 2 - ξ ^ 2 / 4) / (2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2))
              ≤ (ξ / 2) * Real.exp (-q ^ 2 / 2) / (2 * Real.pi * (q ^ 2 + (ξ / 2) ^ 2)) := by
                gcongr
            _ ≤ (ξ / 2) * Real.exp (-q ^ 2 / 2) / ((ξ / 2) ^ 2 * (2 * Real.pi)) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hden
            _ = 1 / ((ξ / 2) * (2 * Real.pi)) * Real.exp (-q ^ 2 / 2) := by
                field_simp [hξ.ne', Real.pi_ne_zero]
        have h2 : 1 / ((ξ / 2) * (2 * Real.pi)) ≤ C := by
          dsimp only [C]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _))
      · rw [Real.norm_eq_abs, psiMainDerivIntegrand_of_ne_zero hz0, ← kDirS]
        refine (Complex.abs_re_le_norm _).trans ?_
        have hw_le : ‖-(z : ℂ) * kDirS ξ q‖ ≤ 1 / 2 := by
          rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
          nlinarith [norm_kDirS_le_one ξ q, norm_nonneg (kDirS ξ q)]
        have hlog := Complex.norm_log_one_add_half_le_self hw_le
        rw [show (1 : ℂ) + -(z : ℂ) * kDirS ξ q = 1 - (z : ℂ) * kDirS ξ q by ring,
          norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs] at hlog
        have hden_eq : ‖(z : ℂ) * (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi)‖ =
            |z| * ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ^ 2 * (2 * Real.pi) := by
          have h2pi : (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
          rw [h2pi, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        have hden_pos : 0 < |z| * ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ^ 2 * (2 * Real.pi) := by
          have := abs_pos.mpr hz0
          have := norm_pos_iff.mpr (i_mul_sub_half_ne_zeroS hξ.ne' q)
          have := Real.pi_pos
          positivity
        rw [norm_div, hden_eq]
        have hi_ge : ξ / 2 ≤ ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ := by
          have : (ξ / 2) ^ 2 ≤ ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ^ 2 := by
            rw [norm_i_mul_sub_half_sqS]; nlinarith [sq_nonneg q]
          nlinarith [norm_nonneg (Complex.I * (q : ℂ) - (ξ : ℂ) / 2)]
        have hexp : Real.exp (-q ^ 2 - ξ ^ 2 / 4) ≤ Real.exp (-q ^ 2 / 2) := by
          have hxi4 : 0 ≤ ξ ^ 2 / 4 := by positivity
          exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg q])
        calc ‖Complex.log (1 - (z : ℂ) * kDirS ξ q)‖ /
              (|z| * ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ^ 2 * (2 * Real.pi))
            ≤ ((3 / 2) * (|z| * ‖kDirS ξ q‖)) /
                (|z| * ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ^ 2 * (2 * Real.pi)) :=
              div_le_div_of_nonneg_right hlog hden_pos.le
          _ = (3 / 2) * Real.exp (-q ^ 2 - ξ ^ 2 / 4) /
                (‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ * (2 * Real.pi)) := by
              rw [norm_kDirS]
              have hne_i := norm_ne_zero_iff.mpr (i_mul_sub_half_ne_zeroS hξ.ne' q)
              field_simp [abs_ne_zero.mpr hz0, hne_i, Real.pi_ne_zero]
          _ ≤ (3 / 2) * Real.exp (-q ^ 2 / 2) / ((ξ / 2) * (2 * Real.pi)) := by gcongr
          _ = C * Real.exp (-q ^ 2 / 2) := by dsimp only [C]; ring
  · let δ : ℝ := |z₀| / 2
    have hδ : 0 < δ := half_pos (abs_pos.mpr hz₀)
    let M : ℝ := |z₀| + δ + 1
    have hM_pos : 0 < M := by positivity
    let Q : ℝ := max 1 (Real.sqrt (2 * Real.log (2 * M + 2)))
    have hQ0 : 0 ≤ Q := le_trans zero_le_one (le_max_left _ _)
    have hQ_exp : M * Real.exp (-Q ^ 2 / 2) ≤ 1 / 2 := by
      have hsq : Real.sqrt (2 * Real.log (2 * M + 2)) ≤ Q := le_max_right _ _
      have h2 : 2 * Real.log (2 * M + 2) ≤ Q ^ 2 := by
        have hlog_nn : 0 ≤ 2 * Real.log (2 * M + 2) :=
          mul_nonneg zero_le_two (Real.log_nonneg (by linarith))
        calc 2 * Real.log (2 * M + 2) = (Real.sqrt (2 * Real.log (2 * M + 2))) ^ 2 :=
              (Real.sq_sqrt hlog_nn).symm
          _ ≤ Q ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (2 * Real.log (2 * M + 2))]) hsq
      have h3 : Real.exp (-Q ^ 2 / 2) ≤ (2 * M + 2)⁻¹ := by
        rw [← Real.exp_log (by linarith : 0 < 2 * M + 2), ← Real.exp_neg, Real.exp_le_exp]
        linarith
      calc M * Real.exp (-Q ^ 2 / 2)
          ≤ M * (2 * M + 2)⁻¹ := mul_le_mul_of_nonneg_left h3 hM_pos.le
        _ ≤ 1 / 2 := by rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) two_pos]; linarith
    let c₀ : ℝ := (|z₀| / 2) * Real.exp (-Q ^ 2 - ξ ^ 2 / 4)
    have hc₀_pos : 0 < c₀ := by positivity
    let M₁ : ℝ := 1 + M
    let denMin : ℝ := (|z₀| / 2) * (ξ / 2) ^ 2 * (2 * Real.pi)
    have hdenMin_pos : 0 < denMin := by positivity
    let C₁ : ℝ := (max |Real.log c₀| |Real.log M₁| + Real.pi) / denMin
    let C₂ : ℝ := (3 / 2) * M / denMin
    let bound : ℝ → ℝ := fun q ↦
      Set.indicator (Set.Icc (-Q) Q) (fun q ↦ C₁ + |Real.log (|q|)| / denMin) q +
        C₂ * Real.exp (-q ^ 2 / 2)
    refine ⟨δ, hδ, bound, ?_, ?_⟩
    · have hint_const : IntegrableOn (fun _ : ℝ ↦ C₁) (Set.Icc (-Q) Q) :=
        continuousOn_const.integrableOn_Icc
      have hint_log_abs :
          IntegrableOn (fun q : ℝ ↦ |Real.log (|q|)| / denMin) (Set.Icc (-Q) Q) := by
        rw [(Set.Icc_union_Icc_eq_Icc (by linarith) hQ0).symm]
        refine IntegrableOn.union ?_ ?_
        · have h0 := (intervalIntegrable_iff_integrableOn_Icc_of_le hQ0).mp
            (intervalIntegral.intervalIntegrable_log' (a := (0 : ℝ)) (b := Q))
          have h1 := h0.comp_neg
          have hpre : -Set.Icc (0 : ℝ) Q = Set.Icc (-Q) 0 := by
            ext x; simp only [Set.mem_neg, Set.mem_Icc]
            exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩,
              fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
          rw [hpre] at h1
          exact IntegrableOn.congr_fun (h1.abs.div_const denMin)
            (fun q hq ↦ by rw [abs_of_nonpos hq.2]) measurableSet_Icc
        · have h0 := (intervalIntegrable_iff_integrableOn_Icc_of_le hQ0).mp
            (intervalIntegral.intervalIntegrable_log' (a := (0 : ℝ)) (b := Q))
          exact IntegrableOn.congr_fun (h0.abs.div_const denMin)
            (fun q hq ↦ by rw [abs_of_nonneg hq.1]) measurableSet_Icc
      have hint_ind : Integrable
          (Set.indicator (Set.Icc (-Q) Q) (fun q ↦ C₁ + |Real.log (|q|)| / denMin)) :=
        (integrable_indicator_iff measurableSet_Icc).mpr (hint_const.add hint_log_abs)
      have hint_gauss : Integrable (fun q : ℝ ↦ C₂ * Real.exp (-q ^ 2 / 2)) :=
        ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).congr
          (Filter.Eventually.of_forall fun q ↦ by ring_nf)).const_mul C₂
      exact hint_ind.add hint_gauss
    · have hae : ∀ᵐ q : ℝ ∂volume, q ≠ 0 := by rw [ae_iff]; simp
      refine hae.mono fun q hq0 z hz ↦ ?_
      have hz_dist : |z - z₀| < δ := by simpa [Real.dist_eq] using Metric.mem_ball.mp hz
      have hz_abs_hi : |z| ≤ M := by
        have := abs_sub_abs_le_abs_sub z z₀; dsimp only [M]; linarith
      have hz_abs_lo : |z₀| / 2 ≤ |z| := by
        have := abs_sub_abs_le_abs_sub z₀ z; rw [abs_sub_comm z₀ z] at this
        dsimp only [δ] at hz_dist; linarith
      have hz_ne : z ≠ 0 := abs_pos.mp ((half_pos (abs_pos.mpr hz₀)).trans_le hz_abs_lo)
      rw [Real.norm_eq_abs, psiMainDerivIntegrand_of_ne_zero hz_ne, ← kDirS]
      have hden_ge : denMin ≤ ‖(z : ℂ) * (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 *
          (2 * Real.pi)‖ := by
        have h2pi : (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
        rw [h2pi, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        have hnorm_q : (ξ / 2) ^ 2 ≤ ‖Complex.I * (q : ℂ) - (ξ : ℂ) / 2‖ ^ 2 := by
          rw [norm_i_mul_sub_half_sqS]; nlinarith [sq_nonneg q]
        dsimp only [denMin]; gcongr
      have hre_le : |(Complex.log (1 - (z : ℂ) * kDirS ξ q) /
          ((z : ℂ) * (Complex.I * (q : ℂ) - (ξ : ℂ) / 2) ^ 2 * (2 * Real.pi))).re| ≤
          ‖Complex.log (1 - (z : ℂ) * kDirS ξ q)‖ / denMin := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_div]; exact div_le_div_of_nonneg_left (norm_nonneg _) hdenMin_pos hden_ge
      refine hre_le.trans ?_
      dsimp only [bound]
      by_cases hq_mem : q ∈ Set.Icc (-Q) Q
      · rw [Set.indicator_of_mem hq_mem]
        have hnorm_hi : ‖1 - (z : ℂ) * kDirS ξ q‖ ≤ M₁ := by
          calc ‖1 - (z : ℂ) * kDirS ξ q‖
              ≤ ‖(1 : ℂ)‖ + ‖(z : ℂ) * kDirS ξ q‖ := norm_sub_le _ _
            _ ≤ 1 + |z| * ‖kDirS ξ q‖ := by
                rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            _ ≤ 1 + M * 1 := by gcongr; exact norm_kDirS_le_one ξ q
            _ = M₁ := by dsimp only [M₁]; ring
        have hnorm_lo : c₀ * |q| ≤ ‖1 - (z : ℂ) * kDirS ξ q‖ := by
          have him : c₀ * |q| ≤ |(1 - (z : ℂ) * kDirS ξ q).im| := by
            simp only [Complex.sub_im, Complex.one_im, zero_sub, abs_neg, mul_kDirS_im, abs_mul]
            have hexp_ge : Real.exp (-Q ^ 2 - ξ ^ 2 / 4) ≤ Real.exp (-q ^ 2 - ξ ^ 2 / 4) := by
              rw [Real.exp_le_exp]
              have hq_sq : q ^ 2 ≤ Q ^ 2 := by
                rw [← sq_abs q]; exact sq_le_sq' (by linarith [abs_nonneg q]) (abs_le.mpr hq_mem)
              linarith
            rw [abs_of_pos (Real.exp_pos _)]
            dsimp only [c₀]
            calc (|z₀| / 2) * Real.exp (-Q ^ 2 - ξ ^ 2 / 4) * |q|
                ≤ |z| * Real.exp (-q ^ 2 - ξ ^ 2 / 4) * |q| := by gcongr
              _ = |z| * |q| * Real.exp (-q ^ 2 - ξ ^ 2 / 4) := by ring
          exact him.trans (Complex.abs_im_le_norm _)
        have hnorm_pos : 0 < ‖1 - (z : ℂ) * kDirS ξ q‖ :=
          (mul_pos hc₀_pos (abs_pos.mpr hq0)).trans_le hnorm_lo
        have hlog_re : |Real.log ‖1 - (z : ℂ) * kDirS ξ q‖| ≤
            max |Real.log c₀| |Real.log M₁| + |Real.log (|q|)| := by
          have hlo_log : Real.log c₀ + Real.log |q| ≤ Real.log ‖1 - (z : ℂ) * kDirS ξ q‖ := by
            rw [← Real.log_mul hc₀_pos.ne' (abs_pos.mpr hq0).ne']
            exact Real.log_le_log (mul_pos hc₀_pos (abs_pos.mpr hq0)) hnorm_lo
          have hhi_log : Real.log ‖1 - (z : ℂ) * kDirS ξ q‖ ≤ Real.log M₁ :=
            Real.log_le_log hnorm_pos hnorm_hi
          rw [abs_le]; constructor
          · linarith [neg_abs_le (Real.log c₀), neg_abs_le (Real.log |q|),
              le_max_left |Real.log c₀| |Real.log M₁|]
          · linarith [le_abs_self (Real.log M₁), abs_nonneg (Real.log |q|),
              le_max_right |Real.log c₀| |Real.log M₁|]
        have hlog_norm : ‖Complex.log (1 - (z : ℂ) * kDirS ξ q)‖ ≤
            max |Real.log c₀| |Real.log M₁| + Real.pi + |Real.log (|q|)| := by
          have hdecomp : Complex.log (1 - (z : ℂ) * kDirS ξ q) =
              (Real.log ‖1 - (z : ℂ) * kDirS ξ q‖ : ℂ) +
                (Complex.arg (1 - (z : ℂ) * kDirS ξ q) : ℂ) * Complex.I := by
            rw [← Complex.log_re, ← Complex.log_im, Complex.re_add_im]
          calc ‖Complex.log (1 - (z : ℂ) * kDirS ξ q)‖
              ≤ ‖(Real.log ‖1 - (z : ℂ) * kDirS ξ q‖ : ℂ)‖ +
                  ‖(Complex.arg (1 - (z : ℂ) * kDirS ξ q) : ℂ) * Complex.I‖ := by
                rw [hdecomp]; exact norm_add_le _ _
            _ = |Real.log ‖1 - (z : ℂ) * kDirS ξ q‖| + |Complex.arg (1 - (z : ℂ) * kDirS ξ q)| := by
                rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
                  Complex.norm_real, Real.norm_eq_abs]
            _ ≤ (max |Real.log c₀| |Real.log M₁| + |Real.log (|q|)|) + Real.pi :=
                add_le_add hlog_re (Complex.abs_arg_le_pi _)
            _ = max |Real.log c₀| |Real.log M₁| + Real.pi + |Real.log (|q|)| := by ring
        have hleft : ‖Complex.log (1 - (z : ℂ) * kDirS ξ q)‖ / denMin ≤
            C₁ + |Real.log (|q|)| / denMin := by
          rw [← add_div]; exact div_le_div_of_nonneg_right hlog_norm hdenMin_pos.le
        have htail_nn : 0 ≤ C₂ * Real.exp (-q ^ 2 / 2) := by positivity
        linarith
      · rw [Set.indicator_of_notMem hq_mem, zero_add]
        have hq_gt : Q < |q| := by by_contra hle; exact hq_mem (abs_le.mp (not_lt.mp hle))
        have hw_le : ‖-(z : ℂ) * kDirS ξ q‖ ≤ 1 / 2 := by
          rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
          have hexp_le : Real.exp (-q ^ 2 / 2) ≤ Real.exp (-Q ^ 2 / 2) := by
            rw [Real.exp_le_exp]
            have hsq : Q ^ 2 ≤ q ^ 2 := by rw [← sq_abs q]; exact sq_le_sq' (by linarith) hq_gt.le
            linarith
          calc |z| * ‖kDirS ξ q‖
              ≤ M * Real.exp (-q ^ 2 / 2) :=
                mul_le_mul hz_abs_hi (norm_kDirS_le_exp_neg_half_sq ξ q) (norm_nonneg _) hM_pos.le
            _ ≤ M * Real.exp (-Q ^ 2 / 2) := mul_le_mul_of_nonneg_left hexp_le hM_pos.le
            _ ≤ 1 / 2 := hQ_exp
        have hlog := Complex.norm_log_one_add_half_le_self hw_le
        rw [show (1 : ℂ) + -(z : ℂ) * kDirS ξ q = 1 - (z : ℂ) * kDirS ξ q by ring] at hlog
        have hlog2 : ‖Complex.log (1 - (z : ℂ) * kDirS ξ q)‖ ≤
            (3 / 2) * M * Real.exp (-q ^ 2 / 2) := by
          refine hlog.trans ?_
          rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
          calc (3 / 2) * (|z| * ‖kDirS ξ q‖)
              ≤ (3 / 2) * (M * Real.exp (-q ^ 2 / 2)) := by
                gcongr; exact norm_kDirS_le_exp_neg_half_sq ξ q
            _ = (3 / 2) * M * Real.exp (-q ^ 2 / 2) := by ring
        calc ‖Complex.log (1 - (z : ℂ) * kDirS ξ q)‖ / denMin
            ≤ ((3 / 2) * M * Real.exp (-q ^ 2 / 2)) / denMin :=
              div_le_div_of_nonneg_right hlog2 hdenMin_pos.le
          _ = C₂ * Real.exp (-q ^ 2 / 2) := by dsimp only [C₂]; ring

/-- Global continuity of `deriv (psiMainBranch ξ)` on `ℝ` for every `ξ > 0`
(including across `z = 0` and `z = zCrit ξ`). -/
theorem continuous_deriv_psiMainBranch_of_pos {ξ : ℝ} (hξ : 0 < ξ) :
    Continuous (deriv (psiMainBranch ξ)) := by
  have hfun : deriv (psiMainBranch ξ) = fun z : ℝ ↦ ∫ q : ℝ, psiMainDerivIntegrand ξ z q :=
    funext (deriv_psiMainBranch_of_pos hξ)
  rw [hfun, continuous_iff_continuousAt]
  intro z₀
  obtain ⟨δ, hδ, bound, hbound_int, hbound_ae⟩ :=
    exists_bound_psiMainDerivIntegrand_near (z₀ := z₀) hξ
  have hae : ∀ᵐ q : ℝ ∂volume, q ≠ 0 := by rw [ae_iff]; simp
  refine continuousAt_of_dominated (F := fun z q : ℝ ↦ psiMainDerivIntegrand ξ z q)
    (Filter.Eventually.of_forall fun z ↦
      (integrable_psiMainDerivIntegrand hξ z).aestronglyMeasurable)
    ?_ hbound_int (hae.mono fun q hq ↦ continuousAt_psiMainDerivIntegrand_z hξ hq z₀)
  filter_upwards [Metric.ball_mem_nhds z₀ hδ] with z hz
  exact hbound_ae.mono fun q hq ↦ hq z hz


end Papers.arxiv_2307_15041
end
