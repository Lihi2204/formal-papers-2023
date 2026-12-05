/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Colangeli, M. H. Duong, A. Muntean,
   "Model reduction of Brownian oscillators: quantification of errors and long-time behaviour",
   arXiv:2304.00307, https://arxiv.org/abs/2304.00307, DOI:
   https://doi.org/10.1088/1751-8121/ace948. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00307.BrownianOscillator

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Cauchy
import TauCeti.Probability.Distributions.Cauchy.Affine

/-!
# Wasserstein Error Bounds, Long-Time Behaviour, and Random Initial Data for the Brownian Oscillator

Continuation of `Papers.arxiv_2304_00307.BrownianOscillator` formalizing Theorem 3.1 `(ii)`–`(vi)`
of Colangeli, Duong, and Muntean (`error.tex`, `arXiv:2304.00307`):
exact `W₂²` identity, uniform-in-time high-friction error bound (`\eqref{eq: high-friction}`),
exponential convergence to equilibrium at rate `\lambda_2`, counterexamples and repaired bounds for
the long-time estimate (`\eqref{eq: longtime}`) and random initial data in `P₂(ℝ)`.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2304_00307

/-! ### 3. Exact `W₂²`, High-Friction Rate, and Convergence (`Theorem 3.1 (ii)–(iv)`) -/

section ExactW2AndBounds

/-- Exact squared `2`-Wasserstein distance between `\mu_t` and `\bar{\mu}_t` for `t \ge 0`: exact
squared `2`-Wasserstein distance between `\mu_t` and
`\bar{\mu}_t` for `t \ge 0`. -/
theorem theorem_3_1_ii {ω γ β t : ℝ} (hω : 0 < ω) (hγ : 2 * ω < γ) (hβ : 0 < β)
    (ht : 0 ≤ t) (x₀ v₀ : ℝ) :
    (TauCeti.wassersteinEDist 2 (oscillatorPosMarginal ω γ β x₀ v₀ t)
        (reducedOUKernel ω γ β t x₀)).toReal ^ 2 =
      (oscillatorMean ω γ x₀ v₀ t - oscillatorReducedMean ω γ x₀ t) ^ 2 +
        (Real.sqrt (oscillatorVar ω γ β t) - Real.sqrt (oscillatorReducedVar ω γ β t)) ^ 2 := by
  rw [oscillatorPosMarginal_eq_gaussianReal hω hγ hβ ht x₀ v₀,
    reducedOUKernel_eq_gaussianReal hω hγ hβ ht x₀,
    wassersteinEDist_two_gaussianReal_toReal_sq]; rfl

private lemma oscillatorMean_sub_reducedMean {ω γ : ℝ} (hω : 0 < ω) (hγ : 2 * ω < γ)
    (x₀ v₀ t : ℝ) :
    oscillatorMean ω γ x₀ v₀ t - oscillatorReducedMean ω γ x₀ t =
      ((Real.exp (-oscillatorLambda₂ ω γ * t) - Real.exp (-oscillatorLambda₁ ω γ * t)) /
        (oscillatorLambda₁ ω γ - oscillatorLambda₂ ω γ)) *
        (oscillatorLambda₂ ω γ * x₀ + v₀) := by
  have hdiff := sub_ne_zero.mpr (oscillatorLambda₂_lt_oscillatorLambda₁ hω hγ).ne'
  rw [oscillatorMean_def, oscillatorPosCoeff_def, oscillatorVelCoeff_def,
    oscillatorReducedMean_def]
  field_simp [hdiff]; ring

private lemma abs_oscillatorMean_sub_reducedMean_le {ω γ : ℝ} (hω : 0 < ω) (hγ : 2 * ω < γ)
    {t : ℝ} (ht : 0 ≤ t) (x₀ v₀ : ℝ) :
    |oscillatorMean ω γ x₀ v₀ t - oscillatorReducedMean ω γ x₀ t| ≤
      Real.exp (-oscillatorLambda₂ ω γ * t) / Real.sqrt (γ ^ 2 - 4 * ω ^ 2) *
        (ω * |x₀| + |v₀|) := by
  have h2_pos := oscillatorLambda₂_pos hω hγ; have h2_lt_ω := oscillatorLambda₂_lt_omega hω hγ
  have hdiff_pos : 0 < oscillatorLambda₁ ω γ - oscillatorLambda₂ ω γ :=
    sub_pos.mpr (oscillatorLambda₂_lt_oscillatorLambda₁ hω hγ)
  have hexp_diff_nn : 0 ≤ Real.exp (-oscillatorLambda₂ ω γ * t) -
      Real.exp (-oscillatorLambda₁ ω γ * t) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))
  have hexp_diff_le : Real.exp (-oscillatorLambda₂ ω γ * t) -
      Real.exp (-oscillatorLambda₁ ω γ * t) ≤ Real.exp (-oscillatorLambda₂ ω γ * t) := by
    linarith [Real.exp_pos (-oscillatorLambda₁ ω γ * t)]
  have hlin : |oscillatorLambda₂ ω γ * x₀ + v₀| ≤ ω * |x₀| + |v₀| :=
    (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos h2_pos]; gcongr)
  rw [oscillatorMean_sub_reducedMean hω hγ x₀ v₀ t, abs_mul, abs_div,
    abs_of_nonneg hexp_diff_nn, abs_of_pos hdiff_pos, oscillatorLambda_sub]; gcongr

private lemma oscillatorVar_sub_reducedVar {ω γ β t : ℝ} (hω : 0 < ω) (hγ : 2 * ω < γ)
    (hβ : 0 < β) :
    oscillatorVar ω γ β t - oscillatorReducedVar ω γ β t =
      (β * (γ ^ 2 - 4 * ω ^ 2))⁻¹ *
        (-4 * Real.exp (-2 * oscillatorLambda₂ ω γ * t) + 4 * Real.exp (-γ * t) +
          (γ / oscillatorLambda₁ ω γ) * (Real.exp (-2 * oscillatorLambda₂ ω γ * t) -
            Real.exp (-2 * oscillatorLambda₁ ω γ * t))) := by
  set lam₁ := oscillatorLambda₁ ω γ with hlam₁
  set lam₂ := oscillatorLambda₂ ω γ with hlam₂
  have hadd : lam₁ + lam₂ = γ := oscillatorLambda_add ω γ
  have hmul : lam₁ * lam₂ = ω ^ 2 := oscillatorLambda_mul hω hγ
  have hdiff_sq : (lam₁ - lam₂) ^ 2 = γ ^ 2 - 4 * ω ^ 2 := by
    rw [hlam₁, hlam₂, oscillatorLambda_sub, Real.sq_sqrt (oscillatorLambda_disc_pos hω hγ).le]
  have h1_ne : lam₁ ≠ 0 := (oscillatorLambda₁_pos hω hγ).ne'
  have h2_ne : lam₂ ≠ 0 := (oscillatorLambda₂_pos hω hγ).ne'
  have hγ_ne : γ ≠ 0 := by linarith
  have hinv2 : lam₂⁻¹ = lam₁ / ω ^ 2 :=
    (eq_div_iff (by positivity)).mpr (by rw [inv_mul_eq_div, div_eq_iff h2_ne]; exact hmul.symm)
  rw [oscillatorVar_def, oscillatorReducedVar_def, ← hlam₁, ← hlam₂, hdiff_sq, hadd, hmul, hinv2]
  field_simp [hβ.ne', hω.ne', h1_ne, hγ_ne, (oscillatorLambda_disc_pos hω hγ).ne']
  rw [← hadd, ← hmul]; ring

private lemma abs_three_sub_le (a b c : ℝ) : |a - b - c| ≤ |a| + |b| + |c| :=
  (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)

private lemma abs_oscillatorVar_sub_reducedVar_le {ω γ β t : ℝ} (hω : 0 < ω) (hγ : 2 * ω < γ)
    (hβ : 0 < β) (ht : 0 ≤ t) :
    |oscillatorVar ω γ β t - oscillatorReducedVar ω γ β t| ≤
      (10 / (β * (γ ^ 2 - 4 * ω ^ 2))) * Real.exp (-oscillatorLambda₂ ω γ * t) := by
  have h2_pos := oscillatorLambda₂_pos hω hγ
  have h2_lt_1 := oscillatorLambda₂_lt_oscillatorLambda₁ hω hγ
  have hadd := oscillatorLambda_add ω γ; have hdisc_pos := oscillatorLambda_disc_pos hω hγ
  have hratio := gamma_div_oscillatorLambda₁_le_two hω hγ
  have hratio_nn : 0 ≤ γ / oscillatorLambda₁ ω γ :=
    div_nonneg (by linarith) (oscillatorLambda₁_pos hω hγ).le
  have hexp2_le : Real.exp (-2 * oscillatorLambda₂ ω γ * t) ≤
      Real.exp (-oscillatorLambda₂ ω γ * t) := Real.exp_le_exp.mpr (by nlinarith)
  have hexpγ_le : Real.exp (-γ * t) ≤ Real.exp (-oscillatorLambda₂ ω γ * t) :=
    Real.exp_le_exp.mpr (by nlinarith [hadd])
  have hdiff_nn : 0 ≤ Real.exp (-2 * oscillatorLambda₂ ω γ * t) -
      Real.exp (-2 * oscillatorLambda₁ ω γ * t) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))
  have hdiff_le : Real.exp (-2 * oscillatorLambda₂ ω γ * t) -
      Real.exp (-2 * oscillatorLambda₁ ω γ * t) ≤ Real.exp (-oscillatorLambda₂ ω γ * t) := by
    linarith [Real.exp_pos (-2 * oscillatorLambda₁ ω γ * t)]
  rw [oscillatorVar_sub_reducedVar hω hγ hβ, abs_mul,
    abs_of_pos (inv_pos.mpr (mul_pos hβ hdisc_pos))]
  have hbr : |-4 * Real.exp (-2 * oscillatorLambda₂ ω γ * t) + 4 * Real.exp (-γ * t) +
      (γ / oscillatorLambda₁ ω γ) * (Real.exp (-2 * oscillatorLambda₂ ω γ * t) -
        Real.exp (-2 * oscillatorLambda₁ ω γ * t))| ≤
      10 * Real.exp (-oscillatorLambda₂ ω γ * t) := by
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (Real.exp_pos _),
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (mul_nonneg hratio_nn hdiff_nn)]
    linarith [mul_le_mul hratio hdiff_le hdiff_nn zero_le_two]
  exact (mul_le_mul_of_nonneg_left hbr (by positivity)).trans_eq (by ring)

private lemma oscillator_diff_sq_le {ω γ β t : ℝ} (hω : 0 < ω) (hγ : 2 * ω < γ) (hβ : 0 < β)
    (ht : 0 ≤ t) (x₀ v₀ : ℝ) : (oscillatorMean ω γ x₀ v₀ t - oscillatorReducedMean ω γ x₀ t) ^ 2 +
      (Real.sqrt (oscillatorVar ω γ β t) - Real.sqrt (oscillatorReducedVar ω γ β t)) ^ 2 ≤
      (4 / (γ ^ 2 - 4 * ω ^ 2)) * ((ω * |x₀| + |v₀|) ^ 2 + 4 / β) := by
  have hdisc_pos := oscillatorLambda_disc_pos hω hγ
  have hexp_le : Real.exp (-oscillatorLambda₂ ω γ * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [oscillatorLambda₂_pos hω hγ])
  have hm_sq : (oscillatorMean ω γ x₀ v₀ t - oscillatorReducedMean ω γ x₀ t) ^ 2 ≤
      (4 / (γ ^ 2 - 4 * ω ^ 2)) * (ω * |x₀| + |v₀|) ^ 2 := by
    rw [← sq_abs (oscillatorMean ω γ x₀ v₀ t - oscillatorReducedMean ω γ x₀ t)]
    refine (pow_le_pow_left₀ (abs_nonneg _) ((abs_oscillatorMean_sub_reducedMean_le hω hγ ht x₀
      v₀).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hexp_le
      (Real.sqrt_nonneg _)) (by positivity))) 2).trans ?_
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hdisc_pos.le]; gcongr; norm_num
  have h16 : (4 / (γ ^ 2 - 4 * ω ^ 2)) * (4 / β) = 16 / (β * (γ ^ 2 - 4 * ω ^ 2)) := by
    field_simp [hdisc_pos.ne', hβ.ne']; ring
  have hv_sq : (Real.sqrt (oscillatorVar ω γ β t) -
        Real.sqrt (oscillatorReducedVar ω γ β t)) ^ 2 ≤ (4 / (γ ^ 2 - 4 * ω ^ 2)) * (4 / β) := by
    refine (sq_sqrt_sub_sqrt_le_abs (oscillatorVar_nonneg hω hγ hβ ht)
      (oscillatorReducedVar_nonneg hω hγ hβ ht)).trans
      ((abs_oscillatorVar_sub_reducedVar_le hω hγ hβ ht).trans ?_)
    refine (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans ?_
    rw [mul_one, h16]; gcongr; norm_num
  linarith

/-- Uniform-in-time high-friction error bound for `t \ge 0`: uniform-in-time high-friction error
bound for `t \ge 0`. -/
theorem theorem_3_1_iii {ω γ β t : ℝ} (hω : 0 < ω) (hγ : 2 * ω < γ) (hβ : 0 < β)
    (ht : 0 ≤ t) (x₀ v₀ : ℝ) : (TauCeti.wassersteinEDist 2
      (oscillatorPosMarginal ω γ β x₀ v₀ t) (reducedOUKernel ω γ β t x₀)).toReal ^ 2 ≤
      (4 / (γ ^ 2 - 4 * ω ^ 2)) * ((ω * |x₀| + |v₀|) ^ 2 + 4 / β) := by
  rw [theorem_3_1_ii hω hγ hβ ht x₀ v₀]; exact oscillator_diff_sq_le hω hγ hβ ht x₀ v₀

private lemma tendsto_div_sq_sub_atTop (ω c : ℝ) :
    Tendsto (fun γ : ℝ ↦ (4 / (γ ^ 2 - 4 * ω ^ 2)) * c) atTop (𝓝 0) := by
  have hsub : Tendsto (fun γ : ℝ ↦ γ ^ 2 - 4 * ω ^ 2) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-(4 * ω ^ 2))
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_id)).congr
      fun γ ↦ by simp [sub_eq_add_neg]
  simpa only [zero_mul] using (tendsto_const_nhds.div_atTop hsub).mul_const c

/-- High-friction limit consequence:
`W₂(μ_t, \bar{μ}_t)² → 0` as `\gamma → +∞`. -/
theorem tendsto_theorem_3_1_iii_high_friction {ω β t : ℝ} (hω : 0 < ω) (hβ : 0 < β)
    (ht : 0 ≤ t) (x₀ v₀ : ℝ) : Tendsto (fun γ ↦ (TauCeti.wassersteinEDist 2
      (oscillatorPosMarginal ω γ β x₀ v₀ t) (reducedOUKernel ω γ β t x₀)).toReal ^ 2) atTop (𝓝 0) :=
  squeeze_zero' (.of_forall fun _ ↦ sq_nonneg _)
    ((eventually_gt_atTop (2 * ω)).mono fun _ hγ ↦ theorem_3_1_iii hω hγ hβ ht x₀ v₀)
    (tendsto_div_sq_sub_atTop ω ((ω * |x₀| + |v₀|) ^ 2 + 4 / β))

private lemma oscillatorMean_abs_le_exp {ω γ : ℝ} (hω : 0 < ω) (hγ : 2 * ω < γ)
    {t : ℝ} (ht : 0 ≤ t) (x₀ v₀ : ℝ) : |oscillatorMean ω γ x₀ v₀ t| ≤
      Real.exp (-oscillatorLambda₂ ω γ * t) * ((1 + oscillatorLambda₂ ω γ /
        (oscillatorLambda₁ ω γ - oscillatorLambda₂ ω γ)) * |x₀| +
        |v₀| / (oscillatorLambda₁ ω γ - oscillatorLambda₂ ω γ)) := by
  have h2_pos := oscillatorLambda₂_pos hω hγ
  have hdiff_pos : 0 < oscillatorLambda₁ ω γ - oscillatorLambda₂ ω γ :=
    sub_pos.mpr (oscillatorLambda₂_lt_oscillatorLambda₁ hω hγ)
  have hexp_diff_nn : 0 ≤ Real.exp (-oscillatorLambda₂ ω γ * t) -
      Real.exp (-oscillatorLambda₁ ω γ * t) := sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))
  have hexp_diff_le : Real.exp (-oscillatorLambda₂ ω γ * t) -
      Real.exp (-oscillatorLambda₁ ω γ * t) ≤ Real.exp (-oscillatorLambda₂ ω γ * t) := by
    linarith [Real.exp_pos (-oscillatorLambda₁ ω γ * t)]
  rw [show oscillatorMean ω γ x₀ v₀ t = Real.exp (-oscillatorLambda₂ ω γ * t) * x₀ +
    (oscillatorMean ω γ x₀ v₀ t - oscillatorReducedMean ω γ x₀ t) from
    by rw [oscillatorReducedMean_def]; ring]
  have h1 : |Real.exp (-oscillatorLambda₂ ω γ * t) * x₀| =
      Real.exp (-oscillatorLambda₂ ω γ * t) * |x₀| := by rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have h2 : |oscillatorMean ω γ x₀ v₀ t - oscillatorReducedMean ω γ x₀ t| ≤
      (Real.exp (-oscillatorLambda₂ ω γ * t) / (oscillatorLambda₁ ω γ - oscillatorLambda₂ ω γ)) *
        (oscillatorLambda₂ ω γ * |x₀| + |v₀|) := by
    rw [oscillatorMean_sub_reducedMean hω hγ x₀ v₀ t, abs_mul, abs_div,
      abs_of_nonneg hexp_diff_nn, abs_of_pos hdiff_pos]
    gcongr; exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_pos h2_pos])
  exact (abs_add_le _ _).trans ((add_le_add h1.le h2).trans_eq (by ring))

private lemma abs_oscillatorVar_sub_eq_le {ω γ β t : ℝ} (hω : 0 < ω) (hγ : 2 * ω < γ)
    (hβ : 0 < β) (ht : 0 ≤ t) : |oscillatorVar ω γ β t - (β * ω ^ 2)⁻¹| ≤
      (γ * β⁻¹ / (γ ^ 2 - 4 * ω ^ 2)) * (4 / γ + (oscillatorLambda₁ ω γ)⁻¹ +
        (oscillatorLambda₂ ω γ)⁻¹) * Real.exp (-2 * oscillatorLambda₂ ω γ * t) := by
  set lam₁ := oscillatorLambda₁ ω γ with hlam₁; set lam₂ := oscillatorLambda₂ ω γ with hlam₂
  have hadd : lam₁ + lam₂ = γ := oscillatorLambda_add ω γ
  have hmul : lam₁ * lam₂ = ω ^ 2 := oscillatorLambda_mul hω hγ
  have h1_pos : 0 < lam₁ := oscillatorLambda₁_pos hω hγ
  have h2_pos : 0 < lam₂ := oscillatorLambda₂_pos hω hγ
  have hγ_pos : 0 < γ := by linarith
  have hdisc_pos := oscillatorLambda_disc_pos hω hγ
  have hdiff_sq : (lam₁ - lam₂) ^ 2 = γ ^ 2 - 4 * ω ^ 2 := by
    rw [hlam₁, hlam₂, oscillatorLambda_sub, Real.sq_sqrt hdisc_pos.le]
  have hsplit : oscillatorVar ω γ β t - (β * ω ^ 2)⁻¹ = (γ * β⁻¹ / (γ ^ 2 - 4 * ω ^ 2)) *
      (4 / γ * Real.exp (-γ * t) - lam₁⁻¹ * Real.exp (-2 * lam₁ * t) -
        lam₂⁻¹ * Real.exp (-2 * lam₂ * t)) := by
    rw [oscillatorVar_def, ← hlam₁, ← hlam₂, hdiff_sq, hadd, hmul]
    field_simp [hβ.ne', hω.ne', hγ_pos.ne', h1_pos.ne', h2_pos.ne', hdisc_pos.ne']
    rw [← hadd, ← hmul]; ring
  have hexpγ : Real.exp (-γ * t) ≤ Real.exp (-2 * lam₂ * t) :=
    Real.exp_le_exp.mpr (by nlinarith [hadd, oscillatorLambda₂_lt_oscillatorLambda₁ hω hγ])
  have hexp1 : Real.exp (-2 * lam₁ * t) ≤ Real.exp (-2 * lam₂ * t) :=
    Real.exp_le_exp.mpr (by nlinarith [oscillatorLambda₂_lt_oscillatorLambda₁ hω hγ])
  rw [hsplit, abs_mul, abs_of_pos (by positivity)]
  have hbr : |4 / γ * Real.exp (-γ * t) - lam₁⁻¹ * Real.exp (-2 * lam₁ * t) -
      lam₂⁻¹ * Real.exp (-2 * lam₂ * t)| ≤
      (4 / γ + lam₁⁻¹ + lam₂⁻¹) * Real.exp (-2 * lam₂ * t) := by
    refine (abs_three_sub_le _ _ _).trans ?_
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hexpγ (by positivity : 0 ≤ 4 / γ),
      mul_le_mul_of_nonneg_left hexp1 (inv_nonneg.mpr h1_pos.le)]
  exact (mul_le_mul_of_nonneg_left hbr (by positivity)).trans_eq (by ring)

private lemma abs_oscillatorReducedVar_sub_eq {ω γ β : ℝ} (hω : 0 < ω) (hβ : 0 < β) (t : ℝ) :
    |oscillatorReducedVar ω γ β t - (β * ω ^ 2)⁻¹| =
      (β * ω ^ 2)⁻¹ * Real.exp (-2 * oscillatorLambda₂ ω γ * t) := by
  rw [oscillatorReducedVar_def,
    show (ω ^ 2 * β)⁻¹ * (1 - Real.exp (-2 * oscillatorLambda₂ ω γ * t)) - (β * ω ^ 2)⁻¹ =
      -((β * ω ^ 2)⁻¹ * Real.exp (-2 * oscillatorLambda₂ ω γ * t)) by ring,
    abs_neg, abs_of_pos (by positivity)]

private lemma sqrt_le_of_sq_le_max {w : ℝ≥0∞} {A A₁ A₂ rate t C : ℝ}
    (hA2 : 0 ≤ A₂) (hC : C = Real.sqrt (max A₁ A₂))
    (hw : w.toReal ^ 2 ≤ A * Real.exp (-rate * t) ^ 2) (hA : A ≤ max A₁ A₂) :
    w.toReal ≤ C * Real.exp (-rate * t) := by
  have hC_nn : 0 ≤ C := by rw [hC]; exact Real.sqrt_nonneg _
  have hle : w.toReal ^ 2 ≤ (C * Real.exp (-rate * t)) ^ 2 :=
    hw.trans ((mul_le_mul_of_nonneg_right hA (sq_nonneg _)).trans_eq
      (by rw [hC, mul_pow, Real.sq_sqrt (hA2.trans (le_max_right _ _))]))
  have hsqrt := Real.sqrt_le_sqrt hle
  rwa [Real.sqrt_sq ENNReal.toReal_nonneg,
    Real.sqrt_sq (mul_nonneg hC_nn (Real.exp_pos _).le)] at hsqrt

private lemma oscillator_to_eq_sq_le {ω γ β t : ℝ} (hω : 0 < ω) (hγ : 2 * ω < γ) (hβ : 0 < β)
    (ht : 0 ≤ t) (x₀ v₀ : ℝ) :
    let lam₁ := oscillatorLambda₁ ω γ; let lam₂ := oscillatorLambda₂ ω γ
    let k₁ := 1 + lam₂ / (lam₁ - lam₂); let k₂ := |v₀| / (lam₁ - lam₂)
    let k₃ := (γ * β⁻¹ / (γ ^ 2 - 4 * ω ^ 2)) * (4 / γ + lam₁⁻¹ + lam₂⁻¹)
    (oscillatorMean ω γ x₀ v₀ t) ^ 2 +
        (Real.sqrt (oscillatorVar ω γ β t) - Real.sqrt ((β * ω ^ 2)⁻¹)) ^ 2 ≤
      ((k₁ * |x₀| + k₂) ^ 2 + k₃) * Real.exp (-lam₂ * t) ^ 2 := by
  intro lam₁ lam₂ k₁ k₂ k₃
  have hexp2 : Real.exp (-2 * lam₂ * t) = Real.exp (-lam₂ * t) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hm_sq : oscillatorMean ω γ x₀ v₀ t ^ 2 ≤
      (k₁ * |x₀| + k₂) ^ 2 * Real.exp (-lam₂ * t) ^ 2 := by
    rw [← sq_abs (oscillatorMean ω γ x₀ v₀ t),
      show (k₁ * |x₀| + k₂) ^ 2 * Real.exp (-lam₂ * t) ^ 2 =
        (Real.exp (-lam₂ * t) * (k₁ * |x₀| + k₂)) ^ 2 by ring]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (by simpa only [k₁, k₂, div_eq_mul_inv, mul_add] using
        oscillatorMean_abs_le_exp hω hγ ht x₀ v₀) 2
  have hv_sq : (Real.sqrt (oscillatorVar ω γ β t) - Real.sqrt ((β * ω ^ 2)⁻¹)) ^ 2 ≤
      k₃ * Real.exp (-lam₂ * t) ^ 2 :=
    (sq_sqrt_sub_sqrt_le_abs (oscillatorVar_nonneg hω hγ hβ ht)
      (inv_nonneg.mpr (by positivity))).trans
      (by simpa only [← hexp2] using abs_oscillatorVar_sub_eq_le hω hγ hβ ht)
  linarith

private lemma oscillatorReduced_to_eq_sq_le {ω γ β t : ℝ} (hω : 0 < ω) (hγ : 2 * ω < γ)
    (hβ : 0 < β) (ht : 0 ≤ t) (x₀ : ℝ) : (Real.exp (-oscillatorLambda₂ ω γ * t) * x₀) ^ 2 +
      (Real.sqrt (oscillatorReducedVar ω γ β t) - Real.sqrt ((β * ω ^ 2)⁻¹)) ^ 2 ≤
      (x₀ ^ 2 + (β * ω ^ 2)⁻¹) * Real.exp (-oscillatorLambda₂ ω γ * t) ^ 2 := by
  have hexp2 : Real.exp (-2 * oscillatorLambda₂ ω γ * t) =
      Real.exp (-oscillatorLambda₂ ω γ * t) ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
  have hv_sq : (Real.sqrt (oscillatorReducedVar ω γ β t) - Real.sqrt ((β * ω ^ 2)⁻¹)) ^ 2 ≤
      (β * ω ^ 2)⁻¹ * Real.exp (-oscillatorLambda₂ ω γ * t) ^ 2 :=
    (sq_sqrt_sub_sqrt_le_abs (oscillatorReducedVar_nonneg hω hγ hβ ht)
      (inv_nonneg.mpr (by positivity))).trans
      (by simpa only [← hexp2] using (abs_oscillatorReducedVar_sub_eq hω hβ t).le)
  have hx_eq : (Real.exp (-oscillatorLambda₂ ω γ * t) * x₀) ^ 2 =
      x₀ ^ 2 * Real.exp (-oscillatorLambda₂ ω γ * t) ^ 2 := by ring
  linarith

/-- Exponential convergence to equilibrium: both `\mu_t` and `\bar{\mu}_t` converge to
`oscillatorEquilibriumMeasure \omega \beta` in `W_2` at exponential rate `\lambda_2`. -/
theorem theorem_3_1_iv {ω γ β : ℝ} (hω : 0 < ω) (hγ : 2 * ω < γ) (hβ : 0 < β) (x₀ v₀ : ℝ) :
    ∃ C > 0, ∀ t ≥ 0,
      (TauCeti.wassersteinEDist 2 (oscillatorPosMarginal ω γ β x₀ v₀ t)
        (oscillatorEquilibriumMeasure ω β)).toReal ≤ C * Real.exp (-oscillatorLambda₂ ω γ * t) ∧
      (TauCeti.wassersteinEDist 2 (reducedOUKernel ω γ β t x₀)
        (oscillatorEquilibriumMeasure ω β)).toReal ≤
          C * Real.exp (-oscillatorLambda₂ ω γ * t) := by
  set lam₁ := oscillatorLambda₁ ω γ; set lam₂ := oscillatorLambda₂ ω γ
  set k₁ := 1 + lam₂ / (lam₁ - lam₂); set k₂ := |v₀| / (lam₁ - lam₂)
  set k₃ := (γ * β⁻¹ / (γ ^ 2 - 4 * ω ^ 2)) * (4 / γ + lam₁⁻¹ + lam₂⁻¹)
  set A₁ := (k₁ * |x₀| + k₂) ^ 2 + k₃; set A₂ := x₀ ^ 2 + (β * ω ^ 2)⁻¹
  have hA2_pos : 0 < A₂ := by positivity
  refine ⟨Real.sqrt (max A₁ A₂),
    Real.sqrt_pos.mpr (lt_of_lt_of_le hA2_pos (le_max_right _ _)), fun t ht ↦ ?_⟩
  have hmu_sq : (TauCeti.wassersteinEDist 2 (oscillatorPosMarginal ω γ β x₀ v₀ t)
      (oscillatorEquilibriumMeasure ω β)).toReal ^ 2 ≤ A₁ * Real.exp (-lam₂ * t) ^ 2 := by
    rw [oscillatorPosMarginal_eq_gaussianReal hω hγ hβ ht x₀ v₀,
      oscillatorEquilibriumMeasure_eq_gaussianReal ω hβ.le,
      wassersteinEDist_two_gaussianReal_toReal_sq, sub_zero]
    exact oscillator_to_eq_sq_le hω hγ hβ ht x₀ v₀
  have hbar_sq : (TauCeti.wassersteinEDist 2 (reducedOUKernel ω γ β t x₀)
      (oscillatorEquilibriumMeasure ω β)).toReal ^ 2 ≤ A₂ * Real.exp (-lam₂ * t) ^ 2 := by
    rw [reducedOUKernel_eq_gaussianReal hω hγ hβ ht x₀,
      oscillatorEquilibriumMeasure_eq_gaussianReal ω hβ.le,
      wassersteinEDist_two_gaussianReal_toReal_sq, sub_zero, oscillatorReducedMean_def]
    exact oscillatorReduced_to_eq_sq_le hω hγ hβ ht x₀
  exact ⟨sqrt_le_of_sq_le_max hA2_pos.le rfl hmu_sq (le_max_left _ _),
    sqrt_le_of_sq_le_max hA2_pos.le rfl hbar_sq (le_max_right _ _)⟩

end ExactW2AndBounds

/-! ### 4. Long-Time Behavior Erratum Counterexample and Repaired Bound (`Theorem 3.1 (v)`) -/

section LongTimeErratum

private lemma lambda_one_five_halves :
    Real.sqrt ((5 / 2 : ℝ) ^ 2 - 4 * (1 : ℝ) ^ 2) = 3 / 2 ∧
      oscillatorLambda₁ 1 (5 / 2) = 2 ∧ oscillatorLambda₂ 1 (5 / 2) = 1 / 2 := by
  have hsqrt : Real.sqrt ((5 / 2 : ℝ) ^ 2 - 4 * (1 : ℝ) ^ 2) = 3 / 2 := by
    rw [show (5 / 2 : ℝ) ^ 2 - 4 * (1 : ℝ) ^ 2 = (3 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  exact ⟨hsqrt, by rw [oscillatorLambda₁_def, hsqrt]; norm_num,
    by rw [oscillatorLambda₂_def, hsqrt]; norm_num⟩

/-- Counterexample to the unsquared long-time prefactor: at `\omega = 1`, `\gamma = 5/2`, `\beta =
1`, `x_0 = 0`, `v_0 = 100`, `t = 2`, the standing
assumptions hold yet the unsquared bound fails (`> 400` vs `< 30`). -/
theorem not_theorem_3_1_v_unsquared :
    let ω : ℝ := 1; let γ : ℝ := 5 / 2; let β : ℝ := 1
    let x₀ : ℝ := 0; let v₀ : ℝ := 100; let t : ℝ := 2
    0 < ω ∧ 2 * ω < γ ∧ 0 < β ∧ 0 < t ∧
      ¬ ((TauCeti.wassersteinEDist 2 (oscillatorPosMarginal ω γ β x₀ v₀ t)
            (reducedOUKernel ω γ β t x₀)).toReal ^ 2 ≤
          ((ω * |x₀| + |v₀|) / Real.sqrt (γ ^ 2 - 4 * ω ^ 2) +
            10 / (β * (γ ^ 2 - 4 * ω ^ 2))) * Real.exp (-oscillatorLambda₂ ω γ * t)) := by
  intro ω γ β x₀ v₀ t
  have hω : 0 < ω := by norm_num
  have hγ : 2 * ω < γ := by norm_num
  have hβ : 0 < β := by norm_num
  have ht : 0 < t := by norm_num
  refine ⟨hω, hγ, hβ, ht, fun hle ↦ ?_⟩
  obtain ⟨hsqrt, hl1, hl2⟩ := lambda_one_five_halves
  have hm_diff : oscillatorMean ω γ x₀ v₀ t - oscillatorReducedMean ω γ x₀ t =
      (200 / 3 : ℝ) * (Real.exp (-1) - Real.exp (-4)) := by
    rw [oscillatorMean_sub_reducedMean hω hγ x₀ v₀ t, hl1, hl2]; norm_num [x₀, v₀, t]; ring
  have hexp_neg1_lt : Real.exp (-1) < 1 / 2.718 := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by norm_num) (lt_trans (by norm_num) Real.exp_one_gt_d9)
  have hexp_neg1_gt : (1 / 2.719 : ℝ) < Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (Real.exp_pos 1) (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have hexp_neg4_lt : Real.exp (-4) < 1 / 16 := by
    rw [show (Real.exp (-4) : ℝ) = (Real.exp (-1)) ^ 4 by
      rw [← Real.exp_nat_mul]; congr 1; norm_num]
    calc Real.exp (-1) ^ 4 < (1 / 2 : ℝ) ^ 4 :=
          pow_lt_pow_left₀ (lt_trans hexp_neg1_lt (by norm_num)) (Real.exp_pos _).le (by decide)
      _ = 1 / 16 := by norm_num
  have hm_gt : (20 : ℝ) < oscillatorMean ω γ x₀ v₀ t - oscillatorReducedMean ω γ x₀ t := by
    rw [hm_diff]; linarith
  have hlhs_gt : (400 : ℝ) < (TauCeti.wassersteinEDist 2 (oscillatorPosMarginal ω γ β x₀ v₀ t)
      (reducedOUKernel ω γ β t x₀)).toReal ^ 2 := by
    rw [theorem_3_1_ii hω hγ hβ ht.le x₀ v₀]
    linarith [show (400 : ℝ) < (oscillatorMean ω γ x₀ v₀ t - oscillatorReducedMean ω γ x₀ t) ^ 2 by
      nlinarith, sq_nonneg (Real.sqrt (oscillatorVar ω γ β t) -
        Real.sqrt (oscillatorReducedVar ω γ β t))]
  have hrhs_lt : ((ω * |x₀| + |v₀|) / Real.sqrt (γ ^ 2 - 4 * ω ^ 2) +
      10 / (β * (γ ^ 2 - 4 * ω ^ 2))) * Real.exp (-oscillatorLambda₂ ω γ * t) < 30 := by
    rw [hsqrt, hl2, show (ω * |x₀| + |v₀|) / (3 / 2) + 10 / (β * (γ ^ 2 - 4 * ω ^ 2)) =
        640 / 9 by norm_num [ω, γ, β, x₀, v₀], show -(1 / 2 : ℝ) * t = -1 by norm_num [t]]
    nlinarith [hexp_neg1_lt]
  linarith

/-- Repaired long-time error bound: for `t \ge 0`, `W_2(\mu_t, \bar{\mu}_t)^2` decays at rate
`\lambda_2` with squared constant `(\omega |x_0| + |v_0|)^2 / (\gamma^2 - 4\omega^2)`. -/
theorem theorem_3_1_v_repaired {ω γ β t : ℝ} (hω : 0 < ω) (hγ : 2 * ω < γ) (hβ : 0 < β)
    (ht : 0 ≤ t) (x₀ v₀ : ℝ) : (TauCeti.wassersteinEDist 2
      (oscillatorPosMarginal ω γ β x₀ v₀ t) (reducedOUKernel ω γ β t x₀)).toReal ^ 2 ≤
      ((ω * |x₀| + |v₀|) ^ 2 / (γ ^ 2 - 4 * ω ^ 2) +
        10 / (β * (γ ^ 2 - 4 * ω ^ 2))) * Real.exp (-oscillatorLambda₂ ω γ * t) := by
  rw [theorem_3_1_ii hω hγ hβ ht x₀ v₀]
  have hdisc_pos := oscillatorLambda_disc_pos hω hγ
  have hexp_le_one : Real.exp (-oscillatorLambda₂ ω γ * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [oscillatorLambda₂_pos hω hγ])
  have hm_sq : (oscillatorMean ω γ x₀ v₀ t - oscillatorReducedMean ω γ x₀ t) ^ 2 ≤
      ((ω * |x₀| + |v₀|) ^ 2 / (γ ^ 2 - 4 * ω ^ 2)) * Real.exp (-oscillatorLambda₂ ω γ * t) := by
    rw [← sq_abs (oscillatorMean ω γ x₀ v₀ t - oscillatorReducedMean ω γ x₀ t)]
    refine (pow_le_pow_left₀ (abs_nonneg _) (abs_oscillatorMean_sub_reducedMean_le hω hγ ht x₀
      v₀) 2).trans ?_
    rw [mul_pow, div_pow, Real.sq_sqrt hdisc_pos.le, sq]
    calc (Real.exp (-oscillatorLambda₂ ω γ * t) * Real.exp (-oscillatorLambda₂ ω γ * t)) /
          (γ ^ 2 - 4 * ω ^ 2) * (ω * |x₀| + |v₀|) ^ 2
        = ((ω * |x₀| + |v₀|) ^ 2 / (γ ^ 2 - 4 * ω ^ 2)) * (Real.exp (-oscillatorLambda₂ ω γ * t) *
          Real.exp (-oscillatorLambda₂ ω γ * t)) := by ring
      _ ≤ ((ω * |x₀| + |v₀|) ^ 2 / (γ ^ 2 - 4 * ω ^ 2)) *
          (1 * Real.exp (-oscillatorLambda₂ ω γ * t)) := by gcongr
      _ = _ := by rw [one_mul]
  have hv_sq : (Real.sqrt (oscillatorVar ω γ β t) - Real.sqrt (oscillatorReducedVar ω γ β t)) ^ 2 ≤
      (10 / (β * (γ ^ 2 - 4 * ω ^ 2))) * Real.exp (-oscillatorLambda₂ ω γ * t) :=
    (sq_sqrt_sub_sqrt_le_abs (oscillatorVar_nonneg hω hγ hβ ht)
      (oscillatorReducedVar_nonneg hω hγ hβ ht)).trans (abs_oscillatorVar_sub_reducedVar_le hω hγ
      hβ ht)
  linarith

/-- Long-time convergence `W₂(μ_t, \bar{μ}_t) → 0` as `t → +∞`. -/
theorem tendsto_theorem_3_1_v_atTop {ω γ β : ℝ} (hω : 0 < ω) (hγ : 2 * ω < γ) (hβ : 0 < β)
    (x₀ v₀ : ℝ) : Tendsto (fun t ↦ (TauCeti.wassersteinEDist 2
      (oscillatorPosMarginal ω γ β x₀ v₀ t) (reducedOUKernel ω γ β t x₀)).toReal) atTop (𝓝 0) := by
  set K := (ω * |x₀| + |v₀|) ^ 2 / (γ ^ 2 - 4 * ω ^ 2) + 10 / (β * (γ ^ 2 - 4 * ω ^ 2))
  have hexp : Tendsto (fun t : ℝ ↦ K * Real.exp (-oscillatorLambda₂ ω γ * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg
        (neg_lt_zero.mpr (oscillatorLambda₂_pos hω hγ)))).const_mul K
  have hsq := squeeze_zero' (.of_forall fun _ ↦ sq_nonneg _)
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ theorem_3_1_v_repaired hω hγ hβ ht x₀ v₀) hexp
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  rw [Real.sqrt_zero] at hsqrt; exact hsqrt.congr fun t ↦ Real.sqrt_sq ENNReal.toReal_nonneg

end LongTimeErratum

/-! ### 5. Random Initial Data Erratum (`cauchyMeasure 0 1`) and `P₂` Repair (`Theorem 3.1 (vi)`) -/

section RandomInitialData

/-- Position marginal law `\mu_t^{\mathrm{mix}}` starting from `x_0 \sim \rho_0` and `v_0`. -/
def oscillatorPosMarginalMixture (ω γ β v₀ : ℝ) (ρ₀ : Measure ℝ) (t : ℝ) : Measure ℝ :=
  affineGaussianKernel (oscillatorPosCoeff ω γ t)
      (oscillatorVelCoeff ω γ t * v₀) (Real.toNNReal (oscillatorVar ω γ β t)) ∘ₘ ρ₀

/-- Definitional expansion of `oscillatorPosMarginalMixture`. -/
theorem oscillatorPosMarginalMixture_def (ω γ β v₀ : ℝ) (ρ₀ : Measure ℝ) (t : ℝ) :
    oscillatorPosMarginalMixture ω γ β v₀ ρ₀ t =
      affineGaussianKernel (oscillatorPosCoeff ω γ t)
          (oscillatorVelCoeff ω γ t * v₀) (Real.toNNReal (oscillatorVar ω γ β t)) ∘ₘ ρ₀ := rfl

/-- `oscillatorPosMarginalMixture` is a probability measure whenever `ρ₀` is. -/
instance instIsProbabilityMeasureOscillatorPosMarginalMixture (ω γ β v₀ : ℝ) (ρ₀ : Measure ℝ)
    [IsProbabilityMeasure ρ₀] (t : ℝ) :
    IsProbabilityMeasure (oscillatorPosMarginalMixture ω γ β v₀ ρ₀ t) := by
  rw [oscillatorPosMarginalMixture_def]; infer_instance

/-- Reduced Ornstein–Uhlenbeck law `\bar{\mu}_t^{\mathrm{mix}}` starting from `\rho_0`. -/
def oscillatorReducedMixture (ω γ β : ℝ) (ρ₀ : Measure ℝ) (t : ℝ) : Measure ℝ :=
  reducedOUKernel ω γ β t ∘ₘ ρ₀

/-- Definitional expansion of `oscillatorReducedMixture`. -/
theorem oscillatorReducedMixture_def (ω γ β : ℝ) (ρ₀ : Measure ℝ) (t : ℝ) :
    oscillatorReducedMixture ω γ β ρ₀ t = reducedOUKernel ω γ β t ∘ₘ ρ₀ := rfl

/-- `oscillatorReducedMixture` is a probability measure whenever `ρ₀` is. -/
instance instIsProbabilityMeasureOscillatorReducedMixture (ω γ β : ℝ) (ρ₀ : Measure ℝ)
    [IsProbabilityMeasure ρ₀] (t : ℝ) :
    IsProbabilityMeasure (oscillatorReducedMixture ω γ β ρ₀ t) := by
  rw [oscillatorReducedMixture_def]; infer_instance

private lemma reducedOUKernel_eq_affineGaussianKernel {ω γ β t : ℝ} (hω : 0 < ω)
    (hγ : 2 * ω < γ) (hβ : 0 < β) (ht : 0 ≤ t) : reducedOUKernel ω γ β t =
      affineGaussianKernel (Real.exp (-oscillatorLambda₂ ω γ * t)) 0
        (NNReal.mk (oscillatorReducedVar ω γ β t) (oscillatorReducedVar_nonneg hω hγ hβ ht)) := by
  ext x : 1
  rw [reducedOUKernel_eq_gaussianReal hω hγ hβ ht x,
    affineGaussianKernel_apply, oscillatorReducedMean_def, add_zero]

private lemma affineGaussianKernel_comp_eq_conv (c : ℝ) (v : ℝ≥0) (ρ₀ : Measure ℝ)
    [IsProbabilityMeasure ρ₀] : affineGaussianKernel c 0 v ∘ₘ ρ₀ =
      gaussianReal 0 v ∗ ρ₀.map (fun x : ℝ ↦ c * x) := by
  ext s hs
  rw [Measure.bind_apply hs (affineGaussianKernel c 0 v).aemeasurable,
    Measure.conv, Measure.map_apply measurable_add hs,
    ← lintegral_indicator_one (hs.preimage measurable_add)]
  have hmeas_pair : Measurable fun p : ℝ × ℝ ↦ s.indicator (1 : ℝ → ℝ≥0∞) (p.1 + p.2) :=
    measurable_const.indicator (hs.preimage measurable_add)
  change _ = ∫⁻ p : ℝ × ℝ, s.indicator (1 : ℝ → ℝ≥0∞) (p.1 + p.2)
    ∂((gaussianReal 0 v).prod (ρ₀.map (fun x : ℝ ↦ c * x)))
  rw [MeasureTheory.lintegral_prod_symm _ hmeas_pair.aemeasurable,
    lintegral_map hmeas_pair.lintegral_prod_left' (by fun_prop)]
  refine lintegral_congr fun x ↦ ?_
  have hmap : ∫⁻ y : ℝ, s.indicator (1 : ℝ → ℝ≥0∞) (y + c * x) ∂(gaussianReal 0 v) =
      ((gaussianReal 0 v).map (fun y : ℝ ↦ y + c * x)) s := by
    rw [Measure.map_apply (measurable_add_const (c * x)) hs,
      ← lintegral_indicator_one (hs.preimage (measurable_add_const (c * x)))]; rfl
  rw [hmap, gaussianReal_map_add_const, zero_add,
    affineGaussianKernel_apply, add_zero]

private lemma wassersteinEDist_two_cauchy_conv_ne_top (v s : ℝ≥0) :
    TauCeti.wassersteinEDist 2 (cauchyMeasure 0 s) (gaussianReal 0 v ∗ cauchyMeasure 0 s) ≠ ⊤ := by
  have hfin : TauCeti.wassersteinEDist 2 (Measure.dirac (0 : ℝ)) (gaussianReal 0 v) ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      (TauCeti.hasFiniteMoment_dirac 2 0)).mp (hasFiniteMoment_two_gaussianReal 0 v)
  refine ne_top_of_le_ne_top hfin ?_
  nth_rw 1 [← Measure.dirac_zero_conv (cauchyMeasure 0 s)]
  exact wassersteinEDist_two_conv_right_le
    (Measure.dirac 0) (gaussianReal 0 v) (cauchyMeasure 0 s)

private lemma cauchyPDFReal_even (x : ℝ) : cauchyPDFReal 0 1 (-x) = cauchyPDFReal 0 1 x := by
  rw [cauchyPDFReal_def, cauchyPDFReal_def]; congr 2; ring

/-- Counterexample for random initial data without finite second moment: `\rho_0 =
\mathrm{Cauchy}(0, 1)` is an even probability measure with `L¹` density, yet for
`\omega = 1`, `\gamma = 5/2`, `\beta = 1`, `v_0 = 0`, `t = 1`, both `W_2(\mu_1^{\mathrm{mix}},
\bar{\mu}_1^{\mathrm{mix}}) = \infty` and `W_2(\mu_1^{\mathrm{mix}}, \mu_\infty) = \infty`. -/
theorem not_theorem_3_1_vi_cauchy :
    let ρ₀ : Measure ℝ := cauchyMeasure 0 1
    let ω : ℝ := 1; let γ : ℝ := 5 / 2; let β : ℝ := 1; let v₀ : ℝ := 0; let t : ℝ := 1
    IsProbabilityMeasure ρ₀ ∧ (∀ x : ℝ, cauchyPDFReal 0 1 (-x) = cauchyPDFReal 0 1 x) ∧
      Integrable (cauchyPDFReal 0 1) ∧ ρ₀ = volume.withDensity (cauchyPDF 0 1) ∧
      0 < ω ∧ 2 * ω < γ ∧ 0 < β ∧ 0 < t ∧
      TauCeti.wassersteinEDist 2 (oscillatorPosMarginalMixture ω γ β v₀ ρ₀ t)
        (oscillatorReducedMixture ω γ β ρ₀ t) = ⊤ ∧
      TauCeti.wassersteinEDist 2 (oscillatorPosMarginalMixture ω γ β v₀ ρ₀ t)
        (oscillatorEquilibriumMeasure ω β) = ⊤ := by
  intro ρ₀ ω γ β v₀ t
  have hω : 0 < ω := by norm_num
  have hγ : 2 * ω < γ := by norm_num
  have hβ : 0 < β := by norm_num
  have ht : 0 ≤ t := by norm_num
  set a₁ : ℝ := oscillatorPosCoeff ω γ t; set v₁ : ℝ≥0 := Real.toNNReal (oscillatorVar ω γ β t)
  set a₂ : ℝ := Real.exp (-oscillatorLambda₂ ω γ * t)
  set v₂ := NNReal.mk (oscillatorReducedVar ω γ β t) (oscillatorReducedVar_nonneg hω hγ hβ ht)
  obtain ⟨_, hl1, hl2⟩ := lambda_one_five_halves
  have hexp_lt : Real.exp (-2 : ℝ) < Real.exp (-(1 / 2) : ℝ) := Real.exp_lt_exp.mpr (by norm_num)
  have ha2_pos : 0 < a₂ := Real.exp_pos _
  have ha1_eq : a₁ = (4 * Real.exp (-(1 / 2) : ℝ) - Real.exp (-2 : ℝ)) / 3 := by
    rw [show a₁ = oscillatorPosCoeff ω γ t from rfl, oscillatorPosCoeff_def, hl1, hl2]
    norm_num [t]; ring
  have ha2_eq : a₂ = Real.exp (-(1 / 2) : ℝ) := by
    rw [show a₂ = Real.exp (-oscillatorLambda₂ ω γ * t) from rfl, hl2]; norm_num [t]
  have ha2_lt_ha1 : a₂ < a₁ := by linarith
  have hscale_ne : (‖a₁‖₊ : ℝ≥0) ≠ ‖a₂‖₊ := fun heq ↦ by
    have hcoe := congrArg NNReal.toReal heq
    rw [coe_nnNorm, coe_nnNorm, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (ha2_pos.trans ha2_lt_ha1), abs_of_pos ha2_pos] at hcoe; linarith
  have ha1_ne : (‖a₁‖₊ : ℝ≥0) ≠ 0 := fun h0 ↦ by
    have hcoe := congrArg NNReal.toReal h0
    rw [coe_nnNorm, Real.norm_eq_abs, abs_of_pos (ha2_pos.trans ha2_lt_ha1),
      NNReal.coe_zero] at hcoe; linarith
  have hmix1 : oscillatorPosMarginalMixture ω γ β v₀ ρ₀ t =
      gaussianReal 0 v₁ ∗ cauchyMeasure 0 ‖a₁‖₊ := by
    rw [oscillatorPosMarginalMixture_def, show oscillatorVelCoeff ω γ t * v₀ = 0 by simp [v₀],
      affineGaussianKernel_comp_eq_conv]
    congr 1; simpa using TauCeti.Probability.cauchyMeasure_map_affine 0 1 0 a₁
  have hmix2 : oscillatorReducedMixture ω γ β ρ₀ t =
      gaussianReal 0 v₂ ∗ cauchyMeasure 0 ‖a₂‖₊ := by
    rw [oscillatorReducedMixture_def, reducedOUKernel_eq_affineGaussianKernel hω hγ hβ ht,
      affineGaussianKernel_comp_eq_conv]
    congr 1; simpa [a₂, neg_mul] using TauCeti.Probability.cauchyMeasure_map_affine 0 1 0 a₂
  have hprob1 : IsProbabilityMeasure (gaussianReal 0 v₁ ∗ cauchyMeasure 0 ‖a₁‖₊) := by
    rw [← hmix1]; infer_instance
  have hprob2 : IsProbabilityMeasure (gaussianReal 0 v₂ ∗ cauchyMeasure 0 ‖a₂‖₊) := by
    rw [← hmix2]; infer_instance
  have hconv1 := wassersteinEDist_two_cauchy_conv_ne_top v₁ ‖a₁‖₊
  have hconv2 : TauCeti.wassersteinEDist 2
      (gaussianReal 0 v₂ ∗ cauchyMeasure 0 ‖a₂‖₊) (cauchyMeasure 0 ‖a₂‖₊) ≠ ⊤ := by
    rw [TauCeti.wassersteinEDist_comm measurable_edist]
    exact wassersteinEDist_two_cauchy_conv_ne_top v₂ ‖a₂‖₊
  refine ⟨inferInstance, cauchyPDFReal_even, integrable_cauchyPDFReal 0,
    cauchyMeasure_of_scale_ne_zero 0 one_ne_zero, hω, hγ, hβ, by norm_num, ?_, ?_⟩
  · by_contra hfin; rw [hmix1, hmix2] at hfin
    have htri := (TauCeti.wassersteinEDist_triangle measurable_edist one_le_two
      (cauchyMeasure 0 ‖a₁‖₊) (gaussianReal 0 v₁ ∗ cauchyMeasure 0 ‖a₁‖₊)
      (cauchyMeasure 0 ‖a₂‖₊)).trans (add_le_add le_rfl (TauCeti.wassersteinEDist_triangle
        measurable_edist one_le_two (gaussianReal 0 v₁ ∗ cauchyMeasure 0 ‖a₁‖₊)
        (gaussianReal 0 v₂ ∗ cauchyMeasure 0 ‖a₂‖₊) (cauchyMeasure 0 ‖a₂‖₊)))
    exact (ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hconv1, ENNReal.add_ne_top.mpr
      ⟨hfin, hconv2⟩⟩) htri) (TauCeti.wassersteinEDist_cauchyMeasure_eq_top_of_scale_ne
      one_le_two 0 0 hscale_ne)
  · by_contra hfin; rw [hmix1] at hfin
    have htri := TauCeti.wassersteinEDist_triangle measurable_edist one_le_two
      (cauchyMeasure 0 ‖a₁‖₊) (gaussianReal 0 v₁ ∗ cauchyMeasure 0 ‖a₁‖₊)
      (oscillatorEquilibriumMeasure ω β)
    have hne_top : TauCeti.wassersteinEDist 2 (oscillatorEquilibriumMeasure ω β)
        (cauchyMeasure 0 ‖a₁‖₊) ≠ ⊤ := by
      rw [TauCeti.wassersteinEDist_comm measurable_edist]
      exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hconv1, hfin⟩) htri
    have heq_fin : TauCeti.HasFiniteMoment 2 (oscillatorEquilibriumMeasure ω β) :=
      oscillatorEquilibriumMeasure_def ω β ▸ hasFiniteMoment_two_gaussianReal _ _
    have hcauchy_fin := (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist heq_fin).mpr hne_top
    rw [TauCeti.hasFiniteMoment_cauchyMeasure_iff one_le_two] at hcauchy_fin
    exact ha1_ne hcauchy_fin

private lemma integrable_affine_abs_sq {ρ₀ : Measure ℝ} [IsProbabilityMeasure ρ₀]
    (hρ₀ : TauCeti.HasFiniteMoment 2 ρ₀) (c d : ℝ) :
    Integrable (fun x : ℝ ↦ (c * |x| + d) ^ 2) ρ₀ := by
  have hsq := (hasFiniteMoment_two_iff_integrable_sq ρ₀).mp hρ₀
  refine ((hsq.const_mul (2 * c ^ 2)).add (integrable_const (2 * d ^ 2))).mono' (by fun_prop)
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h1 : (c * |x| + d) ^ 2 ≤ 2 * (c * |x|) ^ 2 + 2 * d ^ 2 := by
    nlinarith [sq_nonneg (c * |x| - d)]
  change (c * |x| + d) ^ 2 ≤ 2 * c ^ 2 * ‖x‖ ^ 2 + 2 * d ^ 2
  simpa only [mul_pow, Real.norm_eq_abs, sq_abs, mul_assoc] using h1

private lemma integrable_affine_sq_add {ρ₀ : Measure ℝ} [IsProbabilityMeasure ρ₀]
    (hρ₀ : TauCeti.HasFiniteMoment 2 ρ₀) (a b c : ℝ) :
    Integrable (fun x : ℝ ↦ (a * x + b) ^ 2 + c) ρ₀ := by
  have hmem : MemLp (fun x : ℝ ↦ a * x + b) 2 ρ₀ := (hρ₀.memLp_id.const_mul a).add (memLp_const b)
  have hsq : Integrable (fun x : ℝ ↦ (a * x + b) ^ 2) ρ₀ := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  exact hsq.add (integrable_const c)

/-- Repaired random-initial-data high-friction bound: for `\rho_0` with
`TauCeti.HasFiniteMoment 2 \rho_0` and `t \ge 0`, `W_2(\mu_t^{\mathrm{mix}},
\bar{\mu}_t^{\mathrm{mix}})^2 \le \frac{4}{\gamma^2 - 4\omega^2}
(\int (\omega |x| + |v_0|)^2 d\rho_0 + 4/\beta)`. -/
theorem theorem_3_1_vi_repaired_high_friction {ω γ β t : ℝ} (hω : 0 < ω) (hγ : 2 * ω < γ)
    (hβ : 0 < β) (ht : 0 ≤ t) (v₀ : ℝ) {ρ₀ : Measure ℝ} [IsProbabilityMeasure ρ₀]
    (hρ₀ : TauCeti.HasFiniteMoment 2 ρ₀) :
    (TauCeti.wassersteinEDist 2 (oscillatorPosMarginalMixture ω γ β v₀ ρ₀ t)
        (oscillatorReducedMixture ω γ β ρ₀ t)).toReal ^ 2 ≤
      (4 / (γ ^ 2 - 4 * ω ^ 2)) * (∫ x, (ω * |x| + |v₀|) ^ 2 ∂ρ₀ + 4 / β) := by
  set v₁ := NNReal.mk (oscillatorVar ω γ β t) (oscillatorVar_nonneg hω hγ hβ ht)
  set v₂ := NNReal.mk (oscillatorReducedVar ω γ β t) (oscillatorReducedVar_nonneg hω hγ hβ ht)
  have hv1_eq : Real.toNNReal (oscillatorVar ω γ β t) = v₁ :=
    NNReal.coe_injective (Real.coe_toNNReal _ (oscillatorVar_nonneg hω hγ hβ ht))
  rw [oscillatorPosMarginalMixture_def, oscillatorReducedMixture_def, hv1_eq,
    reducedOUKernel_eq_affineGaussianKernel hω hγ hβ ht]
  refine (wassersteinEDist_two_affineGaussian_comp_le
    (oscillatorPosCoeff ω γ t) (oscillatorVelCoeff ω γ t * v₀) v₁
    (Real.exp (-oscillatorLambda₂ ω γ * t)) 0 v₂ hρ₀).trans ?_
  simp_rw [sub_zero]; have hint_sq := integrable_affine_abs_sq hρ₀ ω |v₀|
  have hint_lhs := integrable_affine_sq_add hρ₀ (oscillatorPosCoeff ω γ t -
    Real.exp (-oscillatorLambda₂ ω γ * t)) (oscillatorVelCoeff ω γ t * v₀)
    ((Real.sqrt v₁ - Real.sqrt v₂) ^ 2)
  have hint_rhs : Integrable (fun x : ℝ ↦
      (4 / (γ ^ 2 - 4 * ω ^ 2)) * ((ω * |x| + |v₀|) ^ 2 + 4 / β)) ρ₀ :=
    (hint_sq.add (integrable_const _)).const_mul _
  have hpt : ∀ x : ℝ, ((oscillatorPosCoeff ω γ t - Real.exp (-oscillatorLambda₂ ω γ * t)) * x +
      oscillatorVelCoeff ω γ t * v₀) ^ 2 + (Real.sqrt v₁ - Real.sqrt v₂) ^ 2 ≤
      (4 / (γ ^ 2 - 4 * ω ^ 2)) * ((ω * |x| + |v₀|) ^ 2 + 4 / β) := fun x ↦ by
    have hm : (oscillatorPosCoeff ω γ t - Real.exp (-oscillatorLambda₂ ω γ * t)) * x +
        oscillatorVelCoeff ω γ t * v₀ = oscillatorMean ω γ x v₀ t - oscillatorReducedMean ω γ x t :=
      by rw [oscillatorMean_def, oscillatorReducedMean_def]; ring
    simp only [hm, v₁, v₂, NNReal.coe_mk]; exact oscillator_diff_sq_le hω hγ hβ ht x v₀
  exact (integral_mono hint_lhs hint_rhs hpt).trans_eq (by rw [integral_const_mul,
    integral_add hint_sq (integrable_const _), integral_const, probReal_univ, one_smul])

/-- High-friction convergence of the random-initial-data mixture under
`TauCeti.HasFiniteMoment 2 \rho_0`. -/
theorem tendsto_theorem_3_1_vi_high_friction {ω β t : ℝ} (hω : 0 < ω) (hβ : 0 < β)
    (ht : 0 ≤ t) (v₀ : ℝ) {ρ₀ : Measure ℝ} [IsProbabilityMeasure ρ₀]
    (hρ₀ : TauCeti.HasFiniteMoment 2 ρ₀) :
    Tendsto (fun γ ↦ (TauCeti.wassersteinEDist 2 (oscillatorPosMarginalMixture ω γ β v₀ ρ₀ t)
        (oscillatorReducedMixture ω γ β ρ₀ t)).toReal ^ 2) atTop (𝓝 0) :=
  squeeze_zero' (.of_forall fun _ ↦ sq_nonneg _)
    ((eventually_gt_atTop (2 * ω)).mono fun _ hγ ↦
      theorem_3_1_vi_repaired_high_friction hω hγ hβ ht v₀ hρ₀)
    (tendsto_div_sq_sub_atTop ω (∫ x, (ω * |x| + |v₀|) ^ 2 ∂ρ₀ + 4 / β))

/-- Repaired random-initial-data equilibrium convergence: for `\rho_0` with
`TauCeti.HasFiniteMoment 2 \rho_0`, both `\mu_t^{\mathrm{mix}}` and `\bar{\mu}_t^{\mathrm{mix}}`
converge to `oscillatorEquilibriumMeasure \omega \beta` in `W_2` at exponential rate `\lambda_2`. -/
theorem theorem_3_1_vi_repaired_equilibrium {ω γ β : ℝ} (hω : 0 < ω) (hγ : 2 * ω < γ)
    (hβ : 0 < β) (v₀ : ℝ) {ρ₀ : Measure ℝ} [IsProbabilityMeasure ρ₀]
    (hρ₀ : TauCeti.HasFiniteMoment 2 ρ₀) :
    ∃ C > 0, ∀ t ≥ 0,
      (TauCeti.wassersteinEDist 2 (oscillatorPosMarginalMixture ω γ β v₀ ρ₀ t)
        (oscillatorEquilibriumMeasure ω β)).toReal ≤ C * Real.exp (-oscillatorLambda₂ ω γ * t) ∧
      (TauCeti.wassersteinEDist 2 (oscillatorReducedMixture ω γ β ρ₀ t)
        (oscillatorEquilibriumMeasure ω β)).toReal ≤
          C * Real.exp (-oscillatorLambda₂ ω γ * t) := by
  set lam₁ := oscillatorLambda₁ ω γ; set lam₂ := oscillatorLambda₂ ω γ
  set k₁ := 1 + lam₂ / (lam₁ - lam₂); set k₂ := |v₀| / (lam₁ - lam₂)
  set k₃ := (γ * β⁻¹ / (γ ^ 2 - 4 * ω ^ 2)) * (4 / γ + lam₁⁻¹ + lam₂⁻¹)
  set A₁ : ℝ := ∫ x, (k₁ * |x| + k₂) ^ 2 ∂ρ₀ + k₃; set A₂ : ℝ := ∫ x, x ^ 2 ∂ρ₀ + (β * ω ^ 2)⁻¹
  have hA2_pos : 0 < A₂ :=
    add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
  have hint_k := integrable_affine_abs_sq hρ₀ k₁ k₂
  have hint_x2 : Integrable (fun x : ℝ ↦ x ^ 2) ρ₀ := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (hasFiniteMoment_two_iff_integrable_sq ρ₀).mp hρ₀
  refine ⟨Real.sqrt (max A₁ A₂),
    Real.sqrt_pos.mpr (lt_of_lt_of_le hA2_pos (le_max_right _ _)), fun t ht ↦ ?_⟩
  set v₁ := NNReal.mk (oscillatorVar ω γ β t) (oscillatorVar_nonneg hω hγ hβ ht)
  set v₂ := NNReal.mk (oscillatorReducedVar ω γ β t) (oscillatorReducedVar_nonneg hω hγ hβ ht)
  set w := NNReal.mk (β * ω ^ 2)⁻¹ (inv_nonneg.mpr (by positivity))
  have hv1_eq : Real.toNNReal (oscillatorVar ω γ β t) = v₁ :=
    NNReal.coe_injective (Real.coe_toNNReal _ (oscillatorVar_nonneg hω hγ hβ ht))
  have hmu_sq : (TauCeti.wassersteinEDist 2 (oscillatorPosMarginalMixture ω γ β v₀ ρ₀ t)
      (oscillatorEquilibriumMeasure ω β)).toReal ^ 2 ≤ A₁ * Real.exp (-lam₂ * t) ^ 2 := by
    rw [oscillatorPosMarginalMixture_def, hv1_eq,
      oscillatorEquilibriumMeasure_eq_gaussianReal ω hβ.le]
    refine (wassersteinEDist_two_affineGaussian_comp_gaussianReal_le
      (oscillatorPosCoeff ω γ t) (oscillatorVelCoeff ω γ t * v₀) v₁ 0 w hρ₀).trans ?_
    simp_rw [sub_zero]
    have hint_lhs := integrable_affine_sq_add hρ₀
      (oscillatorPosCoeff ω γ t) (oscillatorVelCoeff ω γ t * v₀) ((Real.sqrt v₁ - Real.sqrt w) ^ 2)
    have hint_rhs : Integrable (fun x : ℝ ↦
        ((k₁ * |x| + k₂) ^ 2 + k₃) * Real.exp (-lam₂ * t) ^ 2) ρ₀ :=
      (hint_k.add (integrable_const _)).mul_const _
    have hpt : ∀ x : ℝ, (oscillatorPosCoeff ω γ t * x + oscillatorVelCoeff ω γ t * v₀) ^ 2 +
        (Real.sqrt v₁ - Real.sqrt w) ^ 2 ≤
        ((k₁ * |x| + k₂) ^ 2 + k₃) * Real.exp (-lam₂ * t) ^ 2 := fun x ↦ by
      have hm_eq : oscillatorPosCoeff ω γ t * x + oscillatorVelCoeff ω γ t * v₀ =
          oscillatorMean ω γ x v₀ t := by rw [oscillatorMean_def]
      simp only [hm_eq, v₁, w, NNReal.coe_mk]; exact oscillator_to_eq_sq_le hω hγ hβ ht x v₀
    exact (integral_mono hint_lhs hint_rhs hpt).trans_eq
      (by rw [integral_mul_const, integral_add hint_k (integrable_const _)]; simp [A₁])
  have hbar_sq : (TauCeti.wassersteinEDist 2 (oscillatorReducedMixture ω γ β ρ₀ t)
      (oscillatorEquilibriumMeasure ω β)).toReal ^ 2 ≤ A₂ * Real.exp (-lam₂ * t) ^ 2 := by
    rw [oscillatorReducedMixture_def, reducedOUKernel_eq_affineGaussianKernel hω hγ hβ ht,
      oscillatorEquilibriumMeasure_eq_gaussianReal ω hβ.le]
    refine (wassersteinEDist_two_affineGaussian_comp_gaussianReal_le
      (Real.exp (-lam₂ * t)) 0 v₂ 0 w hρ₀).trans ?_
    simp_rw [add_zero, sub_zero]
    have hint_lhs := integrable_affine_sq_add hρ₀
      (Real.exp (-lam₂ * t)) 0 ((Real.sqrt v₂ - Real.sqrt w) ^ 2)
    simp_rw [add_zero] at hint_lhs
    have hint_rhs : Integrable (fun x : ℝ ↦
        (x ^ 2 + (β * ω ^ 2)⁻¹) * Real.exp (-lam₂ * t) ^ 2) ρ₀ :=
      (hint_x2.add (integrable_const _)).mul_const _
    have hpt : ∀ x : ℝ, (Real.exp (-lam₂ * t) * x) ^ 2 + (Real.sqrt v₂ - Real.sqrt w) ^ 2 ≤
        (x ^ 2 + (β * ω ^ 2)⁻¹) * Real.exp (-lam₂ * t) ^ 2 := fun x ↦ by
      simpa only [v₂, w, NNReal.coe_mk] using oscillatorReduced_to_eq_sq_le hω hγ hβ ht x
    exact (integral_mono hint_lhs hint_rhs hpt).trans_eq
      (by rw [integral_mul_const, integral_add hint_x2 (integrable_const _)]; simp [A₂])
  exact ⟨sqrt_le_of_sq_le_max hA2_pos.le rfl hmu_sq (le_max_left _ _),
    sqrt_le_of_sq_le_max hA2_pos.le rfl hbar_sq (le_max_right _ _)⟩
end RandomInitialData
end Papers.arxiv_2304_00307
end
