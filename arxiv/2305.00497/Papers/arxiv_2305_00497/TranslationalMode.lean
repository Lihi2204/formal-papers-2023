module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Navarro-Obregón, L. M. Nieto, J. M.
   Queiruga, "Inclusion of radiation in the CCM approach of the $\phi^4$ model", arXiv:2305.00497
   (v1), https://arxiv.org/abs/2305.00497, DOI: https://doi.org/10.1103/PhysRevE.108.044216.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.NullLagrangian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2305_00497.Basic

import PaperLib.Analysis.SpecialFunctions.SechPowerFourier
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Integral.Cosh
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Translational Collective Coordinate and Mode Couplings

This module formalizes the first part of Section 5 of
S. Navarro-Obregón, L. M. Nieto, and J. M. Queiruga, *Inclusion of radiation in the CCM approach
of the $\phi^4$ model* (`arXiv:2305.00497v1`, Phys. Rev. E 108, 044216 (2023)), covering Eqs.
`(5.1)–(5.8)`:

- Translational collective-coordinate ansatz `(5.1)` (`transAnsatz`), reality under
  `c_rad(t, -q) = conj(c_rad(t, q))`, spatial translation invariance of the static energy
  functional, and kinetic Lagrangian reduction `(5.2)` (`transKineticDensity`).
- Exact kinetic and potential coupling kernels `f_s`, `f_{as}`, `f_{aa}`, `f_a`, `f_{sq}`
  `(5.4)–(5.8)`, kinetic overlap integrals for `(5.3)` and `(5.5)–(5.7)`, rational cancellation
  at `q = -q'`, and regularized principal-value identities for `(5.7)`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_00497

open Filter MeasureTheory Set
open Real (sech)
open scoped BigOperators Interval Topology

/-! ## Private Analytic and Algebraic Helpers -/

private lemma integral_eq_zero_of_odd_real {f : ℝ → ℝ} (hodd : ∀ x : ℝ, f (-x) = -f x) :
    ∫ x : ℝ, f x = 0 := by
  have h1 := integral_neg_eq_self f volume
  have h2 : ∫ x : ℝ, f (-x) = -∫ x : ℝ, f x := by simp_rw [hodd]; exact integral_neg f
  linarith

private lemma integral_eq_zero_of_odd_complex {f : ℝ → ℂ} (hodd : ∀ x : ℝ, f (-x) = -f x) :
    ∫ x : ℝ, f x = 0 := by
  have h1 := integral_neg_eq_self f volume
  have h2 : ∫ x : ℝ, f (-x) = -∫ x : ℝ, f x := by simp_rw [hodd]; exact integral_neg f
  exact (mul_eq_zero.mp (by linear_combination h2 - h1 : (2 : ℂ) * ∫ x, f x = 0)).resolve_left
    (by norm_num)

private lemma integral_even_eq_two_mul_Ioi {g : ℝ → ℝ} (hg : Integrable g)
    (heven : ∀ q : ℝ, g (-q) = g q) : ∫ q : ℝ, g q = 2 * ∫ q in Ioi (0 : ℝ), g q := by
  have huniv : (∫ q : ℝ, g q) = (∫ q in Iic (0 : ℝ), g q) + ∫ q in Ioi (0 : ℝ), g q :=
    (intervalIntegral.integral_Iic_add_Ioi hg.integrableOn hg.integrableOn).symm
  have hic : (∫ q in Iic (0 : ℝ), g q) = ∫ q in Ioi (0 : ℝ), g q := by
    rw [setIntegral_congr_fun measurableSet_Iic fun q _ ↦ (heven q).symm,
      integral_comp_neg_Iic, neg_zero]
  linarith

private lemma sinh_ne_zero_of_ne_zero {u : ℝ} (hu : u ≠ 0) : Real.sinh u ≠ 0 := by
  rcases lt_or_gt_of_ne hu with h | h
  · exact (Real.sinh_neg_iff.mpr h).ne
  · exact (Real.sinh_pos_iff.mpr h).ne'

private lemma radNorm_pos (q : ℝ) : 0 < Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) :=
  Real.sqrt_pos.mpr (by positivity)

private lemma radNorm_ne_zero (q : ℝ) : Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) ≠ 0 :=
  (radNorm_pos q).ne'

private lemma sq_add_two_le_radNorm (q : ℝ) : q ^ 2 + 2 ≤ Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) :=
  (Real.sqrt_sq (by positivity : 0 ≤ q ^ 2 + 2)).symm.trans_le
    (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg q]))

private lemma integrable_sech_pow {n : ℕ} (hn : 1 ≤ n) : Integrable (fun x : ℝ ↦ sech x ^ n) := by
  simpa [Real.sech_def] using Real.integrable_pow_mul_inv_cosh_pow 0 hn

private lemma integrable_tanh_mul_sech_pow {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun x : ℝ ↦ Real.tanh x * sech x ^ n) := by
  refine (integrable_sech_pow hn).mono'
    ((Real.continuous_tanh.mul (Real.continuous_sech.pow n)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (Real.sech_nonneg x) n)]
  exact mul_le_of_le_one_left (pow_nonneg (Real.sech_nonneg x) n) (Real.abs_tanh_le_one x)

private lemma integrable_sech_pow_mul_cexp {n : ℕ} (hn : 1 ≤ n) (k : ℝ) :
    Integrable (fun x : ℝ ↦
      ((sech x ^ n : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) := by
  simpa [Real.sech_def] using Real.integrable_inv_cosh_pow_mul_cexp hn k

private lemma integrable_tanh_mul_sech_pow_mul_cexp {n : ℕ} (hn : 1 ≤ n) (k : ℝ) :
    Integrable (fun x : ℝ ↦
      (Real.tanh x : ℂ) * ((sech x ^ n : ℝ) : ℂ) *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) := by
  simpa [Real.sech_def] using Real.integrable_tanh_mul_inv_cosh_pow_mul_cexp hn k

private lemma integral_sech_pow_zero_eval {n : ℕ} (hn : 1 ≤ n) {c : ℝ}
    (hc : (∫ x : ℝ, ((Real.cosh x)⁻¹ ^ n : ℂ) *
      Complex.exp (Complex.I * (0 : ℂ) * (x : ℂ))) = (c : ℂ)) : (∫ x : ℝ, sech x ^ n) = c := by
  have hint : Integrable (fun x : ℝ ↦ ((Real.cosh x)⁻¹ ^ n : ℂ)) := by
    simpa using Real.integrable_inv_cosh_pow_mul_cexp hn 0
  have hre := congrArg Complex.re (by simpa using hc : (∫ x : ℝ, ((Real.cosh x)⁻¹ ^ n : ℂ)) = c)
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint, Complex.ofReal_re] at hre
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)) hre
  have hr : ((Real.cosh x)⁻¹ ^ n : ℂ) = (((Real.cosh x)⁻¹ ^ n : ℝ) : ℂ) := by push_cast; rfl
  dsimp only; rw [Complex.reCLM_apply, Real.sech_def, hr, Complex.ofReal_re]

private lemma integral_sq_sech : ∫ x : ℝ, sech x ^ 2 = 2 := by
  simp_rw [Real.sech_def]; exact Real.integral_inv_cosh_sq

private lemma integral_sech_pow_four : ∫ x : ℝ, sech x ^ 4 = 4 / 3 := by
  simp_rw [Real.sech_def]; exact Real.integral_inv_cosh_pow_four_eq

private lemma integral_sech_cube : ∫ x : ℝ, sech x ^ 3 = Real.pi / 2 :=
  integral_sech_pow_zero_eval (by decide : 1 ≤ 3) (by
    have h := Real.integral_inv_cosh_cube_mul_cexp 0
    simp only [Complex.ofReal_zero] at h; rw [h]; simp)

private lemma integral_sech_pow_five : ∫ x : ℝ, sech x ^ 5 = 3 * Real.pi / 8 :=
  integral_sech_pow_zero_eval (by decide : 1 ≤ 5) (by
    have h := Real.integral_inv_cosh_pow_five_mul_cexp 0
    simp only [Complex.ofReal_zero] at h; rw [h]; simp; ring)

private lemma integral_sech24_combo_cexp {k : ℝ} (hk : k ≠ 0) (a₂ a₄ b₂ b₄ : ℂ) :
    (∫ x : ℝ, (a₂ * (((sech x ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) +
        a₄ * (((sech x ^ 4 : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) +
        b₂ * ((Real.tanh x : ℂ) * ((sech x ^ 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) +
        b₄ * ((Real.tanh x : ℂ) * ((sech x ^ 4 : ℝ) : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))))) =
      (a₂ + a₄ * (((k ^ 2 + 4) / 6 : ℝ) : ℂ) + b₂ * (Complex.I * (k : ℂ) / 2) +
        b₄ * (Complex.I * (k : ℂ) / 4 * (((k ^ 2 + 4) / 6 : ℝ) : ℂ))) *
        ((Real.pi * k / Real.sinh (Real.pi * k / 2) : ℝ) : ℂ) := by
  let S : ℂ := ((Real.pi * k / Real.sinh (Real.pi * k / 2) : ℝ) : ℂ)
  let h : ℕ → ℝ → ℂ := fun n x ↦
    ((sech x ^ n : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))
  let t : ℕ → ℝ → ℂ := fun n x ↦
    (Real.tanh x : ℂ) * ((sech x ^ n : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))
  have ih₂ : Integrable (fun x ↦ a₂ * h 2 x) :=
    (integrable_sech_pow_mul_cexp (by decide : 1 ≤ 2) k).const_mul a₂
  have ih₄ : Integrable (fun x ↦ a₄ * h 4 x) :=
    (integrable_sech_pow_mul_cexp (by decide : 1 ≤ 4) k).const_mul a₄
  have it₂ : Integrable (fun x ↦ b₂ * t 2 x) :=
    (integrable_tanh_mul_sech_pow_mul_cexp (by decide : 1 ≤ 2) k).const_mul b₂
  have it₄ : Integrable (fun x ↦ b₄ * t 4 x) :=
    (integrable_tanh_mul_sech_pow_mul_cexp (by decide : 1 ≤ 4) k).const_mul b₄
  have I2 : ∫ x, h 2 x = S := by
    simpa [h, S, Real.sech_def] using Real.integral_inv_cosh_sq_mul_cexp hk
  have I4 : ∫ x, h 4 x = (((k ^ 2 + 4) / 6 : ℝ) : ℂ) * S := by
    rw [show ∫ x, h 4 x =
        ((Real.pi * k * (k ^ 2 + 4) / (6 * Real.sinh (Real.pi * k / 2)) : ℝ) : ℂ) by
      simpa [h, Real.sech_def] using Real.integral_inv_cosh_pow_four_mul_cexp hk]
    simp only [S, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow,
      Complex.ofReal_ofNat]; ring
  have It2 : ∫ x, t 2 x = (Complex.I * (k : ℂ) / 2) * S := by
    rw [show ∫ x, t 2 x = (Complex.I * (k : ℂ) / 2) * ∫ x, h 2 x by
      simpa [t, h, Real.sech_def] using
        Real.integral_tanh_mul_inv_cosh_pow_mul_cexp (n := 2) (by decide) k, I2]
  have It4 : ∫ x, t 4 x = (Complex.I * (k : ℂ) / 4 * (((k ^ 2 + 4) / 6 : ℝ) : ℂ)) * S := by
    rw [show ∫ x, t 4 x = (Complex.I * (k : ℂ) / 4) * ∫ x, h 4 x by
      simpa [t, h, Real.sech_def] using
        Real.integral_tanh_mul_inv_cosh_pow_mul_cexp (n := 4) (by decide) k, I4]; ring
  have h12 : Integrable (fun x ↦ a₂ * h 2 x + a₄ * h 4 x) := ih₂.add ih₄
  have h123 : Integrable (fun x ↦ a₂ * h 2 x + a₄ * h 4 x + b₂ * t 2 x) := h12.add it₂
  rw [show (fun x ↦ a₂ * h 2 x + a₄ * h 4 x + b₂ * t 2 x + b₄ * t 4 x) =
      fun x ↦ (a₂ * h 2 x + a₄ * h 4 x + b₂ * t 2 x) + b₄ * t 4 x from rfl,
    integral_add h123 it₄, integral_add h12 it₂, integral_add ih₂ ih₄, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, I2, I4, It2, It4]; ring

private lemma integral_sech135_combo_cexp (k : ℝ) (a₁ a₃ a₅ b₁ b₃ : ℂ) :
    (∫ x : ℝ, (a₁ * ((sech x : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) +
        a₃ * (((sech x ^ 3 : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) +
        a₅ * (((sech x ^ 5 : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) +
        b₁ * ((Real.tanh x : ℂ) * (sech x : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) +
        b₃ * ((Real.tanh x : ℂ) * ((sech x ^ 3 : ℝ) : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))))) =
      (a₁ + a₃ * (((k ^ 2 + 1) / 2 : ℝ) : ℂ) + a₅ * (((k ^ 2 + 1) * (k ^ 2 + 9) / 24 : ℝ) : ℂ) +
        b₁ * (Complex.I * (k : ℂ)) +
        b₃ * (Complex.I * (k : ℂ) / 3 * (((k ^ 2 + 1) / 2 : ℝ) : ℂ))) *
        ((Real.pi / Real.cosh (Real.pi * k / 2) : ℝ) : ℂ) := by
  let C₀ : ℂ := ((Real.pi / Real.cosh (Real.pi * k / 2) : ℝ) : ℂ)
  let h : ℕ → ℝ → ℂ := fun n x ↦
    ((sech x ^ n : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))
  let t : ℕ → ℝ → ℂ := fun n x ↦
    (Real.tanh x : ℂ) * ((sech x ^ n : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))
  have ih₁ : Integrable (fun x ↦ a₁ * h 1 x) :=
    (integrable_sech_pow_mul_cexp le_rfl k).const_mul a₁
  have ih₃ : Integrable (fun x ↦ a₃ * h 3 x) :=
    (integrable_sech_pow_mul_cexp (by decide : 1 ≤ 3) k).const_mul a₃
  have ih₅ : Integrable (fun x ↦ a₅ * h 5 x) :=
    (integrable_sech_pow_mul_cexp (by decide : 1 ≤ 5) k).const_mul a₅
  have it₁ : Integrable (fun x ↦ b₁ * t 1 x) :=
    (integrable_tanh_mul_sech_pow_mul_cexp le_rfl k).const_mul b₁
  have it₃ : Integrable (fun x ↦ b₃ * t 3 x) :=
    (integrable_tanh_mul_sech_pow_mul_cexp (by decide : 1 ≤ 3) k).const_mul b₃
  have I1 : ∫ x, h 1 x = C₀ := by
    simpa [h, C₀, Real.sech_def, pow_one] using Real.integral_inv_cosh_mul_cexp k
  have I3 : ∫ x, h 3 x = (((k ^ 2 + 1) / 2 : ℝ) : ℂ) * C₀ := by
    rw [show ∫ x, h 3 x = ((Real.pi * (k ^ 2 + 1) / (2 * Real.cosh (Real.pi * k / 2)) : ℝ) : ℂ)
      by simpa [h, Real.sech_def] using Real.integral_inv_cosh_cube_mul_cexp k]
    simp only [C₀, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow,
      Complex.ofReal_ofNat]; ring
  have I5 : ∫ x, h 5 x = (((k ^ 2 + 1) * (k ^ 2 + 9) / 24 : ℝ) : ℂ) * C₀ := by
    rw [show ∫ x, h 5 x = ((Real.pi * (k ^ 2 + 1) * (k ^ 2 + 9) /
        (24 * Real.cosh (Real.pi * k / 2)) : ℝ) : ℂ) by
      simpa [h, Real.sech_def] using Real.integral_inv_cosh_pow_five_mul_cexp k]
    simp only [C₀, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow,
      Complex.ofReal_ofNat]; ring
  have It1 : ∫ x, t 1 x = (Complex.I * (k : ℂ)) * C₀ := by
    rw [show ∫ x, t 1 x = (Complex.I * (k : ℂ) / (1 : ℕ)) * ∫ x, h 1 x by
      simpa [t, h, Real.sech_def, pow_one] using
        Real.integral_tanh_mul_inv_cosh_pow_mul_cexp (n := 1) le_rfl k, I1]; simp
  have It3 : ∫ x, t 3 x = (Complex.I * (k : ℂ) / 3 * (((k ^ 2 + 1) / 2 : ℝ) : ℂ)) * C₀ := by
    rw [show ∫ x, t 3 x = (Complex.I * (k : ℂ) / 3) * ∫ x, h 3 x by
      simpa [t, h, Real.sech_def] using
        Real.integral_tanh_mul_inv_cosh_pow_mul_cexp (n := 3) (by decide) k, I3]; ring
  have h13 : Integrable (fun x ↦ a₁ * h 1 x + a₃ * h 3 x) := ih₁.add ih₃
  have h135 : Integrable (fun x ↦ a₁ * h 1 x + a₃ * h 3 x + a₅ * h 5 x) := h13.add ih₅
  have h135t : Integrable (fun x ↦ a₁ * h 1 x + a₃ * h 3 x + a₅ * h 5 x + b₁ * t 1 x) :=
    h135.add it₁
  rw [show (fun x ↦ a₁ * ((sech x : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) +
        a₃ * (((sech x ^ 3 : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) +
        a₅ * (((sech x ^ 5 : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) +
        b₁ * ((Real.tanh x : ℂ) * (sech x : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) +
        b₃ * ((Real.tanh x : ℂ) * ((sech x ^ 3 : ℝ) : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))) =
      fun x ↦ (a₁ * h 1 x + a₃ * h 3 x + a₅ * h 5 x + b₁ * t 1 x) + b₃ * t 3 x by
    ext x; simp only [h, t, pow_one] ]
  rw [integral_add h135t it₃, integral_add h135 it₁, integral_add h13 ih₅, integral_add ih₁ ih₃,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, I1, I3, I5, It1, It3]; ring

private lemma integrable_pow_mul_abs_div_sinh_pi_half (m : ℕ) :
    Integrable (fun q : ℝ ↦ |q| ^ m * (|q| / |Real.sinh (Real.pi * q / 2)|)) := by
  set a : ℝ := Real.pi / 2
  have ha1 : 1 ≤ a := by simp only [a]; linarith [Real.pi_gt_three]
  have ha_pos : 0 < a := by linarith
  set C : ℝ := 8 * (m.factorial : ℝ) * (4 : ℝ) ^ m * Real.exp 1
  have hm_sinh : Measurable fun q : ℝ ↦ |Real.sinh (Real.pi * q / 2)| :=
    (Real.continuous_sinh.comp ((continuous_const.mul continuous_id).div_const 2)).abs.measurable
  refine ((TauCeti.integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 1 / 4)).const_mul C).mono'
    (((continuous_abs.pow m).measurable.mul
      (continuous_abs.measurable.div hm_sinh)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun q ↦ ?_)
  rw [show Real.pi * q / 2 = a * q by simp only [a]; ring,
    Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg q) m) (by positivity))]
  have hratio : |q| / |Real.sinh (a * q)| ≤ 8 * Real.exp 1 * Real.exp (-(1 / 2 * |q|)) := by
    rcases eq_or_ne q 0 with rfl | hq
    · rw [abs_zero, mul_zero, Real.sinh_zero, abs_zero, div_zero]; positivity
    · have hu_pos : 0 < a * |q| := mul_pos ha_pos (abs_pos.mpr hq)
      have habs_sinh : |Real.sinh (a * q)| = Real.sinh (a * |q|) := by
        rcases lt_or_gt_of_ne hq with h | h
        · rw [abs_of_neg (Real.sinh_neg_iff.mpr (mul_neg_of_pos_of_neg ha_pos h)),
            abs_of_neg h, mul_neg, Real.sinh_neg]
        · rw [abs_of_pos h, abs_of_pos (Real.sinh_pos_iff.mpr (by nlinarith))]
      rw [habs_sinh]
      rcases le_or_gt |q| 1 with hle1 | hgt1
      · have hsh : a * |q| ≤ Real.sinh (a * |q|) := Real.self_le_sinh_iff.mpr hu_pos.le
        have hdiv : |q| / Real.sinh (a * |q|) ≤ 1 := by
          rw [div_le_one (Real.sinh_pos_iff.mpr hu_pos)]; nlinarith
        have hexp1 : 1 ≤ Real.exp 1 * Real.exp (-(1 / 2 * |q|)) := by
          rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
        nlinarith [Real.exp_pos (-(1 / 2 * |q|))]
      · have hsh_ge : Real.exp |q| / 4 ≤ Real.sinh (a * |q|) := by
          rw [Real.sinh_eq]; linarith [Real.add_one_le_exp |q|,
            Real.exp_le_one_iff.mpr (by linarith : -(a * |q|) ≤ 0),
            Real.exp_le_exp.mpr (by nlinarith : |q| ≤ a * |q|)]
        have hq_le : |q| ≤ 2 * Real.exp (1 / 2 * |q|) := by
          linarith [Real.add_one_le_exp (1 / 2 * |q|)]
        calc |q| / Real.sinh (a * |q|) ≤ (2 * Real.exp (1 / 2 * |q|)) / (Real.exp |q| / 4) :=
              div_le_div₀ (by positivity) hq_le (by positivity) hsh_ge
          _ = 8 * Real.exp (-(1 / 2 * |q|)) := by
              rw [show Real.exp |q| = Real.exp (1 / 2 * |q|) * Real.exp (1 / 2 * |q|) by
                rw [← Real.exp_add]; congr 1; ring, Real.exp_neg]
              field_simp [(Real.exp_pos (1 / 2 * |q|)).ne']; ring
          _ ≤ 8 * Real.exp 1 * Real.exp (-(1 / 2 * |q|)) := by
              nlinarith [Real.one_le_exp zero_le_one, Real.exp_pos (-(1 / 2 * |q|))]
  have hpow := Real.pow_div_factorial_le_exp ((1 / 4 : ℝ) * |q|) (by positivity) m
  have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hqm : |q| ^ m ≤ (m.factorial : ℝ) * (4 : ℝ) ^ m * Real.exp ((1 / 4 : ℝ) * |q|) := by
    have hm := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (m.factorial : ℝ) * (4 : ℝ) ^ m)
    have h4 : (4 : ℝ) ^ m * (1 / 4 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
    have hcancel : (m.factorial : ℝ) * (4 : ℝ) ^ m *
        (((1 / 4 : ℝ) * |q|) ^ m / (m.factorial : ℝ)) = |q| ^ m := by
      rw [mul_pow]; field_simp [hfac]; linear_combination |q| ^ m * h4
    linarith
  calc |q| ^ m * (|q| / |Real.sinh (a * q)|)
      ≤ ((m.factorial : ℝ) * (4 : ℝ) ^ m * Real.exp ((1 / 4 : ℝ) * |q|)) *
          (8 * Real.exp 1 * Real.exp (-(1 / 2 * |q|))) :=
        mul_le_mul hqm hratio (by positivity) (by positivity)
    _ = C * Real.exp (-(1 / 4 * |q|)) := by
        rw [show Real.exp (-(1 / 4 * |q|)) =
          Real.exp ((1 / 4 : ℝ) * |q|) * Real.exp (-(1 / 2 * |q|)) by
            rw [← Real.exp_add]; congr 1; ring]
        simp only [C]; ring

private lemma hasDerivAt_ofReal_tanh (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (Real.tanh y : ℂ)) ((sech x ^ 2 : ℝ) : ℂ) x :=
  (Real.hasDerivAt_tanh_sech_sq x).ofReal_comp

private lemma hasDerivAt_ofReal_sech_sq (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ ((sech y ^ 2 : ℝ) : ℂ))
      ((-2 * Real.tanh x * sech x ^ 2 : ℝ) : ℂ) x :=
  (by convert (Real.hasDerivAt_sech x).pow 2 using 1; ring :
    HasDerivAt (fun y : ℝ ↦ sech y ^ 2) (-2 * Real.tanh x * sech x ^ 2) x).ofReal_comp

private lemma hasDerivAt_cexp_I_mul (q x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (Complex.I * (q : ℂ) * (y : ℂ)))
      (Complex.I * (q : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) x := by
  simpa [mul_comm] using (((hasDerivAt_id x).ofReal_comp).const_mul (Complex.I * (q : ℂ))).cexp

/-! ## Derivatives and Bounds for Discrete and Continuum Modes -/

/-- Exact first derivative of the internal shape mode `η_s`. -/
theorem hasDerivAt_etaShape (x : ℝ) :
    HasDerivAt etaShape (Real.sqrt (3 / 2) * (2 * sech x ^ 3 - sech x)) x := by
  rw [show etaShape = fun y : ℝ ↦ Real.sqrt (3 / 2) * (Real.tanh y * sech y) by
    ext y; rw [etaShape_eq_tanh_mul_sech]; ring]
  have ht : HasDerivAt Real.tanh (sech x ^ 2) x := Real.hasDerivAt_tanh_sech_sq x
  refine ((ht.mul (Real.hasDerivAt_sech x)).const_mul (Real.sqrt (3 / 2))).congr_deriv ?_
  have hsq : Real.tanh x ^ 2 = 1 - sech x ^ 2 := by linarith [Real.tanh_sq_add_sech_sq x]
  calc Real.sqrt (3 / 2) * (sech x ^ 2 * sech x + Real.tanh x * (-sech x * Real.tanh x))
      = Real.sqrt (3 / 2) * (sech x ^ 3 - (1 - sech x ^ 2) * sech x) := by rw [← hsq]; ring
    _ = Real.sqrt (3 / 2) * (2 * sech x ^ 3 - sech x) := by ring

/-- Pointwise derivative `η_s'(x) = √(3 / 2) * (2 * sech(x)^3 - sech(x))`. -/
theorem deriv_etaShape (x : ℝ) :
    deriv etaShape x = Real.sqrt (3 / 2) * (2 * sech x ^ 3 - sech x) :=
  (hasDerivAt_etaShape x).deriv

private lemma abs_etaShape_le (x : ℝ) : |etaShape x| ≤ 2 * sech x := by
  rw [etaShape_eq_tanh_mul_sech, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (Real.sech_nonneg x)]
  have hsq : Real.sqrt (3 / 2) ≤ 2 :=
    (Real.sqrt_le_sqrt (by norm_num)).trans_eq (Real.sqrt_sq (by norm_num))
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul hsq (Real.abs_tanh_le_one x) (abs_nonneg _) (by norm_num))
    (Real.sech_nonneg x)).trans_eq (by ring)

private lemma abs_deriv_etaShape_le (x : ℝ) :
    |deriv etaShape x| ≤ 2 * (2 * sech x ^ 3 + sech x) := by
  rw [deriv_etaShape, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsq : Real.sqrt (3 / 2) ≤ 2 :=
    (Real.sqrt_le_sqrt (by norm_num)).trans_eq (Real.sqrt_sq (by norm_num))
  have hs := Real.sech_nonneg x
  have hs3 := pow_nonneg hs 3
  exact mul_le_mul hsq (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) (by norm_num)

/-- Exact first derivative of the continuum scattering mode `η_q`. -/
theorem hasDerivAt_etaRad (q x : ℝ) :
    HasDerivAt (etaRad q)
      ((((3 * q ^ 2 * Real.tanh x + 6 * Real.tanh x * sech x ^ 2 : ℝ) : ℂ) +
        Complex.I * (q : ℂ) * ((2 - q ^ 2 - 6 * sech x ^ 2 : ℝ) : ℂ)) /
        (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ) *
        Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) x := by
  let N : ℂ := (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ)
  let P : ℝ → ℂ := fun y ↦ ((2 - q ^ 2 : ℝ) : ℂ) - ((3 * sech y ^ 2 : ℝ) : ℂ) -
    3 * Complex.I * (q : ℂ) * (Real.tanh y : ℂ)
  have heq : etaRad q = fun y : ℝ ↦
      N⁻¹ * (P y * Complex.exp (Complex.I * (q : ℂ) * (y : ℂ))) := by
    ext y; rw [etaRad_apply, (show 3 * Real.tanh y ^ 2 - q ^ 2 - 1 = 2 - q ^ 2 - 3 * sech y ^ 2 by
      linarith [Real.tanh_sq_add_sech_sq y])]
    simp only [N, P, div_eq_inv_mul, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat]; ring
  rw [heq]
  have h2 : HasDerivAt (fun y : ℝ ↦ ((3 * sech y ^ 2 : ℝ) : ℂ))
      (((-2 * Real.tanh x * sech x ^ 2 : ℝ) : ℂ) * 3) x := by
    convert (hasDerivAt_ofReal_sech_sq x).const_mul (3 : ℂ) using 1
    · ext y; simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
    · ring
  have hP : HasDerivAt P (-((-2 * Real.tanh x * sech x ^ 2 : ℝ) : ℂ) * 3 -
      3 * Complex.I * (q : ℂ) * ((sech x ^ 2 : ℝ) : ℂ)) x :=
    (((hasDerivAt_const x (((2 - q ^ 2 : ℝ) : ℂ))).fun_sub h2).fun_sub
      ((hasDerivAt_ofReal_tanh x).const_mul (3 * Complex.I * (q : ℂ)))).congr_deriv (by ring)
  refine (((hP.mul (hasDerivAt_cexp_I_mul q x)).const_mul N⁻¹)).congr_deriv ?_
  simp only [P, N, div_eq_inv_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_ofNat]
  ring_nf; simp only [Complex.I_sq]; ring

/-- Pointwise spatial derivative `η_q'(x)` of the continuum scattering mode. -/
theorem deriv_etaRad (q x : ℝ) :
    deriv (etaRad q) x =
      (((3 * q ^ 2 * Real.tanh x + 6 * Real.tanh x * sech x ^ 2 : ℝ) : ℂ) +
        Complex.I * (q : ℂ) * ((2 - q ^ 2 - 6 * sech x ^ 2 : ℝ) : ℂ)) /
        (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ) *
        Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) := (hasDerivAt_etaRad q x).deriv

/-- Smoothness (`ContDiff`) of `etaRad q` to any order. -/
theorem contDiff_etaRad (q : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (etaRad q) := by
  rw [etaRad_def]
  exact (((Complex.ofRealCLM.contDiff.comp (((contDiff_const.mul (Real.contDiff_tanh.pow 2)).sub
    contDiff_const).sub contDiff_const)).sub (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    Real.contDiff_tanh))).div_const _).mul (Complex.contDiff_exp.comp (contDiff_const.mul
    Complex.ofRealCLM.contDiff))

private lemma norm_etaRad_le_four (q x : ℝ) : ‖etaRad q x‖ ≤ 4 := by
  rw [etaRad_apply, norm_mul, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),
    show Complex.I * (q : ℂ) * (x : ℂ) = ((q * x : ℝ) : ℂ) * Complex.I by
      simp only [Complex.ofReal_mul]; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  refine div_le_of_le_mul₀ (Real.sqrt_nonneg _) (by norm_num) ?_
  have ht1 : Real.tanh x ^ 2 ≤ 1 := by
    nlinarith [Real.tanh_sq_add_sech_sq x, sq_nonneg (sech x)]
  have h1 : ‖((3 * Real.tanh x ^ 2 - q ^ 2 - 1 : ℝ) : ℂ)‖ ≤ q ^ 2 + 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> nlinarith [sq_nonneg q]
  have h2 : ‖3 * Complex.I * (q : ℂ) * (Real.tanh x : ℂ)‖ ≤ 3 * |q| := by
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_tanh_le_one x)
  have hq : q ^ 2 + 4 + 3 * |q| ≤ 4 * (q ^ 2 + 2) := by
    nlinarith [sq_nonneg (|q| - 1 / 2), sq_abs q]
  linarith [norm_sub_le ((3 * Real.tanh x ^ 2 - q ^ 2 - 1 : ℝ) : ℂ)
    (3 * Complex.I * (q : ℂ) * (Real.tanh x : ℂ)), sq_add_two_le_radNorm q]

private lemma norm_deriv_etaRad_le (q x : ℝ) : ‖deriv (etaRad q) x‖ ≤ |q| + 5 := by
  rw [deriv_etaRad, norm_mul, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),
    show Complex.I * (q : ℂ) * (x : ℂ) = ((q * x : ℝ) : ℂ) * Complex.I by
      simp only [Complex.ofReal_mul]; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  refine div_le_of_le_mul₀ (Real.sqrt_nonneg _) (by positivity) ?_
  have ht1 : |Real.tanh x| ≤ 1 := Real.abs_tanh_le_one x
  have hs0 : 0 ≤ sech x ^ 2 := sq_nonneg _
  have hs1 : sech x ^ 2 ≤ 1 := by
    nlinarith [Real.tanh_sq_add_sech_sq x, sq_nonneg (Real.tanh x)]
  have hre : ‖((3 * q ^ 2 * Real.tanh x + 6 * Real.tanh x * sech x ^ 2 : ℝ) : ℂ)‖ ≤
      3 * q ^ 2 + 6 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    have h1 : |3 * q ^ 2 * Real.tanh x| ≤ 3 * q ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]; exact mul_le_of_le_one_right (by positivity) ht1
    have h2 : |6 * Real.tanh x * sech x ^ 2| ≤ 6 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg hs0]; nlinarith
    constructor <;> linarith [abs_le.mp h1, abs_le.mp h2]
  have him : ‖Complex.I * (q : ℂ) * ((2 - q ^ 2 - 6 * sech x ^ 2 : ℝ) : ℂ)‖ ≤
      |q| * (q ^ 2 + 6) := by
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by nlinarith [sq_nonneg q], by nlinarith [sq_nonneg q]⟩) (abs_nonneg q)
  have hpoly : 3 * q ^ 2 + 6 + |q| * (q ^ 2 + 6) ≤ (|q| + 5) * (q ^ 2 + 2) := by
    have hsq : |q| ^ 2 = q ^ 2 := sq_abs q; nlinarith [sq_nonneg (|q| - 1), sq_nonneg |q|]
  linarith [norm_add_le ((3 * q ^ 2 * Real.tanh x + 6 * Real.tanh x * sech x ^ 2 : ℝ) : ℂ)
    (Complex.I * (q : ℂ) * ((2 - q ^ 2 - 6 * sech x ^ 2 : ℝ) : ℂ)),
    mul_le_mul_of_nonneg_left (sq_add_two_le_radNorm q) (by positivity : 0 ≤ |q| + 5)]

private lemma deriv_deriv_etaRad (q x : ℝ) :
    deriv (deriv (etaRad q)) x = ((-q ^ 2 - 6 * sech x ^ 2 : ℝ) : ℂ) * etaRad q x := by
  have heig := kinkLinearOpC_etaRad q x
  rw [kinkLinearOpC_apply, kinkLinearPotential_eq_four_sub_six_sech_sq, omegaRad_sq] at heig
  have hlin : deriv (deriv (etaRad q)) x = ((4 - 6 * sech x ^ 2 : ℝ) : ℂ) * etaRad q x -
      ((q ^ 2 + 4 : ℝ) : ℂ) * etaRad q x := by linear_combination -heig
  rw [hlin]; push_cast; ring

private lemma norm_deriv_deriv_etaRad_le (q x : ℝ) :
    ‖deriv (deriv (etaRad q)) x‖ ≤ 4 * (q ^ 2 + 6) := by
  rw [deriv_deriv_etaRad, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hs0 : 0 ≤ sech x ^ 2 := sq_nonneg _
  have hs1 : sech x ^ 2 ≤ 1 := by
    nlinarith [Real.tanh_sq_add_sech_sq x, sq_nonneg (Real.tanh x)]
  have h1 : |-q ^ 2 - 6 * sech x ^ 2| ≤ q ^ 2 + 6 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg q]
  calc |-q ^ 2 - 6 * sech x ^ 2| * ‖etaRad q x‖ ≤ (q ^ 2 + 6) * 4 :=
        mul_le_mul h1 (norm_etaRad_le_four q x) (norm_nonneg _) (by positivity)
    _ = 4 * (q ^ 2 + 6) := by ring

/-! ## Section 1: Translational Collective-Coordinate Ansatz and Kinetic Reduction -/

/-- Translational collective-coordinate ansatz `(5.1)` around a moving kink `ϕ_K(x - a(t))` with
internal shape coordinate `c_s(t)` and continuum radiation amplitudes `c_rad(t, q)`. -/
noncomputable def transAnsatz (a c_s : ℝ → ℝ) (c_rad : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  (kink (x - a t) : ℂ) + (c_s t * etaShape (x - a t) : ℂ) +
    ∫ q : ℝ, c_rad t q * etaRad q (x - a t)
theorem transAnsatz_def : transAnsatz = fun a c_s c_rad x t ↦ (kink (x - a t) : ℂ) +
    (c_s t * etaShape (x - a t) : ℂ) + ∫ q : ℝ, c_rad t q * etaRad q (x - a t) := by rfl
@[simp] theorem transAnsatz_apply (a c_s : ℝ → ℝ) (c_rad : ℝ → ℝ → ℂ) (x t : ℝ) :
    transAnsatz a c_s c_rad x t = (kink (x - a t) : ℂ) +
      (c_s t * etaShape (x - a t) : ℂ) + ∫ q : ℝ, c_rad t q * etaRad q (x - a t) := by rfl

theorem transAnsatz_eq_shift (a c_s : ℝ → ℝ) (c_rad : ℝ → ℝ → ℂ) (x t : ℝ) :
    transAnsatz a c_s c_rad x t = transAnsatz (fun _ ↦ 0) c_s c_rad (x - a t) t := by simp

/-- Reality condition `c_rad(t, -q) = conj(c_rad(t, q))` implies the translational ansatz
is real-valued at every space-time point. -/
theorem im_transAnsatz_eq_zero {a c_s : ℝ → ℝ} {c_rad : ℝ → ℝ → ℂ} {x t : ℝ}
    (hint : Integrable (fun q : ℝ ↦ c_rad t q * etaRad q (x - a t)))
    (hconj : ∀ q : ℝ, c_rad t (-q) = starRingEnd ℂ (c_rad t q)) :
    (transAnsatz a c_s c_rad x t).im = 0 := by
  have him : (∫ q : ℝ, c_rad t q * etaRad q (x - a t)).im =
      ∫ q : ℝ, (c_rad t q * etaRad q (x - a t)).im := by
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]
    simp only [Complex.imCLM_apply]
  rw [transAnsatz_apply, Complex.add_im, Complex.add_im, Complex.mul_im, Complex.ofReal_im,
    Complex.ofReal_im, Complex.ofReal_im, mul_zero, zero_mul, add_zero, zero_add, zero_add, him]
  refine integral_eq_zero_of_odd_real fun q ↦ ?_
  rw [show c_rad t (-q) * etaRad (-q) (x - a t) =
      starRingEnd ℂ (c_rad t q * etaRad q (x - a t)) by
    rw [hconj q, etaRad_neg_eq_conj, map_mul], Complex.conj_im]

/-- Pointwise spatial shift covariance of the `ϕ^4` static energy density. -/
theorem phi4StaticEnergyDensity_shift {F : ℝ → ℝ} (hF : Differentiable ℝ F) (a₀ x : ℝ) :
    phi4StaticEnergyDensity (fun y ↦ F (y - a₀)) x = phi4StaticEnergyDensity F (x - a₀) := by
  have hd : deriv (fun y ↦ F (y - a₀)) x = deriv F (x - a₀) := by
    simpa [Function.comp_def] using
      ((hF (x - a₀)).hasDerivAt.comp x ((hasDerivAt_id x).sub_const a₀)).deriv
  rw [phi4StaticEnergyDensity_apply, phi4StaticEnergyDensity_apply, hd]

/-- Spatial translation invariance of the total `ϕ^4` static energy functional. -/
theorem phi4StaticEnergy_shift {F : ℝ → ℝ} (hF : Differentiable ℝ F) (a₀ : ℝ) :
    phi4StaticEnergy (fun y ↦ F (y - a₀)) = phi4StaticEnergy F := by
  rw [phi4StaticEnergy_apply, phi4StaticEnergy_apply]
  simp_rw [phi4StaticEnergyDensity_shift hF a₀]
  exact MeasureTheory.integral_sub_right_eq_self (phi4StaticEnergyDensity F) a₀

/-- Spatial derivative of a shifted time-dependent field `Φ(x - a(t), t)`. -/
theorem hasDerivAt_shift_space {Φ : ℝ → ℝ → ℝ} {a : ℝ → ℝ}
    (hΦx : ∀ t, Differentiable ℝ (fun y ↦ Φ y t)) (x t : ℝ) :
    HasDerivAt (fun z : ℝ ↦ Φ (z - a t) t) (deriv (fun y ↦ Φ y t) (x - a t)) x := by
  simpa [Function.comp_def] using
    ((hΦx t (x - a t)).hasDerivAt.comp x ((hasDerivAt_id x).sub_const (a t)))

/-- Chain-rule time derivative `∂_t [Φ(x - a(t), t)] = -a'(t) ∂_y Φ(y, t) + ∂_t Φ(y, t)` at
`y = x - a(t)`. -/
theorem hasDerivAt_shift_time {Φ : ℝ → ℝ → ℝ} {a : ℝ → ℝ} {t : ℝ}
    (hΦ : ContDiff ℝ 1 (Function.uncurry Φ)) (ha : DifferentiableAt ℝ a t) (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Φ (x - a s) s)
      (-deriv a t * deriv (fun y ↦ Φ y t) (x - a t) + deriv (fun s ↦ Φ (x - a t) s) t) t := by
  let g : ℝ → ℝ × ℝ := fun s ↦ (x - a s, s)
  let p₁ : ℝ → ℝ × ℝ := fun y ↦ (y, t)
  let p₂ : ℝ → ℝ × ℝ := fun s ↦ (x - a t, s)
  have hg1 : HasDerivAt (fun s : ℝ ↦ x - a s) (-deriv a t) t := by
    simpa using (hasDerivAt_const t x).fun_sub ha.hasDerivAt
  have hg : HasDerivAt g (-deriv a t, 1) t := hg1.prodMk (hasDerivAt_id t)
  have hΦf : HasFDerivAt (Function.uncurry Φ)
      (fderiv ℝ (Function.uncurry Φ) (x - a t, t)) (x - a t, t) :=
    (hΦ.differentiable (by decide) (x - a t, t)).hasFDerivAt
  have hfst : deriv (fun y : ℝ ↦ Φ y t) (x - a t) =
      fderiv ℝ (Function.uncurry Φ) (x - a t, t) (1, 0) :=
    (show HasDerivAt ((Function.uncurry Φ) ∘ p₁) _ (x - a t) from
      hΦf.comp_hasDerivAt (x - a t) ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))).deriv
  have hsnd : deriv (fun s : ℝ ↦ Φ (x - a t) s) t =
      fderiv ℝ (Function.uncurry Φ) (x - a t, t) (0, 1) :=
    (show HasDerivAt ((Function.uncurry Φ) ∘ p₂) _ t from
      hΦf.comp_hasDerivAt t ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))).deriv
  have hlin : fderiv ℝ (Function.uncurry Φ) (x - a t, t) (-deriv a t, 1) =
      -deriv a t * deriv (fun y ↦ Φ y t) (x - a t) + deriv (fun s ↦ Φ (x - a t) s) t := by
    have hv : (-deriv a t, (1 : ℝ)) = (-deriv a t) • (1, 0) + (1 : ℝ) • (0, 1) := by ext <;> simp
    rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, one_mul, ← hfst, ← hsnd]
  have hcomp : HasDerivAt ((Function.uncurry Φ) ∘ g)
      (fderiv ℝ (Function.uncurry Φ) (x - a t, t) (-deriv a t, 1)) t :=
    hΦf.comp_hasDerivAt (f := g) t hg
  simpa [Function.comp_def, g, hlin] using hcomp

/-- Exact `ϕ^4` Lagrangian density of a shifted profile `Φ(x - a(t), t)`. -/
theorem phi4LagrangianDensity_shift {Φ : ℝ → ℝ → ℝ} {a : ℝ → ℝ} {t : ℝ}
    (hΦ : ContDiff ℝ 1 (Function.uncurry Φ)) (ha : DifferentiableAt ℝ a t) (x : ℝ) :
    phi4LagrangianDensity (fun z s ↦ Φ (z - a s) s) x t =
      1 / 2 * (deriv (fun s ↦ Φ (x - a t) s) t) ^ 2 +
        (1 / 2 * deriv a t ^ 2 * (deriv (fun y ↦ Φ y t) (x - a t)) ^ 2 -
          deriv a t * deriv (fun y ↦ Φ y t) (x - a t) * deriv (fun s ↦ Φ (x - a t) s) t) -
        phi4StaticEnergyDensity (fun y ↦ Φ y t) (x - a t) := by
  have hΦx : ∀ s, Differentiable ℝ (fun y ↦ Φ y s) := fun s ↦
    (hΦ.comp (contDiff_id.prodMk (contDiff_const (c := s)))).differentiable (by decide)
  rw [phi4LagrangianDensity_apply, phi4StaticEnergyDensity_apply,
    (hasDerivAt_shift_space (a := a) hΦx x t).deriv,
    (hasDerivAt_shift_time hΦ ha x).deriv]; ring

/-- Orthogonality of the kink derivative `ϕ_K'(x) = sech(x)^2` to the shape mode `η_s(x)`. -/
theorem integral_deriv_kink_mul_etaShape : (∫ x : ℝ, deriv kink x * etaShape x) = 0 :=
  integral_eq_zero_of_odd_real fun x ↦ by
    rw [deriv_kink, deriv_kink, Real.sech_neg, etaShape_neg]; ring

/-- Orthogonality of `ϕ_K'(x) = sech(x)^2` to every continuum radiation mode `η_q(x)`. -/
theorem integral_deriv_kink_mul_etaRad (q : ℝ) :
    (∫ x : ℝ, Complex.ofReal (deriv kink x) * etaRad q x) = 0 := by
  have heq : (fun x : ℝ ↦ Complex.ofReal (deriv kink x) * etaRad q x) = fun x : ℝ ↦
      ((Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ))⁻¹ *
        (((2 - q ^ 2 : ℝ) : ℂ) *
            (((sech x ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) +
          (-3 : ℂ) * (((sech x ^ 4 : ℝ) : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) +
          (-3 * Complex.I * (q : ℂ)) * ((Real.tanh x : ℂ) * ((sech x ^ 2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) +
          (0 : ℂ) * ((Real.tanh x : ℂ) * ((sech x ^ 4 : ℝ) : ℂ) *
            Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)))) := by
    ext x; rw [deriv_kink, etaRad_apply, div_eq_inv_mul,
      (show 3 * Real.tanh x ^ 2 - q ^ 2 - 1 = 2 - q ^ 2 - 3 * sech x ^ 2 by
        linarith [Real.tanh_sq_add_sech_sq x])]
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
    ring
  rw [heq, integral_const_mul]
  rcases eq_or_ne q 0 with rfl | hq
  · have hfn : (fun x : ℝ ↦ ((2 - (0 : ℝ) ^ 2 : ℝ) : ℂ) *
          (((sech x ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * (x : ℂ))) +
        (-3 : ℂ) * (((sech x ^ 4 : ℝ) : ℂ) * Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * (x : ℂ))) +
        (-3 * Complex.I * ((0 : ℝ) : ℂ)) * ((Real.tanh x : ℂ) * ((sech x ^ 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * (x : ℂ))) +
        (0 : ℂ) * ((Real.tanh x : ℂ) * ((sech x ^ 4 : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((0 : ℝ) : ℂ) * (x : ℂ)))) =
        fun x : ℝ ↦ Complex.ofRealCLM (2 * sech x ^ 2 - 3 * sech x ^ 4) := by
      ext x; simp only [Complex.ofRealCLM_apply]; norm_num; ring
    have hi2 : Integrable (fun x : ℝ ↦ sech x ^ 2) := integrable_sech_pow (by decide : 1 ≤ 2)
    have hi4 : Integrable (fun x : ℝ ↦ sech x ^ 4) := integrable_sech_pow (by decide : 1 ≤ 4)
    have hint : Integrable (fun x : ℝ ↦ 2 * sech x ^ 2 - 3 * sech x ^ 4) :=
      (hi2.const_mul 2).sub (hi4.const_mul 3)
    rw [hfn, Complex.ofRealCLM.integral_comp_comm hint, Complex.ofRealCLM_apply,
      integral_sub (hi2.const_mul 2) (hi4.const_mul 3),
      integral_const_mul, integral_const_mul, integral_sq_sech, integral_sech_pow_four]; norm_num
  · rw [integral_sech24_combo_cexp hq]
    simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_ofNat]; ring_nf; simp only [Complex.I_sq]; ring

/-- Vanishing self-derivative overlap `∫ η_s'(x) η_s(x) dx = 0` by oddness. -/
theorem integral_deriv_etaShape_mul_etaShape : (∫ x : ℝ, deriv etaShape x * etaShape x) = 0 :=
  integral_eq_zero_of_odd_real fun x ↦ by
    rw [deriv_etaShape, deriv_etaShape, Real.sech_neg, etaShape_neg]; ring

/-- Translational kinetic integrand `(5.2)` in terms of
the collective coordinates and their time derivatives. -/
noncomputable def transKineticDensity (a_dot c_s c_s_dot : ℝ)
    (c_rad c_rad_dot : ℝ → ℂ) (x : ℝ) : ℂ :=
  let R := ∫ q : ℝ, c_rad q * deriv (etaRad q) x
  let Rd := ∫ q : ℝ, c_rad_dot q * etaRad q x
  (1 / 2 : ℂ) * (((a_dot : ℂ) ^ 2) * ((Complex.ofReal (deriv kink x) ^ 2 +
      (c_s : ℂ) ^ 2 * Complex.ofReal (deriv etaShape x) ^ 2 + R ^ 2) +
    2 * Complex.ofReal (deriv kink x) * (c_s : ℂ) * Complex.ofReal (deriv etaShape x) +
    2 * Complex.ofReal (deriv kink x) * R +
    2 * (c_s : ℂ) * Complex.ofReal (deriv etaShape x) * R) -
    (a_dot : ℂ) * (2 * (c_s_dot : ℂ) * (etaShape x : ℂ) * R +
      2 * (c_s : ℂ) * Complex.ofReal (deriv etaShape x) * Rd + 2 * R * Rd))
theorem transKineticDensity_def : transKineticDensity = fun (a_dot c_s c_s_dot : ℝ)
    (c_rad c_rad_dot : ℝ → ℂ) (x : ℝ) ↦
  let R := ∫ q : ℝ, c_rad q * deriv (etaRad q) x
  let Rd := ∫ q : ℝ, c_rad_dot q * etaRad q x
  (1 / 2 : ℂ) * (((a_dot : ℂ) ^ 2) * ((Complex.ofReal (deriv kink x) ^ 2 +
      (c_s : ℂ) ^ 2 * Complex.ofReal (deriv etaShape x) ^ 2 + R ^ 2) +
    2 * Complex.ofReal (deriv kink x) * (c_s : ℂ) * Complex.ofReal (deriv etaShape x) +
    2 * Complex.ofReal (deriv kink x) * R +
    2 * (c_s : ℂ) * Complex.ofReal (deriv etaShape x) * R) -
    (a_dot : ℂ) * (2 * (c_s_dot : ℂ) * (etaShape x : ℂ) * R +
      2 * (c_s : ℂ) * Complex.ofReal (deriv etaShape x) * Rd + 2 * R * Rd)) := by rfl
@[simp] theorem transKineticDensity_apply (a_dot c_s c_s_dot : ℝ)
    (c_rad c_rad_dot : ℝ → ℂ) (x : ℝ) : transKineticDensity a_dot c_s c_s_dot c_rad c_rad_dot x =
  (1 / 2 : ℂ) * (((a_dot : ℂ) ^ 2) * ((Complex.ofReal (deriv kink x) ^ 2 +
      (c_s : ℂ) ^ 2 * Complex.ofReal (deriv etaShape x) ^ 2 +
      (∫ q : ℝ, c_rad q * deriv (etaRad q) x) ^ 2) +
    2 * Complex.ofReal (deriv kink x) * (c_s : ℂ) * Complex.ofReal (deriv etaShape x) +
    2 * Complex.ofReal (deriv kink x) * (∫ q : ℝ, c_rad q * deriv (etaRad q) x) +
    2 * (c_s : ℂ) * Complex.ofReal (deriv etaShape x) * (∫ q : ℝ, c_rad q * deriv (etaRad q) x)) -
    (a_dot : ℂ) * (2 * (c_s_dot : ℂ) * (etaShape x : ℂ) * (∫ q : ℝ, c_rad q * deriv (etaRad q) x) +
      2 * (c_s : ℂ) * Complex.ofReal (deriv etaShape x) * (∫ q : ℝ, c_rad_dot q * etaRad q x) +
      2 * (∫ q' : ℝ, c_rad q' * deriv (etaRad q') x) *
        (∫ q : ℝ, c_rad_dot q * etaRad q x))) := by rfl

private lemma continuous_etaRad_prod : Continuous (fun p : ℝ × ℝ ↦ etaRad p.2 p.1) := by
  have ht : Continuous (fun p : ℝ × ℝ ↦ Real.tanh p.1) := Real.continuous_tanh.comp continuous_fst
  have hr : Continuous (fun p : ℝ × ℝ ↦ ((3 * Real.tanh p.1 ^ 2 - p.2 ^ 2 - 1 : ℝ) : ℂ) -
      3 * Complex.I * (p.2 : ℂ) * (Real.tanh p.1 : ℂ)) :=
    (Complex.continuous_ofReal.comp (((ht.pow 2).const_mul 3).sub (continuous_snd.pow 2) |>.sub
      continuous_const)).sub ((continuous_const.mul (Complex.continuous_ofReal.comp
        continuous_snd)).mul (Complex.continuous_ofReal.comp ht))
  have hd : Continuous (fun p : ℝ × ℝ ↦ (Real.sqrt ((p.2 ^ 2 + 1) * (p.2 ^ 2 + 4)) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (((continuous_snd.pow 2).add
      continuous_const).mul ((continuous_snd.pow 2).add continuous_const)))
  have he : Continuous (fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * (p.2 : ℂ) * (p.1 : ℂ))) :=
    Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp
      continuous_snd)).mul (Complex.continuous_ofReal.comp continuous_fst))
  exact ((hr.div hd fun p ↦ Complex.ofReal_ne_zero.mpr (radNorm_ne_zero p.2)).mul he).congr
    fun p ↦ by dsimp only [Pi.mul_apply, Pi.div_apply]; rw [etaRad_apply]

/-- Exact kinetic difference `1/2 ∫ (-a' Φ_y + Φ_t)^2 dx - 1/2 ∫ Φ_t^2 dx` reduces to the
integral of `transKineticDensity` `(5.2)` upon eliminating the three vanishing zero-mode
orthogonality cross terms. -/
theorem integral_transKinetic_reduction (a_dot c_s c_s_dot : ℝ) (c_rad c_rad_dot : ℝ → ℂ)
    (h_int_td : Integrable (transKineticDensity a_dot c_s c_s_dot c_rad c_rad_dot))
    (hc_rad_dot : Integrable c_rad_dot) :
    (∫ x : ℝ, ((1 / 2 : ℂ) * (-(a_dot : ℂ) * (Complex.ofReal (deriv kink x) +
          (c_s : ℂ) * Complex.ofReal (deriv etaShape x) + ∫ q : ℝ, c_rad q * deriv (etaRad q) x) +
          ((c_s_dot : ℂ) * (etaShape x : ℂ) + ∫ q : ℝ, c_rad_dot q * etaRad q x)) ^ 2 -
        (1 / 2 : ℂ) *
          ((c_s_dot : ℂ) * (etaShape x : ℂ) + ∫ q : ℝ, c_rad_dot q * etaRad q x) ^ 2)) =
      ∫ x : ℝ, transKineticDensity a_dot c_s c_s_dot c_rad c_rad_dot x := by
  let K : ℝ → ℂ := fun x ↦ Complex.ofReal (deriv kink x)
  let S : ℝ → ℂ := fun x ↦ (etaShape x : ℂ)
  let Sd : ℝ → ℂ := fun x ↦ Complex.ofReal (deriv etaShape x)
  let R : ℝ → ℂ := fun x ↦ ∫ q : ℝ, c_rad q * deriv (etaRad q) x
  let Rd : ℝ → ℂ := fun x ↦ ∫ q : ℝ, c_rad_dot q * etaRad q x
  let r₁ : ℝ → ℂ := fun x ↦ (a_dot : ℂ) * (c_s_dot : ℂ) * (K x * S x)
  let r₂ : ℝ → ℂ := fun x ↦ (a_dot : ℂ) * (K x * Rd x)
  let r₃ : ℝ → ℂ := fun x ↦ (a_dot : ℂ) * (c_s : ℂ) * (c_s_dot : ℂ) * (Sd x * S x)
  have hpoint : ∀ x : ℝ, ((1 / 2 : ℂ) * (-(a_dot : ℂ) * (K x + (c_s : ℂ) * Sd x + R x) +
        ((c_s_dot : ℂ) * S x + Rd x)) ^ 2 - (1 / 2 : ℂ) * ((c_s_dot : ℂ) * S x + Rd x) ^ 2) =
      transKineticDensity a_dot c_s c_s_dot c_rad c_rad_dot x -
        ((r₁ x + r₂ x) + r₃ x) := fun x ↦ by
    rw [transKineticDensity_apply]; dsimp only [K, S, Sd, R, Rd, r₁, r₂, r₃]; ring
  have hKS_r : Integrable (fun x : ℝ ↦ deriv kink x * etaShape x) := by
    rw [show (fun x ↦ deriv kink x * etaShape x) = fun x ↦ Real.sqrt (3 / 2) *
      (Real.tanh x * sech x ^ 3) by ext x; rw [deriv_kink, etaShape_eq_tanh_mul_sech]; ring]
    exact (integrable_tanh_mul_sech_pow (by decide : 1 ≤ 3)).const_mul _
  have hSdS_r : Integrable (fun x : ℝ ↦ deriv etaShape x * etaShape x) := by
    have hsq : Real.sqrt (3 / 2) * Real.sqrt (3 / 2) = 3 / 2 := Real.mul_self_sqrt (by norm_num)
    rw [show (fun x ↦ deriv etaShape x * etaShape x) = fun x ↦ (3 / 2 : ℝ) *
        (2 * (Real.tanh x * sech x ^ 4) - Real.tanh x * sech x ^ 2) by
      ext x; rw [deriv_etaShape, etaShape_eq_tanh_mul_sech]; linear_combination
        (2 * (Real.tanh x * sech x ^ 4) - Real.tanh x * sech x ^ 2) * hsq]
    exact (((integrable_tanh_mul_sech_pow (by decide : 1 ≤ 4)).const_mul 2).sub
      (integrable_tanh_mul_sech_pow (by decide : 1 ≤ 2))).const_mul (3 / 2 : ℝ)
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ K p.1 * (c_rad_dot p.2 * etaRad p.2 p.1))
      (volume.prod volume) := by
    have hK_c : Continuous K := Complex.continuous_ofReal.comp
      ((Real.continuous_sech.pow 2).congr fun x ↦ (deriv_kink x).symm)
    refine (((integrable_sech_pow (by decide : 1 ≤ 2)).const_mul 4).mul_prod
        hc_rad_dot.norm).mono'
      (((hK_c.comp continuous_fst).aestronglyMeasurable).mul
        ((hc_rad_dot.aestronglyMeasurable.comp_snd).mul
          continuous_etaRad_prod.aestronglyMeasurable)) (Filter.Eventually.of_forall fun p ↦ ?_)
    have hKp : ‖K p.1‖ = sech p.1 ^ 2 := by
      dsimp only [K]; rw [deriv_kink, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    rw [norm_mul, norm_mul, hKp]
    calc sech p.1 ^ 2 * (‖c_rad_dot p.2‖ * ‖etaRad p.2 p.1‖) ≤
          sech p.1 ^ 2 * (‖c_rad_dot p.2‖ * 4) := by gcongr; exact norm_etaRad_le_four p.2 p.1
      _ = 4 * sech p.1 ^ 2 * ‖c_rad_dot p.2‖ := by ring
  have hKRd_eq : (fun x : ℝ ↦ K x * Rd x) = fun x : ℝ ↦ ∫ q : ℝ, K x * (c_rad_dot q *
      etaRad q x) := by ext x; dsimp only [Rd]; rw [integral_const_mul]
  have hr₁ : Integrable r₁ := by
    simpa [r₁, K, S] using (Complex.ofRealCLM.integrable_comp hKS_r).const_mul _
  have hr₂ : Integrable r₂ :=
    (by rw [hKRd_eq]; exact hprod_int.integral_prod_left :
      Integrable (fun x ↦ K x * Rd x)).const_mul _
  have hr₃ : Integrable r₃ := by
    simpa [r₃, Sd, S] using (Complex.ofRealCLM.integrable_comp hSdS_r).const_mul _
  have h12 : Integrable (fun x : ℝ ↦ r₁ x + r₂ x) := hr₁.add hr₂
  have hRem_int : Integrable (fun x : ℝ ↦ (r₁ x + r₂ x) + r₃ x) := h12.add hr₃
  have hRem_zero : (∫ x : ℝ, (r₁ x + r₂ x) + r₃ x) = 0 := by
    rw [integral_add h12 hr₃, integral_add hr₁ hr₂]
    have h1 : (∫ x : ℝ, r₁ x) = 0 := by
      dsimp only [r₁]; rw [integral_const_mul, show (fun x ↦ K x * S x) = fun x ↦
          Complex.ofRealCLM (deriv kink x * etaShape x) by ext x; simp [K, S],
        Complex.ofRealCLM.integral_comp_comm hKS_r, Complex.ofRealCLM_apply,
        integral_deriv_kink_mul_etaShape, Complex.ofReal_zero, mul_zero]
    have h2 : (∫ x : ℝ, r₂ x) = 0 := by
      dsimp only [r₂]; rw [integral_const_mul, hKRd_eq, MeasureTheory.integral_integral_swap
        hprod_int, show (fun q ↦ ∫ x, K x * (c_rad_dot q * etaRad q x)) = fun _ ↦ 0 by
          ext q; rw [show (fun x ↦ K x * (c_rad_dot q * etaRad q x)) =
            fun x ↦ c_rad_dot q * (K x * etaRad q x) by ext x; ring, integral_const_mul,
            integral_deriv_kink_mul_etaRad q, mul_zero], integral_zero, mul_zero]
    have h3 : (∫ x : ℝ, r₃ x) = 0 := by
      dsimp only [r₃]; rw [integral_const_mul, show (fun x ↦ Sd x * S x) = fun x ↦
          Complex.ofRealCLM (deriv etaShape x * etaShape x) by ext x; simp [Sd, S],
        Complex.ofRealCLM.integral_comp_comm hSdS_r, Complex.ofRealCLM_apply,
        integral_deriv_etaShape_mul_etaShape, Complex.ofReal_zero, mul_zero]
    rw [h1, h2, h3]; ring
  rw [funext hpoint, integral_sub h_int_td hRem_int, hRem_zero, sub_zero]

/-! ## Section 2: Exact Mode Coupling Functions and Overlap Integrals -/

/-- Cubic shape–radiation coupling kernel `f_s(q)` `(5.4)` in the effective Lagrangian, extended
continuously by `0` at `q = 0`. -/
noncomputable def transCouplingFS (q : ℝ) : ℂ :=
  if q = 0 then 0
  else -(3 * Complex.I * (Real.pi : ℂ) / 16) * (Real.sqrt ((q ^ 2 + 4) / (q ^ 2 + 1)) : ℂ) *
    ((q ^ 2 * (q ^ 2 - 2) / Real.sinh (Real.pi * q / 2) : ℝ) : ℂ)
theorem transCouplingFS_def : transCouplingFS = fun q ↦
    if q = 0 then 0
    else -(3 * Complex.I * (Real.pi : ℂ) / 16) * (Real.sqrt ((q ^ 2 + 4) / (q ^ 2 + 1)) : ℂ) *
      ((q ^ 2 * (q ^ 2 - 2) / Real.sinh (Real.pi * q / 2) : ℝ) : ℂ) := by rfl
@[simp] theorem transCouplingFS_apply (q : ℝ) : transCouplingFS q =
    if q = 0 then 0
    else -(3 * Complex.I * (Real.pi : ℂ) / 16) * (Real.sqrt ((q ^ 2 + 4) / (q ^ 2 + 1)) : ℂ) *
      ((q ^ 2 * (q ^ 2 - 2) / Real.sinh (Real.pi * q / 2) : ℝ) : ℂ) := by rfl

theorem transCouplingFS_apply_of_ne_zero {q : ℝ} (hq : q ≠ 0) : transCouplingFS q =
    -(3 * Complex.I * (Real.pi : ℂ) / 16) * (Real.sqrt ((q ^ 2 + 4) / (q ^ 2 + 1)) : ℂ) *
      ((q ^ 2 * (q ^ 2 - 2) / Real.sinh (Real.pi * q / 2) : ℝ) : ℂ) := by
  rw [transCouplingFS_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hq

/-- Shape–radiation derivative coupling kernel `f_{as}(q)` `(5.5)` in the translational kinetic
term. -/
noncomputable def couplingFAS (q : ℝ) : ℝ := -(Real.pi / 4) * Real.sqrt (3 / 2) *
  Real.sqrt ((q ^ 2 + 1) / (q ^ 2 + 4)) * (q ^ 2 + 3) / Real.cosh (Real.pi * q / 2)
theorem couplingFAS_def : couplingFAS = fun q ↦ -(Real.pi / 4) * Real.sqrt (3 / 2) *
    Real.sqrt ((q ^ 2 + 1) / (q ^ 2 + 4)) * (q ^ 2 + 3) / Real.cosh (Real.pi * q / 2) := by rfl
@[simp] theorem couplingFAS_apply (q : ℝ) : couplingFAS q = -(Real.pi / 4) * Real.sqrt (3 / 2) *
    Real.sqrt ((q ^ 2 + 1) / (q ^ 2 + 4)) * (q ^ 2 + 3) / Real.cosh (Real.pi * q / 2) := by rfl

/-- Kink–radiation derivative coupling kernel `f_{aa}(q)` `(5.6)` in the translational kinetic
term, extended continuously by `0` at `q = 0`. -/
noncomputable def couplingFAA (q : ℝ) : ℂ :=
  if q = 0 then 0
  else -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * (Real.sqrt ((q ^ 2 + 4) / (q ^ 2 + 1)) : ℂ) *
    ((q ^ 2 / Real.sinh (Real.pi * q / 2) : ℝ) : ℂ)
theorem couplingFAA_def : couplingFAA = fun q ↦
    if q = 0 then 0
    else -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * (Real.sqrt ((q ^ 2 + 4) / (q ^ 2 + 1)) : ℂ) *
      ((q ^ 2 / Real.sinh (Real.pi * q / 2) : ℝ) : ℂ) := by rfl
@[simp] theorem couplingFAA_apply (q : ℝ) : couplingFAA q =
    if q = 0 then 0
    else -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * (Real.sqrt ((q ^ 2 + 4) / (q ^ 2 + 1)) : ℂ) *
      ((q ^ 2 / Real.sinh (Real.pi * q / 2) : ℝ) : ℂ) := by rfl

theorem couplingFAA_apply_of_ne_zero {q : ℝ} (hq : q ≠ 0) : couplingFAA q =
    -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * (Real.sqrt ((q ^ 2 + 4) / (q ^ 2 + 1)) : ℂ) *
      ((q ^ 2 / Real.sinh (Real.pi * q / 2) : ℝ) : ℂ) := by
  rw [couplingFAA_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hq

/-- Regular part of the radiation–radiation derivative coupling kernel `f_a(q, q')` `(5.7)`,
defined on the removable-singularity diagonal `q + q' = 0` by its continuous limit
`6 i q (q^2 + 2) / ((q^2 + 1)(q^2 + 4))`. -/
noncomputable def couplingFAReg (q q' : ℝ) : ℂ :=
  if q + q' = 0 then
    6 * Complex.I * (q : ℂ) * ((q ^ 2 + 2 : ℝ) : ℂ) /
      (((q ^ 2 + 1) * (q ^ 2 + 4) : ℝ) : ℂ)
  else
    (3 * Complex.I * (Real.pi : ℂ) / 4) * ((4 + q ^ 2 + q' ^ 2 : ℝ) : ℂ) /
      (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) * Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4)) : ℝ) *
      (((q ^ 2 - q' ^ 2) / Real.sinh (Real.pi / 2 * (q + q')) : ℝ) : ℂ)
theorem couplingFAReg_def : couplingFAReg = fun (q q' : ℝ) ↦
    if q + q' = 0 then
      6 * Complex.I * (q : ℂ) * ((q ^ 2 + 2 : ℝ) : ℂ) /
        (((q ^ 2 + 1) * (q ^ 2 + 4) : ℝ) : ℂ)
    else
      (3 * Complex.I * (Real.pi : ℂ) / 4) * ((4 + q ^ 2 + q' ^ 2 : ℝ) : ℂ) /
        (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) * Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4)) : ℝ) *
        (((q ^ 2 - q' ^ 2) / Real.sinh (Real.pi / 2 * (q + q')) : ℝ) : ℂ) := by rfl
@[simp] theorem couplingFAReg_apply (q q' : ℝ) : couplingFAReg q q' =
    if q + q' = 0 then
      6 * Complex.I * (q : ℂ) * ((q ^ 2 + 2 : ℝ) : ℂ) /
        (((q ^ 2 + 1) * (q ^ 2 + 4) : ℝ) : ℂ)
    else
      (3 * Complex.I * (Real.pi : ℂ) / 4) * ((4 + q ^ 2 + q' ^ 2 : ℝ) : ℂ) /
        (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) * Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4)) : ℝ) *
        (((q ^ 2 - q' ^ 2) / Real.sinh (Real.pi / 2 * (q + q')) : ℝ) : ℂ) := by rfl

theorem couplingFAReg_apply_of_add_ne_zero {q q' : ℝ} (h : q + q' ≠ 0) : couplingFAReg q q' =
    (3 * Complex.I * (Real.pi : ℂ) / 4) * ((4 + q ^ 2 + q' ^ 2 : ℝ) : ℂ) /
      (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) * Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4)) : ℝ) *
      (((q ^ 2 - q' ^ 2) / Real.sinh (Real.pi / 2 * (q + q')) : ℝ) : ℂ) := by
  rw [couplingFAReg_apply]; exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 h

theorem couplingFAReg_neg_self (q : ℝ) : couplingFAReg q (-q) =
    6 * Complex.I * (q : ℂ) * ((q ^ 2 + 2 : ℝ) : ℂ) /
      (((q ^ 2 + 1) * (q ^ 2 + 4) : ℝ) : ℂ) := by
  rw [couplingFAReg_apply]; exact ite_eq_left_iff.mpr fun h ↦ absurd (add_neg_cancel q) h

/-- Unsimplified pre-delta coefficient in the singular part of `f_a(q, q')` `(5.7)`. -/
noncomputable def couplingFADeltaRaw (q q' : ℝ) : ℂ := -2 * Complex.I * (Real.pi : ℂ) * (q' : ℂ) *
  ((4 - 9 * q * q' - 2 * q ^ 2 - 2 * q' ^ 2 + q ^ 2 * q' ^ 2 : ℝ) : ℂ) /
  (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) * Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4)) : ℝ)
theorem couplingFADeltaRaw_def : couplingFADeltaRaw = fun (q q' : ℝ) ↦
    -2 * Complex.I * (Real.pi : ℂ) * (q' : ℂ) *
      ((4 - 9 * q * q' - 2 * q ^ 2 - 2 * q' ^ 2 + q ^ 2 * q' ^ 2 : ℝ) : ℂ) /
      (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) * Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4)) : ℝ) := by
  rfl
@[simp] theorem couplingFADeltaRaw_apply (q q' : ℝ) : couplingFADeltaRaw q q' =
    -2 * Complex.I * (Real.pi : ℂ) * (q' : ℂ) *
      ((4 - 9 * q * q' - 2 * q ^ 2 - 2 * q' ^ 2 + q ^ 2 * q' ^ 2 : ℝ) : ℂ) /
      (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) * Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4)) : ℝ) := by
  rfl

/-- Simplified coefficient `-2 i π q'` of `δ(q + q')` in `f_a(q, q')` `(5.7)`. -/
noncomputable def couplingFADeltaCoeff (q' : ℝ) : ℂ := -2 * Complex.I * (Real.pi : ℂ) * (q' : ℂ)
theorem couplingFADeltaCoeff_def :
    couplingFADeltaCoeff = fun (q' : ℝ) ↦ -2 * Complex.I * (Real.pi : ℂ) * (q' : ℂ) := by rfl
@[simp] theorem couplingFADeltaCoeff_apply (q' : ℝ) :
    couplingFADeltaCoeff q' = -2 * Complex.I * (Real.pi : ℂ) * (q' : ℂ) := by rfl

/-- Cubic shape–radiation–radiation potential coupling kernel `f_{sq}(q, q')` `(5.8)`. -/
noncomputable def transCouplingFSQ (q q' : ℝ) : ℝ := -(3 * Real.pi / 8) * Real.sqrt (3 / 2) *
  (17 + 17 * q ^ 2 + 17 * q' ^ 2 + 10 * q ^ 2 * q' ^ 2 - q ^ 4 - q' ^ 4 + q ^ 2 * q' ^ 4 +
    q ^ 4 * q' ^ 2 - q ^ 6 - q' ^ 6) /
  (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) * Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4)) *
    Real.cosh (Real.pi / 2 * (q + q')))
theorem transCouplingFSQ_def : transCouplingFSQ = fun q q' ↦
    -(3 * Real.pi / 8) * Real.sqrt (3 / 2) *
      (17 + 17 * q ^ 2 + 17 * q' ^ 2 + 10 * q ^ 2 * q' ^ 2 - q ^ 4 - q' ^ 4 + q ^ 2 * q' ^ 4 +
        q ^ 4 * q' ^ 2 - q ^ 6 - q' ^ 6) /
      (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) * Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4)) *
        Real.cosh (Real.pi / 2 * (q + q'))) := by rfl
@[simp] theorem transCouplingFSQ_apply (q q' : ℝ) : transCouplingFSQ q q' =
    -(3 * Real.pi / 8) * Real.sqrt (3 / 2) *
      (17 + 17 * q ^ 2 + 17 * q' ^ 2 + 10 * q ^ 2 * q' ^ 2 - q ^ 4 - q' ^ 4 + q ^ 2 * q' ^ 4 +
        q ^ 4 * q' ^ 2 - q ^ 6 - q' ^ 6) /
      (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) * Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4)) *
        Real.cosh (Real.pi / 2 * (q + q'))) := by rfl

/-! ### Parity, Conjugation, and Symmetry Properties of Couplings -/

theorem transCouplingFS_zero : transCouplingFS 0 = 0 := by simp
theorem transCouplingFS_neg (q : ℝ) :
    transCouplingFS (-q) = starRingEnd ℂ (transCouplingFS q) := by
  by_cases hq : q = 0
  · subst hq; simp
  · have hnq : -q ≠ 0 := neg_ne_zero.mpr hq
    have hsh : Real.sinh (Real.pi * (-q) / 2) = -Real.sinh (Real.pi * q / 2) := by
      rw [show Real.pi * (-q) / 2 = -(Real.pi * q / 2) by ring, Real.sinh_neg]
    rw [transCouplingFS_apply_of_ne_zero hnq, transCouplingFS_apply_of_ne_zero hq]
    simp only [neg_sq, hsh, div_neg, Complex.ofReal_neg, map_mul, map_neg, map_div₀,
      Complex.conj_I, Complex.conj_ofReal, map_ofNat]; ring

theorem couplingFAS_neg (q : ℝ) : couplingFAS (-q) = couplingFAS q := by
  simp only [couplingFAS_apply, neg_sq,
    (show Real.cosh (Real.pi * (-q) / 2) = Real.cosh (Real.pi * q / 2) by
      rw [show Real.pi * (-q) / 2 = -(Real.pi * q / 2) by ring, Real.cosh_neg])]

theorem couplingFAA_zero : couplingFAA 0 = 0 := by simp
theorem couplingFAA_neg (q : ℝ) : couplingFAA (-q) = starRingEnd ℂ (couplingFAA q) := by
  by_cases hq : q = 0
  · subst hq; simp
  · have hnq : -q ≠ 0 := neg_ne_zero.mpr hq
    have hsh : Real.sinh (Real.pi * (-q) / 2) = -Real.sinh (Real.pi * q / 2) := by
      rw [show Real.pi * (-q) / 2 = -(Real.pi * q / 2) by ring, Real.sinh_neg]
    rw [couplingFAA_apply_of_ne_zero hnq, couplingFAA_apply_of_ne_zero hq]
    simp only [neg_sq, hsh, div_neg, Complex.ofReal_neg, map_mul, map_neg,
      Complex.conj_I, Complex.conj_ofReal]; ring

theorem couplingFAReg_swap (q q' : ℝ) : couplingFAReg q' q = -couplingFAReg q q' := by
  by_cases h : q + q' = 0
  · have hq' : q' = -q := by linarith
    subst hq'
    rw [couplingFAReg_apply, couplingFAReg_neg_self]
    rw [ite_eq_left_iff.mpr fun h0 ↦ absurd (neg_add_cancel q) h0]
    simp only [neg_sq, Complex.ofReal_neg]; ring
  · have h' : q' + q ≠ 0 := by rwa [add_comm]
    rw [couplingFAReg_apply_of_add_ne_zero h', couplingFAReg_apply_of_add_ne_zero h,
      add_comm q' q, mul_comm (Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4))),
      (show (q' ^ 2 - q ^ 2) / Real.sinh (Real.pi / 2 * (q + q')) =
        -((q ^ 2 - q' ^ 2) / Real.sinh (Real.pi / 2 * (q + q'))) by
        rw [← neg_div]; congr 1; ring)]
    simp only [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_ofNat]
    ring

theorem couplingFAReg_diag (q : ℝ) : couplingFAReg q q = 0 := by
  rw [couplingFAReg_apply]; split_ifs with h
  · have hq : q = 0 := by linarith
    subst hq; simp
  · simp

theorem couplingFAReg_self (q : ℝ) : couplingFAReg q q = 0 := couplingFAReg_diag q

theorem couplingFAReg_neg_neg (q q' : ℝ) :
    couplingFAReg (-q) (-q') = starRingEnd ℂ (couplingFAReg q q') := by
  by_cases h : q + q' = 0
  · have h' : -q + -q' = 0 := by linarith
    rw [couplingFAReg_apply, couplingFAReg_apply,
      ite_eq_left_iff.mpr fun h0 ↦ absurd h' h0,
      ite_eq_left_iff.mpr fun h0 ↦ absurd h h0]
    simp only [neg_sq, Complex.ofReal_neg, map_div₀, map_mul, map_ofNat,
      Complex.conj_I, Complex.conj_ofReal]; ring
  · have h' : -q + -q' ≠ 0 := fun h0 ↦ h (by linarith)
    have hsh : Real.sinh (Real.pi / 2 * (-q + -q')) = -Real.sinh (Real.pi / 2 * (q + q')) := by
      rw [show Real.pi / 2 * (-q + -q') = -(Real.pi / 2 * (q + q')) by ring, Real.sinh_neg]
    rw [couplingFAReg_apply_of_add_ne_zero h', couplingFAReg_apply_of_add_ne_zero h]
    simp only [neg_sq, hsh, div_neg, Complex.ofReal_neg, map_mul, map_div₀,
      Complex.conj_I, Complex.conj_ofReal, map_ofNat]; ring

theorem conj_couplingFAReg (q q' : ℝ) :
    starRingEnd ℂ (couplingFAReg q q') = couplingFAReg (-q) (-q') :=
  (couplingFAReg_neg_neg q q').symm

theorem couplingFADeltaCoeff_neg (q' : ℝ) :
    couplingFADeltaCoeff (-q') = -couplingFADeltaCoeff q' := by simp
theorem couplingFADeltaCoeff_neg_conj (q' : ℝ) :
    couplingFADeltaCoeff (-q') = starRingEnd ℂ (couplingFADeltaCoeff q') := by
  simp only [couplingFADeltaCoeff_apply, Complex.ofReal_neg, map_mul, map_neg, map_ofNat,
    Complex.conj_I, Complex.conj_ofReal]; ring

theorem transCouplingFSQ_swap (q q' : ℝ) : transCouplingFSQ q' q = transCouplingFSQ q q' := by
  rw [transCouplingFSQ_apply, transCouplingFSQ_apply, add_comm q' q,
    mul_comm (Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4)))]; congr 2; ring

theorem transCouplingFSQ_neg_neg (q q' : ℝ) :
    transCouplingFSQ (-q) (-q') = transCouplingFSQ q q' := by
  have hch : Real.cosh (Real.pi / 2 * (-q + -q')) = Real.cosh (Real.pi / 2 * (q + q')) := by
    rw [show Real.pi / 2 * (-q + -q') = -(Real.pi / 2 * (q + q')) by ring, Real.cosh_neg]
  simp only [transCouplingFSQ_apply, hch, even_two, Even.neg_pow,
    show (-q) ^ 4 = q ^ 4 by ring, show (-q') ^ 4 = q' ^ 4 by ring,
    show (-q) ^ 6 = q ^ 6 by ring, show (-q') ^ 6 = q' ^ 6 by ring]

/-! ### Exact Kinetic Overlap Integrals for `(5.3)` and `(5.5)–(5.7)` -/

/-- Kink translational kinetic mass coefficient `1/2 ∫ (ϕ_K')^2 dx = 2 / 3` in `(5.3)`. -/
theorem integral_deriv_kink_sq_half : (1 / 2 : ℝ) * (∫ x : ℝ, deriv kink x ^ 2) = 2 / 3 := by
  rw [show (fun x : ℝ ↦ deriv kink x ^ 2) = fun x : ℝ ↦ sech x ^ 4 by
      ext x; rw [deriv_kink]; ring, integral_sech_pow_four]; norm_num

/-- Kink–shape derivative overlap `∫ ϕ_K'(x) η_s'(x) dx = (π / 4) √(3 / 2)` in `(5.3)`. -/
theorem integral_deriv_kink_mul_deriv_etaShape :
    (∫ x : ℝ, deriv kink x * deriv etaShape x) = Real.pi / 4 * Real.sqrt (3 / 2) := by
  rw [show (fun x : ℝ ↦ deriv kink x * deriv etaShape x) =
      fun x ↦ Real.sqrt (3 / 2) * (2 * sech x ^ 5 - sech x ^ 3) by
    ext x; rw [deriv_kink, deriv_etaShape]; ring, integral_const_mul,
    integral_sub ((integrable_sech_pow (by decide : 1 ≤ 5)).const_mul 2)
      (integrable_sech_pow (by decide : 1 ≤ 3)),
    integral_const_mul, integral_sech_pow_five, integral_sech_cube]; ring

/-- Kink–radiation derivative overlap `∫ ϕ_K'(x) η_q'(x) dx = f_{aa}(q)` for all `q ∈ ℝ`
`(5.6)`. -/
theorem integral_deriv_kink_mul_deriv_etaRad (q : ℝ) :
    (∫ x : ℝ, Complex.ofReal (deriv kink x) * deriv (etaRad q) x) = couplingFAA q := by
  have heq : (fun x : ℝ ↦ Complex.ofReal (deriv kink x) * deriv (etaRad q) x) = fun x : ℝ ↦
      ((Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ))⁻¹ *
        ((Complex.I * (q : ℂ) * ((2 - q ^ 2 : ℝ) : ℂ)) *
            (((sech x ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) +
          (-6 * Complex.I * (q : ℂ)) *
            (((sech x ^ 4 : ℝ) : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) +
          ((3 * q ^ 2 : ℝ) : ℂ) * ((Real.tanh x : ℂ) * ((sech x ^ 2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) +
          (6 : ℂ) * ((Real.tanh x : ℂ) * ((sech x ^ 4 : ℝ) : ℂ) *
            Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)))) := by
    ext x; rw [deriv_kink, deriv_etaRad, div_eq_inv_mul]
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat]; ring
  rw [heq, integral_const_mul]
  rcases eq_or_ne q 0 with rfl | hq
  · simp only [Complex.ofReal_zero, sq, mul_zero, zero_mul, sub_zero, Complex.exp_zero, mul_one,
      zero_add, couplingFAA_zero]
    rw [integral_eq_zero_of_odd_complex fun x ↦ by simp [Real.tanh_neg, Real.sech_neg], mul_zero]
  · rw [integral_sech24_combo_cexp hq, couplingFAA_apply_of_ne_zero hq]
    have hsq_div : Real.sqrt ((q ^ 2 + 4) / (q ^ 2 + 1)) =
        Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) / (q ^ 2 + 1) := by
      rw [show (q ^ 2 + 4) / (q ^ 2 + 1) = ((q ^ 2 + 1) * (q ^ 2 + 4)) / (q ^ 2 + 1) ^ 2 by
        field_simp, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
    have hN : (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (radNorm_ne_zero q)
    have hQ : (q : ℂ) ^ 2 + 1 ≠ 0 := by exact_mod_cast (by positivity : q ^ 2 + 1 ≠ 0)
    have hS : (Real.sinh (Real.pi * q / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (sinh_ne_zero_of_ne_zero (div_ne_zero (mul_ne_zero Real.pi_ne_zero hq) two_ne_zero))
    have hN_sq : (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ) ^ 2 =
        ((q : ℂ) ^ 2 + 1) * ((q : ℂ) ^ 2 + 4) := by
      have h : (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ) ^ 2 =
          (((q ^ 2 + 1) * (q ^ 2 + 4) : ℝ) : ℂ) := by exact_mod_cast Real.sq_sqrt (by positivity)
      rw [h]; simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow,
        Complex.ofReal_one, Complex.ofReal_ofNat]
    rw [hsq_div]; simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]
    field_simp [hN, hQ, hS]; simp only [hN_sq]; ring

/-- Shape–radiation derivative overlap `∫ η_s'(x) η_q(x) dx = f_{as}(q)` `(5.5)`. -/
theorem integral_deriv_etaShape_mul_etaRad (q : ℝ) :
    (∫ x : ℝ, Complex.ofReal (deriv etaShape x) * etaRad q x) = (couplingFAS q : ℂ) := by
  have heq : (fun x : ℝ ↦ Complex.ofReal (deriv etaShape x) * etaRad q x) = fun x : ℝ ↦
      ((Real.sqrt (3 / 2) / Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℝ) : ℂ) *
        (((q ^ 2 - 2 : ℝ) : ℂ) * ((sech x : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) +
          ((7 - 2 * q ^ 2 : ℝ) : ℂ) *
            (((sech x ^ 3 : ℝ) : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) +
          (-6 : ℂ) * (((sech x ^ 5 : ℝ) : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) +
          (3 * Complex.I * (q : ℂ)) *
            ((Real.tanh x : ℂ) * (sech x : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) +
          (-6 * Complex.I * (q : ℂ)) * ((Real.tanh x : ℂ) * ((sech x ^ 3 : ℝ) : ℂ) *
            Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)))) := by
    ext x; rw [deriv_etaShape, etaRad_apply,
      (show 3 * Real.tanh x ^ 2 - q ^ 2 - 1 = 2 - q ^ 2 - 3 * sech x ^ 2 by
        linarith [Real.tanh_sq_add_sech_sq x])]
    simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat]; ring
  rw [heq, integral_const_mul, integral_sech135_combo_cexp, couplingFAS_apply]
  have hsq : Real.sqrt ((q ^ 2 + 1) / (q ^ 2 + 4)) =
      (q ^ 2 + 1) / Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) := by
    rw [show (q ^ 2 + 1) / (q ^ 2 + 4) = (q ^ 2 + 1) ^ 2 / ((q ^ 2 + 1) * (q ^ 2 + 4)) by
      field_simp, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
  rw [hsq]; simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
    Complex.ofReal_ofNat]; ring_nf; simp only [Complex.I_sq]; ring

/-- Integration-by-parts form `-∫ η_s(x) η_q'(x) dx = f_{as}(q)` `(5.5)`. -/
theorem integral_neg_etaShape_mul_deriv_etaRad (q : ℝ) :
    (∫ x : ℝ, -(etaShape x : ℂ) * deriv (etaRad q) x) = (couplingFAS q : ℂ) := by
  have hs1 : Integrable (fun x : ℝ ↦ sech x) := by simpa using integrable_sech_pow le_rfl
  have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x : ℝ ↦ (etaShape x : ℂ)) (u' := fun x : ℝ ↦ Complex.ofReal (deriv etaShape x))
    (v := etaRad q) (v' := deriv (etaRad q))
    (fun x _ ↦ by rw [deriv_etaShape]; exact (hasDerivAt_etaShape x).ofReal_comp)
    (fun x _ ↦ by rw [deriv_etaRad]; exact hasDerivAt_etaRad q x)
    ((hs1.const_mul (2 * (|q| + 5))).mono'
      ((Complex.continuous_ofReal.comp (contDiff_etaShape (n := 0)).continuous).mul
        ((contDiff_etaRad q (n := 1)).continuous_deriv le_rfl)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        dsimp only [Pi.mul_apply]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |etaShape x| * ‖deriv (etaRad q) x‖ ≤ (2 * sech x) * (|q| + 5) :=
            mul_le_mul (abs_etaShape_le x) (norm_deriv_etaRad_le q x) (norm_nonneg _)
              (mul_nonneg (by norm_num) (Real.sech_nonneg x))
          _ = 2 * (|q| + 5) * sech x := by ring))
    ((((integrable_sech_pow (by decide : 1 ≤ 3)).const_mul 2 |>.add hs1).const_mul 8).mono'
      ((Complex.continuous_ofReal.comp ((contDiff_etaShape (n := 1)).continuous_deriv le_rfl)).mul
        (contDiff_etaRad q (n := 0)).continuous).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        dsimp only [Pi.mul_apply, Pi.add_apply]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |deriv etaShape x| * ‖etaRad q x‖ ≤ (2 * (2 * sech x ^ 3 + sech x)) * 4 :=
            mul_le_mul (abs_deriv_etaShape_le x) (norm_etaRad_le_four q x) (norm_nonneg _)
              (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (by norm_num)
                (pow_nonneg (Real.sech_nonneg x) 3)) (Real.sech_nonneg x)))
          _ = 8 * (2 * sech x ^ 3 + sech x) := by ring))
    ((hs1.const_mul 8).mono'
      ((Complex.continuous_ofReal.comp (contDiff_etaShape (n := 0)).continuous).mul
        (contDiff_etaRad q (n := 0)).continuous).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        dsimp only [Pi.mul_apply]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |etaShape x| * ‖etaRad q x‖ ≤ (2 * sech x) * 4 :=
            mul_le_mul (abs_etaShape_le x) (norm_etaRad_le_four q x) (norm_nonneg _)
              (mul_nonneg (by norm_num) (Real.sech_nonneg x))
          _ = 8 * sech x := by ring))
  rw [show (fun x : ℝ ↦ -(etaShape x : ℂ) * deriv (etaRad q) x) =
      fun x : ℝ ↦ -((etaShape x : ℂ) * deriv (etaRad q) x) by ext x; ring,
    integral_neg, hibp, neg_neg, integral_deriv_etaShape_mul_etaRad]

-- Exact rational cancellation in the pre-delta factor of `f_a(q, q')` at `q = -q'` `(5.7)`.
private lemma couplingFADelta_rational_cancel (q' : ℝ) :
    (4 - 9 * (-q') * q' - 2 * (-q') ^ 2 - 2 * q' ^ 2 + (-q') ^ 2 * q' ^ 2) /
      (((-q') ^ 2 + 1) * ((-q') ^ 2 + 4)) = 1 := by
  rw [div_eq_one_iff_eq (by positivity)]; ring

/-- Simplification of `couplingFADeltaRaw (-q') q'` to `-2 i π q'` `(5.7)`. -/
theorem couplingFADeltaRaw_neg_eq (q' : ℝ) :
    couplingFADeltaRaw (-q') q' = couplingFADeltaCoeff q' := by
  rw [couplingFADeltaRaw_apply, couplingFADeltaCoeff_apply]
  have hsqrt : Real.sqrt (((-q') ^ 2 + 1) * ((-q') ^ 2 + 4)) *
      Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4)) = ((-q') ^ 2 + 1) * ((-q') ^ 2 + 4) := by
    simp only [neg_sq]; exact Real.mul_self_sqrt (by positivity)
  rw [hsqrt, show (4 - 9 * (-q') * q' - 2 * (-q') ^ 2 - 2 * q' ^ 2 + (-q') ^ 2 * q' ^ 2 : ℝ) =
    ((-q') ^ 2 + 1) * ((-q') ^ 2 + 4) by ring]
  exact mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (by positivity))

/-- Asymptotic average amplitude `C_{avg}(q, q')` of `-η_q(x) η'_{q'}(x) e^{-i(q+q')x}` as
`x → ±∞`. -/
noncomputable def etaRadDerivAsympAvg (q q' : ℝ) : ℂ := -Complex.I * (q' : ℂ) *
  ((4 - 9 * q * q' - 2 * q ^ 2 - 2 * q' ^ 2 + q ^ 2 * q' ^ 2 : ℝ) : ℂ) /
  (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) * Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4)) : ℝ)
theorem etaRadDerivAsympAvg_def : etaRadDerivAsympAvg = fun (q q' : ℝ) ↦ -Complex.I * (q' : ℂ) *
    ((4 - 9 * q * q' - 2 * q ^ 2 - 2 * q' ^ 2 + q ^ 2 * q' ^ 2 : ℝ) : ℂ) /
    (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) * Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4)) : ℝ) := by
  rfl
@[simp] theorem etaRadDerivAsympAvg_apply (q q' : ℝ) : etaRadDerivAsympAvg q q' =
    -Complex.I * (q' : ℂ) * ((4 - 9 * q * q' - 2 * q ^ 2 - 2 * q' ^ 2 + q ^ 2 * q' ^ 2 : ℝ) : ℂ) /
      (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) * Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4)) : ℝ) := by
  rfl

/-- Asymptotic half-jump amplitude `C_{diff}(q, q')` of `-η_q(x) η'_{q'}(x) e^{-i(q+q')x}`
multiplying `tanh(x)` as `x → ±∞`. -/
noncomputable def etaRadDerivAsympDiff (q q' : ℝ) : ℂ :=
  ((-3 * q' * (q * (2 - q' ^ 2) + q' * (2 - q ^ 2)) : ℝ) : ℂ) /
    (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) * Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4)) : ℝ)
theorem etaRadDerivAsympDiff_def : etaRadDerivAsympDiff = fun (q q' : ℝ) ↦
    ((-3 * q' * (q * (2 - q' ^ 2) + q' * (2 - q ^ 2)) : ℝ) : ℂ) /
      (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) * Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4)) : ℝ) := by
  rfl
@[simp] theorem etaRadDerivAsympDiff_apply (q q' : ℝ) : etaRadDerivAsympDiff q q' =
    ((-3 * q' * (q * (2 - q' ^ 2) + q' * (2 - q ^ 2)) : ℝ) : ℂ) /
      (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) * Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4)) : ℝ) := by
  rfl

/-- Regularized integrand obtained by subtracting the asymptotic plane-wave step
`(C_{avg} + C_{diff} tanh x) e^{i(q+q')x}` from `-η_q(x) η'_{q'}(x)`. -/
noncomputable def etaRadDerivRegIntegrand (q q' x : ℝ) : ℂ :=
  -(etaRad q x) * deriv (etaRad q') x -
    (etaRadDerivAsympAvg q q' + etaRadDerivAsympDiff q q' * (Real.tanh x : ℂ)) *
      Complex.exp (Complex.I * ((q + q' : ℝ) : ℂ) * (x : ℂ))
theorem etaRadDerivRegIntegrand_def : etaRadDerivRegIntegrand = fun (q q' x : ℝ) ↦
    -(etaRad q x) * deriv (etaRad q') x -
      (etaRadDerivAsympAvg q q' + etaRadDerivAsympDiff q q' * (Real.tanh x : ℂ)) *
        Complex.exp (Complex.I * ((q + q' : ℝ) : ℂ) * (x : ℂ)) := by rfl
@[simp] theorem etaRadDerivRegIntegrand_apply (q q' x : ℝ) :
    etaRadDerivRegIntegrand q q' x = -(etaRad q x) * deriv (etaRad q') x -
      (etaRadDerivAsympAvg q q' + etaRadDerivAsympDiff q q' * (Real.tanh x : ℂ)) *
        Complex.exp (Complex.I * ((q + q' : ℝ) : ℂ) * (x : ℂ)) := by rfl

private noncomputable def etaRadDerivRegCombo (q q' x : ℝ) : ℂ :=
  ((Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) *
    Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4)) : ℝ) : ℂ)⁻¹ *
  ((Complex.I * ((18 * (q + q') - 3 * q' * (2 * q ^ 2 + 3 * q * q' + q' ^ 2) : ℝ) : ℂ)) *
      (((sech x ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((q + q' : ℝ) : ℂ) * (x : ℂ))) +
    (-18 * Complex.I * ((q + q' : ℝ) : ℂ)) *
      (((sech x ^ 4 : ℝ) : ℂ) * Complex.exp (Complex.I * ((q + q' : ℝ) : ℂ) * (x : ℂ))) +
    (((-12 + 6 * q ^ 2 + 9 * q' ^ 2 + 18 * q * q' : ℝ) : ℂ) * ((Real.tanh x : ℂ) *
      ((sech x ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((q + q' : ℝ) : ℂ) * (x : ℂ)))) +
    ((18 : ℝ) : ℂ) * ((Real.tanh x : ℂ) * ((sech x ^ 4 : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((q + q' : ℝ) : ℂ) * (x : ℂ))))

private lemma etaRadDerivRegIntegrand_eq_sech_combo (q q' x : ℝ) :
    etaRadDerivRegIntegrand q q' x = etaRadDerivRegCombo q q' x := by
  rw [etaRadDerivRegIntegrand_apply, etaRadDerivRegCombo, etaRad_apply, deriv_etaRad,
    etaRadDerivAsympAvg_apply, etaRadDerivAsympDiff_apply,
    (show 3 * Real.tanh x ^ 2 - q ^ 2 - 1 = 2 - q ^ 2 - 3 * sech x ^ 2 by
      linarith [Real.tanh_sq_add_sech_sq x])]
  have ht2 : (Real.tanh x : ℂ) ^ 2 = 1 - (sech x : ℂ) ^ 2 := by
    exact_mod_cast (by linarith [Real.tanh_sq_add_sech_sq x] : Real.tanh x ^ 2 = 1 - sech x ^ 2)
  have hexp : Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) *
      Complex.exp (Complex.I * (q' : ℂ) * (x : ℂ)) =
      Complex.exp (Complex.I * ((q : ℂ) + (q' : ℂ)) * (x : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hE : ∀ A B : ℂ, -(A * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) *
      (B * Complex.exp (Complex.I * (q' : ℂ) * (x : ℂ))) =
      -(A * B) * Complex.exp (Complex.I * ((q : ℂ) + (q' : ℂ)) * (x : ℂ)) := fun A B ↦ by
    rw [← hexp]; ring
  simp only [div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_ofNat, mul_inv]
  rw [hE]; ring_nf; simp only [Complex.I_sq]; rw [ht2]; ring

/-- Global Lebesgue integrability of the regularized radiation–radiation integrand `(5.7)`. -/
theorem integrable_etaRadDerivRegIntegrand (q q' : ℝ) :
    Integrable (etaRadDerivRegIntegrand q q') := by
  rw [show etaRadDerivRegIntegrand q q' = fun x ↦ etaRadDerivRegCombo q q' x from
    funext (etaRadDerivRegIntegrand_eq_sech_combo q q')]
  exact ((((integrable_sech_pow_mul_cexp (by decide : 1 ≤ 2) (q + q')).const_mul _).add
    ((integrable_sech_pow_mul_cexp (by decide : 1 ≤ 4) (q + q')).const_mul _)).add
    ((integrable_tanh_mul_sech_pow_mul_cexp (by decide : 1 ≤ 2) (q + q')).const_mul _)).add
    ((integrable_tanh_mul_sech_pow_mul_cexp (by decide : 1 ≤ 4) (q + q')).const_mul _)
    |>.const_mul _

/-- Regularized evaluation of `(5.7)` away from the diagonal `q + q' = 0`: the integral of the
subtracted remainder plus the principal-value `tanh` Fourier term equals `couplingFAReg q q'`. -/
theorem integral_etaRadDerivRegIntegrand_add_pv {q q' : ℝ} (hqq : q + q' ≠ 0) :
    (∫ x : ℝ, etaRadDerivRegIntegrand q q' x) + etaRadDerivAsympDiff q q' *
        (Complex.I * (Real.pi : ℂ) / (Real.sinh (Real.pi / 2 * (q + q')) : ℂ)) =
      couplingFAReg q q' := by
  simp_rw [etaRadDerivRegIntegrand_eq_sech_combo q q', etaRadDerivRegCombo]
  rw [integral_const_mul, integral_sech24_combo_cexp hqq, etaRadDerivAsympDiff_apply,
    couplingFAReg_apply_of_add_ne_zero hqq, show Real.sinh (Real.pi * (q + q') / 2) =
      Real.sinh (Real.pi / 2 * (q + q')) by congr 1; ring]
  have hN1 : (Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (radNorm_ne_zero q)
  have hN2 : (Real.sqrt ((q' ^ 2 + 1) * (q' ^ 2 + 4)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (radNorm_ne_zero q')
  have hS : (Real.sinh (Real.pi / 2 * (q + q')) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (sinh_ne_zero_of_ne_zero (mul_ne_zero (div_ne_zero Real.pi_ne_zero two_ne_zero) hqq))
  simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_ofNat]
  field_simp [hN1, hN2, hS]; ring

end Papers.arxiv_2305_00497
