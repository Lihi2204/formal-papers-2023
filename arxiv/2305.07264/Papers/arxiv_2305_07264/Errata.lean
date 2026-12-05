module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lina Wu, "Simple blow-up solutions of
   singular Liouville equations", arXiv:2305.07264v1, https://arxiv.org/abs/2305.07264v1, DOI:
   https://doi.org/10.1090/proc/16639. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2305_07264.BubbleModeZeroODE
public import Papers.arxiv_2305_07264.Defs
public import Papers.arxiv_2305_07264.ModeLBounds
public import Papers.arxiv_2305_07264.ModeLODE
public import Papers.arxiv_2305_07264.Quantized
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Formal Counterexamples to Compiled Discrepancies in `arXiv:2305.07264`

This module formalizes counterexamples on the paper's actual carriers under standard Lean axioms
for four genuine mathematical discrepancies in `main.tex`
(`arXiv:2305.07264`):

1. **Failure of `\eqref{est-c0-q}` at `N = 1`**: the claimed decay
   `|c_k(r)| ≤ C ε_k^2 (1 + r)^{-2N} log(2 + r)` fails as `r → ∞` because the radial Green
   integral `∫_0^r t g(t) u_1(t) dt` approaches a strictly positive constant multiple of `ε^2`
   while `|u_2(r)| ≳ log r` and the complementary Green term is `O(ε^2)`.
2. **Spurious minus sign in `\eqref{itera-3}` and `\hat{f}(b_k)`**: solving the linearized
   equation with the printed minus sign on the quadratic-and-higher exponential term leaves a
   strictly positive residual `2 |y|^{2α} h(ε y) e^{U + c} (e^d - 1 - d)` whenever `d(y) ≠ 0`.
3. **Unboundedness of `w_2` at `α = -3/4` and `w_1` at `α = -1/2`**: no `C²` solution on
   `(0, ∞)` to either inhomogeneous mode-2 ODE is globally bounded on `(0, ∞)`.
4. **Factor-of-2 discrepancies**: `Δ(log h_k)(0) = (2 (N + 1)^2)⁻¹ ≠ (4 (1 + N)^2)⁻¹` for
   `h_k(x) = 8 (N + 1)^2 + |x|^2`, and the Fourier cosine projection factor `(2π)⁻¹` returns
   `1 / 2 ≠ 1` on `θ ↦ cos(l θ)` (`l ≥ 1`), whereas `π⁻¹` returns `1`.

## Main declarations

* `erratum_est_c0_q_false_at_one`, `erratum_est_c0_q_false_at_one_seq`: counterexamples to
  `\eqref{est-c0-q}` at `N = 1`.
* `printedNonlin`, `erratum_itera_3_printed_nonlin_residual`,
  `erratum_hat_f_quantized_counterexample`, `erratum_hat_f_quantized_norm_sq_mismatch`:
  disproof of the printed sign in `\eqref{itera-3}` and `\hat{f}(b_k)`.
* `erratum_w2_unbounded_at_neg_three_fourths`, `erratum_w1_unbounded_at_neg_one_half`:
  disproof of global boundedness of `w_2` and `w_1` on `(0, ∞)`.
* `erratum_laplacian_log_quantizedCoeff_zero_ne`, `erratum_fourier_cos_proj_half`,
  `erratum_fourier_cos_proj_pi_inv`: factor-of-2 discrepancies.

## Source correspondence

`main.tex` (`arXiv:2305.07264`): `\eqref{est-c0-q}`,
`\eqref{itera-3}`, `\hat{f}(b_k)` following `\eqref{equ-bk-2}`, the global boundedness claims
for `w_1` and `w_2`, the Fourier projection preceding `\eqref{e2k-l}`, and the evaluation of
`Δ(log h_k)(0)` in the proof of `\label{lap-non}`.
-/

public section
noncomputable section
namespace Papers.arxiv_2305_07264

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology

/-! ### 1. Counterexample to `\eqref{est-c0-q}` at `N = 1` -/

private def corrKernel1 (t : ℝ) : ℝ := t ^ 5 * (1 - t ^ 4) / (1 + t ^ 4) ^ 3

private lemma one_add_pow_four_pos (t : ℝ) : 0 < 1 + t ^ 4 := by
  have h : 0 ≤ t ^ 4 := by positivity
  linarith

private lemma continuous_corrKernel1 : Continuous corrKernel1 :=
  ((continuous_pow 5).mul (continuous_const.sub (continuous_pow 4))).div
    ((continuous_const.add (continuous_pow 4)).pow 3)
    fun t ↦ pow_ne_zero 3 (one_add_pow_four_pos t).ne'

private lemma exp_radialBubble_one (t : ℝ) :
    Real.exp (radialBubble (1 : ℝ) t) = ((1 + t ^ 4) ^ 2)⁻¹ := by
  have hpos := one_add_pow_four_pos t
  rw [radialBubble_def, show (2 + 2 * (1 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    mul_comm (-2 : ℝ), Real.exp_mul, Real.exp_log hpos,
    show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le, Real.rpow_natCast]

private lemma modeZeroSol1_one_eq (t : ℝ) :
    modeZeroSol1 1 t = (1 - t ^ 4) / (1 + t ^ 4) := by
  rw [modeZeroSol1_def, show (2 + 2 * (1 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private lemma modeZeroSol2_one_eq (t : ℝ) :
    modeZeroSol2 1 t = (1 - t ^ 4) / (1 + t ^ 4) * Real.log t + (1 + t ^ 4)⁻¹ := by
  rw [modeZeroSol2_def, modeZeroSol1_one_eq, show (2 + 2 * (1 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]
  have hpos := one_add_pow_four_pos t
  field_simp [hpos.ne']; ring

private lemma integrand1_eq (ε t : ℝ) :
    t * quantizedCorrRhs 1 ε t * modeZeroSol1 1 t = -ε ^ 2 * corrKernel1 t := by
  rw [quantizedCorrRhs_def, Nat.cast_one, exp_radialBubble_one, modeZeroSol1_one_eq, corrKernel1]
  have hpos := one_add_pow_four_pos t
  field_simp [hpos.ne']; ring

private lemma corrKernel1_inv_mul {u : ℝ} (hu : 0 < u) :
    corrKernel1 u⁻¹ * (u ^ 2)⁻¹ = -u * (1 - u ^ 4) / (1 + u ^ 4) ^ 3 := by
  rw [corrKernel1]
  have hpos := one_add_pow_four_pos u
  have hpos' : 1 + (u⁻¹) ^ 4 ≠ 0 := (one_add_pow_four_pos u⁻¹).ne'
  field_simp [hu.ne', hpos.ne', hpos']; ring

private lemma corrKernel1_add_inv {u : ℝ} (hu : 0 < u) :
    corrKernel1 u + corrKernel1 u⁻¹ * (u ^ 2)⁻¹ = -u * (1 - u ^ 4) ^ 2 / (1 + u ^ 4) ^ 3 := by
  rw [corrKernel1_inv_mul hu, corrKernel1]
  have hpos := one_add_pow_four_pos u
  field_simp [hpos.ne']; ring

private lemma integral_corrKernel1_Icc_one {r : ℝ} (hr : 1 ≤ r) :
    ∫ t in (1 : ℝ)..r, corrKernel1 t = ∫ u in r⁻¹..1, corrKernel1 u⁻¹ * (u ^ 2)⁻¹ := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hr_inv : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := r⁻¹) (b := 1)
    (f := Inv.inv) (f' := fun u : ℝ ↦ -(u ^ 2)⁻¹) (g := corrKernel1)
    (fun u hu ↦ by
      rw [uIcc_of_le hr_inv] at hu
      exact hasDerivAt_inv (lt_of_lt_of_le (inv_pos.mpr hr0) hu.1).ne')
    (ContinuousOn.neg (ContinuousOn.inv₀ (continuousOn_id.pow 2) fun u hu ↦ by
      rw [uIcc_of_le hr_inv] at hu
      exact pow_ne_zero 2 (lt_of_lt_of_le (inv_pos.mpr hr0) hu.1).ne'))
    continuous_corrKernel1
  rw [inv_inv, inv_one, intervalIntegral.integral_symm 1 r] at hsub
  have hneg : ∫ u in r⁻¹..1, (corrKernel1 ∘ Inv.inv) u * -(u ^ 2)⁻¹ =
      -(∫ u in r⁻¹..1, corrKernel1 u⁻¹ * (u ^ 2)⁻¹) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun u _ ↦ by dsimp [Function.comp]; ring
  linarith

private lemma integral_corrKernel1_le {r : ℝ} (hr : 4 ≤ r) :
    ∫ t in (0 : ℝ)..r, corrKernel1 t ≤ -(1 / 512 : ℝ) := by
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hrinv_pos : 0 < r⁻¹ := inv_pos.mpr hr0
  have hrinv_le : r⁻¹ ≤ 1 / 4 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hr
  have hsplit1 : ∫ t in (0 : ℝ)..r, corrKernel1 t =
      (∫ t in (0 : ℝ)..r⁻¹, corrKernel1 t) +
        ((∫ t in r⁻¹..1, corrKernel1 t) + ∫ t in (1 : ℝ)..r, corrKernel1 t) := by
    rw [← add_assoc,
      intervalIntegral.integral_add_adjacent_intervals
        (continuous_corrKernel1.intervalIntegrable 0 r⁻¹)
        (continuous_corrKernel1.intervalIntegrable r⁻¹ 1),
      intervalIntegral.integral_add_adjacent_intervals
        (continuous_corrKernel1.intervalIntegrable 0 1)
        (continuous_corrKernel1.intervalIntegrable 1 r)]
  have htail : ∫ t in (0 : ℝ)..r⁻¹, corrKernel1 t ≤ 1 / 512 := by
    have hle : ∫ t in (0 : ℝ)..r⁻¹, corrKernel1 t ≤ ∫ t in (0 : ℝ)..r⁻¹, t ^ 5 := by
      refine intervalIntegral.integral_mono_on hrinv_pos.le
        (continuous_corrKernel1.intervalIntegrable 0 r⁻¹)
        ((continuous_pow 5).intervalIntegrable 0 r⁻¹) fun t ht ↦ ?_
      rw [corrKernel1, div_le_iff₀ (pow_pos (one_add_pow_four_pos t) 3)]
      have hden : 1 ≤ (1 + t ^ 4) ^ 3 := by
        have : 1 ≤ 1 + t ^ 4 := by linarith [pow_nonneg ht.1 4]
        nlinarith [sq_nonneg (1 + t ^ 4)]
      have hnum : t ^ 5 * (1 - t ^ 4) ≤ t ^ 5 := by
        nlinarith [pow_nonneg ht.1 5, pow_nonneg ht.1 4]
      nlinarith [pow_nonneg ht.1 5]
    rw [integral_pow] at hle
    norm_num at hle
    have hpow : (r ^ 6)⁻¹ ≤ (1 / 4 : ℝ) ^ 6 := by
      rw [← inv_pow]; exact pow_le_pow_left₀ hrinv_pos.le hrinv_le 6
    linarith [show ((1 / 4 : ℝ) ^ 6) / 6 ≤ 1 / 512 by norm_num]
  let psi : ℝ → ℝ := fun u ↦ u * (1 - u ^ 4) ^ 2 / (1 + u ^ 4) ^ 3
  have hpsi_cont : Continuous psi :=
    (continuous_id.mul ((continuous_const.sub (continuous_pow 4)).pow 2)).div
      ((continuous_const.add (continuous_pow 4)).pow 3)
      fun u ↦ pow_ne_zero 3 (one_add_pow_four_pos u).ne'
  have hpsi_nonneg : ∀ u : ℝ, 0 ≤ u → 0 ≤ psi u := fun u hu ↦
    div_nonneg (mul_nonneg hu (sq_nonneg _)) (pow_nonneg (one_add_pow_four_pos u).le 3)
  have hinv_cont : ContinuousOn (fun u : ℝ ↦ corrKernel1 u⁻¹ * (u ^ 2)⁻¹) (uIcc r⁻¹ 1) := by
    rw [uIcc_of_le (by linarith)]
    refine (continuous_corrKernel1.comp_continuousOn (continuousOn_inv₀.mono fun u
      (hu : u ∈ Icc r⁻¹ 1) ↦ (lt_of_lt_of_le hrinv_pos hu.1).ne')).mul
        (ContinuousOn.inv₀ (continuousOn_id.pow 2) fun u (hu : u ∈ Icc r⁻¹ 1) ↦
          pow_ne_zero 2 (lt_of_lt_of_le hrinv_pos hu.1).ne')
  have hcomb : (∫ t in r⁻¹..1, corrKernel1 t) + ∫ t in (1 : ℝ)..r, corrKernel1 t =
      -(∫ u in r⁻¹..1, psi u) := by
    rw [integral_corrKernel1_Icc_one hr1,
      ← intervalIntegral.integral_add (continuous_corrKernel1.intervalIntegrable r⁻¹ 1)
        hinv_cont.intervalIntegrable, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le (by linarith)] at hu
    rw [corrKernel1_add_inv (lt_of_lt_of_le hrinv_pos hu.1)]
    dsimp [psi]; ring
  have hmid : (1 / 256 : ℝ) ≤ ∫ u in r⁻¹..1, psi u := by
    have h1 : 0 ≤ ∫ u in r⁻¹..(1 / 2 : ℝ), psi u :=
      intervalIntegral.integral_nonneg (by linarith) fun u hu ↦ hpsi_nonneg u (by linarith [hu.1])
    have h3 : 0 ≤ ∫ u in (3 / 4 : ℝ)..1, psi u :=
      intervalIntegral.integral_nonneg (by norm_num) fun u hu ↦ hpsi_nonneg u (by linarith [hu.1])
    have h2 : (1 / 256 : ℝ) ≤ ∫ u in (1 / 2 : ℝ)..(3 / 4 : ℝ), psi u := by
      have hconst : (1 / 256 : ℝ) = ∫ _ in (1 / 2 : ℝ)..(3 / 4 : ℝ), (1 / 64 : ℝ) := by
        rw [intervalIntegral.integral_const]; norm_num
      rw [hconst]
      refine intervalIntegral.integral_mono_on (by norm_num)
        intervalIntegrable_const (hpsi_cont.intervalIntegrable _ _) fun u hu ↦ ?_
      dsimp [psi]
      have hu4 : u ^ 4 ≤ (3 / 4 : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith [hu.1]) hu.2 4
      have h1u : (1 / 2 : ℝ) ≤ 1 - u ^ 4 := by linarith [show (3 / 4 : ℝ) ^ 4 ≤ 1 / 2 by norm_num]
      have hden_le : (1 + u ^ 4) ^ 3 ≤ 8 := by
        have : 1 + u ^ 4 ≤ 2 := by linarith [show (3 / 4 : ℝ) ^ 4 ≤ 1 by norm_num]
        nlinarith [sq_nonneg (1 + u ^ 4), one_add_pow_four_pos u]
      have hnum : (1 / 8 : ℝ) ≤ u * (1 - u ^ 4) ^ 2 := by nlinarith [hu.1]
      rw [le_div_iff₀ (pow_pos (one_add_pow_four_pos u) 3)]
      linarith
    have hadd : ∫ u in r⁻¹..1, psi u = (∫ u in r⁻¹..(1 / 2 : ℝ), psi u) +
        ((∫ u in (1 / 2 : ℝ)..(3 / 4 : ℝ), psi u) + ∫ u in (3 / 4 : ℝ)..1, psi u) := by
      rw [← add_assoc,
        intervalIntegral.integral_add_adjacent_intervals
          (hpsi_cont.intervalIntegrable r⁻¹ (1 / 2))
          (hpsi_cont.intervalIntegrable (1 / 2) (3 / 4)),
        intervalIntegral.integral_add_adjacent_intervals
          (hpsi_cont.intervalIntegrable r⁻¹ (3 / 4))
          (hpsi_cont.intervalIntegrable (3 / 4) 1)]
    linarith
  linarith

private lemma continuousOn_sol2_integrand (ε : ℝ) :
    ContinuousOn (fun t ↦ t * quantizedCorrRhs 1 ε t * modeZeroSol2 1 t) (Ioi 0) := by
  have hrhs : Continuous (quantizedCorrRhs 1 ε) := by
    have heq : quantizedCorrRhs 1 ε = fun t : ℝ ↦ -ε ^ 2 * t ^ 4 * ((1 + t ^ 4) ^ 2)⁻¹ :=
      funext fun t ↦ by rw [quantizedCorrRhs_def, Nat.cast_one, exp_radialBubble_one]
    rw [heq]
    exact (continuous_const.mul (continuous_pow 4)).mul
      (((continuous_const.add (continuous_pow 4)).pow 2).inv₀
        fun t ↦ pow_ne_zero 2 (one_add_pow_four_pos t).ne')
  have hsol2 : ContinuousOn (modeZeroSol2 1) (Ioi 0) := by
    refine ContinuousOn.congr ?_ fun t _ ↦ modeZeroSol2_one_eq t
    exact (((continuous_const.sub (continuous_pow 4)).div
      (continuous_const.add (continuous_pow 4))
        fun t ↦ (one_add_pow_four_pos t).ne').continuousOn.mul
      (ContinuousOn.log continuousOn_id fun t (ht : t ∈ Ioi 0) ↦ ht.out.ne')).add
      ((continuous_const.add (continuous_pow 4)).inv₀
        fun t ↦ (one_add_pow_four_pos t).ne').continuousOn
  exact (continuousOn_id.mul hrhs.continuousOn).mul hsol2

private lemma abs_sol2_integrand_le_four_sq (ε : ℝ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    |t * quantizedCorrRhs 1 ε t * modeZeroSol2 1 t| ≤ 4 * ε ^ 2 := by
  have hlog : t * |Real.log t| ≤ 1 := by
    rw [abs_of_nonpos (Real.log_nonpos ht0.le ht1), ← Real.log_inv]
    have := Real.log_le_sub_one_of_pos (inv_pos.mpr ht0)
    have hmul := mul_le_mul_of_nonneg_left this ht0.le
    rw [mul_sub, mul_inv_cancel₀ ht0.ne', mul_one] at hmul; linarith
  have hsol2 := modeZeroSol2_abs_le (α := 1) (by norm_num) ht0
  rw [show (1 + 2 / (1 + (1 : ℝ))) = 2 by norm_num] at hsol2
  rw [quantizedCorrRhs_def, Nat.cast_one, exp_radialBubble_one, abs_mul, abs_mul, abs_mul,
    abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ε), abs_of_pos ht0,
    abs_of_nonneg (pow_nonneg ht0.le 4), abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  have hfrac : t ^ 4 * ((1 + t ^ 4) ^ 2)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (sq_pos_of_pos (one_add_pow_four_pos t))]
    nlinarith [pow_nonneg ht0.le 4]
  calc t * (ε ^ 2 * t ^ 4 * ((1 + t ^ 4) ^ 2)⁻¹) * |modeZeroSol2 1 t|
      ≤ t * (ε ^ 2 * 1) * (2 * (1 + |Real.log t|)) := by
        have h1 : ε ^ 2 * t ^ 4 * ((1 + t ^ 4) ^ 2)⁻¹ ≤ ε ^ 2 * 1 := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hfrac (sq_nonneg ε)
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 ht0.le) hsol2 (abs_nonneg _)
          (by positivity)
    _ = 2 * ε ^ 2 * (t + t * |Real.log t|) := by ring
    _ ≤ 2 * ε ^ 2 * (1 + 1) := by nlinarith [ht1, sq_nonneg ε]
    _ = 4 * ε ^ 2 := by ring

private lemma abs_integral_sol2_quantized_one_le (ε : ℝ) {r : ℝ} (hr : 1 ≤ r) :
    |∫ t in (0 : ℝ)..r, t * quantizedCorrRhs 1 ε t * modeZeroSol2 1 t| ≤ 6 * ε ^ 2 := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hint_01 : IntervalIntegrable (fun t ↦ t * quantizedCorrRhs 1 ε t * modeZeroSol2 1 t)
      volume 0 1 := by
    have hmeas : AEStronglyMeasurable (fun t ↦ t * quantizedCorrRhs 1 ε t * modeZeroSol2 1 t)
        (volume.restrict (uIoc 0 1)) := by
      rw [uIoc_of_le zero_le_one, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact ((continuousOn_sol2_integrand ε).mono Ioo_subset_Ioi_self).aestronglyMeasurable
        isOpen_Ioo.measurableSet
    refine (intervalIntegrable_const (c := 4 * ε ^ 2)).mono_fun hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [uIoc_of_le zero_le_one] at ht
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    exact abs_sol2_integrand_le_four_sq ε ht.1 ht.2
  have hint_1r : IntervalIntegrable (fun t ↦ t * quantizedCorrRhs 1 ε t * modeZeroSol2 1 t)
      volume 1 r :=
    ((continuousOn_sol2_integrand ε).mono fun t ht ↦ by
      rw [uIcc_of_le hr] at ht; exact zero_lt_one.trans_le ht.1).intervalIntegrable
  have hb1 : |∫ t in (0 : ℝ)..1, t * quantizedCorrRhs 1 ε t * modeZeroSol2 1 t| ≤ 4 * ε ^ 2 := by
    calc |∫ t in (0 : ℝ)..1, t * quantizedCorrRhs 1 ε t * modeZeroSol2 1 t|
        ≤ ∫ t in (0 : ℝ)..1, |t * quantizedCorrRhs 1 ε t * modeZeroSol2 1 t| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ _ in (0 : ℝ)..1, 4 * ε ^ 2 := by
          refine intervalIntegral.integral_mono_ae_restrict zero_le_one hint_01.abs
            intervalIntegrable_const ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc,
            ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))] with t ht hne
          exact abs_sol2_integrand_le_four_sq ε (lt_of_le_of_ne ht.1 (Ne.symm hne)) ht.2
      _ = 4 * ε ^ 2 := by rw [intervalIntegral.integral_const]; norm_num
  have hb2 : |∫ t in (1 : ℝ)..r, t * quantizedCorrRhs 1 ε t * modeZeroSol2 1 t| ≤ 2 * ε ^ 2 := by
    have h0not : (0 : ℝ) ∉ uIcc 1 r := by rw [uIcc_of_le hr]; intro h0; linarith [h0.1]
    have hint_inv2 : IntervalIntegrable (fun t : ℝ ↦ 2 * ε ^ 2 * t ^ (-2 : ℝ)) volume 1 r :=
      (intervalIntegral.intervalIntegrable_rpow (Or.inr h0not)).const_mul _
    calc |∫ t in (1 : ℝ)..r, t * quantizedCorrRhs 1 ε t * modeZeroSol2 1 t|
        ≤ ∫ t in (1 : ℝ)..r, |t * quantizedCorrRhs 1 ε t * modeZeroSol2 1 t| :=
          intervalIntegral.abs_integral_le_integral_abs hr
      _ ≤ ∫ t in (1 : ℝ)..r, 2 * ε ^ 2 * t ^ (-2 : ℝ) := by
          refine intervalIntegral.integral_mono_on hr hint_1r.abs hint_inv2 fun t ht ↦ ?_
          have ht0 : 0 < t := zero_lt_one.trans_le ht.1
          have hsol2 := modeZeroSol2_abs_le (α := 1) (by norm_num) ht0
          rw [show (1 + 2 / (1 + (1 : ℝ))) = 2 by norm_num,
            abs_of_nonneg (Real.log_nonneg ht.1)] at hsol2
          have hlog : 1 + Real.log t ≤ t := by linarith [Real.log_le_sub_one_of_pos ht0]
          rw [quantizedCorrRhs_def, Nat.cast_one, exp_radialBubble_one, abs_mul, abs_mul, abs_mul,
            abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ε), abs_of_pos ht0,
            abs_of_nonneg (pow_nonneg ht0.le 4), abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
          have hinv : ((1 + t ^ 4) ^ 2)⁻¹ ≤ (t ^ 8)⁻¹ := by
            refine inv_anti₀ (pow_pos ht0 8) ?_
            have : t ^ 4 ≤ 1 + t ^ 4 := by linarith
            calc t ^ 8 = (t ^ 4) ^ 2 := by ring
              _ ≤ (1 + t ^ 4) ^ 2 := pow_le_pow_left₀ (pow_nonneg ht0.le 4) this 2
          calc t * (ε ^ 2 * t ^ 4 * ((1 + t ^ 4) ^ 2)⁻¹) * |modeZeroSol2 1 t|
              ≤ t * (ε ^ 2 * t ^ 4 * (t ^ 8)⁻¹) * (2 * t) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hinv (by positivity)) ht0.le)
                  (hsol2.trans (by linarith)) (abs_nonneg _) (by positivity)
            _ = 2 * ε ^ 2 * t ^ (-2 : ℝ) := by
                rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le,
                  Real.rpow_natCast]
                field_simp [ht0.ne']
      _ = 2 * ε ^ 2 * (1 - r⁻¹) := by
          rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by norm_num, h0not⟩)]
          rw [show (-2 + 1 : ℝ) = -1 by norm_num, Real.rpow_neg_one, Real.one_rpow]; ring
      _ ≤ 2 * ε ^ 2 := by nlinarith [inv_pos.mpr hr0, sq_nonneg ε]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_01 hint_1r]
  exact (abs_add_le _ _).trans (by linarith)

private lemma quantizedCorr_one_lower_bound (ε : ℝ) {r : ℝ} (hr : Real.exp 24576 ≤ r) :
    (1 / 4096 : ℝ) * ε ^ 2 * Real.log r ≤ |quantizedCorr 1 ε r| := by
  have h4 : (4 : ℝ) ≤ r := by
    have h4e : (4 : ℝ) ≤ Real.exp 24576 := by
      have := Real.add_one_le_exp (24576 : ℝ); linarith
    exact h4e.trans hr
  have hr0 : 0 < r := by linarith
  have hlog_ge : (24576 : ℝ) ≤ Real.log r := by
    rw [← Real.log_exp 24576]; exact Real.log_le_log (Real.exp_pos _) hr
  have hsol2_le : modeZeroSol2 1 r ≤ -(1 / 4 : ℝ) * Real.log r := by
    rw [modeZeroSol2_one_eq]
    have hr4 : (256 : ℝ) ≤ r ^ 4 := by
      calc (256 : ℝ) = 4 ^ 4 := by norm_num
        _ ≤ r ^ 4 := pow_le_pow_left₀ (by norm_num) h4 4
    have hpos := one_add_pow_four_pos r
    have hrat : (1 - r ^ 4) / (1 + r ^ 4) ≤ -(1 / 2 : ℝ) := by
      rw [div_le_iff₀ hpos]; linarith
    have hinv : (1 + r ^ 4)⁻¹ ≤ 1 / 4 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    nlinarith
  have hint1 : (1 / 512 : ℝ) * ε ^ 2 ≤
      ∫ t in (0 : ℝ)..r, t * quantizedCorrRhs 1 ε t * modeZeroSol1 1 t := by
    rw [intervalIntegral.integral_congr fun t _ ↦ integrand1_eq ε t,
      intervalIntegral.integral_const_mul]
    nlinarith [integral_corrKernel1_le h4, sq_nonneg ε]
  have hterm2 : modeZeroSol2 1 r *
      (∫ t in (0 : ℝ)..r, t * quantizedCorrRhs 1 ε t * modeZeroSol1 1 t) ≤
      -(1 / 2048 : ℝ) * ε ^ 2 * Real.log r := by
    nlinarith [hsol2_le, hint1, sq_nonneg ε]
  have hterm1 : |-modeZeroSol1 1 r *
      ∫ t in (0 : ℝ)..r, t * quantizedCorrRhs 1 ε t * modeZeroSol2 1 t| ≤ 6 * ε ^ 2 := by
    rw [abs_mul, abs_neg]
    exact (mul_le_mul (modeZeroSol1_abs_le hr0.le)
      (abs_integral_sol2_quantized_one_le ε (by linarith)) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have hcorr : quantizedCorr 1 ε r ≤ -(1 / 4096 : ℝ) * ε ^ 2 * Real.log r := by
    rw [quantizedCorr_def, Nat.cast_one, modeZeroGreen_def]
    have h1 := (abs_le.mp hterm1).2
    nlinarith [sq_nonneg ε]
  have hneg : (1 / 4096 : ℝ) * ε ^ 2 * Real.log r ≤ -quantizedCorr 1 ε r := by linarith
  exact hneg.trans (neg_le_abs _)

/-- Sequence form of the counterexample to `\eqref{est-c0-q}` at `N = 1`: for any positive
sequence `ε k → 0`, the claimed bound `C * (ε k)^2 * (1 + r)^(-2) * log(2 + r)` fails. -/
theorem erratum_est_c0_q_false_at_one_seq (ε : ℕ → ℝ) (hε_pos : ∀ k, 0 < ε k)
    (hε_zero : Tendsto ε atTop (𝓝 0)) :
    ¬ ∃ C > 0, ∀ k : ℕ, ∀ r : ℝ, 0 < r → r < (ε k)⁻¹ →
      |quantizedCorr 1 (ε k) r| ≤ C * (ε k) ^ 2 * (1 + r) ^ (-2 : ℝ) * Real.log (2 + r) := by
  rintro ⟨C, hC, hbound⟩
  let r : ℝ := max (Real.exp 24576) (8192 * C + 4)
  have hrexp : Real.exp 24576 ≤ r := le_max_left _ _
  have hrC : 8192 * C + 4 ≤ r := le_max_right _ _
  have hr4 : (4 : ℝ) ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hlog_pos : 0 < Real.log r := Real.log_pos (by linarith)
  have hev : ∀ᶠ k in atTop, ε k < r⁻¹ :=
    hε_zero.eventually (Iio_mem_nhds (inv_pos.mpr hr0))
  obtain ⟨k, hk⟩ := hev.exists
  have hεk : 0 < ε k := hε_pos k
  have hr_lt : r < (ε k)⁻¹ := by rwa [lt_inv_comm₀ hr0 hεk]
  have hlow := quantizedCorr_one_lower_bound (ε k) hrexp
  have hup := hbound k r hr0 hr_lt
  have hlog2 : Real.log (2 + r) ≤ 2 * Real.log r := by
    have h2r : 2 + r ≤ r ^ 2 := by nlinarith
    calc Real.log (2 + r) ≤ Real.log (r ^ 2) := Real.log_le_log (by linarith) h2r
      _ = 2 * Real.log r := by rw [Real.log_pow]; norm_num
  have hrpow : (1 + r) ^ (-2 : ℝ) ≤ r⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by linarith),
      Real.rpow_natCast]
    exact inv_anti₀ hr0 (by nlinarith)
  have hup' : C * (ε k) ^ 2 * (1 + r) ^ (-2 : ℝ) * Real.log (2 + r) ≤
      (2 * C * r⁻¹) * (ε k) ^ 2 * Real.log r := by
    have h1 : (1 + r) ^ (-2 : ℝ) * Real.log (2 + r) ≤ r⁻¹ * (2 * Real.log r) :=
      mul_le_mul hrpow hlog2 (Real.log_nonneg (by linarith)) (inv_nonneg.mpr hr0.le)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C * (ε k) ^ 2 by positivity)
    linarith
  have hratio : 2 * C * r⁻¹ < 1 / 4096 := by
    rw [← div_eq_mul_inv, div_lt_iff₀ hr0]; linarith
  have hstrict : (2 * C * r⁻¹) * (ε k) ^ 2 * Real.log r <
      (1 / 4096 : ℝ) * (ε k) ^ 2 * Real.log r := by
    have hfac : 0 < (ε k) ^ 2 * Real.log r := by positivity
    nlinarith
  linarith

/-- Disproof of `\eqref{est-c0-q}` at `N = 1`: no uniform `C > 0` and `ε₀ > 0` satisfy
`|quantizedCorr 1 ε r| ≤ C * ε^2 * (1 + r)^(-2) * log(2 + r)` for all `0 < ε < ε₀` and
`0 < r < ε⁻¹`. -/
theorem erratum_est_c0_q_false_at_one :
    ¬ ∃ C > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ r : ℝ, 0 < r → r < ε⁻¹ →
        |quantizedCorr 1 ε r| ≤ C * ε ^ 2 * (1 + r) ^ (-2 : ℝ) * Real.log (2 + r) := by
  rintro ⟨C, hC, ε₀, hε₀, hbound⟩
  let ε : ℕ → ℝ := fun k ↦ min (ε₀ / 2) (((k : ℝ) + 1)⁻¹)
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ lt_min (by linarith) (inv_pos.mpr (by positivity))
  have hε_lt : ∀ k, ε k < ε₀ := fun k ↦ (min_le_left _ _).trans_lt (by linarith)
  have hε_zero : Tendsto ε atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ (hε_pos k).le) (fun k ↦ min_le_right _ _)
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  exact erratum_est_c0_q_false_at_one_seq ε hε_pos hε_zero
    ⟨C, hC, fun k r hr0 hr1 ↦ hbound (ε k) (hε_pos k) (hε_lt k) r hr0 hr1⟩

/-! ### 2. Counterexample to the Printed Minus Sign in `\eqref{itera-3}` and `\hat{f}(b_k)` -/

/-- Printed nonlinearity in `\eqref{itera-3}` and `\hat{f}(b_k)` with a minus sign on the first
term `-(‖y‖^{2α} h(ε y) e^{U + c} (e^d - 1 - d))`. -/
def printedNonlin (α ε : ℝ) (h U c d : ℂ → ℝ) (y : ℂ) : ℝ :=
  -(‖y‖ ^ (2 * α) * h (ε • y) * Real.exp (U y + c y) * (Real.exp (d y) - 1 - d y)) +
    ‖y‖ ^ (2 * α) * Real.exp (U y) * (h (ε • y) * Real.exp (c y) - h 0) * d y

/-- Definitional unfolding of `printedNonlin`. -/
theorem printedNonlin_def (α ε : ℝ) (h U c d : ℂ → ℝ) (y : ℂ) :
    printedNonlin α ε h U c d y =
      -(‖y‖ ^ (2 * α) * h (ε • y) * Real.exp (U y + c y) * (Real.exp (d y) - 1 - d y)) +
        ‖y‖ ^ (2 * α) * Real.exp (U y) * (h (ε • y) * Real.exp (c y) - h 0) * d y := by rfl

/-- If `U + c` has residual `E` and `d` solves the linearized PDE with `printedNonlin` at `y ≠ 0`
with `d y ≠ 0`, then `U + c + d` fails to solve the Liouville PDE and instead leaves a strictly
positive residual equal to `2 * ‖y‖^(2α) * h(ε • y) * exp(U y + c y) * (exp(d y) - 1 - d y)`. -/
theorem erratum_itera_3_printed_nonlin_residual {α ε : ℝ} {h U c d E : ℂ → ℝ} {y : ℂ}
    (hh0 : h 0 = 8 * (1 + α) ^ 2) (hy : y ≠ 0) (hh_pos : 0 < h (ε • y))
    (hUc_c2 : ContDiffAt ℝ 2 (fun z ↦ U z + c z) y) (hd_c2 : ContDiffAt ℝ 2 d y)
    (hUc_pde : Laplacian.laplacian (fun z ↦ U z + c z) y +
      ‖y‖ ^ (2 * α) * h (ε • y) * Real.exp (U y + c y) = E y)
    (hd_pde : Laplacian.laplacian d y + 8 * (1 + α) ^ 2 * ‖y‖ ^ (2 * α) * Real.exp (U y) * d y =
      -E y - printedNonlin α ε h U c d y)
    (hd_ne : d y ≠ 0) :
    Laplacian.laplacian (fun z ↦ U z + c z + d z) y +
      ‖y‖ ^ (2 * α) * h (ε • y) * Real.exp (U y + c y + d y) =
      2 * ‖y‖ ^ (2 * α) * h (ε • y) * Real.exp (U y + c y) * (Real.exp (d y) - 1 - d y) ∧
    0 < Laplacian.laplacian (fun z ↦ U z + c z + d z) y +
      ‖y‖ ^ (2 * α) * h (ε • y) * Real.exp (U y + c y + d y) := by
  have hlap : Laplacian.laplacian (fun z ↦ U z + c z + d z) y =
      Laplacian.laplacian (fun z ↦ U z + c z) y + Laplacian.laplacian d y :=
    hUc_c2.laplacian_add hd_c2
  have heq : Laplacian.laplacian (fun z ↦ U z + c z + d z) y +
      ‖y‖ ^ (2 * α) * h (ε • y) * Real.exp (U y + c y + d y) =
      2 * ‖y‖ ^ (2 * α) * h (ε • y) * Real.exp (U y + c y) * (Real.exp (d y) - 1 - d y) := by
    rw [hlap, Real.exp_add (U y + c y) (d y)]
    rw [printedNonlin_def, hh0, Real.exp_add (U y) (c y)] at hd_pde
    rw [Real.exp_add (U y) (c y)] at hUc_pde ⊢
    linear_combination hUc_pde + hd_pde
  refine ⟨heq, ?_⟩
  rw [heq]
  have hnorm_pos : 0 < ‖y‖ ^ (2 * α) := Real.rpow_pos_of_pos (norm_pos_iff.mpr hy) _
  have hexp_sub : 0 < Real.exp (d y) - 1 - d y := by linarith [Real.add_one_lt_exp hd_ne]
  positivity

/-- Concrete counterexample on `quantizedCoeff N` at `y = 1`: for every `N : ℕ` and
`0 < ε < 1`, there exists a smooth quadratic `d : ℂ → ℝ` with `d 1 = 1` solving the linearized
equation with `printedNonlin` at `y = 1`, for which `U_N + c_ε + d` has strictly positive
Liouville PDE residual at `y = 1`. -/
theorem erratum_hat_f_quantized_counterexample (N : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ d : ℂ → ℝ, ContDiff ℝ ⊤ d ∧ d 1 = 1 ∧
      Laplacian.laplacian d 1 +
        8 * ((N : ℝ) + 1) ^ 2 * ‖(1 : ℂ)‖ ^ (2 * (N : ℝ)) *
          Real.exp (standardBubble (N : ℝ) 1) * d 1 =
        -quantizedResidual N ε ‖(1 : ℂ)‖ -
          printedNonlin (N : ℝ) ε (quantizedCoeff N) (standardBubble (N : ℝ))
            (fun z ↦ quantizedCorr N ε ‖z‖) d 1 ∧
      0 < Laplacian.laplacian (fun z ↦ standardBubble (N : ℝ) z + quantizedCorr N ε ‖z‖ + d z) 1 +
        ‖(1 : ℂ)‖ ^ (2 * (N : ℝ)) * quantizedCoeff N (ε • (1 : ℂ)) *
          Real.exp (standardBubble (N : ℝ) 1 + quantizedCorr N ε ‖(1 : ℂ)‖ + d 1) := by
  have h1mem : (1 : ℂ) ∈ ball (0 : ℂ) ε⁻¹ \ {0} := by
    refine ⟨?_, one_ne_zero⟩
    rw [mem_ball, dist_zero_right, norm_one]
    exact (one_lt_inv₀ hε).mpr hε1
  have hpde := quantizedCorr_pde N hε
  let target : ℝ := -quantizedResidual N ε ‖(1 : ℂ)‖ -
    printedNonlin (N : ℝ) ε (quantizedCoeff N) (standardBubble (N : ℝ))
      (fun z ↦ quantizedCorr N ε ‖z‖) (fun _ ↦ 1) 1 -
    8 * ((N : ℝ) + 1) ^ 2 * ‖(1 : ℂ)‖ ^ (2 * (N : ℝ)) * Real.exp (standardBubble (N : ℝ) 1) * 1
  let a : ℝ := target / 4
  let f₁ : ℂ → ℝ := fun z ↦ ‖z‖ ^ 2
  let f₂ : ℂ → ℝ := fun _ ↦ 1 - a
  let d : ℂ → ℝ := a • f₁ + f₂
  have hf₁ : ContDiff ℝ ⊤ f₁ := contDiff_norm_sq ℝ
  have hd_smooth : ContDiff ℝ ⊤ d := (contDiff_const.smul hf₁).add contDiff_const
  have hd1 : d 1 = 1 := by simp [d, f₁, f₂]
  have hlap_d : Laplacian.laplacian d 1 = target := by
    have h1c : ContDiffAt ℝ 2 f₁ 1 := hf₁.contDiffAt.of_le le_top
    have hsm : Laplacian.laplacian (a • f₁) 1 = a * 4 := by
      rw [InnerProductSpace.laplacian_smul a h1c, smul_eq_mul]
      change a * Laplacian.laplacian (fun z : ℂ ↦ ‖z‖ ^ 2) 1 = a * 4
      rw [TauCeti.laplacian_norm_sq, Complex.finrank_real_complex]; norm_num
    have ha1 : ContDiffAt ℝ 2 (a • f₁) 1 := h1c.const_smul a
    have h2c : ContDiffAt ℝ 2 f₂ 1 := contDiffAt_const
    change Laplacian.laplacian (a • f₁ + f₂) 1 = target
    rw [ContDiffAt.laplacian_add ha1 h2c, hsm]
    have h2 : Laplacian.laplacian f₂ 1 = 0 := by
      dsimp [f₂]; rw [InnerProductSpace.laplacian_const]; rfl
    rw [h2, add_zero]; dsimp [a]; ring
  have hpn_eq : printedNonlin (N : ℝ) ε (quantizedCoeff N) (standardBubble (N : ℝ))
      (fun z ↦ quantizedCorr N ε ‖z‖) d 1 =
      printedNonlin (N : ℝ) ε (quantizedCoeff N) (standardBubble (N : ℝ))
        (fun z ↦ quantizedCorr N ε ‖z‖) (fun _ ↦ 1) 1 := by
    simp only [printedNonlin_def, hd1]
  have hd_pde : Laplacian.laplacian d 1 +
      8 * ((N : ℝ) + 1) ^ 2 * ‖(1 : ℂ)‖ ^ (2 * (N : ℝ)) *
        Real.exp (standardBubble (N : ℝ) 1) * d 1 =
      -quantizedResidual N ε ‖(1 : ℂ)‖ -
        printedNonlin (N : ℝ) ε (quantizedCoeff N) (standardBubble (N : ℝ))
          (fun z ↦ quantizedCorr N ε ‖z‖) d 1 := by
    rw [hlap_d, hd1, hpn_eq]; dsimp [target]; ring
  have hres := erratum_itera_3_printed_nonlin_residual (α := (N : ℝ)) (ε := ε)
    (h := quantizedCoeff N) (U := standardBubble (N : ℝ))
    (c := fun z ↦ quantizedCorr N ε ‖z‖) (d := d) (E := fun z ↦ quantizedResidual N ε ‖z‖)
    (y := 1) (by rw [quantizedCoeff_zero]; ring) one_ne_zero (quantizedCoeff_pos N _)
    (hpde.1.contDiffAt (isOpen_ball.mem_nhds h1mem.1)) (hd_smooth.contDiffAt.of_le le_top)
    (hpde.2 1 h1mem) (by convert hd_pde using 3; ring) (by rw [hd1]; exact one_ne_zero)
  exact ⟨d, hd_smooth, hd1, hd_pde, hres.2⟩

/-- Algebraic mismatch on `quantizedCoeff N` at `y = 1` with `d(z) = ‖z‖^2`: the exact Liouville
operator on `U_N + c_ε + d` exceeds the linearized equation with `printedNonlin` by
`2 * quantizedCoeff N (ε • 1) * exp(U_N(1) + c_ε(1)) * (exp 1 - 2) > 0`. -/
theorem erratum_hat_f_quantized_norm_sq_mismatch (N : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    let d : ℂ → ℝ := fun z ↦ ‖z‖ ^ 2
    (Laplacian.laplacian (fun z ↦ standardBubble (N : ℝ) z + quantizedCorr N ε ‖z‖ + d z) 1 +
      ‖(1 : ℂ)‖ ^ (2 * (N : ℝ)) * quantizedCoeff N (ε • (1 : ℂ)) *
        Real.exp (standardBubble (N : ℝ) 1 + quantizedCorr N ε ‖(1 : ℂ)‖ + d 1)) -
    (Laplacian.laplacian d 1 +
      8 * ((N : ℝ) + 1) ^ 2 * ‖(1 : ℂ)‖ ^ (2 * (N : ℝ)) *
        Real.exp (standardBubble (N : ℝ) 1) * d 1 +
      quantizedResidual N ε ‖(1 : ℂ)‖ +
      printedNonlin (N : ℝ) ε (quantizedCoeff N) (standardBubble (N : ℝ))
        (fun z ↦ quantizedCorr N ε ‖z‖) d 1) =
    2 * quantizedCoeff N (ε • (1 : ℂ)) *
      Real.exp (standardBubble (N : ℝ) 1 + quantizedCorr N ε ‖(1 : ℂ)‖) * (Real.exp 1 - 2) ∧
    0 < 2 * quantizedCoeff N (ε • (1 : ℂ)) *
      Real.exp (standardBubble (N : ℝ) 1 + quantizedCorr N ε ‖(1 : ℂ)‖) * (Real.exp 1 - 2) := by
  intro d
  have h1mem : (1 : ℂ) ∈ ball (0 : ℂ) ε⁻¹ \ {0} := by
    refine ⟨?_, one_ne_zero⟩
    rw [mem_ball, dist_zero_right, norm_one]
    exact (one_lt_inv₀ hε).mpr hε1
  have hpde := quantizedCorr_pde N hε
  have hlap :
      Laplacian.laplacian (fun z ↦ standardBubble (N : ℝ) z + quantizedCorr N ε ‖z‖ + d z) 1 =
      Laplacian.laplacian (fun z ↦ standardBubble (N : ℝ) z + quantizedCorr N ε ‖z‖) 1 +
        Laplacian.laplacian d 1 :=
    (hpde.1.contDiffAt (isOpen_ball.mem_nhds h1mem.1)).laplacian_add
      ((contDiff_norm_sq ℝ).contDiffAt.of_le le_top)
  have heq :
      (Laplacian.laplacian (fun z ↦ standardBubble (N : ℝ) z + quantizedCorr N ε ‖z‖ + d z) 1 +
        ‖(1 : ℂ)‖ ^ (2 * (N : ℝ)) * quantizedCoeff N (ε • (1 : ℂ)) *
          Real.exp (standardBubble (N : ℝ) 1 + quantizedCorr N ε ‖(1 : ℂ)‖ + d 1)) -
      (Laplacian.laplacian d 1 +
        8 * ((N : ℝ) + 1) ^ 2 * ‖(1 : ℂ)‖ ^ (2 * (N : ℝ)) *
          Real.exp (standardBubble (N : ℝ) 1) * d 1 +
        quantizedResidual N ε ‖(1 : ℂ)‖ +
        printedNonlin (N : ℝ) ε (quantizedCoeff N) (standardBubble (N : ℝ))
          (fun z ↦ quantizedCorr N ε ‖z‖) d 1) =
      2 * quantizedCoeff N (ε • (1 : ℂ)) *
        Real.exp (standardBubble (N : ℝ) 1 + quantizedCorr N ε ‖(1 : ℂ)‖) * (Real.exp 1 - 2) := by
    have hUc := hpde.2 1 h1mem
    have hd1 : d 1 = 1 := by simp [d]
    rw [hlap, printedNonlin_def, quantizedCoeff_zero, hd1, norm_one, Real.one_rpow,
      Real.exp_add (standardBubble (N : ℝ) 1 + quantizedCorr N ε 1) 1,
      Real.exp_add (standardBubble (N : ℝ) 1) (quantizedCorr N ε 1)]
    rw [norm_one, Real.one_rpow,
      Real.exp_add (standardBubble (N : ℝ) 1) (quantizedCorr N ε 1)] at hUc
    linear_combination hUc
  refine ⟨heq, ?_⟩
  have hpos_coeff := quantizedCoeff_pos N (ε • (1 : ℂ))
  have hexp2 : (0 : ℝ) < Real.exp 1 - 2 := by linarith [Real.add_one_lt_exp one_ne_zero]
  positivity

/-! ### 3. Unboundedness of `w₂` at `α = -3/4` and `w₁` at `α = -1/2` on `(0, ∞)` -/

private lemma wronskian_invariant_hasDerivAt {α : ℝ} {g u w : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hu_c2 : ContDiffOn ℝ 2 u (Ioi 0)) (hw_c2 : ContDiffOn ℝ 2 w (Ioi 0))
    (hu_ode : deriv (deriv u) r + r⁻¹ * deriv u r +
      (8 * (1 + α) ^ 2 * r ^ (2 * α) * Real.exp (radialBubble α r) - 4 * r⁻¹ ^ 2) * u r = 0)
    (hw_ode : deriv (deriv w) r + r⁻¹ * deriv w r +
      (8 * (1 + α) ^ 2 * r ^ (2 * α) * Real.exp (radialBubble α r) - 4 * r⁻¹ ^ 2) * w r = g r) :
    HasDerivAt (fun t ↦ t * (w t * deriv u t - deriv w t * u t)) (-r * g r * u r) r := by
  have hu1 : HasDerivAt u (deriv u r) r :=
    ((hu_c2.contDiffAt (isOpen_Ioi.mem_nhds hr)).differentiableAt (by norm_num)).hasDerivAt
  have hw1 : HasDerivAt w (deriv w r) r :=
    ((hw_c2.contDiffAt (isOpen_Ioi.mem_nhds hr)).differentiableAt (by norm_num)).hasDerivAt
  have hu2_c1 : ContDiffOn ℝ 1 (deriv u) (Ioi 0) :=
    hu_c2.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hw2_c1 : ContDiffOn ℝ 1 (deriv w) (Ioi 0) :=
    hw_c2.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hu2 : HasDerivAt (deriv u) (deriv (deriv u) r) r :=
    ((hu2_c1.contDiffAt (isOpen_Ioi.mem_nhds hr)).differentiableAt (by simp)).hasDerivAt
  have hw2 : HasDerivAt (deriv w) (deriv (deriv w) r) r :=
    ((hw2_c1.contDiffAt (isOpen_Ioi.mem_nhds hr)).differentiableAt (by simp)).hasDerivAt
  have hprod := (hasDerivAt_id r).fun_mul ((hw1.fun_mul hu2).fun_sub (hw2.fun_mul hu1))
  refine hprod.congr_deriv ?_
  have hcancel : r * (r⁻¹ * deriv u r) = deriv u r := by field_simp [hr.ne']
  have hcancel2 : r * (r⁻¹ * deriv w r) = deriv w r := by field_simp [hr.ne']
  simp only [id_eq]
  linear_combination (r * w r) * hu_ode - (r * u r) * hw_ode -
    w r * hcancel + u r * hcancel2

private lemma modeLSol1_two_bounds {α r : ℝ} (hα : -1 < α) (hα1 : α < 1) (hr : 0 < r) :
    ((2 / (1 + α) - 1) * r ^ 2 ≤ modeLSol1 α 2 r) ∧
      (modeLSol1 α 2 r ≤ (2 / (1 + α) + 1) * r ^ 2) := by
  have hαp : 0 < 1 + α := by linarith
  have hpow : 0 < r ^ (2 * (1 + α)) := Real.rpow_pos_of_pos hr _
  have hden : 0 < 1 + r ^ (2 * (1 + α)) := by linarith
  have hsplit : modeLSol1 α 2 r =
      r ^ 2 * (((2 / (1 + α) + 1) + (2 / (1 + α) - 1) * r ^ (2 * (1 + α))) /
        (1 + r ^ (2 * (1 + α)))) := by
    rw [modeLSol1_def, Nat.cast_two, Real.rpow_add hr, Real.rpow_two]; ring
  rw [hsplit]
  have ha : 1 < 2 / (1 + α) := by rw [one_lt_div hαp]; linarith
  constructor
  · rw [mul_comm _ (r ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg r)
    rw [le_div_iff₀ hden]; nlinarith
  · rw [mul_comm _ (r ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg r)
    rw [div_le_iff₀ hden]; nlinarith

private lemma modeLSol2_two_bounds {α r : ℝ} (hα : -1 < α) (hα1 : α < 1) (hr : 0 < r) :
    ((2 / (1 + α) - 1) * (r ^ 2)⁻¹ ≤ modeLSol2 α 2 r) ∧
      (modeLSol2 α 2 r ≤ (2 / (1 + α) + 1) * (r ^ 2)⁻¹) := by
  have hαp : 0 < 1 + α := by linarith
  have hpow : 0 < r ^ (2 * (1 + α)) := Real.rpow_pos_of_pos hr _
  have hden : 0 < 1 + r ^ (2 * (1 + α)) := by linarith
  have hsplit : modeLSol2 α 2 r =
      (r ^ 2)⁻¹ * (((2 / (1 + α) - 1) + (2 / (1 + α) + 1) * r ^ (2 * (1 + α))) /
        (1 + r ^ (2 * (1 + α)))) := by
    rw [modeLSol2_def, Nat.cast_two, Real.rpow_add hr, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hr.le, Real.rpow_natCast]; ring
  rw [hsplit]
  have ha : 1 < 2 / (1 + α) := by rw [one_lt_div hαp]; linarith
  constructor
  · rw [mul_comm _ (r ^ 2)⁻¹]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sq_nonneg r))
    rw [le_div_iff₀ hden]; nlinarith
  · rw [mul_comm _ (r ^ 2)⁻¹]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sq_nonneg r))
    rw [div_le_iff₀ hden]; nlinarith

private lemma not_bounded_mode_two_ode {α c₁ c₂ : ℝ} (hα : -1 < α) (hα1 : α < 1)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Ioi 0))
    (hg_bd : ∀ t : ℝ, 1 ≤ t → c₁ * t⁻¹ ≤ g t ∧ g t ≤ c₂ * t⁻¹) :
    ¬ ∃ w : ℝ → ℝ, ContDiffOn ℝ 2 w (Ioi 0) ∧
      (∀ r : ℝ, 0 < r →
        deriv (deriv w) r + r⁻¹ * deriv w r +
          (8 * (1 + α) ^ 2 * r ^ (2 * α) * Real.exp (radialBubble α r) - 4 * r⁻¹ ^ 2) * w r =
          g r) ∧
      ∃ C : ℝ, ∀ r : ℝ, 0 < r → |w r| ≤ C := by
  rintro ⟨w, hw_c2, hw_ode, C, hC⟩
  let u₁ : ℝ → ℝ := modeLSol1 α 2
  let u₂ : ℝ → ℝ := modeLSol2 α 2
  let W : ℝ := modeLWronskianConst α 2
  let A : ℝ → ℝ := fun r ↦ r * (w r * deriv u₂ r - deriv w r * u₂ r)
  let B : ℝ → ℝ := fun r ↦ r * (w r * deriv u₁ r - deriv w r * u₁ r)
  have hαp : 0 < 1 + α := by linarith
  have ha_gt : 1 < 2 / (1 + α) := by rw [one_lt_div hαp]; linarith
  have ha_sub : 0 < 2 / (1 + α) - 1 := by linarith
  have ha_add : 0 < 2 / (1 + α) + 1 := by linarith
  have hW_neg : W < 0 := by
    dsimp [W]; rw [modeLWronskianConst_def, Nat.cast_two]
    nlinarith [sq_nonneg (2 / (1 + α) - 1)]
  have hnegW : 0 < -W := by linarith
  have hu₁_c2 : ContDiffOn ℝ 2 u₁ (Ioi 0) :=
    isOpen_Ioi.contDiffOn_iff.mpr fun r hr ↦ (modeLSol1_ode hα (l := 2) (by norm_num) hr).1
  have hu₂_c2 : ContDiffOn ℝ 2 u₂ (Ioi 0) :=
    isOpen_Ioi.contDiffOn_iff.mpr fun r hr ↦ (modeLSol2_ode hα (l := 2) (by norm_num) hr).1
  have hA_deriv : ∀ r : ℝ, 0 < r → HasDerivAt A (-r * g r * u₂ r) r := fun r hr ↦ by
    have hode := (modeLSol2_ode hα (l := 2) (by norm_num) hr).2
    rw [Nat.cast_two, show (2 : ℝ) ^ 2 = 4 by norm_num, ← radialBubble_def] at hode
    exact wronskian_invariant_hasDerivAt hr hu₂_c2 hw_c2 hode (hw_ode r hr)
  have hB_deriv : ∀ r : ℝ, 0 < r → HasDerivAt B (-r * g r * u₁ r) r := fun r hr ↦ by
    have hode := (modeLSol1_ode hα (l := 2) (by norm_num) hr).2
    rw [Nat.cast_two, show (2 : ℝ) ^ 2 = 4 by norm_num, ← radialBubble_def] at hode
    exact wronskian_invariant_hasDerivAt hr hu₁_c2 hw_c2 hode (hw_ode r hr)
  have hcramer : ∀ r : ℝ, 0 < r → W * w r = u₁ r * A r - u₂ r * B r := fun r hr ↦ by
    have hwr := modeL_wronskian hα (l := 2) (by norm_num) hr
    dsimp [W, A, B, u₁, u₂]
    calc modeLWronskianConst α 2 * w r
        = r * w r * (modeLWronskianConst α 2 * r⁻¹) := by field_simp [hr.ne']
      _ = r * w r * (modeLSol1 α 2 r * deriv (modeLSol2 α 2) r -
            deriv (modeLSol1 α 2) r * modeLSol2 α 2 r) := by rw [hwr]
      _ = _ := by ring
  have hWw_bd : ∀ r : ℝ, 0 < r → |W * w r| ≤ (-W) * |C| := fun r hr ↦ by
    rw [abs_mul, abs_of_neg hW_neg]
    exact mul_le_mul_of_nonneg_left ((hC r hr).trans (le_abs_self C)) hnegW.le
  have hB_cont : ContinuousOn (fun t ↦ -t * g t * u₁ t) (Ioi 0) :=
    (continuousOn_id.neg.mul hg_cont).mul hu₁_c2.continuousOn
  have hB_ftc : ∀ r : ℝ, 1 ≤ r → B r - B 1 = ∫ t in (1 : ℝ)..r, (-t * g t * u₁ t) := fun r hr ↦ by
    have hsub : uIcc (1 : ℝ) r ⊆ Ioi 0 := fun t ht ↦ by
      rw [uIcc_of_le hr] at ht; exact zero_lt_one.trans_le ht.1
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hB_deriv t (hsub ht)) (hB_cont.mono hsub).intervalIntegrable).symm
  have hB_upper : ∀ r : ℝ, 1 ≤ r →
      c₁ * (2 / (1 + α) - 1) / 3 * (r ^ 3 - 1) - B 1 ≤ -B r := fun r hr ↦ by
    have hsub : uIcc (1 : ℝ) r ⊆ Ioi 0 := fun t ht ↦ by
      rw [uIcc_of_le hr] at ht; exact zero_lt_one.trans_le ht.1
    have hle : ∫ t in (1 : ℝ)..r, c₁ * (2 / (1 + α) - 1) * t ^ 2 ≤
        ∫ t in (1 : ℝ)..r, t * g t * u₁ t := by
      refine intervalIntegral.integral_mono_on hr
        ((continuous_const.mul (continuous_pow 2)).intervalIntegrable 1 r)
        (((continuousOn_id.mul hg_cont).mul hu₁_c2.continuousOn).mono hsub).intervalIntegrable
        fun t ht ↦ ?_
      have ht0 : 0 < t := zero_lt_one.trans_le ht.1
      have htg : c₁ ≤ t * g t := by
        have := mul_le_mul_of_nonneg_left (hg_bd t ht.1).1 ht0.le
        rwa [mul_left_comm, mul_inv_cancel₀ ht0.ne', mul_one] at this
      have hu1 := (modeLSol1_two_bounds hα hα1 ht0).1
      calc c₁ * (2 / (1 + α) - 1) * t ^ 2 = c₁ * ((2 / (1 + α) - 1) * t ^ 2) := by ring
        _ ≤ t * g t * u₁ t := mul_le_mul htg hu1 (by positivity) (by linarith)
    have hneg_int :
        ∫ t in (1 : ℝ)..r, (-t * g t * u₁ t) = -(∫ t in (1 : ℝ)..r, t * g t * u₁ t) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [intervalIntegral.integral_const_mul, integral_pow] at hle
    norm_num at hle
    have hftc := hB_ftc r hr
    rw [hneg_int] at hftc
    linarith
  have hB_abs : ∀ r : ℝ, 1 ≤ r →
      |B r| ≤ |B 1| + c₂ * (2 / (1 + α) + 1) / 3 * r ^ 3 := fun r hr ↦ by
    have hsub : uIcc (1 : ℝ) r ⊆ Ioi 0 := fun t ht ↦ by
      rw [uIcc_of_le hr] at ht; exact zero_lt_one.trans_le ht.1
    have hint : |∫ t in (1 : ℝ)..r, (-t * g t * u₁ t)| ≤
        c₂ * (2 / (1 + α) + 1) / 3 * r ^ 3 := by
      calc |∫ t in (1 : ℝ)..r, (-t * g t * u₁ t)|
          ≤ ∫ t in (1 : ℝ)..r, |-t * g t * u₁ t| :=
            intervalIntegral.abs_integral_le_integral_abs hr
        _ ≤ ∫ t in (1 : ℝ)..r, c₂ * (2 / (1 + α) + 1) * t ^ 2 := by
            refine intervalIntegral.integral_mono_on hr (hB_cont.mono hsub).intervalIntegrable.abs
              ((continuous_const.mul (continuous_pow 2)).intervalIntegrable 1 r) fun t ht ↦ ?_
            have ht0 : 0 < t := zero_lt_one.trans_le ht.1
            have hgt := hg_bd t ht.1
            have htg_pos : 0 ≤ t * g t := by
              have : 0 ≤ c₁ * t⁻¹ := by positivity
              exact mul_nonneg ht0.le (this.trans hgt.1)
            have htg_le : t * g t ≤ c₂ := by
              have := mul_le_mul_of_nonneg_left hgt.2 ht0.le
              rwa [mul_left_comm, mul_inv_cancel₀ ht0.ne', mul_one] at this
            have hu1 := modeLSol1_two_bounds hα hα1 ht0
            have hu1_pos : 0 ≤ u₁ t := by
              have : 0 ≤ (2 / (1 + α) - 1) * t ^ 2 := by positivity
              exact this.trans hu1.1
            rw [show -t * g t * u₁ t = -(t * g t * u₁ t) by ring, abs_neg,
              abs_of_nonneg (mul_nonneg htg_pos hu1_pos)]
            exact (mul_le_mul htg_le hu1.2 hu1_pos hc₂.le).trans_eq (by ring)
        _ = c₂ * (2 / (1 + α) + 1) * ((r ^ 3 - 1) / 3) := by
            rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num
        _ ≤ c₂ * (2 / (1 + α) + 1) / 3 * r ^ 3 := by
            have : 0 ≤ c₂ * (2 / (1 + α) + 1) := by positivity
            nlinarith
    have htri : |B r| ≤ |B 1| + |B r - B 1| := by
      have := abs_add_le (B 1) (B r - B 1); simpa using this
    rw [hB_ftc r hr] at htri; linarith
  by_cases hA_nn : ∀ r : ℝ, 1 ≤ r → 0 ≤ A r
  · let κ : ℝ := c₁ * (2 / (1 + α) - 1) / 3
    have hκ : 0 < κ := by positivity
    let r : ℝ := max 2 (max ((2 * (|B 1| + κ)) / κ + 1)
      (((-W) * |C| + 1) / ((2 / (1 + α) - 1) * (κ / 2)) + 1))
    have hr2 : (2 : ℝ) ≤ r := le_max_left _ _
    have hr1 : (1 : ℝ) ≤ r := by linarith
    have hr0 : 0 < r := by linarith
    have hB_big : (κ / 2) * r ^ 3 ≤ -B r := by
      have hr_b : (2 * (|B 1| + κ)) / κ ≤ r := by
        have h1 : (2 * (|B 1| + κ)) / κ + 1 ≤ r :=
          (le_max_left _ _).trans (le_max_right (2 : ℝ) _)
        linarith
      have hr3 : r ≤ r ^ 3 := by
        have hsq : 1 ≤ r ^ 2 := by nlinarith
        nlinarith
      have h1 : |B 1| + κ ≤ (κ / 2) * r := by
        rw [div_le_iff₀ hκ] at hr_b; linarith
      have h2 : |B 1| + κ ≤ (κ / 2) * r ^ 3 := h1.trans (by nlinarith)
      have h3 := hB_upper r hr1
      have hB1 : B 1 ≤ |B 1| := le_abs_self _
      dsimp [κ] at h2 ⊢; linarith
    have hu₁A : 0 ≤ u₁ r * A r :=
      mul_nonneg ((show 0 ≤ (2 / (1 + α) - 1) * r ^ 2 by positivity).trans
        (modeLSol1_two_bounds hα hα1 hr0).1) (hA_nn r hr1)
    have hu₂B : (2 / (1 + α) - 1) * (κ / 2) * r ≤ -u₂ r * B r := by
      have hu2 := (modeLSol2_two_bounds hα hα1 hr0).1
      have hu2_nn : 0 ≤ u₂ r :=
        (show 0 ≤ (2 / (1 + α) - 1) * (r ^ 2)⁻¹ by positivity).trans hu2
      have hprod := mul_le_mul hu2 hB_big (by positivity) hu2_nn
      have hsimp : (2 / (1 + α) - 1) * (r ^ 2)⁻¹ * (κ / 2 * r ^ 3) =
          (2 / (1 + α) - 1) * (κ / 2) * r := by field_simp [hr0.ne']
      linarith
    have hWw_ge : (2 / (1 + α) - 1) * (κ / 2) * r ≤ W * w r := by
      rw [hcramer r hr0]; linarith
    have hr_c : ((-W) * |C| + 1) / ((2 / (1 + α) - 1) * (κ / 2)) < r := by
      have h1 : ((-W) * |C| + 1) / ((2 / (1 + α) - 1) * (κ / 2)) + 1 ≤ r :=
        (le_max_right _ _).trans (le_max_right (2 : ℝ) _)
      linarith
    have hgt : (-W) * |C| + 1 < (2 / (1 + α) - 1) * (κ / 2) * r := by
      have hden_pos : 0 < (2 / (1 + α) - 1) * (κ / 2) := by positivity
      rw [div_lt_iff₀ hden_pos] at hr_c; linarith
    have hbd := (le_abs_self (W * w r)).trans (hWw_bd r hr0)
    linarith
  · push Not at hA_nn
    obtain ⟨r₀, hr₀1, hAr₀⟩ := hA_nn
    let δ : ℝ := -A r₀
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hA_cont : ContinuousOn (fun t ↦ -t * g t * u₂ t) (Ioi 0) :=
      (continuousOn_id.neg.mul hg_cont).mul hu₂_c2.continuousOn
    have hA_le : ∀ r : ℝ, r₀ ≤ r → A r ≤ -δ := fun r hr ↦ by
      have hsub : uIcc r₀ r ⊆ Ioi 0 := fun t ht ↦ by
        rw [uIcc_of_le hr] at ht; exact zero_lt_one.trans_le (hr₀1.trans ht.1)
      have hftc : A r - A r₀ = ∫ t in r₀..r, (-t * g t * u₂ t) :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht ↦ hA_deriv t (hsub ht)) (hA_cont.mono hsub).intervalIntegrable).symm
      have hpos_int : 0 ≤ ∫ t in r₀..r, t * g t * u₂ t :=
        intervalIntegral.integral_nonneg hr fun t ht ↦ by
          have ht1 : 1 ≤ t := hr₀1.trans ht.1
          have ht0 : 0 < t := zero_lt_one.trans_le ht1
          have hgt : 0 ≤ g t := (show 0 ≤ c₁ * t⁻¹ by positivity).trans (hg_bd t ht1).1
          have hu2 : 0 ≤ u₂ t :=
            (show 0 ≤ (2 / (1 + α) - 1) * (t ^ 2)⁻¹ by positivity).trans
              (modeLSol2_two_bounds hα hα1 ht0).1
          positivity
      have hneg_int : ∫ t in r₀..r, (-t * g t * u₂ t) = -(∫ t in r₀..r, t * g t * u₂ t) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      dsimp [δ]; linarith
    let K₁ : ℝ := (2 / (1 + α) + 1) * (c₂ * (2 / (1 + α) + 1) / 3)
    let K₀ : ℝ := (2 / (1 + α) + 1) * |B 1|
    let c₀ : ℝ := (2 / (1 + α) - 1) * δ
    have hc₀ : 0 < c₀ := by positivity
    let r : ℝ := max r₀ ((K₁ + K₀ + (-W) * |C| + 1) / c₀ + 1)
    have hrr₀ : r₀ ≤ r := le_max_left _ _
    have hr1 : (1 : ℝ) ≤ r := hr₀1.trans hrr₀
    have hr0 : 0 < r := by linarith
    have hu₁A : u₁ r * A r ≤ -(c₀ * r ^ 2) := by
      have hu1 := (modeLSol1_two_bounds hα hα1 hr0).1
      have hAr := hA_le r hrr₀
      have h1 : c₀ * r ^ 2 ≤ u₁ r * (-A r) := by
        dsimp [c₀]
        calc (2 / (1 + α) - 1) * δ * r ^ 2 = ((2 / (1 + α) - 1) * r ^ 2) * δ := by ring
          _ ≤ u₁ r * (-A r) := mul_le_mul hu1 (by linarith) hδ.le
              ((show 0 ≤ (2 / (1 + α) - 1) * r ^ 2 by positivity).trans hu1)
      linarith
    have hu₂B : -u₂ r * B r ≤ K₀ + K₁ * r := by
      have hu2 := modeLSol2_two_bounds hα hα1 hr0
      have hu2_nn : 0 ≤ u₂ r :=
        (show 0 ≤ (2 / (1 + α) - 1) * (r ^ 2)⁻¹ by positivity).trans hu2.1
      have hB := hB_abs r hr1
      have hinv1 : (r ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
      have habs : |u₂ r * B r| ≤ K₀ + K₁ * r := by
        rw [abs_mul, abs_of_nonneg hu2_nn]
        calc u₂ r * |B r|
            ≤ ((2 / (1 + α) + 1) * (r ^ 2)⁻¹) * (|B 1| + c₂ * (2 / (1 + α) + 1) / 3 * r ^ 3) :=
              mul_le_mul hu2.2 hB (abs_nonneg _) (by positivity)
          _ = K₀ * (r ^ 2)⁻¹ + K₁ * ((r ^ 2)⁻¹ * r ^ 3) := by dsimp [K₀, K₁]; ring
          _ ≤ K₀ * 1 + K₁ * r := by
              have hsimp : (r ^ 2)⁻¹ * r ^ 3 = r := by field_simp [hr0.ne']
              rw [hsimp]
              have hK0 : 0 ≤ K₀ := by dsimp [K₀]; positivity
              nlinarith
          _ = K₀ + K₁ * r := by ring
      have hneg := (abs_le.mp habs).1
      linarith
    have hr_big : (K₁ + K₀ + (-W) * |C| + 1) / c₀ < r := by
      have := le_max_right r₀ ((K₁ + K₀ + (-W) * |C| + 1) / c₀ + 1)
      linarith
    have hquad : K₁ * r + K₀ + (-W) * |C| + 1 < c₀ * r ^ 2 := by
      have h1 : K₁ + K₀ + (-W) * |C| + 1 < c₀ * r := by
        rw [div_lt_iff₀ hc₀] at hr_big; linarith
      have h2 := mul_lt_mul_of_pos_right h1 hr0
      have hK0_nn : 0 ≤ K₀ := by dsimp [K₀]; positivity
      have hWC_nn : 0 ≤ (-W) * |C| := mul_nonneg hnegW.le (abs_nonneg C)
      nlinarith
    have hWw_le : W * w r < -((-W) * |C| + 1) := by
      rw [hcramer r hr0]; linarith
    have hbd := (neg_le_abs (W * w r)).trans (hWw_bd r hr0)
    linarith

/-- Disproof of the global boundedness claim for `w₂` at `α = -3/4`:
no `C²` solution on `(0, ∞)` to the inhomogeneous mode-2 ODE with right-hand side `w2Rhs (-3/4)`
is bounded on `(0, ∞)`. -/
theorem erratum_w2_unbounded_at_neg_three_fourths :
    ¬ ∃ w : ℝ → ℝ, ContDiffOn ℝ 2 w (Ioi 0) ∧
      (∀ r : ℝ, 0 < r →
        deriv (deriv w) r + r⁻¹ * deriv w r +
          (8 * (1 + (-3 / 4 : ℝ)) ^ 2 * r ^ (2 * (-3 / 4 : ℝ)) *
            Real.exp (radialBubble (-3 / 4) r) - 4 * r⁻¹ ^ 2) * w r =
          w2Rhs (-3 / 4) r) ∧
      ∃ C : ℝ, ∀ r : ℝ, 0 < r → |w r| ≤ C := by
  refine not_bounded_mode_two_ode (α := -3 / 4) (c₁ := 1 / 6) (c₂ := 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    ((w2Rhs_continuousOn (by norm_num)).mono fun _ ht ↦ ht.le) fun t ht ↦ ?_
  have ht0 : 0 < t := by linarith
  set s : ℝ := t ^ (1 / 2 : ℝ)
  have hs1 : 1 ≤ s := Real.one_le_rpow ht (by norm_num)
  have hs0 : 0 < s := by linarith
  have hs2 : s ^ 2 = t := by
    dsimp [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
  have hden_pos : 0 < 1 + s := by linarith
  have hw2 : w2Rhs (-3 / 4) t =
      t⁻¹ * ((4 / 3 : ℝ) * (s / (1 + s)) ^ 3 + (4 / 9 : ℝ) * (s / (1 + s)) ^ 3 * (1 + s)⁻¹) := by
    rw [w2Rhs_of_pos ht0, g1Profile_def, exp_neg_two_log_one_add ht0.le]
    have hexp1 : 2 + 2 * (-3 / 4 : ℝ) = 1 / 2 := by norm_num
    have hexp2 : t ^ (2 * (-3 / 4 : ℝ)) = (s ^ 3)⁻¹ := by
      rw [show (2 * (-3 / 4 : ℝ)) = -((3 : ℕ) * (1 / 2 : ℝ)) by norm_num, Real.rpow_neg ht0.le,
        mul_comm, Real.rpow_mul ht0.le, Real.rpow_natCast]
    rw [hexp1, hexp2]
    change (s ^ 3)⁻¹ * (1 + s)⁻¹ ^ 2 *
      (4 * (1 + (-3 / 4 : ℝ)) ^ 2 *
          (-(4 * (-3 / 4 : ℝ) * (1 + (-3 / 4 : ℝ)))⁻¹ * (t / (1 + s))) ^ 2 +
        -(4 * (-3 / 4 : ℝ) * (1 + (-3 / 4 : ℝ)))⁻¹ * (t / (1 + s)) * t) = _
    rw [← hs2]; field_simp [hs0.ne', hden_pos.ne']; ring
  have hrat_lo : (1 / 2 : ℝ) ≤ s / (1 + s) := by rw [le_div_iff₀ hden_pos]; linarith
  have hrat_hi : s / (1 + s) ≤ 1 := by rw [div_le_one hden_pos]; linarith
  have hinv_le : (1 + s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  rw [hw2]
  constructor
  · have hcube : (1 / 8 : ℝ) ≤ (s / (1 + s)) ^ 3 := by
      calc (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3 := by norm_num
        _ ≤ (s / (1 + s)) ^ 3 := pow_le_pow_left₀ (by norm_num) hrat_lo 3
    have hpos2 : 0 ≤ (4 / 9 : ℝ) * (s / (1 + s)) ^ 3 * (1 + s)⁻¹ := by positivity
    rw [mul_comm (1 / 6 : ℝ) t⁻¹]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr ht0.le)
  · have hcube : (s / (1 + s)) ^ 3 ≤ 1 := pow_le_one₀ (by positivity) hrat_hi
    have hcube_nn : 0 ≤ (s / (1 + s)) ^ 3 := by positivity
    rw [mul_comm (2 : ℝ) t⁻¹]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (inv_nonneg.mpr ht0.le)

/-- Disproof of the global boundedness claim for `w₁` at `α = -1/2`:
no `C²` solution on `(0, ∞)` to the inhomogeneous mode-2 ODE with right-hand side
`r^(2 + 2α) exp(U_α(r))` is bounded on `(0, ∞)`. -/
theorem erratum_w1_unbounded_at_neg_one_half :
    ¬ ∃ w : ℝ → ℝ, ContDiffOn ℝ 2 w (Ioi 0) ∧
      (∀ r : ℝ, 0 < r →
        deriv (deriv w) r + r⁻¹ * deriv w r +
          (8 * (1 + (-1 / 2 : ℝ)) ^ 2 * r ^ (2 * (-1 / 2 : ℝ)) *
            Real.exp (radialBubble (-1 / 2) r) - 4 * r⁻¹ ^ 2) * w r =
          r ^ (2 + 2 * (-1 / 2 : ℝ)) * Real.exp (radialBubble (-1 / 2) r)) ∧
      ∃ C : ℝ, ∀ r : ℝ, 0 < r → |w r| ≤ C := by
  have hcont : ContinuousOn
      (fun r : ℝ ↦ r ^ (2 + 2 * (-1 / 2 : ℝ)) * Real.exp (radialBubble (-1 / 2) r)) (Ioi 0) := by
    have hdiv : ContinuousOn (fun r : ℝ ↦ r / (1 + r) ^ 2) (Ioi 0) :=
      continuousOn_id.div (((continuous_const.add continuous_id).pow 2).continuousOn)
        fun r hr ↦ pow_ne_zero 2 (by linarith [hr.out])
    refine hdiv.congr fun r hr ↦ ?_
    rw [radialBubble_def, exp_neg_two_log_one_add hr.le,
      show (2 + 2 * (-1 / 2 : ℝ)) = 1 by norm_num, Real.rpow_one]
    dsimp only; rw [div_eq_mul_inv, inv_pow]
  refine not_bounded_mode_two_ode (α := -1 / 2) (c₁ := 1 / 4) (c₂ := 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hcont fun t ht ↦ ?_
  have ht0 : 0 < t := by linarith
  have hrhs : t ^ (2 + 2 * (-1 / 2 : ℝ)) * Real.exp (radialBubble (-1 / 2) t) =
      t / (1 + t) ^ 2 := by
    rw [radialBubble_def, exp_neg_two_log_one_add ht0.le,
      show (2 + 2 * (-1 / 2 : ℝ)) = 1 by norm_num, Real.rpow_one, div_eq_mul_inv, inv_pow]
  rw [hrhs]
  constructor
  · rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (sq_pos_of_pos (by linarith))]; nlinarith
  · rw [one_mul, inv_eq_one_div, div_le_div_iff₀ (sq_pos_of_pos (by linarith)) ht0]; nlinarith

/-! ### 4. Factor-of-2 Discrepancies in `Δ(log h_k)(0)` and Fourier Cosine Projection -/

/-- Factor-of-2 discrepancy for `h_k(x) = 8(N + 1)^2 + |x|^2`: the true value
`Δ(log h_k)(0) = (2(N + 1)^2)⁻¹` does not equal `(4(1 + N)^2)⁻¹`. -/
theorem erratum_laplacian_log_quantizedCoeff_zero_ne (N : ℕ) :
    Laplacian.laplacian (fun x ↦ Real.log (quantizedCoeff N x)) 0 ≠
      (4 * (1 + (N : ℝ)) ^ 2)⁻¹ := by
  rw [laplacian_log_quantizedCoeff_zero]
  have hN : (0 : ℝ) < ((N : ℝ) + 1) ^ 2 := by positivity
  intro h
  have hinv := congrArg Inv.inv h
  simp only [inv_inv] at hinv
  linarith [show (1 + (N : ℝ)) ^ 2 = ((N : ℝ) + 1) ^ 2 by ring]

private lemma integral_cos_mul_cos_two_pi {l : ℕ} (hl : 1 ≤ l) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((l : ℝ) * θ) * Real.cos ((l : ℝ) * θ) = Real.pi := by
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hl)
  let F : ℝ → ℝ := fun θ ↦ θ / 2 + Real.sin (2 * (l : ℝ) * θ) / (4 * (l : ℝ))
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt F (Real.cos ((l : ℝ) * θ) * Real.cos ((l : ℝ) * θ)) θ := fun θ _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.sin (2 * (l : ℝ) * x) / (4 * (l : ℝ)))
        (Real.cos (2 * (l : ℝ) * θ) * (2 * (l : ℝ)) / (4 * (l : ℝ))) θ :=
      ((Real.hasDerivAt_sin (2 * (l : ℝ) * θ)).comp θ
        ((hasDerivAt_id θ).const_mul (2 * (l : ℝ)) |>.congr_deriv (mul_one _))).div_const _
    refine (h1.fun_add h2).congr_deriv ?_
    have hcos : Real.cos (2 * (l : ℝ) * θ) = 2 * Real.cos ((l : ℝ) * θ) ^ 2 - 1 := by
      rw [mul_assoc, Real.cos_two_mul]
    rw [hcos]; field_simp [hl0]; ring
  have hcont : Continuous (fun θ : ℝ ↦ Real.cos ((l : ℝ) * θ) * Real.cos ((l : ℝ) * θ)) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have hsin : Real.sin (2 * (l : ℝ) * (2 * Real.pi)) = 0 := by
    rw [show 2 * (l : ℝ) * (2 * Real.pi) = ((4 * l : ℕ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi (4 * l)
  dsimp [F]; rw [hsin, mul_zero, Real.sin_zero]; ring

/-- Normalization discrepancy for cosine Fourier projections: for every `l ≥ 1`, multiplying the
cosine projection integral on `[0, 2π]` by `(2π)⁻¹` maps `θ ↦ cos(l θ)` to `1 / 2 ≠ 1`. -/
theorem erratum_fourier_cos_proj_half {l : ℕ} (hl : 1 ≤ l) :
    (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((l : ℝ) * θ) * Real.cos ((l : ℝ) * θ) = 1 / 2 ∧
    (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((l : ℝ) * θ) * Real.cos ((l : ℝ) * θ) ≠ 1 := by
  rw [integral_cos_mul_cos_two_pi hl]
  have hval : (2 * Real.pi)⁻¹ * Real.pi = 1 / 2 := by field_simp [Real.pi_ne_zero]
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Correct normalization of the cosine Fourier coefficient for `l ≥ 1`: multiplying by `π⁻¹`
maps `θ ↦ cos(l θ)` to `1`. -/
theorem erratum_fourier_cos_proj_pi_inv {l : ℕ} (hl : 1 ≤ l) :
    Real.pi⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((l : ℝ) * θ) * Real.cos ((l : ℝ) * θ) = 1 := by
  rw [integral_cos_mul_cos_two_pi hl, inv_mul_cancel₀ Real.pi_ne_zero]

end Papers.arxiv_2305_07264
