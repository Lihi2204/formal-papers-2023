module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Fasondini, J. R. King, J. A. C.
   Weideman, "Complex-plane singularity dynamics for blow up in a nonlinear heat equation:
   analysis and computation", arXiv:2308.03452, https://arxiv.org/abs/2308.03452, DOI:
   https://doi.org/10.1088/1361-6544/ad700b. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Interval.Finset.Defs

import PaperLib.Analysis.ODE.RiccatiBlowUp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.Interval.Finset.Nat

/-!
# Nonlinear ODE `φ'' - φ' = φ^2`: Branch-Point Expansion, Exponential Series, and Blow-Up

Local branch-point expansion, exponential series, periodicity, ray reductions, and real blow-up.

## Main declarations
* `IsComplexSec4ODEOn`, `IsRealSec4ODEOn`, `IsRealSec4ODEOn_neg_iff`: ODE predicates & reversal.
* `odeLocalLogExp`, `hasDerivAt_odeLocalLogExp`, `hasDerivAt_deriv_odeLocalLogExp`,
  `odeLocalLogExpRem`, `odeLocalLogExp_residual`: branch-point expansion & `O(ζ^3 log^2 ζ)`.
* `odeExpCoeff`, `odeExpCoeffReal`, `norm_odeExpCoeff_le`, `odeExpSeries`, `summable_odeExpSeries`,
  `hasDerivAt_odeExpSeries`, `odeExpSeries_solves_ode`, `odeExpSeries_asympt`,
  `odeExpSeries_periodic_two_pi_mul_I`, `odeExpSeries_real_ray`, `odeExpSeries_odd_pi_ray`:
  exponential series, convergence, asymptotics, periodicity, and ray reductions.
* `real_ode_lifespan_le_of_pos_initial`, `real_ode_blowup_of_pos_initial`,
  `real_ode_blowup_of_diff_pos`, `odeExpSeries_real_blowup`, `real_ode_except3_blowup`: blow-up.

## Source correspondence
`main_Nonlinearity.tex` (`arXiv:2308.03452`): Section 4 (line 710)
and Appendix B (lines 1866–1936, 2046–2054).

## Formalization Notes
None.
-/

@[expose] public section
noncomputable section
open Real Complex Set Filter Asymptotics
open scoped Topology
namespace Papers.arxiv_2308_03452

/-! ### 1. ODE Predicates and Local Movable Branch-Point Expansion -/

/-- Complex classical solution to `φ'' - φ' = φ ^ 2` on `Ω ⊆ ℂ`. -/
def IsComplexSec4ODEOn (φ : ℂ → ℂ) (Ω : Set ℂ) : Prop :=
  ∀ z ∈ Ω, DifferentiableAt ℂ φ z ∧ DifferentiableAt ℂ (deriv φ) z ∧
    deriv (deriv φ) z - deriv φ z = (φ z) ^ 2

/-- Unfolding lemma for `IsComplexSec4ODEOn`. -/
theorem isComplexSec4ODEOn_def (φ : ℂ → ℂ) (Ω : Set ℂ) :
    IsComplexSec4ODEOn φ Ω ↔ ∀ z ∈ Ω, DifferentiableAt ℂ φ z ∧ DifferentiableAt ℂ (deriv φ) z ∧
      deriv (deriv φ) z - deriv φ z = (φ z) ^ 2 := Iff.rfl

/-- Real classical solution to `φ'' - φ' = φ ^ 2` on `S ⊆ ℝ`. -/
def IsRealSec4ODEOn (φ : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ x ∈ S, DifferentiableAt ℝ φ x ∧ DifferentiableAt ℝ (deriv φ) x ∧
    deriv (deriv φ) x - deriv φ x = (φ x) ^ 2

/-- Unfolding lemma for `IsRealSec4ODEOn`. -/
theorem isRealSec4ODEOn_def (φ : ℝ → ℝ) (S : Set ℝ) :
    IsRealSec4ODEOn φ S ↔ ∀ x ∈ S, DifferentiableAt ℝ φ x ∧ DifferentiableAt ℝ (deriv φ) x ∧
      deriv (deriv φ) x - deriv φ x = (φ x) ^ 2 := Iff.rfl

/-- Time-reversal equivalence: `φ` solves `φ'' - φ' = φ^2` on `S` iff `ψ(t) = φ(-t)` solves
`ψ'' + ψ' = ψ^2` at every `t` with `-t ∈ S`. -/
theorem IsRealSec4ODEOn_neg_iff (φ : ℝ → ℝ) (S : Set ℝ) :
    IsRealSec4ODEOn φ S ↔ ∀ t, -t ∈ S → DifferentiableAt ℝ (fun s ↦ φ (-s)) t ∧
      DifferentiableAt ℝ (deriv (fun s ↦ φ (-s))) t ∧
      deriv (deriv (fun s ↦ φ (-s))) t + deriv (fun s ↦ φ (-s)) t = (φ (-t)) ^ 2 := by
  have hdf : deriv (fun s ↦ φ (-s)) = fun s ↦ -deriv φ (-s) := funext (deriv_comp_neg φ)
  have hd2 (t : ℝ) : deriv (deriv (fun s ↦ φ (-s))) t = deriv (deriv φ) (-t) := by
    rw [hdf, show (fun s ↦ -deriv φ (-s)) = -fun s ↦ deriv φ (-s) from rfl, deriv.neg,
      deriv_comp_neg (deriv φ), neg_neg]
  refine ⟨fun hφ t ht ↦ ?_, fun hψ x hx ↦ ?_⟩
  · obtain ⟨h1, h2, _⟩ := hφ (-t) ht
    exact ⟨differentiableAt_comp_neg.mpr h1, by rw [hdf]; exact
      (differentiableAt_comp_neg.mpr h2).neg, by rw [hd2 t, deriv_comp_neg φ t]; linarith⟩
  · obtain ⟨h1, h2, heq⟩ := hψ (-x) (by simpa using hx); rw [hdf] at h2
    have h2' := differentiableAt_comp_neg.mp (by simpa using h2.fun_neg)
    have ha := hd2 (-x); have hb := deriv_comp_neg φ (-x); simp only [neg_neg] at ha hb heq
    exact ⟨by simpa using differentiableAt_comp_neg.mp h1, by simpa using h2',
      by rw [ha, hb] at heq; linarith⟩

/-- Eight-term local logarithmic branch-point expansion of `φ'' - φ' = φ^2` around `ζ = 0`. -/
def odeLocalLogExp (b : ℂ) (ζ : ℂ) : ℂ :=
  6 / ζ ^ 2 + 6 / (5 * ζ) - 1 / 50 + ζ / 250 - 7 * ζ ^ 2 / 5000 +
    79 * ζ ^ 3 / 75000 + (18 : ℂ) / 21875 * ζ ^ 4 * Complex.log ζ + b * ζ ^ 4

private lemma hasDerivAt_inv_pow {n : ℕ} (hn : n ≠ 0) {ζ : ℂ} (hζ : ζ ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ w⁻¹ ^ n) (-(n : ℂ) / ζ ^ (n + 1)) ζ := by
  rw [show (fun w : ℂ ↦ w⁻¹ ^ n) = fun w ↦ (w ^ n)⁻¹ by ext w; rw [inv_pow]]
  rcases n with _ | m <;> [contradiction; skip]
  convert (hasDerivAt_pow (m + 1) ζ).inv (pow_ne_zero _ hζ) using 1
  simp only [Nat.add_sub_cancel]; field_simp [hζ]; ring

private lemma hasDerivAt_pow_mul_log {n : ℕ} (hn : 1 ≤ n) {ζ : ℂ} (hζ : ζ ∈ Complex.slitPlane) :
    HasDerivAt (fun w : ℂ ↦ w ^ n * Complex.log w)
      ((n : ℂ) * ζ ^ (n - 1) * Complex.log ζ + ζ ^ (n - 1)) ζ := by
  rcases n with _ | m <;> [omega; skip]
  convert (hasDerivAt_pow (m + 1) ζ).mul (Complex.hasDerivAt_log hζ) using 1
  simp only [Nat.add_sub_cancel]; field_simp [Complex.slitPlane_ne_zero hζ]; ring

/-- Exact first complex derivative of `odeLocalLogExp b` on `Complex.slitPlane`. -/
theorem hasDerivAt_odeLocalLogExp (b : ℂ) {ζ : ℂ} (hζ : ζ ∈ Complex.slitPlane) :
    HasDerivAt (odeLocalLogExp b)
      (-12 / ζ ^ 3 - 6 / (5 * ζ ^ 2) + 1 / 250 - 7 * ζ / 2500 + 79 * ζ ^ 2 / 25000 +
        (72 : ℂ) / 21875 * ζ ^ 3 * Complex.log ζ + ((18 : ℂ) / 21875 + 4 * b) * ζ ^ 3) ζ := by
  have hζ0 := Complex.slitPlane_ne_zero hζ
  convert (((hasDerivAt_inv_pow (n := 2) (by decide) hζ0).const_mul (6 : ℂ)).add
    ((hasDerivAt_inv_pow (n := 1) (by decide) hζ0).const_mul ((6 : ℂ) / 5)) |>.add
    ((((hasDerivAt_const ζ (-1 / 50 : ℂ)).add ((hasDerivAt_id ζ).div_const (250 : ℂ))).sub
      (((hasDerivAt_pow 2 ζ).const_mul (7 : ℂ)).div_const (5000 : ℂ))).add
      (((hasDerivAt_pow 3 ζ).const_mul (79 : ℂ)).div_const (75000 : ℂ)))).add
    (((hasDerivAt_pow_mul_log (n := 4) (by decide) hζ).const_mul ((18 : ℂ) / 21875)).add
      ((hasDerivAt_pow 4 ζ).const_mul b)) using 1
  · ext w; dsimp [odeLocalLogExp]; simp only [inv_pow]; ring
  · push_cast; ring

/-- Exact second complex derivative of `odeLocalLogExp b` on `Complex.slitPlane`. -/
theorem hasDerivAt_deriv_odeLocalLogExp (b : ℂ) {ζ : ℂ} (hζ : ζ ∈ Complex.slitPlane) :
    HasDerivAt (deriv (odeLocalLogExp b))
      (36 / ζ ^ 4 + 12 / (5 * ζ ^ 3) - 7 / 2500 + 79 * ζ / 12500 +
        (216 : ℂ) / 21875 * ζ ^ 2 * Complex.log ζ + ((18 : ℂ) / 3125 + 12 * b) * ζ ^ 2) ζ := by
  have hζ0 := Complex.slitPlane_ne_zero hζ
  refine ((((hasDerivAt_inv_pow (n := 3) (by decide) hζ0).const_mul (-12 : ℂ)).add
    ((hasDerivAt_inv_pow (n := 2) (by decide) hζ0).const_mul ((-6 : ℂ) / 5)) |>.add
    (((hasDerivAt_const ζ (1 / 250 : ℂ)).sub
      (((hasDerivAt_id ζ).const_mul (7 : ℂ)).div_const (2500 : ℂ))).add
      (((hasDerivAt_pow 2 ζ).const_mul (79 : ℂ)).div_const (25000 : ℂ)))).add
    (((hasDerivAt_pow_mul_log (n := 3) (by decide) hζ).const_mul ((72 : ℂ) / 21875)).add
      ((hasDerivAt_pow 3 ζ).const_mul ((18 : ℂ) / 21875 + 4 * b)))
    |>.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Filter.eventually_of_mem (Complex.isOpen_slitPlane.mem_nhds hζ)
      fun w hw ↦ (hasDerivAt_odeLocalLogExp b hw).deriv] with w hw
    rw [hw]; dsimp; simp only [inv_pow]; ring
  · push_cast; ring

/-- Exact `ζ^3`-factored residual factor for `odeLocalLogExp b`. -/
def odeLocalLogExpRem (b ζ : ℂ) : ℂ :=
  (-101 / 131250 - 32 * b / 5) + (-779 / 75000000 + b / 25) * ζ +
    (553 / 187500000 - b / 125) * ζ ^ 2 + (-6241 / 5625000000 + 7 * b / 2500) * ζ ^ 3 +
    (-79 * b / 37500) * ζ ^ 4 + (-(b ^ 2)) * ζ ^ 5 +
    ((-576 / 109375 : ℂ) + (18 / 546875) * ζ + (-18 / 2734375) * ζ ^ 2 +
      (9 / 3906250) * ζ ^ 3 + (-237 / 136718750) * ζ ^ 4 + (-(36 * b / 21875)) * ζ ^ 5) *
        Complex.log ζ + ((-324 / 478515625 : ℂ) * ζ ^ 5) * (Complex.log ζ) ^ 2

private lemma norm_poly5_le {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) (a0 a1 a2 a3 a4 a5 : ℂ) :
    ‖a0 + a1 * ζ + a2 * ζ ^ 2 + a3 * ζ ^ 3 + a4 * ζ ^ 4 + a5 * ζ ^ 5‖ ≤
      ‖a0‖ + ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖a4‖ + ‖a5‖ := by
  have ht (c : ℂ) (k : ℕ) : ‖c * ζ ^ k‖ ≤ ‖c‖ := (norm_mul _ _).trans_le (mul_le_of_le_one_right
    (norm_nonneg _) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hζ))
  linarith [norm_add_le (a0 + a1 * ζ + a2 * ζ ^ 2 + a3 * ζ ^ 3 + a4 * ζ ^ 4) (a5 * ζ ^ 5),
    norm_add_le (a0 + a1 * ζ + a2 * ζ ^ 2 + a3 * ζ ^ 3) (a4 * ζ ^ 4),
    norm_add_le (a0 + a1 * ζ + a2 * ζ ^ 2) (a3 * ζ ^ 3), norm_add_le (a0 + a1 * ζ) (a2 * ζ ^ 2),
    norm_add_le a0 (a1 * ζ), show ‖a1 * ζ‖ ≤ ‖a1‖ by simpa using ht a1 1,
    ht a2 2, ht a3 3, ht a4 4, ht a5 5]

/-- Residual of `odeLocalLogExp b`: cancellation through `ζ^2` and `ζ^2 * log ζ` on
`Complex.slitPlane`, leaving `O(ζ^3 * (log ζ)^2)` as `ζ → 0`. -/
theorem odeLocalLogExp_residual (b : ℂ) :
    (∀ ζ ∈ Complex.slitPlane, deriv (deriv (odeLocalLogExp b)) ζ - deriv (odeLocalLogExp b) ζ -
        (odeLocalLogExp b ζ) ^ 2 = ζ ^ 3 * odeLocalLogExpRem b ζ) ∧
      (fun ζ ↦ deriv (deriv (odeLocalLogExp b)) ζ - deriv (odeLocalLogExp b) ζ -
        (odeLocalLogExp b ζ) ^ 2) =O[𝓝[Complex.slitPlane] 0]
          (fun ζ ↦ ζ ^ 3 * (Complex.log ζ) ^ 2) := by
  have hid : ∀ ζ ∈ Complex.slitPlane, deriv (deriv (odeLocalLogExp b)) ζ -
      deriv (odeLocalLogExp b) ζ - (odeLocalLogExp b ζ) ^ 2 = ζ ^ 3 * odeLocalLogExpRem b ζ :=
    fun ζ hζ ↦ by
      rw [(hasDerivAt_deriv_odeLocalLogExp b hζ).deriv, (hasDerivAt_odeLocalLogExp b hζ).deriv]
      dsimp [odeLocalLogExp, odeLocalLogExpRem]; field_simp [Complex.slitPlane_ne_zero hζ]; ring
  let C0 : ℝ := ‖-101 / 131250 - 32 * b / 5‖ + ‖-779 / 75000000 + b / 25‖ +
    ‖553 / 187500000 - b / 125‖ + ‖-6241 / 5625000000 + 7 * b / 2500‖ +
    ‖-79 * b / 37500‖ + ‖-(b ^ 2)‖
  let C1 : ℝ := ‖(-576 / 109375 : ℂ)‖ + ‖(18 / 546875 : ℂ)‖ + ‖(-18 / 2734375 : ℂ)‖ +
    ‖(9 / 3906250 : ℂ)‖ + ‖(-237 / 136718750 : ℂ)‖ + ‖-(36 * b / 21875)‖
  refine ⟨hid, Asymptotics.isBigO_iff.mpr ⟨C0 + C1 + ‖(-324 / 478515625 : ℂ)‖, ?_⟩⟩
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) (Real.exp_pos (-1)))] with ζ hζ hballζ
  have hlt : ‖ζ‖ < Real.exp (-1) := by simpa [Metric.mem_ball, dist_zero_right] using hballζ
  have hle1 : ‖ζ‖ ≤ 1 := hlt.le.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hlog : 1 ≤ ‖Complex.log ζ‖ := (show 1 ≤ |(Complex.log ζ).re| by
    have := Real.log_le_log (norm_pos_iff.mpr (Complex.slitPlane_ne_zero hζ)) hlt.le
    rw [Real.log_exp, ← Complex.log_re] at this; linarith [neg_le_abs (Complex.log ζ).re]).trans
    (Complex.abs_re_le_norm _)
  have htri : ‖odeLocalLogExpRem b ζ‖ ≤
      C0 + C1 * ‖Complex.log ζ‖ + ‖(-324 / 478515625 : ℂ)‖ * ‖Complex.log ζ‖ ^ 2 := by
    dsimp only [odeLocalLogExpRem]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (norm_poly5_le hle1 _ _ _ _ _ _) ?_)) ?_)
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (norm_poly5_le hle1 _ _ _ _ _ _)
        (by positivity)
    · rw [norm_mul, norm_pow, norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hle1)) (sq_nonneg _)
  have hC01 : 0 ≤ C0 ∧ 0 ≤ C1 := by dsimp [C0, C1]; exact ⟨by positivity, by positivity⟩
  rw [hid ζ hζ, norm_mul, norm_mul, norm_pow, norm_pow]
  exact (mul_le_mul_of_nonneg_left (show ‖odeLocalLogExpRem b ζ‖ ≤
      (C0 + C1 + ‖(-324 / 478515625 : ℂ)‖) * ‖Complex.log ζ‖ ^ 2 by
    nlinarith [htri, hC01.1, hC01.2, show 1 ≤ ‖Complex.log ζ‖ ^ 2 by nlinarith,
      show ‖Complex.log ζ‖ ≤ ‖Complex.log ζ‖ ^ 2 by nlinarith]) (by positivity)).trans_eq (by ring)

/-! ### 2. Convergent Exponential Series Solution -/

/-- Coefficients `c_k(a)` of the exponential series `∑' k ≥ 1, c_k exp(k z)`. -/
def odeExpCoeff (a : ℂ) : ℕ → ℂ
  | 0 => 0 | 1 => a
  | k + 2 => (1 / (((k + 1 : ℕ) : ℂ) * ((k + 2 : ℕ) : ℂ))) *
      ∑ j ∈ (Finset.Icc 1 (k + 1)).attach, odeExpCoeff a j.1 * odeExpCoeff a (k + 2 - j.1)
termination_by n => n
decreasing_by all_goals have hj := Finset.mem_Icc.mp j.2; omega

@[simp] theorem odeExpCoeff_zero (a : ℂ) : odeExpCoeff a 0 = 0 := by simp [odeExpCoeff]
@[simp] theorem odeExpCoeff_one (a : ℂ) : odeExpCoeff a 1 = a := by simp [odeExpCoeff]

/-- Recurrence formula for `odeExpCoeff a (k + 2)`. -/
theorem odeExpCoeff_succ_succ (a : ℂ) (k : ℕ) :
    odeExpCoeff a (k + 2) = (1 / (((k + 1 : ℕ) : ℂ) * ((k + 2 : ℕ) : ℂ))) *
      ∑ j ∈ Finset.Icc 1 (k + 1), odeExpCoeff a j * odeExpCoeff a (k + 2 - j) := by
  rw [odeExpCoeff]; congr 1; exact Finset.sum_attach (Finset.Icc 1 (k + 1))
    (fun j ↦ odeExpCoeff a j * odeExpCoeff a (k + 2 - j))

/-- Real-valued exponential-series coefficients `c_k(a)` for `a : ℝ`. -/
def odeExpCoeffReal (a : ℝ) : ℕ → ℝ
  | 0 => 0 | 1 => a
  | k + 2 => (1 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ))) *
      ∑ j ∈ (Finset.Icc 1 (k + 1)).attach, odeExpCoeffReal a j.1 * odeExpCoeffReal a (k + 2 - j.1)
termination_by n => n
decreasing_by all_goals have hj := Finset.mem_Icc.mp j.2; omega

@[simp] theorem odeExpCoeffReal_zero (a : ℝ) : odeExpCoeffReal a 0 = 0 := by simp [odeExpCoeffReal]
@[simp] theorem odeExpCoeffReal_one (a : ℝ) : odeExpCoeffReal a 1 = a := by simp [odeExpCoeffReal]

/-- Recurrence formula for `odeExpCoeffReal a (k + 2)`. -/
theorem odeExpCoeffReal_succ_succ (a : ℝ) (k : ℕ) :
    odeExpCoeffReal a (k + 2) = (1 / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ))) *
      ∑ j ∈ Finset.Icc 1 (k + 1), odeExpCoeffReal a j * odeExpCoeffReal a (k + 2 - j) := by
  rw [odeExpCoeffReal]; congr 1; exact Finset.sum_attach (Finset.Icc 1 (k + 1))
    (fun j ↦ odeExpCoeffReal a j * odeExpCoeffReal a (k + 2 - j))

/-- Compatibility of `odeExpCoeff` and `odeExpCoeffReal` for real parameters `a : ℝ`. -/
theorem odeExpCoeff_ofReal (a : ℝ) (k : ℕ) :
    odeExpCoeff (a : ℂ) k = ((odeExpCoeffReal a k : ℝ) : ℂ) := by
  induction k using Nat.strong_induction_on with | ind n ih =>
    rcases n with _ | _ | k <;> [simp; simp; skip]
    rw [odeExpCoeff_succ_succ, odeExpCoeffReal_succ_succ]; simp only [Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast, Complex.ofReal_sum]
    exact congrArg _ (Finset.sum_congr rfl fun j hj ↦ by
      have hjm := Finset.mem_Icc.mp hj; rw [ih j (by omega), ih (k + 2 - j) (by omega)])

/-- Positivity of `odeExpCoeffReal a k` for `a > 0` and `k ≥ 1`. -/
theorem odeExpCoeffReal_pos {a : ℝ} (ha : 0 < a) : ∀ {k : ℕ}, 1 ≤ k → 0 < odeExpCoeffReal a k := by
  intro k; induction k using Nat.strong_induction_on with | ind n ih =>
    intro hn; rcases n with _ | _ | k <;> [omega; simpa using ha; skip]
    rw [odeExpCoeffReal_succ_succ]; refine mul_pos (by positivity)
      (Finset.sum_pos (fun j hj ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩)
    have hjm := Finset.mem_Icc.mp hj
    exact mul_pos (ih j (by omega) hjm.1) (ih (k + 2 - j) (by omega) (by omega))

private lemma odeExpCoeff_neg (a : ℂ) (k : ℕ) :
    odeExpCoeff (-a) k = (-1 : ℂ) ^ k * odeExpCoeff a k := by
  induction k using Nat.strong_induction_on with | ind n ih =>
    rcases n with _ | _ | k <;> [simp; simp; skip]
    rw [odeExpCoeff_succ_succ, odeExpCoeff_succ_succ, mul_left_comm]; congr 1; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj ↦ by
      have := Finset.mem_Icc.mp hj; rw [ih j (by omega), ih (k + 2 - j) (by omega),
        mul_mul_mul_comm, ← pow_add, show j + (k + 2 - j) = k + 2 by omega]

private lemma norm_odeExpCoeff_le_div (a : ℂ) :
    ∀ {k : ℕ}, 1 ≤ k → ‖odeExpCoeff a k‖ ≤ ‖a‖ ^ k / (k : ℝ) := by
  intro k; induction k using Nat.strong_induction_on with | ind n ih =>
    intro hn; rcases n with _ | _ | k <;> [omega; simp; skip]
    rw [odeExpCoeff_succ_succ, norm_mul, one_div, norm_inv, norm_mul,
      Complex.norm_natCast, Complex.norm_natCast]
    have hsum : ‖∑ j ∈ Finset.Icc 1 (k + 1), odeExpCoeff a j * odeExpCoeff a (k + 2 - j)‖ ≤
        ((k + 1 : ℕ) : ℝ) * ‖a‖ ^ (k + 2) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ ‖a‖ ^ (k + 2))
        fun j hj ↦ ?_).trans_eq (by simp [Nat.card_Icc]))
      have hle {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m < k + 2) : ‖odeExpCoeff a m‖ ≤ ‖a‖ ^ m :=
        (ih m hm2 hm1).trans (div_le_self (by positivity) (by exact_mod_cast hm1))
      have hjm := Finset.mem_Icc.mp hj; rw [norm_mul]
      exact (mul_le_mul (hle hjm.1 (by omega)) (hle (by omega) (by omega)) (norm_nonneg _)
        (by positivity)).trans_eq (by rw [← pow_add, show j + (k + 2 - j) = k + 2 by omega])
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
      (by field_simp [show ((k + 1 : ℕ) : ℝ) ≠ 0 by positivity])

/-- Uniform geometric coefficient bound `‖odeExpCoeff a k‖ ≤ ‖a‖ ^ k`. -/
theorem norm_odeExpCoeff_le (a : ℂ) (k : ℕ) : ‖odeExpCoeff a k‖ ≤ ‖a‖ ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk; · simp
  · exact (norm_odeExpCoeff_le_div a hk).trans (div_le_self (by positivity) (by exact_mod_cast hk))

/-- Exponential series solution `∑' k : ℕ, odeExpCoeff a k * exp (k * z)` to `φ'' - φ' = φ^2`. -/
def odeExpSeries (a z : ℂ) : ℂ := ∑' k : ℕ, odeExpCoeff a k * Complex.exp ((k : ℂ) * z)

/-- Definitional unfolding of `odeExpSeries`. -/
theorem odeExpSeries_def (a z : ℂ) :
    odeExpSeries a z = ∑' k : ℕ, odeExpCoeff a k * Complex.exp ((k : ℂ) * z) := rfl

private lemma norm_exp_nat_mul (k : ℕ) (z : ℂ) :
    ‖Complex.exp ((k : ℂ) * z)‖ = (Real.exp z.re) ^ k := by
  rw [Complex.norm_exp, show ((k : ℂ) * z).re = (k : ℝ) * z.re by simp, Real.exp_nat_mul]

private lemma summable_odeExpSeries_norm_pow (m : ℕ) {a z : ℂ} (hz : ‖a‖ * Real.exp z.re < 1) :
    Summable (fun k : ℕ ↦ ‖(k : ℂ) ^ m * odeExpCoeff a k * Complex.exp ((k : ℂ) * z)‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (summable_pow_mul_geometric_of_norm_lt_one m
      (by rwa [Real.norm_of_nonneg (mul_nonneg (norm_nonneg a) (Real.exp_pos z.re).le)]))
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, norm_exp_nat_mul]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_odeExpCoeff_le a k)
    (by positivity)) (by positivity)).trans_eq (by rw [mul_pow]; ring)

/-- Absolute convergence of `odeExpSeries` and its first two termwise derivatives on
`‖a‖ * Real.exp z.re < 1`. -/
theorem summable_odeExpSeries {a z : ℂ} (hz : ‖a‖ * Real.exp z.re < 1) :
    Summable (fun k : ℕ ↦ ‖odeExpCoeff a k * Complex.exp ((k : ℂ) * z)‖) ∧
      Summable (fun k : ℕ ↦ ‖(k : ℂ) * odeExpCoeff a k * Complex.exp ((k : ℂ) * z)‖) ∧
      Summable (fun k : ℕ ↦ ‖(k : ℂ) ^ 2 * odeExpCoeff a k * Complex.exp ((k : ℂ) * z)‖) :=
  ⟨by simpa using summable_odeExpSeries_norm_pow 0 hz,
   by simpa using summable_odeExpSeries_norm_pow 1 hz, summable_odeExpSeries_norm_pow 2 hz⟩

private lemma odeExpCoeff_ode_eq (a : ℂ) (n : ℕ) :
    ((n : ℂ) ^ 2 - (n : ℂ)) * odeExpCoeff a n =
      ∑ k ∈ Finset.range (n + 1), odeExpCoeff a k * odeExpCoeff a (n - k) := by
  rcases n with _ | _ | m <;> [simp; simp [Finset.sum_range_succ]; skip]
  have hc : (((m + 2 : ℕ) : ℂ) ^ 2 - ((m + 2 : ℕ) : ℂ)) *
      (1 / (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ))) = 1 := by
    push_cast; field_simp [show (m : ℂ) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero m,
      show (m : ℂ) + 2 ≠ 0 by exact_mod_cast Nat.succ_ne_zero (m + 1)]; ring
  rw [odeExpCoeff_succ_succ, ← mul_assoc, hc, one_mul, Finset.sum_range_succ, Nat.sub_self,
    odeExpCoeff_zero, mul_zero, add_zero, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot
      (by omega : 0 < m + 2), Nat.sub_zero, odeExpCoeff_zero, zero_mul, zero_add]; congr 1

private lemma odeExpSeries_hasDerivAt_pow (a : ℂ) {z₀ : ℂ} (hz₀ : ‖a‖ * Real.exp z₀.re < 1)
    (m : ℕ) :
    HasDerivAt (fun z ↦ ∑' k : ℕ, (k : ℂ) ^ m * odeExpCoeff a k * Complex.exp ((k : ℂ) * z))
      (∑' k : ℕ, (k : ℂ) ^ (m + 1) * odeExpCoeff a k * Complex.exp ((k : ℂ) * z₀)) z₀ := by
  let r : ℝ := (‖a‖ * Real.exp z₀.re + 1) / 2; have hr_pos : 0 < r := by dsimp [r]; positivity
  obtain ⟨B, hz₀B, hBr⟩ : ∃ B : ℝ, z₀.re < B ∧ ‖a‖ * Real.exp B ≤ r := by
    by_cases ha : a = 0; · exact ⟨z₀.re + 1, by linarith, by simp [ha, hr_pos.le]⟩
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha; refine ⟨Real.log (r / ‖a‖), ?_, by
      rw [Real.exp_log (div_pos hr_pos ha_pos), mul_div_cancel₀ _ ha_pos.ne']⟩
    rw [← Real.exp_lt_exp, Real.exp_log (div_pos hr_pos ha_pos)]
    exact (lt_div_iff₀ ha_pos).mpr (by dsimp [r]; linarith)
  let g : ℕ → ℂ → ℂ := fun k z ↦ (k : ℂ) ^ (m + 1) * odeExpCoeff a k * Complex.exp ((k : ℂ) * z)
  have hdg : ∀ (k : ℕ) (w : ℂ), HasDerivAt (fun z ↦
      (k : ℂ) ^ m * odeExpCoeff a k * Complex.exp ((k : ℂ) * z)) (g k w) w := fun k w ↦ by
    convert ((hasDerivAt_id' w).const_mul (k : ℂ)).cexp.const_mul
      ((k : ℂ) ^ m * odeExpCoeff a k) using 1; dsimp [g]; rw [pow_succ]; ring
  refine hasDerivAt_tsum_of_isPreconnected (summable_pow_mul_geometric_of_norm_lt_one (m + 1)
      (by rw [Real.norm_of_nonneg hr_pos.le]; dsimp [r]; linarith))
    (isOpen_lt Complex.continuous_re continuous_const)
    ((convex_Iio B).linear_preimage Complex.reCLM.toLinearMap).isPreconnected
    (fun k w _ ↦ hdg k w) (fun k z hzU ↦ by
      dsimp [g]; rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, norm_exp_nat_mul,
        mul_assoc]
      have hzB := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hzU.le) (norm_nonneg a)).trans hBr
      exact mul_le_mul_of_nonneg_left (((mul_le_mul_of_nonneg_right (norm_odeExpCoeff_le a k)
        (by positivity)).trans_eq (mul_pow _ _ _).symm).trans (pow_le_pow_left₀ (by positivity)
        hzB k)) (by positivity)) hz₀B (summable_odeExpSeries_norm_pow m hz₀).of_norm hz₀B

/-- Termwise first complex derivative of `odeExpSeries a` on `‖a‖ * Real.exp z.re < 1`. -/
theorem hasDerivAt_odeExpSeries {a z : ℂ} (hz : ‖a‖ * Real.exp z.re < 1) :
    HasDerivAt (odeExpSeries a)
      (∑' k : ℕ, (k : ℂ) * odeExpCoeff a k * Complex.exp ((k : ℂ) * z)) z := by
  have h := odeExpSeries_hasDerivAt_pow a hz 0
  simp only [pow_zero, one_mul, zero_add, pow_one] at h
  rwa [show (fun w ↦ ∑' k : ℕ, odeExpCoeff a k * Complex.exp ((k : ℂ) * w)) =
    odeExpSeries a from rfl] at h

/-- The exponential series `odeExpSeries a` solves `φ'' - φ' = φ^2` on
`{z : ℂ | ‖a‖ * Real.exp z.re < 1}`. -/
theorem odeExpSeries_solves_ode (a : ℂ) :
    IsComplexSec4ODEOn (odeExpSeries a) {z : ℂ | ‖a‖ * Real.exp z.re < 1} := by
  intro z₀ hz₀; have hd1 := hasDerivAt_odeExpSeries hz₀; have hs := summable_odeExpSeries hz₀
  have hd2 : HasDerivAt (deriv (odeExpSeries a))
      (∑' k : ℕ, (k : ℂ) ^ 2 * odeExpCoeff a k * Complex.exp ((k : ℂ) * z₀)) z₀ := by
    have h2 := odeExpSeries_hasDerivAt_pow a hz₀ 1; simp only [pow_one, Nat.reduceAdd] at h2
    exact h2.congr_of_eventuallyEq (Filter.eventually_of_mem ((isOpen_lt
      (continuous_const.mul (Real.continuous_exp.comp Complex.continuous_re))
      continuous_const).mem_nhds hz₀) fun z hz ↦ (hasDerivAt_odeExpSeries hz).deriv)
  refine ⟨hd1.differentiableAt, hd2.differentiableAt, ?_⟩
  rw [hd2.deriv, hd1.deriv, ← hs.2.2.of_norm.tsum_sub hs.2.1.of_norm,
    show (odeExpSeries a z₀) ^ 2 = ∑' n : ℕ, ∑ k ∈ Finset.range (n + 1),
      (odeExpCoeff a k * Complex.exp ((k : ℂ) * z₀)) *
        (odeExpCoeff a (n - k) * Complex.exp (((n - k : ℕ) : ℂ) * z₀)) by
      rw [sq, odeExpSeries_def]; exact tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hs.1 hs.1]
  refine tsum_congr fun n ↦ ?_; rw [← sub_mul, ← sub_mul, odeExpCoeff_ode_eq, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k hk ↦ by
    have hk_le := Nat.le_of_lt_succ (Finset.mem_range.mp hk); rw [mul_mul_mul_comm,
      ← Complex.exp_add, ← add_mul, show (k : ℂ) + ((n - k : ℕ) : ℂ) = n by norm_cast; omega]

/-- Quantitative asymptotic estimate `‖odeExpSeries a z - a * exp z‖ ≤ 2 * ‖a‖^2 * (exp z.re)^2`
whenever `‖a‖ * Real.exp z.re ≤ 1 / 2`. -/
theorem odeExpSeries_asympt {a z : ℂ} (hz : ‖a‖ * Real.exp z.re ≤ 1 / 2) :
    ‖odeExpSeries a z - a * Complex.exp z‖ ≤ 2 * ‖a‖ ^ 2 * (Real.exp z.re) ^ 2 := by
  have hs := (summable_odeExpSeries (hz.trans_lt (by norm_num))).1
  have hg : Summable (fun k : ℕ ↦ (‖a‖ * Real.exp z.re) ^ 2 * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left _
  rw [show odeExpSeries a z - a * Complex.exp z =
      ∑' k : ℕ, odeExpCoeff a (k + 2) * Complex.exp (((k + 2 : ℕ) : ℂ) * z) by
    rw [odeExpSeries_def, ← hs.of_norm.sum_add_tsum_nat_add 2]; simp [Finset.sum_range_succ]]
  refine (norm_tsum_le_tsum_norm (hs.comp_injective (add_left_injective 2))).trans
    ((Summable.tsum_le_tsum (fun k ↦ ?_) (hs.comp_injective (add_left_injective 2)) hg).trans_eq
      (by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num),
        show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num, mul_pow]; ring))
  dsimp only [Function.comp_def]; rw [norm_mul, norm_exp_nat_mul]
  refine (mul_le_mul_of_nonneg_right (norm_odeExpCoeff_le a (k + 2)) (by positivity)).trans ?_
  rw [← mul_pow, add_comm k 2, pow_add]; gcongr

/-- `odeExpSeries a` is `2 * π * I`-periodic on the complex plane. -/
theorem odeExpSeries_periodic_two_pi_mul_I (a z : ℂ) :
    odeExpSeries a (z + 2 * π * I) = odeExpSeries a z :=
  tsum_congr fun k ↦ by rw [mul_add, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- Even-multiple `2 * N * π * I` real-ray reduction and real-valuedness on `ℝ`. -/
theorem odeExpSeries_real_ray (a x : ℝ) (N : ℤ) :
    odeExpSeries (a : ℂ) ((x : ℂ) + ((2 * (N : ℝ) * π : ℝ) : ℂ) * I) =
        odeExpSeries (a : ℂ) x ∧ (odeExpSeries (a : ℂ) x).im = 0 := by
  refine ⟨tsum_congr fun k ↦ by
    rw [show (k : ℂ) * ((x : ℂ) + ((2 * (N : ℝ) * π : ℝ) : ℂ) * I) = (k : ℂ) * (x : ℂ) +
        ((k : ℤ) * N : ℤ) * (2 * π * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one], ?_⟩
  let rterm : ℕ → ℝ := fun k ↦ odeExpCoeffReal a k * Real.exp ((k : ℝ) * x)
  rw [odeExpSeries_def, show (fun k : ℕ ↦ odeExpCoeff (a : ℂ) k *
      Complex.exp ((k : ℂ) * (x : ℂ))) = fun k ↦ ((rterm k : ℝ) : ℂ) from funext fun k ↦ by
    rw [odeExpCoeff_ofReal, show (k : ℂ) * (x : ℂ) = (((k : ℝ) * x : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_exp, Complex.ofReal_mul]]
  by_cases h : Summable rterm
  · change (∑' k : ℕ, Complex.ofRealCLM (rterm k)).im = 0; rw [← Complex.ofRealCLM.map_tsum h]; simp
  · rw [tsum_eq_zero_of_not_summable fun hs ↦ h (by simpa using Complex.reCLM.summable hs),
      Complex.zero_im]

/-- Odd-multiple `(2 * N + 1) * π * I` ray reduction maps `a` to `-a`. -/
theorem odeExpSeries_odd_pi_ray (a x : ℝ) (N : ℤ) :
    odeExpSeries (a : ℂ) ((x : ℂ) + (((2 * (N : ℝ) + 1) * π : ℝ) : ℂ) * I) =
      odeExpSeries (-a : ℂ) x :=
  tsum_congr fun k ↦ by
    have hpow : Complex.exp ((k : ℂ) * (π * I)) = (-1 : ℂ) ^ k := by
      rw [Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    rw [show (k : ℂ) * ((x : ℂ) + (((2 * (N : ℝ) + 1) * π : ℝ) : ℂ) * I) =
      (k : ℂ) * (x : ℂ) + (k : ℂ) * (π * I) + ((k : ℤ) * N : ℤ) * (2 * π * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hpow,
      odeExpCoeff_neg]; ring

/-! ### 3. Finite-`x` Blow-Up on `ℝ` for All Three Exceptional Trajectories -/

private lemma monotoneOn_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {S : Set ℝ} (hS : Convex ℝ S)
    (hd : ∀ x ∈ S, HasDerivAt f (f' x) x) (hnn : ∀ x ∈ S, 0 ≤ f' x) : MonotoneOn f S :=
  monotoneOn_of_hasDerivWithinAt_nonneg hS (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd x (interior_subset hx)).hasDerivWithinAt) fun x hx ↦ hnn x (interior_subset hx)

private lemma lower_bound_of_hasDerivAt_ge {f f' : ℝ → ℝ} {a b m : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hm : ∀ x ∈ Ioo a b, m ≤ f' x) :
    f a + m * (b - a) ≤ f b := by
  rcases eq_or_lt_of_le hab with rfl | hlt; · simp
  obtain ⟨c, hcI, hs⟩ := exists_hasDerivAt_eq_slope f f' hlt (fun x hx ↦
    (hd x hx).continuousAt.continuousWithinAt) fun x hx ↦ hd x ⟨hx.1.le, hx.2.le⟩
  have := hm c hcI; rw [hs, le_div_iff₀ (sub_pos.mpr hlt)] at this; linarith

private lemma isRealSec4ODEOn_shift_add {φ : ℝ → ℝ} {c : ℝ} {S T : Set ℝ}
    (hφ : IsRealSec4ODEOn φ T) (hST : ∀ t ∈ S, c + t ∈ T) :
    IsRealSec4ODEOn (fun t ↦ φ (c + t)) S := fun t ht ↦ by
  obtain ⟨hd1, hd2, heq⟩ := hφ (c + t) (hST t ht); have hf := funext (deriv_comp_const_add φ c)
  exact ⟨(hd1.hasDerivAt.comp_const_add c t).differentiableAt,
    by rw [hf]; exact (hd2.hasDerivAt.comp_const_add c t).differentiableAt,
    by rw [hf, deriv_comp_const_add]; exact heq⟩

private lemma deriv_ge_of_exp_neg_mul_monotone {φ : ℝ → ℝ} {S : Set ℝ} (hS : Convex ℝ S)
    (hφ : IsRealSec4ODEOn φ S) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≤ b)
    (ha' : 0 ≤ deriv φ a) : deriv φ a ≤ deriv φ b := by
  have hm : MonotoneOn (fun x ↦ Real.exp (-x) * deriv φ x) S := monotoneOn_of_hasDerivAt_nonneg hS
    (fun x hx ↦ ((hasDerivAt_neg' x).exp).mul (hφ x hx).2.1.hasDerivAt) fun x hx ↦ by
      rw [show Real.exp (-x) * (-1) * deriv φ x + Real.exp (-x) * deriv (deriv φ) x =
        Real.exp (-x) * (φ x) ^ 2 by linear_combination Real.exp (-x) * (hφ x hx).2.2]; positivity
  have h1 := mul_le_mul_of_nonneg_left (hm ha hb hab) (Real.exp_pos b).le
  rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    one_mul, ← sub_eq_add_neg] at h1
  exact (le_mul_of_one_le_left ha' (Real.one_le_exp_iff.mpr (sub_nonneg.mpr hab))).trans h1

private lemma lifespan_le_four_of_rpow {z z' : ℝ → ℝ} {T : ℝ}
    (hc : ContinuousOn z (Ico 0 T)) (hd : ∀ s ∈ Ioo 0 T, HasDerivAt z (z' s) s)
    (hineq : ∀ s ∈ Ioo 0 T, (1 / 2 : ℝ) * (z s) ^ (3 / 2 : ℝ) ≤ z' s) (hz0 : 1 ≤ z 0) : T ≤ 4 :=
  (ODE.positive_power_lifespan_le (a := 1 / 2) (p := 3 / 2) (T := T) (z := z) (z' := z')
    (by norm_num) (by norm_num) hc hd hineq (by linarith)).trans ((div_le_div_of_nonneg_right
      ((Real.rpow_le_rpow_of_nonpos zero_lt_one hz0 (by norm_num : 1 - (3 / 2 : ℝ) ≤ 0)).trans_eq
        (Real.one_rpow _)) (by norm_num)).trans_eq (by norm_num))

/-- Explicit lifespan upper bound for positive-initial solutions of `φ'' - φ' = φ^2` on `[x₀, T)`.
-/
theorem real_ode_lifespan_le_of_pos_initial {φ : ℝ → ℝ} {x₀ T : ℝ}
    (hx₀T : x₀ < T) (hφ : IsRealSec4ODEOn φ (Ico x₀ T))
    (hφ₀ : 0 < φ x₀) (hφ'₀ : 0 < deriv φ x₀) :
    T ≤ x₀ + (max (φ x₀) (max 1 (6 * max ((φ x₀) ^ 3 / 3 - (deriv φ x₀) ^ 2 / 2) 0)) - φ x₀) /
      deriv φ x₀ + 4 := by
  let L : ℝ := T - x₀; have hL : 0 < L := sub_pos.mpr hx₀T; let u : ℝ → ℝ := fun t ↦ φ (x₀ + t)
  have hu : IsRealSec4ODEOn u (Ico 0 L) :=
    isRealSec4ODEOn_shift_add hφ fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hu0 : u 0 = φ x₀ := by simp [u]
  have hu'0 : deriv u 0 = deriv φ x₀ := by simp [u, deriv_comp_const_add]
  have hu'_ge : ∀ t ∈ Ico 0 L, deriv u 0 ≤ deriv u t := fun t ht ↦ deriv_ge_of_exp_neg_mul_monotone
    (convex_Ico 0 L) hu (left_mem_Ico.mpr hL) ht ht.1 (hu'0.symm ▸ hφ'₀).le
  have hu_mono : MonotoneOn u (Ico 0 L) := monotoneOn_of_hasDerivAt_nonneg (convex_Ico 0 L)
    (fun t ht ↦ (hu t ht).1.hasDerivAt) fun t ht ↦ (hu'0.symm ▸ hφ'₀).le.trans (hu'_ge t ht)
  have hu_pos : ∀ t ∈ Ico 0 L, 0 < u t :=
    fun t ht ↦ hφ₀.trans_le (hu0 ▸ hu_mono (left_mem_Ico.mpr hL) ht ht.1)
  have hE_mono : MonotoneOn (fun t ↦ (deriv u t) ^ 2 / 2 - (u t) ^ 3 / 3) (Ico 0 L) :=
    monotoneOn_of_hasDerivAt_nonneg (convex_Ico 0 L) (fun t ht ↦ (((hu t ht).2.1.hasDerivAt.pow
      2).div_const 2).sub (((hu t ht).1.hasDerivAt.pow 3).div_const 3)) fun t ht ↦ by
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      exact (sq_nonneg (deriv u t)).trans_eq (by linear_combination -deriv u t * (hu t ht).2.2)
  let C0 : ℝ := max ((φ x₀) ^ 3 / 3 - (deriv φ x₀) ^ 2 / 2) 0
  let M : ℝ := max (φ x₀) (max 1 (6 * C0)); let t1 : ℝ := (M - φ x₀) / deriv φ x₀
  have ht1_nn : 0 ≤ t1 := div_nonneg (sub_nonneg.mpr (le_max_left _ _)) hφ'₀.le
  by_cases hLt1 : L ≤ t1; · dsimp only [L] at hLt1; linarith
  push Not at hLt1; have hut1_ge : M ≤ u t1 := by
    have := lower_bound_of_hasDerivAt_ge ht1_nn (fun s hs ↦ (hu s ⟨hs.1,
      hs.2.trans_lt hLt1⟩).1.hasDerivAt) fun s hs ↦ hu'_ge s ⟨hs.1.le, hs.2.trans hLt1⟩
    dsimp only [t1] at this; rw [sub_zero, hu'0, mul_div_cancel₀ _ hφ'₀.ne'] at this; linarith
  have hts : ∀ {s}, 0 ≤ s → s < L - t1 → t1 + s ∈ Ico 0 L := fun hs1 hs2 ↦
    ⟨by linarith [ht1_nn], by linarith⟩
  have hpow_ineq : ∀ s ∈ Ioo 0 (L - t1),
      (1 / 2 : ℝ) * (u (t1 + s)) ^ (3 / 2 : ℝ) ≤ deriv u (t1 + s) := fun s hs ↦ by
    have hs' := hts hs.1.le hs.2
    have hut_ge := hut1_ge.trans (hu_mono ⟨ht1_nn, hLt1⟩ hs' (by linarith [hs.1]))
    have hut1 : 1 ≤ u (t1 + s) := ((le_max_left 1 (6 * C0)).trans (le_max_right _ _)).trans hut_ge
    have hcub : 6 * C0 ≤ (u (t1 + s)) ^ 3 := ((le_max_right 1 (6 * C0)).trans
      (le_max_right _ _)).trans (hut_ge.trans (le_self_pow₀ hut1 (by decide)))
    have hd_sq : (1 / 4 : ℝ) * (u (t1 + s)) ^ 3 ≤ (deriv u (t1 + s)) ^ 2 := by
      have := hE_mono (left_mem_Ico.mpr hL) hs' hs'.1; dsimp at this
      linarith [pow_pos (hu_pos _ hs') 3, show (u 0) ^ 3 / 3 - (deriv u 0) ^ 2 / 2 ≤ C0 by
        rw [hu0, hu'0]; exact le_max_left _ _]
    exact le_of_pow_le_pow_left₀ (by norm_num) ((hu'0.symm ▸ hφ'₀).le.trans (hu'_ge _ hs'))
      ((by rw [mul_pow, ← Real.rpow_natCast ((u (t1 + s)) ^ (3 / 2 : ℝ)) 2,
        ← Real.rpow_mul (hu_pos _ hs').le]; norm_num : ((1 / 2 : ℝ) *
        (u (t1 + s)) ^ (3 / 2 : ℝ)) ^ 2 = (1 / 4 : ℝ) * (u (t1 + s)) ^ 3).trans_le hd_sq)
  have hlife := lifespan_le_four_of_rpow (z := fun s ↦ u (t1 + s)) (z' := fun s ↦ deriv u (t1 + s))
    (fun s hs ↦ ((hu _ (hts hs.1 hs.2)).1.hasDerivAt.comp_const_add t1 s).continuousAt
      |>.continuousWithinAt)
    (fun s hs ↦ (hu _ (hts hs.1.le hs.2)).1.hasDerivAt.comp_const_add t1 s) hpow_ineq
    (by simpa using ((le_max_left 1 (6 * C0)).trans (le_max_right _ _)).trans hut1_ge)
  dsimp only [L] at hlife; linarith

/-- No global forward real solution to `φ'' - φ' = φ^2` exists when `0 < φ x₀` and
`0 < deriv φ x₀`. -/
theorem real_ode_blowup_of_pos_initial {φ : ℝ → ℝ} {x₀ : ℝ}
    (hφ₀ : 0 < φ x₀) (hφ'₀ : 0 < deriv φ x₀) : ¬ ∀ X > x₀, IsRealSec4ODEOn φ (Ico x₀ X) := by
  intro hall
  let d : ℝ := (max (φ x₀) (max 1 (6 * max ((φ x₀) ^ 3 / 3 - (deriv φ x₀) ^ 2 / 2) 0)) - φ x₀) /
    deriv φ x₀
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr (le_max_left _ _)) hφ'₀.le
  have hle := real_ode_lifespan_le_of_pos_initial (by linarith : x₀ < x₀ + d + 5)
    (hall _ (by linarith)) hφ₀ hφ'₀; dsimp [d] at hle; linarith

/-- No global forward real solution to `φ'' - φ' = φ^2` exists on `[x₀, ∞)` whenever
`φ x₀ < deriv φ x₀`, covering both `a > 0` and `a < 0` exponential-series trajectories. -/
theorem real_ode_blowup_of_diff_pos {φ : ℝ → ℝ} {x₀ : ℝ}
    (hφ : IsRealSec4ODEOn φ (Ici x₀)) (hdiff : φ x₀ < deriv φ x₀) : False := by
  let W : ℝ → ℝ := fun x ↦ deriv φ x - φ x
  have hW_mono : MonotoneOn W (Ici x₀) := monotoneOn_of_hasDerivAt_nonneg (convex_Ici x₀)
    (fun x hx ↦ (hφ x hx).2.1.hasDerivAt.sub (hφ x hx).1.hasDerivAt)
    fun x hx ↦ by rw [(hφ x hx).2.2]; exact sq_nonneg _
  have hW_pos : ∀ x ∈ Ici x₀, 0 < W x := fun x hx ↦ by
    have := hW_mono self_mem_Ici hx hx; dsimp [W] at this ⊢; linarith
  by_cases hder_pos : ∃ x₁ ∈ Ici x₀, 0 < deriv φ x₁
  · obtain ⟨x₁, hx₁, hx₁'⟩ := hder_pos; let x₂ : ℝ := x₁ + (max 0 (-φ x₁) + 1) / deriv φ x₁
    have hx₁₂ : x₁ < x₂ := lt_add_of_pos_right _ (div_pos (by positivity) hx₁')
    have hd_sub : ∀ {b}, b ∈ Ici x₀ → x₁ ≤ b → deriv φ x₁ ≤ deriv φ b := fun hb hab ↦
      deriv_ge_of_exp_neg_mul_monotone (convex_Ici x₀) hφ hx₁ hb hab hx₁'.le
    have hge := lower_bound_of_hasDerivAt_ge hx₁₂.le (fun x hx ↦
      (hφ x (hx₁.trans hx.1)).1.hasDerivAt) fun x hx ↦ hd_sub (hx₁.trans hx.1.le) hx.1.le
    simp only [x₂, add_sub_cancel_left, mul_div_cancel₀ _ hx₁'.ne'] at hge
    exact real_ode_blowup_of_pos_initial (by linarith [le_max_right 0 (-φ x₁)])
      (hx₁'.trans_le (hd_sub (hx₁.trans hx₁₂.le) hx₁₂.le)) fun X _ x hx ↦
      hφ x ((hx₁.trans hx₁₂.le).trans hx.1)
  push Not at hder_pos
  have hneg : ∀ x ∈ Ici x₀, φ x < 0 := fun x hx ↦ by
    have := hW_pos x hx; dsimp [W] at this; linarith [hder_pos x hx]
  let ψ : ℝ → ℝ := fun x ↦ -φ x
  have hψ'_eq : deriv ψ = fun y ↦ -deriv φ y := funext fun _ ↦ deriv.neg
  have hψ'_nn : ∀ x ∈ Ici x₀, 0 ≤ deriv ψ x := fun x hx ↦ by rw [hψ'_eq]; linarith [hder_pos x hx]
  have hψ_mono : MonotoneOn ψ (Ici x₀) := monotoneOn_of_hasDerivAt_nonneg (convex_Ici x₀)
    (fun x hx ↦ (hφ x hx).1.hasDerivAt.neg) fun x h ↦ by simpa [hψ'_eq] using hψ'_nn x h
  let x₂ : ℝ := x₀ + max 0 ((2 - W x₀) / (ψ x₀) ^ 2)
  have hx₀₂ : x₀ ≤ x₂ := by dsimp [x₂]; linarith [le_max_left 0 ((2 - W x₀) / (ψ x₀) ^ 2)]
  have hW2 : 2 ≤ W x₂ := by
    have h1 := lower_bound_of_hasDerivAt_ge (m := (ψ x₀) ^ 2) hx₀₂ (fun t ht ↦ by
      have hd := (hφ t ht.1).2.1.hasDerivAt.sub (hφ t ht.1).1.hasDerivAt
      rwa [(hφ t ht.1).2.2] at hd) fun t ht ↦ by
      have := hψ_mono self_mem_Ici ht.1.le ht.1.le; dsimp [ψ] at this ⊢
      nlinarith [hneg x₀ self_mem_Ici]
    have h2 := mul_le_mul_of_nonneg_left (le_max_right 0 ((2 - W x₀) / (ψ x₀) ^ 2))
      (sq_nonneg (ψ x₀))
    rw [mul_div_cancel₀ _ (sq_pos_of_pos (neg_pos.mpr (hneg x₀ self_mem_Ici))).ne'] at h2
    dsimp [x₂] at h1; linarith
  have hψ_ge2 : ∀ x ∈ Ici x₂, 2 ≤ ψ x := fun x hx ↦ (by
    have := hder_pos x₂ hx₀₂; dsimp [W, ψ] at hW2 ⊢; linarith : 2 ≤ ψ x₂).trans
    (hψ_mono hx₀₂ (hx₀₂.trans hx) hx)
  let x₃ : ℝ := x₂ + deriv ψ x₂ + 1; have hx₂₃ : x₂ < x₃ := by dsimp [x₃]; linarith [hψ'_nn x₂ hx₀₂]
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (deriv ψ) (fun t ↦ deriv ψ t - (ψ t) ^ 2)
    hx₂₃ (fun x hx ↦ by rw [hψ'_eq]; exact
      (hφ x (hx₀₂.trans hx.1)).2.1.continuousAt.neg.continuousWithinAt) fun t ht ↦ by
      have hd : HasDerivAt (deriv ψ) (-deriv (deriv φ) t) t := by
        rw [hψ'_eq]; exact (hφ t (hx₀₂.trans ht.1.le)).2.1.hasDerivAt.neg
      rwa [show -deriv (deriv φ) t = deriv ψ t - (ψ t) ^ 2 by
        rw [hψ'_eq]; linear_combination -(hφ t (hx₀₂.trans ht.1.le)).2.2] at hd
  have hd2_le : deriv ψ c - (ψ c) ^ 2 ≤ -2 := by
    have := hW_pos c (hx₀₂.trans hc.1.le); dsimp [W, ψ] at this ⊢; rw [hψ'_eq] at ⊢
    nlinarith [hψ_ge2 c hc.1.le]
  rw [hslope, div_le_iff₀ (sub_pos.mpr hx₂₃)] at hd2_le
  have := hψ'_nn x₂ hx₀₂; dsimp [x₃] at hd2_le; linarith [hψ'_nn x₃ (hx₀₂.trans hx₂₃.le)]

/-- For every `a : ℝ` with `a ≠ 0`, `odeExpSeries (a : ℂ)` satisfies `φ < φ'` at sufficiently
negative `x₀` (`|a| * Real.exp x₀ < 1 / 4`), so no real extension on `[x₀, ∞)` exists. -/
theorem odeExpSeries_real_blowup {a : ℝ} (ha : a ≠ 0) :
    ∃ x₀ : ℝ, |a| * Real.exp x₀ < 1 / 4 ∧
      (odeExpSeries (a : ℂ) x₀).re < deriv (fun x : ℝ ↦ (odeExpSeries (a : ℂ) x).re) x₀ ∧
      ∀ φ : ℝ → ℝ, (∀ x ≤ x₀, φ x = (odeExpSeries (a : ℂ) x).re) →
        ¬ IsRealSec4ODEOn φ (Ici x₀) := by
  let x₀ : ℝ := Real.log (1 / (8 * |a|))
  have hr_eq : |a| * Real.exp x₀ = 1 / 8 := by
    dsimp [x₀]; rw [Real.exp_log (by positivity)]; field_simp [(abs_pos.mpr ha).ne']
  have hxc : ‖(a : ℂ)‖ * Real.exp (x₀ : ℂ).re < 1 := by
    simpa [Complex.norm_real] using show |a| * Real.exp x₀ < 1 by linarith
  let φ₀ : ℝ → ℝ := fun x ↦ (odeExpSeries (a : ℂ) x).re
  have hd_real : HasDerivAt φ₀
      (∑' k : ℕ, (k : ℂ) * odeExpCoeff (a : ℂ) k * Complex.exp ((k : ℂ) * (x₀ : ℂ))).re x₀ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x₀ (hasDerivAt_odeExpSeries hxc).comp_ofReal
  have hs := summable_odeExpSeries hxc
  let term (k : ℕ) : ℂ := ((k : ℂ) - 1) * odeExpCoeff (a : ℂ) k * Complex.exp ((k : ℂ) * (x₀ : ℂ))
  have hs_term : Summable term :=
    (hs.2.1.of_norm.sub hs.1.of_norm).congr fun k ↦ by dsimp [term]; ring
  have hsplit : deriv φ₀ x₀ - φ₀ x₀ =
      a ^ 2 / 2 * Real.exp (2 * x₀) + (∑' k : ℕ, term (k + 3)).re := by
    rw [hd_real.deriv, show φ₀ x₀ = (odeExpSeries (a : ℂ) (x₀ : ℂ)).re from rfl, odeExpSeries_def,
      ← Complex.sub_re, ← hs.2.1.of_norm.tsum_sub hs.1.of_norm,
      show (∑' k : ℕ, ((k : ℂ) * odeExpCoeff (a : ℂ) k * Complex.exp ((k : ℂ) * (x₀ : ℂ)) -
        odeExpCoeff (a : ℂ) k * Complex.exp ((k : ℂ) * (x₀ : ℂ)))) = ∑' k : ℕ, term k from
        tsum_congr fun k ↦ by dsimp [term]; ring,
      ← hs_term.sum_add_tsum_nat_add 3, Complex.add_re]
    have hc2 : odeExpCoeff (a : ℂ) 2 = (a : ℂ) ^ 2 / 2 := by
      rw [odeExpCoeff_succ_succ (k := 0)]; simp [Finset.Icc_self]; ring
    simp [term, hc2, Finset.sum_range_succ, ← Complex.ofReal_pow, Complex.exp_re]; ring
  have hterm_le : ∀ k : ℕ, ‖term (k + 3)‖ ≤ (1 / 8 ^ 3 : ℝ) * (1 / 8 : ℝ) ^ k := fun k ↦ by
    dsimp [term]; rw [norm_mul, norm_mul, norm_exp_nat_mul, Complex.ofReal_re,
      show ((k + 3 : ℕ) : ℂ) - 1 = ((k + 2 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_odeExpCoeff_le_div (a : ℂ)
      (by omega : 1 ≤ k + 3)) (by positivity)) (by positivity)).trans ?_
    rw [show ((k + 2 : ℕ) : ℝ) * (‖(a : ℂ)‖ ^ (k + 3) / ((k + 3 : ℕ) : ℝ)) *
        (Real.exp x₀) ^ (k + 3) = (((k + 2 : ℕ) : ℝ) / ((k + 3 : ℕ) : ℝ)) *
          (|a| * Real.exp x₀) ^ (k + 3) by rw [Complex.norm_real, Real.norm_eq_abs, mul_pow]; ring,
      hr_eq, pow_add]
    exact (mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ (by exact_mod_cast
      (by omega : k + 2 ≤ k + 3)) (by positivity))).trans_eq (by ring)
  have hgeom : Summable (fun k : ℕ ↦ (1 / 8 ^ 3 : ℝ) * (1 / 8 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htn := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hgeom
  have htail_le : ‖∑' k : ℕ, term (k + 3)‖ ≤ 1 / 448 := (norm_tsum_le_tsum_norm htn).trans
    ((Summable.tsum_le_tsum hterm_le htn hgeom).trans (by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num))
  have hdiff_pos : φ₀ x₀ < deriv φ₀ x₀ := by
    linarith [abs_le.mp ((Complex.abs_re_le_norm _).trans htail_le),
      show a ^ 2 / 2 * Real.exp (2 * x₀) = 1 / 128 by
        rw [two_mul, Real.exp_add, ← sq_abs a]
        linear_combination (|a| * Real.exp x₀ + 1 / 8) / 2 * hr_eq]
  refine ⟨x₀, by linarith, hdiff_pos, fun φ hagree hφ ↦ real_ode_blowup_of_diff_pos hφ ?_⟩
  have hd_eq : deriv φ x₀ = deriv φ₀ x₀ :=
    ((hφ x₀ self_mem_Ici).1.hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffWithinAt_Iic x₀)).symm.trans (((hd_real.hasDerivWithinAt.congr hagree
      (hagree x₀ le_rfl)).congr_deriv hd_real.deriv.symm).derivWithin (uniqueDiffWithinAt_Iic x₀))
  linarith [hagree x₀ le_rfl]

/-- No backward-global real solution to `φ'' - φ' = φ^2` exists on `(-∞, x₁]` whenever
`0 < φ x₁` and `deriv φ x₁ < 0` (covering the algebraic `1 / x` decay trajectory). -/
theorem real_ode_except3_blowup {φ : ℝ → ℝ} {x₁ : ℝ}
    (hφ₀ : 0 < φ x₁) (hφ'₀ : deriv φ x₁ < 0) : ¬ IsRealSec4ODEOn φ (Iic x₁) := by
  intro hφ; let φ₁ : ℝ → ℝ := fun y ↦ φ (x₁ + y)
  have hφ₁ : IsRealSec4ODEOn φ₁ (Iic 0) :=
    isRealSec4ODEOn_shift_add hφ fun t ht ↦ mem_Iic.mpr (by linarith [mem_Iic.mp ht])
  let ψ : ℝ → ℝ := fun t ↦ φ₁ (-t)
  have hψ_ode : ∀ t ∈ Ici 0, DifferentiableAt ℝ ψ t ∧ DifferentiableAt ℝ (deriv ψ) t ∧
      deriv (deriv ψ) t + deriv ψ t = (ψ t) ^ 2 := fun t ht ↦
    (IsRealSec4ODEOn_neg_iff φ₁ (Iic 0)).mp hφ₁ t (mem_Iic.mpr (by linarith [mem_Ici.mp ht]))
  have hψ0 : 0 < ψ 0 := by simpa [ψ, φ₁] using hφ₀
  have hψ'0 : 0 < deriv ψ 0 := by
    rw [show deriv ψ 0 = -deriv φ₁ 0 by simpa [ψ] using deriv_comp_neg φ₁ 0,
      show deriv φ₁ 0 = deriv φ x₁ by simp [φ₁, deriv_comp_const_add]]; linarith
  have hψ_cont : ContinuousOn ψ (Ici 0) := fun t h ↦ (hψ_ode t h).1.continuousAt.continuousWithinAt
  have hexp_mono : ∀ c : ℝ, (∀ t ∈ Ici 0, c ≤ (ψ t) ^ 2) →
      MonotoneOn (fun t ↦ Real.exp t * (deriv ψ t - c)) (Ici 0) := fun c hc ↦
    monotoneOn_of_hasDerivAt_nonneg (convex_Ici 0) (fun t ht ↦
      (hasDerivAt_id' t).exp.mul ((hψ_ode t ht).2.1.hasDerivAt.sub_const c)) fun t ht ↦ by
      rw [show Real.exp t * 1 * (deriv ψ t - c) + Real.exp t * deriv (deriv ψ) t =
        Real.exp t * ((ψ t) ^ 2 - c) by linear_combination Real.exp t * (hψ_ode t ht).2.2]
      exact mul_nonneg (Real.exp_pos t).le (sub_nonneg.mpr (hc t ht))
  have hψ_mono : MonotoneOn ψ (Ici 0) := monotoneOn_of_hasDerivAt_nonneg (convex_Ici 0)
    (fun t ht ↦ (hψ_ode t ht).1.hasDerivAt) fun t ht ↦ ((mul_pos_iff_of_pos_left
      (Real.exp_pos t)).mp (lt_of_lt_of_le hψ'0 (by
        simpa using hexp_mono 0 (fun _ _ ↦ sq_nonneg _) self_mem_Ici ht ht))).le
  have hψ_ge0 : ∀ t ∈ Ici 0, ψ 0 ≤ ψ t := fun t ht ↦ hψ_mono self_mem_Ici ht ht
  let δ₀ : ℝ := min (deriv ψ 0) ((ψ 0) ^ 2); have hδ₀ : 0 < δ₀ := lt_min hψ'0 (sq_pos_of_pos hψ0)
  have hψ'_ge : ∀ t ∈ Ici 0, δ₀ ≤ deriv ψ t := fun t ht ↦ by
    have h1 := hexp_mono δ₀ (fun s hs ↦ by
      nlinarith [hψ_ge0 s hs, min_le_right (deriv ψ 0) ((ψ 0) ^ 2)]) self_mem_Ici ht ht
    simp only [Real.exp_zero, one_mul] at h1; linarith [nonneg_of_mul_nonneg_right
      (le_trans (sub_nonneg.mpr (min_le_left _ _)) h1) (Real.exp_pos t)]
  let t1 : ℝ := max 0 ((1 - ψ 0) / δ₀); have ht1_nn : 0 ≤ t1 := le_max_left _ _
  have hψ_t1 : 1 ≤ ψ t1 := by
    have hge := lower_bound_of_hasDerivAt_ge ht1_nn
      (fun t ht ↦ (hψ_ode t ht.1).1.hasDerivAt) fun t ht ↦ hψ'_ge t ht.1.le
    have hmul := mul_le_mul_of_nonneg_left (le_max_right 0 ((1 - ψ 0) / δ₀)) hδ₀.le
    rw [mul_div_cancel₀ _ hδ₀.ne'] at hmul; linarith
  have hψ_ge1 : ∀ t ∈ Ici t1, 1 ≤ ψ t := fun t h ↦ hψ_t1.trans (hψ_mono ht1_nn (ht1_nn.trans h) h)
  let g : ℝ → ℝ := fun t ↦ deriv ψ t - (1 / 2 : ℝ) * (ψ t) ^ (3 / 2 : ℝ)
  have hg_cont : ContinuousOn g (Ici 0) := ContinuousOn.sub
    (fun t ht ↦ (hψ_ode t ht).2.1.continuousAt.continuousWithinAt)
    (continuousOn_const.mul (hψ_cont.rpow_const fun _ _ ↦ Or.inr (by norm_num)))
  have hg_deriv : ∀ t ∈ Ici 0,
      HasDerivAt g (deriv (deriv ψ) t - (3 / 4 : ℝ) * (ψ t) ^ (1 / 2 : ℝ) * deriv ψ t) t := by
    intro t ht; have hψ_pos : 0 < ψ t := lt_of_lt_of_le hψ0 (hψ_ge0 t ht)
    convert (hψ_ode t ht).2.1.hasDerivAt.sub (((Real.hasDerivAt_rpow_const (Or.inl hψ_pos.ne')
      (p := 3 / 2)).comp t (hψ_ode t ht).1.hasDerivAt).const_mul (1 / 2 : ℝ)) using 1
    · ext1; dsimp [g, Function.comp_def]
    · rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]; ring
  have hg_rate : ∀ t ∈ Ici t1, g t ≤ 0 →
      1 / 8 ≤ deriv (deriv ψ) t - (3 / 4 : ℝ) * (ψ t) ^ (1 / 2 : ℝ) * deriv ψ t := by
    intro t ht hgt; let q : ℝ := (ψ t) ^ (1 / 2 : ℝ)
    have hq1 : 1 ≤ q := Real.one_le_rpow (hψ_ge1 t ht) (by norm_num)
    have hψp : 0 ≤ ψ t := by linarith [hψ_ge1 t ht]
    have hq3 : q ^ 3 = (ψ t) ^ (3 / 2 : ℝ) := by
      dsimp [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul hψp]; norm_num
    have hq4 : q ^ 4 = (ψ t) ^ 2 := by
      dsimp [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul hψp]; norm_num
    have hdeq : deriv (deriv ψ) t = q ^ 4 - deriv ψ t := by
      rw [hq4]; linear_combination (hψ_ode t (ht1_nn.trans ht)).2.2
    dsimp [g] at hgt; rw [hdeq, show (ψ t) ^ (1 / 2 : ℝ) = q from rfl]; nlinarith
      [one_le_pow₀ (n := 3) hq1, mul_nonneg (by positivity : 0 ≤ q ^ 3)
        (by linarith : 0 ≤ (5 / 8 : ℝ) * q - 1 / 2)]
  obtain ⟨t2, ht12, hgt2⟩ : ∃ t2 ∈ Ici t1, 0 ≤ g t2 := by
    by_contra hall; push Not at hall; let t3 : ℝ := t1 + 8 * (-g t1) + 1
    have ht13 : t1 < t3 := by have := hall t1 le_rfl; dsimp [t3]; linarith
    have hge := lower_bound_of_hasDerivAt_ge ht13.le (fun t ht ↦ hg_deriv t (ht1_nn.trans ht.1))
      fun t ht ↦ hg_rate t ht.1.le (hall t ht.1.le).le
    have := hall t3 ht13.le; dsimp [t3] at hge; linarith
  have hg_nonneg : ∀ t ∈ Ici t2, 0 ≤ g t := fun t ht ↦ by
    by_contra hlt; push Not at hlt
    have ht2t : t2 < t := lt_of_le_of_ne ht fun h ↦ by linarith [h ▸ hgt2]
    let S : Set ℝ := Icc t2 t ∩ g ⁻¹' Ici 0
    have hS : IsClosed S ∧ BddAbove S := ⟨(hg_cont.mono fun x (hx : x ∈ Icc t2 t) ↦
      (ht1_nn.trans ht12).trans hx.1).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici,
      ⟨t, fun _ hx ↦ hx.1.2⟩⟩
    let s : ℝ := sSup S
    have hs_mem : s ∈ S := hS.1.csSup_mem ⟨t2, left_mem_Icc.mpr ht2t.le, hgt2⟩ hS.2
    have hst : s < t := lt_of_le_of_ne hs_mem.1.2 fun h ↦ absurd (h ▸ hs_mem.2) hlt.not_ge
    have hge := lower_bound_of_hasDerivAt_ge hst.le
      (fun τ hτ ↦ hg_deriv τ ((ht1_nn.trans ht12).trans (hs_mem.1.1.trans hτ.1)))
      fun τ hτ ↦ hg_rate τ (ht12.trans (hs_mem.1.1.trans hτ.1.le)) (not_le.mp fun hle ↦
        (le_csSup hS.2 ⟨⟨hs_mem.1.1.trans hτ.1.le, hτ.2.le⟩, hle⟩).not_gt hτ.1).le
    linarith [show (0 : ℝ) ≤ g s from hs_mem.2, show (0 : ℝ) < (1 / 8 : ℝ) * (t - s) by positivity]
  have ht2_nn : 0 ≤ t2 := ht1_nn.trans ht12
  exact absurd (lifespan_le_four_of_rpow (T := 5) (z := fun s ↦ ψ (t2 + s))
    (z' := fun s ↦ deriv ψ (t2 + s))
    (hψ_cont.comp (continuousOn_const.add continuousOn_id) fun s hs ↦ by
      change 0 ≤ t2 + s; linarith [ht2_nn, hs.1])
    (fun s hs ↦ (hψ_ode (t2 + s) (by change 0 ≤ t2 + s; linarith [ht2_nn, hs.1])).1.hasDerivAt
      |>.comp_const_add t2 s)
    (fun s hs ↦ le_of_sub_nonneg (hg_nonneg (t2 + s) (by change t2 ≤ t2 + s; linarith [hs.1])))
    (by simpa using hψ_ge1 t2 ht12)) (by norm_num)

end Papers.arxiv_2308_03452
