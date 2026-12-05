module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Lefèvre, Daniel Li, Hervé Queffélec,
   Luis Rodríguez-Piazza, "Characterization of weighted Hardy spaces on which all composition
   operators are bounded", arXiv:2312.03482, https://arxiv.org/abs/2312.03482, DOI:
   https://doi.org/10.2140/apde.2025.18.1921. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Papers.arxiv_2312_03482.StationaryPhase
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Oscillatory Integral and Stationary Phase Lower Bounds for Disc Automorphism Powers

Formalization of the mean-square Taylor coefficient lower bound for powers of real disc
automorphisms in Pascal Lefèvre, Daniel Li, Hervé Queffélec, and Luis Rodríguez-Piazza,
*Characterization of weighted Hardy spaces on which all composition operators are bounded*
(`arXiv:2312.03482`): the boundary Poisson phase of $T_a(z) = \frac{a + z}{1 + a z}$, the
Cauchy–Fourier integral formula for $\widehat{T_a^n}(m)$, the uniform stationary phase asymptotic
for $I_{m, n}$ on $[1/2, 2/3] \times [4/5, 5/4]$, the envelope derivative and Van der Corput
cancellation for $\varphi_q(a) = F_q(x_q(a))$, and the uniform $\delta / n$ lower bound on
$\int_{1/2}^{2/3} |\widehat{T_a^n}(m)|^2 \, da$.

## Main declarations

- `taylorCoeffAtZero`, `discAutPowCoeff`,
  `discAutPowCoeff_eq_conj_formula`,
  `discAutPowCoeff_eq_iteratedDeriv_conj`: origin Taylor coefficients and bridges.
- `poissonNegKernel`, `poissonPhase`,
  `discAut_exp_I_eq_exp_I_poissonPhase`,
  `two_pi_mul_discAutPowCoeff_eq_integral`,
  `discAutPowCoeff_eq_inv_pi_mul_re_integral`,
  `norm_sq_discAutPowCoeff_eq`: Poisson phase and Cauchy–Fourier formulas.
- `admissibleA`, `admissibleQ`, `critCos`,
  `critAngle`, `reducedPhase`,
  `critCos_bounds_of_admissible`,
  `deriv_reducedPhase_eq_zero_iff_on_Icc`,
  `exists_admissible_critAngle_bounds`: critical angle and uniform enclosures.
- `exists_uniform_stationaryPhase_reducedPhase`,
  `exists_uniform_stationaryPhase_discAutIntegral`,
  `critPhaseVal`, `deriv_critPhaseVal_eq_neg_two_sin_div`,
  `exists_admissible_critPhaseVal_deriv_bounds`,
  `exists_integral_sin_two_mul_critPhaseVal_bound`,
  `exists_integral_cos_sq_critPhaseVal_bound`: stationary phase and cancellation.
- `exists_mean_sq_discAutPowCoeff_lower_bound`,
  `exists_ratio_window_mean_sq_discAutPowCoeff_lower_bound`,
  `exists_mean_sq_discAutPowCoeff_lower_bound_of_ratio`,
  `discAutPowCoeff_one_zero`, `discAutPowCoeff_one_one`,
  `critAngle_one_half_witness`,
  `exists_diagonal_mean_sq_discAutPowCoeff_lower_bound`: main bounds and witnesses.

## Source correspondence

All anchors refer to `main.tex`:
- `\label{lemma Poisson}`: `poissonNegKernel`, `poissonPhase`,
  `discAut_exp_I_eq_exp_I_poissonPhase_of_abs_lt_one`,
  `discAut_exp_I_eq_exp_I_poissonPhase`.
- `\label{egalite a et I}`, `\label{def I_{m, n}}`, `\label{egalite a et I bis}`:
  `two_pi_mul_discAutPowCoeff_eq_integral`,
  `discAutPowCoeff_eq_inv_pi_mul_re_integral`,
  `norm_sq_discAutPowCoeff_eq`.
- `\label{sept}`: `exists_mean_sq_discAutPowCoeff_lower_bound`,
  `exists_ratio_window_mean_sq_discAutPowCoeff_lower_bound`,
  `exists_mean_sq_discAutPowCoeff_lower_bound_of_ratio`.
- `\label{fonction}`, `\label{encx}`:
  `reducedPhase`, `deriv_reducedPhase`, `critCos`,
  `critAngle`, `poissonNegKernel_critAngle`,
  `deriv_reducedPhase_eq_zero_iff_on_Icc`,
  `critCos_bounds_of_admissible`, `deriv_poissonNegKernel`,
  `exists_admissible_critAngle_bounds`.
- `\label{coro stationary phase}`, `\label{rectif}`:
  `exists_uniform_stationaryPhase_reducedPhase`,
  `exists_uniform_stationaryPhase_discAutIntegral`.
- `\label{nota}`, `\label{fin}`:
  `critPhaseVal`, `deriv_critPhaseVal_eq_neg_two_sin_div`,
  `exists_admissible_critPhaseVal_deriv_bounds`,
  `exists_integral_sin_two_mul_critPhaseVal_bound`,
  `exists_integral_cos_sq_critPhaseVal_bound`,
  `exists_mean_sq_discAutPowCoeff_lower_bound`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace Papers.arxiv_2312_03482

private lemma re_im_exp_I_mul_ofReal (θ : ℝ) :
    (Complex.exp (Complex.I * (θ : ℂ))).re = Real.cos θ ∧
      (Complex.exp (Complex.I * (θ : ℂ))).im = Real.sin θ := by
  rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  constructor <;> simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
    add_zero, zero_add]

/-! ### Taylor coefficients of powers of real disc automorphisms and the Poisson phase -/

/-- The `m`-th Taylor coefficient `g^{(m)}(0) / m!` of a function `g : ℂ → ℂ` at the origin. -/
noncomputable def taylorCoeffAtZero (g : ℂ → ℂ) (m : ℕ) : ℂ :=
  iteratedDeriv m g 0 / (m.factorial : ℂ)
theorem taylorCoeffAtZero_def (g : ℂ → ℂ) (m : ℕ) :
    taylorCoeffAtZero g m = iteratedDeriv m g 0 / (m.factorial : ℂ) := rfl
@[simp, grind =] theorem taylorCoeffAtZero_zero (g : ℂ → ℂ) : taylorCoeffAtZero g 0 = g 0 := by
  simp [taylorCoeffAtZero_def]
@[simp, grind =] theorem taylorCoeffAtZero_one (g : ℂ → ℂ) :
    taylorCoeffAtZero g 1 = deriv g 0 := by simp [taylorCoeffAtZero_def]

/-- The `m`-th Taylor coefficient at `0` of $T_a(z)^n = \left(\frac{a + z}{1 + a z}\right)^n$. -/
noncomputable def discAutPowCoeff (a : ℝ) (n m : ℕ) : ℂ :=
  taylorCoeffAtZero (fun z : ℂ ↦ (((a : ℂ) + z) / (1 + (a : ℂ) * z)) ^ n) m
theorem discAutPowCoeff_def (a : ℝ) (n m : ℕ) :
    discAutPowCoeff a n m =
      taylorCoeffAtZero (fun z : ℂ ↦ (((a : ℂ) + z) / (1 + (a : ℂ) * z)) ^ n) m := rfl

/-- Bridge rewriting `discAutPowCoeff` via $z \mapsto ((a + z) / (1 + \overline{a} z))^n$. -/
theorem discAutPowCoeff_eq_conj_formula (a : ℝ) (n m : ℕ) :
    discAutPowCoeff a n m =
      taylorCoeffAtZero (fun z : ℂ ↦ (((a : ℂ) + z) / (1 + starRingEnd ℂ (a : ℂ) * z)) ^ n) m := by
  simp [discAutPowCoeff_def]

/-- Bridge rewriting `discAutPowCoeff` as `iteratedDeriv m ... 0 / m!` with $1 + \overline{a} z$. -/
theorem discAutPowCoeff_eq_iteratedDeriv_conj (a : ℝ) (n m : ℕ) :
    discAutPowCoeff a n m =
      iteratedDeriv m (fun z : ℂ ↦ (((a : ℂ) + z) / (1 + starRingEnd ℂ (a : ℂ) * z)) ^ n) 0 /
        (m.factorial : ℂ) := by simp [discAutPowCoeff_def, taylorCoeffAtZero_def]

@[simp, grind =] theorem discAutPowCoeff_zero_left (n m : ℕ) :
    discAutPowCoeff 0 n m = taylorCoeffAtZero (fun z : ℂ ↦ z ^ n) m := by simp [discAutPowCoeff_def]
@[simp, grind =] theorem discAutPowCoeff_zero_right (a : ℝ) (n : ℕ) :
    discAutPowCoeff a n 0 = (a : ℂ) ^ n := by simp [discAutPowCoeff_def]

/-- At exponent `n = 0` and degree `m = 0`, `discAutPowCoeff a 0 0 = 1`. -/
theorem discAutPowCoeff_zero_pow (a : ℝ) : discAutPowCoeff a 0 0 = 1 := by simp

/-- The Poisson kernel at $-a$, given by $P_{-a}(x) = \frac{1 - a^2}{1 + 2 a \cos x + a^2}$. -/
noncomputable def poissonNegKernel (a x : ℝ) : ℝ :=
  (1 - a ^ 2) / (1 + 2 * a * Real.cos x + a ^ 2)
theorem poissonNegKernel_def (a x : ℝ) :
    poissonNegKernel a x = (1 - a ^ 2) / (1 + 2 * a * Real.cos x + a ^ 2) := rfl
@[simp, grind =] theorem poissonNegKernel_zero_left (x : ℝ) : poissonNegKernel 0 x = 1 := by
  simp [poissonNegKernel_def]
@[simp, grind =] theorem poissonNegKernel_neg (a x : ℝ) :
    poissonNegKernel a (-x) = poissonNegKernel a x := by simp [poissonNegKernel_def, Real.cos_neg]

/-- The boundary phase $V_a(x) = \int_0^x P_{-a}(t) \, dt$ of the disc automorphism $T_a$. -/
noncomputable def poissonPhase (a x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, poissonNegKernel a t
theorem poissonPhase_def (a x : ℝ) :
    poissonPhase a x = ∫ t in (0 : ℝ)..x, poissonNegKernel a t := rfl
@[simp, grind =] theorem poissonPhase_zero (a : ℝ) : poissonPhase a 0 = 0 := by
  simp [poissonPhase_def]

/-- For $a, x \in \mathbb{R}$, the denominator $1 + 2 a \cos x + a^2$ is at least $(1 - |a|)^2$. -/
theorem one_sub_abs_sq_le_poissonDenom {a : ℝ} (x : ℝ) :
    (1 - |a|) ^ 2 ≤ 1 + 2 * a * Real.cos x + a ^ 2 := by
  have habs : |a * Real.cos x| ≤ |a| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg a) (Real.abs_cos_le_one x)
  nlinarith [neg_le_of_abs_le habs, sq_abs a]

/-- When $|a| < 1$, the Poisson denominator $1 + 2 a \cos x + a^2$ is strictly positive. -/
theorem poissonDenom_pos_of_abs_lt_one {a : ℝ} (ha : |a| < 1) (x : ℝ) :
    0 < 1 + 2 * a * Real.cos x + a ^ 2 :=
  (sq_pos_of_pos (sub_pos.mpr ha)).trans_le (one_sub_abs_sq_le_poissonDenom x)

/-- For $a \in (0, 1)$, the Poisson kernel $P_{-a}(x)$ is strictly positive for all $x$. -/
theorem poissonNegKernel_pos {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    0 < poissonNegKernel a x :=
  div_pos (by nlinarith [ha.1, ha.2])
    (poissonDenom_pos_of_abs_lt_one (abs_lt.mpr ⟨by linarith [ha.1], ha.2⟩) x)

private lemma contDiff_poissonNegKernel {a : ℝ} (ha : |a| < 1) {k : WithTop ℕ∞} :
    ContDiff ℝ k (poissonNegKernel a) := by
  unfold poissonNegKernel
  exact contDiff_const.div (by fun_prop) fun x ↦ (poissonDenom_pos_of_abs_lt_one ha x).ne'

private lemma hasDerivAt_poissonPhase {a : ℝ} (ha : |a| < 1) (x : ℝ) :
    HasDerivAt (poissonPhase a) (poissonNegKernel a x) x := by
  have hcont : Continuous (poissonNegKernel a) := (contDiff_poissonNegKernel ha (k := 0)).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 x)) hcont.continuousAt

/-- Derivative of `poissonPhase a` with respect to $x$ when $|a| < 1$. -/
theorem deriv_poissonPhase {a : ℝ} (ha : |a| < 1) (x : ℝ) :
    deriv (poissonPhase a) x = poissonNegKernel a x := (hasDerivAt_poissonPhase ha x).deriv

private lemma contDiff_poissonPhase {a : ℝ} (ha : |a| < 1) (k : ℕ) :
    ContDiff ℝ (k + 1 : ℕ) (poissonPhase a) := by
  rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_poissonPhase ha x).differentiableAt, by simp, ?_⟩
  rw [funext (deriv_poissonPhase ha)]; exact contDiff_poissonNegKernel ha

/-- Oddness of the boundary phase $V_a(-x) = -V_a(x)$. -/
@[simp, grind =] theorem poissonPhase_neg (a x : ℝ) :
    poissonPhase a (-x) = -poissonPhase a x := by
  rw [poissonPhase_def, poissonPhase_def]
  have h := intervalIntegral.integral_comp_neg (f := poissonNegKernel a) (a := (0 : ℝ)) (b := x)
  simp only [neg_zero, poissonNegKernel_neg] at h; rw [h, intervalIntegral.integral_symm]

private lemma one_add_mul_exp_I_ne_zero {a : ℝ} (ha : |a| < 1) (t : ℝ) :
    1 + (a : ℂ) * Complex.exp (Complex.I * (t : ℂ)) ≠ 0 := fun h0 ↦ by
  have hn := congr_arg norm (eq_neg_of_add_eq_zero_right h0)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_I_mul_ofReal, mul_one,
    norm_neg, norm_one] at hn
  exact ha.ne hn

private lemma one_add_mul_exp_I_mul_num (a t : ℝ) :
    (1 + (a : ℂ) * Complex.exp (Complex.I * (t : ℂ))) *
        ((a : ℂ) + Complex.exp (Complex.I * (t : ℂ))) =
      Complex.exp (Complex.I * (t : ℂ)) * ((1 + 2 * a * Real.cos t + a ^ 2 : ℝ) : ℂ) := by
  have htwo_cos : Complex.exp (Complex.I * (t : ℂ)) + Complex.exp (-(Complex.I * (t : ℂ))) =
      2 * (Real.cos t : ℂ) := by
    rw [show Complex.I * (t : ℂ) = (t : ℂ) * Complex.I by ring,
      show -((t : ℂ) * Complex.I) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hexp_inv : Complex.exp (Complex.I * (t : ℂ)) * Complex.exp (-(Complex.I * (t : ℂ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  simp only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_pow]
  linear_combination (a : ℂ) * Complex.exp (Complex.I * (t : ℂ)) * htwo_cos - (a : ℂ) * hexp_inv

/-- Boundary phase representation on the unit circle: for $|a| < 1$ and $x \in \mathbb{R}$,
$\frac{a + e^{i x}}{1 + a e^{i x}} = \exp(i V_a(x))$. -/
theorem discAut_exp_I_eq_exp_I_poissonPhase_of_abs_lt_one {a : ℝ} (ha : |a| < 1) (x : ℝ) :
    ((a : ℂ) + Complex.exp (Complex.I * (x : ℂ))) /
        (1 + (a : ℂ) * Complex.exp (Complex.I * (x : ℂ))) =
      Complex.exp (Complex.I * (poissonPhase a x : ℂ)) := by
  let ψ : ℝ → ℂ := fun t ↦
    ((a : ℂ) + Complex.exp (Complex.I * (t : ℂ))) /
      (1 + (a : ℂ) * Complex.exp (Complex.I * (t : ℂ)))
  let Φ : ℝ → ℂ := fun t ↦ ψ t * Complex.exp (-(Complex.I * (poissonPhase a t : ℂ)))
  have hΦ_deriv : ∀ t : ℝ, HasDerivAt Φ 0 t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).const_mul
        Complex.I
    have hexp := hlin.cexp
    have hden_ne := one_add_mul_exp_I_ne_zero ha t
    have hD_ne : ((1 + 2 * a * Real.cos t + a ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (poissonDenom_pos_of_abs_lt_one ha t).ne'
    have hψ : HasDerivAt ψ
        (Complex.I * Complex.exp (Complex.I * (t : ℂ)) * ((1 - a ^ 2 : ℝ) : ℂ) /
          (1 + (a : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ^ 2) t :=
      ((HasDerivAt.const_add (a : ℂ) hexp).div
        (HasDerivAt.const_add 1 (hexp.const_mul (a : ℂ))) hden_ne).congr_deriv (by push_cast; ring)
    have hv := (((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_poissonPhase ha t)).const_mul Complex.I).neg).cexp
    refine (hψ.mul hv).congr_deriv ?_
    simp only [Pi.neg_apply, Function.comp_apply, Complex.ofRealCLM_apply]
    have hfrac : Complex.exp (Complex.I * (t : ℂ)) /
          (1 + (a : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ^ 2 =
        ψ t * (((1 + 2 * a * Real.cos t + a ^ 2 : ℝ) : ℂ))⁻¹ := by
      dsimp only [ψ]; rw [eq_mul_inv_iff_mul_eq₀ hD_ne, div_mul_eq_mul_div,
        div_eq_div_iff (pow_ne_zero 2 hden_ne) hden_ne]
      linear_combination -(1 + (a : ℂ) * Complex.exp (Complex.I * (t : ℂ))) *
        one_add_mul_exp_I_mul_num a t
    change _ + ψ t * _ = 0
    rw [poissonNegKernel_def, Complex.ofReal_div, div_eq_mul_inv ((1 - a ^ 2 : ℝ) : ℂ),
      show Complex.I * Complex.exp (Complex.I * (t : ℂ)) * ((1 - a ^ 2 : ℝ) : ℂ) /
        (1 + (a : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ^ 2 =
        Complex.I * ((1 - a ^ 2 : ℝ) : ℂ) * (Complex.exp (Complex.I * (t : ℂ)) /
          (1 + (a : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ^ 2) by ring, hfrac]; ring
  have hΦ_const := is_const_of_deriv_eq_zero (fun t ↦ (hΦ_deriv t).differentiableAt)
    (fun t ↦ (hΦ_deriv t).deriv) x 0
  have hΦ0 : Φ 0 = 1 := by
    dsimp only [Φ, ψ]; have hpos : (0 : ℝ) < 1 + a := by linarith [(abs_lt.mp ha).1]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      poissonPhase_zero, neg_zero]
    rw [add_comm (a : ℂ) 1, div_self (by exact_mod_cast hpos.ne')]
  have hexp_cancel : Φ x * Complex.exp (Complex.I * (poissonPhase a x : ℂ)) = ψ x := by
    dsimp only [Φ]; rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  change ψ x = _; rw [← hexp_cancel, hΦ_const, hΦ0, one_mul]

/-- Boundary phase representation $T_a(e^{i x}) = \exp(i V_a(x))$ for $a \in (0, 1)$. -/
theorem discAut_exp_I_eq_exp_I_poissonPhase {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    ((a : ℂ) + Complex.exp (Complex.I * (x : ℂ))) /
        (1 + (a : ℂ) * Complex.exp (Complex.I * (x : ℂ))) =
      Complex.exp (Complex.I * (poissonPhase a x : ℂ)) :=
  discAut_exp_I_eq_exp_I_poissonPhase_of_abs_lt_one (abs_lt.mpr ⟨by linarith [ha.1], ha.2⟩) x

/-! ### Cauchy–Fourier integral representation of `discAutPowCoeff` -/

private lemma differentiableOn_discAutPow_closedBall {a : ℝ} (ha : |a| < 1) (n : ℕ) :
    DifferentiableOn ℂ (fun z : ℂ ↦ (((a : ℂ) + z) / (1 + (a : ℂ) * z)) ^ n)
      (closedBall (0 : ℂ) 1) := by
  refine DifferentiableOn.pow ((differentiableOn_id.const_add (a : ℂ)).div
    ((differentiableOn_id.const_mul (a : ℂ)).const_add 1) fun z hz h0 ↦ ?_) n
  have hn := congr_arg norm (eq_neg_of_add_eq_zero_right h0)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_neg, norm_one] at hn
  linarith [mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) (abs_nonneg a)]

/-- Fourier integral formula for $\widehat{T_a^n}(m)$ on $[-\pi, \pi]$ for $a \in (0, 1)$. -/
theorem two_pi_mul_discAutPowCoeff_eq_integral {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (n m : ℕ) :
    2 * (Real.pi : ℂ) * discAutPowCoeff a n m = ∫ x in (-Real.pi)..Real.pi,
      Complex.exp (Complex.I * (((n : ℝ) * poissonPhase a x - (m : ℝ) * x : ℝ) : ℂ)) := by
  have habs : |a| < 1 := abs_lt.mpr ⟨by linarith [ha.1], ha.2⟩
  let g : ℂ → ℂ := fun z ↦ (((a : ℂ) + z) / (1 + (a : ℂ) * z)) ^ n
  have hg_diff : DifferentiableOn ℂ g (closedBall (0 : ℂ) 1) :=
    differentiableOn_discAutPow_closedBall habs n
  have hcauchy := hg_diff.circleIntegral_one_div_sub_center_pow_smul one_pos m
  simp only [sub_zero, smul_eq_mul] at hcauchy
  have hcoeff : (2 * (Real.pi : ℂ) * Complex.I) * discAutPowCoeff a n m =
      ∮ z in C(0, 1), (1 / z ^ (m + 1)) * g z := by
    rw [discAutPowCoeff_def, taylorCoeffAtZero_def]
    change _ * (iteratedDeriv m g 0 / (m.factorial : ℂ)) = _
    rw [hcauchy]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)]
  let h : ℝ → ℂ := fun x ↦
    Complex.exp (Complex.I * (((n : ℝ) * poissonPhase a x - (m : ℝ) * x : ℝ) : ℂ))
  have hg_eq : ∀ t : ℝ, g (Complex.exp ((t : ℂ) * Complex.I)) =
      Complex.exp (Complex.I * (((n : ℝ) * poissonPhase a t : ℝ) : ℂ)) := fun t ↦ by
    dsimp only [g]; rw [mul_comm (t : ℂ), discAut_exp_I_eq_exp_I_poissonPhase ha t,
      ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hcircle_eq : (∮ z in C(0, 1), (1 / z ^ (m + 1)) * g z) =
      Complex.I * ∫ x in (0 : ℝ)..(2 * Real.pi), h x := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [deriv_circleMap]; simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, smul_eq_mul]
    have hpow : Complex.exp ((x : ℂ) * Complex.I) ^ (m + 1) =
        Complex.exp ((x : ℂ) * Complex.I) * Complex.exp (Complex.I * (((m : ℝ) * x : ℝ) : ℂ)) := by
      rw [pow_succ', ← Complex.exp_nat_mul]; congr 2; push_cast; ring
    have hexp_sub : Complex.exp (Complex.I * (((n : ℝ) * poissonPhase a x : ℝ) : ℂ)) /
          Complex.exp (Complex.I * (((m : ℝ) * x : ℝ) : ℂ)) = h x := by
      rw [← Complex.exp_sub]; dsimp only [h]; congr 1; push_cast; ring
    rw [hg_eq x, hpow, ← hexp_sub]; field_simp [Complex.exp_ne_zero ((x : ℂ) * Complex.I),
      Complex.exp_ne_zero (Complex.I * (((m : ℝ) * x : ℝ) : ℂ))]
  have hper : Function.Periodic h (2 * Real.pi) := fun x ↦ by
    have h1 : Complex.exp (Complex.I * (((n : ℝ) * poissonPhase a (x + 2 * Real.pi) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (((n : ℝ) * poissonPhase a x : ℝ) : ℂ)) := by
      rw [← hg_eq (x + 2 * Real.pi), ← hg_eq x]; push_cast; congr 1
      rw [add_mul, Complex.exp_add, show (2 * Real.pi : ℂ) * Complex.I =
        (2 : ℕ) * (Real.pi * Complex.I) by ring, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
      norm_num
    have h2 : Complex.exp (-(Complex.I * (((m : ℝ) * (x + 2 * Real.pi) : ℝ) : ℂ))) =
        Complex.exp (-(Complex.I * (((m : ℝ) * x : ℝ) : ℂ))) := by
      rw [show -(Complex.I * (((m : ℝ) * (x + 2 * Real.pi) : ℝ) : ℂ)) =
          -(Complex.I * (((m : ℝ) * x : ℝ) : ℂ)) +
            ((-(2 * (m : ℤ)) : ℤ) : ℂ) * (Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I, zpow_neg,
        show (2 * (m : ℤ)) = ((2 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
        Even.neg_one_pow ⟨m, by ring⟩, inv_one, mul_one]
    have hfac_h : ∀ t : ℝ, h t =
        Complex.exp (Complex.I * (((n : ℝ) * poissonPhase a t : ℝ) : ℂ)) *
          Complex.exp (-(Complex.I * (((m : ℝ) * t : ℝ) : ℂ))) := fun t ↦ by
      dsimp only [h]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hfac_h (x + 2 * Real.pi), hfac_h x, h1, h2]
  have hshift : (∫ x in (0 : ℝ)..(2 * Real.pi), h x) = ∫ x in (-Real.pi)..Real.pi, h x := by
    simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using
      (hper.intervalIntegral_add_eq (-Real.pi) 0).symm
  rw [hcircle_eq, hshift] at hcoeff
  exact mul_left_cancel₀ Complex.I_ne_zero (by linear_combination hcoeff)

/-- Half-interval real-part formula $\widehat{T_a^n}(m) = \frac{1}{\pi} \mathrm{Re} \int_0^\pi
\exp(i (n V_a(x) - m x)) \, dx$ for $a \in (0, 1)$ and $n, m \in \mathbb{N}$. -/
theorem discAutPowCoeff_eq_inv_pi_mul_re_integral {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (n m : ℕ) : discAutPowCoeff a n m = (((Real.pi)⁻¹ * (∫ x in (0 : ℝ)..Real.pi,
      Complex.exp (Complex.I *
        (((n : ℝ) * poissonPhase a x - (m : ℝ) * x : ℝ) : ℂ))).re : ℝ) : ℂ) := by
  have habs : |a| < 1 := abs_lt.mpr ⟨by linarith [ha.1], ha.2⟩
  let h : ℝ → ℂ := fun x ↦
    Complex.exp (Complex.I * (((n : ℝ) * poissonPhase a x - (m : ℝ) * x : ℝ) : ℂ))
  have hh_cont : Continuous h :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_const.mul (contDiff_poissonPhase habs 0).continuous).sub
        (continuous_const.mul continuous_id))))
  have hfull := two_pi_mul_discAutPowCoeff_eq_integral ha n m
  change 2 * (Real.pi : ℂ) * discAutPowCoeff a n m = ∫ x in (-Real.pi)..Real.pi, h x at hfull
  have hsplit : (∫ x in (-Real.pi)..Real.pi, h x) =
      (∫ x in (-Real.pi)..0, h x) + ∫ x in (0 : ℝ)..Real.pi, h x :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hh_cont.intervalIntegrable (-Real.pi) 0) (hh_cont.intervalIntegrable 0 Real.pi)).symm
  have hneg_int : (∫ x in (-Real.pi)..0, h x) =
      starRingEnd ℂ (∫ x in (0 : ℝ)..Real.pi, h x) := by
    have hcomp := intervalIntegral.integral_comp_neg (f := h) (a := (0 : ℝ)) (b := Real.pi)
    simp only [neg_zero] at hcomp
    have hconj_comm : starRingEnd ℂ (∫ x in (0 : ℝ)..Real.pi, h x) =
        ∫ x in (0 : ℝ)..Real.pi, starRingEnd ℂ (h x) := by
      simpa using (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
        (hh_cont.intervalIntegrable 0 Real.pi)).symm
    rw [← hcomp, hconj_comm]; refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp only [h]
    rw [poissonPhase_neg, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    congr 1; push_cast; ring
  rw [hsplit, hneg_int, add_comm, Complex.add_conj] at hfull
  refine mul_left_cancel₀ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) ?_
  change 2 * (Real.pi : ℂ) * discAutPowCoeff a n m =
    2 * (Real.pi : ℂ) * (((Real.pi)⁻¹ * (∫ x in (0 : ℝ)..Real.pi, h x).re : ℝ) : ℂ)
  rw [hfull]; push_cast; field_simp [Real.pi_ne_zero]

/-- Squared norm of `discAutPowCoeff a n m` via the real part of the half-interval integral. -/
theorem norm_sq_discAutPowCoeff_eq {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (n m : ℕ) :
    ‖discAutPowCoeff a n m‖ ^ 2 =
      ((Real.pi)⁻¹ * (∫ x in (0 : ℝ)..Real.pi, Complex.exp (Complex.I *
        (((n : ℝ) * poissonPhase a x - (m : ℝ) * x : ℝ) : ℂ))).re) ^ 2 := by
  rw [discAutPowCoeff_eq_inv_pi_mul_re_integral ha n m, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-! ### Admissible parameters and uniform critical-point bounds -/

/-- The admissible automorphism parameter interval $I = [1 / 2, 2 / 3]$. -/
noncomputable def admissibleA : Set ℝ := Set.Icc (1 / 2) (2 / 3)
theorem admissibleA_def : admissibleA = Set.Icc (1 / 2) (2 / 3) := rfl
@[simp, grind =] theorem mem_admissibleA_iff {a : ℝ} :
    a ∈ admissibleA ↔ 1 / 2 ≤ a ∧ a ≤ 2 / 3 := Iff.rfl

/-- Positive witness for `admissibleA`: $1 / 2 \in [1 / 2, 2 / 3]$. -/
theorem half_mem_admissibleA : (1 / 2 : ℝ) ∈ admissibleA := by rw [mem_admissibleA_iff]; norm_num
/-- Negative witness for `admissibleA`: $0 \notin [1 / 2, 2 / 3]$. -/
theorem zero_not_mem_admissibleA : (0 : ℝ) ∉ admissibleA := by rw [mem_admissibleA_iff]; norm_num
/-- Every $a \in \mathrm{admissibleA}$ lies strictly inside $(0, 1)$. -/
theorem admissibleA_subset_Ioo : admissibleA ⊆ Set.Ioo (0 : ℝ) 1 := by
  intro a ha; rw [mem_admissibleA_iff] at ha; exact ⟨by linarith, by linarith⟩

private lemma poissonDenom_bounds_of_admissible {a : ℝ} (ha : a ∈ admissibleA) (x : ℝ) :
    1 / 9 ≤ 1 + 2 * a * Real.cos x + a ^ 2 ∧ 1 + 2 * a * Real.cos x + a ^ 2 ≤ 4 := by
  rw [mem_admissibleA_iff] at ha
  have h1 := one_sub_abs_sq_le_poissonDenom (a := a) x
  rw [abs_of_pos (by linarith : 0 < a)] at h1
  exact ⟨by nlinarith, by nlinarith [Real.cos_le_one x]⟩

/-- The admissible frequency-ratio interval $J = [4 / 5, 5 / 4]$. -/
noncomputable def admissibleQ : Set ℝ := Set.Icc (4 / 5) (5 / 4)
theorem admissibleQ_def : admissibleQ = Set.Icc (4 / 5) (5 / 4) := rfl
@[simp, grind =] theorem mem_admissibleQ_iff {q : ℝ} :
    q ∈ admissibleQ ↔ 4 / 5 ≤ q ∧ q ≤ 5 / 4 := Iff.rfl

/-- Positive witness for `admissibleQ`: $1 \in [4 / 5, 5 / 4]$. -/
theorem one_mem_admissibleQ : (1 : ℝ) ∈ admissibleQ := by rw [mem_admissibleQ_iff]; norm_num
/-- Negative witness for `admissibleQ`: $0 \notin [4 / 5, 5 / 4]$. -/
theorem zero_not_mem_admissibleQ : (0 : ℝ) ∉ admissibleQ := by rw [mem_admissibleQ_iff]; norm_num

/-- Cosine $h_q(a) = \frac{1 - a^2}{2 a q} - \frac{1 + a^2}{2 a}$ of the critical angle. -/
noncomputable def critCos (q a : ℝ) : ℝ := (1 - a ^ 2) / (2 * a * q) - (1 + a ^ 2) / (2 * a)
theorem critCos_def (q a : ℝ) :
    critCos q a = (1 - a ^ 2) / (2 * a * q) - (1 + a ^ 2) / (2 * a) := rfl
@[simp, grind =] theorem critCos_one_right (q : ℝ) : critCos q 1 = -1 := by
  rw [critCos_def]; norm_num

/-- Critical angle $x_q(a) = \arccos(h_q(a)) \in [0, \pi]$ of the reduced phase. -/
noncomputable def critAngle (q a : ℝ) : ℝ := Real.arccos (critCos q a)
theorem critAngle_def (q a : ℝ) : critAngle q a = Real.arccos (critCos q a) := rfl
@[simp, grind =] theorem critAngle_one_right (q : ℝ) : critAngle q 1 = Real.pi := by
  rw [critAngle_def, critCos_one_right, Real.arccos_neg_one]

/-- Reduced phase $F_q(x) = V_a(x) - q x$ on $[0, \pi]$. -/
noncomputable def reducedPhase (a q x : ℝ) : ℝ := poissonPhase a x - q * x
theorem reducedPhase_def (a q x : ℝ) : reducedPhase a q x = poissonPhase a x - q * x := rfl
@[simp, grind =] theorem reducedPhase_zero (a q : ℝ) : reducedPhase a q 0 = 0 := by
  simp [reducedPhase_def]

private lemma hasDerivAt_critCos {q a : ℝ} (ha : a ≠ 0) (hq : q ≠ 0) :
    HasDerivAt (critCos q) (((1 - 1 / q) / a ^ 2 - (1 + 1 / q)) / 2) a := by
  have hev : critCos q =ᶠ[𝓝 a] fun b ↦ (1 / q - 1) / 2 * b⁻¹ - (1 + 1 / q) / 2 * b := by
    filter_upwards [eventually_ne_nhds ha] with b hb; rw [critCos_def]; field_simp [hb, hq]; ring
  exact ((((hasDerivAt_inv ha).const_mul ((1 / q - 1) / 2)).sub
    ((hasDerivAt_id a).const_mul ((1 + 1 / q) / 2))).congr_of_eventuallyEq hev).congr_deriv
    (by field_simp [ha]; ring)

/-- Explicit enclosure $-11 / 12 \le h_q(a) \le 15 / 16$ (and $|h_q(a)| \le 1 - 1 / 16$)
for admissible $(a, q) \in [1/2, 2/3] \times [4/5, 5/4]$. -/
theorem critCos_bounds_of_admissible {a q : ℝ} (ha : a ∈ admissibleA) (hq : q ∈ admissibleQ) :
    -11 / 12 ≤ critCos q a ∧ critCos q a ≤ 15 / 16 ∧ |critCos q a| ≤ 1 - 1 / 16 := by
  rw [mem_admissibleA_iff] at ha; rw [mem_admissibleQ_iff] at hq
  have h2a_pos : 0 < 2 * a := by linarith
  have h2aq_pos : 0 < 2 * a * q := mul_pos h2a_pos (by linarith)
  rw [critCos_def]
  have hu_upper : (1 - a ^ 2) / (2 * a * q) ≤ 15 / 16 :=
    (div_le_div_iff₀ h2aq_pos (by norm_num)).mpr (by nlinarith [sq_nonneg (a - 1 / 2)])
  have hv_nonneg : 0 ≤ (1 + a ^ 2) / (2 * a) := by positivity
  have hu_lower : 1 / 3 ≤ (1 - a ^ 2) / (2 * a * q) :=
    (div_le_div_iff₀ (by norm_num) h2aq_pos).mpr (by nlinarith)
  have hv_upper : (1 + a ^ 2) / (2 * a) ≤ 5 / 4 :=
    (div_le_div_iff₀ h2a_pos (by norm_num)).mpr (by nlinarith)
  exact ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma critCos_abs_le_four_fifths_on_nhd {a q : ℝ}
    (ha : a ∈ Set.Ioo (9 / 20 : ℝ) (7 / 10)) (hq : q ∈ admissibleQ) :
    |critCos q a| ≤ 4 / 5 := by
  rw [mem_admissibleQ_iff] at hq
  have ha_pos : 0 < a := by linarith [ha.1]
  have hq_pos : 0 < q := by linarith [hq.1]
  have h2aq_pos : 0 < 2 * a * q := by positivity
  rw [show critCos q a = ((1 - a ^ 2) - q * (1 + a ^ 2)) / (2 * a * q) by
    rw [critCos_def]; field_simp [ha_pos.ne', hq_pos.ne'],
    abs_le, le_div_iff₀ h2aq_pos, div_le_iff₀ h2aq_pos]
  refine ⟨?_, by nlinarith [ha.1, ha.2, hq.1, hq.2, sq_nonneg (a - 1 / 2)]⟩
  nlinarith [ha.1, ha.2, mul_le_mul_of_nonneg_right hq.2
    (by nlinarith [sq_nonneg (a - 4 / 5)] : 0 ≤ 1 + a ^ 2 - (8 / 5) * a)]

private lemma hasDerivAt_poissonNegKernel {a : ℝ} (ha : |a| < 1) (x : ℝ) :
    HasDerivAt (poissonNegKernel a)
      (2 * a * (1 - a ^ 2) * Real.sin x / (1 + 2 * a * Real.cos x + a ^ 2) ^ 2) x := by
  unfold poissonNegKernel
  have hden : HasDerivAt (fun y : ℝ ↦ 1 + 2 * a * Real.cos y + a ^ 2) (-2 * a * Real.sin x) x :=
    (((Real.hasDerivAt_cos x).const_mul (2 * a)).const_add 1 |>.add_const (a ^ 2)).congr_deriv
      (by ring)
  exact ((hasDerivAt_const x (1 - a ^ 2)).div hden
    (poissonDenom_pos_of_abs_lt_one ha x).ne').congr_deriv (by ring)

/-- Closed-form derivative $P_{-a}'(x) = \frac{2 a (1 - a^2) \sin x}{(1 + 2 a \cos x + a^2)^2}$
for $|a| < 1$. -/
theorem deriv_poissonNegKernel {a : ℝ} (ha : |a| < 1) (x : ℝ) :
    deriv (poissonNegKernel a) x =
      2 * a * (1 - a ^ 2) * Real.sin x / (1 + 2 * a * Real.cos x + a ^ 2) ^ 2 :=
  (hasDerivAt_poissonNegKernel ha x).deriv

private lemma hasDerivAt_deriv_poissonNegKernel {a : ℝ} (ha : |a| < 1) (x : ℝ) :
    HasDerivAt (deriv (poissonNegKernel a))
      (2 * a * (1 - a ^ 2) *
        (Real.cos x * (1 + 2 * a * Real.cos x + a ^ 2) + 4 * a * Real.sin x ^ 2) /
        (1 + 2 * a * Real.cos x + a ^ 2) ^ 3) x := by
  rw [funext (deriv_poissonNegKernel ha)]
  have hD_pos := poissonDenom_pos_of_abs_lt_one ha x
  have hnum : HasDerivAt (fun y : ℝ ↦ 2 * a * (1 - a ^ 2) * Real.sin y)
      (2 * a * (1 - a ^ 2) * Real.cos x) x :=
    (Real.hasDerivAt_sin x).const_mul (2 * a * (1 - a ^ 2))
  have hden1 : HasDerivAt (fun y : ℝ ↦ 1 + 2 * a * Real.cos y + a ^ 2) (-2 * a * Real.sin x) x :=
    (((Real.hasDerivAt_cos x).const_mul (2 * a)).const_add 1 |>.add_const (a ^ 2)).congr_deriv
      (by ring)
  have hden2 : HasDerivAt (fun y : ℝ ↦ (1 + 2 * a * Real.cos y + a ^ 2) ^ 2)
      (2 * (1 + 2 * a * Real.cos x + a ^ 2) ^ (2 - 1) * (-2 * a * Real.sin x)) x := hden1.pow 2
  refine (hnum.div hden2 (pow_ne_zero 2 hD_pos.ne')).congr_deriv ?_
  have hD_ne := hD_pos.ne'; field_simp [hD_ne]; ring

private lemma hasDerivAt_reducedPhase {a : ℝ} (ha : |a| < 1) (q x : ℝ) :
    HasDerivAt (reducedPhase a q) (poissonNegKernel a x - q) x := by
  unfold reducedPhase
  exact (hasDerivAt_poissonPhase ha x).sub (by simpa using (hasDerivAt_id x).const_mul q)

/-- First derivative $F_q'(x) = P_{-a}(x) - q$ of the reduced phase when $|a| < 1$. -/
theorem deriv_reducedPhase {a : ℝ} (ha : |a| < 1) (q x : ℝ) :
    deriv (reducedPhase a q) x = poissonNegKernel a x - q := (hasDerivAt_reducedPhase ha q x).deriv

private lemma poissonNegKernel_critAngle_on_nhd {a q : ℝ}
    (ha : a ∈ Set.Ioo (9 / 20 : ℝ) (7 / 10)) (hq : q ∈ admissibleQ) :
    poissonNegKernel a (critAngle q a) = q := by
  have hc_abs := critCos_abs_le_four_fifths_on_nhd ha hq
  have ha_ne : a ≠ 0 := by linarith [ha.1]
  have hq_ne : q ≠ 0 := by rw [mem_admissibleQ_iff] at hq; linarith
  rw [poissonNegKernel_def, critAngle_def,
    Real.cos_arccos (by linarith [(abs_le.mp hc_abs).1]) (by linarith [(abs_le.mp hc_abs).2]),
    critCos_def, show 1 + 2 * a * ((1 - a ^ 2) / (2 * a * q) - (1 + a ^ 2) / (2 * a)) + a ^ 2 =
      (1 - a ^ 2) / q by field_simp [ha_ne, hq_ne]; ring]
  have h1a2 : 1 - a ^ 2 ≠ 0 := by nlinarith [ha.1, ha.2]
  field_simp [hq_ne, h1a2]

/-- At $x = x_q(a)$, the Poisson kernel satisfies $P_{-a}(x_q(a)) = q$ for admissible $(a, q)$. -/
theorem poissonNegKernel_critAngle {a q : ℝ} (ha : a ∈ admissibleA) (hq : q ∈ admissibleQ) :
    poissonNegKernel a (critAngle q a) = q :=
  poissonNegKernel_critAngle_on_nhd
    (by rw [mem_admissibleA_iff] at ha; exact ⟨by linarith, by linarith⟩) hq

/-- The critical angle $x_q(a)$ is the unique stationary point of `reducedPhase a q` in $[0, \pi]$
for every admissible pair $(a, q)$. -/
theorem deriv_reducedPhase_eq_zero_iff_on_Icc {a q x : ℝ}
    (ha : a ∈ admissibleA) (hq : q ∈ admissibleQ) (hx : x ∈ Set.Icc 0 Real.pi) :
    deriv (reducedPhase a q) x = 0 ↔ x = critAngle q a := by
  have ha_ioo := admissibleA_subset_Ioo ha
  have habs : |a| < 1 := abs_lt.mpr ⟨by linarith [ha_ioo.1], ha_ioo.2⟩
  rw [deriv_reducedPhase habs, sub_eq_zero]
  refine ⟨fun hPx ↦ ?_, fun h ↦ h ▸ poissonNegKernel_critAngle ha hq⟩
  rw [poissonNegKernel_def] at hPx
  have hD_ne := (poissonDenom_pos_of_abs_lt_one habs x).ne'
  rw [mem_admissibleA_iff] at ha; rw [mem_admissibleQ_iff] at hq
  have ha_ne : a ≠ 0 := by linarith
  have hq_ne : q ≠ 0 := by linarith
  have hcos : Real.cos x = critCos q a := by
    rw [critCos_def]
    have h2aq_ne : 2 * a * q ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero ha_ne) hq_ne
    have h2a_ne : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha_ne
    rw [div_sub_div _ _ h2aq_ne h2a_ne, eq_div_iff (mul_ne_zero h2aq_ne h2a_ne)]
    linear_combination -2 * a * ((div_eq_iff hD_ne).mp hPx)
  rw [critAngle_def, ← hcos, Real.arccos_cos hx.1 hx.2]

private lemma hasDerivAt_critAngle_on_nhd {a q : ℝ}
    (ha : a ∈ Set.Ioo (9 / 20 : ℝ) (7 / 10)) (hq : q ∈ admissibleQ) :
    HasDerivAt (critAngle q)
      (-(((1 - 1 / q) / a ^ 2 - (1 + 1 / q)) / 2) / Real.sqrt (1 - critCos q a ^ 2)) a := by
  have habs_le := critCos_abs_le_four_fifths_on_nhd ha hq
  exact ((Real.hasDerivAt_arccos (by linarith [(abs_le.mp habs_le).1])
    (by linarith [(abs_le.mp habs_le).2])).comp a (hasDerivAt_critCos (by linarith [ha.1])
      (by rw [mem_admissibleQ_iff] at hq; linarith))).congr_deriv (by ring)

private lemma critAngle_sin_and_enclosure {a q : ℝ} (ha : a ∈ admissibleA) (hq : q ∈ admissibleQ) :
    3 / 5 ≤ Real.sin (critAngle q a) ∧ critAngle q a ∈ Set.Icc (1 / 16 : ℝ) (Real.pi - 1 / 16) ∧
      1 / 48 ≤ deriv (poissonNegKernel a) (critAngle q a) ∧
      deriv (poissonNegKernel a) (critAngle q a) ≤ 10 := by
  have ha_nhd : a ∈ Set.Ioo (9 / 20 : ℝ) (7 / 10) := by
    rw [mem_admissibleA_iff] at ha; exact ⟨by linarith, by linarith⟩
  have ha_ioo := admissibleA_subset_Ioo ha
  have habs_a : |a| < 1 := abs_lt.mpr ⟨by linarith [ha_ioo.1], ha_ioo.2⟩
  have hc_abs := critCos_abs_le_four_fifths_on_nhd ha_nhd hq
  have hsq : critCos q a ^ 2 ≤ (4 / 5) ^ 2 := by
    rw [← sq_abs (critCos q a)]; exact pow_le_pow_left₀ (abs_nonneg _) hc_abs 2
  have hsin_ge : 3 / 5 ≤ Real.sin (critAngle q a) := by
    rw [critAngle_def, Real.sin_arccos]; exact (Real.le_sqrt (by norm_num) (by linarith)).mpr
      (by linarith)
  have hx_Icc : critAngle q a ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hx_enc : critAngle q a ∈ Set.Icc (1 / 16 : ℝ) (Real.pi - 1 / 16) := by
    refine ⟨by linarith [Real.sin_le hx_Icc.1], ?_⟩
    have hle := Real.sin_le (sub_nonneg.mpr hx_Icc.2); rw [Real.sin_pi_sub] at hle; linarith
  have hD_bounds := poissonDenom_bounds_of_admissible ha (critAngle q a)
  rw [mem_admissibleA_iff] at ha; rw [mem_admissibleQ_iff] at hq
  have hdP_eq := deriv_poissonNegKernel habs_a (critAngle q a)
  have hdP_lower : 1 / 48 ≤ deriv (poissonNegKernel a) (critAngle q a) := by
    rw [hdP_eq, le_div_iff₀ (sq_pos_of_pos (by linarith [hD_bounds.1]))]
    have h2a_ge : 5 / 9 ≤ 2 * a * (1 - a ^ 2) := by nlinarith
    nlinarith [mul_le_mul h2a_ge hsin_ge (by norm_num) (by nlinarith), hD_bounds.1, hD_bounds.2]
  have hdP_upper : deriv (poissonNegKernel a) (critAngle q a) ≤ 10 := by
    have hP := poissonNegKernel_critAngle ⟨ha.1, ha.2⟩ ⟨hq.1, hq.2⟩
    rw [poissonNegKernel_def] at hP
    have hD_pos : 0 < 1 + 2 * a * Real.cos (critAngle q a) + a ^ 2 := by linarith [hD_bounds.1]
    have hmul := (div_eq_iff hD_pos.ne').mp hP
    rw [hdP_eq, div_le_iff₀ (sq_pos_of_pos hD_pos)]
    have hD_ge : 4 / 9 ≤ 1 + 2 * a * Real.cos (critAngle q a) + a ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hq.2 hD_pos.le]
    have hnum_le : 2 * a * (1 - a ^ 2) * Real.sin (critAngle q a) ≤ 1 :=
      (mul_le_of_le_one_right (by nlinarith) (Real.sin_le_one _)).trans (by nlinarith)
    nlinarith [sq_nonneg (1 + 2 * a * Real.cos (critAngle q a) + a ^ 2 - 4 / 9)]
  exact ⟨hsin_ge, hx_enc, hdP_lower, hdP_upper⟩

private lemma critCos_critAngle_deriv_bounds {a q : ℝ}
    (ha : a ∈ admissibleA) (hq : q ∈ admissibleQ) :
    |((1 - 1 / q) / a ^ 2 - (1 + 1 / q)) / 2| ≤ 2 ∧
      |-(((1 - 1 / q) / a ^ 2 - (1 + 1 / q)) / 2) / Real.sqrt (1 - critCos q a ^ 2)| ≤ 10 / 3 := by
  obtain ⟨hsin_ge, _, _, _⟩ := critAngle_sin_and_enclosure ha hq
  have hsqrt_ge : 3 / 5 ≤ Real.sqrt (1 - critCos q a ^ 2) := by
    rwa [critAngle_def, Real.sin_arccos] at hsin_ge
  rw [mem_admissibleA_iff] at ha; rw [mem_admissibleQ_iff] at hq
  have hq_pos : 0 < q := by linarith
  have ha2_pos : 0 < a ^ 2 := sq_pos_of_pos (by linarith)
  have hinv_lo : 4 / 5 ≤ 1 / q := (div_le_div_iff₀ (by norm_num) hq_pos).mpr (by linarith)
  have hinv_hi : 1 / q ≤ 5 / 4 := (div_le_div_iff₀ hq_pos (by norm_num)).mpr (by linarith)
  have hd_lo : -1 ≤ (1 - 1 / q) / a ^ 2 := (le_div_iff₀ ha2_pos).mpr
    (by nlinarith [sq_nonneg (a - 1 / 2)])
  have hd_hi : (1 - 1 / q) / a ^ 2 ≤ 1 := (div_le_iff₀ ha2_pos).mpr
    (by nlinarith [sq_nonneg (a - 1 / 2)])
  have hdc : |((1 - 1 / q) / a ^ 2 - (1 + 1 / q)) / 2| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨hdc, ?_⟩
  rw [abs_div, abs_neg, abs_of_pos (by linarith : 0 < Real.sqrt (1 - critCos q a ^ 2)),
    div_le_iff₀ (by linarith : 0 < Real.sqrt (1 - critCos q a ^ 2))]; nlinarith

/-- Uniform bounds on $h_q(a)$, $x_q(a)$, $x_q'(a)$, and $P_{-a}'(x_q(a))$ across all admissible
pairs $(a, q) \in [1/2, 2/3] \times [4/5, 5/4]$. -/
theorem exists_admissible_critAngle_bounds :
    ∃ C > (1 : ℝ), ∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∀ {a q : ℝ}, a ∈ admissibleA → q ∈ admissibleQ →
        |critCos q a| ≤ 1 - δ ∧ |deriv (critCos q) a| ≤ C ∧
        critAngle q a ∈ Set.Icc δ (Real.pi - δ) ∧ δ ≤ Real.sin (critAngle q a) ∧
        deriv (reducedPhase a q) (critAngle q a) = 0 ∧ |deriv (critAngle q) a| ≤ C ∧
        δ ≤ |deriv (poissonNegKernel a) (critAngle q a)| ∧
        |deriv (poissonNegKernel a) (critAngle q a)| ≤ C := by
  refine ⟨10, by norm_num, 1 / 48, ⟨by norm_num, by norm_num⟩, fun {a q} ha hq ↦ ?_⟩
  obtain ⟨hsin_ge, hx_enc, hdP_lower, hdP_upper⟩ := critAngle_sin_and_enclosure ha hq
  obtain ⟨hdc_abs, hdx_abs⟩ := critCos_critAngle_deriv_bounds ha hq
  have hc_bounds := critCos_bounds_of_admissible ha hq
  have ha_nhd : a ∈ Set.Ioo (9 / 20 : ℝ) (7 / 10) := by
    rw [mem_admissibleA_iff] at ha; exact ⟨by linarith, by linarith⟩
  have hcrit_zero := (deriv_reducedPhase_eq_zero_iff_on_Icc ha hq
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩).mpr rfl
  rw [(hasDerivAt_critCos (by rw [mem_admissibleA_iff] at ha; linarith)
      (by rw [mem_admissibleQ_iff] at hq; linarith)).deriv,
    (hasDerivAt_critAngle_on_nhd ha_nhd hq).deriv,
    abs_of_pos (by linarith : 0 < deriv (poissonNegKernel a) (critAngle q a))]
  exact ⟨by linarith [hc_bounds.2.2], by linarith, ⟨by linarith [hx_enc.1], by linarith [hx_enc.2]⟩,
    by linarith, hcrit_zero, by linarith, hdP_lower, hdP_upper⟩

/-! ### Uniform stationary phase approximation for $I_{m, n}$ -/

private lemma sin_ge_on_trimmed_interval {x : ℝ}
    (hx : x ∈ Set.Icc (1 / 32 : ℝ) (Real.pi - 1 / 32)) : 1 / 64 ≤ Real.sin x := by
  have hsin32 : (1 / 64 : ℝ) ≤ Real.sin (1 / 32) := by
    have h := Real.abs_sub_sin_le (1 / 32 : ℝ)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 32)] at h; linarith [(abs_le.mp h).2]
  by_cases hmid : x ≤ Real.pi / 2
  · exact hsin32.trans
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hmid hx.1)
  · push Not at hmid; rw [← Real.sin_pi_sub x]
    exact hsin32.trans (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith) (by linarith [hx.2]))

private lemma abs_deriv_deriv_poissonNegKernel_le {a : ℝ} (ha : a ∈ admissibleA) (x : ℝ) :
    |deriv (deriv (poissonNegKernel a)) x| ≤ 8000 := by
  have ha_ioo := admissibleA_subset_Ioo ha
  have habs_a : |a| < 1 := abs_lt.mpr ⟨by linarith [ha_ioo.1], ha_ioo.2⟩
  have hD := poissonDenom_bounds_of_admissible ha x
  have hD_pos : 0 < 1 + 2 * a * Real.cos x + a ^ 2 := by linarith [hD.1]
  rw [mem_admissibleA_iff] at ha
  rw [(hasDerivAt_deriv_poissonNegKernel habs_a x).deriv, abs_div, abs_pow, abs_of_pos hD_pos,
    div_le_iff₀ (pow_pos hD_pos 3)]
  have hc1 : |Real.cos x * (1 + 2 * a * Real.cos x + a ^ 2)| ≤ 4 := by
    rw [abs_mul, abs_of_pos hD_pos]
    nlinarith [Real.abs_cos_le_one x, abs_nonneg (Real.cos x), hD.2]
  have hs1 : |4 * a * Real.sin x ^ 2| ≤ 8 / 3 := by
    rw [abs_of_nonneg (by nlinarith [sq_nonneg (Real.sin x)] : 0 ≤ 4 * a * Real.sin x ^ 2)]
    nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.cos x), ha.2]
  have hnum_abs : |2 * a * (1 - a ^ 2) *
      (Real.cos x * (1 + 2 * a * Real.cos x + a ^ 2) + 4 * a * Real.sin x ^ 2)| ≤ 8 := by
    rw [abs_mul, abs_of_pos (by nlinarith : 0 < 2 * a * (1 - a ^ 2))]
    have h2a_le : 2 * a * (1 - a ^ 2) ≤ 1 := by nlinarith
    have hinner := (abs_add_le (Real.cos x * (1 + 2 * a * Real.cos x + a ^ 2))
      (4 * a * Real.sin x ^ 2)).trans (by linarith : _ ≤ (20 / 3 : ℝ))
    nlinarith [abs_nonneg (Real.cos x * (1 + 2 * a * Real.cos x + a ^ 2) + 4 * a * Real.sin x ^ 2)]
  linarith [pow_le_pow_left₀ (by norm_num) hD.1 3]

/-- Uniform stationary phase asymptotic for $\int_0^\pi \exp(i n F_q(x)) \, dx$ across
$a \in [1/2, 2/3]$, $q \in [4/5, 5/4]$, and $n \ge 1$ with $O(n^{-3/5})$ remainder. -/
theorem exists_uniform_stationaryPhase_reducedPhase :
    ∃ C > (0 : ℝ), ∀ {a q : ℝ} {n : ℕ}, a ∈ admissibleA → q ∈ admissibleQ → 1 ≤ n →
      ‖(∫ x in (0 : ℝ)..Real.pi,
          Complex.exp (Complex.I * (((n : ℝ) * reducedPhase a q x : ℝ) : ℂ))) -
        (Real.sqrt (2 * Real.pi) : ℂ) * (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          Complex.exp (Complex.I *
            (((n : ℝ) * reducedPhase a q (critAngle q a) + Real.pi / 4 : ℝ) : ℂ)) /
          (Real.sqrt (|deriv (poissonNegKernel a) (critAngle q a)|) : ℂ)‖ ≤
        C * (n : ℝ) ^ (-(3 / 5 : ℝ)) := by
  let N₀ : ℕ := 32 ^ 5
  refine ⟨16000 + 8 * 8000 + 28 * ((N₀ : ℝ) ^ (3 / 5 : ℝ)), by positivity,
    fun {a q n} ha hq hn ↦ ?_⟩
  obtain ⟨_, hc_enc, hdP_c_ge, _⟩ := critAngle_sin_and_enclosure ha hq
  have ha_ioo := admissibleA_subset_Ioo ha
  have habs_a : |a| < 1 := abs_lt.mpr ⟨by linarith [ha_ioo.1], ha_ioo.2⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.one_le_iff_ne_zero.mp hn |>.bot_lt)
  have hD_all := poissonDenom_bounds_of_admissible ha
  let c : ℝ := critAngle q a
  have hc_ioo : c ∈ Set.Ioo (0 : ℝ) Real.pi := ⟨by linarith [hc_enc.1], by linarith [hc_enc.2]⟩
  have hdP_c_pos : 0 < deriv (poissonNegKernel a) c := by linarith
  by_cases hn_large : N₀ ≤ n
  · let F : ℝ → ℝ := fun x ↦ (n : ℝ) * reducedPhase a q x
    let l₂ : ℝ := (1 / 2000 : ℝ) * (n : ℝ)
    let l₃ : ℝ := 8000 * (n : ℝ)
    let η : ℝ := (n : ℝ) ^ (-(2 / 5 : ℝ))
    have hη_pos : 0 < η := Real.rpow_pos_of_pos hn_pos _
    have hη_le : η ≤ 1 / 32 := by
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity)
        (by exact_mod_cast hn_large : (32 : ℝ) ^ (5 : ℕ) ≤ (n : ℝ))
        (by norm_num : (-(2 / 5 : ℝ)) ≤ 0)
      have h2 : ((32 : ℝ) ^ (5 : ℕ)) ^ (-(2 / 5 : ℝ)) = (1 / 1024 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      linarith
    have hF_smooth : ContDiff ℝ 3 F := by
      unfold F reducedPhase
      exact contDiff_const.mul ((contDiff_poissonPhase habs_a 2).sub
        (contDiff_const.mul contDiff_id))
    have hF1 : ∀ x : ℝ, deriv F x = (n : ℝ) * (poissonNegKernel a x - q) := fun x ↦
      ((hasDerivAt_reducedPhase habs_a q x).const_mul (n : ℝ)).deriv
    have hF2 : ∀ x : ℝ, iteratedDeriv 2 F x = (n : ℝ) * deriv (poissonNegKernel a) x := fun x ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one, funext hF1, deriv_poissonNegKernel habs_a x]
      exact (((hasDerivAt_poissonNegKernel habs_a x).sub_const q).const_mul (n : ℝ)).deriv
    have hF3 : ∀ x : ℝ, iteratedDeriv 3 F x =
        (n : ℝ) * deriv (deriv (poissonNegKernel a)) x := fun x ↦ by
      rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, funext hF2]
      exact deriv_const_mul (n : ℝ) (hasDerivAt_deriv_poissonNegKernel habs_a x).differentiableAt
    have hha := mem_admissibleA_iff.mp ha
    have hF2_pos : ∀ x ∈ Set.Ioo (0 : ℝ) Real.pi, 0 < iteratedDeriv 2 F x := fun x hx ↦ by
      rw [hF2 x, deriv_poissonNegKernel habs_a x]
      exact mul_pos hn_pos (div_pos (mul_pos (by nlinarith [hha.1, hha.2])
        (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2)) (sq_pos_of_pos (by linarith [(hD_all x).1])))
    have hFc' : deriv F c = 0 := by
      rw [hF1 c, ← deriv_reducedPhase habs_a q c,
        (deriv_reducedPhase_eq_zero_iff_on_Icc ha hq (Set.Ioo_subset_Icc_self hc_ioo)).mpr rfl,
        mul_zero]
    have hsub_trim : Set.Icc (c - η) (c + η) ⊆ Set.Icc (1 / 32 : ℝ) (Real.pi - 1 / 32) :=
      fun x hx ↦ ⟨by linarith [hx.1, hc_enc.1, hη_le], by linarith [hx.2, hc_enc.2, hη_le]⟩
    have hsub_pi : Set.Icc (c - η) (c + η) ⊆ Set.Icc (0 : ℝ) Real.pi :=
      hsub_trim.trans fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hF2_ge : ∀ x ∈ Set.Icc (c - η) (c + η), l₂ ≤ iteratedDeriv 2 F x := fun x hx ↦ by
      have hsin_ge := sin_ge_on_trimmed_interval (hsub_trim hx)
      rw [hF2 x, deriv_poissonNegKernel habs_a x]; dsimp only [l₂]
      rw [mul_comm (1 / 2000 : ℝ) (n : ℝ)]; refine mul_le_mul_of_nonneg_left ?_ hn_pos.le
      have h2a_ge : 5 / 9 ≤ 2 * a * (1 - a ^ 2) := by nlinarith [hha.1, hha.2]
      rw [le_div_iff₀ (sq_pos_of_pos (by linarith [(hD_all x).1]))]
      nlinarith [mul_le_mul h2a_ge hsin_ge (by norm_num) (by nlinarith [hha.1, hha.2]),
        (hD_all x).1, (hD_all x).2]
    have hF3_le : ∀ x ∈ Set.Icc (0 : ℝ) Real.pi, |iteratedDeriv 3 F x| ≤ l₃ := fun x _ ↦ by
      rw [hF3 x, abs_mul, abs_of_pos hn_pos]; dsimp only [l₃]; rw [mul_comm 8000 (n : ℝ)]
      exact mul_le_mul_of_nonneg_left (abs_deriv_deriv_poissonNegKernel_le ha x) hn_pos.le
    have hsp := norm_integral_exp_I_sub_stationaryPhase_le (A := 0) (B := Real.pi)
      (F := F) (c := c) (l₂ := l₂) (l₃ := l₃) (η := η) hF_smooth hF2_pos hc_ioo hFc'
      (by dsimp only [l₂]; positivity) hη_pos hsub_pi hF2_ge hF3_le
    have hmain_eq : (Real.sqrt (2 * Real.pi) : ℂ) *
          Complex.exp (Complex.I * ((F c + Real.pi / 4 : ℝ) : ℂ)) /
          (((iteratedDeriv 2 F c) ^ (1 / 2 : ℝ) : ℝ) : ℂ) =
        (Real.sqrt (2 * Real.pi) : ℂ) * (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (((n : ℝ) * reducedPhase a q c + Real.pi / 4 : ℝ) : ℂ)) /
          (Real.sqrt (|deriv (poissonNegKernel a) c|) : ℂ) := by
      rw [hF2 c, ← Real.sqrt_eq_rpow, Real.sqrt_mul hn_pos.le, abs_of_pos hdP_c_pos,
        Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow]; dsimp only [F]; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hn_pos).ne',
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hdP_c_pos).ne']
    rw [hmain_eq] at hsp
    have ht2 : 1 / (η * l₂) = 2000 * (n : ℝ) ^ (-(3 / 5 : ℝ)) := by
      dsimp only [η, l₂]; rw [show (n : ℝ) ^ (-(2 / 5 : ℝ)) * ((1 / 2000 : ℝ) * (n : ℝ)) =
        (1 / 2000 : ℝ) * ((n : ℝ) ^ (-(2 / 5 : ℝ)) * (n : ℝ)) by ring,
        ← Real.rpow_add_one hn_pos.ne', show (-(2 / 5 : ℝ)) + 1 = 3 / 5 by norm_num,
        Real.rpow_neg hn_pos.le, ← one_div]
      field_simp [(Real.rpow_pos_of_pos hn_pos (3 / 5 : ℝ)).ne']
    have ht3 : η ^ 4 * l₃ = 8000 * (n : ℝ) ^ (-(3 / 5 : ℝ)) := by
      dsimp only [η, l₃]; rw [← Real.rpow_mul_natCast hn_pos.le,
        show (-(2 / 5 : ℝ)) * (4 : ℕ) = -(8 / 5 : ℝ) by norm_num,
        show ((n : ℝ) ^ (-(8 / 5 : ℝ))) * (8000 * (n : ℝ)) =
          8000 * ((n : ℝ) ^ (-(8 / 5 : ℝ)) * (n : ℝ)) by ring, ← Real.rpow_add_one hn_pos.ne']
      norm_num
    have hN0_nn : 0 ≤ 28 * ((N₀ : ℝ) ^ (3 / 5 : ℝ)) * (n : ℝ) ^ (-(3 / 5 : ℝ)) := by positivity
    rw [ht2, ht3] at hsp; linarith
  · push Not at hn_large
    have hint_norm : ‖∫ x in (0 : ℝ)..Real.pi,
        Complex.exp (Complex.I * (((n : ℝ) * reducedPhase a q x : ℝ) : ℂ))‖ ≤ Real.pi := by
      simpa [abs_of_pos Real.pi_pos] using intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := Real.pi) (C := 1)
        (f := fun x ↦ Complex.exp (Complex.I * (((n : ℝ) * reducedPhase a q x : ℝ) : ℂ)))
        fun x _ ↦ by rw [Complex.norm_exp_I_mul_ofReal]
    have hmain_norm : ‖(Real.sqrt (2 * Real.pi) : ℂ) * (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((n : ℝ) * reducedPhase a q c + Real.pi / 4 : ℝ) : ℂ)) /
        (Real.sqrt (|deriv (poissonNegKernel a) c|) : ℂ)‖ ≤ 21 := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one,
        Complex.norm_of_nonneg (Real.sqrt_nonneg _),
        Complex.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
        Complex.norm_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hdP_c_pos,
        div_le_iff₀ (Real.sqrt_pos.mpr hdP_c_pos)]
      have h1 : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by norm_num)
      have h2 : 1 / 7 ≤ Real.sqrt (deriv (poissonNegKernel a) c) :=
        (Real.le_sqrt (by norm_num) hdP_c_pos.le).mpr (by linarith)
      have h3 : Real.sqrt (2 * Real.pi) ≤ 3 :=
        (Real.sqrt_le_left (by norm_num)).mpr (by linarith [Real.pi_lt_four])
      nlinarith [Real.sqrt_nonneg (2 * Real.pi)]
    refine (norm_sub_le _ _).trans ?_
    have hge := Real.rpow_le_rpow hn_pos.le (by exact_mod_cast hn_large.le : (n : ℝ) ≤ (N₀ : ℝ))
      (by norm_num : (0 : ℝ) ≤ 3 / 5)
    have hcancel : ((n : ℝ) ^ (3 / 5 : ℝ)) * (n : ℝ) ^ (-(3 / 5 : ℝ)) = 1 := by
      rw [← Real.rpow_add hn_pos]; norm_num
    nlinarith [Real.pi_lt_four, Real.rpow_pos_of_pos hn_pos (-(3 / 5 : ℝ))]

/-- Specialization of `exists_uniform_stationaryPhase_reducedPhase` to integer frequency indices
$m, n \in \mathbb{N}$ with $n \ge 1$ and $q = m / n \in [4/5, 5/4]$. -/
theorem exists_uniform_stationaryPhase_discAutIntegral :
    ∃ C > (0 : ℝ), ∀ {a : ℝ} {n m : ℕ},
      a ∈ admissibleA → 1 ≤ n → (m : ℝ) / (n : ℝ) ∈ admissibleQ →
      ‖(∫ x in (0 : ℝ)..Real.pi,
          Complex.exp (Complex.I * (((n : ℝ) * poissonPhase a x - (m : ℝ) * x : ℝ) : ℂ))) -
        (Real.sqrt (2 * Real.pi) : ℂ) * (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (((n : ℝ) * reducedPhase a ((m : ℝ) / (n : ℝ))
            (critAngle ((m : ℝ) / (n : ℝ)) a) + Real.pi / 4 : ℝ) : ℂ)) /
          (Real.sqrt (|deriv (poissonNegKernel a)
            (critAngle ((m : ℝ) / (n : ℝ)) a)|) : ℂ)‖ ≤ C * (n : ℝ) ^ (-(3 / 5 : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_stationaryPhase_reducedPhase
  refine ⟨C, hC, fun {a n m} ha hn hq ↦ ?_⟩
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  have hcongr : (∫ x in (0 : ℝ)..Real.pi,
      Complex.exp (Complex.I * (((n : ℝ) * poissonPhase a x - (m : ℝ) * x : ℝ) : ℂ))) =
      ∫ x in (0 : ℝ)..Real.pi, Complex.exp (Complex.I *
        (((n : ℝ) * reducedPhase a ((m : ℝ) / (n : ℝ)) x : ℝ) : ℂ)) :=
    intervalIntegral.integral_congr fun x _ ↦ by
      rw [reducedPhase_def, show (n : ℝ) * poissonPhase a x - (m : ℝ) * x =
        (n : ℝ) * (poissonPhase a x - (m : ℝ) / (n : ℝ) * x) by field_simp [hn_ne]]
  rw [hcongr]; exact hbound ha hq hn

/-! ### Critical phase value $\varphi_q(a)$, envelope derivative, and Van der Corput cancellation -/

/-- Critical value $\varphi_q(a) = F_q(x_q(a)) = V_a(x_q(a)) - q x_q(a)$ at $x_q(a)$. -/
noncomputable def critPhaseVal (q a : ℝ) : ℝ := reducedPhase a q (critAngle q a)
theorem critPhaseVal_def (q a : ℝ) : critPhaseVal q a = reducedPhase a q (critAngle q a) := rfl
@[simp, grind =] theorem critPhaseVal_one_right (q : ℝ) :
    critPhaseVal q 1 = poissonPhase 1 Real.pi - q * Real.pi := by
  simp [critPhaseVal_def, reducedPhase_def]

private lemma hasDerivAt_poissonNegKernel_left {a : ℝ} (ha : |a| < 1) (t : ℝ) :
    HasDerivAt (fun b : ℝ ↦ poissonNegKernel b t)
      (-2 * ((2 * a + (1 + a ^ 2) * Real.cos t) / (1 + 2 * a * Real.cos t + a ^ 2) ^ 2)) a := by
  unfold poissonNegKernel
  have hD_ne := (poissonDenom_pos_of_abs_lt_one ha t).ne'
  have hnum : HasDerivAt (fun b : ℝ ↦ 1 - b ^ 2) (-2 * a) a :=
    ((hasDerivAt_const a (1 : ℝ)).sub (hasDerivAt_pow 2 a)).congr_deriv (by ring)
  have h1 : HasDerivAt (fun b : ℝ ↦ 2 * b * Real.cos t) (2 * Real.cos t) a :=
    (((hasDerivAt_id a).const_mul 2).mul_const (Real.cos t)).congr_deriv (by ring)
  have hden : HasDerivAt (fun b : ℝ ↦ 1 + 2 * b * Real.cos t + b ^ 2) (2 * Real.cos t + 2 * a) a :=
    ((h1.const_add 1).add (hasDerivAt_pow 2 a)).congr_deriv (by ring)
  exact (hnum.div hden hD_ne).congr_deriv (by field_simp [hD_ne]; ring)

private lemma antideriv_poissonNegKernel_deriv_a {a : ℝ} (ha : |a| < 1) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -2 * Real.sin s / (1 + 2 * a * Real.cos s + a ^ 2))
      (-2 * ((2 * a + (1 + a ^ 2) * Real.cos t) / (1 + 2 * a * Real.cos t + a ^ 2) ^ 2)) t := by
  have hD_ne := (poissonDenom_pos_of_abs_lt_one ha t).ne'
  have hden : HasDerivAt (fun s : ℝ ↦ 1 + 2 * a * Real.cos s + a ^ 2) (-2 * a * Real.sin t) t :=
    (((Real.hasDerivAt_cos t).const_mul (2 * a)).const_add 1 |>.add_const (a ^ 2)).congr_deriv
      (by ring)
  refine (((Real.hasDerivAt_sin t).const_mul (-2)).div hden hD_ne).congr_deriv ?_
  rw [← mul_div_assoc, div_eq_div_iff (pow_ne_zero 2 hD_ne) (pow_ne_zero 2 hD_ne)]
  linear_combination (-4 * a * (1 + 2 * a * Real.cos t + a ^ 2) ^ 2) * Real.sin_sq_add_cos_sq t

private lemma abs_poissonNegKernel_deriv_a_le {b : ℝ}
    (hb : b ∈ Set.Ioo (2 / 5 : ℝ) (4 / 5)) (t : ℝ) :
    ‖-2 * ((2 * b + (1 + b ^ 2) * Real.cos t) / (1 + 2 * b * Real.cos t + b ^ 2) ^ 2)‖ ≤ 10000 := by
  have hD_ge : (1 / 25 : ℝ) ≤ 1 + 2 * b * Real.cos t + b ^ 2 := by
    have h1 := one_sub_abs_sq_le_poissonDenom (a := b) t
    rw [abs_of_pos (by linarith [hb.1] : 0 < b)] at h1; nlinarith [hb.2]
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
    abs_of_pos (by linarith : 0 < 1 + 2 * b * Real.cos t + b ^ 2),
    show |-2| * (|2 * b + (1 + b ^ 2) * Real.cos t| / (1 + 2 * b * Real.cos t + b ^ 2) ^ 2) =
      (2 * |2 * b + (1 + b ^ 2) * Real.cos t|) / (1 + 2 * b * Real.cos t + b ^ 2) ^ 2 by
        norm_num [mul_div_assoc], div_le_iff₀ (sq_pos_of_pos (by linarith))]
  have hc : |(1 + b ^ 2) * Real.cos t| ≤ 1 + b ^ 2 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one t)
  have hb_abs : |2 * b| ≤ 8 / 5 := by rw [abs_of_pos (by linarith [hb.1])]; linarith [hb.2]
  have hnum_le := (abs_add_le (2 * b) ((1 + b ^ 2) * Real.cos t)).trans
    (by nlinarith [hb.1, hb.2] : _ ≤ (4 : ℝ))
  linarith [pow_le_pow_left₀ (by norm_num) hD_ge 2]

private lemma hasDerivAt_poissonPhase_left {a : ℝ} (ha : a ∈ Set.Ioo (9 / 20 : ℝ) (7 / 10))
    (x : ℝ) : HasDerivAt (fun b : ℝ ↦ poissonPhase b x)
      (-2 * Real.sin x / (1 + 2 * a * Real.cos x + a ^ 2)) a := by
  have hs : Set.Ioo (2 / 5 : ℝ) (4 / 5) ∈ 𝓝 a :=
    isOpen_Ioo.mem_nhds ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have habs_sub : ∀ b ∈ Set.Ioo (2 / 5 : ℝ) (4 / 5), |b| < 1 :=
    fun b hb ↦ abs_lt.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have ha_sub : a ∈ Set.Ioo (2 / 5 : ℝ) (4 / 5) := ⟨by linarith [ha.1], by linarith [ha.2]⟩
  let F' : ℝ → ℝ → ℝ := fun b t ↦
    -2 * ((2 * b + (1 + b ^ 2) * Real.cos t) / (1 + 2 * b * Real.cos t + b ^ 2) ^ 2)
  have hcont_F' : Continuous (F' a) := continuous_const.mul (Continuous.div (by fun_prop)
    (by fun_prop) fun t ↦ pow_ne_zero 2 (poissonDenom_pos_of_abs_lt_one (habs_sub a ha_sub) t).ne')
  have hleib := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := 0) (b := x) (F := fun b t ↦ poissonNegKernel b t) (F' := F')
    (bound := fun _ ↦ (10000 : ℝ)) hs ?_ ?_ hcont_F'.aestronglyMeasurable ?_
    intervalIntegrable_const ?_).2
  · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ antideriv_poissonNegKernel_deriv_a (habs_sub a ha_sub) t)
      (hcont_F'.intervalIntegrable 0 x)
    simp only [Real.sin_zero, mul_zero, zero_div, sub_zero] at hftc; exact hleib.congr_deriv hftc
  · filter_upwards [hs] with b hb
    exact ((contDiff_poissonNegKernel (habs_sub b hb) (k := 0)).continuous).aestronglyMeasurable
  · exact ((contDiff_poissonNegKernel (habs_sub a ha_sub) (k := 0)).continuous).intervalIntegrable
      0 x
  · filter_upwards with t _ b hb; exact abs_poissonNegKernel_deriv_a_le hb t
  · filter_upwards with t _ b hb; exact hasDerivAt_poissonNegKernel_left (habs_sub b hb) t

private lemma hasDerivAt_critPhaseVal_on_nhd {a q : ℝ}
    (ha : a ∈ Set.Ioo (9 / 20 : ℝ) (7 / 10)) (hq : q ∈ admissibleQ) : HasDerivAt (critPhaseVal q)
      (-2 * Real.sin (critAngle q a) / (1 + 2 * a * Real.cos (critAngle q a) + a ^ 2)) a := by
  have habs_nhd : ∀ b ∈ Set.Ioo (9 / 20 : ℝ) (7 / 10), |b| < 1 :=
    fun b hb ↦ abs_lt.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hP_crit := poissonNegKernel_critAngle_on_nhd ha hq
  let c₀ : ℝ := critAngle q a
  let h₁ : ℝ → ℝ := fun b ↦ reducedPhase a q (critAngle q b)
  let h₂ : ℝ → ℝ := fun b ↦ poissonPhase b c₀ - poissonPhase a c₀
  let h₃ : ℝ → ℝ := fun b ↦ ∫ t in c₀..critAngle q b, (poissonNegKernel b t - poissonNegKernel a t)
  have hh₁ : HasDerivAt h₁ 0 a := by
    have hcomp := (hasDerivAt_reducedPhase (habs_nhd a ha) q c₀).comp a
      (hasDerivAt_critAngle_on_nhd ha hq)
    exact hcomp.congr_deriv (by rw [hP_crit, sub_self, zero_mul])
  have hh₂ : HasDerivAt h₂ (-2 * Real.sin c₀ / (1 + 2 * a * Real.cos c₀ + a ^ 2)) a :=
    (hasDerivAt_poissonPhase_left ha c₀).sub_const (poissonPhase a c₀)
  have hh₃ : HasDerivAt h₃ 0 a := by
    let φ : ℝ → ℝ := fun b ↦ 10000 * (b - a) * (critAngle q b - c₀)
    have hφ : HasDerivAt φ 0 a := by
      have hd1 : HasDerivAt (fun b : ℝ ↦ 10000 * (b - a)) 10000 a := by
        simpa using ((hasDerivAt_id a).sub_const a).const_mul 10000
      exact (hd1.mul ((hasDerivAt_critAngle_on_nhd ha hq).sub_const c₀)).congr_deriv (by simp [c₀])
    rw [hasDerivAt_iff_isLittleO]; refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
    filter_upwards [isOpen_Ioo.mem_nhds ha, (hasDerivAt_iff_isLittleO.mp hφ).def hε] with b hb hεb
    have hlip_P : ∀ t : ℝ, ‖poissonNegKernel b t - poissonNegKernel a t‖ ≤ 10000 * ‖b - a‖ :=
      fun t ↦ Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun u ↦ poissonNegKernel u t)
        (f' := fun u ↦ -2 * ((2 * u + (1 + u ^ 2) * Real.cos t) /
          (1 + 2 * u * Real.cos t + u ^ 2) ^ 2))
        (s := Set.Icc (min a b) (max a b))
        (fun u hu ↦ (hasDerivAt_poissonNegKernel_left
          (abs_lt.mpr ⟨by linarith [lt_min ha.1 hb.1, hu.1],
            by linarith [max_lt ha.2 hb.2, hu.2]⟩) t).hasDerivWithinAt)
        (fun u hu ↦ abs_poissonNegKernel_deriv_a_le
          ⟨by linarith [lt_min ha.1 hb.1, hu.1], by linarith [max_lt ha.2 hb.2, hu.2]⟩ t)
        (convex_Icc (min a b) (max a b))
        ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := c₀) (b := critAngle q b)
      (C := 10000 * ‖b - a‖) (f := fun t ↦ poissonNegKernel b t - poissonNegKernel a t)
      fun t _ ↦ hlip_P t
    have h₃a : h₃ a = 0 := by simp [h₃, c₀]
    have hφa : φ a = 0 := by simp [φ]
    simp only [h₃a, hφa, sub_zero, smul_zero] at hεb ⊢
    have hφ_norm : 10000 * ‖b - a‖ * |critAngle q b - c₀| = ‖φ b‖ := by
      dsimp only [φ]
      rw [norm_mul, norm_mul, Real.norm_ofNat, Real.norm_eq_abs (critAngle q b - c₀)]
    exact (hint.trans_eq hφ_norm).trans hεb
  have heq : ∀ᶠ b in 𝓝 a, critPhaseVal q b = h₁ b + h₂ b + h₃ b := by
    filter_upwards [isOpen_Ioo.mem_nhds ha] with b hb
    dsimp only [critPhaseVal, reducedPhase, poissonPhase, h₁, h₂, h₃]
    have hcb := (contDiff_poissonNegKernel (habs_nhd b hb) (k := 0)).continuous
    have hca := (contDiff_poissonNegKernel (habs_nhd a ha) (k := 0)).continuous
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hcb.intervalIntegrable (μ := volume) 0 c₀)
      (hcb.intervalIntegrable (μ := volume) c₀ (critAngle q b)),
      intervalIntegral.integral_add_adjacent_intervals
      (hca.intervalIntegrable (μ := volume) 0 c₀)
      (hca.intervalIntegrable (μ := volume) c₀ (critAngle q b)),
      intervalIntegral.integral_sub
      (hcb.intervalIntegrable (μ := volume) c₀ (critAngle q b))
      (hca.intervalIntegrable (μ := volume) c₀ (critAngle q b))]
  exact (((hh₁.add hh₂).add hh₃).congr_of_eventuallyEq heq).congr_deriv (by ring)

/-- Exact envelope derivative $\varphi_q'(a) = \frac{-2 \sin(x_q(a))}{1 + 2 a \cos(x_q(a)) + a^2}$
for $a \in [1/2, 2/3]$ and $q \in [4/5, 5/4]$. -/
theorem deriv_critPhaseVal_eq_neg_two_sin_div {a q : ℝ}
    (ha : a ∈ admissibleA) (hq : q ∈ admissibleQ) :
    deriv (critPhaseVal q) a =
      -2 * Real.sin (critAngle q a) / (1 + 2 * a * Real.cos (critAngle q a) + a ^ 2) :=
  (hasDerivAt_critPhaseVal_on_nhd
    (by rw [mem_admissibleA_iff] at ha; exact ⟨by linarith, by linarith⟩) hq).deriv

private lemma hasDerivAt_deriv_critPhaseVal_on_nhd {a q : ℝ}
    (ha : a ∈ Set.Ioo (9 / 20 : ℝ) (7 / 10)) (hq : q ∈ admissibleQ) :
    HasDerivAt (deriv (critPhaseVal q))
      (-2 * q *
        ((Real.cos (critAngle q a) *
            (-(((1 - 1 / q) / a ^ 2 - (1 + 1 / q)) / 2) / Real.sqrt (1 - critCos q a ^ 2)) *
            (1 - a ^ 2) + 2 * a * Real.sin (critAngle q a)) /
          (1 - a ^ 2) ^ 2)) a := by
  have hev : deriv (critPhaseVal q) =ᶠ[𝓝 a]
      fun b ↦ -2 * q * (Real.sin (critAngle q b) / (1 - b ^ 2)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ha] with b hb
    rw [(hasDerivAt_critPhaseVal_on_nhd hb hq).deriv]
    have hP := poissonNegKernel_critAngle_on_nhd hb hq; rw [poissonNegKernel_def] at hP
    have habs_b : |b| < 1 := abs_lt.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have hD_ne := (poissonDenom_pos_of_abs_lt_one habs_b (critAngle q b)).ne'
    have h1b2 : 1 - b ^ 2 ≠ 0 := by nlinarith [hb.1, hb.2]
    rw [← mul_div_assoc, div_eq_div_iff hD_ne h1b2]
    linear_combination -2 * Real.sin (critAngle q b) * ((div_eq_iff hD_ne).mp hP)
  have hnum : HasDerivAt (fun b : ℝ ↦ Real.sin (critAngle q b))
      (Real.cos (critAngle q a) *
        (-(((1 - 1 / q) / a ^ 2 - (1 + 1 / q)) / 2) / Real.sqrt (1 - critCos q a ^ 2))) a :=
    (Real.hasDerivAt_sin (critAngle q a)).comp a (hasDerivAt_critAngle_on_nhd ha hq)
  have hden : HasDerivAt (fun b : ℝ ↦ 1 - b ^ 2) (-2 * a) a :=
    ((hasDerivAt_const a (1 : ℝ)).sub (hasDerivAt_pow 2 a)).congr_deriv (by ring)
  have h1a2_ne : 1 - a ^ 2 ≠ 0 := by nlinarith [ha.1, ha.2]
  exact (((hnum.div hden h1a2_ne).const_mul (-2 * q)).congr_of_eventuallyEq hev).congr_deriv
    (by ring)

private lemma critPhaseVal_deriv_enclosure {a q : ℝ}
    (ha : a ∈ admissibleA) (hq : q ∈ admissibleQ) :
    3 / 10 ≤ |deriv (critPhaseVal q) a| ∧
      deriv (critPhaseVal q) a ≤ -(3 / 10) ∧
      |deriv (deriv (critPhaseVal q)) a| ≤ 32 := by
  have ha_nhd : a ∈ Set.Ioo (9 / 20 : ℝ) (7 / 10) := by
    rw [mem_admissibleA_iff] at ha; exact ⟨by linarith, by linarith⟩
  obtain ⟨hsin_ge, _, _, _⟩ := critAngle_sin_and_enclosure ha hq
  obtain ⟨_, hdx_abs⟩ := critCos_critAngle_deriv_bounds ha hq
  have hd1 := deriv_critPhaseVal_eq_neg_two_sin_div ha hq
  have hD_bounds := poissonDenom_bounds_of_admissible ha (critAngle q a)
  have hD_pos : 0 < 1 + 2 * a * Real.cos (critAngle q a) + a ^ 2 := by linarith [hD_bounds.1]
  have hle_neg : deriv (critPhaseVal q) a ≤ -(3 / 10) := by
    rw [hd1, div_le_iff₀ hD_pos]; linarith [hD_bounds.2]
  refine ⟨by rw [abs_of_neg (by linarith)]; linarith, hle_neg, ?_⟩
  rw [(hasDerivAt_deriv_critPhaseVal_on_nhd ha_nhd hq).deriv]
  rw [mem_admissibleA_iff] at ha; rw [mem_admissibleQ_iff] at hq
  have hq_pos : 0 < q := by linarith
  have h1a2_pos : 0 < 1 - a ^ 2 := by nlinarith
  have h1a2_ge : 5 / 9 ≤ 1 - a ^ 2 := by nlinarith
  rw [abs_mul, abs_div, abs_pow, abs_of_pos h1a2_pos, ← mul_div_assoc,
    div_le_iff₀ (sq_pos_of_pos h1a2_pos)]
  have h2q_le : |-2 * q| ≤ 5 / 2 := by
    rw [abs_mul, show |(-2 : ℝ)| = 2 by norm_num, abs_of_pos hq_pos]; linarith
  let A_t := Real.cos (critAngle q a) *
    (-(((1 - 1 / q) / a ^ 2 - (1 + 1 / q)) / 2) / Real.sqrt (1 - critCos q a ^ 2)) * (1 - a ^ 2)
  have ht1 : |A_t| ≤ 5 / 2 := by
    dsimp only [A_t]; rw [abs_mul, abs_mul, abs_of_pos h1a2_pos]
    nlinarith [mul_le_mul (Real.abs_cos_le_one (critAngle q a)) hdx_abs (abs_nonneg _) zero_le_one]
  have ht2 : |2 * a * Real.sin (critAngle q a)| ≤ 4 / 3 := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * a)]
    nlinarith [Real.abs_sin_le_one (critAngle q a)]
  have hnum_le := (abs_add_le A_t (2 * a * Real.sin (critAngle q a))).trans
    (by linarith : _ ≤ (23 / 6 : ℝ))
  change |-2 * q| * |A_t + 2 * a * Real.sin (critAngle q a)| ≤ _
  nlinarith [pow_le_pow_left₀ (by norm_num) h1a2_ge 2,
    abs_nonneg (A_t + 2 * a * Real.sin (critAngle q a))]

/-- Strict decrease on $[1/2, 2/3]$ and uniform bounds on $|\varphi_q'(a)|$ and $|\varphi_q''(a)|$
across all admissible $(a, q) \in [1/2, 2/3] \times [4/5, 5/4]$. -/
theorem exists_admissible_critPhaseVal_deriv_bounds :
    ∃ C > (1 : ℝ), ∃ δ > (0 : ℝ),
      (∀ {q : ℝ}, q ∈ admissibleQ → StrictAntiOn (critPhaseVal q) admissibleA) ∧
      ∀ {a q : ℝ}, a ∈ admissibleA → q ∈ admissibleQ →
        deriv (critPhaseVal q) a < 0 ∧
        δ ≤ |deriv (critPhaseVal q) a| ∧ |deriv (deriv (critPhaseVal q)) a| ≤ C := by
  refine ⟨32, by norm_num, 3 / 10, by norm_num, fun {q} hq ↦ ?_, fun {a q} ha hq ↦ ?_⟩
  · refine strictAntiOn_of_deriv_neg (convex_Icc (1 / 2) (2 / 3))
      (fun a ha ↦ (hasDerivAt_critPhaseVal_on_nhd
        ⟨by linarith [ha.1], by linarith [ha.2]⟩ hq).continuousAt.continuousWithinAt)
      fun a ha ↦ ?_
    linarith [(critPhaseVal_deriv_enclosure (interior_subset ha) hq).2.1]
  · obtain ⟨h1, h2, h3⟩ := critPhaseVal_deriv_enclosure ha hq
    exact ⟨by linarith, h1, h3⟩

private lemma contDiffAt_critPhaseVal_on_nhd {q a : ℝ}
    (ha : a ∈ Set.Ioo (9 / 20 : ℝ) (7 / 10)) (hq : q ∈ admissibleQ) :
    ContDiffAt ℝ 2 (critPhaseVal q) a := by
  have hc2 : ContDiffOn ℝ 2 (critPhaseVal q) (Set.Ioo (9 / 20) (7 / 10)) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun b hb ↦ (hasDerivAt_critPhaseVal_on_nhd hb hq).differentiableAt
      |>.differentiableWithinAt, by simp, ?_⟩
    refine ContDiffOn.congr ?_ (fun b hb ↦ (hasDerivAt_critPhaseVal_on_nhd hb hq).deriv)
    intro b hb
    have hc_abs := critCos_abs_le_four_fifths_on_nhd hb hq
    have habs_b : |b| < 1 := abs_lt.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have hb_ne : b ≠ 0 := by linarith [hb.1]
    have hq_ne : q ≠ 0 := by rw [mem_admissibleQ_iff] at hq; linarith
    have hcc : ContDiffAt ℝ 1 (critCos q) b := by
      unfold critCos
      exact ((contDiffAt_const.sub (contDiffAt_id.pow 2)).div
        ((contDiffAt_const.mul contDiffAt_id).mul contDiffAt_const) (by positivity)).sub
        ((contDiffAt_const.add (contDiffAt_id.pow 2)).div
          (contDiffAt_const.mul contDiffAt_id) (by linarith [hb.1]))
    have hang : ContDiffAt ℝ 1 (critAngle q) b :=
      (Real.contDiffAt_arccos (by linarith [(abs_le.mp hc_abs).1])
        (by linarith [(abs_le.mp hc_abs).2])).comp b hcc
    exact ((contDiffAt_const.mul (Real.contDiff_sin.contDiffAt.comp b hang)).div
      ((contDiffAt_const.add ((contDiffAt_const.mul contDiffAt_id).mul
        (Real.contDiff_cos.contDiffAt.comp b hang))).add (contDiffAt_id.pow 2))
      (poissonDenom_pos_of_abs_lt_one habs_b (critAngle q b)).ne').contDiffWithinAt
  exact hc2.contDiffAt (isOpen_Ioo.mem_nhds ha)

/-- Van der Corput oscillatory cancellation for $\sin(2 n \varphi_q(a))$ and
$\exp(2 i n \varphi_q(a))$ on $[1/2, 2/3]$ across $q \in [4/5, 5/4]$ and $n \ge 1$. -/
theorem exists_integral_sin_two_mul_critPhaseVal_bound :
    ∃ C > (0 : ℝ), ∀ {q : ℝ} {n : ℕ}, q ∈ admissibleQ → 1 ≤ n →
      |∫ a in (1 / 2 : ℝ)..(2 / 3 : ℝ), Real.sin (2 * (n : ℝ) * critPhaseVal q a)| ≤
        ‖∫ a in (1 / 2 : ℝ)..(2 / 3 : ℝ),
          Complex.exp (Complex.I * ((2 * (n : ℝ) * critPhaseVal q a : ℝ) : ℂ))‖ ∧
      ‖∫ a in (1 / 2 : ℝ)..(2 / 3 : ℝ),
        Complex.exp (Complex.I * ((2 * (n : ℝ) * critPhaseVal q a : ℝ) : ℂ))‖ ≤ C / (n : ℝ) := by
  refine ⟨200, by norm_num, fun {q n} hq hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.one_le_iff_ne_zero.mp hn |>.bot_lt)
  let f : ℝ → ℝ := fun a ↦ 2 * critPhaseVal q a
  have hf_at : ∀ a ∈ Set.Icc (1 / 2 : ℝ) (2 / 3), ContDiffAt ℝ 2 f a := fun a ha ↦
    contDiffAt_const.mul
      (contDiffAt_critPhaseVal_on_nhd ⟨by linarith [ha.1], by linarith [ha.2]⟩ hq)
  have hf_smooth : ContDiffOn ℝ 2 f (Set.Icc (1 / 2) (2 / 3)) :=
    fun a ha ↦ (hf_at a ha).contDiffWithinAt
  have hexp_int : IntervalIntegrable (fun a : ℝ ↦ Complex.exp (Complex.I *
      ((2 * (n : ℝ) * critPhaseVal q a : ℝ) : ℂ))) volume (1 / 2) (2 / 3) := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le (by norm_num)]
    exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn
        ((hf_smooth.continuousOn.const_mul (n : ℝ)).congr fun a _ ↦ by dsimp only [f]; ring)))
  have him_comm := Complex.imCLM.intervalIntegral_comp_comm hexp_int
  simp only [Complex.imCLM_apply] at him_comm
  refine ⟨?_, ?_⟩
  · rw [show (∫ a in (1 / 2 : ℝ)..(2 / 3 : ℝ), Real.sin (2 * (n : ℝ) * critPhaseVal q a)) =
        (∫ a in (1 / 2 : ℝ)..(2 / 3 : ℝ),
          Complex.exp (Complex.I * ((2 * (n : ℝ) * critPhaseVal q a : ℝ) : ℂ))).im by
      rw [← him_comm]
      exact intervalIntegral.integral_congr fun a _ ↦ ((re_im_exp_I_mul_ofReal _).2).symm]
    exact Complex.abs_im_le_norm _
  have hud : UniqueDiffOn ℝ (Set.Icc (1 / 2 : ℝ) (2 / 3)) := uniqueDiffOn_Icc (by norm_num)
  have hvdc := norm_integral_exp_I_natCast_mul_le_of_abs_derivWithin_ge
    (A := 1 / 2) (B := 2 / 3) (f := f) (δ := 3 / 5) (C := 64) (n := n)
    (by norm_num) hf_smooth hn (by norm_num)
    (fun a ha ↦ by
      have heq1 : derivWithin f (Set.Icc (1 / 2) (2 / 3)) a = deriv f a := by
        simpa only [iteratedDerivWithin_one, iteratedDeriv_one] using
          iteratedDerivWithin_eq_iteratedDeriv (n := 1) hud ((hf_at a ha).of_le (by norm_num)) ha
      have ha_nhd : a ∈ Set.Ioo (9 / 20 : ℝ) (7 / 10) := ⟨by linarith [ha.1], by linarith [ha.2]⟩
      rw [heq1, ((hasDerivAt_critPhaseVal_on_nhd ha_nhd hq).const_mul 2).deriv,
        ← deriv_critPhaseVal_eq_neg_two_sin_div ha hq, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      linarith [(critPhaseVal_deriv_enclosure ha hq).1])
    (fun a ha ↦ by
      have ha_nhd : a ∈ Set.Ioo (9 / 20 : ℝ) (7 / 10) := ⟨by linarith [ha.1], by linarith [ha.2]⟩
      have hf1_eq : deriv f =ᶠ[𝓝 a] fun b ↦ 2 * deriv (critPhaseVal q) b := by
        filter_upwards [isOpen_Ioo.mem_nhds ha_nhd] with b hb
        rw [((hasDerivAt_critPhaseVal_on_nhd hb hq).const_mul 2).deriv,
          (hasDerivAt_critPhaseVal_on_nhd hb hq).deriv]
      rw [iteratedDerivWithin_eq_iteratedDeriv hud (hf_at a ha) ha, iteratedDeriv_succ,
        iteratedDeriv_one, hf1_eq.deriv_eq,
        deriv_const_mul 2 (hasDerivAt_deriv_critPhaseVal_on_nhd ha_nhd hq).differentiableAt,
        abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      linarith [(critPhaseVal_deriv_enclosure ha hq).2.2])
  rw [intervalIntegral.integral_congr fun a _ ↦
    (show Complex.exp (Complex.I * ((2 * (n : ℝ) * critPhaseVal q a : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((n : ℝ) * f a : ℂ)) by dsimp only [f]; congr 1; push_cast; ring)]
  have heq_r : 2 / ((n : ℝ) * (3 / 5)) + 64 * (2 / 3 - 1 / 2) / ((n : ℝ) * (3 / 5) ^ 2) =
      (890 / 27) / (n : ℝ) := by field_simp [hn_pos.ne']; ring
  linarith [div_le_div_of_nonneg_right (by norm_num : (890 / 27 : ℝ) ≤ 200) hn_pos.le]

/-- Uniform mean-square cosine estimate on $[1/2, 2/3]$ across $q \in [4/5, 5/4]$ and $n \ge 1$. -/
theorem exists_integral_cos_sq_critPhaseVal_bound :
    ∃ C > (0 : ℝ), ∀ {q : ℝ} {n : ℕ}, q ∈ admissibleQ → 1 ≤ n →
      |(∫ a in (1 / 2 : ℝ)..(2 / 3 : ℝ),
          Real.cos ((n : ℝ) * critPhaseVal q a + Real.pi / 4) ^ 2) - 1 / 12| ≤ C / (n : ℝ) := by
  obtain ⟨C, hC, hsin⟩ := exists_integral_sin_two_mul_critPhaseVal_bound
  refine ⟨C / 2, by positivity, fun {q n} hq hn ↦ ?_⟩
  have hcos_sq : ∀ a : ℝ, Real.cos ((n : ℝ) * critPhaseVal q a + Real.pi / 4) ^ 2 =
      1 / 2 - (1 / 2) * Real.sin (2 * (n : ℝ) * critPhaseVal q a) := fun a ↦ by
    have hc := Real.cos_two_mul ((n : ℝ) * critPhaseVal q a + Real.pi / 4)
    rw [show 2 * ((n : ℝ) * critPhaseVal q a + Real.pi / 4) =
      2 * (n : ℝ) * critPhaseVal q a + Real.pi / 2 by ring, Real.cos_add_pi_div_two] at hc; linarith
  have hint_sin : IntervalIntegrable (fun a ↦ Real.sin (2 * (n : ℝ) * critPhaseVal q a))
      volume (1 / 2) (2 / 3) := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le (by norm_num)]
    exact Real.continuous_sin.comp_continuousOn (continuousOn_const.mul (fun a ha ↦
      (hasDerivAt_critPhaseVal_on_nhd ⟨by linarith [ha.1], by linarith [ha.2]⟩ hq)
        |>.continuousAt.continuousWithinAt))
  have hsplit : (∫ a in (1 / 2 : ℝ)..(2 / 3 : ℝ),
        Real.cos ((n : ℝ) * critPhaseVal q a + Real.pi / 4) ^ 2) - 1 / 12 =
      -(1 / 2) * ∫ a in (1 / 2 : ℝ)..(2 / 3 : ℝ), Real.sin (2 * (n : ℝ) * critPhaseVal q a) := by
    simp_rw [hcos_sq]
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hint_sin.const_mul (1 / 2)),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]; ring
  obtain ⟨h1, h2⟩ := hsin hq hn
  rw [hsplit, abs_mul, show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num]
  linarith [mul_le_mul_of_nonneg_left (h1.trans h2) (by norm_num : (0 : ℝ) ≤ 1 / 2),
    show (1 / 2 : ℝ) * (C / (n : ℝ)) = C / 2 / (n : ℝ) by ring]

/-! ### Uniform lower bound on the mean square of `discAutPowCoeff` -/

private lemma intervalIntegrable_norm_sq_discAutPowCoeff (n m : ℕ) :
    IntervalIntegrable (fun a ↦ ‖discAutPowCoeff a n m‖ ^ 2) volume (1 / 2) (2 / 3) := by
  refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le (by norm_num)]
  refine ContinuousOn.congr ?_
    (fun a ha ↦ norm_sq_discAutPowCoeff_eq (admissibleA_subset_Ioo ha) n m)
  have hcont_int : ContinuousOn (fun a : ℝ ↦ ∫ x in (0 : ℝ)..Real.pi,
      Complex.exp (Complex.I * (((n : ℝ) * poissonPhase a x - (m : ℝ) * x : ℝ) : ℂ)))
      (Set.Icc (1 / 2) (2 / 3)) := fun a₀ ha₀ ↦ by
    have hnhd : Set.Ioo (2 / 5 : ℝ) (4 / 5) ∈ 𝓝 a₀ :=
      isOpen_Ioo.mem_nhds ⟨by linarith [ha₀.1], by linarith [ha₀.2]⟩
    refine (intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ (1 : ℝ))
      ?_ ?_ intervalIntegrable_const ?_).continuousWithinAt
    · filter_upwards [hnhd] with a ha
      have habs : |a| < 1 := abs_lt.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩
      exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_const.mul (contDiff_poissonPhase habs 0).continuous).sub
          (continuous_const.mul continuous_id))))).aestronglyMeasurable
    · filter_upwards [hnhd] with a _
      exact Eventually.of_forall fun x _ ↦ by rw [Complex.norm_exp_I_mul_ofReal]
    · exact Eventually.of_forall fun x _ ↦ (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp continuous_id))).continuousAt.comp
        ((continuousAt_const.mul (hasDerivAt_poissonPhase_left ⟨by linarith [ha₀.1],
          by linarith [ha₀.2]⟩ x).continuousAt).sub continuousAt_const)
  exact (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hcont_int)).pow 2

/-- Uniform mean-square lower bound $\int_{1/2}^{2/3} |\widehat{T_a^n}(m)|^2 \, da \ge \delta / n$
with $\delta \in (0, 1 / 2)$ for all $n \ge n_0$ and $\frac{4}{5} n \le m \le \frac{5}{4} n$. -/
theorem exists_mean_sq_discAutPowCoeff_lower_bound :
    ∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ n₀ : ℕ,
      ∀ {n m : ℕ}, n₀ ≤ n → (4 / 5 : ℝ) * (n : ℝ) ≤ (m : ℝ) → (m : ℝ) ≤ (5 / 4 : ℝ) * (n : ℝ) →
        δ / (n : ℝ) ≤ ∫ a in (1 / 2 : ℝ)..(2 / 3 : ℝ), ‖discAutPowCoeff a n m‖ ^ 2 := by
  obtain ⟨C_sp, hC_sp, hsp⟩ := exists_uniform_stationaryPhase_discAutIntegral
  obtain ⟨C_osc, hC_osc, hosc⟩ := exists_integral_cos_sq_critPhaseVal_bound
  let K : ℝ := max (2000 * C_osc) (2000 * C_sp ^ 2 + 1)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (K ^ (5 : ℕ))
  refine ⟨1 / 960, ⟨by norm_num, by norm_num⟩, N₁ + 1, fun {n m} hn hmn_lo hmn_hi ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let q : ℝ := (m : ℝ) / (n : ℝ)
  have hq : q ∈ admissibleQ := ⟨(le_div_iff₀ hn_pos).mpr hmn_lo, (div_le_iff₀ hn_pos).mpr hmn_hi⟩
  have hpt : ∀ a ∈ Set.Icc (1 / 2 : ℝ) (2 / 3),
      (1 / (40 * (n : ℝ))) * Real.cos ((n : ℝ) * critPhaseVal q a + Real.pi / 4) ^ 2 -
          C_sp ^ 2 * (n : ℝ) ^ (-(6 / 5 : ℝ)) ≤ ‖discAutPowCoeff a n m‖ ^ 2 := fun a ha ↦ by
    have ha_adm : a ∈ admissibleA := ha
    rw [norm_sq_discAutPowCoeff_eq (admissibleA_subset_Ioo ha_adm) n m]
    obtain ⟨_, _, hdP_lo, hdP_hi⟩ := critAngle_sin_and_enclosure ha_adm hq
    have hdP_pos : 0 < deriv (poissonNegKernel a) (critAngle q a) := by linarith
    let J_val : ℂ := ∫ x in (0 : ℝ)..Real.pi,
      Complex.exp (Complex.I * (((n : ℝ) * poissonPhase a x - (m : ℝ) * x : ℝ) : ℂ))
    let r : ℝ := Real.sqrt (2 * Real.pi) * (n : ℝ) ^ (-(1 / 2 : ℝ)) /
      Real.sqrt (deriv (poissonNegKernel a) (critAngle q a))
    let θ : ℝ := (n : ℝ) * critPhaseVal q a + Real.pi / 4
    let S_val : ℂ := (Real.sqrt (2 * Real.pi) : ℂ) * (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      Complex.exp (Complex.I *
        (((n : ℝ) * reducedPhase a q (critAngle q a) + Real.pi / 4 : ℝ) : ℂ)) /
      (Real.sqrt (|deriv (poissonNegKernel a) (critAngle q a)|) : ℂ)
    have herr_re : |(Real.pi)⁻¹ * J_val.re - (Real.pi)⁻¹ * S_val.re| ≤
        C_sp * (n : ℝ) ^ (-(3 / 5 : ℝ)) := by
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
      have hre_le : |J_val.re - S_val.re| ≤ C_sp * (n : ℝ) ^ (-(3 / 5 : ℝ)) := by
        simpa [Complex.sub_re] using
          (Complex.abs_re_le_norm (J_val - S_val)).trans (hsp ha_adm hn1 hq)
      exact (mul_le_of_le_one_left (abs_nonneg _)
        (inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three]))).trans hre_le
    have hS_re : (Real.pi)⁻¹ * S_val.re = (Real.pi)⁻¹ * (r * Real.cos θ) := by
      have hS_eq : S_val = (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
        dsimp only [S_val, r, θ]; rw [abs_of_pos hdP_pos, critPhaseVal_def]; push_cast; ring
      rw [hS_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        (re_im_exp_I_mul_ofReal θ).1]
    let u_val : ℝ := (Real.pi)⁻¹ * S_val.re
    let v_val : ℝ := (Real.pi)⁻¹ * J_val.re
    have herr_sq : (v_val - u_val) ^ 2 ≤ C_sp ^ 2 * (n : ℝ) ^ (-(6 / 5 : ℝ)) := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) herr_re 2
      rwa [sq_abs, mul_pow, ← Real.rpow_mul_natCast hn_pos.le,
        show (-(3 / 5 : ℝ)) * (2 : ℕ) = -(6 / 5 : ℝ) by norm_num] at hsq
    have hhalf_hu : (1 / (40 * (n : ℝ))) * Real.cos θ ^ 2 ≤ (1 / 2) * u_val ^ 2 := by
      dsimp only [u_val]; rw [hS_re]
      have hcoef : ((Real.pi)⁻¹ * r) ^ 2 =
          2 / (Real.pi * (n : ℝ) * deriv (poissonNegKernel a) (critAngle q a)) := by
        dsimp only [r]
        have h2 : ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (n : ℝ)⁻¹ := by
          rw [← Real.rpow_mul_natCast hn_pos.le,
            show (-(1 / 2 : ℝ)) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
        rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by positivity), h2, Real.sq_sqrt hdP_pos.le]
        field_simp [Real.pi_ne_zero, hn_pos.ne', hdP_pos.ne']
      rw [show (1 / 2 : ℝ) * ((Real.pi)⁻¹ * (r * Real.cos θ)) ^ 2 =
        ((1 / 2) * ((Real.pi)⁻¹ * r) ^ 2) * Real.cos θ ^ 2 by ring, hcoef]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hden_le : Real.pi * (n : ℝ) * deriv (poissonNegKernel a) (critAngle q a) ≤
          40 * (n : ℝ) := by
        nlinarith [mul_le_mul Real.pi_lt_four.le hdP_hi hdP_pos.le (by norm_num)]
      exact (by ring : 1 / (40 * (n : ℝ)) = (1 / 2) * (2 / (40 * (n : ℝ)))).trans_le
        (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left zero_le_two (by positivity) hden_le) (by norm_num))
    change (1 / (40 * (n : ℝ))) * Real.cos θ ^ 2 - _ ≤ v_val ^ 2
    nlinarith [sq_nonneg (2 * v_val - u_val)]
  have hcp_cont : ContinuousOn (critPhaseVal q) (Set.Icc (1 / 2) (2 / 3)) := fun a ha ↦
    (contDiffAt_critPhaseVal_on_nhd ⟨by linarith [ha.1], by linarith [ha.2]⟩ hq)
      |>.continuousAt.continuousWithinAt
  have hint_cos_sq : IntervalIntegrable
      (fun a ↦ Real.cos ((n : ℝ) * critPhaseVal q a + Real.pi / 4) ^ 2) volume (1 / 2) (2 / 3) := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le (by norm_num)]
    exact (Real.continuous_cos.comp_continuousOn
      ((continuousOn_const.mul hcp_cont).add continuousOn_const)).pow 2
  have hint_lhs : IntervalIntegrable
      (fun a ↦ (1 / (40 * (n : ℝ))) * Real.cos ((n : ℝ) * critPhaseVal q a + Real.pi / 4) ^ 2 -
        C_sp ^ 2 * (n : ℝ) ^ (-(6 / 5 : ℝ))) volume (1 / 2) (2 / 3) :=
    (hint_cos_sq.const_mul (1 / (40 * (n : ℝ)))).sub intervalIntegrable_const
  have hint_mono := intervalIntegral.integral_mono_on (by norm_num : (1 / 2 : ℝ) ≤ 2 / 3)
    hint_lhs (intervalIntegrable_norm_sq_discAutPowCoeff n m) hpt
  rw [intervalIntegral.integral_sub (hint_cos_sq.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hint_mono
  simp only [smul_eq_mul] at hint_mono
  have hcos_lb : 1 / 12 - C_osc / (n : ℝ) ≤ ∫ a in (1 / 2 : ℝ)..(2 / 3 : ℝ),
      Real.cos ((n : ℝ) * critPhaseVal q a + Real.pi / 4) ^ 2 := by
    linarith [(abs_le.mp (hosc hq hn1)).1]
  have hn_gt_K5 : K ^ (5 : ℕ) < (n : ℝ) := hN₁.trans_le (by exact_mod_cast (by omega : N₁ ≤ n))
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hK_ge1 : 1 ≤ K := le_trans (by linarith [sq_nonneg C_sp]) (le_max_right _ _)
  have hn_fifth : K ≤ (n : ℝ) ^ (1 / 5 : ℝ) := by
    have hr := Real.rpow_le_rpow (by positivity) hn_gt_K5.le (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rwa [← Real.rpow_natCast K 5, ← Real.rpow_mul hK_pos.le,
      show (5 : ℕ) * (1 / 5 : ℝ) = 1 by norm_num, Real.rpow_one] at hr
  have hn_ge_K : K ≤ (n : ℝ) := (le_self_pow₀ hK_ge1 (by norm_num : 5 ≠ 0)).trans hn_gt_K5.le
  have herr1 : (1 / (40 * (n : ℝ))) * (C_osc / (n : ℝ)) ≤ (1 / 1920) / (n : ℝ) := by
    have h1 : C_osc / (40 * (n : ℝ)) ≤ 1 / 1920 := (div_le_div_iff₀ (by positivity)
      (by norm_num)).mpr (by linarith [le_trans (le_max_left (2000 * C_osc) _) hn_ge_K])
    exact (by ring : (1 / (40 * (n : ℝ))) * (C_osc / (n : ℝ)) =
      (C_osc / (40 * (n : ℝ))) / (n : ℝ)).trans_le (div_le_div_of_nonneg_right h1 hn_pos.le)
  have herr2 : (2 / 3 - 1 / 2) * (C_sp ^ 2 * (n : ℝ) ^ (-(6 / 5 : ℝ))) ≤
      (1 / 1920) / (n : ℝ) := by
    have hrpow_split : (n : ℝ) ^ (-(6 / 5 : ℝ)) = (n : ℝ) ^ (-(1 / 5 : ℝ)) / (n : ℝ) := by
      have hadd := Real.rpow_add hn_pos (-(1 / 5 : ℝ)) (-1)
      rw [Real.rpow_neg_one, ← div_eq_mul_inv] at hadd; norm_num at hadd; exact hadd
    have hinv_fifth : (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ K⁻¹ := by
      rw [Real.rpow_neg hn_pos.le]; exact inv_anti₀ hK_pos (by simpa only [one_div] using hn_fifth)
    have hC_sp_K : 2000 * C_sp ^ 2 ≤ K := by
      dsimp only [K]; linarith [le_max_right (2000 * C_osc) (2000 * C_sp ^ 2 + 1)]
    have hprod_le : (1 / 6) * C_sp ^ 2 * (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ 1 / 1920 :=
      (mul_le_mul_of_nonneg_left hinv_fifth (by positivity)).trans
        (by rw [← div_eq_mul_inv, div_le_div_iff₀ hK_pos (by norm_num)]; linarith)
    rw [hrpow_split]
    exact (by ring : (2 / 3 - 1 / 2) * (C_sp ^ 2 * ((n : ℝ) ^ (-(1 / 5 : ℝ)) / (n : ℝ))) =
      ((1 / 6) * C_sp ^ 2 * (n : ℝ) ^ (-(1 / 5 : ℝ))) / (n : ℝ)).trans_le
      (div_le_div_of_nonneg_right hprod_le hn_pos.le)
  have hmain_lb : (1 / 480) / (n : ℝ) - (1 / 1920) / (n : ℝ) ≤ (1 / (40 * (n : ℝ))) *
      ∫ a in (1 / 2 : ℝ)..(2 / 3 : ℝ),
        Real.cos ((n : ℝ) * critPhaseVal q a + Real.pi / 4) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hcos_lb (by positivity : (0 : ℝ) ≤ 1 / (40 * (n : ℝ)))
    linarith [show (1 / (40 * (n : ℝ))) * (1 / 12 - C_osc / (n : ℝ)) =
      (1 / 480) / (n : ℝ) - (1 / (40 * (n : ℝ))) * (C_osc / (n : ℝ)) by ring]
  linarith [show (1 / 960 : ℝ) / (n : ℝ) =
    (1 / 480) / (n : ℝ) - (1 / 1920) / (n : ℝ) - (1 / 1920) / (n : ℝ) by ring]

/-- Existential ratio-window formulation: there exist $\alpha > 1$, $\delta \in (0, 1 / 2)$, and
$n_0 \in \mathbb{N}$ such that $\int_{1/2}^{2/3} |\widehat{T_a^n}(m)|^2 \, da \ge \delta / n$ for
all $n \ge n_0$ and $\alpha^{-1} n \le m \le \alpha n$. -/
theorem exists_ratio_window_mean_sq_discAutPowCoeff_lower_bound :
    ∃ α > (1 : ℝ), ∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ n₀ : ℕ,
      ∀ {n m : ℕ}, n₀ ≤ n → α⁻¹ * (n : ℝ) ≤ (m : ℝ) → (m : ℝ) ≤ α * (n : ℝ) →
        δ / (n : ℝ) ≤ ∫ a in (1 / 2 : ℝ)..(2 / 3 : ℝ), ‖discAutPowCoeff a n m‖ ^ 2 := by
  obtain ⟨δ, hδ, n₀, hbound⟩ := exists_mean_sq_discAutPowCoeff_lower_bound
  refine ⟨5 / 4, by norm_num, δ, hδ, n₀, fun {n m} hn hlo hhi ↦ hbound hn ?_ hhi⟩; linarith

/-- Admissible-ratio formulation: there exist $\delta \in (0, 1 / 2)$ and $n_0 \in \mathbb{N}$ such
that $\int_{1/2}^{2/3} |\widehat{T_a^n}(m)|^2 \, da \ge \delta / n$ for all $n \ge n_0$ and
$(m : \mathbb{R}) / (n : \mathbb{R}) \in [4/5, 5/4]$. -/
theorem exists_mean_sq_discAutPowCoeff_lower_bound_of_ratio :
    ∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ n₀ : ℕ,
      ∀ {n m : ℕ}, n₀ ≤ n → (m : ℝ) / (n : ℝ) ∈ admissibleQ →
        δ / (n : ℝ) ≤ ∫ a in (1 / 2 : ℝ)..(2 / 3 : ℝ), ‖discAutPowCoeff a n m‖ ^ 2 := by
  obtain ⟨δ, hδ, n₀, hbound⟩ := exists_mean_sq_discAutPowCoeff_lower_bound
  refine ⟨δ, hδ, max n₀ 1, fun {n m} hn hq ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [mem_admissibleQ_iff] at hq
  exact hbound (le_of_max_le_left hn) ((le_div_iff₀ hn_pos).mp hq.1) ((div_le_iff₀ hn_pos).mp hq.2)

/-! ### Explicit non-vacuity and base-case witnesses -/

/-- Base-case witness: the `0`-th Taylor coefficient of $T_a^1$ is $\widehat{T_a}(0) = a$. -/
theorem discAutPowCoeff_one_zero (a : ℝ) : discAutPowCoeff a 1 0 = (a : ℂ) := by simp

/-- Base-case witness: the `1`-st Taylor coefficient of $T_a^1$ is $\widehat{T_a}(1) = 1 - a^2$. -/
@[simp, grind =] theorem discAutPowCoeff_one_one (a : ℝ) :
    discAutPowCoeff a 1 1 = 1 - (a : ℂ) ^ 2 := by
  rw [discAutPowCoeff_def, taylorCoeffAtZero_one]
  have hd : HasDerivAt (fun z : ℂ ↦ (((a : ℂ) + z) / (1 + (a : ℂ) * z)) ^ 1)
      (1 - (a : ℂ) ^ 2) 0 := by
    simp only [pow_one]
    have h1 : HasDerivAt (fun z : ℂ ↦ (a : ℂ) + z) 1 0 := (hasDerivAt_id (0 : ℂ)).const_add (a : ℂ)
    have h2 : HasDerivAt (fun z : ℂ ↦ 1 + (a : ℂ) * z) (a : ℂ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (a : ℂ)).const_add 1
    exact (h1.div h2 (by simp)).congr_deriv (by ring)
  exact hd.deriv

/-- Concrete critical-angle witness at $(q, a) = (1, 1/2)$:
$h_1(1/2) = -1/2$, $x_1(1/2) = 2\pi / 3$, and $P_{-1/2}(2\pi / 3) = 1$. -/
theorem critAngle_one_half_witness :
    (1 / 2 : ℝ) ∈ admissibleA ∧ (1 : ℝ) ∈ admissibleQ ∧
      critCos 1 (1 / 2) = -(1 / 2) ∧ critAngle 1 (1 / 2) = 2 * Real.pi / 3 ∧
      poissonNegKernel (1 / 2) (critAngle 1 (1 / 2)) = 1 := by
  have hc : critCos 1 (1 / 2) = -(1 / 2) := by rw [critCos_def]; norm_num
  have hang : critAngle 1 (1 / 2) = 2 * Real.pi / 3 := by
    rw [critAngle_def, hc, ← (show Real.cos (2 * Real.pi / 3) = -(1 / 2) by
      rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]),
      Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  exact ⟨half_mem_admissibleA, one_mem_admissibleQ, hc, hang,
    poissonNegKernel_critAngle half_mem_admissibleA one_mem_admissibleQ⟩

/-- Diagonal ($m = n$) non-vacuity witness: there exist $\delta \in (0, 1 / 2)$ and $n_0$ such that
$\int_{1/2}^{2/3} |\widehat{T_a^n}(n)|^2 \, da \ge \delta / n$ for all $n \ge n_0$. -/
theorem exists_diagonal_mean_sq_discAutPowCoeff_lower_bound :
    ∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ n₀ : ℕ,
      ∀ n ≥ n₀, δ / (n : ℝ) ≤ ∫ a in (1 / 2 : ℝ)..(2 / 3 : ℝ), ‖discAutPowCoeff a n n‖ ^ 2 := by
  obtain ⟨δ, hδ, n₀, hbound⟩ := exists_mean_sq_discAutPowCoeff_lower_bound
  exact ⟨δ, hδ, n₀, fun n hn ↦ hbound hn (by linarith [Nat.cast_nonneg (α := ℝ) n])
    (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩

end Papers.arxiv_2312_03482
