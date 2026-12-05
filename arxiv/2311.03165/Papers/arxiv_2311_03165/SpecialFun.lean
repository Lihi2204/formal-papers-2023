module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, Adriana C. Briozzo,
   Stanislav N. Kharin, Targyn A. Nauryz, "Mathematical model of thermal phenomena of closure
   electrical contact with Joule heat source and nonlinear thermal coefficients",
   arXiv:2311.03165, https://arxiv.org/abs/2311.03165, DOI:
   https://doi.org/10.1016/j.ijnonlinmec.2023.104568. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ErfcAsymptotics
public import PaperLib.Probability.GaussianTail.SzarekWerner

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Special Functions and Integral Estimates for Spherical Joule-Heated Stefan Problems

This module develops the scaled complementary error-function ratio $\mathcal{G}(x)$, the
auxiliary integral primitive $h(\eta, N, L, z)$, explicit rational/logarithmic/Gaussian integral
evaluations and tail bounds, threshold-crossing uniqueness, and parametric continuity of
contraction fixed points and integrals for spherical two-phase Stefan problems with Joule heating.

## Main declarations

- `StefanJoule.gaussianRatio`, `StefanJoule.gaussianRatio_def`, `StefanJoule.gaussianRatio_zero`,
  `StefanJoule.gaussianRatio_eq_mul_millsRatio`, `StefanJoule.gaussianRatio_pos`,
  `StefanJoule.gaussianRatio_nonneg`, `StefanJoule.gaussianRatio_lt_one`,
  `StefanJoule.one_sub_gaussianRatio_pos`, `StefanJoule.strictMono_gaussianRatio`,
  `StefanJoule.monotone_gaussianRatio`, `StefanJoule.continuous_gaussianRatio`,
  `StefanJoule.differentiable_gaussianRatio`, `StefanJoule.tendsto_gaussianRatio_atTop`,
  `StefanJoule.gaussianRatio_le_sqrt_pi_mul`, `StefanJoule.gaussianRatio_le_two_mul`,
  `StefanJoule.two_mul_sq_div_two_mul_sq_add_one_lt_gaussianRatio`: the Gaussian ratio
  $\mathcal{G}(x) = \sqrt{\pi}\,x\,e^{x^2}\,(1 - \mathrm{erf}(x))$, its Mills-ratio bridge,
  monotonicity, regularity, asymptotic limit, and rational/linear bounds.
- `StefanJoule.auxH`, `StefanJoule.auxH_def`, `StefanJoule.auxH_self`,
  `StefanJoule.hasDerivAt_auxH`, `StefanJoule.integral_exp_neg_sq_div_sq`,
  `StefanJoule.mul_auxH_le_sub_inv`, `StefanJoule.auxH_nonneg`, `StefanJoule.monotoneOn_auxH`,
  `StefanJoule.tendsto_auxH_atTop`, `StefanJoule.integrableOn_exp_neg_sq_div_sq_Ioi`,
  `StefanJoule.integral_Ioi_exp_neg_sq_div_sq`,
  `StefanJoule.integrableOn_exp_neg_sq_sub_Ioi`, `StefanJoule.integral_Ioi_exp_neg_sq_sub`:
  the auxiliary primitive $h(\eta, N, L, z)$, its derivative, finite and improper Gaussian-weighted
  integral evaluations, monotonicity, and exponential upper bounds.
- `StefanJoule.integral_inv_sq`, `StefanJoule.integrableOn_inv_sq_Ioi`,
  `StefanJoule.integral_Ioi_inv_sq`, `StefanJoule.integral_one_sub_sq_div_sq`,
  `StefanJoule.integral_double_inv_sq_mul`,
  `StefanJoule.integral_inv_sq_mul_integral_one_sub_sq_div_sq`,
  `StefanJoule.integral_double_inv_sq`, `StefanJoule.integrableOn_inv_sq_mul_sub_inv`,
  `StefanJoule.integral_Ioi_inv_sq_mul_sub_inv`, `StefanJoule.integral_exp_neg_mul_sq_le`,
  `StefanJoule.abs_exp_neg_sub_exp_neg_le`, `StefanJoule.mul_exp_neg_le`,
  `StefanJoule.existsUnique_eq_one_of_strictMonoOn_tendsto`,
  `StefanJoule.continuousOn_fixedPt_of_param`, `StefanJoule.continuousOn_intervalIntegral_param`,
  `StefanJoule.continuousOn_integral_Ioi_param`: explicit iterated rational/logarithmic integrals,
  exponential Lipschitz/decay bounds, unique threshold-crossing existence, and parametric
  continuity lemmas.

## Source correspondence

`BoBrKhaNa-Arxiv-6-11-2023-JouleSource.tex`:
- `\eqref{h}` and `\label{lem1}`: `StefanJoule.auxH`, `StefanJoule.integral_exp_neg_sq_div_sq`,
  `StefanJoule.mul_auxH_le_sub_inv`, `StefanJoule.integral_Ioi_exp_neg_sq_div_sq`.
- `\label{lem2}`: `StefanJoule.abs_exp_neg_sub_exp_neg_le`,
  `StefanJoule.integral_one_sub_sq_div_sq`, `StefanJoule.integral_Ioi_exp_neg_sq_sub`.
- `\label{lem3}`: `StefanJoule.integral_inv_sq`, `StefanJoule.integral_double_inv_sq_mul`,
  `StefanJoule.integral_inv_sq_mul_integral_one_sub_sq_div_sq`,
  `StefanJoule.integral_double_inv_sq`, `StefanJoule.integral_exp_neg_mul_sq_le`,
  `StefanJoule.mul_exp_neg_le`.
- `\label{th1}`, `\label{th2}`, `\eqref{epsilon2}`: `StefanJoule.gaussianRatio` and its
  monotonicity/range/asymptotic API, `StefanJoule.existsUnique_eq_one_of_strictMonoOn_tendsto`,
  `StefanJoule.integral_Ioi_inv_sq_mul_sub_inv`.
- `\label{existencia-xi}`: `StefanJoule.continuousOn_fixedPt_of_param`,
  `StefanJoule.continuousOn_intervalIntegral_param`, `StefanJoule.continuousOn_integral_Ioi_param`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2311_03165
namespace StefanJoule

/-! ### The scaled complementary error-function ratio `gaussianRatio` -/

/-- The Gaussian ratio $\mathcal{G}(x) = \sqrt{\pi}\,x\,\exp(x^2)\,(1 - \mathrm{erf}(x))$. -/
def gaussianRatio (x : ℝ) : ℝ :=
  √Real.pi * x * Real.exp (x ^ 2) * (1 - TauCeti.Real.erf x)

/-- Defining formula for `StefanJoule.gaussianRatio`. -/
theorem gaussianRatio_def (x : ℝ) :
    gaussianRatio x = √Real.pi * x * Real.exp (x ^ 2) * (1 - TauCeti.Real.erf x) := by
  rfl

/-- At the origin, `StefanJoule.gaussianRatio` evaluates to `0`. -/
@[simp, grind =]
theorem gaussianRatio_zero : gaussianRatio 0 = 0 := by
  simp [gaussianRatio_def]

/-- Bridge between `StefanJoule.gaussianRatio` and Mills' ratio:
$\mathcal{G}(x) = (\sqrt{2}\,x)\,R(\sqrt{2}\,x)$ for all $x \in \mathbb{R}$. -/
theorem gaussianRatio_eq_mul_millsRatio (x : ℝ) :
    gaussianRatio x = (√2 * x) * ProbabilityTheory.millsRatio (√2 * x) := by
  have hφ : ProbabilityTheory.gaussianPDFReal 0 1 (√2 * x) ≠ 0 :=
    (ProbabilityTheory.gaussianPDFReal_pos 0 1 (√2 * x) one_ne_zero).ne'
  have hs2 : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hspi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hexp : Real.exp (x ^ 2) * Real.exp (-((√2 * x) ^ 2 / 2)) = 1 := by
    rw [← Real.exp_add, show (√2 * x) ^ 2 = 2 * x ^ 2 by
      rw [mul_pow, Real.sq_sqrt zero_le_two],
      show x ^ 2 + -(2 * x ^ 2 / 2) = 0 by ring, Real.exp_zero]
  rw [ProbabilityTheory.millsRatio_def, ← mul_div_assoc, eq_div_iff hφ, gaussianRatio_def,
    ← TauCeti.Real.erfc_div_two_eq_gaussianQ, TauCeti.Real.erfc_def,
    TauCeti.Probability.gaussianPDFReal_zero_one, Real.sqrt_mul zero_le_two]
  have hinv : (√2 * √Real.pi)⁻¹ * (√2 * √Real.pi) = 1 :=
    inv_mul_cancel₀ (mul_ne_zero hs2 hspi)
  calc
    √Real.pi * x * Real.exp (x ^ 2) * (1 - TauCeti.Real.erf x) *
        ((√2 * √Real.pi)⁻¹ * Real.exp (-((√2 * x) ^ 2 / 2)))
      = x * (1 - TauCeti.Real.erf x) * √Real.pi *
          ((√2 * √Real.pi)⁻¹ * (Real.exp (x ^ 2) * Real.exp (-((√2 * x) ^ 2 / 2)))) := by ring
    _ = x * (1 - TauCeti.Real.erf x) * √Real.pi * (√2 * √Real.pi)⁻¹ := by
          rw [hexp, mul_one]
    _ = √2 * x * ((1 - TauCeti.Real.erf x) / 2) *
          ((√2 * √Real.pi)⁻¹ * (√2 * √Real.pi)) := by
          have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
          calc
            x * (1 - TauCeti.Real.erf x) * √Real.pi * (√2 * √Real.pi)⁻¹
              = x * (1 - TauCeti.Real.erf x) * ((√2 * √2) / 2) *
                  √Real.pi * (√2 * √Real.pi)⁻¹ := by
                  rw [hsq2, div_self two_ne_zero, mul_one]
            _ = √2 * x * ((1 - TauCeti.Real.erf x) / 2) *
                  ((√2 * √Real.pi)⁻¹ * (√2 * √Real.pi)) := by ring
    _ = √2 * x * ((1 - TauCeti.Real.erf x) / 2) := by rw [hinv, mul_one]

/-- `StefanJoule.gaussianRatio` is strictly positive on $(0, \infty)$. -/
theorem gaussianRatio_pos {x : ℝ} (hx : 0 < x) : 0 < gaussianRatio x := by
  rw [gaussianRatio_eq_mul_millsRatio]
  exact mul_pos (mul_pos (Real.sqrt_pos.mpr two_pos) hx) (ProbabilityTheory.millsRatio_pos _)

/-- `StefanJoule.gaussianRatio` is nonnegative on $[0, \infty)$. -/
theorem gaussianRatio_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ gaussianRatio x := by
  rw [gaussianRatio_eq_mul_millsRatio]
  exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hx) (ProbabilityTheory.millsRatio_nonneg _)

/-- `StefanJoule.gaussianRatio` is strictly less than $1$ everywhere on $\mathbb{R}$. -/
theorem gaussianRatio_lt_one (x : ℝ) : gaussianRatio x < 1 := by
  rw [gaussianRatio_eq_mul_millsRatio]
  exact ProbabilityTheory.mul_millsRatio_lt_one _

/-- For every $x \in \mathbb{R}$, $0 < 1 - \mathcal{G}(x)$. -/
theorem one_sub_gaussianRatio_pos (x : ℝ) : 0 < 1 - gaussianRatio x :=
  sub_pos.mpr (gaussianRatio_lt_one x)

/-- `StefanJoule.gaussianRatio` is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_gaussianRatio : StrictMono gaussianRatio := by
  rw [funext gaussianRatio_eq_mul_millsRatio]
  exact ProbabilityTheory.strictMono_mul_millsRatio.comp
    (strictMono_id.const_mul (Real.sqrt_pos.mpr two_pos))

/-- `StefanJoule.gaussianRatio` is monotone increasing on $\mathbb{R}$. -/
theorem monotone_gaussianRatio : Monotone gaussianRatio :=
  strictMono_gaussianRatio.monotone

/-- `StefanJoule.gaussianRatio` is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_gaussianRatio : Continuous gaussianRatio := by
  rw [funext gaussianRatio_def]
  fun_prop

/-- `StefanJoule.gaussianRatio` is differentiable on $\mathbb{R}$. -/
theorem differentiable_gaussianRatio : Differentiable ℝ gaussianRatio := by
  rw [funext gaussianRatio_def]
  exact (((differentiable_id.const_mul √Real.pi).mul
    ((differentiable_pow 2).exp)).mul
    ((differentiable_const 1).sub TauCeti.Real.differentiable_erf))

/-- As $x \to +\infty$, `StefanJoule.gaussianRatio x` tends to $1$. -/
theorem tendsto_gaussianRatio_atTop : Filter.Tendsto gaussianRatio Filter.atTop (𝓝 1) := by
  rw [funext gaussianRatio_eq_mul_millsRatio]
  exact ProbabilityTheory.tendsto_mul_millsRatio_atTop.comp
    (tendsto_id.const_mul_atTop (Real.sqrt_pos.mpr two_pos))

/-- Linear upper bound $\mathcal{G}(x) \le \sqrt{\pi}\,x$ for $x \ge 0$. -/
theorem gaussianRatio_le_sqrt_pi_mul {x : ℝ} (hx : 0 ≤ x) :
    gaussianRatio x ≤ √Real.pi * x := by
  rw [gaussianRatio_eq_mul_millsRatio]
  have hm : ProbabilityTheory.millsRatio (√2 * x) ≤ ProbabilityTheory.millsRatio 0 :=
    ProbabilityTheory.antitone_millsRatio (mul_nonneg (Real.sqrt_nonneg 2) hx)
  rw [ProbabilityTheory.millsRatio_zero] at hm
  have hmul := mul_le_mul_of_nonneg_left hm (mul_nonneg (Real.sqrt_nonneg 2) hx)
  refine hmul.trans_eq ?_
  calc
    √2 * x * √(Real.pi / 2) = (√2 * √(Real.pi / 2)) * x := by ring
    _ = √(2 * (Real.pi / 2)) * x := by rw [← Real.sqrt_mul zero_le_two]
    _ = √Real.pi * x := by rw [mul_div_cancel₀ _ two_ne_zero]

/-- Coarse linear upper bound $\mathcal{G}(x) \le 2x$ for $x \ge 0$. -/
theorem gaussianRatio_le_two_mul {x : ℝ} (hx : 0 ≤ x) : gaussianRatio x ≤ 2 * x := by
  have hpi : √Real.pi ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
  exact (gaussianRatio_le_sqrt_pi_mul hx).trans (mul_le_mul_of_nonneg_right hpi hx)

/-- Rational lower bound $(2x^2) / (2x^2 + 1) < \mathcal{G}(x)$ for $x > 0$. -/
theorem two_mul_sq_div_two_mul_sq_add_one_lt_gaussianRatio {x : ℝ} (hx : 0 < x) :
    (2 * x ^ 2) / (2 * x ^ 2 + 1) < gaussianRatio x := by
  have hy : 0 < √2 * x := mul_pos (Real.sqrt_pos.mpr two_pos) hx
  have hsq : (√2 * x) ^ 2 = 2 * x ^ 2 := by rw [mul_pow, Real.sq_sqrt zero_le_two]
  have hlt := mul_lt_mul_of_pos_left (ProbabilityTheory.div_add_one_lt_millsRatio (√2 * x)) hy
  rw [← gaussianRatio_eq_mul_millsRatio] at hlt
  refine lt_of_eq_of_lt ?_ hlt
  rw [← mul_div_assoc, ← sq, hsq]

/-! ### The auxiliary primitive `auxH` and Gaussian-weighted integrals -/

/-- Auxiliary function
$h(\eta, N, L, z) = \sqrt{\pi}(\mathrm{erf}(a\sqrt{N/L}\,z) - \mathrm{erf}(a\sqrt{N/L}\,\eta))
+ \frac{\sqrt{L}}{a\sqrt{N}\,z}\exp(-a^2 \frac{N}{L} z^2)
- \frac{\sqrt{L}}{a\sqrt{N}\,\eta}\exp(-a^2 \frac{N}{L} \eta^2)$. -/
def auxH (a η N L z : ℝ) : ℝ :=
  √Real.pi * (TauCeti.Real.erf (a * √(N / L) * z) - TauCeti.Real.erf (a * √(N / L) * η)) +
    (√L / (a * √N * z)) * Real.exp (-a ^ 2 * (N / L) * z ^ 2) -
    (√L / (a * √N * η)) * Real.exp (-a ^ 2 * (N / L) * η ^ 2)

/-- Defining formula for `StefanJoule.auxH`. -/
theorem auxH_def (a η N L z : ℝ) :
    auxH a η N L z =
      √Real.pi * (TauCeti.Real.erf (a * √(N / L) * z) - TauCeti.Real.erf (a * √(N / L) * η)) +
        (√L / (a * √N * z)) * Real.exp (-a ^ 2 * (N / L) * z ^ 2) -
        (√L / (a * √N * η)) * Real.exp (-a ^ 2 * (N / L) * η ^ 2) := by
  rfl

/-- `StefanJoule.auxH` vanishes when $\eta = z$. -/
@[simp, grind =]
theorem auxH_self (a N L z : ℝ) : auxH a z N L z = 0 := by
  simp [auxH_def]

/-- Derivative of $\eta \mapsto h(\eta, N, L, z)$ with respect to $\eta$. -/
theorem hasDerivAt_auxH {a N L z η : ℝ} (ha : a ≠ 0) (hN : 0 < N) (hL : 0 < L) (hη : η ≠ 0) :
    HasDerivAt (fun t ↦ auxH a t N L z)
      ((√L / (a * √N * η ^ 2)) * Real.exp (-a ^ 2 * (N / L) * η ^ 2)) η := by
  rw [funext fun t ↦ auxH_def a t N L z]
  set c : ℝ := a * √(N / L)
  set K : ℝ := √L / (a * √N)
  have hN_ne : √N ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
  have hL_ne : √L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  have hpi_ne : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hc_sq : c ^ 2 = a ^ 2 * (N / L) := by
    dsimp only [c]
    rw [mul_pow, Real.sq_sqrt (div_nonneg hN.le hL.le)]
  have hc_eq : c = a * √N / √L := by
    dsimp only [c]
    rw [Real.sqrt_div hN.le, mul_div_assoc]
  have hKc : K * (a ^ 2 * (N / L)) = c := by
    dsimp only [K]
    rw [hc_eq]
    field_simp [ha, hN_ne, hL_ne]
    rw [Real.sq_sqrt hN.le, Real.sq_sqrt hL.le]
    ring
  have hlin : HasDerivAt (fun t ↦ c * t) c η := by
    simpa using (hasDerivAt_id' η).const_mul c
  have herf : HasDerivAt (fun t ↦ TauCeti.Real.erf (c * t))
      (2 / √Real.pi * Real.exp (-(c * η) ^ 2) * c) η :=
    (TauCeti.Real.hasDerivAt_erf (c * η)).comp η hlin
  have h1 : HasDerivAt (fun t ↦ √Real.pi * (TauCeti.Real.erf (c * z) - TauCeti.Real.erf (c * t)))
      (-(√Real.pi * (2 / √Real.pi * Real.exp (-(c * η) ^ 2) * c))) η :=
    ((herf.const_sub _).const_mul √Real.pi).congr_deriv (by ring)
  have hinv : HasDerivAt (fun t : ℝ ↦ K * t⁻¹) (K * -(η ^ 2)⁻¹) η :=
    (hasDerivAt_inv hη).const_mul K
  have hexp_arg : HasDerivAt (fun t : ℝ ↦ -a ^ 2 * (N / L) * t ^ 2)
      (-2 * a ^ 2 * (N / L) * η) η :=
    ((hasDerivAt_pow 2 η).const_mul (-a ^ 2 * (N / L))).congr_deriv (by ring)
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-a ^ 2 * (N / L) * t ^ 2))
      ((-2 * a ^ 2 * (N / L) * η) * Real.exp (-a ^ 2 * (N / L) * η ^ 2)) η :=
    hexp_arg.exp.congr_deriv (by ring)
  have h2 : HasDerivAt
      (fun t : ℝ ↦ (√L / (a * √N * t)) * Real.exp (-a ^ 2 * (N / L) * t ^ 2))
      (K * -(η ^ 2)⁻¹ * Real.exp (-a ^ 2 * (N / L) * η ^ 2) +
        K * η⁻¹ * ((-2 * a ^ 2 * (N / L) * η) * Real.exp (-a ^ 2 * (N / L) * η ^ 2))) η := by
    have hfun : (fun t : ℝ ↦ K * t⁻¹ * Real.exp (-a ^ 2 * (N / L) * t ^ 2)) =
        fun t ↦ (√L / (a * √N * t)) * Real.exp (-a ^ 2 * (N / L) * t ^ 2) := by
      ext t
      dsimp only [K]
      rw [← div_eq_mul_inv, div_div]
    rw [← hfun]
    exact hinv.fun_mul hexp
  have htot := ((h1.add_const ((√L / (a * √N * z)) * Real.exp (-a ^ 2 * (N / L) * z ^ 2))).sub h2)
  refine htot.congr_deriv ?_
  have hc_exp : -(c * η) ^ 2 = -a ^ 2 * (N / L) * η ^ 2 := by
    rw [mul_pow, hc_sq]
    ring
  rw [hc_exp]
  have hsqrt_pi : √Real.pi * (2 / √Real.pi * Real.exp (-a ^ 2 * (N / L) * η ^ 2) * c) =
      2 * c * Real.exp (-a ^ 2 * (N / L) * η ^ 2) := by
    field_simp [hpi_ne]
  have h2_simp : K * η⁻¹ * ((-2 * a ^ 2 * (N / L) * η) * Real.exp (-a ^ 2 * (N / L) * η ^ 2)) =
      -2 * (K * (a ^ 2 * (N / L))) * Real.exp (-a ^ 2 * (N / L) * η ^ 2) := by
    have hη_mul : η⁻¹ * η = 1 := inv_mul_cancel₀ hη
    calc
      K * η⁻¹ * ((-2 * a ^ 2 * (N / L) * η) * Real.exp (-a ^ 2 * (N / L) * η ^ 2))
        = -2 * (K * (a ^ 2 * (N / L))) * (η⁻¹ * η) * Real.exp (-a ^ 2 * (N / L) * η ^ 2) := by
            ring
      _ = -2 * (K * (a ^ 2 * (N / L))) * Real.exp (-a ^ 2 * (N / L) * η ^ 2) := by
            rw [hη_mul, mul_one]
  rw [hsqrt_pi, h2_simp, hKc]
  have hK_eta : -(K * -(η ^ 2)⁻¹ * Real.exp (-a ^ 2 * (N / L) * η ^ 2)) =
      (√L / (a * √N * η ^ 2)) * Real.exp (-a ^ 2 * (N / L) * η ^ 2) := by
    dsimp only [K]
    rw [div_mul_eq_div_div, div_eq_mul_inv]
    ring
  linarith

private lemma pos_of_mem_uIcc {a b v : ℝ} (ha : 0 < a) (hb : 0 < b) (hv : v ∈ Set.uIcc a b) :
    0 < v :=
  (lt_min ha hb).trans_le hv.1

private lemma intervalIntegrable_exp_neg_sq_div_sq {a N L z η : ℝ} (hz : 0 < z) (hη : 0 < η) :
    IntervalIntegrable (fun v ↦ Real.exp (-a ^ 2 * (N / L) * v ^ 2) / v ^ 2) volume z η := by
  refine ContinuousOn.intervalIntegrable ?_
  intro v hv
  have hv_pos : 0 < v := pos_of_mem_uIcc hz hη hv
  exact ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).continuousAt.div
    ((continuous_pow 2).continuousAt) (pow_ne_zero 2 hv_pos.ne')).continuousWithinAt

/-- Interval integral of $v \mapsto (v^2)^{-1}$ between positive endpoints $a$ and $b$. -/
theorem integral_inv_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ v in a..b, (v ^ 2)⁻¹ = 1 / a - 1 / b := by
  have hderiv : ∀ v ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ ↦ -(t⁻¹)) (v ^ 2)⁻¹ v := by
    intro v hv
    exact (hasDerivAt_inv (pos_of_mem_uIcc ha hb hv).ne').neg.congr_deriv (by ring)
  have hint : IntervalIntegrable (fun v : ℝ ↦ (v ^ 2)⁻¹) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    intro v hv
    exact ((continuous_pow 2).continuousAt.inv₀
      (pow_ne_zero 2 (pos_of_mem_uIcc ha hb hv).ne')).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, one_div, one_div]
  ring

/-- Closed-form primitive evaluation
$\int_z^\eta e^{-a^2 (N / L) v^2} v^{-2}\,dv = a\sqrt{N / L}\,h(\eta, N, L, z)$ for
$0 < z \le \eta$. -/
theorem integral_exp_neg_sq_div_sq {a η N L z : ℝ} (ha : 0 < a) (hN : 0 < N) (hL : 0 < L)
    (hz : 0 < z) (hzη : z ≤ η) :
    ∫ v in z..η, Real.exp (-a ^ 2 * (N / L) * v ^ 2) / v ^ 2 =
      a * √(N / L) * auxH a η N L z := by
  have hη : 0 < η := hz.trans_le hzη
  have hderiv : ∀ v ∈ Set.uIcc z η,
      HasDerivAt (fun t ↦ a * √(N / L) * auxH a t N L z)
        (Real.exp (-a ^ 2 * (N / L) * v ^ 2) / v ^ 2) v := by
    intro v hv
    have hv_pos : 0 < v := pos_of_mem_uIcc hz hη hv
    refine ((hasDerivAt_auxH ha.ne' hN hL hv_pos.ne').const_mul
      (a * √(N / L))).congr_deriv ?_
    have hcoeff : a * √(N / L) * (√L / (a * √N * v ^ 2)) = (v ^ 2)⁻¹ := by
      rw [Real.sqrt_div hN.le]
      field_simp [ha.ne', (Real.sqrt_pos.mpr hN).ne', (Real.sqrt_pos.mpr hL).ne', hv_pos.ne']
    rw [← mul_assoc, hcoeff, inv_mul_eq_div]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_exp_neg_sq_div_sq hz hη)
  simpa [auxH_self] using hftc

/-- Explicit inverse-difference bound
$a\sqrt{N / L}\,h(\eta, N, L, z) \le e^{-a^2 (N / L) z^2} (z^{-1} - \eta^{-1})$ for
$0 < z \le \eta$. -/
theorem mul_auxH_le_sub_inv {a η N L z : ℝ} (ha : 0 < a) (hN : 0 < N) (hL : 0 < L)
    (hz : 0 < z) (hzη : z ≤ η) :
    a * √(N / L) * auxH a η N L z ≤
      Real.exp (-a ^ 2 * (N / L) * z ^ 2) * (1 / z - 1 / η) := by
  have hη : 0 < η := hz.trans_le hzη
  rw [← integral_exp_neg_sq_div_sq ha hN hL hz hzη]
  have hint2 : IntervalIntegrable (fun v ↦ Real.exp (-a ^ 2 * (N / L) * z ^ 2) * (v ^ 2)⁻¹)
      volume z η := by
    refine ContinuousOn.intervalIntegrable ?_
    intro v hv
    have hv_pos : 0 < v := pos_of_mem_uIcc hz hη hv
    exact (continuousAt_const.mul
      ((continuous_pow 2).continuousAt.inv₀ (pow_ne_zero 2 hv_pos.ne'))).continuousWithinAt
  have hmono : ∫ v in z..η, Real.exp (-a ^ 2 * (N / L) * v ^ 2) / v ^ 2 ≤
      ∫ v in z..η, Real.exp (-a ^ 2 * (N / L) * z ^ 2) * (v ^ 2)⁻¹ := by
    refine intervalIntegral.integral_mono_on hzη (intervalIntegrable_exp_neg_sq_div_sq hz hη)
      hint2 fun v hv ↦ ?_
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
    have hcoeff : 0 ≤ a ^ 2 * (N / L) := by positivity
    have hsq : z ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hz.le hv.1 2
    nlinarith
  refine hmono.trans_eq ?_
  rw [intervalIntegral.integral_const_mul, integral_inv_sq hz hη]

/-- Nonnegativity of $h(\eta, N, L, z)$ for $0 < z \le \eta$ and $a, N, L > 0$. -/
theorem auxH_nonneg {a η N L z : ℝ} (ha : 0 < a) (hN : 0 < N) (hL : 0 < L)
    (hz : 0 < z) (hzη : z ≤ η) : 0 ≤ auxH a η N L z := by
  have hprod : 0 ≤ a * √(N / L) * auxH a η N L z := by
    rw [← integral_exp_neg_sq_div_sq ha hN hL hz hzη]
    exact intervalIntegral.integral_nonneg hzη fun v _ ↦ by positivity
  exact nonneg_of_mul_nonneg_right hprod (mul_pos ha (Real.sqrt_pos.mpr (div_pos hN hL)))

/-- Monotonicity of $\eta \mapsto h(\eta, N, L, z)$ on $(0, \infty)$ for $a, N, L > 0$. -/
theorem monotoneOn_auxH {a N L : ℝ} (ha : 0 < a) (hN : 0 < N) (hL : 0 < L) (z : ℝ) :
    MonotoneOn (fun η ↦ auxH a η N L z) (Set.Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
  · intro η hη
    exact (hasDerivAt_auxH ha.ne' hN hL hη.ne').continuousAt.continuousWithinAt
  · intro η hη
    rw [interior_Ioi] at hη
    exact (hasDerivAt_auxH ha.ne' hN hL hη.ne').differentiableAt.differentiableWithinAt
  · intro η hη
    rw [interior_Ioi] at hη
    rw [(hasDerivAt_auxH ha.ne' hN hL hη.ne').deriv]
    positivity

/-- Limit as $\eta \to +\infty$ of $h(\eta, N, L, z)$ expressed via `StefanJoule.gaussianRatio`. -/
theorem tendsto_auxH_atTop {a N L z : ℝ} (ha : 0 < a) (hN : 0 < N) (hL : 0 < L) (hz : 0 < z) :
    Filter.Tendsto (fun η ↦ auxH a η N L z) Filter.atTop
      (𝓝 ((√L / (a * √N * z)) * Real.exp (-a ^ 2 * (N / L) * z ^ 2) *
        (1 - gaussianRatio (a * z * √(N / L))))) := by
  have h_erf : Tendsto (fun η ↦ TauCeti.Real.erf (a * √(N / L) * η)) atTop (𝓝 1) :=
    TauCeti.Real.tendsto_erf_atTop.comp
      (tendsto_id.const_mul_atTop (mul_pos ha (Real.sqrt_pos.mpr (div_pos hN hL))))
  have h_tail : Tendsto (fun η ↦ (√L / (a * √N * η)) * Real.exp (-a ^ 2 * (N / L) * η ^ 2))
      atTop (𝓝 0) := by
    have hmaj : Tendsto (fun η ↦ (√L / (a * √N)) * η⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.const_mul (√L / (a * √N)))
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with η hη
    rw [Real.norm_of_nonneg (by positivity), div_mul_eq_div_div, div_eq_mul_inv]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
    have hcoeff : 0 ≤ a ^ 2 * (N / L) * η ^ 2 := by positivity
    linarith
  have h_lim : Tendsto (fun η ↦ auxH a η N L z) atTop
      (𝓝 (√Real.pi * (TauCeti.Real.erf (a * √(N / L) * z) - 1) +
        (√L / (a * √N * z)) * Real.exp (-a ^ 2 * (N / L) * z ^ 2) - 0)) := by
    rw [funext fun η ↦ auxH_def a η N L z]
    exact (((tendsto_const_nhds.sub h_erf).const_mul √Real.pi).add tendsto_const_nhds).sub h_tail
  have h_eq : √Real.pi * (TauCeti.Real.erf (a * √(N / L) * z) - 1) +
        (√L / (a * √N * z)) * Real.exp (-a ^ 2 * (N / L) * z ^ 2) - 0 =
      (√L / (a * √N * z)) * Real.exp (-a ^ 2 * (N / L) * z ^ 2) *
        (1 - gaussianRatio (a * z * √(N / L))) := by
    rw [sub_zero, gaussianRatio_def]
    have harg : a * z * √(N / L) = a * √(N / L) * z := by ring
    have hexp_sq : (a * z * √(N / L)) ^ 2 = a ^ 2 * (N / L) * z ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hN.le hL.le)]
      ring
    have hcancel : (√L / (a * √N * z)) * (a * z * √(N / L)) = 1 := by
      rw [Real.sqrt_div hN.le]
      field_simp [ha.ne', hz.ne', (Real.sqrt_pos.mpr hN).ne', (Real.sqrt_pos.mpr hL).ne']
    have hexp_cancel :
        Real.exp (-a ^ 2 * (N / L) * z ^ 2) * Real.exp (a ^ 2 * (N / L) * z ^ 2) = 1 := by
      rw [← Real.exp_add, show -a ^ 2 * (N / L) * z ^ 2 + a ^ 2 * (N / L) * z ^ 2 = 0 by ring,
        Real.exp_zero]
    rw [hexp_sq, harg]
    calc
      √Real.pi * (TauCeti.Real.erf (a * √(N / L) * z) - 1) +
          (√L / (a * √N * z)) * Real.exp (-a ^ 2 * (N / L) * z ^ 2)
        = (√L / (a * √N * z)) * Real.exp (-a ^ 2 * (N / L) * z ^ 2) -
            1 * 1 * √Real.pi * (1 - TauCeti.Real.erf (a * √(N / L) * z)) := by ring
      _ = (√L / (a * √N * z)) * Real.exp (-a ^ 2 * (N / L) * z ^ 2) -
            ((√L / (a * √N * z)) * (a * z * √(N / L))) *
              (Real.exp (-a ^ 2 * (N / L) * z ^ 2) * Real.exp (a ^ 2 * (N / L) * z ^ 2)) *
              √Real.pi * (1 - TauCeti.Real.erf (a * √(N / L) * z)) := by
            rw [hcancel, hexp_cancel]
      _ = (√L / (a * √N * z)) * Real.exp (-a ^ 2 * (N / L) * z ^ 2) *
            (1 - √Real.pi * (a * √(N / L) * z) * Real.exp (a ^ 2 * (N / L) * z ^ 2) *
              (1 - TauCeti.Real.erf (a * √(N / L) * z))) := by
            rw [← harg]
            ring
  rwa [h_eq] at h_lim

/-- Integrability of $v \mapsto (v^2)^{-1}$ on $(a, \infty)$ for $a > 0$. -/
theorem integrableOn_inv_sq_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun v : ℝ ↦ (v ^ 2)⁻¹) (Set.Ioi a) := by
  refine (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) ha).congr_fun
    (fun v hv ↦ ?_) measurableSet_Ioi
  have hv_pos : 0 < v := ha.trans hv
  dsimp only
  rw [Real.rpow_neg hv_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- Integrability of $v \mapsto e^{-a^2 (N / L) v^2} / v^2$ on $(z, \infty)$ for $z > 0$ and
$N, L \ge 0$. -/
theorem integrableOn_exp_neg_sq_div_sq_Ioi (a : ℝ) {N L z : ℝ} (hN : 0 ≤ N) (hL : 0 ≤ L)
    (hz : 0 < z) :
    IntegrableOn (fun v ↦ Real.exp (-a ^ 2 * (N / L) * v ^ 2) / v ^ 2) (Set.Ioi z) := by
  refine (integrableOn_inv_sq_Ioi hz).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro v hv
    exact ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).continuousAt.div
      ((continuous_pow 2).continuousAt) (pow_ne_zero 2 (hz.trans hv).ne')).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv_pos : 0 < v := hz.trans hv
    rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
    refine mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr ?_)
    have hcoeff : 0 ≤ a ^ 2 * (N / L) * v ^ 2 := by positivity
    linarith

/-- Improper integral evaluation
$\int_z^\infty e^{-a^2 (N / L) v^2} / v^2\,dv = (e^{-a^2 (N / L) z^2} / z)
(1 - \mathcal{G}(a z \sqrt{N / L}))$ for $a, N, L, z > 0$. -/
theorem integral_Ioi_exp_neg_sq_div_sq {a N L z : ℝ} (ha : 0 < a) (hN : 0 < N) (hL : 0 < L)
    (hz : 0 < z) :
    ∫ v in Set.Ioi z, Real.exp (-a ^ 2 * (N / L) * v ^ 2) / v ^ 2 =
      (Real.exp (-a ^ 2 * (N / L) * z ^ 2) / z) * (1 - gaussianRatio (a * z * √(N / L))) := by
  have hint := integrableOn_exp_neg_sq_div_sq_Ioi a hN.le hL.le hz
  have h1 : Tendsto (fun η ↦ ∫ v in z..η, Real.exp (-a ^ 2 * (N / L) * v ^ 2) / v ^ 2)
      atTop (𝓝 (∫ v in Set.Ioi z, Real.exp (-a ^ 2 * (N / L) * v ^ 2) / v ^ 2)) :=
    intervalIntegral_tendsto_integral_Ioi z hint tendsto_id
  have h2 : Tendsto (fun η ↦ a * √(N / L) * auxH a η N L z) atTop
      (𝓝 (a * √(N / L) * ((√L / (a * √N * z)) * Real.exp (-a ^ 2 * (N / L) * z ^ 2) *
        (1 - gaussianRatio (a * z * √(N / L)))))) :=
    (tendsto_auxH_atTop ha hN hL hz).const_mul (a * √(N / L))
  have h2' : Tendsto (fun η ↦ ∫ v in z..η, Real.exp (-a ^ 2 * (N / L) * v ^ 2) / v ^ 2)
      atTop (𝓝 (a * √(N / L) * ((√L / (a * √N * z)) * Real.exp (-a ^ 2 * (N / L) * z ^ 2) *
        (1 - gaussianRatio (a * z * √(N / L)))))) := by
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop z] with η hη
    exact (integral_exp_neg_sq_div_sq ha hN hL hz hη).symm
  rw [tendsto_nhds_unique h1 h2']
  have hcoeff : a * √(N / L) * (√L / (a * √N * z)) = 1 / z := by
    rw [Real.sqrt_div hN.le]
    field_simp [ha.ne', hz.ne', (Real.sqrt_pos.mpr hN).ne', (Real.sqrt_pos.mpr hL).ne']
  calc
    a * √(N / L) * ((√L / (a * √N * z)) * Real.exp (-a ^ 2 * (N / L) * z ^ 2) *
        (1 - gaussianRatio (a * z * √(N / L))))
      = (a * √(N / L) * (√L / (a * √N * z))) * Real.exp (-a ^ 2 * (N / L) * z ^ 2) *
          (1 - gaussianRatio (a * z * √(N / L))) := by ring
    _ = (Real.exp (-a ^ 2 * (N / L) * z ^ 2) / z) *
          (1 - gaussianRatio (a * z * √(N / L))) := by
          rw [hcoeff, one_div_mul_eq_div]

/-- Integrability of $v \mapsto e^{-a^2 (N / L) (v^2 - z^2)}$ on $(z, \infty)$ for $a \neq 0$
and $N, L > 0$. -/
theorem integrableOn_exp_neg_sq_sub_Ioi {a N L : ℝ} (ha : a ≠ 0) (hN : 0 < N) (hL : 0 < L)
    (z : ℝ) :
    IntegrableOn (fun v ↦ Real.exp (-a ^ 2 * (N / L) * (v ^ 2 - z ^ 2))) (Set.Ioi z) := by
  have hb : 0 < a ^ 2 * (N / L) := mul_pos (sq_pos_of_ne_zero ha) (div_pos hN hL)
  have hint := ((integrable_exp_neg_mul_sq hb).const_mul
    (Real.exp (a ^ 2 * (N / L) * z ^ 2))).integrableOn (s := Set.Ioi z)
  refine hint.congr_fun (fun v _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [← Real.exp_add]
  congr 1
  ring

/-- Improper integral evaluation
$\int_z^\infty e^{-a^2 (N / L) (v^2 - z^2)}\,dv = \frac{L}{2 a^2 N z}\mathcal{G}(a z \sqrt{N / L})$
for $a, N, L, z > 0$. -/
theorem integral_Ioi_exp_neg_sq_sub {a N L z : ℝ} (ha : 0 < a) (hN : 0 < N) (hL : 0 < L)
    (hz : 0 < z) :
    ∫ v in Set.Ioi z, Real.exp (-a ^ 2 * (N / L) * (v ^ 2 - z ^ 2)) =
      (L / (2 * a ^ 2 * N * z)) * gaussianRatio (a * z * √(N / L)) := by
  set c : ℝ := a * √(N / L)
  have hc_pos : 0 < c := mul_pos ha (Real.sqrt_pos.mpr (div_pos hN hL))
  have hc_sq : c ^ 2 = a ^ 2 * (N / L) := by
    dsimp only [c]
    rw [mul_pow, Real.sq_sqrt (div_nonneg hN.le hL.le)]
  have hint_exp : IntegrableOn (fun v : ℝ ↦ Real.exp (-c ^ 2 * v ^ 2)) (Set.Ioi z) :=
    (integrable_exp_neg_mul_sq (sq_pos_of_pos hc_pos)).integrableOn
  have h1 : Tendsto (fun η ↦ ∫ v in z..η, Real.exp (-c ^ 2 * v ^ 2)) atTop
      (𝓝 (∫ v in Set.Ioi z, Real.exp (-c ^ 2 * v ^ 2))) :=
    intervalIntegral_tendsto_integral_Ioi z hint_exp tendsto_id
  have h_scale : ∀ η : ℝ,
      ∫ v in z..η, Real.exp (-c ^ 2 * v ^ 2) =
        c⁻¹ * ∫ t in (c * z)..(c * η), Real.exp (-t ^ 2) := by
    intro η
    have hfun : (fun v : ℝ ↦ Real.exp (-c ^ 2 * v ^ 2)) = fun v ↦ Real.exp (-(c * v) ^ 2) := by
      ext v
      congr 1
      ring
    rw [hfun, intervalIntegral.integral_comp_mul_left (fun t : ℝ ↦ Real.exp (-t ^ 2)) hc_pos.ne',
      smul_eq_mul]
  have hint_unit : IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ 2)) (Set.Ioi (c * z)) := by
    simpa using (integrable_exp_neg_mul_sq (b := 1) one_pos).integrableOn
  have h2 : Tendsto (fun η ↦ c⁻¹ * ∫ t in (c * z)..(c * η), Real.exp (-t ^ 2)) atTop
      (𝓝 (c⁻¹ * ∫ t in Set.Ioi (c * z), Real.exp (-t ^ 2))) :=
    (intervalIntegral_tendsto_integral_Ioi (c * z) hint_unit
      (tendsto_id.const_mul_atTop hc_pos)).const_mul c⁻¹
  have h_eval : ∫ v in Set.Ioi z, Real.exp (-c ^ 2 * v ^ 2) =
      c⁻¹ * (√Real.pi / 2 * TauCeti.Real.erfc (c * z)) := by
    rw [tendsto_nhds_unique h1 (h2.congr fun η ↦ (h_scale η).symm),
      TauCeti.Real.integral_Ioi_exp_neg_sq]
  have hfun_eq : (fun v : ℝ ↦ Real.exp (-a ^ 2 * (N / L) * (v ^ 2 - z ^ 2))) =
      fun v ↦ Real.exp (a ^ 2 * (N / L) * z ^ 2) * Real.exp (-c ^ 2 * v ^ 2) := by
    ext v
    rw [← Real.exp_add, hc_sq]
    congr 1
    ring
  rw [hfun_eq, integral_const_mul, h_eval, gaussianRatio_def, ← TauCeti.Real.erfc_def]
  have harg : c * z = a * z * √(N / L) := by dsimp only [c]; ring
  have hexp_sq : (a * z * √(N / L)) ^ 2 = a ^ 2 * (N / L) * z ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hN.le hL.le)]
    ring
  rw [harg, hexp_sq]
  dsimp only [c]
  rw [Real.sqrt_div hN.le]
  field_simp [ha.ne', hN.ne', hL.ne', hz.ne', (Real.sqrt_pos.mpr hN).ne',
    (Real.sqrt_pos.mpr hL).ne']
  rw [Real.sq_sqrt hN.le, Real.sq_sqrt hL.le]
  ring

/-! ### Elementary calculus, bounds, and parametric continuity -/

/-- Improper integral $\int_a^\infty (v^2)^{-1}\,dv = 1 / a$ for $a > 0$. -/
theorem integral_Ioi_inv_sq {a : ℝ} (ha : 0 < a) :
    ∫ v in Set.Ioi a, (v ^ 2)⁻¹ = 1 / a := by
  have h1 : Tendsto (fun η ↦ ∫ v in a..η, (v ^ 2)⁻¹) atTop (𝓝 (∫ v in Set.Ioi a, (v ^ 2)⁻¹)) :=
    intervalIntegral_tendsto_integral_Ioi a (integrableOn_inv_sq_Ioi ha) tendsto_id
  have h_inv : Tendsto (fun η : ℝ ↦ 1 / η) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_inv_atTop_zero : Tendsto Inv.inv atTop (𝓝 (0 : ℝ)))
  have h2 : Tendsto (fun η : ℝ ↦ 1 / a - 1 / η) atTop (𝓝 (1 / a - 0)) :=
    tendsto_const_nhds.sub h_inv
  have h2' : Tendsto (fun η ↦ ∫ v in a..η, (v ^ 2)⁻¹) atTop (𝓝 (1 / a)) := by
    rw [sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with η hη
    exact (integral_inv_sq ha hη).symm
  exact tendsto_nhds_unique h1 h2'

/-- Closed-form integral $\int_{\alpha_0}^\eta \frac{v^2 - \alpha_0^2}{v^2}\,dv =
\eta + \frac{\alpha_0^2}{\eta} - 2\alpha_0$ for $\alpha_0, \eta > 0$. -/
theorem integral_one_sub_sq_div_sq {α₀ η : ℝ} (hα : 0 < α₀) (hη : 0 < η) :
    ∫ v in α₀..η, (v ^ 2 - α₀ ^ 2) / v ^ 2 = η + α₀ ^ 2 / η - 2 * α₀ := by
  have hderiv : ∀ v ∈ Set.uIcc α₀ η,
      HasDerivAt (fun t : ℝ ↦ t + α₀ ^ 2 * t⁻¹) ((v ^ 2 - α₀ ^ 2) / v ^ 2) v := by
    intro v hv
    have hv_pos : 0 < v := pos_of_mem_uIcc hα hη hv
    refine ((hasDerivAt_id' v).add ((hasDerivAt_inv hv_pos.ne').const_mul (α₀ ^ 2))).congr_deriv ?_
    field_simp [hv_pos.ne']
    ring
  have hint : IntervalIntegrable (fun v : ℝ ↦ (v ^ 2 - α₀ ^ 2) / v ^ 2) volume α₀ η := by
    refine ContinuousOn.intervalIntegrable ?_
    intro v hv
    exact (((continuous_pow 2).sub continuous_const).continuousAt.div
      ((continuous_pow 2).continuousAt)
      (pow_ne_zero 2 (pos_of_mem_uIcc hα hη hv).ne')).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  field_simp [hα.ne', hη.ne']
  ring

/-- Iterated integral evaluation
$\int_{\alpha_0}^\eta \frac{v^2 - \alpha_0^2}{v^2} \int_{\alpha_0}^v s^{-2}\,ds\,dv =
\log(\alpha_0 / \eta) + \frac{\eta}{\alpha_0} + \frac{\alpha_0}{\eta}
- \frac{\alpha_0^2}{2\eta^2} - \frac{3}{2}$ for $\alpha_0, \eta > 0$. -/
theorem integral_double_inv_sq_mul {α₀ η : ℝ} (hα : 0 < α₀) (hη : 0 < η) :
    ∫ v in α₀..η, ((v ^ 2 - α₀ ^ 2) / v ^ 2) * ∫ s in α₀..v, (s ^ 2)⁻¹ =
      Real.log (α₀ / η) + η / α₀ + α₀ / η - α₀ ^ 2 / (2 * η ^ 2) - 3 / 2 := by
  have hcongr : ∀ v ∈ Set.uIcc α₀ η,
      ((v ^ 2 - α₀ ^ 2) / v ^ 2) * ∫ s in α₀..v, (s ^ 2)⁻¹ =
        ((v ^ 2 - α₀ ^ 2) / v ^ 2) * (1 / α₀ - 1 / v) := by
    intro v hv
    rw [integral_inv_sq hα (pos_of_mem_uIcc hα hη hv)]
  rw [intervalIntegral.integral_congr hcongr]
  let F : ℝ → ℝ := fun t ↦ -Real.log t + t / α₀ + α₀ / t - α₀ ^ 2 / (2 * t ^ 2)
  have hderiv : ∀ v ∈ Set.uIcc α₀ η,
      HasDerivAt F (((v ^ 2 - α₀ ^ 2) / v ^ 2) * (1 / α₀ - 1 / v)) v := by
    intro v hv
    have hv_pos : 0 < v := pos_of_mem_uIcc hα hη hv
    have h1 : HasDerivAt (fun t : ℝ ↦ -Real.log t + t / α₀) (-v⁻¹ + α₀⁻¹) v :=
      ((Real.hasDerivAt_log hv_pos.ne').neg.add
        ((hasDerivAt_id' v).div_const α₀)).congr_deriv (by rw [one_div])
    have h2 : HasDerivAt (fun t : ℝ ↦ α₀ * t⁻¹) (α₀ * -(v ^ 2)⁻¹) v :=
      (hasDerivAt_inv hv_pos.ne').const_mul α₀
    have h3 : HasDerivAt (fun t : ℝ ↦ (α₀ ^ 2 / 2) * (t ^ 2)⁻¹)
        ((α₀ ^ 2 / 2) * (-(2 * v) / (v ^ 2) ^ 2)) v :=
      (((hasDerivAt_pow 2 v).inv (pow_ne_zero 2 hv_pos.ne')).const_mul (α₀ ^ 2 / 2)).congr_deriv
        (by norm_num)
    have hF : HasDerivAt F (-v⁻¹ + α₀⁻¹ + α₀ * -(v ^ 2)⁻¹ -
        (α₀ ^ 2 / 2) * (-(2 * v) / (v ^ 2) ^ 2)) v := by
      have hfun : (fun t : ℝ ↦ -Real.log t + t / α₀ + α₀ * t⁻¹ - (α₀ ^ 2 / 2) * (t ^ 2)⁻¹) =
          F := by
        ext t
        dsimp only [F]
        ring
      rw [← hfun]
      exact (h1.add h2).sub h3
    refine hF.congr_deriv ?_
    field_simp [hα.ne', hv_pos.ne']
    ring
  have hint : IntervalIntegrable (fun v ↦ ((v ^ 2 - α₀ ^ 2) / v ^ 2) * (1 / α₀ - 1 / v))
      volume α₀ η := by
    refine ContinuousOn.intervalIntegrable ?_
    intro v hv
    have hv_pos : 0 < v := pos_of_mem_uIcc hα hη hv
    exact ((((continuous_pow 2).sub continuous_const).continuousAt.div
      ((continuous_pow 2).continuousAt) (pow_ne_zero 2 hv_pos.ne')).mul
      (continuousAt_const.sub (continuousAt_const.div continuousAt_id
        hv_pos.ne'))).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  rw [Real.log_div hα.ne' hη.ne']
  field_simp [hα.ne', hη.ne']
  ring

/-- Iterated integral evaluation
$\int_{\alpha_0}^\eta v^{-2} \int_{\alpha_0}^v \frac{s^2 - \alpha_0^2}{s^2}\,ds\,dv =
\log(\eta / \alpha_0) - \frac{\alpha_0^2}{2\eta^2} - \frac{3}{2} + \frac{2\alpha_0}{\eta}$ for
$\alpha_0, \eta > 0$. -/
theorem integral_inv_sq_mul_integral_one_sub_sq_div_sq {α₀ η : ℝ} (hα : 0 < α₀) (hη : 0 < η) :
    ∫ v in α₀..η, (v ^ 2)⁻¹ * ∫ s in α₀..v, (s ^ 2 - α₀ ^ 2) / s ^ 2 =
      Real.log (η / α₀) - α₀ ^ 2 / (2 * η ^ 2) - 3 / 2 + 2 * α₀ / η := by
  have hcongr : ∀ v ∈ Set.uIcc α₀ η,
      (v ^ 2)⁻¹ * ∫ s in α₀..v, (s ^ 2 - α₀ ^ 2) / s ^ 2 =
        (v ^ 2)⁻¹ * (v + α₀ ^ 2 / v - 2 * α₀) := by
    intro v hv
    rw [integral_one_sub_sq_div_sq hα (pos_of_mem_uIcc hα hη hv)]
  rw [intervalIntegral.integral_congr hcongr]
  let F : ℝ → ℝ := fun t ↦ Real.log t - α₀ ^ 2 / (2 * t ^ 2) + 2 * α₀ / t
  have hderiv : ∀ v ∈ Set.uIcc α₀ η,
      HasDerivAt F ((v ^ 2)⁻¹ * (v + α₀ ^ 2 / v - 2 * α₀)) v := by
    intro v hv
    have hv_pos : 0 < v := pos_of_mem_uIcc hα hη hv
    have h1 : HasDerivAt Real.log v⁻¹ v := Real.hasDerivAt_log hv_pos.ne'
    have h2 : HasDerivAt (fun t : ℝ ↦ (α₀ ^ 2 / 2) * (t ^ 2)⁻¹)
        ((α₀ ^ 2 / 2) * (-(2 * v) / (v ^ 2) ^ 2)) v :=
      (((hasDerivAt_pow 2 v).inv (pow_ne_zero 2 hv_pos.ne')).const_mul (α₀ ^ 2 / 2)).congr_deriv
        (by norm_num)
    have h3 : HasDerivAt (fun t : ℝ ↦ (2 * α₀) * t⁻¹) ((2 * α₀) * -(v ^ 2)⁻¹) v :=
      (hasDerivAt_inv hv_pos.ne').const_mul (2 * α₀)
    have hF : HasDerivAt F (v⁻¹ - (α₀ ^ 2 / 2) * (-(2 * v) / (v ^ 2) ^ 2) +
        (2 * α₀) * -(v ^ 2)⁻¹) v := by
      have hfun : (fun t : ℝ ↦ Real.log t - (α₀ ^ 2 / 2) * (t ^ 2)⁻¹ + (2 * α₀) * t⁻¹) = F := by
        ext t
        dsimp only [F]
        ring
      rw [← hfun]
      exact (h1.sub h2).add h3
    refine hF.congr_deriv ?_
    field_simp [hv_pos.ne']
    ring
  have hint : IntervalIntegrable (fun v ↦ (v ^ 2)⁻¹ * (v + α₀ ^ 2 / v - 2 * α₀))
      volume α₀ η := by
    refine ContinuousOn.intervalIntegrable ?_
    intro v hv
    have hv_pos : 0 < v := pos_of_mem_uIcc hα hη hv
    exact (((continuous_pow 2).continuousAt.inv₀ (pow_ne_zero 2 hv_pos.ne')).mul
      ((continuousAt_id.add (continuousAt_const.div continuousAt_id hv_pos.ne')).sub
        continuousAt_const)).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  rw [Real.log_div hη.ne' hα.ne']
  field_simp [hα.ne', hη.ne']
  ring

/-- Iterated inverse-square integral
$\int_{\alpha_0}^\eta v^{-2} \int_{\alpha_0}^v s^{-2}\,ds\,dv = \frac{1}{2}(1/\alpha_0 - 1/\eta)^2$
for $\alpha_0, \eta > 0$. -/
theorem integral_double_inv_sq {α₀ η : ℝ} (hα : 0 < α₀) (hη : 0 < η) :
    ∫ v in α₀..η, (v ^ 2)⁻¹ * ∫ s in α₀..v, (s ^ 2)⁻¹ = (1 / α₀ - 1 / η) ^ 2 / 2 := by
  have hcongr : ∀ v ∈ Set.uIcc α₀ η,
      (v ^ 2)⁻¹ * ∫ s in α₀..v, (s ^ 2)⁻¹ = (v ^ 2)⁻¹ * (1 / α₀ - 1 / v) := by
    intro v hv
    rw [integral_inv_sq hα (pos_of_mem_uIcc hα hη hv)]
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ v ∈ Set.uIcc α₀ η,
      HasDerivAt (fun t : ℝ ↦ (1 / α₀ - t⁻¹) ^ 2 / 2) ((v ^ 2)⁻¹ * (1 / α₀ - 1 / v)) v := by
    intro v hv
    have hv_pos : 0 < v := pos_of_mem_uIcc hα hη hv
    have hinner : HasDerivAt (fun t : ℝ ↦ 1 / α₀ - t⁻¹) (v ^ 2)⁻¹ v :=
      ((hasDerivAt_inv hv_pos.ne').const_sub (1 / α₀)).congr_deriv (by ring)
    refine (((hinner.pow 2).div_const 2)).congr_deriv ?_
    rw [one_div]
    ring
  have hint : IntervalIntegrable (fun v ↦ (v ^ 2)⁻¹ * (1 / α₀ - 1 / v)) volume α₀ η := by
    refine ContinuousOn.intervalIntegrable ?_
    intro v hv
    have hv_pos : 0 < v := pos_of_mem_uIcc hα hη hv
    exact (((continuous_pow 2).continuousAt.inv₀ (pow_ne_zero 2 hv_pos.ne')).mul
      (continuousAt_const.sub (continuousAt_const.div continuousAt_id
        hv_pos.ne'))).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [one_div]

/-- Integrability of $v \mapsto (v^2)^{-1} (1 / \xi - 1 / v)$ on $(\xi, \infty)$ for $\xi > 0$. -/
theorem integrableOn_inv_sq_mul_sub_inv {ξ : ℝ} (hξ : 0 < ξ) :
    IntegrableOn (fun v : ℝ ↦ (v ^ 2)⁻¹ * (1 / ξ - 1 / v)) (Set.Ioi ξ) := by
  refine ((integrableOn_inv_sq_Ioi hξ).const_mul (1 / ξ)).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro v hv
    have hv_pos : 0 < v := hξ.trans hv
    exact (((continuous_pow 2).continuousAt.inv₀ (pow_ne_zero 2 hv_pos.ne')).mul
      (continuousAt_const.sub (continuousAt_const.div continuousAt_id
        hv_pos.ne'))).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : ξ < v)
    have hv_pos : 0 < v := hξ.trans hv
    have hsub_nn : 0 ≤ 1 / ξ - 1 / v :=
      sub_nonneg.mpr (one_div_le_one_div_of_le hξ hv.le)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hsub_nn), mul_comm (1 / ξ)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [show (0 : ℝ) < 1 / v from one_div_pos.mpr hv_pos]

/-- Improper iterated inverse-square integral
$\int_\xi^\infty v^{-2} (1 / \xi - 1 / v)\,dv = 1 / (2\xi^2)$ for $\xi > 0$. -/
theorem integral_Ioi_inv_sq_mul_sub_inv {ξ : ℝ} (hξ : 0 < ξ) :
    ∫ v in Set.Ioi ξ, (v ^ 2)⁻¹ * (1 / ξ - 1 / v) = 1 / (2 * ξ ^ 2) := by
  have h1 : Tendsto (fun η ↦ ∫ v in ξ..η, (v ^ 2)⁻¹ * (1 / ξ - 1 / v)) atTop
      (𝓝 (∫ v in Set.Ioi ξ, (v ^ 2)⁻¹ * (1 / ξ - 1 / v))) :=
    intervalIntegral_tendsto_integral_Ioi ξ (integrableOn_inv_sq_mul_sub_inv hξ) tendsto_id
  have h_inv : Tendsto (fun η : ℝ ↦ 1 / η) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_inv_atTop_zero : Tendsto Inv.inv atTop (𝓝 (0 : ℝ)))
  have h2 : Tendsto (fun η : ℝ ↦ (1 / ξ - 1 / η) ^ 2 / 2) atTop (𝓝 ((1 / ξ - 0) ^ 2 / 2)) :=
    ((tendsto_const_nhds.sub h_inv).pow 2).div_const 2
  have h2' : Tendsto (fun η ↦ ∫ v in ξ..η, (v ^ 2)⁻¹ * (1 / ξ - 1 / v)) atTop
      (𝓝 (1 / (2 * ξ ^ 2))) := by
    have hlim : (1 / ξ - 0) ^ 2 / 2 = 1 / (2 * ξ ^ 2) := by ring
    rw [hlim] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with η hη
    have hcongr : ∀ v ∈ Set.uIcc ξ η,
        (v ^ 2)⁻¹ * (1 / ξ - 1 / v) = (v ^ 2)⁻¹ * ∫ s in ξ..v, (s ^ 2)⁻¹ := by
      intro v hv
      rw [integral_inv_sq hξ (pos_of_mem_uIcc hξ hη hv)]
    rw [intervalIntegral.integral_congr hcongr, integral_double_inv_sq hξ hη]
  exact tendsto_nhds_unique h1 h2'

/-- Gaussian interval integral upper bound
$\int_a^b e^{-c s^2}\,ds \le \sqrt{\pi} / (2\sqrt{c})$ for $c > 0$ and $0 \le a \le b$. -/
theorem integral_exp_neg_mul_sq_le {c : ℝ} (hc : 0 < c) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ s in a..b, Real.exp (-c * s ^ 2) ≤ √Real.pi / (2 * √c) := by
  have hint_Ioi : IntegrableOn (fun s : ℝ ↦ Real.exp (-c * s ^ 2)) (Set.Ioi 0) :=
    (integrable_exp_neg_mul_sq hc).integrableOn
  have h_nonneg : ∀ s : ℝ, 0 ≤ Real.exp (-c * s ^ 2) := fun s ↦ (Real.exp_pos _).le
  have h_le_Ioi : ∫ s in a..b, Real.exp (-c * s ^ 2) ≤
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-c * s ^ 2) := by
    rw [intervalIntegral.integral_of_le hab]
    exact MeasureTheory.integral_mono_measure
      (Measure.restrict_mono (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi ha)) le_rfl)
      (ae_of_all _ h_nonneg) hint_Ioi
  refine h_le_Ioi.trans_eq ?_
  rw [integral_gaussian_Ioi c, Real.sqrt_div Real.pi_pos.le]
  ring

/-- Global $1$-Lipschitz bound $|e^{-x} - e^{-y}| \le |x - y|$ for $x, y \ge 0$. -/
theorem abs_exp_neg_sub_exp_neg_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  wlog hxy : x ≤ y
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact this hy hx (le_of_not_ge hxy)
  have hdiff : 0 ≤ y - x := sub_nonneg.mpr hxy
  have hexp_le : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr hexp_le), abs_sub_comm x y, abs_of_nonneg hdiff]
  have h1 : 1 - Real.exp (-(y - x)) ≤ y - x := by linarith [Real.add_one_le_exp (-(y - x))]
  have h2 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h3 : 0 ≤ 1 - Real.exp (-(y - x)) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have h4 : Real.exp (-x) - Real.exp (-y) = Real.exp (-x) * (1 - Real.exp (-(y - x))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    congr 2
    ring
  rw [h4]
  nlinarith [(Real.exp_pos (-x)).le]

/-- Decay bound $t\,e^{-a t} \le 1 / a$ for $a > 0$ and $t \ge 0$. -/
theorem mul_exp_neg_le {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) : t * Real.exp (-a * t) ≤ 1 / a := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simpa using (one_div_pos.mpr ha).le
  · have hat_pos : 0 < a * t := mul_pos ha ht_pos
    have hat : a * t ≤ Real.exp (a * t) := by linarith [Real.add_one_le_exp (a * t)]
    have hinv : Real.exp (-a * t) ≤ (a * t)⁻¹ := by
      rw [show -a * t = -(a * t) by ring, Real.exp_neg]
      exact inv_anti₀ hat_pos hat
    refine (mul_le_mul_of_nonneg_left hinv ht_pos.le).trans_eq ?_
    field_simp [ha.ne', ht_pos.ne']

/-- Existence and uniqueness of a solution $z > a$ to $f(z) = 1$ for a continuous strictly
increasing function on $[a, \infty)$ with $f(a) < 1$ and $f(z) \to +\infty$. -/
theorem existsUnique_eq_one_of_strictMonoOn_tendsto {f : ℝ → ℝ} {a : ℝ}
    (hcont : ContinuousOn f (Set.Ici a)) (hmono : StrictMonoOn f (Set.Ici a)) (hfa : f a < 1)
    (htop : Filter.Tendsto f Filter.atTop Filter.atTop) :
    ∃! z, a < z ∧ f z = 1 := by
  obtain ⟨b, hb⟩ := (eventually_atTop.mp ((tendsto_atTop.mp htop 1).and (eventually_ge_atTop a)))
  have hab : a ≤ b := (hb b le_rfl).2
  have hfb : 1 ≤ f b := (hb b le_rfl).1
  obtain ⟨z, hz_mem, hfz⟩ := intermediate_value_Icc hab
    (hcont.mono Set.Icc_subset_Ici_self) ⟨hfa.le, hfb⟩
  have hz_gt : a < z := lt_of_le_of_ne hz_mem.1 fun h ↦ by linarith [h ▸ hfz]
  refine ⟨z, ⟨hz_gt, hfz⟩, fun y hy ↦ ?_⟩
  exact hmono.injOn hy.1.le hz_mem.1 (hy.2.trans hfz.symm)

/-- Continuity on $s$ of a parameterized contraction fixed-point map $p \mapsto \mathrm{sol}(p)$
with uniform contraction factor $K < 1$. -/
theorem continuousOn_fixedPt_of_param {P E : Type*} [TopologicalSpace P] [MetricSpace E]
    {s : Set P} {T : P → E → E} {sol : P → E} {K : ℝ≥0} (hK : K < 1)
    (hLip : ∀ p ∈ s, LipschitzWith K (T p)) (hFix : ∀ p ∈ s, Function.IsFixedPt (T p) (sol p))
    (hCont : ∀ x : E, ContinuousOn (fun p ↦ T p x) s) :
    ContinuousOn sol s := by
  intro p₀ hp₀
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hK1 : 0 < 1 - (K : ℝ) := sub_pos.mpr hK
  have hT_cont : Tendsto (fun p ↦ T p (sol p₀)) (𝓝[s] p₀) (𝓝 (sol p₀)) := by
    have h := (hCont (sol p₀) p₀ hp₀).tendsto
    rwa [(hFix p₀ hp₀).eq] at h
  have h_dist : ∀ᶠ p in 𝓝[s] p₀, dist (T p (sol p₀)) (sol p₀) < ε * (1 - (K : ℝ)) :=
    (Metric.tendsto_nhds.mp hT_cont) (ε * (1 - (K : ℝ))) (mul_pos hε hK1)
  filter_upwards [h_dist, self_mem_nhdsWithin] with p hp_dist hp
  have h_lip_p : dist (T p (sol p)) (T p (sol p₀)) ≤ (K : ℝ) * dist (sol p) (sol p₀) :=
    (hLip p hp).dist_le_mul (sol p) (sol p₀)
  have h_tri : dist (sol p) (sol p₀) ≤
      (K : ℝ) * dist (sol p) (sol p₀) + dist (T p (sol p₀)) (sol p₀) := by
    calc
      dist (sol p) (sol p₀) = dist (T p (sol p)) (sol p₀) := by rw [(hFix p hp).eq]
      _ ≤ dist (T p (sol p)) (T p (sol p₀)) + dist (T p (sol p₀)) (sol p₀) := dist_triangle _ _ _
      _ ≤ (K : ℝ) * dist (sol p) (sol p₀) + dist (T p (sol p₀)) (sol p₀) :=
        add_le_add h_lip_p le_rfl
  have h_mul : (1 - (K : ℝ)) * dist (sol p) (sol p₀) < (1 - (K : ℝ)) * ε := by linarith
  exact lt_of_mul_lt_mul_left h_mul hK1.le

/-- Continuity on $s$ of the parameterized interval integral $p \mapsto \int_a^b f(p, t)\,dt$
from joint continuity on $s \times [a, b]$. -/
theorem continuousOn_intervalIntegral_param {P E : Type*} [TopologicalSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set P} {a b : ℝ} {f : P → ℝ → E}
    (hf : ContinuousOn (fun q : P × ℝ ↦ f q.1 q.2) (s ×ˢ Set.uIcc a b)) :
    ContinuousOn (fun p ↦ ∫ t in a..b, f p t) s := by
  intro p₀ hp₀
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := ε / (2 * (|b - a| + 1))
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  have hcover : ∀ t ∈ Set.uIcc a b, ∃ U ∈ 𝓝[s] p₀, ∃ W : Set ℝ,
      IsOpen W ∧ t ∈ W ∧ ∀ p ∈ U, ∀ t' ∈ W ∩ Set.uIcc a b, dist (f p t') (f p₀ t) < δ := by
    intro t ht
    have hcont := (hf (p₀, t) ⟨hp₀, ht⟩).tendsto
    rw [nhdsWithin_prod_eq, Metric.tendsto_nhds] at hcont
    obtain ⟨U, hU, V, hV, hUV⟩ :=
      Filter.eventually_prod_iff.mp (hcont δ hδ_pos)
    obtain ⟨W₁, hW₁_nhds, hW₁⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
      (show {t' | V t'} ∈ 𝓝[Set.uIcc a b] t from hV)
    obtain ⟨W, hW_sub, hW_open, htW⟩ := mem_nhds_iff.mp hW₁_nhds
    have hWV : W ∩ Set.uIcc a b ⊆ {t' | V t'} := (Set.inter_subset_inter_left _ hW_sub).trans hW₁
    exact ⟨{p | U p}, hU, W, hW_open, htW, fun p hp t' ht' ↦ hUV hp (hWV ht')⟩
  choose U hU W hW_open htW h_close using hcover
  have hsub : Set.uIcc a b ⊆ ⋃ t : Set.uIcc a b, W t.1 t.2 := fun t ht ↦
    Set.mem_iUnion.mpr ⟨⟨t, ht⟩, htW t ht⟩
  obtain ⟨T, hT⟩ := isCompact_uIcc.elim_finite_subcover
    (fun t : Set.uIcc a b ↦ W t.1 t.2) (fun t ↦ hW_open t.1 t.2) hsub
  have hU_mem : (s ∩ ⋂ t ∈ T, U t.1 t.2) ∈ 𝓝[s] p₀ :=
    Filter.inter_mem self_mem_nhdsWithin
      ((Filter.biInter_mem (Finset.finite_toSet T)).mpr fun t _ ↦ hU t.1 t.2)
  have h_slice : ∀ p ∈ s, IntervalIntegrable (f p) volume a b := fun p hp ↦
    (hf.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht ↦ ⟨hp, ht⟩).intervalIntegrable
  filter_upwards [hU_mem] with p ⟨hp, hpU⟩
  have hpt_dist : ∀ t' ∈ Set.uIcc a b, ‖f p t' - f p₀ t'‖ ≤ 2 * δ := by
    intro t' ht'
    obtain ⟨t, htT, ht'W⟩ := Set.mem_iUnion₂.mp (hT ht')
    have hpU_t : p ∈ U t.1 t.2 := Set.mem_iInter₂.mp hpU t htT
    have hp₀U_t : p₀ ∈ U t.1 t.2 := mem_of_mem_nhdsWithin hp₀ (hU t.1 t.2)
    have h1 := h_close t.1 t.2 p hpU_t t' ⟨ht'W, ht'⟩
    have h2 := h_close t.1 t.2 p₀ hp₀U_t t' ⟨ht'W, ht'⟩
    rw [← dist_eq_norm]
    exact (dist_triangle_right (f p t') (f p₀ t') (f p₀ t.1)).trans (by linarith)
  rw [dist_eq_norm, ← intervalIntegral.integral_sub (h_slice p hp) (h_slice p₀ hp₀)]
  have hnorm_le : ‖∫ t in a..b, (f p t - f p₀ t)‖ ≤ (2 * δ) * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦
      hpt_dist t (Set.uIoc_subset_uIcc ht)
  have h_strict : (2 * δ) * |b - a| < ε := by
    have hden : 0 < |b - a| + 1 := by positivity
    rw [show 2 * δ * |b - a| = ε * (|b - a| / (|b - a| + 1)) by
      dsimp only [δ]; field_simp [hden.ne']]
    exact mul_lt_of_lt_one_right hε ((div_lt_one hden).mpr (by linarith))
  exact hnorm_le.trans_lt h_strict

/-- Dominated-convergence continuity on $s$ of a parameterized improper integral
$p \mapsto \int_c^\infty f(p, t)\,dt$. -/
theorem continuousOn_integral_Ioi_param {P E : Type*} [TopologicalSpace P]
    [FirstCountableTopology P] [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set P} {c : ℝ}
    {f : P → ℝ → E} {bound : ℝ → ℝ}
    (hf_meas : ∀ p ∈ s, AEStronglyMeasurable (f p) (volume.restrict (Set.Ioi c)))
    (hf_bound : ∀ p ∈ s, ∀ᵐ t ∂(volume.restrict (Set.Ioi c)), ‖f p t‖ ≤ bound t)
    (hbound_int : IntegrableOn bound (Set.Ioi c))
    (hf_cont : ∀ p₀ ∈ s,
      ∀ᵐ t ∂(volume.restrict (Set.Ioi c)), ContinuousWithinAt (fun p ↦ f p t) s p₀) :
    ContinuousOn (fun p ↦ ∫ t in Set.Ioi c, f p t) s := by
  intro p₀ hp₀
  exact MeasureTheory.continuousWithinAt_of_dominated
    (eventually_of_mem self_mem_nhdsWithin hf_meas)
    (eventually_of_mem self_mem_nhdsWithin hf_bound)
    hbound_int (hf_cont p₀ hp₀)

end StefanJoule
end Papers.arxiv_2311_03165

end
