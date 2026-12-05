module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max-Olivier Hongler, Daniele Rinaldo,
   "Skew-Normal Diffusions", arXiv:2301.09225 (v4), https://arxiv.org/abs/2301.09225. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexErfi
public import PaperLib.Probability.Diffusion.DoobTransform
public import PaperLib.Probability.Distributions.ExtendedSkewNormal
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Imaginary Error Function Doob Change of Measure (v4 Remark 2 and Appendix B)

This module formalizes Section 2, Remark 2, and Appendix B (Eqs. (54)–(58)) of Hongler and Rinaldo,
*Skew-Normal Diffusions* (`arXiv:2301.09225` v4, 2025), under standard Lean axioms.

## Main declarations

- **Doob $h$-transform via `Real.erfi` (Eqs. (54)–(55))**: `erfiDoobH`,
  `erfiDoobH_eq_complex`, `erfiDoobH_pos`, `backwardDiffusionOp_erfiDoobH_eq_zero`,
  `erfi_hasSum_gamma`.
- **Drift, transition density, KFE, normalization, and weak Dirac limit (Eq. (56))**:
  `erfiDrift`, `erfiDrift_eq`, `erfiTPD`, `erfiTPD_kfe`, `erfiTPD_kfe_of_nonneg`,
  `integral_gaussianPDFReal_mul_erfiDoobH`, `integral_erfiTPD_eq_one`,
  `integral_erfiTPD_eq_one_of_nonneg`, `tendsto_integral_erfiTPD_nhdsGT`,
  `tendsto_integral_erfiTPD_nhdsGT_of_nonneg`.
- **Large-$x$ asymptotics (Eqs. (57)–(58))**:
  `tendsto_erfi_div_exp_sq_div_sqrt_pi_mul`, `tendsto_erfiTPD_asymp_ratio`,
  `tendsto_erfiTPD_asymp_ratio_of_nonneg`, `tendsto_erfiTPD_asymp_ratio_zero`.
- **Verified Appendix B counterexamples**: `erfiTPD_neg_witness`, `integral_Ioi_erfiTPD_lt_one`,
  `integral_Ioi_erfiTPD_ne_one`, `literalErfiSeries_ne`, `literalErfiAsymp_ne`,
  `tendsto_literalAsyb_zero_ratio`, `literalErfiAsyb_zero_ne`, `tendsto_literalAsyb_pos_atTop`,
  and `literalErfiAsyb_pos_ne`.

## Formalization notes (v4 Appendix B)

1. In Eq. (55), the confluent hypergeometric series for $\mathrm{Erfi}(x)$ requires
   $n!$ rather than $2n!$ (`erfi_hasSum_gamma`, `literalErfiSeries_ne`).
2. In Eq. (56), `erfiTPD T x₀ t x` integrates to $1$ over $\mathbb{R}$ whenever
   `erfiDoobH T 0 x₀ ≠ 0` (`integral_erfiTPD_eq_one`), becomes strictly negative at
   $x = -\sqrt{2(T + t)}$ (`erfiTPD_neg_witness`), and fails to integrate to $1$ on
   $(0, \infty)$ (`integral_Ioi_erfiTPD_lt_one`, with $\int_0^\infty \tilde{p}_T(0,0\mid x,T)\,dx
   \le \frac{1}{2} + \frac{\sqrt{2}}{\pi} < 1$).
3. In Eq. (57), $\mathrm{Erfi}(x) \sim e^{x^2}/(\sqrt{\pi} x)$ rather than $e^x/(2x)$
   (`tendsto_erfi_div_exp_sq_div_sqrt_pi_mul`, `literalErfiAsymp_ne`), and for arbitrary $x_0$ with
   $h(0, x_0) \ne 0$, the leading positive-tail asymptotic of Eq. (58) carries prefactor
   $\sqrt{T + t}/(\pi\sqrt{t}\,x\,h(0, x_0))$ and exponent
   $-Tx^2/(2t(T+t)) + x_0 x/t - x_0^2/(2t)$ (`tendsto_erfiTPD_asymp_ratio`), so literal
   Eq. (58) disagrees by a constant factor $(\pi\sqrt{2t})^{-1}$ at $x_0 = 0$
   (`literalErfiAsyb_zero_ne`) and diverges exponentially for $x_0 > 0$
   (`tendsto_literalAsyb_pos_atTop`, `literalErfiAsyb_pos_ne`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology Nat

namespace Papers.arxiv_2301_09225

/-! ### Section 1: `erfiDoobH`, complex identity, backward heat equation, and Gamma series -/

section ErfiDoobHAndSeries

/-- Doob $h$-transform harmonic function
$h(t, x) = 1 + \mathrm{Erfi}\bigl(x / \sqrt{2(T + t)}\bigr)$ from v4 Appendix B. -/
@[expose] def erfiDoobH (T t x : ℝ) : ℝ :=
  1 + Real.erfi (x / Real.sqrt (2 * (T + t)))

/-- Definitional formula for `erfiDoobH`. -/
theorem erfiDoobH_def (T t x : ℝ) :
    erfiDoobH T t x = 1 + Real.erfi (x / Real.sqrt (2 * (T + t))) :=
  rfl

/-- Complex-axis identity Eq. (54):
$1 + \mathrm{Erfi}(u) = 1 - i\,\mathrm{Erf}(i u)$ for $u = x / \sqrt{2(T + t)}$ with $T + t > 0$. -/
theorem erfiDoobH_eq_complex {T t : ℝ} (hTt : 0 < T + t) (x : ℝ) :
    (erfiDoobH T t x : ℂ) =
      1 - Complex.I * Complex.erf (Complex.I * (x / Real.sqrt (2 * (T + t)) : ℂ)) := by
  have hsq : Real.sqrt (2 * (T + t)) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hdiv : ((x / Real.sqrt (2 * (T + t)) : ℝ) : ℂ) =
      (x : ℂ) / (Real.sqrt (2 * (T + t)) : ℂ) := by
    rw [eq_div_iff (Complex.ofReal_ne_zero.mpr hsq), ← Complex.ofReal_mul, div_mul_cancel₀ _ hsq]
  rw [erfiDoobH_def, Complex.ofReal_add, Complex.ofReal_one, ← Complex.erfi_ofReal,
    Complex.erfi_def, hdiv]
  ring

/-- Strict positivity of `erfiDoobH T t x` for all $x \ge 0$. -/
theorem erfiDoobH_pos {T t x : ℝ} (hx : 0 ≤ x) : 0 < erfiDoobH T t x := by
  rw [erfiDoobH_def]
  have hnn : 0 ≤ Real.erfi (x / Real.sqrt (2 * (T + t))) :=
    Real.erfi_nonneg (div_nonneg hx (Real.sqrt_nonneg (2 * (T + t))))
  linarith

/-- Nonvanishing of `erfiDoobH T t x` for all $x \ge 0$. -/
theorem erfiDoobH_ne_zero_of_nonneg {T t x : ℝ} (hx : 0 ≤ x) : erfiDoobH T t x ≠ 0 :=
  (erfiDoobH_pos hx).ne'

private lemma hasDerivAt_erfiDoobH_time {T t : ℝ} (hTt : 0 < T + t) (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ erfiDoobH T s x)
      (-(x / ((T + t) * Real.sqrt (2 * (T + t)) * Real.sqrt Real.pi)) *
        Real.exp (x ^ 2 / (2 * (T + t)))) t := by
  have hpos : 0 < 2 * (T + t) := by positivity
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * (T + s)) 2 t := by
    simpa using ((hasDerivAt_const t T).add (hasDerivAt_id' t)).const_mul 2
  have hr : HasDerivAt (fun s : ℝ ↦ x / Real.sqrt (2 * (T + s)))
      (-x / (2 * (T + t) * Real.sqrt (2 * (T + t)))) t := by
    refine ((hasDerivAt_const t x).div (hlin.sqrt hpos.ne')
      (Real.sqrt_pos.mpr hpos).ne').congr_deriv ?_
    field_simp [(Real.sqrt_pos.mpr hpos).ne', hpos.ne']
    rw [Real.sq_sqrt hpos.le]; ring
  refine (((Real.hasDerivAt_erfi _).comp t hr).const_add 1).congr_deriv ?_
  rw [div_pow, Real.sq_sqrt hpos.le]
  field_simp [(Real.sqrt_pos.mpr hpos).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne', hTt.ne']

private lemma hasDerivAt_erfiDoobH_space {T t : ℝ} (hTt : 0 < T + t) (x : ℝ) :
    HasDerivAt (erfiDoobH T t)
      (2 / Real.sqrt (2 * Real.pi * (T + t)) * Real.exp (x ^ 2 / (2 * (T + t)))) x := by
  have hpos : 0 < 2 * (T + t) := by positivity
  have hr : HasDerivAt (fun y : ℝ ↦ y / Real.sqrt (2 * (T + t)))
      (Real.sqrt (2 * (T + t)))⁻¹ x :=
    ((hasDerivAt_id' x).div_const (Real.sqrt (2 * (T + t)))).congr_deriv
      (by simp [div_eq_mul_inv])
  refine (((Real.hasDerivAt_erfi _).comp x hr).const_add 1).congr_deriv ?_
  rw [div_pow, Real.sq_sqrt hpos.le,
    show 2 * Real.pi * (T + t) = Real.pi * (2 * (T + t)) by ring, Real.sqrt_mul Real.pi_pos.le]
  field_simp [(Real.sqrt_pos.mpr hpos).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']

private lemma hasDerivAt_deriv_erfiDoobH_space {T t : ℝ} (hTt : 0 < T + t) (x : ℝ) :
    HasDerivAt (deriv (erfiDoobH T t))
      (2 * x / ((T + t) * Real.sqrt (2 * (T + t)) * Real.sqrt Real.pi) *
        Real.exp (x ^ 2 / (2 * (T + t)))) x := by
  have hpos : 0 < 2 * (T + t) := by positivity
  rw [show deriv (erfiDoobH T t) = fun y ↦
      2 / Real.sqrt (2 * Real.pi * (T + t)) * Real.exp (y ^ 2 / (2 * (T + t))) from
    funext fun y ↦ (hasDerivAt_erfiDoobH_space hTt y).deriv]
  have he : HasDerivAt (fun y : ℝ ↦ Real.exp (y ^ 2 / (2 * (T + t))))
      (Real.exp (x ^ 2 / (2 * (T + t))) * (2 * x / (2 * (T + t)))) x :=
    ((hasDerivAt_pow 2 x).div_const (2 * (T + t))).exp.congr_deriv (by ring)
  refine (he.const_mul (2 / Real.sqrt (2 * Real.pi * (T + t)))).congr_deriv ?_
  rw [show 2 * Real.pi * (T + t) = Real.pi * (2 * (T + t)) by ring, Real.sqrt_mul Real.pi_pos.le]
  field_simp [(Real.sqrt_pos.mpr hpos).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne', hTt.ne']

/-- Backward heat equation Eq. (54): `erfiDoobH T` satisfies
$\partial_t h + \frac{1}{2} \partial_{xx} h = 0$ for all $T + t > 0$ and $x \in \mathbb{R}$. -/
theorem backwardDiffusionOp_erfiDoobH_eq_zero {T t : ℝ} (hTt : 0 < T + t) (x : ℝ) :
    backwardDiffusionOp (fun _ _ ↦ 0) (fun _ _ ↦ 1) (erfiDoobH T) t x = 0 := by
  rw [backwardDiffusionOp_apply, (hasDerivAt_erfiDoobH_time hTt x).deriv,
    (hasDerivAt_deriv_erfiDoobH_space hTt x).deriv, zero_mul, add_zero, mul_one]; ring

/-- Repaired confluent hypergeometric series Eq. (55) for `Real.erfi` (with `n!`
in place of the source typo `2n!`). -/
theorem erfi_hasSum_gamma (x : ℝ) :
    HasSum (fun n : ℕ ↦ (2 * x / Real.sqrt Real.pi) *
      ((Real.Gamma (1 / 2 + n) * Real.Gamma (3 / 2)) /
        (Real.Gamma (3 / 2 + n) * Real.Gamma (1 / 2))) *
      (x ^ (2 * n) / (n ! : ℝ))) (Real.erfi x) := by
  refine (Real.hasSum_erfi x).congr_fun fun n ↦ ?_
  have hG0 : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hGn : Real.Gamma (1 / 2 + (n : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG3 : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.Gamma (1 / 2) := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have hG3n : Real.Gamma (3 / 2 + (n : ℝ)) = (1 / 2 + n) * Real.Gamma (1 / 2 + n) := by
    rw [show (3 / 2 : ℝ) + n = (1 / 2 + n) + 1 by ring, Real.Gamma_add_one (by positivity)]
  rw [hG3, hG3n, pow_succ]
  field_simp [hG0, hGn, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n),
    (by positivity : (2 * (n : ℝ) + 1) ≠ 0)]
  ring

end ErfiDoobHAndSeries

/-! ### Section 2: Drift, transition density Eq. (56), and Fokker–Planck PDE -/

section DriftTPDAndKFE

/-- Doob $h$-transformed drift $\tilde{\mu}(t, x) = \partial_x \log h(t, x)$ associated with
`erfiDoobH`. -/
@[expose] def erfiDrift (T t x : ℝ) : ℝ :=
  deriv (fun y ↦ Real.log (erfiDoobH T t y)) x

/-- Definitional formula for `erfiDrift`. -/
theorem erfiDrift_def (T t x : ℝ) :
    erfiDrift T t x = deriv (fun y ↦ Real.log (erfiDoobH T t y)) x := rfl

/-- `HasDerivAt` form of the log-gradient of `erfiDoobH`. -/
theorem hasDerivAt_log_erfiDoobH {T t x : ℝ} (hTt : 0 < T + t) (hH : erfiDoobH T t x ≠ 0) :
    HasDerivAt (fun y ↦ Real.log (erfiDoobH T t y))
      (2 / Real.sqrt (2 * Real.pi * (T + t)) * Real.exp (x ^ 2 / (2 * (T + t))) /
        erfiDoobH T t x) x :=
  (hasDerivAt_erfiDoobH_space hTt x).log hH

/-- Explicit drift formula whenever `erfiDoobH T t x ≠ 0` and `0 < T + t`. -/
theorem erfiDrift_eq {T t x : ℝ} (hTt : 0 < T + t) (hH : erfiDoobH T t x ≠ 0) :
    erfiDrift T t x = 2 / Real.sqrt (2 * Real.pi * (T + t)) *
      Real.exp (x ^ 2 / (2 * (T + t))) / erfiDoobH T t x :=
  (hasDerivAt_log_erfiDoobH hTt hH).deriv

/-- Explicit drift formula on the nonnegative half-line $x \ge 0$. -/
theorem erfiDrift_eq_of_nonneg {T t x : ℝ} (hTt : 0 < T + t) (hx : 0 ≤ x) :
    erfiDrift T t x = 2 / Real.sqrt (2 * Real.pi * (T + t)) *
      Real.exp (x ^ 2 / (2 * (T + t))) / erfiDoobH T t x :=
  erfiDrift_eq hTt (erfiDoobH_ne_zero_of_nonneg hx)

/-- Candidate transition probability density Eq. (56) from v4 Appendix B:
$\tilde{p}_T(x_0, 0 \mid x, t) = \phi_{x_0, t}(x)\, h(t, x) / h(0, x_0)$. -/
@[expose] def erfiTPD (T x₀ t x : ℝ) : ℝ :=
  gaussianPDFReal x₀ t.toNNReal x * (erfiDoobH T t x / erfiDoobH T 0 x₀)

/-- Definitional formula for `erfiTPD`. -/
theorem erfiTPD_def (T x₀ t x : ℝ) :
    erfiTPD T x₀ t x =
      gaussianPDFReal x₀ t.toNNReal x * (erfiDoobH T t x / erfiDoobH T 0 x₀) := rfl

/-- Nonnegativity of `erfiTPD` when $x_0 \ge 0$ and $x \ge 0$. -/
theorem erfiTPD_nonneg_of_nonneg {T x₀ t x : ℝ} (hx0 : 0 ≤ x₀) (hx : 0 ≤ x) :
    0 ≤ erfiTPD T x₀ t x :=
  mul_nonneg (gaussianPDFReal_nonneg _ _ _)
    (div_nonneg (erfiDoobH_pos hx).le (erfiDoobH_pos hx0).le)

private lemma hasDerivAt_gaussianPDFReal_time (x₀ : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s ↦ gaussianPDFReal x₀ s.toNNReal x)
      (((x - x₀) ^ 2 / (2 * t ^ 2) - 1 / (2 * t)) * gaussianPDFReal x₀ t.toNNReal x) t := by
  let p₀ : ℝ → ℝ := fun s ↦ (Real.sqrt (2 * Real.pi * s))⁻¹ * Real.exp ((-(x - x₀) ^ 2 / 2) * s⁻¹)
  have h2πt : 0 < 2 * Real.pi * t := by positivity
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id' t).const_mul (2 * Real.pi)
  have hcinv : HasDerivAt (fun s ↦ (Real.sqrt (2 * Real.pi * s))⁻¹)
      (-(1 / (2 * t)) * (Real.sqrt (2 * Real.pi * t))⁻¹) t := by
    refine ((hlin.sqrt h2πt.ne').inv (Real.sqrt_pos.mpr h2πt).ne').congr_deriv ?_
    field_simp [(Real.sqrt_pos.mpr h2πt).ne']; rw [Real.sq_sqrt h2πt.le]
  have hp₀ : HasDerivAt p₀ (((x - x₀) ^ 2 / (2 * t ^ 2) - 1 / (2 * t)) * p₀ t) t :=
    (hcinv.mul ((hasDerivAt_inv ht.ne').const_mul (-(x - x₀) ^ 2 / 2)).exp).congr_deriv
      (by dsimp only [p₀]; field_simp [ht.ne']; ring)
  rw [show p₀ t = gaussianPDFReal x₀ t.toNNReal x from by
    simp only [p₀, gaussianPDFReal_def, Real.coe_toNNReal t ht.le]; congr 2; ring] at hp₀
  refine hp₀.congr_of_eventuallyEq ((eventually_gt_nhds ht).mono fun s hs ↦ ?_)
  simp only [p₀, gaussianPDFReal_def, Real.coe_toNNReal s hs.le]; congr 2; ring

private lemma hasDerivAt_deriv_gaussianPDFReal_space (x₀ : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (deriv (gaussianPDFReal x₀ t.toNNReal))
      (((x - x₀) ^ 2 / t ^ 2 - 1 / t) * gaussianPDFReal x₀ t.toNNReal x) x := by
  have ht_coe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.le
  rw [show deriv (gaussianPDFReal x₀ t.toNNReal) = fun y ↦ -((y - x₀) / t) *
      gaussianPDFReal x₀ t.toNNReal y from funext fun y ↦ by
    simpa only [ht_coe, neg_div] using
      (TauCeti.Probability.hasDerivAt_gaussianPDFReal x₀ t.toNNReal y).deriv]
  have h1 : HasDerivAt (fun y : ℝ ↦ -((y - x₀) / t)) (-(1 / t)) x :=
    (((hasDerivAt_id' x).sub_const x₀).div_const t).fun_neg.congr_deriv (by ring)
  have h2 : HasDerivAt (gaussianPDFReal x₀ t.toNNReal)
      (-((x - x₀) / t) * gaussianPDFReal x₀ t.toNNReal x) x := by
    simpa only [ht_coe,
      neg_div] using TauCeti.Probability.hasDerivAt_gaussianPDFReal x₀ t.toNNReal x
  refine (h1.mul h2).congr_deriv ?_
  field_simp [ht.ne']; ring

private lemma kolmogorovForwardUnitOp_const_mul {μ q : ℝ → ℝ → ℝ} {t x : ℝ} (c : ℝ)
    (hqt : DifferentiableAt ℝ (fun s ↦ q s x) t)
    (hq_flux : DifferentiableAt ℝ (fun y ↦ μ t y * q t y) x)
    (hqx_d2 : DifferentiableAt ℝ (deriv (q t)) x)
    (hq_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (q t) y)
    (hq_kfe : kolmogorovForwardUnitOp μ q t x = 0) :
    kolmogorovForwardUnitOp μ (fun s y ↦ c * q s y) t x = 0 := by
  have ht_eq : deriv (fun s ↦ c * q s x) t = c * deriv (fun s ↦ q s x) t := by
    simpa only [mul_comm] using (hqt.hasDerivAt.const_mul c).deriv
  have hflux_eq : deriv (fun y ↦ μ t y * (c * q t y)) x = c * deriv (fun y ↦ μ t y * q t y) x := by
    rw [show (fun y ↦ μ t y * (c * q t y)) = fun y ↦ c * (μ t y * q t y) from
      funext fun y ↦ by ring]
    exact (hq_flux.hasDerivAt.const_mul c).deriv
  have hd1 : deriv (fun y ↦ c * q t y) =ᶠ[𝓝 x] fun y ↦ c * deriv (q t) y :=
    hq_nhds.mono fun _ hy ↦ (hy.hasDerivAt.const_mul c).deriv
  rw [kolmogorovForwardUnitOp_apply, ht_eq, hflux_eq, hd1.deriv_eq,
    (hqx_d2.hasDerivAt.const_mul c).deriv]
  rw [kolmogorovForwardUnitOp_apply] at hq_kfe
  linear_combination c * hq_kfe

/-- Fokker–Planck equation for `erfiTPD`: for $T > 0$, $t > 0$, $x_0 \ge 0$, and any $x$ with
`erfiDoobH T t x ≠ 0`, `erfiTPD T x₀` solves the unit-diffusivity Kolmogorov forward equation with
drift `erfiDrift T`. -/
theorem erfiTPD_kfe {T t x₀ x : ℝ} (hT : 0 < T) (ht : 0 < t)
    (hx0 : 0 ≤ x₀) (hH : erfiDoobH T t x ≠ 0) :
    kolmogorovForwardUnitOp (erfiDrift T) (erfiTPD T x₀) t x = 0 := by
  have hTt : 0 < T + t := by linarith
  have hH0 : erfiDoobH T 0 x₀ ≠ 0 := (erfiDoobH_pos hx0).ne'
  have hpx : HasDerivAt (fun y ↦ gaussianPDFReal x₀ t.toNNReal y)
      (-((x - x₀) / t) * gaussianPDFReal x₀ t.toNNReal x) x := by
    simpa only [Real.coe_toNNReal t ht.le, neg_div] using
      TauCeti.Probability.hasDerivAt_gaussianPDFReal x₀ t.toNNReal x
  have hpt := hasDerivAt_gaussianPDFReal_time x₀ ht x
  have hht := hasDerivAt_erfiDoobH_time hTt x
  have hhx := hasDerivAt_erfiDoobH_space hTt x
  have hpxx := hasDerivAt_deriv_gaussianPDFReal_space x₀ ht x
  have hhxx := hasDerivAt_deriv_erfiDoobH_space hTt x
  have hp_kfe : kolmogorovForwardUnitOp (fun _ _ ↦ 0)
      (fun s y ↦ gaussianPDFReal x₀ s.toNNReal y) t x = 0 := by
    rw [kolmogorovForwardUnitOp_apply, hpt.deriv,
      show deriv (fun y ↦ (0 : ℝ) * gaussianPDFReal x₀ t.toNNReal y) x = 0 from by simp,
      hpxx.deriv]; ring
  have hp_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ gaussianPDFReal x₀ t.toNNReal z) y :=
    Eventually.of_forall fun y ↦
      (TauCeti.Probability.hasDerivAt_gaussianPDFReal x₀ t.toNNReal y).differentiableAt
  have hh_nhds : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (erfiDoobH T t) y :=
    Eventually.of_forall fun y ↦ (hasDerivAt_erfiDoobH_space hTt y).differentiableAt
  have hmul_drift :
      kolmogorovForwardUnitOp (erfiDrift T)
        (fun s y ↦ gaussianPDFReal x₀ s.toNNReal y * erfiDoobH T s y) t x = 0 := by
    have hmul := kolmogorovForwardUnitOp_mul_eq_zero hpt hht hpx hhx hpxx hhxx hp_nhds hh_nhds
      (hasDerivAt_const x (0 : ℝ)) hH hp_kfe (backwardDiffusionOp_erfiDoobH_eq_zero hTt x)
    rwa [show (fun s y ↦ (0 : ℝ) + deriv (fun z ↦ Real.log (erfiDoobH T s z)) y) = erfiDrift T from
      funext fun s ↦ funext fun y ↦ by rw [zero_add, erfiDrift_def]] at hmul
  have hflux_eq :
      (fun y ↦ erfiDrift T t y * (gaussianPDFReal x₀ t.toNNReal y * erfiDoobH T t y)) =ᶠ[𝓝 x]
        fun y ↦ gaussianPDFReal x₀ t.toNNReal y * deriv (erfiDoobH T t) y := by
    filter_upwards [hh_nhds, hhx.continuousAt.eventually_ne hH] with y hyh hy_ne
    rw [erfiDrift_def, (hyh.hasDerivAt.log hy_ne).deriv]; field_simp [hy_ne]
  have hprod_d1 : deriv (fun z ↦ gaussianPDFReal x₀ t.toNNReal z * erfiDoobH T t z) =ᶠ[𝓝 x]
      fun y ↦ deriv (gaussianPDFReal x₀ t.toNNReal) y * erfiDoobH T t y +
        gaussianPDFReal x₀ t.toNNReal y * deriv (erfiDoobH T t) y :=
    hp_nhds.mp (hh_nhds.mono fun _ hyh hyp ↦ deriv_fun_mul hyp hyh)
  have hconst := kolmogorovForwardUnitOp_const_mul (erfiDoobH T 0 x₀)⁻¹
    (hpt.mul hht).differentiableAt
    (DifferentiableAt.congr_of_eventuallyEq
      (hpx.differentiableAt.mul hhxx.differentiableAt) hflux_eq)
    (DifferentiableAt.congr_of_eventuallyEq
      ((hpxx.differentiableAt.mul hhx.differentiableAt).add
        (hpx.differentiableAt.mul hhxx.differentiableAt)) hprod_d1)
    (hp_nhds.mp (hh_nhds.mono fun _ hyh hyp ↦ hyp.mul hyh)) hmul_drift
  rwa [show (fun s y ↦ (erfiDoobH T 0 x₀)⁻¹ *
      (gaussianPDFReal x₀ s.toNNReal y * erfiDoobH T s y)) = erfiTPD T x₀ from
    funext fun s ↦ funext fun y ↦ by rw [erfiTPD_def]; field_simp [hH0]] at hconst

/-- Fokker–Planck equation for `erfiTPD` on the nonnegative quadrant $x_0 \ge 0$, $x \ge 0$. -/
theorem erfiTPD_kfe_of_nonneg {T t x₀ x : ℝ} (hT : 0 < T) (ht : 0 < t)
    (hx0 : 0 ≤ x₀) (hx : 0 ≤ x) :
    kolmogorovForwardUnitOp (erfiDrift T) (erfiTPD T x₀) t x = 0 :=
  erfiTPD_kfe hT ht hx0 (erfiDoobH_ne_zero_of_nonneg hx)

end DriftTPDAndKFE

/-! ### Section 3: Exact unit normalization and weak Dirac initial-condition limit -/

section NormalizationAndWeakDirac

private lemma real_erfi_eq_integral_segment (u : ℝ) :
    Real.erfi u = (2 / Real.sqrt Real.pi) *
      ∫ s in (0 : ℝ)..1, u * Real.exp (s ^ 2 * u ^ 2) := by
  have hscale : u * ∫ s in (0 : ℝ)..1, Real.exp ((u * s) ^ 2) =
      ∫ y in (0 : ℝ)..u, Real.exp (y ^ 2) := by
    by_cases hu : u = 0
    · simp [hu]
    · simpa [smul_eq_mul, mul_zero, mul_one] using intervalIntegral.smul_integral_comp_mul_left
        (fun y : ℝ ↦ Real.exp (y ^ 2)) u (a := 0) (b := 1)
  rw [Real.erfi_def, ← hscale, ← intervalIntegral.integral_const_mul]
  congr 1; exact intervalIntegral.integral_congr fun s _ ↦ by ring_nf

private lemma abs_le_inv_two_sqrt_mul_exp {a : ℝ} (ha : 0 < a) (u : ℝ) :
    |u| ≤ (2 * Real.sqrt a)⁻¹ * Real.exp (a * u ^ 2) := by
  have h1 : 2 * Real.sqrt a * |u| ≤ 1 + a * u ^ 2 := by
    have ha2 : (Real.sqrt a * |u|) ^ 2 = a * u ^ 2 := by rw [mul_pow, Real.sq_sqrt ha.le, sq_abs]
    linarith [sq_nonneg (Real.sqrt a * |u| - 1)]
  rw [inv_mul_eq_div, le_div_iff₀' (by positivity)]
  linarith [Real.add_one_le_exp (a * u ^ 2)]

private lemma exp_neg_quad_eq_mul_gaussianPDFReal {a b c : ℝ} (ha : 0 < a) (x : ℝ) :
    let v : ℝ≥0 := ⟨(2 * a)⁻¹, by positivity⟩
    Real.exp (-a * x ^ 2 + b * x + c) =
      Real.sqrt (2 * Real.pi * (v : ℝ)) * Real.exp (c + b ^ 2 / (4 * a)) *
        gaussianPDFReal (b / (2 * a)) v x := by
  intro v
  have hv_coe : (v : ℝ) = (2 * a)⁻¹ := rfl
  rw [gaussianPDFReal_def, hv_coe, show -a * x ^ 2 + b * x + c =
      -(x - b / (2 * a)) ^ 2 / (2 * (2 * a)⁻¹) + (c + b ^ 2 / (4 * a)) by
    field_simp [ha.ne']; ring, Real.exp_add]
  field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * (2 * a)⁻¹)).ne']

private lemma integrable_exp_neg_quad {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (-a * x ^ 2 + b * x + c)) := by
  let v : ℝ≥0 := ⟨(2 * a)⁻¹, by positivity⟩
  exact ((integrable_gaussianPDFReal (b / (2 * a)) v).const_mul _).congr
    (ae_of_all _ fun x ↦ (exp_neg_quad_eq_mul_gaussianPDFReal ha x).symm)

private lemma integral_id_mul_exp_neg_quad {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    ∫ x : ℝ, x * Real.exp (-a * x ^ 2 + b * x + c) =
      (b / (2 * a)) * Real.sqrt (Real.pi / a) * Real.exp (c + b ^ 2 / (4 * a)) := by
  let v : ℝ≥0 := ⟨(2 * a)⁻¹, by positivity⟩
  let μ : ℝ := b / (2 * a)
  have hv_coe : (v : ℝ) = (2 * a)⁻¹ := rfl
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (by rw [hv_coe]; positivity)
  have heq : (fun x : ℝ ↦ x * Real.exp (-a * x ^ 2 + b * x + c)) = fun x ↦
      (Real.sqrt (2 * Real.pi * (v : ℝ)) * Real.exp (c + b ^ 2 / (4 * a))) *
        (x * gaussianPDFReal μ v x) := funext fun x ↦ by
    rw [exp_neg_quad_eq_mul_gaussianPDFReal ha x]; ring
  have hid : ∫ x : ℝ, x * gaussianPDFReal μ v x = μ := by
    rw [show (fun x : ℝ ↦ x * gaussianPDFReal μ v x) = fun x ↦ gaussianPDFReal μ v x • x from
      funext fun _ ↦ by simp [mul_comm], ← integral_gaussianReal_eq_integral_smul hv,
      integral_id_gaussianReal]
  rw [heq, integral_const_mul, hid, show 2 * Real.pi * (v : ℝ) = Real.pi / a by
    rw [hv_coe]; field_simp [ha.ne']]
  dsimp only [μ]; ring

private lemma abs_erfi_le_two_div_sqrt_pi_mul_abs_mul_exp (u : ℝ) :
    |Real.erfi u| ≤ 2 / Real.sqrt Real.pi * |u| * Real.exp (u ^ 2) := by
  have h := Complex.norm_erfi_le (u : ℂ)
  simp only [Complex.erfi_ofReal, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re,
    Complex.ofReal_im, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    max_eq_left (sq_nonneg u)] at h
  exact h

private lemma gaussianPDFReal_mul_abs_div_mul_exp_le {T t : ℝ} (hT : 0 < T) (ht : 0 < t)
    (x₀ x : ℝ) {s : ℝ} (hs : s ≤ 1) :
    let a : ℝ := T / (4 * t * (T + t))
    let C : ℝ := (Real.sqrt (2 * Real.pi * t))⁻¹ * (Real.sqrt (2 * (T + t)))⁻¹ *
      (2 * Real.sqrt a)⁻¹
    gaussianPDFReal x₀ t.toNNReal x * (|x| / Real.sqrt (2 * (T + t)) *
        Real.exp (s * (x / Real.sqrt (2 * (T + t))) ^ 2)) ≤
      C * Real.exp (-a * x ^ 2 + (x₀ / t) * x + (-x₀ ^ 2 / (2 * t))) := by
  intro a C
  have hTt : 0 < T + t := by linarith
  have ha : 0 < a := by positivity
  have hux := abs_le_inv_two_sqrt_mul_exp ha x
  rw [gaussianPDFReal_def, Real.coe_toNNReal t ht.le, div_pow, Real.sq_sqrt (by positivity)]
  have hquad : -(x - x₀) ^ 2 / (2 * t) + x ^ 2 / (2 * (T + t)) + a * x ^ 2 =
      -a * x ^ 2 + (x₀ / t) * x + (-x₀ ^ 2 / (2 * t)) := by
    dsimp only [a]; field_simp [ht.ne', hTt.ne']; ring
  calc _ ≤ (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(x - x₀) ^ 2 / (2 * t)) *
          ((2 * Real.sqrt a)⁻¹ * Real.exp (a * x ^ 2) / Real.sqrt (2 * (T + t)) *
            Real.exp (1 * (x ^ 2 / (2 * (T + t))))) := by
        gcongr
    _ = C * Real.exp (-a * x ^ 2 + (x₀ / t) * x + (-x₀ ^ 2 / (2 * t))) := by
        dsimp only [C]; rw [one_mul, ← hquad, Real.exp_add, Real.exp_add]; ring

private lemma integrable_gaussianPDFReal_mul_erfi {T t : ℝ} (hT : 0 < T) (ht : 0 < t) (x₀ : ℝ) :
    Integrable (fun x : ℝ ↦ gaussianPDFReal x₀ t.toNNReal x *
      Real.erfi (x / Real.sqrt (2 * (T + t)))) := by
  have hTt : 0 < T + t := by linarith
  let a : ℝ := T / (4 * t * (T + t))
  have ha : 0 < a := by positivity
  let C : ℝ := (2 / Real.sqrt Real.pi) * ((Real.sqrt (2 * Real.pi * t))⁻¹ *
    (Real.sqrt (2 * (T + t)))⁻¹ * (2 * Real.sqrt a)⁻¹)
  refine ((integrable_exp_neg_quad ha (x₀ / t) (-x₀ ^ 2 / (2 * t))).const_mul C).mono'
    ((by rw [gaussianPDFReal_def]; fun_prop : Continuous fun x : ℝ ↦
      gaussianPDFReal x₀ t.toNNReal x *
        Real.erfi (x / Real.sqrt (2 * (T + t)))).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  have herfi := abs_erfi_le_two_div_sqrt_pi_mul_abs_mul_exp (x / Real.sqrt (2 * (T + t)))
  rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity))] at herfi
  have hbd := gaussianPDFReal_mul_abs_div_mul_exp_le hT ht x₀ x (s := 1) le_rfl
  rw [one_mul] at hbd
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
  calc gaussianPDFReal x₀ t.toNNReal x * |Real.erfi (x / Real.sqrt (2 * (T + t)))|
      ≤ (2 / Real.sqrt Real.pi) * (gaussianPDFReal x₀ t.toNNReal x *
          (|x| / Real.sqrt (2 * (T + t)) * Real.exp ((x / Real.sqrt (2 * (T + t))) ^ 2))) := by
        calc _ ≤ gaussianPDFReal x₀ t.toNNReal x * (2 / Real.sqrt Real.pi *
                (|x| / Real.sqrt (2 * (T + t))) * Real.exp ((x / Real.sqrt (2 * (T + t))) ^ 2)) :=
              mul_le_mul_of_nonneg_left herfi (gaussianPDFReal_nonneg _ _ _)
          _ = _ := by ring
    _ ≤ C * Real.exp (-a * x ^ 2 + (x₀ / t) * x + (-x₀ ^ 2 / (2 * t))) := by
        dsimp only [C]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hbd (by positivity)

private lemma integrable_erfi_prod {T t : ℝ} (hT : 0 < T) (ht : 0 < t) (x₀ : ℝ) :
    Integrable (fun z : ℝ × ℝ ↦ gaussianPDFReal x₀ t.toNNReal z.1 *
      ((z.1 / Real.sqrt (2 * (T + t))) *
        Real.exp (z.2 ^ 2 * (z.1 / Real.sqrt (2 * (T + t))) ^ 2)))
      (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
  have hTt : 0 < T + t := by linarith
  let a : ℝ := T / (4 * t * (T + t))
  have ha : 0 < a := by positivity
  let C : ℝ := (Real.sqrt (2 * Real.pi * t))⁻¹ * (Real.sqrt (2 * (T + t)))⁻¹ *
    (2 * Real.sqrt a)⁻¹
  have hprod_dom : Integrable (fun z : ℝ × ℝ ↦
      (C * Real.exp (-a * z.1 ^ 2 + (x₀ / t) * z.1 + (-x₀ ^ 2 / (2 * t)))) * 1)
      (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) :=
    ((integrable_exp_neg_quad ha (x₀ / t) (-x₀ ^ 2 / (2 * t))).const_mul C).mul_prod
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
  refine hprod_dom.mono' ((by
    simp_rw [gaussianPDFReal_def]
    fun_prop : Continuous fun z : ℝ × ℝ ↦ gaussianPDFReal x₀ t.toNNReal z.1 *
      ((z.1 / Real.sqrt (2 * (T + t))) *
        Real.exp (z.2 ^ 2 * (z.1 / Real.sqrt (2 * (T + t))) ^ 2))).aestronglyMeasurable) ?_
  have hae : ∀ᵐ z : ℝ × ℝ ∂(volume.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))),
      z.2 ∈ Set.Ioc (0 : ℝ) 1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_snd)).mpr
      (ae_of_all _ fun _ ↦ ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hae] with z hz
  have hs2 : z.2 ^ 2 ≤ 1 := pow_le_one₀ hz.1.le hz.2
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),
    abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity)), abs_of_pos (Real.exp_pos _), mul_one]
  exact gaussianPDFReal_mul_abs_div_mul_exp_le hT ht x₀ z.1 hs2

private lemma hasDerivAt_erfi_scaled_s {T t : ℝ} (hT : 0 < T) (ht : 0 ≤ t) (x₀ : ℝ)
    {s : ℝ} (hs : s ∈ uIcc (0 : ℝ) 1) :
    let D : ℝ → ℝ := fun r ↦ T + t - r ^ 2 * t
    HasDerivAt (fun r : ℝ ↦ Real.erfi (x₀ * r / Real.sqrt (2 * D r)))
      ((2 / Real.sqrt Real.pi) * (x₀ * (T + t) / (Real.sqrt 2 * D s * Real.sqrt (D s))) *
        Real.exp (s ^ 2 * x₀ ^ 2 / (2 * D s))) s := by
  intro D
  have hs01 : s ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using hs
  have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs01.1 hs01.2
  have hD : 0 < D s := by dsimp only [D]; nlinarith [hs01.1, hs01.2]
  have h2D : 0 < 2 * D s := by positivity
  have hD_deriv : HasDerivAt D (-2 * s * t) s :=
    ((hasDerivAt_const s (T + t)).sub ((hasDerivAt_pow 2 s).mul_const t)).congr_deriv (by ring)
  have hsqD := ((hD_deriv.const_mul 2).sqrt h2D.ne').congr_deriv (by ring :
    2 * (-2 * s * t) / (2 * Real.sqrt (2 * D s)) = (-2 * s * t) / Real.sqrt (2 * D s))
  have hw : HasDerivAt (fun r ↦ x₀ * r / Real.sqrt (2 * D r))
      (x₀ * (T + t) / (Real.sqrt 2 * D s * Real.sqrt (D s))) s := by
    refine (((hasDerivAt_id' s).const_mul x₀).congr_deriv (by ring) |>.div hsqD
      (Real.sqrt_pos.mpr h2D).ne').congr_deriv ?_
    rw [Real.sqrt_mul two_pos.le]
    field_simp [(Real.sqrt_pos.mpr hD).ne', (Real.sqrt_pos.mpr two_pos).ne', hD.ne']
    rw [Real.sq_sqrt two_pos.le, Real.sq_sqrt hD.le]; dsimp only [D]; ring
  refine ((Real.hasDerivAt_erfi _).comp s hw).congr_deriv ?_
  rw [div_pow, Real.sq_sqrt h2D.le, mul_pow, mul_comm (x₀ ^ 2)]; ring

/-- Exact expectation $\int_{\mathbb{R}} \phi_{x_0, t}(x)\,h(t, x)\,dx = h(0, x_0)$ for all
$T > 0$, $t > 0$, and $x_0 \in \mathbb{R}$. -/
theorem integral_gaussianPDFReal_mul_erfiDoobH {T t : ℝ} (hT : 0 < T) (ht : 0 < t) (x₀ : ℝ) :
    ∫ x : ℝ, gaussianPDFReal x₀ t.toNNReal x * erfiDoobH T t x = erfiDoobH T 0 x₀ := by
  have hTt : 0 < T + t := by linarith
  have ht_ne : t.toNNReal ≠ 0 :=
    NNReal.coe_ne_zero.mp (by rw [Real.coe_toNNReal t ht.le]; exact ht.ne')
  have hsplit : (fun x : ℝ ↦ gaussianPDFReal x₀ t.toNNReal x * erfiDoobH T t x) = fun x ↦
      gaussianPDFReal x₀ t.toNNReal x +
        gaussianPDFReal x₀ t.toNNReal x * Real.erfi (x / Real.sqrt (2 * (T + t))) :=
    funext fun x ↦ by rw [erfiDoobH_def]; ring
  rw [hsplit, integral_add (integrable_gaussianPDFReal _ _)
    (integrable_gaussianPDFReal_mul_erfi hT ht x₀), integral_gaussianPDFReal_eq_one x₀ ht_ne]
  let F : ℝ × ℝ → ℝ := fun z ↦ gaussianPDFReal x₀ t.toNNReal z.1 *
    ((z.1 / Real.sqrt (2 * (T + t))) * Real.exp (z.2 ^ 2 * (z.1 / Real.sqrt (2 * (T + t))) ^ 2))
  have hF_int : Integrable F (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) :=
    integrable_erfi_prod hT ht x₀
  have h_eq1 :
      (∫ x : ℝ, gaussianPDFReal x₀ t.toNNReal x * Real.erfi (x / Real.sqrt (2 * (T + t)))) =
        (2 / Real.sqrt Real.pi) * ∫ x : ℝ, ∫ s in Set.Ioc (0 : ℝ) 1, F (x, s) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [real_erfi_eq_integral_segment, intervalIntegral.integral_of_le zero_le_one,
      ← mul_assoc, mul_comm (gaussianPDFReal x₀ t.toNNReal x) (2 / Real.sqrt Real.pi),
      mul_assoc, ← integral_const_mul]
  have h_inner : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∫ x : ℝ, F (x, s) =
      (x₀ * (T + t) / (Real.sqrt 2 * (T + t - s ^ 2 * t) * Real.sqrt (T + t - s ^ 2 * t))) *
        Real.exp (s ^ 2 * x₀ ^ 2 / (2 * (T + t - s ^ 2 * t))) := by
    intro s hs
    have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs.1 hs.2
    have hD : 0 < T + t - s ^ 2 * t := by nlinarith
    have hD' : T + t - t * s ^ 2 ≠ 0 := by linarith
    let a : ℝ := (T + t - s ^ 2 * t) / (2 * t * (T + t))
    have ha : 0 < a := by positivity
    have hF_eq : (fun x : ℝ ↦ F (x, s)) = fun x ↦ (Real.sqrt (2 * Real.pi * t) *
        Real.sqrt (2 * (T + t)))⁻¹ * (x * Real.exp (-a * x ^ 2 + (x₀ / t) * x +
        (-x₀ ^ 2 / (2 * t)))) := funext fun x ↦ by
      dsimp only [F, a]
      rw [gaussianPDFReal_def, Real.coe_toNNReal t ht.le]
      have hexp : -(x - x₀) ^ 2 / (2 * t) + s ^ 2 * (x / Real.sqrt (2 * (T + t))) ^ 2 =
          -((T + t - s ^ 2 * t) / (2 * t * (T + t))) * x ^ 2 + (x₀ / t) * x +
            (-x₀ ^ 2 / (2 * t)) := by
        rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp [ht.ne', hTt.ne']; ring
      rw [← hexp, Real.exp_add]; ring
    rw [hF_eq, integral_const_mul, integral_id_mul_exp_neg_quad ha (x₀ / t) (-x₀ ^ 2 / (2 * t))]
    have hexp_c : -x₀ ^ 2 / (2 * t) + (x₀ / t) ^ 2 / (4 * a) =
        s ^ 2 * x₀ ^ 2 / (2 * (T + t - s ^ 2 * t)) := by
      dsimp only [a]; field_simp [ht.ne', hTt.ne', hD.ne', hD']; ring
    have hmean : x₀ / t / (2 * a) = x₀ * (T + t) / (T + t - s ^ 2 * t) := by
      dsimp only [a]; field_simp [ht.ne', hTt.ne', hD.ne']
    have hpref : (Real.sqrt (2 * Real.pi * t) * Real.sqrt (2 * (T + t)))⁻¹ *
        Real.sqrt (Real.pi / a) = (Real.sqrt 2 * Real.sqrt (T + t - s ^ 2 * t))⁻¹ := by
      rw [← sq_eq_sq₀ (by positivity) (by positivity)]
      simp only [mul_pow, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi * t),
        Real.sq_sqrt (by positivity : 0 ≤ 2 * (T + t)),
        Real.sq_sqrt (div_pos Real.pi_pos ha).le, Real.sq_sqrt two_pos.le,
        Real.sq_sqrt hD.le]
      dsimp only [a]; field_simp [ht.ne', hTt.ne', hD.ne', hD']
    rw [hexp_c, hmean, ← mul_assoc _ _ (Real.exp _),
      ← mul_assoc (Real.sqrt (2 * Real.pi * t) * Real.sqrt (2 * (T + t)))⁻¹,
      mul_right_comm (Real.sqrt (2 * Real.pi * t) * Real.sqrt (2 * (T + t)))⁻¹, hpref]
    simp only [div_eq_mul_inv, mul_inv]; ring
  have h_outer : (2 / Real.sqrt Real.pi) * ∫ s in Set.Ioc (0 : ℝ) 1, ∫ x : ℝ, F (x, s) =
      Real.erfi (x₀ / Real.sqrt (2 * T)) := by
    let D : ℝ → ℝ := fun s ↦ T + t - s ^ 2 * t
    let g : ℝ → ℝ := fun s ↦ (2 / Real.sqrt Real.pi) *
      (x₀ * (T + t) / (Real.sqrt 2 * D s * Real.sqrt (D s))) * Real.exp (s ^ 2 * x₀ ^ 2 / (2 * D s))
    have hg_cont : ContinuousOn g (Icc 0 1) := by
      have hD_pos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < D s := fun s hs ↦ by
        have hs2 : s ^ 2 ≤ 1 := pow_le_one₀ hs.1 hs.2
        dsimp only [D]; nlinarith [hs.1, hs.2]
      refine (continuousOn_const.mul ((continuousOn_const.mul continuousOn_const).div
        ((continuousOn_const.mul (by fun_prop)).mul
          (continuous_sqrt.comp (by fun_prop : Continuous D)).continuousOn)
        fun s hs ↦ mul_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr two_pos).ne' (hD_pos s hs).ne')
          (Real.sqrt_pos.mpr (hD_pos s hs)).ne')).mul ?_
      exact (continuous_exp.comp_continuousOn ((by fun_prop : Continuous fun s : ℝ ↦
        s ^ 2 * x₀ ^ 2).continuousOn.div (by fun_prop : Continuous fun s : ℝ ↦ 2 * D s).continuousOn
        fun s hs ↦ (mul_pos two_pos (hD_pos s hs)).ne'))
    rw [show (2 / Real.sqrt Real.pi) * ∫ s in Set.Ioc (0 : ℝ) 1, ∫ x : ℝ, F (x, s) =
        ∫ s in (0 : ℝ)..1, g s from by
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      rw [h_inner s ⟨hs.1.le, hs.2⟩]; dsimp only [g, D]; ring,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hasDerivAt_erfi_scaled_s hT ht.le x₀ hs)
        (hg_cont.intervalIntegrable_of_Icc zero_le_one)]
    have hD1 : D 1 = T := by dsimp only [D]; ring
    rw [show x₀ * 1 / Real.sqrt (2 * D 1) = x₀ / Real.sqrt (2 * T) by rw [hD1, mul_one]]
    simp only [mul_zero, zero_div, Real.erfi_zero, sub_zero]
  rw [h_eq1, ← integral_prod _ hF_int, integral_prod_symm _ hF_int, h_outer, erfiDoobH_def,
    add_zero]

/-- Integrability of `erfiTPD T x₀ t` over $\mathbb{R}$ for $T > 0$, $t > 0$, and
$x_0 \in \mathbb{R}$. -/
theorem integrable_erfiTPD {T t : ℝ} (hT : 0 < T) (ht : 0 < t) (x₀ : ℝ) :
    Integrable (erfiTPD T x₀ t) := by
  rw [show erfiTPD T x₀ t = fun x ↦ (erfiDoobH T 0 x₀)⁻¹ * (gaussianPDFReal x₀ t.toNNReal x +
      gaussianPDFReal x₀ t.toNNReal x * Real.erfi (x / Real.sqrt (2 * (T + t)))) from
    funext fun x ↦ by rw [erfiTPD_def, erfiDoobH_def]; ring]
  exact ((integrable_gaussianPDFReal _ _).add
    (integrable_gaussianPDFReal_mul_erfi hT ht x₀)).const_mul _

/-- Normalization Eq. (56): $\int_{\mathbb{R}} \tilde{p}_T(x_0, 0 \mid x, t)\,dx = 1$
for all $T > 0$, $t > 0$, and $x_0$ with `erfiDoobH T 0 x₀ ≠ 0`. -/
theorem integral_erfiTPD_eq_one {T t x₀ : ℝ} (hT : 0 < T) (ht : 0 < t)
    (hH0 : erfiDoobH T 0 x₀ ≠ 0) :
    ∫ x : ℝ, erfiTPD T x₀ t x = 1 := by
  rw [show erfiTPD T x₀ t = fun x ↦ (erfiDoobH T 0 x₀)⁻¹ *
      (gaussianPDFReal x₀ t.toNNReal x * erfiDoobH T t x) from
    funext fun x ↦ by rw [erfiTPD_def]; ring,
    integral_const_mul, integral_gaussianPDFReal_mul_erfiDoobH hT ht x₀, inv_mul_cancel₀ hH0]

/-- Normalization Eq. (56) on the nonnegative half-line $x_0 \ge 0$. -/
theorem integral_erfiTPD_eq_one_of_nonneg {T t x₀ : ℝ} (hT : 0 < T) (ht : 0 < t)
    (hx0 : 0 ≤ x₀) :
    ∫ x : ℝ, erfiTPD T x₀ t x = 1 :=
  integral_erfiTPD_eq_one hT ht (erfiDoobH_ne_zero_of_nonneg hx0)

private lemma erfiDoobH_abs_le_tail {T t : ℝ} (hT : 0 < T) (ht : 0 ≤ t) (x : ℝ) :
    |erfiDoobH T t x| ≤ (1 + 2 / Real.sqrt Real.pi) * Real.exp (5 / (8 * T) * x ^ 2) := by
  let u : ℝ := |x| / Real.sqrt (2 * T)
  have habs : |x / Real.sqrt (2 * (T + t))| ≤ u := by
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by linarith))]
    exact div_le_div₀ (abs_nonneg _) le_rfl (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (by linarith))
  have hu_erfi : |Real.erfi (x / Real.sqrt (2 * (T + t)))| ≤
      2 / Real.sqrt Real.pi * u * Real.exp (u ^ 2) := by
    have hsq : (x / Real.sqrt (2 * (T + t))) ^ 2 ≤ u ^ 2 := by
      rw [← sq_abs (x / _)]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    exact (abs_erfi_le_two_div_sqrt_pi_mul_abs_mul_exp _).trans (by gcongr)
  have hu_exp : u ≤ Real.exp (u ^ 2 / 4) := by
    linarith [sq_nonneg (u / 2 - 1), Real.add_one_le_exp (u ^ 2 / 4)]
  have h58 : u ^ 2 / 4 + u ^ 2 = 5 / (8 * T) * x ^ 2 := by
    dsimp only [u]; rw [div_pow, sq_abs, Real.sq_sqrt (by positivity)]; ring
  calc |erfiDoobH T t x|
      ≤ 1 + |Real.erfi (x / Real.sqrt (2 * (T + t)))| := by
        rw [erfiDoobH_def]; exact (abs_add_le _ _).trans_eq (by rw [abs_one])
    _ ≤ 1 * Real.exp (5 / (8 * T) * x ^ 2) +
          (2 / Real.sqrt Real.pi) * (Real.exp (u ^ 2 / 4) * Real.exp (u ^ 2)) := by
        rw [one_mul]; refine add_le_add (Real.one_le_exp (by positivity)) (hu_erfi.trans ?_)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu_exp (Real.exp_pos _).le)
          (by positivity)
    _ = (1 + 2 / Real.sqrt Real.pi) * Real.exp (5 / (8 * T) * x ^ 2) := by
        rw [← Real.exp_add, h58]; ring

private lemma tendsto_inv_sqrt_mul_exp_neg_nhdsGT {δ₁ : ℝ} (hδ₁ : 0 < δ₁) :
    Tendsto (fun t : ℝ ↦ (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-δ₁ ^ 2 / (4 * t)))
      (𝓝[>] 0) (𝓝 0) := by
  let c : ℝ := δ₁ ^ 2 / 4
  have hc : 0 < c := by positivity
  have hlim_u : Tendsto (fun u : ℝ ↦ u * Real.exp (-c * u)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ c⁻¹ * ((c * u) ^ 1 * Real.exp (-(c * u)))) atTop (𝓝 0) := by
      simpa [mul_zero] using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.const_mul_atTop hc)).const_mul c⁻¹
    exact h1.congr' (Eventually.of_forall fun u ↦ by simp only [pow_one]; field_simp [hc.ne'])
  refine squeeze_zero' (eventually_nhdsWithin_of_forall fun t ht ↦ by positivity)
    ?_ (hlim_u.comp tendsto_inv_nhdsGT_zero)
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))] with t ht
  have hsqrt_le : (Real.sqrt (2 * Real.pi * t))⁻¹ ≤ t⁻¹ := by
    have ht_pos : 0 < t := ht.1
    have : t * (2 * Real.pi) < 1 := (lt_div_iff₀ (by positivity)).mp ht.2
    rw [inv_le_inv₀ (Real.sqrt_pos.mpr (by positivity)) ht_pos, Real.le_sqrt' ht_pos]
    nlinarith [ht_pos, Real.pi_gt_three]
  dsimp only [Function.comp_apply, c]
  rw [show -δ₁ ^ 2 / (4 * t) = -(δ₁ ^ 2 / 4) * t⁻¹ by ring]
  exact mul_le_mul_of_nonneg_right hsqrt_le (Real.exp_pos _).le

/-- Weak Dirac initial-condition limit Eq. (56):
$\lim_{t \to 0^+} \int_{\mathbb{R}} \tilde{p}_T(x_0, 0 \mid x, t) f(x)\,dx = f(x_0)$ for every
bounded continuous function $f : \mathbb{R} \to \mathbb{R}$, whenever $T > 0$ and
`erfiDoobH T 0 x₀ ≠ 0`. -/
theorem tendsto_integral_erfiTPD_nhdsGT {T x₀ : ℝ} (hT : 0 < T)
    (hH0 : erfiDoobH T 0 x₀ ≠ 0) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_bdd : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    Tendsto (fun t : ℝ ↦ ∫ x : ℝ, erfiTPD T x₀ t x * f x) (𝓝[>] 0) (𝓝 (f x₀)) := by
  obtain ⟨B, hB⟩ := hf_bdd
  let B' : ℝ := max B 0
  have hB'_nn : 0 ≤ B' := le_max_right B 0
  have hB' : ∀ x, |f x| ≤ B' := fun x ↦ (hB x).trans (le_max_left B 0)
  rw [Metric.tendsto_nhds]; intro ε hε
  let M₀ : ℝ := 1 + Real.erfi ((|x₀| + 1) / Real.sqrt (2 * T))
  have hM₀_pos : 0 < M₀ := by
    have : 0 ≤ Real.erfi ((|x₀| + 1) / Real.sqrt (2 * T)) :=
      Real.erfi_nonneg (div_nonneg (by positivity) (Real.sqrt_nonneg _))
    dsimp only [M₀]; linarith
  have hH0_abs : 0 < |erfiDoobH T 0 x₀| := abs_pos.mpr hH0
  let ε₁ : ℝ := ε * |erfiDoobH T 0 x₀| / 2
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt
    (ε₁ / M₀) (div_pos hε₁ hM₀_pos)
  let δ₁ : ℝ := min δ 1
  have hδ₁_pos : 0 < δ₁ := lt_min hδ_pos zero_lt_one
  let C_erfi : ℝ := 1 + 2 / Real.sqrt Real.pi
  let a_tail : ℝ := 3 / (8 * T)
  have ha_tail : 0 < a_tail := by positivity
  have htail_int := integrable_exp_neg_quad ha_tail (2 * x₀ / T) (-x₀ ^ 2 / T)
  let I_tail : ℝ := ∫ x : ℝ, Real.exp (-a_tail * x ^ 2 + (2 * x₀ / T) * x + (-x₀ ^ 2 / T))
  let K : ℝ := 2 * B' * C_erfi * I_tail
  have hK_nn : 0 ≤ K := by
    have : 0 ≤ I_tail := integral_nonneg fun _ ↦ (Real.exp_pos _).le; positivity
  have htail_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      K * ((Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-δ₁ ^ 2 / (4 * t))) < ε₁ := by
    have hlim : Tendsto (fun t : ℝ ↦
        K * ((Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-δ₁ ^ 2 / (4 * t)))) (𝓝[>] 0) (𝓝 0) := by
      simpa [mul_zero] using (tendsto_inv_sqrt_mul_exp_neg_nhdsGT hδ₁_pos).const_mul K
    exact hlim.eventually (Iio_mem_nhds hε₁)
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < T / 4), htail_ev] with t ht hKt
  have ht_pos : 0 < t := ht.1
  have hp_int := integrable_erfiTPD hT ht_pos x₀
  have hp_one := integral_erfiTPD_eq_one hT ht_pos hH0
  have hpf_int : Integrable (fun x ↦ erfiTPD T x₀ t x * f x) :=
    (hp_int.abs.const_mul B').mono'
      (hp_int.aestronglyMeasurable.mul hf_cont.measurable.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul,
          mul_comm B']; exact mul_le_mul_of_nonneg_left (hB' x) (abs_nonneg _))
  have hsub_int : Integrable (fun x ↦ erfiTPD T x₀ t x * (f x - f x₀)) := by
    rw [show (fun x ↦ erfiTPD T x₀ t x * (f x - f x₀)) =
        fun x ↦ erfiTPD T x₀ t x * f x - erfiTPD T x₀ t x * f x₀ from funext fun _ ↦ mul_sub _ _ _]
    exact hpf_int.sub (hp_int.mul_const (f x₀))
  let g_dom : ℝ → ℝ := fun x ↦ ε₁ * gaussianPDFReal x₀ t.toNNReal x +
    (2 * B' * C_erfi * (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-δ₁ ^ 2 / (4 * t))) *
      Real.exp (-a_tail * x ^ 2 + (2 * x₀ / T) * x + (-x₀ ^ 2 / T))
  have hpt_le : ∀ x : ℝ,
      gaussianPDFReal x₀ t.toNNReal x * |erfiDoobH T t x| * |f x - f x₀| ≤ g_dom x := fun x ↦ by
    have hpdf_nn : 0 ≤ gaussianPDFReal x₀ t.toNNReal x := gaussianPDFReal_nonneg _ _ _
    by_cases hx : |x - x₀| < δ₁
    · have hfx : |f x - f x₀| < ε₁ / M₀ := by
        simpa only [Real.dist_eq] using hδ (hx.trans_le (min_le_left _ _))
      have hx_le : |x| ≤ |x₀| + 1 := by
        linarith [abs_sub_abs_le_abs_sub x x₀, hx.trans_le (min_le_right _ _)]
      have hH_le : |erfiDoobH T t x| ≤ M₀ := by
        have hu : |x / Real.sqrt (2 * (T + t))| ≤ (|x₀| + 1) / Real.sqrt (2 * T) := by
          rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by linarith))]
          exact div_le_div₀ (by positivity) hx_le (Real.sqrt_pos.mpr (by positivity))
            (Real.sqrt_le_sqrt (by linarith))
        have herfi_odd : |Real.erfi (x / Real.sqrt (2 * (T + t)))| =
            Real.erfi |x / Real.sqrt (2 * (T + t))| := by
          rcases le_or_gt 0 (x / Real.sqrt (2 * (T + t))) with h | h
          · rw [abs_of_nonneg h, abs_of_nonneg (Real.erfi_nonneg h)]
          · rw [abs_of_neg h, abs_of_neg (Real.erfi_neg_lt_zero h), ← Real.erfi_neg]
        calc |erfiDoobH T t x| ≤ 1 + Real.erfi |x / Real.sqrt (2 * (T + t))| := by
              rw [erfiDoobH_def, ← herfi_odd]; exact (abs_add_le _ _).trans_eq (by rw [abs_one])
          _ ≤ 1 + Real.erfi ((|x₀| + 1) / Real.sqrt (2 * T)) := by
              gcongr; exact Real.strictMono_erfi.monotone hu
      have hterm1 : gaussianPDFReal x₀ t.toNNReal x * |erfiDoobH T t x| * |f x - f x₀| ≤
          ε₁ * gaussianPDFReal x₀ t.toNNReal x := by
        calc _ ≤ gaussianPDFReal x₀ t.toNNReal x * M₀ * (ε₁ / M₀) := by gcongr
          _ = ε₁ * gaussianPDFReal x₀ t.toNNReal x := by field_simp [hM₀_pos.ne']
      exact hterm1.trans (le_add_of_nonneg_right (by positivity))
    · push Not at hx
      have hH_bound := erfiDoobH_abs_le_tail hT ht_pos.le x
      have hfx_le : |f x - f x₀| ≤ 2 * B' :=
        (abs_sub _ _).trans ((add_le_add (hB' x) (hB' x₀)).trans_eq (by ring))
      have hexp_split : -(x - x₀) ^ 2 / (2 * t) ≤ -δ₁ ^ 2 / (4 * t) + -(x - x₀) ^ 2 / T := by
        have h1 : δ₁ ^ 2 ≤ (x - x₀) ^ 2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ hδ₁_pos.le hx 2
        have h2 : δ₁ ^ 2 / (4 * t) ≤ (x - x₀) ^ 2 / (4 * t) :=
          div_le_div_of_nonneg_right h1 (by positivity)
        have h3 : (x - x₀) ^ 2 / T ≤ (x - x₀) ^ 2 / (4 * t) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [ht.2])
        have h42 : (x - x₀) ^ 2 / (2 * t) = (x - x₀) ^ 2 / (4 * t) + (x - x₀) ^ 2 / (4 * t) := by
          ring
        simp only [neg_div] at h2 h3 ⊢; linarith
      have hquad_eq : -(x - x₀) ^ 2 / T + 5 / (8 * T) * x ^ 2 =
          -a_tail * x ^ 2 + (2 * x₀ / T) * x + (-x₀ ^ 2 / T) := by
        dsimp only [a_tail]; field_simp [hT.ne']; ring
      have hterm2 : gaussianPDFReal x₀ t.toNNReal x * |erfiDoobH T t x| * |f x - f x₀| ≤
          (2 * B' * C_erfi * (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-δ₁ ^ 2 / (4 * t))) *
            Real.exp (-a_tail * x ^ 2 + (2 * x₀ / T) * x + (-x₀ ^ 2 / T)) := by
        rw [gaussianPDFReal_def, Real.coe_toNNReal t ht_pos.le]; dsimp only
        calc _ ≤ (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-δ₁ ^ 2 / (4 * t) +
          -(x - x₀) ^ 2 / T) *
                (C_erfi * Real.exp (5 / (8 * T) * x ^ 2)) * (2 * B') := by gcongr
          _ = (2 * B' * C_erfi * (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-δ₁ ^ 2 / (4 * t))) *
                (Real.exp (-(x - x₀) ^ 2 / T) * Real.exp (5 / (8 * T) * x ^ 2)) := by
              rw [Real.exp_add]; ring
          _ = _ := by rw [← Real.exp_add, hquad_eq]
      exact hterm2.trans (le_add_of_nonneg_left (mul_nonneg hε₁.le hpdf_nn))
  have hg_dom_val : ∫ x : ℝ, g_dom x =
      ε₁ + K * ((Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-δ₁ ^ 2 / (4 * t))) := by
    have h1 : ∫ x : ℝ, ε₁ * gaussianPDFReal x₀ t.toNNReal x = ε₁ := by
      rw [integral_const_mul, integral_gaussianPDFReal_eq_one x₀
        (NNReal.coe_ne_zero.mp (by rw [Real.coe_toNNReal t ht_pos.le]; exact ht_pos.ne')), mul_one]
    have h2 : ∫ x : ℝ, (2 * B' * C_erfi * (Real.sqrt (2 * Real.pi * t))⁻¹ *
          Real.exp (-δ₁ ^ 2 / (4 * t))) *
          Real.exp (-a_tail * x ^ 2 + (2 * x₀ / T) * x + (-x₀ ^ 2 / T)) =
        K * ((Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-δ₁ ^ 2 / (4 * t))) := by
      rw [integral_const_mul]; dsimp only [K, I_tail]; ring
    rw [integral_add ((integrable_gaussianPDFReal _ _).const_mul ε₁) (htail_int.const_mul _),
      h1, h2]
  have hdiff : (∫ x, erfiTPD T x₀ t x * f x) - f x₀ = ∫ x, erfiTPD T x₀ t x * (f x - f x₀) := by
    rw [show (fun x ↦ erfiTPD T x₀ t x * (f x - f x₀)) =
        fun x ↦ erfiTPD T x₀ t x * f x - erfiTPD T x₀ t x * f x₀ from funext fun _ ↦ mul_sub _ _ _,
      integral_sub hpf_int (hp_int.mul_const (f x₀)), integral_mul_const, hp_one, one_mul]
  rw [Real.dist_eq, hdiff]
  calc |∫ x, erfiTPD T x₀ t x * (f x - f x₀)|
      ≤ ∫ x, |erfiTPD T x₀ t x * (f x - f x₀)| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun x ↦ erfiTPD T x₀ t x * (f x - f x₀))
    _ = |erfiDoobH T 0 x₀|⁻¹ *
          ∫ x, gaussianPDFReal x₀ t.toNNReal x * |erfiDoobH T t x| * |f x - f x₀| := by
        rw [← integral_const_mul]; congr 1; ext x
        rw [erfiTPD_def, abs_mul, abs_mul, abs_div,
          abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]; ring
    _ ≤ |erfiDoobH T 0 x₀|⁻¹ * ∫ x, g_dom x := by
        refine mul_le_mul_of_nonneg_left (integral_mono ?_
          (((integrable_gaussianPDFReal _ _).const_mul ε₁).add (htail_int.const_mul _)) hpt_le)
          (by positivity)
        rw [show (fun x ↦ gaussianPDFReal x₀ t.toNNReal x * |erfiDoobH T t x| * |f x - f x₀|) =
            fun x ↦ |erfiDoobH T 0 x₀| * |erfiTPD T x₀ t x * (f x - f x₀)| from funext fun x ↦ by
          rw [erfiTPD_def, abs_mul, abs_mul, abs_div, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
          field_simp [hH0_abs.ne']]
        exact hsub_int.abs.const_mul _
    _ = |erfiDoobH T 0 x₀|⁻¹ *
          (ε₁ + K * ((Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-δ₁ ^ 2 / (4 * t)))) := by
        rw [hg_dom_val]
    _ < |erfiDoobH T 0 x₀|⁻¹ * (ε₁ + ε₁) := by gcongr
    _ = ε := by dsimp only [ε₁]; field_simp [hH0_abs.ne']; ring

/-- Weak Dirac initial-condition limit Eq. (56) on the nonnegative half-line
$x_0 \ge 0$. -/
theorem tendsto_integral_erfiTPD_nhdsGT_of_nonneg {T x₀ : ℝ} (hT : 0 < T) (hx0 : 0 ≤ x₀)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_bdd : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    Tendsto (fun t : ℝ ↦ ∫ x : ℝ, erfiTPD T x₀ t x * f x) (𝓝[>] 0) (𝓝 (f x₀)) :=
  tendsto_integral_erfiTPD_nhdsGT hT (erfiDoobH_ne_zero_of_nonneg hx0) hf_cont hf_bdd

end NormalizationAndWeakDirac

/-! ### Section 4: Large-$x$ asymptotics (Eqs. (57)–(58)) -/

section Asymptotics

/-- Exact leading large-$x$ asymptotic of `Real.erfi` (Eq. (57) repaired):
$\mathrm{Erfi}(x) / \bigl(e^{x^2} / (\sqrt{\pi}\,x)\bigr) \to 1$ as $x \to +\infty$. -/
theorem tendsto_erfi_div_exp_sq_div_sqrt_pi_mul :
    Tendsto (fun x : ℝ ↦ Real.erfi x / (Real.exp (x ^ 2) / (Real.sqrt Real.pi * x)))
      atTop (𝓝 1) := by
  let I : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, Real.exp (s ^ 2)
  let G : ℝ → ℝ := fun x ↦ Real.exp (x ^ 2) / (2 * x)
  let C₀ : ℝ := I 1 - G 1
  have hG_deriv : ∀ s : ℝ, s ≠ 0 →
      HasDerivAt G (Real.exp (s ^ 2) - Real.exp (s ^ 2) / (2 * s ^ 2)) s := fun s hs ↦ by
    have hnum : HasDerivAt (fun u : ℝ ↦ Real.exp (u ^ 2)) (2 * s * Real.exp (s ^ 2)) s :=
      ((hasDerivAt_pow 2 s).exp).congr_deriv (by ring)
    have hden : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 s :=
      ((hasDerivAt_id' s).const_mul 2).congr_deriv (mul_one 2)
    refine (hnum.div hden (mul_ne_zero two_ne_zero hs)).congr_deriv ?_
    field_simp [hs]
  have hbound : ∀ x : ℝ, 2 ≤ x →
      |Real.erfi x / (Real.exp (x ^ 2) / (Real.sqrt Real.pi * x)) - 1| ≤
        |C₀| * (2 * x * Real.exp (-x ^ 2)) + x ^ 2 * Real.exp (-(3 / 4) * x ^ 2) + 4 / x ^ 2 := by
    intro x hx
    have hx_pos : 0 < x := by linarith
    have h1_half : (1 : ℝ) ≤ x / 2 := by linarith
    have hhalf_x : x / 2 ≤ x := by linarith
    have hG_pos : 0 < G x := by dsimp only [G]; positivity
    have hratio : Real.erfi x / (Real.exp (x ^ 2) / (Real.sqrt Real.pi * x)) = I x / G x := by
      dsimp only [I, G]; rw [Real.erfi_def]; field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne',
        hx_pos.ne']
    have hcont_rem : ContinuousOn (fun s : ℝ ↦ Real.exp (s ^ 2) / (2 * s ^ 2)) (Icc 1 x) :=
      (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (s ^ 2)).continuousOn.div (by fun_prop)
        fun s hs ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (by linarith [hs.1] : s ≠ 0))
    have hint_rem : IntervalIntegrable (fun s : ℝ ↦ Real.exp (s ^ 2) / (2 * s ^ 2)) volume 1 x :=
      hcont_rem.intervalIntegrable_of_Icc (by linarith)
    have hint_exp : IntervalIntegrable (fun s : ℝ ↦ Real.exp (s ^ 2)) volume 1 x :=
      (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (s ^ 2)).intervalIntegrable 1 x
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (1 : ℝ)) (b := x)
      (fun s hs ↦ by rw [uIcc_of_le (by linarith)] at hs; exact hG_deriv s (by linarith [hs.1]))
      (hint_exp.sub hint_rem)
    rw [intervalIntegral.integral_sub hint_exp hint_rem] at hftc
    have hI_split : I x = I 1 + ∫ s in (1 : ℝ)..x, Real.exp (s ^ 2) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (s ^ 2)).intervalIntegrable 0 1)
        hint_exp).symm
    have hrem_split : (∫ s in (1 : ℝ)..x, Real.exp (s ^ 2) / (2 * s ^ 2)) =
        (∫ s in (1 : ℝ)..(x / 2), Real.exp (s ^ 2) / (2 * s ^ 2)) +
          ∫ s in (x / 2)..x, Real.exp (s ^ 2) / (2 * s ^ 2) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hcont_rem.mono (Icc_subset_Icc_right hhalf_x)).intervalIntegrable_of_Icc h1_half)
        ((hcont_rem.mono (Icc_subset_Icc_left h1_half)).intervalIntegrable_of_Icc hhalf_x)).symm
    have hpart1 : ∫ s in (1 : ℝ)..(x / 2), Real.exp (s ^ 2) / (2 * s ^ 2) ≤
        (x / 2) * Real.exp (x ^ 2 / 4) := by
      have hmono := intervalIntegral.integral_mono_on h1_half
        ((hcont_rem.mono (Icc_subset_Icc_right hhalf_x)).intervalIntegrable_of_Icc h1_half)
        (intervalIntegrable_const (μ := volume) (c := Real.exp (x ^ 2 / 4))) fun s hs ↦ by
          have hs2 : s ^ 2 ≤ x ^ 2 / 4 := by
            have : (x / 2) ^ 2 = x ^ 2 / 4 := by ring
            nlinarith [hs.1, hs.2]
          exact (div_le_self (Real.exp_pos _).le (by nlinarith [hs.1])).trans
            (Real.exp_le_exp.mpr hs2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      nlinarith [Real.exp_pos (x ^ 2 / 4)]
    have hpart2 : ∫ s in (x / 2)..x, Real.exp (s ^ 2) / (2 * s ^ 2) ≤
        (2 / x ^ 3) * Real.exp (x ^ 2) := by
      have hmono := intervalIntegral.integral_mono_on hhalf_x
        ((hcont_rem.mono (Icc_subset_Icc_left h1_half)).intervalIntegrable_of_Icc
          (μ := volume) hhalf_x)
        ((by fun_prop : Continuous fun s : ℝ ↦
          (4 / x ^ 3) * s * Real.exp (s ^ 2)).intervalIntegrable _ _) fun s hs ↦ by
          have hs_pos : 0 < s := by linarith [hs.1]
          have hcub : x ^ 3 ≤ 8 * s ^ 3 :=
            (pow_le_pow_left₀ hx_pos.le (show x ≤ 2 * s by linarith [hs.1]) 3).trans_eq (by ring)
          have hdiv : 1 / (2 * s ^ 2) ≤ (4 / x ^ 3) * s := by
            rw [div_le_iff₀ (by positivity)]
            calc 1 ≤ (8 * s ^ 3) / x ^ 3 := (one_le_div (by positivity)).mpr hcub
              _ = ((4 / x ^ 3) * s) * (2 * s ^ 2) := by field_simp [hx_pos.ne']; ring
          calc Real.exp (s ^ 2) / (2 * s ^ 2) = (1 / (2 * s ^ 2)) * Real.exp (s ^ 2) := by ring
            _ ≤ ((4 / x ^ 3) * s) * Real.exp (s ^ 2) :=
                mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le
            _ = (4 / x ^ 3) * s * Real.exp (s ^ 2) := by ring
      have hftc2 : ∫ s in (x / 2)..x, 2 * s * Real.exp (s ^ 2) =
          Real.exp (x ^ 2) - Real.exp ((x / 2) ^ 2) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ ↦ (hasDerivAt_pow 2 s).exp.congr_deriv (by ring))
          ((by fun_prop : Continuous fun s : ℝ ↦ 2 * s * Real.exp (s ^ 2)).intervalIntegrable _ _)
      rw [show (fun s : ℝ ↦ (4 / x ^ 3) * s * Real.exp (s ^ 2)) =
          fun s ↦ (2 / x ^ 3) * (2 * s * Real.exp (s ^ 2)) from funext fun s ↦ by ring,
        intervalIntegral.integral_const_mul, hftc2] at hmono
      exact hmono.trans (mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos ((x / 2) ^ 2)])
        (by positivity))
    have habs_IG : |I x - G x| ≤
        |C₀| + (x / 2) * Real.exp (x ^ 2 / 4) + (2 / x ^ 3) * Real.exp (x ^ 2) := by
      have hnn : 0 ≤ ∫ s in (1 : ℝ)..x, Real.exp (s ^ 2) / (2 * s ^ 2) :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ by positivity
      calc |I x - G x| ≤ |C₀| + |∫ s in (1 : ℝ)..x, Real.exp (s ^ 2) / (2 * s ^ 2)| := by
            rw [show I x - G x = C₀ + ∫ s in (1 : ℝ)..x, Real.exp (s ^ 2) / (2 * s ^ 2) by
              dsimp only [C₀]; linarith]
            exact abs_add_le _ _
        _ = |C₀| + ∫ s in (1 : ℝ)..x, Real.exp (s ^ 2) / (2 * s ^ 2) := by rw [abs_of_nonneg hnn]
        _ ≤ _ := by rw [hrem_split]; linarith [hpart1, hpart2]
    rw [hratio, show I x / G x - 1 = (I x - G x) / G x by field_simp [hG_pos.ne'],
      abs_div, abs_of_pos hG_pos, div_le_iff₀ hG_pos]
    refine habs_IG.trans_eq ?_
    dsimp only [G]
    have hexp_1 : Real.exp (x ^ 2) * Real.exp (-x ^ 2) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hexp_2 : Real.exp (x ^ 2) * Real.exp (-(3 / 4) * x ^ 2) = Real.exp (x ^ 2 / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    calc |C₀| + (x / 2) * Real.exp (x ^ 2 / 4) + (2 / x ^ 3) * Real.exp (x ^ 2)
        = |C₀| * (Real.exp (x ^ 2) * Real.exp (-x ^ 2)) +
            (x / 2) * (Real.exp (x ^ 2) * Real.exp (-(3 / 4) * x ^ 2)) +
            (2 / x ^ 3) * Real.exp (x ^ 2) := by rw [hexp_1, hexp_2, mul_one]
      _ = (|C₀| * (2 * x * Real.exp (-x ^ 2)) + x ^ 2 * Real.exp (-(3 / 4) * x ^ 2) + 4 / x ^ 2) *
            (Real.exp (x ^ 2) / (2 * x)) := by
          let E1 := Real.exp (-x ^ 2)
          let E2 := Real.exp (-(3 / 4) * x ^ 2)
          let E3 := Real.exp (x ^ 2)
          change |C₀| * (E3 * E1) + x / 2 * (E3 * E2) + 2 / x ^ 3 * E3 =
            (|C₀| * (2 * x * E1) + x ^ 2 * E2 + 4 / x ^ 2) * (E3 / (2 * x))
          field_simp [hx_pos.ne']; norm_num
  have ht1 : Tendsto (fun x : ℝ ↦ |C₀| * (2 * x * Real.exp (-x ^ 2))) atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ ↦ (2 * |C₀|) * (x * Real.exp (-x))) atTop (𝓝 0) := by
      simpa [mul_zero] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (2 * |C₀|)
    refine squeeze_zero' (eventually_ge_atTop (0 : ℝ) |>.mono fun x hx ↦ by positivity)
      (eventually_ge_atTop (1 : ℝ) |>.mono fun x hx ↦ ?_) hlim
    have hx2 : -x ^ 2 ≤ -x := by nlinarith
    calc _ ≤ |C₀| * (2 * x * Real.exp (-x)) := by gcongr
      _ = _ := by ring
  have ht2 : Tendsto (fun x : ℝ ↦ x ^ 2 * Real.exp (-(3 / 4) * x ^ 2)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ ↦ (4 / 3 : ℝ) * (((3 / 4 : ℝ) * x ^ 2) ^ 1 *
        Real.exp (-((3 / 4 : ℝ) * x ^ 2)))) atTop (𝓝 0) := by
      simpa [mul_zero] using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by norm_num))).const_mul
        (4 / 3 : ℝ)
    exact hlim.congr' (Eventually.of_forall fun x ↦ by simp only [pow_one]; rw [neg_mul]; ring)
  have hsum_zero : Tendsto (fun x : ℝ ↦ |C₀| * (2 * x * Real.exp (-x ^ 2)) +
      x ^ 2 * Real.exp (-(3 / 4) * x ^ 2) + 4 / x ^ 2) atTop (𝓝 0) := by
    simpa using (ht1.add ht2).add
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
  rw [Metric.tendsto_atTop] at hsum_zero ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hsum_zero ε hε
  refine ⟨max N 2, fun x hx ↦ ?_⟩
  simp only [Real.dist_eq, sub_zero] at hN ⊢
  have hx2 : 2 ≤ x := (le_max_right N 2).trans hx
  have hNn := hN x ((le_max_left N 2).trans hx)
  rw [abs_of_nonneg (by positivity)] at hNn
  exact (hbound x hx2).trans_lt hNn

/-- Leading large-$x$ positive-tail asymptotic of `erfiTPD T x₀ t x` (Eq. (58) repaired)
for arbitrary $x_0$ satisfying `erfiDoobH T 0 x₀ ≠ 0`. -/
theorem tendsto_erfiTPD_asymp_ratio {T t x₀ : ℝ} (hT : 0 < T) (ht : 0 < t)
    (hH0 : erfiDoobH T 0 x₀ ≠ 0) :
    Tendsto (fun x : ℝ ↦ erfiTPD T x₀ t x /
      (Real.sqrt (T + t) / (Real.pi * Real.sqrt t * x * erfiDoobH T 0 x₀) *
        Real.exp (-T * x ^ 2 / (2 * t * (T + t)) + x₀ * x / t - x₀ ^ 2 / (2 * t))))
      atTop (𝓝 1) := by
  have hTt : 0 < T + t := by linarith
  let u : ℝ → ℝ := fun x ↦ x / Real.sqrt (2 * (T + t))
  have hu_top : Tendsto u atTop atTop :=
    tendsto_id.atTop_div_const (Real.sqrt_pos.mpr (by positivity))
  have h_id : ∀ᶠ x : ℝ in atTop,
      erfiTPD T x₀ t x /
        (Real.sqrt (T + t) / (Real.pi * Real.sqrt t * x * erfiDoobH T 0 x₀) *
          Real.exp (-T * x ^ 2 / (2 * t * (T + t)) + x₀ * x / t - x₀ ^ 2 / (2 * t))) =
      (Real.exp ((u x) ^ 2) / (Real.sqrt Real.pi * u x))⁻¹ +
        Real.erfi (u x) / (Real.exp ((u x) ^ 2) / (Real.sqrt Real.pi * u x)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [erfiTPD_def, erfiDoobH_def T t x]
    simp only [gaussianPDFReal_def, Real.coe_toNNReal t ht.le]
    dsimp only [u]
    have hsq_2Tt : Real.sqrt (2 * (T + t)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsq_Tt : Real.sqrt (T + t) ≠ 0 := (Real.sqrt_pos.mpr hTt).ne'
    have hsq_t : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    have hsq_pi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hsq_2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hexp_prod : Real.exp (-(x - x₀) ^ 2 / (2 * t)) /
          Real.exp (-T * x ^ 2 / (2 * t * (T + t)) + x₀ * x / t - x₀ ^ 2 / (2 * t)) =
        (Real.exp (x ^ 2 / (2 * (T + t))))⁻¹ := by
      rw [← Real.exp_sub, ← Real.exp_neg]; congr 1; field_simp [ht.ne', hTt.ne']; ring
    have hpref : (Real.sqrt (2 * Real.pi * t))⁻¹ /
          (Real.sqrt (T + t) / (Real.pi * Real.sqrt t * x * erfiDoobH T 0 x₀)) /
          erfiDoobH T 0 x₀ =
        Real.sqrt Real.pi * x / Real.sqrt (2 * (T + t)) := by
      rw [show Real.sqrt (2 * Real.pi * t) =
          Real.sqrt 2 * Real.sqrt Real.pi * Real.sqrt t by
            rw [mul_assoc, Real.sqrt_mul two_pos.le, Real.sqrt_mul Real.pi_pos.le, mul_assoc],
        Real.sqrt_mul two_pos.le _]
      field_simp [hsq_2, hsq_pi, hsq_t, hsq_Tt, hH0, hx.ne']
      exact (Real.sq_sqrt Real.pi_pos.le).symm
    rw [div_pow, Real.sq_sqrt (by positivity),
      show (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(x - x₀) ^ 2 / (2 * t)) *
          ((1 + Real.erfi (x / Real.sqrt (2 * (T + t)))) / erfiDoobH T 0 x₀) /
        (Real.sqrt (T + t) / (Real.pi * Real.sqrt t * x * erfiDoobH T 0 x₀) *
          Real.exp (-T * x ^ 2 / (2 * t * (T + t)) + x₀ * x / t - x₀ ^ 2 / (2 * t))) =
        ((Real.sqrt (2 * Real.pi * t))⁻¹ /
          (Real.sqrt (T + t) / (Real.pi * Real.sqrt t * x * erfiDoobH T 0 x₀)) /
          erfiDoobH T 0 x₀) *
          (Real.exp (-(x - x₀) ^ 2 / (2 * t)) /
            Real.exp (-T * x ^ 2 / (2 * t * (T + t)) + x₀ * x / t - x₀ ^ 2 / (2 * t))) *
          (1 + Real.erfi (x / Real.sqrt (2 * (T + t)))) by ring,
      hexp_prod, hpref]
    field_simp [hsq_pi, hsq_2Tt, hx.ne']
  have hden_top : Tendsto (fun v : ℝ ↦ Real.exp (v ^ 2) / (Real.sqrt Real.pi * v)) atTop atTop := by
    refine tendsto_atTop_mono' atTop (eventually_ge_atTop (1 : ℝ) |>.mono fun v hv ↦ ?_)
      (tendsto_id.const_mul_atTop (inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)))
    calc (Real.sqrt Real.pi)⁻¹ * v = v ^ 2 / (Real.sqrt Real.pi * v) := by
          field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (by linarith : v ≠ 0)]
      _ ≤ Real.exp (v ^ 2) / (Real.sqrt Real.pi * v) := by
          gcongr; linarith [Real.add_one_le_exp (v ^ 2)]
  have h1 := tendsto_inv_atTop_zero.comp (hden_top.comp hu_top)
  have h2 := tendsto_erfi_div_exp_sq_div_sqrt_pi_mul.comp hu_top
  simpa using (h1.add h2).congr' (h_id.mono fun _ h ↦ h.symm)

/-- Leading large-$x$ positive-tail asymptotic of `erfiTPD T x₀ t x` (Eq. (58) repaired)
on the nonnegative half-line $x_0 \ge 0$. -/
theorem tendsto_erfiTPD_asymp_ratio_of_nonneg {T t x₀ : ℝ} (hT : 0 < T) (ht : 0 < t)
    (hx0 : 0 ≤ x₀) :
    Tendsto (fun x : ℝ ↦ erfiTPD T x₀ t x /
      (Real.sqrt (T + t) / (Real.pi * Real.sqrt t * x * erfiDoobH T 0 x₀) *
        Real.exp (-T * x ^ 2 / (2 * t * (T + t)) + x₀ * x / t - x₀ ^ 2 / (2 * t))))
      atTop (𝓝 1) :=
  tendsto_erfiTPD_asymp_ratio hT ht (erfiDoobH_ne_zero_of_nonneg hx0)

/-- Leading large-$x$ positive-tail asymptotic of `erfiTPD T 0 t x` (Eq. (58) repaired
at $x_0 = 0$). -/
theorem tendsto_erfiTPD_asymp_ratio_zero {T t : ℝ} (hT : 0 < T) (ht : 0 < t) :
    Tendsto (fun x : ℝ ↦ erfiTPD T 0 t x /
      (Real.sqrt (T + t) / (Real.pi * Real.sqrt t * x) *
        Real.exp (-T * x ^ 2 / (2 * t * (T + t))))) atTop (𝓝 1) := by
  have h := tendsto_erfiTPD_asymp_ratio_of_nonneg hT ht (le_refl (0 : ℝ))
  have hH00 : erfiDoobH T 0 0 = 1 := by simp [erfiDoobH_def]
  simpa only [hH00, mul_one, zero_mul, zero_div, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sub_zero] using h

end Asymptotics

/-! ### Section 5: Verified v4 counterexamples for Appendix B discrepancies -/

section AppendixBCounterexamples

/-- **Appendix B (Eq. (56)) negativity witness**: for any $T > 0$, $t > 0$, and
$x_0 \ge 0$, `erfiTPD T x₀ t` is strictly negative at $x = -\sqrt{2(T + t)}$. -/
theorem erfiTPD_neg_witness {T t x₀ : ℝ} (hT : 0 < T) (ht : 0 < t) (hx0 : 0 ≤ x₀) :
    erfiTPD T x₀ t (-Real.sqrt (2 * (T + t))) < 0 := by
  have hsq_pos : 0 < Real.sqrt (2 * (T + t)) := Real.sqrt_pos.mpr (by linarith)
  have hH_neg : erfiDoobH T t (-Real.sqrt (2 * (T + t))) < 0 := by
    rw [erfiDoobH_def, neg_div, div_self hsq_pos.ne', Real.erfi_neg]
    linarith [Real.one_lt_erfi_one]
  have hgauss_pos := gaussianPDFReal_pos x₀ t.toNNReal (-Real.sqrt (2 * (T + t)))
    (NNReal.coe_ne_zero.mp (by rw [Real.coe_toNNReal t ht.le]; exact ht.ne'))
  rw [erfiTPD_def]
  exact mul_neg_of_pos_of_neg hgauss_pos (div_neg_of_neg_of_pos hH_neg (erfiDoobH_pos hx0))

/-- **Appendix B (Eq. (56)) non-normalization on $(0, \infty)$**: for any $T > 0$ at
$t = T$ and $x_0 = 0$, the integral over $(0, \infty)$ satisfies
$\int_0^\infty \tilde{p}_T(0, 0 \mid x, T)\,dx \le \frac{1}{2} + \frac{\sqrt{2}}{\pi} < 1$. -/
theorem integral_Ioi_erfiTPD_lt_one {T : ℝ} (hT : 0 < T) :
    ∫ x in Set.Ioi (0 : ℝ), erfiTPD T 0 T x < 1 := by
  let a2 : ℝ := (Real.pi * Real.sqrt 2 * T)⁻¹
  have hgauss_int : IntegrableOn (fun x : ℝ ↦ gaussianPDFReal 0 T.toNNReal x) (Set.Ioi 0) :=
    (integrable_gaussianPDFReal 0 T.toNNReal).integrableOn
  have hgauss_val : ∫ x in Set.Ioi (0 : ℝ), gaussianPDFReal 0 T.toNNReal x = 1 / 2 := by
    have hfun : (fun x : ℝ ↦ gaussianPDFReal 0 T.toNNReal x) =
        fun x ↦ (Real.sqrt (2 * Real.pi * T))⁻¹ * Real.exp (-(1 / (2 * T)) * x ^ 2) :=
      funext fun x ↦ by
        simp only [gaussianPDFReal_def, Real.coe_toNNReal T hT.le, sub_zero]; ring_nf
    rw [hfun, integral_const_mul, integral_gaussian_Ioi,
      show Real.pi / (1 / (2 * T)) = 2 * Real.pi * T by field_simp [hT.ne']]
    field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * T)).ne']
  have htail_int : IntegrableOn (fun x : ℝ ↦ a2 * (x * Real.exp (-x ^ 2 / (4 * T))))
      (Set.Ioi 0) := by
    let ε : ℝ := 1 / (8 * T)
    have hε : 0 < ε := by positivity
    refine (((integrable_exp_neg_quad hε 0 0).const_mul
        (|a2| * (2 * Real.sqrt ε)⁻¹)).integrableOn).mono'
      ((by fun_prop : Continuous fun x : ℝ ↦
        a2 * (x * Real.exp (-x ^ 2 / (4 * T)))).aestronglyMeasurable)
      (ae_restrict_mem measurableSet_Ioi |>.mono fun x hx ↦ ?_)
    have hx_pos : 0 < x := hx
    have hux := abs_le_inv_two_sqrt_mul_exp hε x
    rw [abs_of_pos hx_pos] at hux
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hx_pos, abs_of_pos (Real.exp_pos _)]
    calc _ ≤ |a2| * ((2 * Real.sqrt ε)⁻¹ * Real.exp (ε * x ^ 2) * Real.exp (-x ^ 2 / (4 * T))) := by
          gcongr
      _ = |a2| * (2 * Real.sqrt ε)⁻¹ * Real.exp (-ε * x ^ 2 + 0 * x + 0) := by
          rw [mul_assoc _ (Real.exp _) (Real.exp _), ← mul_assoc |a2|, ← Real.exp_add,
            show ε * x ^ 2 + -x ^ 2 / (4 * T) = -ε * x ^ 2 + 0 * x + 0 by dsimp only [ε]; ring]
  have htail_val : ∫ x in Set.Ioi (0 : ℝ), a2 * (x * Real.exp (-x ^ 2 / (4 * T))) =
      Real.sqrt 2 / Real.pi := by
    have hd : ∀ x ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun y : ℝ ↦ -(2 * T) * Real.exp (-y ^ 2 / (4 * T)))
          (x * Real.exp (-x ^ 2 / (4 * T))) x := fun x _ ↦ by
      have he : HasDerivAt (fun y : ℝ ↦ Real.exp (-y ^ 2 / (4 * T)))
          (Real.exp (-x ^ 2 / (4 * T)) * (-2 * x / (4 * T))) x :=
        ((hasDerivAt_pow 2 x).fun_neg.div_const (4 * T)).exp.congr_deriv (by ring)
      refine (he.const_mul (-(2 * T))).congr_deriv ?_
      field_simp [hT.ne']; ring
    have hlim : Tendsto (fun y : ℝ ↦ -(2 * T) * Real.exp (-y ^ 2 / (4 * T))) atTop (𝓝 0) := by
      have hsq : Tendsto (fun y : ℝ ↦ -(y ^ 2 / (4 * T))) atTop atBot :=
        tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const
          (by positivity))
      simpa [neg_div] using (tendsto_exp_atBot.comp hsq).const_mul (-(2 * T))
    have ha2_ne : a2 ≠ 0 := by
      dsimp only [a2]
      exact inv_ne_zero (mul_ne_zero (mul_ne_zero Real.pi_ne_zero
        (Real.sqrt_pos.mpr two_pos).ne') hT.ne')
    have hint_sub : IntegrableOn (fun x : ℝ ↦ x * Real.exp (-x ^ 2 / (4 * T))) (Set.Ioi 0) :=
      MeasureTheory.Integrable.congr (htail_int.const_mul a2⁻¹)
        (ae_of_all _ fun x ↦ by dsimp only; field_simp [ha2_ne])
    have himp := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint_sub hlim
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      Real.exp_zero, mul_one, sub_neg_eq_add, zero_add] at himp
    rw [integral_const_mul, himp]
    dsimp only [a2]; field_simp [Real.pi_ne_zero, hT.ne', (Real.sqrt_pos.mpr two_pos).ne']
    rw [Real.sq_sqrt two_pos.le]
  have hle_dom : ∫ x in Set.Ioi (0 : ℝ), erfiTPD T 0 T x ≤ 1 / 2 + Real.sqrt 2 / Real.pi := by
    have h_pt : ∀ x ∈ Set.Ioi (0 : ℝ), erfiTPD T 0 T x ≤ gaussianPDFReal 0 T.toNNReal x +
        a2 * (x * Real.exp (-x ^ 2 / (4 * T))) := by
      intro x hx
      have hx_pos : 0 < x := hx
      have hH00 : erfiDoobH T 0 0 = 1 := by simp [erfiDoobH_def]
      have h_erfi_bd : Real.erfi (x / Real.sqrt (4 * T)) ≤
          2 / Real.sqrt Real.pi * (x / Real.sqrt (4 * T)) * Real.exp (x ^ 2 / (4 * T)) := by
        have h1 := abs_erfi_le_two_div_sqrt_pi_mul_abs_mul_exp (x / Real.sqrt (4 * T))
        have hnn : 0 ≤ x / Real.sqrt (4 * T) := div_nonneg hx_pos.le (Real.sqrt_nonneg _)
        rwa [abs_of_nonneg (Real.erfi_nonneg hnn), abs_of_nonneg hnn, div_pow,
          Real.sq_sqrt (by positivity)] at h1
      rw [erfiTPD_def, hH00, div_one, erfiDoobH_def, show 2 * (T + T) = 4 * T by ring, mul_add,
        mul_one]
      have hprod_eq : gaussianPDFReal 0 T.toNNReal x * (2 / Real.sqrt Real.pi *
          (x / Real.sqrt (4 * T)) * Real.exp (x ^ 2 / (4 * T))) =
          a2 * (x * Real.exp (-x ^ 2 / (4 * T))) := by
        simp only [gaussianPDFReal_def, Real.coe_toNNReal T hT.le, sub_zero]
        have hpref : (Real.sqrt (2 * Real.pi * T))⁻¹ * (2 / Real.sqrt Real.pi *
            (Real.sqrt (4 * T))⁻¹) = a2 := by
          dsimp only [a2]
          rw [← sq_eq_sq₀ (by positivity) (by positivity)]
          simp only [mul_pow, inv_pow, div_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi * T),
            Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt (by positivity : 0 ≤ 4 * T),
            Real.sq_sqrt two_pos.le]
          field_simp [Real.pi_ne_zero, hT.ne']; ring
        have hexp : Real.exp (-x ^ 2 / (2 * T)) * Real.exp (x ^ 2 / (4 * T)) =
            Real.exp (-x ^ 2 / (4 * T)) := by rw [← Real.exp_add]; congr 1; ring
        calc (Real.sqrt (2 * Real.pi * T))⁻¹ * Real.exp (-x ^ 2 / (2 * T)) *
              (2 / Real.sqrt Real.pi * (x / Real.sqrt (4 * T)) * Real.exp (x ^ 2 / (4 * T)))
            = ((Real.sqrt (2 * Real.pi * T))⁻¹ * (2 / Real.sqrt Real.pi *
                (Real.sqrt (4 * T))⁻¹)) * (x * (Real.exp (-x ^ 2 / (2 * T)) *
                Real.exp (x ^ 2 / (4 * T)))) := by ring
          _ = a2 * (x * Real.exp (-x ^ 2 / (4 * T))) := by rw [hpref, hexp]
      calc gaussianPDFReal 0 T.toNNReal x +
              gaussianPDFReal 0 T.toNNReal x * Real.erfi (x / Real.sqrt (4 * T))
          ≤ gaussianPDFReal 0 T.toNNReal x + gaussianPDFReal 0 T.toNNReal x *
              (2 / Real.sqrt Real.pi * (x / Real.sqrt (4 * T)) * Real.exp (x ^ 2 / (4 * T))) := by
            gcongr; exact gaussianPDFReal_nonneg _ _ _
        _ = gaussianPDFReal 0 T.toNNReal x + a2 * (x * Real.exp (-x ^ 2 / (4 * T))) := by
            rw [hprod_eq]
    have hmono := setIntegral_mono_on (integrable_erfiTPD hT hT 0).integrableOn
      (hgauss_int.add htail_int) measurableSet_Ioi h_pt
    have hadd : ∫ x in Set.Ioi (0 : ℝ),
        (gaussianPDFReal 0 T.toNNReal x + a2 * (x * Real.exp (-x ^ 2 / (4 * T)))) =
        1 / 2 + Real.sqrt 2 / Real.pi := by
      rw [← hgauss_val, ← htail_val]; exact integral_add hgauss_int htail_int
    exact hmono.trans_eq hadd
  have hsq2_lt : 2 * Real.sqrt 2 < Real.pi := by
    have h8 : 2 * Real.sqrt 2 < 3 := by
      rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) from (Real.sqrt_sq (by norm_num)).symm,
        show 2 * Real.sqrt 2 = Real.sqrt (2 ^ 2 * 2) by
          rw [Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq zero_le_two]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith [Real.pi_gt_three]
  have hdiv : Real.sqrt 2 / Real.pi < 1 / 2 :=
    (div_lt_div_iff₀ Real.pi_pos two_pos).mpr (by linarith)
  linarith

/-- **Appendix B (Eq. (56)) non-normalization witness**:
$\int_0^\infty \tilde{p}_T(0, 0 \mid x, T)\,dx \ne 1$ for every $T > 0$. -/
theorem integral_Ioi_erfiTPD_ne_one {T : ℝ} (hT : 0 < T) :
    ∫ x in Set.Ioi (0 : ℝ), erfiTPD T 0 T x ≠ 1 :=
  (integral_Ioi_erfiTPD_lt_one hT).ne

/-- **Appendix B (Eq. (55)) counterexample**: replacing $n!$ by either $2\cdot n!$ or
$(2n)!$ disagrees with the `erfi` power-series coefficient at $n = 2$ ($2 \cdot 2! = 4$ and
$(2\cdot 2)! = 24$ vs $2! = 2$), and the $2 \cdot n!$ series sums to $\frac{1}{2}\mathrm{Erfi}(1)
\ne \mathrm{Erfi}(1)$. -/
theorem literalErfiSeries_ne :
    ((2 * (1 : ℝ) / Real.sqrt Real.pi) *
      ((Real.Gamma (1 / 2 + (2 : ℕ)) * Real.Gamma (3 / 2)) /
        (Real.Gamma (3 / 2 + (2 : ℕ)) * Real.Gamma (1 / 2))) *
      ((1 : ℝ) ^ (2 * 2) / (2 * ((2 : ℕ)! : ℝ))) ≠
    (2 * (1 : ℝ) / Real.sqrt Real.pi) *
      ((Real.Gamma (1 / 2 + (2 : ℕ)) * Real.Gamma (3 / 2)) /
        (Real.Gamma (3 / 2 + (2 : ℕ)) * Real.Gamma (1 / 2))) *
      ((1 : ℝ) ^ (2 * 2) / ((2 : ℕ)! : ℝ))) ∧
    ((2 * (1 : ℝ) / Real.sqrt Real.pi) *
      ((Real.Gamma (1 / 2 + (2 : ℕ)) * Real.Gamma (3 / 2)) /
        (Real.Gamma (3 / 2 + (2 : ℕ)) * Real.Gamma (1 / 2))) *
      ((1 : ℝ) ^ (2 * 2) / (((2 * 2 : ℕ)! : ℕ) : ℝ)) ≠
    (2 * (1 : ℝ) / Real.sqrt Real.pi) *
      ((Real.Gamma (1 / 2 + (2 : ℕ)) * Real.Gamma (3 / 2)) /
        (Real.Gamma (3 / 2 + (2 : ℕ)) * Real.Gamma (1 / 2))) *
      ((1 : ℝ) ^ (2 * 2) / ((2 : ℕ)! : ℝ))) ∧
    (∑' n : ℕ, (2 * (1 : ℝ) / Real.sqrt Real.pi) *
      ((Real.Gamma (1 / 2 + n) * Real.Gamma (3 / 2)) /
        (Real.Gamma (3 / 2 + n) * Real.Gamma (1 / 2))) *
      ((1 : ℝ) ^ (2 * n) / (2 * (n ! : ℝ)))) ≠ Real.erfi 1 := by
  have hfac : (2 * (1 : ℝ) / Real.sqrt Real.pi) *
      ((Real.Gamma (1 / 2 + (2 : ℕ)) * Real.Gamma (3 / 2)) /
        (Real.Gamma (3 / 2 + (2 : ℕ)) * Real.Gamma (1 / 2))) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have heq : (1 : ℝ) ^ (2 * 2) / (2 * ((2 : ℕ)! : ℝ)) =
        (1 : ℝ) ^ (2 * 2) / ((2 : ℕ)! : ℝ) :=
      mul_left_cancel₀ hfac h
    norm_num [Nat.factorial] at heq
  · intro h
    have heq : (1 : ℝ) ^ (2 * 2) / (((2 * 2 : ℕ)! : ℕ) : ℝ) =
        (1 : ℝ) ^ (2 * 2) / ((2 : ℕ)! : ℝ) :=
      mul_left_cancel₀ hfac h
    norm_num [Nat.factorial] at heq
  · have hhalf := (erfi_hasSum_gamma 1).mul_left (1 / 2 : ℝ)
    have hcongr : (fun n : ℕ ↦ (2 * (1 : ℝ) / Real.sqrt Real.pi) *
        ((Real.Gamma (1 / 2 + n) * Real.Gamma (3 / 2)) /
          (Real.Gamma (3 / 2 + n) * Real.Gamma (1 / 2))) *
        ((1 : ℝ) ^ (2 * n) / (2 * (n ! : ℝ)))) =
        fun n : ℕ ↦ (1 / 2 : ℝ) * ((2 * (1 : ℝ) / Real.sqrt Real.pi) *
          ((Real.Gamma (1 / 2 + n) * Real.Gamma (3 / 2)) /
            (Real.Gamma (3 / 2 + n) * Real.Gamma (1 / 2))) *
          ((1 : ℝ) ^ (2 * n) / (n ! : ℝ))) := funext fun n ↦ by ring
    rw [hcongr, hhalf.tsum_eq]
    linarith [Real.one_lt_erfi_one]

/-- **Appendix B (Eq. (57)) counterexample**: the literal ratio
$\mathrm{Erfi}(x) / (e^x / (2x))$ diverges to $+\infty$ as $x \to +\infty$ and therefore does not
converge to $1$. -/
theorem literalErfiAsymp_ne :
    Tendsto (fun x : ℝ ↦ Real.erfi x / (Real.exp x / (2 * x))) atTop atTop ∧
      ¬ Tendsto (fun x : ℝ ↦ Real.erfi x / (Real.exp x / (2 * x))) atTop (𝓝 1) := by
  have hlim : Tendsto (fun x : ℝ ↦ Real.erfi x / (Real.exp x / (2 * x))) atTop atTop := by
    have hid : ∀ᶠ x : ℝ in atTop,
        Real.erfi x / (Real.exp x / (2 * x)) =
          (Real.erfi x / (Real.exp (x ^ 2) / (Real.sqrt Real.pi * x))) *
            (2 / Real.sqrt Real.pi) * Real.exp (x ^ 2 - x) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [Real.exp_sub]
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', hx.ne',
        (Real.exp_pos x).ne', (Real.exp_pos (x ^ 2)).ne']
    have h12 : Tendsto (fun x : ℝ ↦
        (Real.erfi x / (Real.exp (x ^ 2) / (Real.sqrt Real.pi * x))) * (2 / Real.sqrt Real.pi))
        atTop (𝓝 (1 * (2 / Real.sqrt Real.pi))) :=
      tendsto_erfi_div_exp_sq_div_sqrt_pi_mul.mul tendsto_const_nhds
    have hpoly : Tendsto (fun x : ℝ ↦ x ^ 2 - x) atTop atTop := by
      rw [show (fun x : ℝ ↦ x ^ 2 - x) = fun x ↦ x * (x - 1) from funext fun x ↦ by ring]
      exact tendsto_id.atTop_mul_atTop₀ (tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
    refine (Tendsto.pos_mul_atTop (by positivity) h12 (Real.tendsto_exp_atTop.comp hpoly)).congr' ?_
    exact hid.mono fun _ h ↦ h.symm
  exact ⟨hlim, fun h1 ↦ not_tendsto_nhds_of_tendsto_atTop hlim 1 h1⟩

/-- **Appendix B (Eq. (58)) asymptotic ratio at $x_0 = 0$**: for any $T > 0$ and $t > 0$,
the ratio of `erfiTPD T 0 t x` to the literal Eq. (58) expression converges to
$(\pi \sqrt{2 t})^{-1}$ as $x \to +\infty$. -/
theorem tendsto_literalAsyb_zero_ratio {T t : ℝ} (hT : 0 < T) (ht : 0 < t) :
    Tendsto (fun x : ℝ ↦ erfiTPD T 0 t x /
      (Real.sqrt (2 * (T + t)) / x * Real.exp (-T * x ^ 2 / (2 * t * (T + t)))))
      atTop (𝓝 (Real.pi * Real.sqrt (2 * t))⁻¹) := by
  have hTt : 0 < T + t := by linarith
  have hlim : Tendsto (fun x : ℝ ↦ (erfiTPD T 0 t x /
      (Real.sqrt (T + t) / (Real.pi * Real.sqrt t * x) *
        Real.exp (-T * x ^ 2 / (2 * t * (T + t))))) *
      (Real.pi * Real.sqrt (2 * t))⁻¹)
      atTop (𝓝 (1 * (Real.pi * Real.sqrt (2 * t))⁻¹)) :=
    (tendsto_erfiTPD_asymp_ratio_zero hT ht).mul tendsto_const_nhds
  rw [one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hsq_2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hsq_t : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hsq_Tt : Real.sqrt (T + t) ≠ 0 := (Real.sqrt_pos.mpr hTt).ne'
  have hexp : Real.exp (-T * x ^ 2 / (2 * t * (T + t))) ≠ 0 := (Real.exp_pos _).ne'
  rw [Real.sqrt_mul two_pos.le t, Real.sqrt_mul two_pos.le (T + t)]
  field_simp [Real.pi_ne_zero, hsq_2, hsq_t, hsq_Tt, hx.ne', hexp]

/-- **Appendix B (Eq. (58)) counterexample at $x_0 = 0$**: for any $T > 0$ and $t > 0$
with $t \ne 1 / (2\pi^2)$ (for instance, $t = 1$), the ratio of `erfiTPD T 0 t x` to literal
Eq. (58) converges to $(\pi \sqrt{2 t})^{-1} \ne 1$ and hence does not converge to $1$. -/
theorem literalErfiAsyb_zero_ne {T t : ℝ} (hT : 0 < T) (ht : 0 < t)
    (ht_ne : t ≠ 1 / (2 * Real.pi ^ 2)) :
    Tendsto (fun x : ℝ ↦ erfiTPD T 0 t x /
      (Real.sqrt (2 * (T + t)) / x * Real.exp (-T * x ^ 2 / (2 * t * (T + t)))))
      atTop (𝓝 (Real.pi * Real.sqrt (2 * t))⁻¹) ∧
      (Real.pi * Real.sqrt (2 * t))⁻¹ ≠ 1 ∧
      ¬ Tendsto (fun x : ℝ ↦ erfiTPD T 0 t x /
        (Real.sqrt (2 * (T + t)) / x * Real.exp (-T * x ^ 2 / (2 * t * (T + t)))))
        atTop (𝓝 1) := by
  have hlim := tendsto_literalAsyb_zero_ratio hT ht
  have hne : (Real.pi * Real.sqrt (2 * t))⁻¹ ≠ 1 := by
    intro h_eq
    have hmul : Real.pi * Real.sqrt (2 * t) = 1 := inv_eq_one.mp h_eq
    have hsq : (Real.pi * Real.sqrt (2 * t)) ^ 2 = 1 := by rw [hmul, one_pow]
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    apply ht_ne
    field_simp [Real.pi_ne_zero]
    linarith
  exact ⟨hlim, hne, fun h1 ↦ hne (tendsto_nhds_unique hlim h1)⟩

/-- **Appendix B (Eq. (58)) divergence witness for $x_0 > 0$**: for any $T > 0$,
$t > 0$, and $x_0 > 0$, the ratio of `erfiTPD T x₀ t x` to the literal Eq. (58) expression
diverges to $+\infty$ as $x \to +\infty$. -/
theorem tendsto_literalAsyb_pos_atTop {T t x₀ : ℝ} (hT : 0 < T) (ht : 0 < t) (hx0 : 0 < x₀) :
    Tendsto (fun x : ℝ ↦ erfiTPD T x₀ t x /
      (Real.sqrt (2 * (T + t)) / x * Real.exp (-T * x ^ 2 / (2 * t * (T + t)))))
      atTop atTop := by
  have hTt : 0 < T + t := by linarith
  have hH0_pos : 0 < erfiDoobH T 0 x₀ := erfiDoobH_pos hx0.le
  let c : ℝ := (Real.pi * Real.sqrt (2 * t) * erfiDoobH T 0 x₀)⁻¹
  have hc_pos : 0 < c := by positivity
  have hid : ∀ᶠ x : ℝ in atTop,
      erfiTPD T x₀ t x /
        (Real.sqrt (2 * (T + t)) / x * Real.exp (-T * x ^ 2 / (2 * t * (T + t)))) =
      (erfiTPD T x₀ t x /
        (Real.sqrt (T + t) / (Real.pi * Real.sqrt t * x * erfiDoobH T 0 x₀) *
          Real.exp (-T * x ^ 2 / (2 * t * (T + t)) + x₀ * x / t - x₀ ^ 2 / (2 * t)))) *
        c * Real.exp (x₀ * x / t - x₀ ^ 2 / (2 * t)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hsq_2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hsq_t : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    have hsq_Tt : Real.sqrt (T + t) ≠ 0 := (Real.sqrt_pos.mpr hTt).ne'
    have hexp_a : Real.exp (-T * x ^ 2 / (2 * t * (T + t))) ≠ 0 := (Real.exp_pos _).ne'
    have hexp_b : Real.exp (x₀ * x / t - x₀ ^ 2 / (2 * t)) ≠ 0 := (Real.exp_pos _).ne'
    rw [show -T * x ^ 2 / (2 * t * (T + t)) + x₀ * x / t - x₀ ^ 2 / (2 * t) =
        (-T * x ^ 2 / (2 * t * (T + t))) + (x₀ * x / t - x₀ ^ 2 / (2 * t)) by ring,
      Real.exp_add]
    dsimp only [c]
    rw [Real.sqrt_mul two_pos.le t, Real.sqrt_mul two_pos.le (T + t)]
    field_simp [Real.pi_ne_zero, hsq_2, hsq_t, hsq_Tt, hH0_pos.ne', hx.ne', hexp_a, hexp_b]
  have h1 : Tendsto (fun x : ℝ ↦
      (erfiTPD T x₀ t x /
        (Real.sqrt (T + t) / (Real.pi * Real.sqrt t * x * erfiDoobH T 0 x₀) *
          Real.exp (-T * x ^ 2 / (2 * t * (T + t)) + x₀ * x / t - x₀ ^ 2 / (2 * t)))) * c)
      atTop (𝓝 (1 * c)) :=
    (tendsto_erfiTPD_asymp_ratio hT ht hH0_pos.ne').mul tendsto_const_nhds
  have hlin : Tendsto (fun x : ℝ ↦ x₀ * x / t - x₀ ^ 2 / (2 * t)) atTop atTop := by
    rw [show (fun x : ℝ ↦ x₀ * x / t - x₀ ^ 2 / (2 * t)) =
        fun x ↦ (x₀ / t) * x + (-x₀ ^ 2 / (2 * t)) from funext fun x ↦ by ring]
    exact (tendsto_id.const_mul_atTop (div_pos hx0 ht)).atTop_add tendsto_const_nhds
  refine (Tendsto.pos_mul_atTop (by positivity) h1 (Real.tendsto_exp_atTop.comp hlin)).congr' ?_
  exact hid.mono fun _ h ↦ h.symm

/-- **Appendix B (Eq. (58)) counterexample for $x_0 > 0$**: for any $T > 0$, $t > 0$,
and $x_0 > 0$, the ratio of `erfiTPD T x₀ t x` to literal Eq. (58) does not converge to $1$,
and remains non-convergent to $1$ under arbitrary constant rescaling of Eq. (58). -/
theorem literalErfiAsyb_pos_ne {T t x₀ : ℝ} (hT : 0 < T) (ht : 0 < t) (hx0 : 0 < x₀) :
    ¬ Tendsto (fun x : ℝ ↦ erfiTPD T x₀ t x /
        (Real.sqrt (2 * (T + t)) / x * Real.exp (-T * x ^ 2 / (2 * t * (T + t)))))
      atTop (𝓝 1) ∧
    ∀ c : ℝ, ¬ Tendsto (fun x : ℝ ↦ erfiTPD T x₀ t x /
      (c * (Real.sqrt (2 * (T + t)) / x * Real.exp (-T * x ^ 2 / (2 * t * (T + t))))))
      atTop (𝓝 1) := by
  have hlim := tendsto_literalAsyb_pos_atTop hT ht hx0
  refine ⟨not_tendsto_nhds_of_tendsto_atTop hlim 1, fun c hc ↦ ?_⟩
  by_cases hc0 : c = 0
  · simp only [hc0, zero_mul, div_zero] at hc
    exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hc)
  · have hc' : Tendsto (fun x : ℝ ↦ erfiTPD T x₀ t x /
        (Real.sqrt (2 * (T + t)) / x * Real.exp (-T * x ^ 2 / (2 * t * (T + t)))))
        atTop (𝓝 (1 * c)) := by
      simpa only [mul_comm c, ← div_div, div_mul_cancel₀ _ hc0] using hc.mul_const c
    exact not_tendsto_nhds_of_tendsto_atTop hlim (1 * c) hc'

end AppendixBCounterexamples

end Papers.arxiv_2301_09225

end
