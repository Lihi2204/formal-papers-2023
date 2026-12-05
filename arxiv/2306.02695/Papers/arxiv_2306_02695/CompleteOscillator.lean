module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Fernandez de Cordoba, J. M. Isidro,
   Rudranil Roy, "Thermality of the zero-point length and gravitational selfduality",
   arXiv:2306.02695 (v1), https://arxiv.org/abs/2306.02695v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_02695.ThermalKernels

import PaperLib.Analysis.QuantitativeRectifiability.HeatKernel
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder

/-!
# The Complete Harmonic Oscillator: Trace Integrals, Thermal Width, and Inverse Temperature

This module formalizes the trace-partition integrals, normalized thermal density, thermally induced
zero-point length, ground-state comparison, and Boltzmann statistical trace identity of the complete
harmonic oscillator from Sections 2.2.1–2.2.2 of `arXiv:2306.02695v1`.

## Main declarations

- `integrable_rhoHoDiag`, `integral_rhoHoDiag`, `integral_rhoHoAltDiag`,
  `integral_rhoHoEvenDiag`, `integral_rhoHoOddDiag`: Gaussian trace evaluations recovering
  `zHo`, `zHoEven`, `zHoOdd`.
- `inv_zHo_mul_rhoHoDiag_nonneg`, `integral_inv_zHo_mul_rhoHoDiag`: nonnegativity and unit
  normalization of the thermal probability density $Z_{\mathrm{ho}}(\beta)^{-1}
  \varrho_{\mathrm{ho}}(q; \beta)$.
- `thermalLengthScale`, `rhoHoDiag_eq_thermal`, `tendsto_thermalLengthScale_atTop`: thermal
  Gaussian width $\lambda(\beta) = \lambda_0\sqrt{\coth(\beta\hbar\omega / 2)}$ and its
  zero-temperature limit $\lambda_0$.
- `thermalMeanPositionHo`, `thermalSecondMomentHo`, `thermalMeanSqDevHo`: thermal position
  moments $(Q)_{\mathrm{ho}} = 0$ and $(\Delta Q)_{\mathrm{ho}}^2 = \frac{1}{2}\lambda^2(\beta)$.
- `betaHo`, `thermalMeanSqDevHo_betaHo_eq`, `thermalMeanSqDevHo_eq_half_sq_iff`: unique
  inverse temperature $\beta_{\mathrm{ho}}$ matching a zero-point length $L > \lambda_0$.
- `thermalMeanPositionHo_eq_inner_positionOp_zero`, `inner_positionSqOp_zero_eq_half_sq`,
  `hasSum_boltzmann_mul_inner_positionSqOp`: ground-state ($n = 0$) quantum-vs-thermal moment
  comparison and Boltzmann statistical trace identity for $Q^2$.

## Source correspondence

- `main.tex` (`arXiv:2306.02695v1`):
  - Section 2.2.1: `integral_rhoHoEvenDiag`, `integral_rhoHoOddDiag`,
    `integral_rhoHoEvenDiag_eq_zHoEven`, `integral_rhoHoOddDiag_eq_zHoOdd`.
  - Section 2.2.2:
    - `\label{setenta}`, `\label{setentuno}`: `thermalLengthScale`, `rhoHoDiag_eq_thermal`,
      `tendsto_thermalLengthScale_atTop`.
    - `\label{500}` (and lines 186–187): `integral_rhoHoDiag`, `inv_zHo_mul_rhoHoDiag_nonneg`,
      `integral_inv_zHo_mul_rhoHoDiag`.
    - `\label{setentados}`, `\label{setentatres}`: `thermalMeanPositionHo_eq_zero`,
      `thermalSecondMomentHo_eq`, `thermalMeanSqDevHo_eq`,
      `hasSum_boltzmann_mul_inner_positionSqOp`.
    - `\label{cuatrocientosocho}`, `\label{setentacinco}`: `betaHo`, `betaHo_pos`,
      `thermalMeanSqDevHo_betaHo_eq`, `thermalMeanSqDevHo_eq_half_sq_iff`.
    - `\label{490}` (lines 214–220): `thermalMeanPositionHo_eq_inner_positionOp_zero`,
      `inner_positionSqOp_zero_eq_half_sq`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2306_02695

/-! ### 1. Partition Function Trace Integrals -/

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

/-- Integrability of the diagonal thermal density `rhoHoDiag` on `ℝ`. -/
theorem integrable_rhoHoDiag {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    Integrable (fun q : ℝ ↦ rhoHoDiag lam0 beta hbar omega q) := by
  have ha : 0 < Real.tanh (beta * hbar * omega / 2) / lam0 ^ 2 :=
    div_pos (tanh_pos_of_pos (half_pos hpos)) (sq_pos_of_pos hlam)
  have hfn : (fun q : ℝ ↦ rhoHoDiag lam0 beta hbar omega q) = fun q : ℝ ↦
      (lam0 * Real.sqrt (2 * Real.pi * Real.sinh (beta * hbar * omega)))⁻¹ *
        Real.exp (-(Real.tanh (beta * hbar * omega / 2) / lam0 ^ 2) * q ^ 2) := by
    ext q; rw [rhoHoDiag_def]; congr 2; ring
  rw [hfn]
  exact (integrable_exp_neg_mul_sq ha).const_mul _

/-- Integrability of the alternating diagonal density `rhoHoAltDiag` on `ℝ`. -/
theorem integrable_rhoHoAltDiag {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    Integrable (fun q : ℝ ↦ rhoHoAltDiag lam0 beta hbar omega q) := by
  have ha : 0 < Real.coth (beta * hbar * omega / 2) / lam0 ^ 2 :=
    div_pos (Real.coth_pos_of_pos (half_pos hpos)) (sq_pos_of_pos hlam)
  have hfn : (fun q : ℝ ↦ rhoHoAltDiag lam0 beta hbar omega q) = fun q : ℝ ↦
      (lam0 * Real.sqrt (2 * Real.pi * Real.sinh (beta * hbar * omega)))⁻¹ *
        Real.exp (-(Real.coth (beta * hbar * omega / 2) / lam0 ^ 2) * q ^ 2) := by
    ext q; rw [rhoHoAltDiag_def]; congr 2; ring
  rw [hfn]
  exact (integrable_exp_neg_mul_sq ha).const_mul _

/-- Integrability of the even-parity diagonal density `rhoHoEvenDiag` on `ℝ`. -/
theorem integrable_rhoHoEvenDiag {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    Integrable (fun q : ℝ ↦ rhoHoEvenDiag lam0 beta hbar omega q) := by
  simp_rw [rhoHoEvenDiag_eq_add]
  exact ((integrable_rhoHoDiag hlam hpos).add (integrable_rhoHoAltDiag hlam hpos)).div_const 2

/-- Integrability of the odd-parity diagonal density `rhoHoOddDiag` on `ℝ`. -/
theorem integrable_rhoHoOddDiag {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    Integrable (fun q : ℝ ↦ rhoHoOddDiag lam0 beta hbar omega q) := by
  simp_rw [rhoHoOddDiag_eq_sub]
  exact ((integrable_rhoHoDiag hlam hpos).sub (integrable_rhoHoAltDiag hlam hpos)).div_const 2

/-- Trace integral $\int_{-\infty}^{\infty} \varrho_{\mathrm{ho}}(q; \beta)\,dq =
\frac{1}{2}\mathrm{csch}(\beta\hbar\omega / 2)$. -/
theorem integral_rhoHoDiag_eq_csch {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    ∫ q : ℝ, rhoHoDiag lam0 beta hbar omega q =
      (1 / 2 : ℝ) * Real.csch (beta * hbar * omega / 2) := by
  set x : ℝ := beta * hbar * omega
  have hsh_h : 0 < Real.sinh (x / 2) := Real.sinh_pos_iff.mpr (half_pos hpos)
  have hch_h : 0 < Real.cosh (x / 2) := Real.cosh_pos (x / 2)
  have hfn : (fun q : ℝ ↦ rhoHoDiag lam0 beta hbar omega q) = fun q : ℝ ↦
      (lam0 * Real.sqrt (2 * Real.pi * Real.sinh x))⁻¹ *
        Real.exp (-(Real.tanh (x / 2) / lam0 ^ 2) * q ^ 2) := by
    ext q; rw [rhoHoDiag_def]; congr 2; ring
  rw [hfn, integral_const_mul, integral_gaussian (Real.tanh (x / 2) / lam0 ^ 2), Real.csch_def]
  have hrad1 : Real.pi / (Real.tanh (x / 2) / lam0 ^ 2) =
      (Real.pi * Real.cosh (x / 2) / Real.sinh (x / 2)) * lam0 ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hlam.ne', hsh_h.ne', hch_h.ne']
  have hrad2 : 2 * Real.pi * Real.sinh x =
      (2 * Real.sinh (x / 2)) ^ 2 * (Real.pi * Real.cosh (x / 2) / Real.sinh (x / 2)) := by
    rw [show Real.sinh x = 2 * Real.sinh (x / 2) * Real.cosh (x / 2) by
      simpa [two_mul] using Real.sinh_two_mul (x / 2)]
    field_simp [hsh_h.ne']
  rw [hrad1, hrad2, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity), Real.sqrt_sq hlam.le]
  have hs_ne : Real.sqrt (Real.pi * Real.cosh (x / 2) / Real.sinh (x / 2)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hlam.ne', hsh_h.ne', hs_ne]

/-- Trace integral $\int_{-\infty}^{\infty} \varrho_{\mathrm{ho}}(q; \beta)\,dq =
Z_{\mathrm{ho}}(\beta)$. -/
theorem integral_rhoHoDiag {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    ∫ q : ℝ, rhoHoDiag lam0 beta hbar omega q = zHo beta hbar omega :=
  (integral_rhoHoDiag_eq_csch hlam hpos).trans (zHo_eq hpos).symm

/-- Alternating trace integral $\int_{-\infty}^{\infty}
\varrho_{\mathrm{ho}}^{\mathrm{alt}}(q; \beta)\,dq =
\frac{1}{2}\mathrm{sech}(\beta\hbar\omega / 2)$. -/
theorem integral_rhoHoAltDiag {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    ∫ q : ℝ, rhoHoAltDiag lam0 beta hbar omega q =
      (1 / 2 : ℝ) * Real.sech (beta * hbar * omega / 2) := by
  set x : ℝ := beta * hbar * omega
  have hsh_h : 0 < Real.sinh (x / 2) := Real.sinh_pos_iff.mpr (half_pos hpos)
  have hch_h : 0 < Real.cosh (x / 2) := Real.cosh_pos (x / 2)
  have hfn : (fun q : ℝ ↦ rhoHoAltDiag lam0 beta hbar omega q) = fun q : ℝ ↦
      (lam0 * Real.sqrt (2 * Real.pi * Real.sinh x))⁻¹ *
        Real.exp (-(Real.coth (x / 2) / lam0 ^ 2) * q ^ 2) := by
    ext q; rw [rhoHoAltDiag_def]; congr 2; ring
  rw [hfn, integral_const_mul, integral_gaussian (Real.coth (x / 2) / lam0 ^ 2), Real.sech_def]
  have hrad1 : Real.pi / (Real.coth (x / 2) / lam0 ^ 2) =
      (Real.pi * Real.sinh (x / 2) / Real.cosh (x / 2)) * lam0 ^ 2 := by
    rw [Real.coth_def]
    field_simp [hlam.ne', hsh_h.ne', hch_h.ne']
  have hrad2 : 2 * Real.pi * Real.sinh x =
      (2 * Real.cosh (x / 2)) ^ 2 * (Real.pi * Real.sinh (x / 2) / Real.cosh (x / 2)) := by
    rw [show Real.sinh x = 2 * Real.sinh (x / 2) * Real.cosh (x / 2) by
      simpa [two_mul] using Real.sinh_two_mul (x / 2)]
    field_simp [hch_h.ne']
  rw [hrad1, hrad2, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity), Real.sqrt_sq hlam.le]
  have hs_ne : Real.sqrt (Real.pi * Real.sinh (x / 2) / Real.cosh (x / 2)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hlam.ne', hch_h.ne', hs_ne]

/-- Even-parity integral $\int_{-\infty}^{\infty}
\varrho_{\mathrm{ho}}^{\mathrm{even}}(q; \beta)\,dq =
\frac{1}{4}\mathrm{csch}(\beta\hbar\omega / 2) +
\frac{1}{4}\mathrm{sech}(\beta\hbar\omega / 2)$. -/
theorem integral_rhoHoEvenDiag {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    ∫ q : ℝ, rhoHoEvenDiag lam0 beta hbar omega q =
      (1 / 4 : ℝ) * Real.csch (beta * hbar * omega / 2) +
        (1 / 4 : ℝ) * Real.sech (beta * hbar * omega / 2) := by
  simp_rw [rhoHoEvenDiag_eq_add]
  rw [integral_div, integral_add (integrable_rhoHoDiag hlam hpos)
    (integrable_rhoHoAltDiag hlam hpos), integral_rhoHoDiag_eq_csch hlam hpos,
    integral_rhoHoAltDiag hlam hpos]
  ring

/-- Even-parity integral equals `zHoEven`. -/
theorem integral_rhoHoEvenDiag_eq_zHoEven {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    ∫ q : ℝ, rhoHoEvenDiag lam0 beta hbar omega q = zHoEven beta hbar omega := by
  rw [integral_rhoHoEvenDiag hlam hpos, csch_half_add_sech_half hpos.ne', zHoEven_eq hpos]

/-- Odd-parity integral $\int_{-\infty}^{\infty}
\varrho_{\mathrm{ho}}^{\mathrm{odd}}(q; \beta)\,dq =
\frac{1}{4}\mathrm{csch}(\beta\hbar\omega / 2) -
\frac{1}{4}\mathrm{sech}(\beta\hbar\omega / 2)$. -/
theorem integral_rhoHoOddDiag {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    ∫ q : ℝ, rhoHoOddDiag lam0 beta hbar omega q =
      (1 / 4 : ℝ) * Real.csch (beta * hbar * omega / 2) -
        (1 / 4 : ℝ) * Real.sech (beta * hbar * omega / 2) := by
  simp_rw [rhoHoOddDiag_eq_sub]
  rw [integral_div, integral_sub (integrable_rhoHoDiag hlam hpos)
    (integrable_rhoHoAltDiag hlam hpos), integral_rhoHoDiag_eq_csch hlam hpos,
    integral_rhoHoAltDiag hlam hpos]
  ring

/-- Odd-parity integral equals `zHoOdd`. -/
theorem integral_rhoHoOddDiag_eq_zHoOdd {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    ∫ q : ℝ, rhoHoOddDiag lam0 beta hbar omega q = zHoOdd beta hbar omega := by
  rw [integral_rhoHoOddDiag hlam hpos, csch_half_sub_sech_half hpos.ne', zHoOdd_eq hpos]

/-! ### 2. Thermal Length Scale, Position Moments, and Inverse Temperature -/

/-- Temperature-dependent Gaussian width $\lambda(\beta) =
\lambda_0\sqrt{\coth(\beta\hbar\omega / 2)}$. -/
def thermalLengthScale (lam0 beta hbar omega : ℝ) : ℝ :=
  lam0 * Real.sqrt (Real.coth (beta * hbar * omega / 2))

/-- Definitional unfolding of `thermalLengthScale`. -/
theorem thermalLengthScale_def (lam0 beta hbar omega : ℝ) :
    thermalLengthScale lam0 beta hbar omega =
      lam0 * Real.sqrt (Real.coth (beta * hbar * omega / 2)) := by rfl

/-- Positivity of `thermalLengthScale` for `0 < lam0` and `0 < beta * hbar * omega`. -/
theorem thermalLengthScale_pos {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    0 < thermalLengthScale lam0 beta hbar omega :=
  mul_pos hlam (Real.sqrt_pos.mpr (Real.coth_pos_of_pos (half_pos hpos)))

/-- Square of the thermal length scale: $\lambda^2(\beta) =
\lambda_0^2 \coth(\beta\hbar\omega / 2)$ for `0 < beta * hbar * omega`. -/
theorem thermalLengthScale_sq {lam0 beta hbar omega : ℝ} (hpos : 0 < beta * hbar * omega) :
    thermalLengthScale lam0 beta hbar omega ^ 2 =
      lam0 ^ 2 * Real.coth (beta * hbar * omega / 2) := by
  rw [thermalLengthScale_def, mul_pow, Real.sq_sqrt (Real.coth_pos_of_pos (half_pos hpos)).le]

/-- Gaussian width representation $\varrho_{\mathrm{ho}}(q; \beta) =
(\lambda_0\sqrt{2\pi\sinh(\beta\hbar\omega)})^{-1} \exp(-q^2 / \lambda^2(\beta))$. -/
theorem rhoHoDiag_eq_thermal {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) (q : ℝ) :
    rhoHoDiag lam0 beta hbar omega q =
      (lam0 * Real.sqrt (2 * Real.pi * Real.sinh (beta * hbar * omega)))⁻¹ *
        Real.exp (-(q ^ 2 / thermalLengthScale lam0 beta hbar omega ^ 2)) := by
  rw [rhoHoDiag_def, thermalLengthScale_sq hpos, Real.coth_eq_inv_tanh]
  congr 3
  field_simp [hlam.ne']

/-- Zero-temperature limit $\lim_{\beta\to\infty} \lambda(\beta) = \lambda_0$ for
`0 < hbar * omega`. -/
theorem tendsto_thermalLengthScale_atTop {lam0 hbar omega : ℝ} (hho : 0 < hbar * omega) :
    Tendsto (fun beta : ℝ ↦ thermalLengthScale lam0 beta hbar omega) atTop (𝓝 lam0) := by
  have harg : Tendsto (fun beta : ℝ ↦ beta * hbar * omega / 2) atTop atTop :=
    (Tendsto.const_mul_atTop (half_pos hho) tendsto_id).congr fun beta ↦ by dsimp; ring
  have hcoth : Tendsto (fun beta : ℝ ↦ Real.coth (beta * hbar * omega / 2)) atTop (𝓝 1) :=
    Real.tendsto_coth_atTop.comp harg
  have hsqrt : Tendsto (fun beta : ℝ ↦ Real.sqrt (Real.coth (beta * hbar * omega / 2)))
      atTop (𝓝 1) := by
    simpa only [Real.sqrt_one, Function.comp_def] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hcoth
  simpa only [thermalLengthScale_def, mul_one] using tendsto_const_nhds.mul hsqrt

private lemma integrable_sq_mul_exp_neg_mul_sq_1d {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-b * x ^ 2)) := by
  have hb2 : 0 < b / 2 := half_pos hb
  refine ((integrable_exp_neg_mul_sq hb2).const_mul (1 / (b / 2))).mono' (by fun_prop)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
    show Real.exp (-b * x ^ 2) = Real.exp (-(b / 2 * x ^ 2)) * Real.exp (-(b / 2) * x ^ 2) by
      rw [← Real.exp_add]; congr 1; ring, ← mul_assoc]
  have hpoly := exp_poly_bound 1 (u := b / 2 * x ^ 2) (by positivity)
  simp only [pow_one, Nat.factorial_one, Nat.cast_one] at hpoly
  have h1 : x ^ 2 * Real.exp (-(b / 2 * x ^ 2)) ≤ 1 / (b / 2) := by
    rw [le_div_iff₀ hb2]; linarith
  exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

private lemma integrable_mul_exp_neg_mul_sq_1d {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ ↦ x * Real.exp (-b * x ^ 2)) := by
  refine ((integrable_exp_neg_mul_sq hb).add (integrable_sq_mul_exp_neg_mul_sq_1d hb)).mono'
    (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hx : |x| ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  calc |x| * Real.exp (-b * x ^ 2)
      ≤ (1 + x ^ 2) * Real.exp (-b * x ^ 2) := mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le
    _ = ((fun x ↦ Real.exp (-b * x ^ 2)) + fun x ↦ x ^ 2 * Real.exp (-b * x ^ 2)) x := by
        dsimp only [Pi.add_apply]; ring

/-- Integrability of `q ↦ q * rhoHoDiag lam0 beta hbar omega q` on `ℝ`. -/
theorem integrable_mul_rhoHoDiag {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    Integrable (fun q : ℝ ↦ q * rhoHoDiag lam0 beta hbar omega q) := by
  have ha : 0 < Real.tanh (beta * hbar * omega / 2) / lam0 ^ 2 :=
    div_pos (tanh_pos_of_pos (half_pos hpos)) (sq_pos_of_pos hlam)
  have hfn : (fun q : ℝ ↦ q * rhoHoDiag lam0 beta hbar omega q) = fun q : ℝ ↦
      (lam0 * Real.sqrt (2 * Real.pi * Real.sinh (beta * hbar * omega)))⁻¹ *
        (q * Real.exp (-(Real.tanh (beta * hbar * omega / 2) / lam0 ^ 2) * q ^ 2)) := by
    ext q; rw [rhoHoDiag_def]; ring_nf
  rw [hfn]
  exact (integrable_mul_exp_neg_mul_sq_1d ha).const_mul _

/-- Integrability of `q ↦ q ^ 2 * rhoHoDiag lam0 beta hbar omega q` on `ℝ`. -/
theorem integrable_sq_mul_rhoHoDiag {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    Integrable (fun q : ℝ ↦ q ^ 2 * rhoHoDiag lam0 beta hbar omega q) := by
  have ha : 0 < Real.tanh (beta * hbar * omega / 2) / lam0 ^ 2 :=
    div_pos (tanh_pos_of_pos (half_pos hpos)) (sq_pos_of_pos hlam)
  have hfn : (fun q : ℝ ↦ q ^ 2 * rhoHoDiag lam0 beta hbar omega q) = fun q : ℝ ↦
      (lam0 * Real.sqrt (2 * Real.pi * Real.sinh (beta * hbar * omega)))⁻¹ *
        (q ^ 2 * Real.exp (-(Real.tanh (beta * hbar * omega / 2) / lam0 ^ 2) * q ^ 2)) := by
    ext q; rw [rhoHoDiag_def]; ring_nf
  rw [hfn]
  exact (integrable_sq_mul_exp_neg_mul_sq_1d ha).const_mul _

/-- Thermal mean position $(Q)_{\mathrm{ho}} = Z_{\mathrm{ho}}(\beta)^{-1}
\int_{-\infty}^{\infty} q \varrho_{\mathrm{ho}}(q; \beta)\,dq$. -/
def thermalMeanPositionHo (lam0 beta hbar omega : ℝ) : ℝ :=
  (zHo beta hbar omega)⁻¹ * ∫ q : ℝ, q * rhoHoDiag lam0 beta hbar omega q

/-- Definitional unfolding of `thermalMeanPositionHo`. -/
theorem thermalMeanPositionHo_def (lam0 beta hbar omega : ℝ) :
    thermalMeanPositionHo lam0 beta hbar omega =
      (zHo beta hbar omega)⁻¹ * ∫ q : ℝ, q * rhoHoDiag lam0 beta hbar omega q := by rfl

/-- Thermal mean second moment $(Q^2)_{\mathrm{ho}} = Z_{\mathrm{ho}}(\beta)^{-1}
\int_{-\infty}^{\infty} q^2 \varrho_{\mathrm{ho}}(q; \beta)\,dq$. -/
def thermalSecondMomentHo (lam0 beta hbar omega : ℝ) : ℝ :=
  (zHo beta hbar omega)⁻¹ * ∫ q : ℝ, q ^ 2 * rhoHoDiag lam0 beta hbar omega q

/-- Definitional unfolding of `thermalSecondMomentHo`. -/
theorem thermalSecondMomentHo_def (lam0 beta hbar omega : ℝ) :
    thermalSecondMomentHo lam0 beta hbar omega =
      (zHo beta hbar omega)⁻¹ * ∫ q : ℝ, q ^ 2 * rhoHoDiag lam0 beta hbar omega q := by rfl

/-- Thermal mean square deviation $(\Delta Q)_{\mathrm{ho}}^2 =
(Q^2)_{\mathrm{ho}} - (Q)_{\mathrm{ho}}^2$. -/
def thermalMeanSqDevHo (lam0 beta hbar omega : ℝ) : ℝ :=
  thermalSecondMomentHo lam0 beta hbar omega - thermalMeanPositionHo lam0 beta hbar omega ^ 2

/-- Definitional unfolding of `thermalMeanSqDevHo`. -/
theorem thermalMeanSqDevHo_def (lam0 beta hbar omega : ℝ) :
    thermalMeanSqDevHo lam0 beta hbar omega =
      thermalSecondMomentHo lam0 beta hbar omega -
        thermalMeanPositionHo lam0 beta hbar omega ^ 2 := by rfl

/-- Vanishing of the thermal mean position $(Q)_{\mathrm{ho}} = 0$. -/
theorem thermalMeanPositionHo_eq_zero (lam0 beta hbar omega : ℝ) :
    thermalMeanPositionHo lam0 beta hbar omega = 0 := by
  have hint : ∫ q : ℝ, q * rhoHoDiag lam0 beta hbar omega q = 0 := by
    have hodd : ∫ q : ℝ, (-q) * rhoHoDiag lam0 beta hbar omega (-q) =
        ∫ q : ℝ, q * rhoHoDiag lam0 beta hbar omega q :=
      integral_neg_eq_self (fun q ↦ q * rhoHoDiag lam0 beta hbar omega q) volume
    have hneg : (fun q : ℝ ↦ (-q) * rhoHoDiag lam0 beta hbar omega (-q)) =
        fun q : ℝ ↦ -(q * rhoHoDiag lam0 beta hbar omega q) := by
      ext q; simp [rhoHoDiag_def]
    rw [hneg, integral_neg] at hodd
    linarith
  rw [thermalMeanPositionHo_def, hint, mul_zero]

/-- Thermal second moment $(Q^2)_{\mathrm{ho}} = \frac{1}{2}\lambda^2(\beta)$ for `0 < lam0`
and `0 < beta * hbar * omega`. -/
theorem thermalSecondMomentHo_eq {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    thermalSecondMomentHo lam0 beta hbar omega =
      (1 / 2 : ℝ) * thermalLengthScale lam0 beta hbar omega ^ 2 := by
  set b : ℝ := (thermalLengthScale lam0 beta hbar omega ^ 2)⁻¹
  have hb : 0 < b := inv_pos.mpr (sq_pos_of_pos (thermalLengthScale_pos hlam hpos))
  set C : ℝ := (lam0 * Real.sqrt (2 * Real.pi * Real.sinh (beta * hbar * omega)))⁻¹
  have hrho : ∀ q : ℝ, rhoHoDiag lam0 beta hbar omega q = C * Real.exp (-b * q ^ 2) := fun q ↦ by
    rw [rhoHoDiag_eq_thermal hlam hpos q]; dsimp only [C, b]; congr 2; ring
  have hZ : C * Real.sqrt (Real.pi / b) = zHo beta hbar omega := by
    have hint := integral_rhoHoDiag hlam hpos
    rwa [show (fun q ↦ rhoHoDiag lam0 beta hbar omega q) = fun q ↦ C * Real.exp (-b * q ^ 2) from
      funext hrho, integral_const_mul, integral_gaussian b] at hint
  have hsq : ∫ q : ℝ, q ^ 2 * rhoHoDiag lam0 beta hbar omega q =
      (1 / (2 * b)) * zHo beta hbar omega := by
    rw [show (fun q : ℝ ↦ q ^ 2 * rhoHoDiag lam0 beta hbar omega q) =
        fun q : ℝ ↦ C * (q ^ 2 * Real.exp (-b * q ^ 2)) from funext fun q ↦ by rw [hrho q]; ring,
      integral_const_mul, integral_sq_mul_exp_neg_mul_sq hb]
    calc C * (1 / (2 * b) * Real.sqrt (Real.pi / b))
        = (1 / (2 * b)) * (C * Real.sqrt (Real.pi / b)) := by ring
      _ = (1 / (2 * b)) * zHo beta hbar omega := by rw [hZ]
  rw [thermalSecondMomentHo_def, hsq]
  have hZne : zHo beta hbar omega ≠ 0 := (zHo_pos hpos).ne'
  dsimp only [b]
  field_simp [hZne]

/-- Thermal mean square deviation $(\Delta Q)_{\mathrm{ho}}^2 = \frac{1}{2}\lambda^2(\beta)$
for `0 < lam0` and `0 < beta * hbar * omega`. -/
theorem thermalMeanSqDevHo_eq {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    thermalMeanSqDevHo lam0 beta hbar omega =
      (1 / 2 : ℝ) * thermalLengthScale lam0 beta hbar omega ^ 2 := by
  rw [thermalMeanSqDevHo_def, thermalSecondMomentHo_eq hlam hpos, thermalMeanPositionHo_eq_zero]
  ring

/-- Inverse temperature $\beta_{\mathrm{ho}} =
\frac{2}{\hbar\omega}\mathrm{arccoth}(L^2 / \lambda_0^2)$ determined by zero-point length $L$. -/
def betaHo (L lam0 hbar omega : ℝ) : ℝ :=
  2 / (hbar * omega) * Real.arcoth (L ^ 2 / lam0 ^ 2)

/-- Definitional unfolding of `betaHo`. -/
theorem betaHo_def (L lam0 hbar omega : ℝ) :
    betaHo L lam0 hbar omega = 2 / (hbar * omega) * Real.arcoth (L ^ 2 / lam0 ^ 2) := by rfl

/-- Positivity of `betaHo L lam0 hbar omega` when `0 < lam0`, `lam0 < L`, and `0 < hbar * omega`. -/
theorem betaHo_pos {L lam0 hbar omega : ℝ} (hlam : 0 < lam0) (hL : lam0 < L)
    (hho : 0 < hbar * omega) :
    0 < betaHo L lam0 hbar omega :=
  mul_pos (div_pos two_pos hho)
    (Real.arcoth_pos ((one_lt_div (sq_pos_of_pos hlam)).mpr (by nlinarith)))

/-- Matching identity $(\Delta Q)_{\mathrm{ho}}^2 = \frac{1}{2} L^2$ at
$\beta = \beta_{\mathrm{ho}}$ for `0 < lam0`, `lam0 < L`, and `0 < hbar * omega`. -/
theorem thermalMeanSqDevHo_betaHo_eq {L lam0 hbar omega : ℝ} (hlam : 0 < lam0) (hL : lam0 < L)
    (hho : 0 < hbar * omega) :
    thermalMeanSqDevHo lam0 (betaHo L lam0 hbar omega) hbar omega = (1 / 2 : ℝ) * L ^ 2 := by
  have hpos : 0 < betaHo L lam0 hbar omega * hbar * omega := by
    rw [mul_assoc]; exact mul_pos (betaHo_pos hlam hL hho) hho
  have harg : betaHo L lam0 hbar omega * hbar * omega / 2 = Real.arcoth (L ^ 2 / lam0 ^ 2) := by
    rcases mul_ne_zero_iff.mp hho.ne' with ⟨hh, ho⟩
    rw [betaHo_def]; field_simp [hh, ho]
  have hratio : 1 < L ^ 2 / lam0 ^ 2 := (one_lt_div (sq_pos_of_pos hlam)).mpr (by nlinarith)
  rw [thermalMeanSqDevHo_eq hlam hpos, thermalLengthScale_sq hpos, harg,
    Real.coth_arcoth (lt_of_lt_of_le hratio (le_abs_self _)),
    mul_div_cancel₀ _ (sq_pos_of_pos hlam).ne']

/-- Uniqueness characterization: for `0 < lam0`, `lam0 < L`, `0 < beta`, and `0 < hbar * omega`,
$(\Delta Q)_{\mathrm{ho}}^2 = \frac{1}{2} L^2$ if and only if $\beta = \beta_{\mathrm{ho}}$. -/
theorem thermalMeanSqDevHo_eq_half_sq_iff {L lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hL : lam0 < L) (hbeta : 0 < beta) (hho : 0 < hbar * omega) :
    thermalMeanSqDevHo lam0 beta hbar omega = (1 / 2 : ℝ) * L ^ 2 ↔
      beta = betaHo L lam0 hbar omega := by
  constructor
  · intro h
    have hpos : 0 < beta * hbar * omega := by rw [mul_assoc]; exact mul_pos hbeta hho
    rw [thermalMeanSqDevHo_eq hlam hpos, thermalLengthScale_sq hpos] at h
    have hcoth : Real.coth (beta * hbar * omega / 2) = L ^ 2 / lam0 ^ 2 := by
      rw [eq_div_iff (sq_pos_of_pos hlam).ne']; linarith
    have harc : beta * hbar * omega / 2 = Real.arcoth (L ^ 2 / lam0 ^ 2) := by
      rw [← hcoth, Real.arcoth_coth (half_pos hpos).ne']
    rcases mul_ne_zero_iff.mp hho.ne' with ⟨hh, ho⟩
    rw [betaHo_def, ← harc]; field_simp [hh, ho]
  · rintro rfl
    exact thermalMeanSqDevHo_betaHo_eq hlam hL hho

/-! ### 3. Normalized Distribution, Ground-State Comparison, and Statistical Trace -/

/-- Nonnegativity of the normalized thermal probability density
$Z_{\mathrm{ho}}(\beta)^{-1} \varrho_{\mathrm{ho}}(q; \beta)$. -/
theorem inv_zHo_mul_rhoHoDiag_nonneg {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) (q : ℝ) :
    0 ≤ (zHo beta hbar omega)⁻¹ * rhoHoDiag lam0 beta hbar omega q :=
  mul_nonneg (inv_nonneg.mpr (zHo_pos hpos).le) (rhoHoDiag_pos hlam hpos q).le

/-- Unit normalization $\int_{-\infty}^{\infty} Z_{\mathrm{ho}}(\beta)^{-1}
\varrho_{\mathrm{ho}}(q; \beta)\,dq = 1$. -/
theorem integral_inv_zHo_mul_rhoHoDiag {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    ∫ q : ℝ, (zHo beta hbar omega)⁻¹ * rhoHoDiag lam0 beta hbar omega q = 1 := by
  rw [integral_const_mul, integral_rhoHoDiag hlam hpos, inv_mul_cancel₀ (zHo_pos hpos).ne']

/-- Ground-state ($n = 0$) quantum-vs-thermal comparison for the mean position:
$(Q)_{\mathrm{ho}} = \langle 0 | Q | 0 \rangle = 0$. -/
theorem thermalMeanPositionHo_eq_inner_positionOp_zero {lam0 : ℝ} (hlam : 0 < lam0)
    (beta hbar omega : ℝ) :
    (thermalMeanPositionHo lam0 beta hbar omega : ℂ) =
      ⟪scaledHermiteEigenstate lam0 hlam 0,
        positionOp ⟨scaledHermiteEigenstate lam0 hlam 0,
          scaledHermiteEigenstate_mem_positionOp_domain hlam 0⟩⟫_ℂ := by
  rw [thermalMeanPositionHo_eq_zero, Complex.ofReal_zero, inner_positionOp_eigenstate hlam 0]

/-- Ground-state ($n = 0$) quantum second moment $\langle 0 | Q^2 | 0 \rangle =
\frac{1}{2}\lambda_0^2$, matching $(\Delta Q)_{\mathrm{ho}}^2$ upon replacing
$\lambda_0 \mapsto \lambda(\beta)$. -/
theorem inner_positionSqOp_zero_eq_half_sq {lam0 : ℝ} (hlam : 0 < lam0) :
    ⟪scaledHermiteEigenstate lam0 hlam 0,
      positionSqOp ⟨scaledHermiteEigenstate lam0 hlam 0,
        scaledHermiteEigenstate_mem_positionSqOp_domain hlam 0⟩⟫_ℂ =
      (((1 / 2 : ℝ) * lam0 ^ 2 : ℝ) : ℂ) := by
  rw [inner_positionSqOp_eigenstate hlam 0]
  push_cast
  ring

private lemma integrable_sq_mul_scaledHermiteFunction_sq {lam0 : ℝ} (hlam : 0 < lam0) (n : ℕ) :
    Integrable (fun q : ℝ ↦ q ^ 2 * scaledHermiteFunction lam0 n q ^ 2) := by
  let a : ℝ := lam0 * Real.sqrt (((n : ℝ) + 1) / 2)
  let b : ℝ := lam0 * Real.sqrt ((n : ℝ) / 2)
  have hmul : ∀ q : ℝ, q * scaledHermiteFunction lam0 n q =
      a * scaledHermiteFunction lam0 (n + 1) q + b * scaledHermiteFunction lam0 (n - 1) q := by
    intro q
    simp only [a, b, scaledHermiteFunction_def]
    calc q * ((Real.sqrt lam0)⁻¹ * TauCeti.hermiteFunction n (q / lam0))
        = lam0 * (Real.sqrt lam0)⁻¹ * ((q / lam0) * TauCeti.hermiteFunction n (q / lam0)) := by
          field_simp [hlam.ne']
      _ = lam0 * (Real.sqrt lam0)⁻¹ *
            (Real.sqrt (((n : ℝ) + 1) / 2) * TauCeti.hermiteFunction (n + 1) (q / lam0) +
              Real.sqrt ((n : ℝ) / 2) * TauCeti.hermiteFunction (n - 1) (q / lam0)) := by
          rw [TauCeti.mul_hermiteFunction]
      _ = _ := by ring
  have hfn : (fun q : ℝ ↦ q ^ 2 * scaledHermiteFunction lam0 n q ^ 2) =
      fun q : ℝ ↦
        a ^ 2 * (scaledHermiteFunction lam0 (n + 1) q * scaledHermiteFunction lam0 (n + 1) q) +
          2 * a * b *
            (scaledHermiteFunction lam0 (n + 1) q * scaledHermiteFunction lam0 (n - 1) q) +
          b ^ 2 *
            (scaledHermiteFunction lam0 (n - 1) q * scaledHermiteFunction lam0 (n - 1) q) := by
    ext q
    calc q ^ 2 * scaledHermiteFunction lam0 n q ^ 2
        = (q * scaledHermiteFunction lam0 n q) ^ 2 := by ring
      _ = (a * scaledHermiteFunction lam0 (n + 1) q +
            b * scaledHermiteFunction lam0 (n - 1) q) ^ 2 := by rw [hmul q]
      _ = _ := by ring
  rw [hfn]
  exact (((integrable_scaledHermiteFunction_mul lam0 (n + 1) (n + 1)).const_mul _).add
    ((integrable_scaledHermiteFunction_mul lam0 (n + 1) (n - 1)).const_mul _)).add
    ((integrable_scaledHermiteFunction_mul lam0 (n - 1) (n - 1)).const_mul _)

/-- Quantum Boltzmann statistical trace identity for $Q^2$:
$\sum_{n=0}^{\infty} e^{-(n+1/2)\beta\hbar\omega} \langle n | Q^2 | n \rangle =
\int_{-\infty}^{\infty} q^2 \varrho_{\mathrm{ho}}(q; \beta)\,dq$. -/
theorem hasSum_boltzmann_mul_inner_positionSqOp {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    HasSum (fun n : ℕ ↦
        ((Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) : ℝ) : ℂ) *
          ⟪scaledHermiteEigenstate lam0 hlam n,
            positionSqOp ⟨scaledHermiteEigenstate lam0 hlam n,
              scaledHermiteEigenstate_mem_positionSqOp_domain hlam n⟩⟫_ℂ)
      ((∫ q : ℝ, q ^ 2 * rhoHoDiag lam0 beta hbar omega q : ℝ) : ℂ) := by
  set x : ℝ := beta * hbar * omega
  let F : ℕ → ℝ → ℝ := fun n q ↦
    Real.exp (-((n : ℝ) + 1 / 2) * x) * (q ^ 2 * scaledHermiteFunction lam0 n q ^ 2)
  have hF_int : ∀ n : ℕ, Integrable (F n) := fun n ↦
    (integrable_sq_mul_scaledHermiteFunction_sq hlam n).const_mul _
  have hF_norm_sum : Summable fun n : ℕ ↦ ∫ q : ℝ, ‖F n q‖ := by
    have hx2 : 0 < x / 2 := half_pos hpos
    refine (((summable_boltzmann_real hx2).mul_left (2 / x)).mul_right
      (lam0 ^ 2)).of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hnorm : (fun q : ℝ ↦ ‖F n q‖) = F n := by
      ext q
      dsimp only [F]
      rw [Real.norm_of_nonneg (by positivity)]
    rw [hnorm]
    change (∫ q : ℝ, Real.exp (-((n : ℝ) + 1 / 2) * x) *
        (q ^ 2 * scaledHermiteFunction lam0 n q ^ 2)) ≤
      (2 / x * Real.exp (-((n : ℝ) + 1 / 2) * (x / 2))) * lam0 ^ 2
    rw [integral_const_mul, integral_sq_mul_scaledHermiteFunction_sq hlam n]
    have hpoly := exp_poly_bound 1 (u := ((n : ℝ) + 1 / 2) * (x / 2)) (by positivity)
    simp only [pow_one, Nat.factorial_one, Nat.cast_one] at hpoly
    have hbd : ((n : ℝ) + 1 / 2) * Real.exp (-(((n : ℝ) + 1 / 2) * (x / 2))) ≤ 2 / x := by
      rw [le_div_iff₀ hpos, show ((n : ℝ) + 1 / 2) *
          Real.exp (-(((n : ℝ) + 1 / 2) * (x / 2))) * x =
        2 * (((n : ℝ) + 1 / 2) * (x / 2) *
          Real.exp (-(((n : ℝ) + 1 / 2) * (x / 2)))) by ring]
      linarith
    have hexp : Real.exp (-((n : ℝ) + 1 / 2) * x) =
        Real.exp (-(((n : ℝ) + 1 / 2) * (x / 2))) * Real.exp (-((n : ℝ) + 1 / 2) * (x / 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc Real.exp (-((n : ℝ) + 1 / 2) * x) * (((n : ℝ) + 1 / 2) * lam0 ^ 2)
        = (((n : ℝ) + 1 / 2) * Real.exp (-(((n : ℝ) + 1 / 2) * (x / 2)))) *
            Real.exp (-((n : ℝ) + 1 / 2) * (x / 2)) * lam0 ^ 2 := by
          rw [hexp]; ring
      _ ≤ (2 / x) * Real.exp (-((n : ℝ) + 1 / 2) * (x / 2)) * lam0 ^ 2 := by
          gcongr
  have hF_point : (fun q : ℝ ↦ ∑' n : ℕ, F n q) =
      fun q : ℝ ↦ q ^ 2 * rhoHoDiag lam0 beta hbar omega q := by
    ext q
    exact ((hasSum_rhoHoDiag hlam hpos q).mul_left (q ^ 2) |>.congr_fun
      fun n ↦ by dsimp only [F, x]; ring).tsum_eq
  have hR : HasSum (fun n : ℕ ↦ ∫ q : ℝ, F n q)
      (∫ q : ℝ, q ^ 2 * rhoHoDiag lam0 beta hbar omega q) := by
    simpa only [hF_point] using hasSum_integral_of_summable_integral_norm hF_int hF_norm_sum
  refine (Complex.ofRealCLM.hasSum hR).congr_fun fun n ↦ ?_
  dsimp only [F, x, Complex.ofRealCLM_apply]
  rw [integral_const_mul, integral_sq_mul_scaledHermiteFunction_sq hlam n, Complex.ofReal_mul,
    inner_positionSqOp_eigenstate hlam n]
  push_cast; ring

end Papers.arxiv_2306_02695

end
