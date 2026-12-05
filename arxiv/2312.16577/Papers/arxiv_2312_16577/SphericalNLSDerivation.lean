module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. N. Koutsokostas, S. Sypsas, O. Evnin, T.
   P. Horikis, D. J. Frantzeskakis, "Nonlinear instability and solitons in a self-gravitating
   fluid", arXiv:2312.16577 (v1), https://arxiv.org/abs/2312.16577v1, DOI:
   https://doi.org/10.1002/mma.9912. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_16577.SecondOrderAndForcing

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Effective Spherical NLS Equation, Dispersion, and Nonlinearity Coefficients

Formalization of the $O(\epsilon^3)$ secular-term removal yielding the spherical NLS equation
(`NLS`), the dispersion and nonlinearity coefficients (`omdis`, `gama`), and the nonlinear
instability threshold $\alpha = \frac{1}{4}\sqrt{21+\sqrt{57}}$ from Section 3.5 of G. N.
Koutsokostas, S. Sypsas, O. Evnin, T. P. Horikis, and D. J. Frantzeskakis, *Nonlinear instability
and solitons in a self-gravitating fluid*, `arXiv:2312.16577v1` (compiled source `fluid14.tex`,
Section 3, lines 761–798), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_16577.omegaSecondDeriv`, `Papers.arxiv_2312_16577.gammaCoeff`,
  `Papers.arxiv_2312_16577.sphericalNLSResidual`, `Papers.arxiv_2312_16577.SphericalNLSEq`:
  dispersion $\omega''(k) = -1/\omega^3$ (`omdis`), nonlinearity $\gamma(k)$ (`gama`), and the
  spherical NLS equation (`NLS`).
- `Papers.arxiv_2312_16577.thirdOrderSecularCoeff`,
  `Papers.arxiv_2312_16577.thirdOrder_wave_rhs_decomposition`,
  `Papers.arxiv_2312_16577.thirdOrder_secular_coeff_eq_nls`,
  `Papers.arxiv_2312_16577.thirdOrder_secular_vanishes_iff_nls`: harmonic decomposition of
  $\partial_t f_3 - \partial_r g_3 + h_3$ (`eqrho` at $j = 3$) and equivalence between $e^{i\theta}$
  secular-term removal and the spherical NLS equation.
- `Papers.arxiv_2312_16577.paperGammaCoeff`,
  `Papers.arxiv_2312_16577.erratum_g3_missing_term_residual`: counterexample showing that
  omitting $-\rho_2 \partial_t u_1$ in `g_3` (line 754) shifts $\gamma(k)$ to `paperGammaCoeff`.
- `Papers.arxiv_2312_16577.hasDerivAt_groupVelocity_eq_omegaSecondDeriv`,
  `Papers.arxiv_2312_16577.omegaSecondDeriv_neg`, `Papers.arxiv_2312_16577.miAlpha`,
  `Papers.arxiv_2312_16577.miAlpha_bounds`,
  `Papers.arxiv_2312_16577.gammaCoeff_eq_zero_at_miAlpha`,
  `Papers.arxiv_2312_16577.gammaCoeff_neg_iff`,
  `Papers.arxiv_2312_16577.gammaCoeff_pos_iff`: sign analysis across $\alpha$ (`Fig. omgamo`).

## Source correspondence

Formalizes `fluid14.tex` (Section 3, lines 761–798): secular
condition for `\label{eqrho}` at $j = 3$, and
threshold $\alpha$ (lines 781–797, Figure `\label{omgamo}`).

## Formalization Notes

- **Third-order forcing $g_3$ (line 754)**: Omitting $-\rho_2 \partial_t u_1$ shifts the cubic
  nonlinearity coefficient by $-\frac{1}{3} k^4 (k^2 - 1)(2k^2 - 3)/\omega$, replacing
  $8k^4 - 21k^2 + 12$ by $4k^4 - 11k^2 + 6$ (`erratum_g3_missing_term_residual`).
-/

public section

namespace Papers.arxiv_2312_16577

/-! ### Dispersion, nonlinearity, and spherical NLS equation (`NLS`, `omdis`, `gama`) -/

/-- Dispersion coefficient $\omega''(k) = -1/\omega(k)^3$ (`omdis`, line 774). -/
@[expose]
noncomputable def omegaSecondDeriv (k : ℝ) : ℝ := -(1 / jeansFreq k ^ 3)

theorem omegaSecondDeriv_def : omegaSecondDeriv = fun (k : ℝ) ↦ -(1 / jeansFreq k ^ 3) := rfl

theorem omegaSecondDeriv_apply (k : ℝ) : omegaSecondDeriv k = -(1 / jeansFreq k ^ 3) := rfl

/-- Cubic nonlinearity coefficient $\gamma(k) = \frac{k^4(8k^4 - 21k^2 + 12)}{6\omega(k)}$
(`gama`, line 777). -/
@[expose]
noncomputable def gammaCoeff (k : ℝ) : ℝ :=
  k ^ 4 * (8 * k ^ 4 - 21 * k ^ 2 + 12) / (6 * jeansFreq k)

theorem gammaCoeff_def :
    gammaCoeff = fun (k : ℝ) ↦ k ^ 4 * (8 * k ^ 4 - 21 * k ^ 2 + 12) / (6 * jeansFreq k) :=
  rfl

theorem gammaCoeff_apply (k : ℝ) :
    gammaCoeff k = k ^ 4 * (8 * k ^ 4 - 21 * k ^ 2 + 12) / (6 * jeansFreq k) :=
  rfl

/-- Complex residual of the spherical NLS equation (`NLS`, line 765):
$i A_{T_2} + \frac{i}{T_2} A + \frac{1}{2} \omega''(k) A_{RR} + \gamma(k) |A|^2 A$. -/
@[expose]
noncomputable def sphericalNLSResidual (k : ℝ) (A A_RR A_T2 : ℂ) (T2 : ℝ) : ℂ :=
  Complex.I * A_T2 + (Complex.I / (T2 : ℂ)) * A +
    ((omegaSecondDeriv k / 2 : ℝ) : ℂ) * A_RR +
    (gammaCoeff k : ℂ) * ((‖A‖ ^ 2 : ℝ) : ℂ) * A

theorem sphericalNLSResidual_def :
    sphericalNLSResidual = fun (k : ℝ) (A A_RR A_T2 : ℂ) (T2 : ℝ) ↦
      Complex.I * A_T2 + (Complex.I / (T2 : ℂ)) * A +
        ((omegaSecondDeriv k / 2 : ℝ) : ℂ) * A_RR +
        (gammaCoeff k : ℂ) * ((‖A‖ ^ 2 : ℝ) : ℂ) * A :=
  rfl

theorem sphericalNLSResidual_apply (k : ℝ) (A A_RR A_T2 : ℂ) (T2 : ℝ) :
    sphericalNLSResidual k A A_RR A_T2 T2 =
      Complex.I * A_T2 + (Complex.I / (T2 : ℂ)) * A +
        ((omegaSecondDeriv k / 2 : ℝ) : ℂ) * A_RR +
        (gammaCoeff k : ℂ) * ((‖A‖ ^ 2 : ℝ) : ℂ) * A :=
  rfl

/-- The effective spherical NLS equation (`NLS`, line 765):
$i \partial_{T_2} A + \frac{i}{T_2} A + \frac{1}{2}\omega''(k) \partial_R^2 A +
\gamma(k)|A|^2 A = 0$. -/
@[expose]
def SphericalNLSEq (k : ℝ) (A : ℝ → ℝ → ℂ) : Prop :=
  ∀ R T2, T2 ≠ 0 →
    sphericalNLSResidual k (A R T2)
      (deriv (fun R' ↦ deriv (fun R'' ↦ A R'' T2) R') R) (deriv (A R) T2) T2 = 0

theorem sphericalNLSEq_iff (k : ℝ) (A : ℝ → ℝ → ℂ) :
    SphericalNLSEq k A ↔
      ∀ R T2, T2 ≠ 0 →
        sphericalNLSResidual k (A R T2)
          (deriv (fun R' ↦ deriv (fun R'' ↦ A R'' T2) R') R) (deriv (A R) T2) T2 = 0 :=
  Iff.rfl

/-! ### Third-order wave equation RHS decomposition and secular-term removal -/

/-- Secular $e^{i\theta}$ complex amplitude of $\partial_t f_3 - \partial_r g_3 + h_3$
(line 761). -/
@[expose]
noncomputable def thirdOrderSecularCoeff (k ω V T2 : ℝ) (A A_RR A_T2 : ℂ) : ℂ :=
  -Complex.I * (ω : ℂ) *
      ((k : ℂ) ^ 2 * A_T2 + (2 * (k : ℂ) * (ω : ℂ) / ((V : ℂ) * (T2 : ℂ))) * A -
        (Complex.I / (ω : ℂ)) * A_RR +
        Complex.I * (k : ℂ) ^ 2 * ((k : ℂ) * u22Coeff k ω + (ω : ℂ) * rho22Coeff k) *
          ((‖A‖ ^ 2 : ℝ) : ℂ) * A) -
    Complex.I * (k : ℂ) *
      ((k : ℂ) * (ω : ℂ) * A_T2 + Complex.I * ((V : ℂ) / (ω : ℂ) - 2 / (k : ℂ)) * A_RR +
        Complex.I * (k : ℂ) *
          (-(k : ℂ) * (ω : ℂ) * u22Coeff k ω + ((ω : ℂ) ^ 2 + 1) * rho22Coeff k +
            (k : ℂ) ^ 4 * (ω : ℂ) ^ 2 + 2 * (k : ℂ) ^ 2 * phi22Coeff k) *
          ((‖A‖ ^ 2 : ℝ) : ℂ) * A) +
    ((-2 * Complex.I * (k : ℂ) / ((V : ℂ) * (T2 : ℂ))) * A + 3 * A_RR)

theorem thirdOrderSecularCoeff_def :
    thirdOrderSecularCoeff = fun (k ω V T2 : ℝ) (A A_RR A_T2 : ℂ) ↦
      -Complex.I * (ω : ℂ) *
          ((k : ℂ) ^ 2 * A_T2 + (2 * (k : ℂ) * (ω : ℂ) / ((V : ℂ) * (T2 : ℂ))) * A -
            (Complex.I / (ω : ℂ)) * A_RR +
            Complex.I * (k : ℂ) ^ 2 * ((k : ℂ) * u22Coeff k ω + (ω : ℂ) * rho22Coeff k) *
              ((‖A‖ ^ 2 : ℝ) : ℂ) * A) -
        Complex.I * (k : ℂ) *
          ((k : ℂ) * (ω : ℂ) * A_T2 + Complex.I * ((V : ℂ) / (ω : ℂ) - 2 / (k : ℂ)) * A_RR +
            Complex.I * (k : ℂ) *
              (-(k : ℂ) * (ω : ℂ) * u22Coeff k ω + ((ω : ℂ) ^ 2 + 1) * rho22Coeff k +
                (k : ℂ) ^ 4 * (ω : ℂ) ^ 2 + 2 * (k : ℂ) ^ 2 * phi22Coeff k) *
              ((‖A‖ ^ 2 : ℝ) : ℂ) * A) +
        ((-2 * Complex.I * (k : ℂ) / ((V : ℂ) * (T2 : ℂ))) * A + 3 * A_RR) :=
  rfl

theorem thirdOrderSecularCoeff_apply (k ω V T2 : ℝ) (A A_RR A_T2 : ℂ) :
    thirdOrderSecularCoeff k ω V T2 A A_RR A_T2 =
      -Complex.I * (ω : ℂ) *
          ((k : ℂ) ^ 2 * A_T2 + (2 * (k : ℂ) * (ω : ℂ) / ((V : ℂ) * (T2 : ℂ))) * A -
            (Complex.I / (ω : ℂ)) * A_RR +
            Complex.I * (k : ℂ) ^ 2 * ((k : ℂ) * u22Coeff k ω + (ω : ℂ) * rho22Coeff k) *
              ((‖A‖ ^ 2 : ℝ) : ℂ) * A) -
        Complex.I * (k : ℂ) *
          ((k : ℂ) * (ω : ℂ) * A_T2 + Complex.I * ((V : ℂ) / (ω : ℂ) - 2 / (k : ℂ)) * A_RR +
            Complex.I * (k : ℂ) *
              (-(k : ℂ) * (ω : ℂ) * u22Coeff k ω + ((ω : ℂ) ^ 2 + 1) * rho22Coeff k +
                (k : ℂ) ^ 4 * (ω : ℂ) ^ 2 + 2 * (k : ℂ) ^ 2 * phi22Coeff k) *
              ((‖A‖ ^ 2 : ℝ) : ℂ) * A) +
        ((-2 * Complex.I * (k : ℂ) / ((V : ℂ) * (T2 : ℂ))) * A + 3 * A_RR) :=
  rfl

private lemma differentiableAt_reHarmonic_phase_t (m : ℕ) (Z : ℂ) (k ω r t : ℝ) :
    DifferentiableAt ℝ
      (fun t' : ℝ ↦
        reHarmonic (Z * Complex.exp ((m : ℂ) * Complex.I * carrierPhase k ω r t'))) t := by
  have hre : (fun t' : ℝ ↦ reHarmonic (Z * Complex.exp ((m : ℂ) * Complex.I *
      carrierPhase k ω r t'))) = fun t' : ℝ ↦ 2 * (Z * Complex.exp ((m : ℂ) * Complex.I *
      carrierPhase k ω r t')).re := funext fun _ ↦ reHarmonic_eq_two_mul_re _
  rw [hre]
  exact ((Complex.reCLM.differentiableAt.comp _ (DifferentiableAt.const_mul
    (Complex.differentiable_exp.differentiableAt.comp _ (DifferentiableAt.const_mul
      (Complex.ofRealCLM.differentiableAt.comp _
        ((differentiableAt_const (k * r)).sub (differentiableAt_id.const_mul ω))) _))
    _)).const_mul 2)

private lemma differentiableAt_reHarmonic_phase_r (m : ℕ) (Z : ℂ) (k ω r t : ℝ) :
    DifferentiableAt ℝ
      (fun r' : ℝ ↦
        reHarmonic (Z * Complex.exp ((m : ℂ) * Complex.I * carrierPhase k ω r' t))) r := by
  have hre : (fun r' : ℝ ↦ reHarmonic (Z * Complex.exp ((m : ℂ) * Complex.I *
      carrierPhase k ω r' t))) = fun r' : ℝ ↦ 2 * (Z * Complex.exp ((m : ℂ) * Complex.I *
      carrierPhase k ω r' t)).re := funext fun _ ↦ reHarmonic_eq_two_mul_re _
  rw [hre]
  exact ((Complex.reCLM.differentiableAt.comp _ (DifferentiableAt.const_mul
    (Complex.differentiable_exp.differentiableAt.comp _ (DifferentiableAt.const_mul
      (Complex.ofRealCLM.differentiableAt.comp _
        ((differentiableAt_id.const_mul k).sub_const (ω * t))) _)) _)).const_mul 2)

private lemma partialT_harm4 (Z1 Z0 Z2 Z3 : ℂ) (k ω r t : ℝ) :
    partialT (fun r' t' ↦
        reHarmonic (Z1 * Complex.exp (Complex.I * carrierPhase k ω r' t')) +
        reHarmonic Z0 +
        reHarmonic (Z2 * Complex.exp (2 * Complex.I * carrierPhase k ω r' t')) +
        reHarmonic (Z3 * Complex.exp (3 * Complex.I * carrierPhase k ω r' t'))) r t =
      reHarmonic (-Complex.I * (ω : ℂ) * Z1 *
        Complex.exp (Complex.I * carrierPhase k ω r t)) +
      reHarmonic (-2 * Complex.I * (ω : ℂ) * Z2 *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
      reHarmonic (-3 * Complex.I * (ω : ℂ) * Z3 *
        Complex.exp (3 * Complex.I * carrierPhase k ω r t)) := by
  have hd1 : DifferentiableAt ℝ
      (fun t' ↦ reHarmonic (Z1 * Complex.exp (Complex.I * carrierPhase k ω r t'))) t := by
    simpa only [Nat.cast_one, one_mul] using differentiableAt_reHarmonic_phase_t 1 Z1 k ω r t
  have hd2 : DifferentiableAt ℝ
      (fun t' ↦ reHarmonic (Z2 * Complex.exp (2 * Complex.I * carrierPhase k ω r t'))) t := by
    simpa only [Nat.cast_ofNat] using differentiableAt_reHarmonic_phase_t 2 Z2 k ω r t
  have hd3 : DifferentiableAt ℝ
      (fun t' ↦ reHarmonic (Z3 * Complex.exp (3 * Complex.I * carrierPhase k ω r t'))) t := by
    simpa only [Nat.cast_ofNat] using differentiableAt_reHarmonic_phase_t 3 Z3 k ω r t
  rw [partialT_apply,
    deriv_fun_add ((hd1.fun_add (differentiableAt_const _)).fun_add hd2) hd3,
    deriv_fun_add (hd1.fun_add (differentiableAt_const _)) hd2,
    deriv_fun_add hd1 (differentiableAt_const _), deriv_const, add_zero]
  have h1 := partialT_reHarmonic_mode1 Z1 k ω r t
  have h2 := partialT_reHarmonic_mode2 Z2 k ω r t
  have h3 := partialT_reHarmonic_mode3 Z3 k ω r t
  simp only [partialT_apply] at h1 h2 h3
  rw [h1, h2, h3]

private lemma partialR_harm4 (Z1 Z0 Z2 Z3 : ℂ) (k ω r t : ℝ) :
    partialR (fun r' t' ↦
        reHarmonic (Z1 * Complex.exp (Complex.I * carrierPhase k ω r' t')) +
        reHarmonic Z0 +
        reHarmonic (Z2 * Complex.exp (2 * Complex.I * carrierPhase k ω r' t')) +
        reHarmonic (Z3 * Complex.exp (3 * Complex.I * carrierPhase k ω r' t'))) r t =
      reHarmonic (Complex.I * (k : ℂ) * Z1 *
        Complex.exp (Complex.I * carrierPhase k ω r t)) +
      reHarmonic (2 * Complex.I * (k : ℂ) * Z2 *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
      reHarmonic (3 * Complex.I * (k : ℂ) * Z3 *
        Complex.exp (3 * Complex.I * carrierPhase k ω r t)) := by
  have hd1 : DifferentiableAt ℝ
      (fun r' ↦ reHarmonic (Z1 * Complex.exp (Complex.I * carrierPhase k ω r' t))) r := by
    simpa only [Nat.cast_one, one_mul] using differentiableAt_reHarmonic_phase_r 1 Z1 k ω r t
  have hd2 : DifferentiableAt ℝ
      (fun r' ↦ reHarmonic (Z2 * Complex.exp (2 * Complex.I * carrierPhase k ω r' t))) r := by
    simpa only [Nat.cast_ofNat] using differentiableAt_reHarmonic_phase_r 2 Z2 k ω r t
  have hd3 : DifferentiableAt ℝ
      (fun r' ↦ reHarmonic (Z3 * Complex.exp (3 * Complex.I * carrierPhase k ω r' t))) r := by
    simpa only [Nat.cast_ofNat] using differentiableAt_reHarmonic_phase_r 3 Z3 k ω r t
  rw [partialR_apply,
    deriv_fun_add ((hd1.fun_add (differentiableAt_const _)).fun_add hd2) hd3,
    deriv_fun_add (hd1.fun_add (differentiableAt_const _)) hd2,
    deriv_fun_add hd1 (differentiableAt_const _), deriv_const, add_zero]
  have h1 := partialR_reHarmonic_mode1 Z1 k ω r t
  have h2 := partialR_reHarmonic_mode2 Z2 k ω r t
  have h3 := partialR_reHarmonic_mode3 Z3 k ω r t
  simp only [partialR_apply] at h1 h2 h3
  rw [h1, h2, h3]

/-- Harmonic decomposition of the $O(\epsilon^3)$ wave equation right-hand side
$\partial_t f_3 - \partial_r g_3 + h_3$ (`eqrho` at $j = 3$, line 761): the constant $e^0$ terms in
$f_3$ and $g_3$ vanish under $\partial_t$ and $\partial_r$, leaving the secular $e^{i\theta}$
harmonic with complex amplitude `thirdOrderSecularCoeff` plus non-secular $e^{2i\theta}$ and
$e^{3i\theta}$ harmonics. -/
theorem thirdOrder_wave_rhs_decomposition (k ω V T2 : ℝ) (A A_R A_RR A_T2 : ℂ) (r t : ℝ) :
    let F2 := (2 * (V : ℂ) * rho22Coeff k - 2 * u22Coeff k ω -
      2 * (k : ℂ) ^ 3 * (ω : ℂ) - 2 * (k : ℂ) ^ 3 / (ω : ℂ)) * (A * A_R)
    let G2 := (2 * (V : ℂ) * u22Coeff k ω - 2 * rho22Coeff k - 2 * phi22Coeff k +
      (V : ℂ) * (k : ℂ) ^ 3 * (ω : ℂ) - (k : ℂ) ^ 2 * (ω : ℂ) ^ 2 - 2 * (k : ℂ) ^ 2) * (A * A_R)
    let F3 := 3 * Complex.I * (k : ℂ) ^ 2 *
      ((k : ℂ) * u22Coeff k ω + (ω : ℂ) * rho22Coeff k) * A ^ 3
    let G3 := Complex.I * (k : ℂ) * ((k : ℂ) ^ 4 * (ω : ℂ) ^ 2 +
      2 * (k : ℂ) ^ 2 * phi22Coeff k + (k : ℂ) * (ω : ℂ) * u22Coeff k ω -
      ((ω : ℂ) ^ 2 + 1) * rho22Coeff k) * A ^ 3;
    partialT (thirdOrderForcingF k ω V T2 A A_R A_RR A_T2) r t -
        partialR (thirdOrderForcingG k ω V A A_R A_RR A_T2) r t +
        thirdOrderForcingH k ω V T2 A A_R A_RR r t =
      reHarmonic (thirdOrderSecularCoeff k ω V T2 A A_RR A_T2 *
        Complex.exp (Complex.I * carrierPhase k ω r t)) +
      reHarmonic ((-2 * Complex.I * (ω : ℂ) * F2 - 2 * Complex.I * (k : ℂ) * G2 -
        8 * Complex.I * (k : ℂ) * phi22Coeff k * (A * A_R)) *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
      reHarmonic ((-3 * Complex.I * (ω : ℂ) * F3 - 3 * Complex.I * (k : ℂ) * G3) *
        Complex.exp (3 * Complex.I * carrierPhase k ω r t)) := by
  have htf3 : partialT (thirdOrderForcingF k ω V T2 A A_R A_RR A_T2) r t = _ :=
    partialT_harm4 _ _ _ _ k ω r t
  have hrg3 : partialR (thirdOrderForcingG k ω V A A_R A_RR A_T2) r t = _ :=
    partialR_harm4 _ _ _ _ k ω r t
  rw [htf3, hrg3, thirdOrderForcingH_apply, thirdOrderSecularCoeff_apply]
  have hm1 :
      reHarmonic (-Complex.I * (ω : ℂ) * (((k : ℂ) ^ 2 * A_T2 +
          (2 * (k : ℂ) * (ω : ℂ) / ((V : ℂ) * (T2 : ℂ))) * A -
          (Complex.I / (ω : ℂ)) * A_RR + Complex.I * (k : ℂ) ^ 2 *
          ((k : ℂ) * u22Coeff k ω + (ω : ℂ) * rho22Coeff k) * ((‖A‖ ^ 2 : ℝ) : ℂ) * A)) *
          Complex.exp (Complex.I * carrierPhase k ω r t)) -
        reHarmonic (Complex.I * (k : ℂ) * (((k : ℂ) * (ω : ℂ) * A_T2 +
          Complex.I * ((V : ℂ) / (ω : ℂ) - 2 / (k : ℂ)) * A_RR + Complex.I * (k : ℂ) *
          (-(k : ℂ) * (ω : ℂ) * u22Coeff k ω + ((ω : ℂ) ^ 2 + 1) * rho22Coeff k +
          (k : ℂ) ^ 4 * (ω : ℂ) ^ 2 + 2 * (k : ℂ) ^ 2 * phi22Coeff k) *
          ((‖A‖ ^ 2 : ℝ) : ℂ) * A)) * Complex.exp (Complex.I * carrierPhase k ω r t)) +
        reHarmonic (((-2 * Complex.I * (k : ℂ) / ((V : ℂ) * (T2 : ℂ))) * A + 3 * A_RR) *
          Complex.exp (Complex.I * carrierPhase k ω r t)) =
      reHarmonic ((-Complex.I * (ω : ℂ) * ((k : ℂ) ^ 2 * A_T2 +
          (2 * (k : ℂ) * (ω : ℂ) / ((V : ℂ) * (T2 : ℂ))) * A -
          (Complex.I / (ω : ℂ)) * A_RR + Complex.I * (k : ℂ) ^ 2 *
          ((k : ℂ) * u22Coeff k ω + (ω : ℂ) * rho22Coeff k) * ((‖A‖ ^ 2 : ℝ) : ℂ) * A) -
          Complex.I * (k : ℂ) * ((k : ℂ) * (ω : ℂ) * A_T2 +
          Complex.I * ((V : ℂ) / (ω : ℂ) - 2 / (k : ℂ)) * A_RR + Complex.I * (k : ℂ) *
          (-(k : ℂ) * (ω : ℂ) * u22Coeff k ω + ((ω : ℂ) ^ 2 + 1) * rho22Coeff k +
          (k : ℂ) ^ 4 * (ω : ℂ) ^ 2 + 2 * (k : ℂ) ^ 2 * phi22Coeff k) *
          ((‖A‖ ^ 2 : ℝ) : ℂ) * A) +
          ((-2 * Complex.I * (k : ℂ) / ((V : ℂ) * (T2 : ℂ))) * A + 3 * A_RR)) *
          Complex.exp (Complex.I * carrierPhase k ω r t)) := by
    rw [← reHarmonic_sub, ← reHarmonic_add]; congr 1; ring
  have hm2 :
      reHarmonic (-2 * Complex.I * (ω : ℂ) * ((2 * (V : ℂ) * rho22Coeff k - 2 * u22Coeff k ω -
          2 * (k : ℂ) ^ 3 * (ω : ℂ) - 2 * (k : ℂ) ^ 3 / (ω : ℂ)) * (A * A_R)) *
          Complex.exp (2 * Complex.I * carrierPhase k ω r t)) -
        reHarmonic (2 * Complex.I * (k : ℂ) * ((2 * (V : ℂ) * u22Coeff k ω - 2 * rho22Coeff k -
          2 * phi22Coeff k + (V : ℂ) * (k : ℂ) ^ 3 * (ω : ℂ) - (k : ℂ) ^ 2 * (ω : ℂ) ^ 2 -
          2 * (k : ℂ) ^ 2) * (A * A_R)) *
          Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
        reHarmonic (-8 * Complex.I * (k : ℂ) * phi22Coeff k * (A * A_R) *
          Complex.exp (2 * Complex.I * carrierPhase k ω r t)) =
      reHarmonic ((-2 * Complex.I * (ω : ℂ) * ((2 * (V : ℂ) * rho22Coeff k - 2 * u22Coeff k ω -
          2 * (k : ℂ) ^ 3 * (ω : ℂ) - 2 * (k : ℂ) ^ 3 / (ω : ℂ)) * (A * A_R)) -
          2 * Complex.I * (k : ℂ) * ((2 * (V : ℂ) * u22Coeff k ω - 2 * rho22Coeff k -
          2 * phi22Coeff k + (V : ℂ) * (k : ℂ) ^ 3 * (ω : ℂ) - (k : ℂ) ^ 2 * (ω : ℂ) ^ 2 -
          2 * (k : ℂ) ^ 2) * (A * A_R)) -
          8 * Complex.I * (k : ℂ) * phi22Coeff k * (A * A_R)) *
          Complex.exp (2 * Complex.I * carrierPhase k ω r t)) := by
    rw [← reHarmonic_sub, ← reHarmonic_add]; congr 1; ring
  have hm3 :
      reHarmonic (-3 * Complex.I * (ω : ℂ) * (3 * Complex.I * (k : ℂ) ^ 2 *
          ((k : ℂ) * u22Coeff k ω + (ω : ℂ) * rho22Coeff k) * A ^ 3) *
          Complex.exp (3 * Complex.I * carrierPhase k ω r t)) -
        reHarmonic (3 * Complex.I * (k : ℂ) * (Complex.I * (k : ℂ) * ((k : ℂ) ^ 4 * (ω : ℂ) ^ 2 +
          2 * (k : ℂ) ^ 2 * phi22Coeff k + (k : ℂ) * (ω : ℂ) * u22Coeff k ω -
          ((ω : ℂ) ^ 2 + 1) * rho22Coeff k) * A ^ 3) *
          Complex.exp (3 * Complex.I * carrierPhase k ω r t)) =
      reHarmonic ((-3 * Complex.I * (ω : ℂ) * (3 * Complex.I * (k : ℂ) ^ 2 *
          ((k : ℂ) * u22Coeff k ω + (ω : ℂ) * rho22Coeff k) * A ^ 3) -
          3 * Complex.I * (k : ℂ) * (Complex.I * (k : ℂ) * ((k : ℂ) ^ 4 * (ω : ℂ) ^ 2 +
          2 * (k : ℂ) ^ 2 * phi22Coeff k + (k : ℂ) * (ω : ℂ) * u22Coeff k ω -
          ((ω : ℂ) ^ 2 + 1) * rho22Coeff k) * A ^ 3)) *
          Complex.exp (3 * Complex.I * carrierPhase k ω r t)) := by
    rw [← reHarmonic_sub]; congr 1; ring
  linarith

private lemma jeansFreq_complex_props' {k : ℝ} (hk : 1 < k) :
    (jeansFreq k : ℂ) ^ 2 = (k : ℂ) ^ 2 - 1 ∧ (jeansFreq k : ℂ) ≠ 0 ∧ (k : ℂ) ≠ 0 :=
  ⟨by exact_mod_cast jeansFreq_sq (by rw [abs_of_pos (by linarith)]; exact hk.le),
    Complex.ofReal_ne_zero.mpr (jeansFreq_pos hk).ne', Complex.ofReal_ne_zero.mpr (by linarith)⟩

/-- Exact algebraic reduction of the $O(\epsilon^3)$ secular coefficient (`NLS`, line 765):
for $k > 1$, $\omega = \sqrt{k^2 - 1}$, $V = k/\omega$, and $T_2 \ne 0$,
$\mathrm{Sec}_3 = -2 k^2 \omega (i A_{T_2} + \frac{i}{T_2} A + \frac{1}{2}\omega''(k) A_{RR} +
\gamma(k)|A|^2 A)$. -/
theorem thirdOrder_secular_coeff_eq_nls {k : ℝ} (hk : 1 < k) {T2 : ℝ} (hT2 : T2 ≠ 0)
    (A A_RR A_T2 : ℂ) :
    let ω := jeansFreq k
    let V := groupVelocity k
    thirdOrderSecularCoeff k ω V T2 A A_RR A_T2 =
      -2 * (k : ℂ) ^ 2 * (ω : ℂ) * sphericalNLSResidual k A A_RR A_T2 T2 := by
  dsimp only
  set ω := jeansFreq k with hω_def
  obtain ⟨hdispC, hωC, hkC⟩ := jeansFreq_complex_props' hk
  rw [← hω_def] at hdispC hωC
  have hT2C : (T2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT2
  have hAT2 :
      -Complex.I * (ω : ℂ) * ((k : ℂ) ^ 2 * A_T2) -
          Complex.I * (k : ℂ) * ((k : ℂ) * (ω : ℂ) * A_T2) =
        -2 * (k : ℂ) ^ 2 * (ω : ℂ) * (Complex.I * A_T2) := by ring
  have hA :
      -Complex.I * (ω : ℂ) * ((2 * (k : ℂ) * (ω : ℂ) / ((groupVelocity k : ℂ) * (T2 : ℂ))) * A) +
          (-2 * Complex.I * (k : ℂ) / ((groupVelocity k : ℂ) * (T2 : ℂ))) * A =
        -2 * (k : ℂ) ^ 2 * (ω : ℂ) * ((Complex.I / (T2 : ℂ)) * A) := by
    simp only [groupVelocity_apply, ← hω_def]
    push_cast
    field_simp [hωC, hkC, hT2C]
    linear_combination -A * hdispC
  have hARR :
      -Complex.I * (ω : ℂ) * (-(Complex.I / (ω : ℂ)) * A_RR) -
          Complex.I * (k : ℂ) *
            (Complex.I * ((groupVelocity k : ℂ) / (ω : ℂ) - 2 / (k : ℂ)) * A_RR) +
          3 * A_RR =
        -2 * (k : ℂ) ^ 2 * (ω : ℂ) * (((omegaSecondDeriv k / 2 : ℝ) : ℂ) * A_RR) := by
    simp only [groupVelocity_apply, omegaSecondDeriv_apply, ← hω_def]
    push_cast
    field_simp [hωC, hkC]
    rw [Complex.I_sq]
    ring
  have hNonlin :
      -Complex.I * (ω : ℂ) *
            (Complex.I * (k : ℂ) ^ 2 * ((k : ℂ) * u22Coeff k ω + (ω : ℂ) * rho22Coeff k) *
              ((‖A‖ ^ 2 : ℝ) : ℂ) * A) -
          Complex.I * (k : ℂ) *
            (Complex.I * (k : ℂ) *
              (-(k : ℂ) * (ω : ℂ) * u22Coeff k ω + ((ω : ℂ) ^ 2 + 1) * rho22Coeff k +
                (k : ℂ) ^ 4 * (ω : ℂ) ^ 2 + 2 * (k : ℂ) ^ 2 * phi22Coeff k) *
              ((‖A‖ ^ 2 : ℝ) : ℂ) * A) =
        -2 * (k : ℂ) ^ 2 * (ω : ℂ) * ((gammaCoeff k : ℂ) * ((‖A‖ ^ 2 : ℝ) : ℂ) * A) := by
    simp only [gammaCoeff_apply, rho22Coeff_apply, u22Coeff_apply, phi22Coeff_apply,
      Complex.ofReal_pow, ← hω_def]
    push_cast
    field_simp [hωC]
    rw [Complex.I_sq]
    linear_combination (-48 * (k : ℂ) ^ 2 + 90) * ((‖A‖ : ℂ) ^ 2) * A * hdispC
  rw [thirdOrderSecularCoeff_apply, sphericalNLSResidual_apply]
  linear_combination hAT2 + hA + hARR + hNonlin

/-- Removal of the $O(\epsilon^3)$ secular term holds if and only if the envelope $A$ satisfies the
spherical NLS equation (`NLS`, line 765). -/
theorem thirdOrder_secular_vanishes_iff_nls {k : ℝ} (hk : 1 < k) {T2 : ℝ} (hT2 : T2 ≠ 0)
    (A A_RR A_T2 : ℂ) :
    let ω := jeansFreq k
    let V := groupVelocity k
    thirdOrderSecularCoeff k ω V T2 A A_RR A_T2 = 0 ↔
      sphericalNLSResidual k A A_RR A_T2 T2 = 0 := by
  dsimp only
  rw [thirdOrder_secular_coeff_eq_nls hk hT2]
  have hkne : k ≠ 0 := by linarith
  have hωne : Real.sqrt (k ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
  simp [hkne, hωne]

/-- Incorrect nonlinearity coefficient
$\gamma_{\mathrm{paper}}(k) = \frac{k^4(4k^4 - 11k^2 + 6)}{6\omega(k)}$
obtained if $-\rho_2 \partial_t u_1$ is omitted from $g_3$ (line 754). -/
@[expose]
noncomputable def paperGammaCoeff (k : ℝ) : ℝ :=
  k ^ 4 * (4 * k ^ 4 - 11 * k ^ 2 + 6) / (6 * jeansFreq k)

theorem paperGammaCoeff_def :
    paperGammaCoeff = fun (k : ℝ) ↦ k ^ 4 * (4 * k ^ 4 - 11 * k ^ 2 + 6) / (6 * jeansFreq k) :=
  rfl

theorem paperGammaCoeff_apply (k : ℝ) :
    paperGammaCoeff k = k ^ 4 * (4 * k ^ 4 - 11 * k ^ 2 + 6) / (6 * jeansFreq k) :=
  rfl

/-- Erratum counterexample for $g_3$ (line 754): omitting $-\rho_2 \partial_t u_1$ shifts the
$e^{i\theta}$ secular amplitude by
$-2 k^2 \omega (\gamma_{\mathrm{paper}}(k) - \gamma(k)) |A|^2 A =
\frac{2}{3} k^6 (k^2 - 1)(2k^2 - 3) |A|^2 A \ne 0$
for every $k > 1$ with $2k^2 \ne 3$ and $A \ne 0$. -/
theorem erratum_g3_missing_term_residual {k : ℝ} (hk : 1 < k) (hk3 : 2 * k ^ 2 ≠ 3)
    {A : ℂ} (hA : A ≠ 0) :
    let ω := jeansFreq k
    let missingG1 := Complex.I * (k : ℂ) * (ω : ℂ) ^ 2 * rho22Coeff k * ((‖A‖ ^ 2 : ℝ) : ℂ) * A
    (-Complex.I * (k : ℂ) * (-missingG1) =
        -2 * (k : ℂ) ^ 2 * (ω : ℂ) * ((paperGammaCoeff k - gammaCoeff k : ℝ) : ℂ) *
          ((‖A‖ ^ 2 : ℝ) : ℂ) * A ∧
      -Complex.I * (k : ℂ) * (-missingG1) =
        (2 / 3 : ℂ) * (k : ℂ) ^ 6 * ((k : ℂ) ^ 2 - 1) * (2 * (k : ℂ) ^ 2 - 3) *
          ((‖A‖ ^ 2 : ℝ) : ℂ) * A ∧
      -Complex.I * (k : ℂ) * (-missingG1) ≠ 0) := by
  dsimp only
  obtain ⟨hdispC, hωC, hkC⟩ := jeansFreq_complex_props' hk
  have h2 :
      -Complex.I * (k : ℂ) *
          -(Complex.I * (k : ℂ) * (jeansFreq k : ℂ) ^ 2 * rho22Coeff k *
            ((‖A‖ ^ 2 : ℝ) : ℂ) * A) =
        (2 / 3 : ℂ) * (k : ℂ) ^ 6 * ((k : ℂ) ^ 2 - 1) * (2 * (k : ℂ) ^ 2 - 3) *
          ((‖A‖ ^ 2 : ℝ) : ℂ) * A := by
    simp only [rho22Coeff_apply]
    calc
      -Complex.I * (k : ℂ) *
          -(Complex.I * (k : ℂ) * (jeansFreq k : ℂ) ^ 2 *
            (-(2 / 3 : ℂ) * (k : ℂ) ^ 4 * (2 * (k : ℂ) ^ 2 - 3)) * ((‖A‖ ^ 2 : ℝ) : ℂ) * A)
        = -(2 / 3 : ℂ) * (Complex.I * Complex.I) * (k : ℂ) ^ 6 * (jeansFreq k : ℂ) ^ 2 *
            (2 * (k : ℂ) ^ 2 - 3) * ((‖A‖ ^ 2 : ℝ) : ℂ) * A := by ring
      _ = (2 / 3 : ℂ) * (k : ℂ) ^ 6 * ((k : ℂ) ^ 2 - 1) * (2 * (k : ℂ) ^ 2 - 3) *
            ((‖A‖ ^ 2 : ℝ) : ℂ) * A := by
          rw [Complex.I_mul_I, hdispC]; ring
  refine ⟨?_, h2, ?_⟩
  · rw [h2]
    simp only [paperGammaCoeff_apply, gammaCoeff_apply]
    push_cast
    field_simp [hωC]
    ring
  · rw [h2]
    have hk2 : (k : ℂ) ^ 2 - 1 ≠ 0 := by
      have : k ^ 2 - 1 ≠ 0 := by nlinarith
      exact_mod_cast this
    have hk3C : 2 * (k : ℂ) ^ 2 - 3 ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hk3
    simp [hkC, hk2, hk3C, hA]

/-! ### Dispersion derivative and modulational instability threshold $\alpha$ (`omdis`, `gama`) -/

/-- Second derivative of the Jeans dispersion frequency: $\omega''(k) = -1/\omega(k)^3$ for
$k > 1$ (`omdis`, line 774). -/
theorem hasDerivAt_groupVelocity_eq_omegaSecondDeriv {k : ℝ} (hk : 1 < k) :
    HasDerivAt groupVelocity (omegaSecondDeriv k) k := by
  have hkabs : 1 < |k| := by rw [abs_of_pos (by linarith)]; exact hk
  have hωpos : 0 < jeansFreq k := jeansFreq_pos hk
  have hωne : jeansFreq k ≠ 0 := hωpos.ne'
  have hdisp : jeansFreq k ^ 2 = k ^ 2 - 1 := jeansFreq_sq hkabs.le
  have h1 : HasDerivAt (fun x : ℝ ↦ x) 1 k := hasDerivAt_id k
  have h2 : HasDerivAt jeansFreq (k / jeansFreq k) k := hasDerivAt_jeansFreq hkabs
  have hquot := h1.div h2 hωne
  refine hquot.congr_deriv ?_
  simp only [omegaSecondDeriv_apply]
  field_simp [hωne]
  linarith [show jeansFreq k ^ 3 = jeansFreq k * jeansFreq k ^ 2 by ring]

/-- The dispersion coefficient $\omega''(k)$ is strictly negative for all $k > 1$ (line 783). -/
theorem omegaSecondDeriv_neg {k : ℝ} (hk : 1 < k) : omegaSecondDeriv k < 0 := by
  rw [omegaSecondDeriv_apply]
  have hpos : 0 < jeansFreq k ^ 3 := pow_pos (jeansFreq_pos hk) 3
  linarith [one_div_pos.mpr hpos]

/-- Critical wavenumber ratio $\alpha = \frac{1}{4}\sqrt{21 + \sqrt{57}}$ where
$\gamma(\alpha k_J) = 0$ (line 785). -/
@[expose]
noncomputable def miAlpha : ℝ := (1 / 4 : ℝ) * Real.sqrt (21 + Real.sqrt 57)

theorem miAlpha_def : miAlpha = (1 / 4 : ℝ) * Real.sqrt (21 + Real.sqrt 57) := rfl

@[simp]
theorem miAlpha_apply : miAlpha = (1 / 4 : ℝ) * Real.sqrt (21 + Real.sqrt 57) := rfl

/-- Exact square and numerical bounds $1 < 1.32 < \alpha < 1.35$ for
$\alpha = \frac{1}{4}\sqrt{21+\sqrt{57}}$. -/
theorem miAlpha_bounds :
    1 < miAlpha ∧ miAlpha ^ 2 = (21 + Real.sqrt 57) / 16 ∧
      (132 / 100 : ℝ) < miAlpha ∧ miAlpha < (135 / 100 : ℝ) := by
  have hs57_lo : (754 / 100 : ℝ) < Real.sqrt 57 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hs57_hi : Real.sqrt 57 < (756 / 100 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hinner_pos : 0 < 21 + Real.sqrt 57 := by linarith
  have hsq : miAlpha ^ 2 = (21 + Real.sqrt 57) / 16 := by
    rw [miAlpha_apply]
    calc
      ((1 / 4 : ℝ) * Real.sqrt (21 + Real.sqrt 57)) ^ 2
        = (1 / 16 : ℝ) * Real.sqrt (21 + Real.sqrt 57) ^ 2 := by ring
      _ = (21 + Real.sqrt 57) / 16 := by rw [Real.sq_sqrt hinner_pos.le]; ring
  have hlo : (132 / 100 : ℝ) < miAlpha := by
    rw [miAlpha_apply]
    have h1 : (528 / 100 : ℝ) < Real.sqrt (21 + Real.sqrt 57) := by
      rw [Real.lt_sqrt (by norm_num)]
      linarith
    linarith
  have hhi : miAlpha < (135 / 100 : ℝ) := by
    rw [miAlpha_apply]
    have h1 : Real.sqrt (21 + Real.sqrt 57) < (540 / 100 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    linarith
  exact ⟨by linarith, hsq, hlo, hhi⟩

/-- The nonlinearity coefficient vanishes at $k = \alpha$: $\gamma(\alpha) = 0$ (line 784). -/
theorem gammaCoeff_eq_zero_at_miAlpha : gammaCoeff miAlpha = 0 := by
  obtain ⟨_, hsq, _, _⟩ := miAlpha_bounds
  have hs57 : Real.sqrt 57 ^ 2 = 57 := Real.sq_sqrt (by norm_num)
  have hpoly : 8 * miAlpha ^ 4 - 21 * miAlpha ^ 2 + 12 = 0 := by
    have h4 : miAlpha ^ 4 = ((21 + Real.sqrt 57) / 16) ^ 2 := by
      calc
        miAlpha ^ 4 = (miAlpha ^ 2) ^ 2 := by ring
        _ = ((21 + Real.sqrt 57) / 16) ^ 2 := by rw [hsq]
    rw [h4, hsq]
    linear_combination (1 / 32 : ℝ) * hs57
  rw [gammaCoeff_apply, hpoly, mul_zero, zero_div]

private lemma gamma_poly_factor (k : ℝ) :
    8 * k ^ 4 - 21 * k ^ 2 + 12 =
      8 * (k ^ 2 - miAlpha ^ 2) * (k ^ 2 - (21 - Real.sqrt 57) / 16) := by
  obtain ⟨_, hsq, _, _⟩ := miAlpha_bounds
  have hs57 : Real.sqrt 57 ^ 2 = 57 := Real.sq_sqrt (by norm_num)
  rw [hsq]
  linear_combination (1 / 32 : ℝ) * hs57

private lemma gammaCoeff_sign_aux {k : ℝ} (hk : 1 < k) :
    0 < k ^ 4 ∧ 0 < 6 * jeansFreq k ∧ 0 < k ^ 2 - (21 - Real.sqrt 57) / 16 := by
  have hkpos : 0 < k := by linarith
  have hs57_lo : (5 : ℝ) < Real.sqrt 57 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  exact ⟨pow_pos hkpos 4, mul_pos (by norm_num) (jeansFreq_pos hk), by nlinarith⟩

/-- For $k > 1$, $\gamma(k) < 0$ if and only if $k < \alpha$ (line 785). -/
theorem gammaCoeff_neg_iff {k : ℝ} (hk : 1 < k) : gammaCoeff k < 0 ↔ k < miAlpha := by
  obtain ⟨hα1, _, _, _⟩ := miAlpha_bounds
  obtain ⟨hk4, hden, hother⟩ := gammaCoeff_sign_aux hk
  have hkpos : 0 < k := by linarith
  have hαpos : 0 < miAlpha := by linarith
  have h8 : (0 : ℝ) < 8 := by norm_num
  have hpref : 0 < 8 * k ^ 4 * (k ^ 2 - (21 - Real.sqrt 57) / 16) := by positivity
  have hprod :
      k ^ 4 * (8 * (k ^ 2 - miAlpha ^ 2) * (k ^ 2 - (21 - Real.sqrt 57) / 16)) =
        (8 * k ^ 4 * (k ^ 2 - (21 - Real.sqrt 57) / 16)) * (k ^ 2 - miAlpha ^ 2) := by ring
  rw [gammaCoeff_apply, div_lt_iff₀ hden, zero_mul, gamma_poly_factor, hprod]
  constructor
  · intro hneg
    have hdiff : k ^ 2 - miAlpha ^ 2 < 0 := by nlinarith
    nlinarith
  · intro hlt
    have hdiff : k ^ 2 - miAlpha ^ 2 < 0 := by nlinarith
    nlinarith

/-- For $k > 1$, $\gamma(k) > 0$ if and only if $\alpha < k$ (line 786). -/
theorem gammaCoeff_pos_iff {k : ℝ} (hk : 1 < k) : 0 < gammaCoeff k ↔ miAlpha < k := by
  obtain ⟨hα1, _, _, _⟩ := miAlpha_bounds
  obtain ⟨hk4, hden, hother⟩ := gammaCoeff_sign_aux hk
  have hkpos : 0 < k := by linarith
  have hαpos : 0 < miAlpha := by linarith
  have h8 : (0 : ℝ) < 8 := by norm_num
  have hpref : 0 < 8 * k ^ 4 * (k ^ 2 - (21 - Real.sqrt 57) / 16) := by positivity
  have hprod :
      k ^ 4 * (8 * (k ^ 2 - miAlpha ^ 2) * (k ^ 2 - (21 - Real.sqrt 57) / 16)) =
        (8 * k ^ 4 * (k ^ 2 - (21 - Real.sqrt 57) / 16)) * (k ^ 2 - miAlpha ^ 2) := by ring
  rw [gammaCoeff_apply, lt_div_iff₀ hden, zero_mul, gamma_poly_factor, hprod]
  constructor
  · intro hpos
    have hdiff : 0 < k ^ 2 - miAlpha ^ 2 := by nlinarith
    nlinarith
  · intro hgt
    have hdiff : 0 < k ^ 2 - miAlpha ^ 2 := by nlinarith
    nlinarith

end Papers.arxiv_2312_16577
