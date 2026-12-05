module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anvar Reyimberganov, "Integration of the
   nonlinear Schrödinger equation with a self-consistent source and nonzero boundary
   conditions", arXiv:2301.04588v1, https://arxiv.org/abs/2301.04588. Original paper copyright (c)
   2023 Anvar Reyimberganov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04588.ScatteringPreliminaries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Example 1: Exact One-Soliton Solutions under Conditions (A) and (B)

## Source correspondence
- Reference: Anvar Reyimberganov, *Integration of the nonlinear Schrödinger equation with a
  self-consistent source and nonzero boundary conditions*, `arXiv:2301.04588v1` (2023), Section 4,
  Example 1 (`\label{exm1}`, `main.tex`, lines 572–608).
- Soliton parameters and non-vacuity (`main.tex`, lines 576–584):
  `SolitonParams`, `SolitonParams.zeta`, `exampleSolitonParams`.
- One-soliton potential and exact defocusing NLS left-hand side (`main.tex`, lines 592, 599):
  `solitonDenom`, `solitonU`, `nlsLHS_solitonU`.
- Example 1, Case (A) (`main.tex`, lines 592–597):
  `solitonGA`, `solitonFA`, `solitonGVecA`, `solitonFA_satisfiesSpectralVecAt`,
  `solitonGVecA_satisfiesAdjointSpectralVecAt`, `solitonCaseA_satisfiesNLSWithSourceAt`,
  `solitonCaseA_integral_eq`, `solitonCaseA_satisfiesConditionA`.
- Example 1, Case (B) (`main.tex`, lines 598–608, with repaired sign `-e^{i\theta}` in line 606):
  `solitonGB`, `solitonFB`, `solitonGVecB`, `solitonFB_satisfiesSpectralVecAt`,
  `solitonGVecB_satisfiesAdjointSpectralVecAt`, `solitonCaseB_sigma3Pairing_eq`,
  `solitonCaseB_satisfiesNLSWithSourceAt`, `solitonCaseB_satisfiesConditionB`.
- Direct scattering data and time evolution (`main.tex`, lines 582–590):
  `solitonA`, `solitonSpectralZ`, `solitonScatteringData`, `solitonScatteringData_xi_mem`,
  `solitonScatteringData_a_zero`, `solitonScatteringData_a_norm`,
  `solitonScatteringData_evolution`, `solitonScatteringData_caseA_evolution`,
  `solitonScatteringData_caseB_evolution`.
- Counterexamples to the two literal typos (`main.tex`, lines 576 and 606):
  `solitonU0Literal`, `solitonU0Literal_tendsto_atBot`, `example1_literal_u0_limit_ne`,
  `solitonGVecBLiteral`, `solitonGVecBLiteral_sigma3Pairing_ne`,
  `example1_literal_G1B_not_solution`.

## Mathematical summary
This module constructs the exact one-soliton solutions of the defocusing nonlinear Schrödinger
equation with a self-consistent source and nonzero boundary conditions in both Case (A) and
Case (B), verifies all PDE, spectral, adjoint spectral, normalization, and direct scattering
evolution identities under standard Lean axioms, and proves counterexamples to the two literal
sign/factor typos in `main.tex` lines 576 and 606.
-/

namespace Papers.arxiv_2301_04588

open Complex Matrix MeasureTheory Filter Topology

public section
noncomputable section

/-! ### Soliton parameters and non-vacuous concrete instance -/

/-- Parameter package for the exact one-soliton solution of Example 1 (`\label{exm1}`,
`main.tex`, lines 576–590): boundary parameters $P = (\rho, \alpha_-, \alpha_+)$, positive real
constants $\nu \in (0, \rho)$ and $c > 0$, and the reflectionless trace-formula phase-jump
compatibility $e^{-i\theta} = (\zeta + i\nu)/(\zeta - i\nu)$ with $\zeta = \sqrt{\rho^2 - \nu^2}$
(Section 3, line 276 with $r = 0$, $N = 1$). -/
structure SolitonParams where
  /-- Nonzero boundary parameters $(\rho, \alpha_-, \alpha_+)$. -/
  P : BoundaryParams
  /-- Soliton width parameter $\nu > 0$. -/
  ν : ℝ
  /-- Soliton center / norming constant $c > 0$. -/
  c : ℝ
  /-- Strict positivity $\nu > 0$. -/
  hν : 0 < ν
  /-- Soliton bound $\nu < \rho$. -/
  hν_lt : ν < P.ρ
  /-- Strict positivity $c > 0$. -/
  hc : 0 < c
  /-- Trace-formula phase compatibility $e^{-i\theta} = (\zeta + i\nu)/(\zeta - i\nu)$. -/
  hphase :
    Complex.exp (-I * (P.theta : ℂ)) =
      ((Real.sqrt (P.ρ ^ 2 - ν ^ 2) : ℂ) + I * (ν : ℂ)) /
        ((Real.sqrt (P.ρ ^ 2 - ν ^ 2) : ℂ) - I * (ν : ℂ))

/-- Discrete eigenvalue $\zeta = \sqrt{\rho^2 - \nu^2}$ (`main.tex`, line 583). -/
def SolitonParams.zeta (S : SolitonParams) : ℝ := Real.sqrt (S.P.ρ ^ 2 - S.ν ^ 2)

theorem SolitonParams.zeta_def (S : SolitonParams) :
    S.zeta = Real.sqrt (S.P.ρ ^ 2 - S.ν ^ 2) := by rfl
theorem SolitonParams.zeta_sq_add_nu_sq (S : SolitonParams) : S.zeta ^ 2 + S.ν ^ 2 = S.P.ρ ^ 2 := by
  rw [SolitonParams.zeta_def, Real.sq_sqrt (by nlinarith [S.hν, S.hν_lt, S.P.hρ])]; ring
theorem SolitonParams.zeta_pos (S : SolitonParams) : 0 < S.zeta :=
  Real.sqrt_pos.mpr (by nlinarith [S.hν, S.hν_lt, S.P.hρ])
theorem SolitonParams.zeta_lt_rho (S : SolitonParams) : S.zeta < S.P.ρ := by
  nlinarith [S.zeta_sq_add_nu_sq, S.hν, S.zeta_pos, S.P.hρ]
theorem SolitonParams.discreteP_zeta (S : SolitonParams) :
    discreteP S.P.ρ S.zeta = I * (S.ν : ℂ) := by
  rw [discreteP_def, show S.P.ρ ^ 2 - S.zeta ^ 2 = S.ν ^ 2 by linarith [S.zeta_sq_add_nu_sq],
    Real.sqrt_sq (le_of_lt S.hν)]
theorem SolitonParams.rho_ne_zero (S : SolitonParams) : (S.P.ρ : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (ne_of_gt S.P.hρ)
theorem SolitonParams.nu_ne_zero (S : SolitonParams) : (S.ν : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (ne_of_gt S.hν)
theorem SolitonParams.zeta_add_I_nu_ne_zero (S : SolitonParams) :
    (S.zeta : ℂ) + I * (S.ν : ℂ) ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h; simp at hre; linarith [S.zeta_pos]
theorem SolitonParams.zeta_sub_I_nu_ne_zero (S : SolitonParams) :
    (S.zeta : ℂ) - I * (S.ν : ℂ) ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h; simp at hre; linarith [S.zeta_pos]
theorem SolitonParams.complex_sq_identity (S : SolitonParams) :
    ((S.zeta : ℂ) + I * (S.ν : ℂ)) * ((S.zeta : ℂ) - I * (S.ν : ℂ)) = (S.P.ρ : ℂ) ^ 2 := by
  have h : (S.zeta : ℂ) ^ 2 + (S.ν : ℂ) ^ 2 = (S.P.ρ : ℂ) ^ 2 := by
    exact_mod_cast S.zeta_sq_add_nu_sq
  linear_combination h - (S.ν : ℂ) ^ 2 * I_mul_I
theorem SolitonParams.exp_neg_I_theta (S : SolitonParams) :
    Complex.exp (-I * (S.P.theta : ℂ)) =
      ((S.zeta : ℂ) + I * (S.ν : ℂ)) / ((S.zeta : ℂ) - I * (S.ν : ℂ)) := S.hphase
theorem SolitonParams.exp_I_theta (S : SolitonParams) :
    Complex.exp (I * (S.P.theta : ℂ)) =
      ((S.zeta : ℂ) - I * (S.ν : ℂ)) / ((S.zeta : ℂ) + I * (S.ν : ℂ)) := by
  rw [show Complex.exp (I * (S.P.theta : ℂ)) = (Complex.exp (-I * (S.P.theta : ℂ)))⁻¹ by
    rw [← Complex.exp_neg]; congr 1; ring, S.exp_neg_I_theta, inv_div]

private theorem exp_neg_I_phase_mul_exp_I_phase (α ρ t : ℝ) :
    Complex.exp (I * (α : ℂ) - 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ)) *
      Complex.exp (-I * (α : ℂ) + 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ)) = 1 := by
  rw [← Complex.exp_add, show (I * (α : ℂ) - 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ)) +
    (-I * (α : ℂ) + 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ)) = 0 by ring, Complex.exp_zero]
private theorem star_exp_phase_soliton (α ρ t : ℝ) :
    star (Complex.exp (I * (α : ℂ) - 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ))) =
      Complex.exp (-I * (α : ℂ) + 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]; congr 1
  simp only [map_sub, map_mul, map_pow, conj_I, conj_ofReal, map_ofNat]; ring
private theorem star_exp_neg_phase_soliton (α ρ t : ℝ) :
    star (Complex.exp (-I * (α : ℂ) + 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ))) =
      Complex.exp (I * (α : ℂ) - 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]; congr 1
  simp only [map_add, map_neg, map_mul, map_pow, conj_I, conj_ofReal, map_ofNat]; ring
private theorem I_pow_three : (I : ℂ) ^ 3 = -I := by rw [pow_succ, Complex.I_sq]; ring
private theorem I_pow_four : (I : ℂ) ^ 4 = 1 := by
  rw [pow_succ, I_pow_three]; linear_combination -I_mul_I
private theorem I_pow_five : (I : ℂ) ^ 5 = I := by rw [pow_succ, I_pow_four, one_mul]
private theorem rho_sq_eq (S : SolitonParams) :
    (S.P.ρ : ℂ) ^ 2 = (S.zeta : ℂ) ^ 2 + (S.ν : ℂ) ^ 2 := by
  exact_mod_cast S.zeta_sq_add_nu_sq.symm
private theorem star_real_eq (r : ℝ) : star (r : ℂ) = (r : ℂ) := by
  rw [Complex.star_def, conj_ofReal]
private theorem star_I_eq : star (I : ℂ) = -I := by rw [Complex.star_def, Complex.conj_I]

theorem SolitonParams.exp_alphaMinus_eq (S : SolitonParams) (t : ℝ) :
    Complex.exp (I * (S.P.αMinus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ)) =
      Complex.exp (I * (S.P.αPlus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ)) *
        (((S.zeta : ℂ) + I * (S.ν : ℂ)) / ((S.zeta : ℂ) - I * (S.ν : ℂ))) := by
  rw [← S.exp_neg_I_theta, ← Complex.exp_add]; congr 1
  rw [BoundaryParams.theta_def]; push_cast; ring
theorem SolitonParams.exp_neg_alphaMinus_eq (S : SolitonParams) (t : ℝ) :
    Complex.exp (-I * (S.P.αMinus : ℂ) + 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ)) =
      Complex.exp (-I * (S.P.αPlus : ℂ) + 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ)) *
        (((S.zeta : ℂ) - I * (S.ν : ℂ)) / ((S.zeta : ℂ) + I * (S.ν : ℂ))) := by
  rw [← S.exp_I_theta, ← Complex.exp_add]; congr 1
  rw [BoundaryParams.theta_def]; push_cast; ring

/-- Concrete non-vacuous instance of `SolitonParams` with $\rho = 1$, $\nu = 4/5$,
$\zeta = 3/5$, $c = 1$, $\alpha_- = 1/10 > 0$, and $\alpha_+ \in (0, 2\pi)$ chosen via
`Complex.arg` (satisfying all strict positivity conditions of `main.tex:577`). -/
def exampleSolitonParams : SolitonParams :=
  let w : ℂ := ((3 / 5 : ℂ) - I * (4 / 5 : ℂ)) / ((3 / 5 : ℂ) + I * (4 / 5 : ℂ))
  let α : ℝ := w.arg + 2 * Real.pi
  have hw_val : w = (-7 / 25 : ℂ) + I * (-24 / 25 : ℂ) := by
    have hden : (3 / 5 : ℂ) + I * (4 / 5 : ℂ) ≠ 0 := fun h ↦ by
      have hre := congrArg Complex.re h; norm_num at hre
    rw [div_eq_iff hden]; ring_nf; simp only [Complex.I_sq]; ring
  have hw_re : w.re = -7 / 25 := by rw [hw_val]; norm_num
  have hw_im : w.im = -24 / 25 := by rw [hw_val]; norm_num
  have hw_norm : ‖w‖ = 1 := by rw [hw_val, Complex.norm_def, Complex.normSq_apply]; norm_num
  have hw_arg_neg : w.arg < 0 := Complex.arg_neg_iff.mpr (by linarith)
  have hw_arg_lt : w.arg < -(Real.pi / 2) := by
    by_contra hge; push Not at hge
    have hcos : 0 ≤ Real.cos w.arg :=
      Real.cos_nonneg_of_mem_Icc ⟨hge, le_trans hw_arg_neg.le (by linarith [Real.pi_pos])⟩
    have hcw : Real.cos w.arg = -7 / 25 := by
      have := Complex.cos_arg (show w ≠ 0 by intro h; rw [h] at hw_norm; norm_num at hw_norm)
      rw [hw_re, hw_norm, div_one] at this; exact this
    linarith
  have hexp_α : Complex.exp (I * (α : ℂ)) = w := by
    have h1 : Complex.exp ((w.arg : ℂ) * I) = w := by
      simpa [hw_norm] using Complex.norm_mul_exp_arg_mul_I w
    rw [show α = w.arg + 2 * Real.pi from rfl, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_ofNat, mul_add, Complex.exp_add,
      show I * (2 * (Real.pi : ℂ)) = 2 * Real.pi * I by ring, Complex.exp_two_pi_mul_I,
      mul_one, mul_comm]; exact h1
  { P := { ρ := 1, αMinus := 1 / 10, αPlus := α + 1 / 10, hρ := by norm_num
           hαMinus_nonneg := by norm_num
           hαMinus_lt := by linarith [Real.pi_gt_three]
           hαPlus_nonneg := by dsimp only [α]; linarith [Complex.neg_pi_lt_arg w, Real.pi_pos]
           hαPlus_lt := by dsimp only [α]; linarith [Real.pi_gt_three] }
    ν := 4 / 5, c := 1, hν := by norm_num, hν_lt := by norm_num, hc := by norm_num
    hphase := by
      have hsqrt : Real.sqrt ((1 : ℝ) ^ 2 - (4 / 5 : ℝ) ^ 2) = 3 / 5 := by
        rw [show (1 : ℝ) ^ 2 - (4 / 5 : ℝ) ^ 2 = (3 / 5 : ℝ) ^ 2 by norm_num]
        exact Real.sqrt_sq (by norm_num)
      rw [BoundaryParams.theta_def, show α + 1 / 10 - 1 / 10 = α by ring, hsqrt,
        show Complex.exp (-I * (α : ℂ)) = (Complex.exp (I * (α : ℂ)))⁻¹ by
          rw [← Complex.exp_neg]; congr 1; ring, hexp_α]
      simp only [w, inv_div]; push_cast; rfl }

theorem exampleSolitonParams_zeta : exampleSolitonParams.zeta = 3 / 5 := by
  rw [SolitonParams.zeta_def]; change Real.sqrt ((1 : ℝ) ^ 2 - (4 / 5 : ℝ) ^ 2) = 3 / 5
  rw [show (1 : ℝ) ^ 2 - (4 / 5 : ℝ) ^ 2 = (3 / 5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem exampleSolitonParams_alpha_pos :
    0 < exampleSolitonParams.P.αMinus ∧ 0 < exampleSolitonParams.P.αPlus := by
  refine ⟨by norm_num [exampleSolitonParams], ?_⟩
  change 0 < _ + 2 * Real.pi + 1 / 10
  linarith [Complex.neg_pi_lt_arg
    (((3 / 5 : ℂ) - I * (4 / 5 : ℂ)) / ((3 / 5 : ℂ) + I * (4 / 5 : ℂ))), Real.pi_pos]

/-! ### Exact one-soliton potential and defocusing NLS left-hand side -/

/-- Positive real denominator $D(x, t) = e^{\nu x} + c e^{-\nu x + 4\zeta\nu t - g(t)}$ of the
exact one-soliton solution (`main.tex`, lines 592 and 599). -/
def solitonDenom (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) : ℝ :=
  Real.exp (S.ν * x) + S.c * Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t)
theorem solitonDenom_def (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) :
    solitonDenom S g x t =
      Real.exp (S.ν * x) + S.c * Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t) := by rfl
theorem solitonDenom_pos (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) :
    0 < solitonDenom S g x t := by rw [solitonDenom_def]; positivity [S.hc]
theorem solitonDenom_ne_zero (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) :
    (solitonDenom S g x t : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (ne_of_gt (solitonDenom_pos S g x t))
private theorem solitonDenom_ofReal (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) :
    (solitonDenom S g x t : ℂ) = (Real.exp (S.ν * x) : ℂ) +
      (S.c : ℂ) * (Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t) : ℂ) := by
  rw [solitonDenom_def, Complex.ofReal_add, Complex.ofReal_mul]

/-- Exact one-soliton potential $u(x, t)$ (`main.tex`, lines 592 and 599). -/
def solitonU (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) : ℂ :=
  (S.P.ρ : ℂ) * Complex.exp (-2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ)) *
    ((Complex.exp (I * (S.P.αPlus : ℂ)) * (Real.exp (S.ν * x) : ℂ) +
        Complex.exp (I * (S.P.αMinus : ℂ)) * (S.c : ℂ) *
          (Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t) : ℂ)) / (solitonDenom S g x t : ℂ))
theorem solitonU_def (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) :
    solitonU S g x t = (S.P.ρ : ℂ) * Complex.exp (-2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ)) *
      ((Complex.exp (I * (S.P.αPlus : ℂ)) * (Real.exp (S.ν * x) : ℂ) +
          Complex.exp (I * (S.P.αMinus : ℂ)) * (S.c : ℂ) *
            (Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t) : ℂ)) / (solitonDenom S g x t : ℂ)) :=
  by rfl

private theorem solitonU_eq_div (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) :
    solitonU S g x t =
      (S.P.ρ : ℂ) * Complex.exp (I * (S.P.αPlus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ)) *
        ((Real.exp (S.ν * x) : ℂ) +
          (((S.zeta : ℂ) + I * (S.ν : ℂ)) / ((S.zeta : ℂ) - I * (S.ν : ℂ))) *
            ((S.c : ℂ) * (Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t) : ℂ))) /
        (solitonDenom S g x t : ℂ) := by
  have hw_p : Complex.exp (-2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ)) *
      Complex.exp (I * (S.P.αPlus : ℂ)) =
      Complex.exp (I * (S.P.αPlus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hw_m : Complex.exp (-2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ)) *
      Complex.exp (I * (S.P.αMinus : ℂ)) =
      Complex.exp (I * (S.P.αPlus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ)) *
        (((S.zeta : ℂ) + I * (S.ν : ℂ)) / ((S.zeta : ℂ) - I * (S.ν : ℂ))) := by
    rw [← Complex.exp_add, show -2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ) + I * (S.P.αMinus : ℂ) =
      I * (S.P.αMinus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ) by ring, S.exp_alphaMinus_eq t]
  rw [solitonU_def, show ∀ r e a b c d : ℂ, r * e * ((a * b + c * d) / (solitonDenom S g x t : ℂ)) =
    r * ((e * a) * b + (e * c) * d) / (solitonDenom S g x t : ℂ) from fun _ _ _ _ _ _ ↦ by ring,
    ← mul_assoc (Complex.exp (-2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))), hw_p, hw_m]; ring

private theorem solitonU_eq_phase_split (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) :
    solitonU S g x t =
      (S.P.ρ : ℂ) * Complex.exp (I * (S.P.αPlus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ)) *
        (1 + (2 * I * (S.ν : ℂ) / ((S.zeta : ℂ) - I * (S.ν : ℂ))) *
          ((S.c * Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t) /
            solitonDenom S g x t : ℝ) : ℂ)) := by
  set Ep : ℂ := (Real.exp (S.ν * x) : ℂ); set zm : ℂ := (S.zeta : ℂ) - I * (S.ν : ℂ)
  set Em : ℂ := (S.c : ℂ) * (Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t) : ℂ)
  have hD : (solitonDenom S g x t : ℂ) = Ep + Em := solitonDenom_ofReal S g x t
  have hD0 : Ep + Em ≠ 0 := hD ▸ solitonDenom_ne_zero S g x t
  have hzm : zm ≠ 0 := S.zeta_sub_I_nu_ne_zero
  rw [solitonU_eq_div, Complex.ofReal_div, Complex.ofReal_mul, hD]
  change (S.P.ρ : ℂ) * _ * (Ep + ((S.zeta : ℂ) + I * (S.ν : ℂ)) / zm * Em) / (Ep + Em) =
    (S.P.ρ : ℂ) * _ * (1 + 2 * I * (S.ν : ℂ) / zm * (Em / (Ep + Em)))
  field_simp; simp only [zm]; ring

private theorem exp_pos_mul_exp_neg_soliton (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) :
    (Real.exp (S.ν * x) : ℂ) *
        ((S.c : ℂ) * (Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t) : ℂ)) =
      (S.c : ℂ) * (Real.exp (4 * S.zeta * S.ν * t - g t) : ℂ) := by
  rw [mul_left_comm, ← Complex.ofReal_mul (Real.exp _), ← Real.exp_add]; congr 3; ring

private theorem norm_sq_solitonU (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) :
    (‖solitonU S g x t‖ : ℂ) ^ 2 = (S.P.ρ : ℂ) ^ 2 -
      4 * (S.ν : ℂ) ^ 2 * ((S.c : ℂ) * (Real.exp (4 * S.zeta * S.ν * t - g t) : ℂ)) /
        (solitonDenom S g x t : ℂ) ^ 2 := by
  have hmul : (‖solitonU S g x t‖ : ℂ) ^ 2 = solitonU S g x t * star (solitonU S g x t) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hmul, solitonU_eq_phase_split]
  set wp : ℂ := Complex.exp (I * (S.P.αPlus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))
  set q : ℝ := S.c * Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t) / solitonDenom S g x t
  set zp : ℂ := (S.zeta : ℂ) + I * (S.ν : ℂ); set zm : ℂ := (S.zeta : ℂ) - I * (S.ν : ℂ)
  have hstar_fac : star (2 * I * (S.ν : ℂ) / zm) = -2 * I * (S.ν : ℂ) / zp := by
    simp only [zm, zp, Complex.star_def, map_div₀, map_sub, map_mul, map_ofNat, conj_I, conj_ofReal]
    ring
  have hprod : ((S.P.ρ : ℂ) * wp * (1 + 2 * I * (S.ν : ℂ) / zm * (q : ℂ))) *
      star ((S.P.ρ : ℂ) * wp * (1 + 2 * I * (S.ν : ℂ) / zm * (q : ℂ))) = (S.P.ρ : ℂ) ^ 2 *
        (wp * star wp) * ((1 + 2 * I * (S.ν : ℂ) / zm * (q : ℂ)) *
          (1 + -2 * I * (S.ν : ℂ) / zp * (q : ℂ))) := by
    simp only [star_mul, star_add, star_one, star_real_eq, hstar_fac]; ring
  rw [hprod, star_exp_phase_soliton, exp_neg_I_phase_mul_exp_I_phase, mul_one]
  set Ep : ℂ := (Real.exp (S.ν * x) : ℂ)
  set Em : ℂ := (S.c : ℂ) * (Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t) : ℂ)
  have hD : (solitonDenom S g x t : ℂ) = Ep + Em := solitonDenom_ofReal S g x t
  have hD_ne : Ep + Em ≠ 0 := hD ▸ solitonDenom_ne_zero S g x t
  have hq_eq : (q : ℂ) = Em / (Ep + Em) := by
    dsimp only [q]; rw [Complex.ofReal_div, Complex.ofReal_mul, hD]
  rw [hq_eq, hD, ← exp_pos_mul_exp_neg_soliton S g x t]
  change (S.P.ρ : ℂ) ^ 2 * ((1 + 2 * I * (S.ν : ℂ) / zm * (Em / (Ep + Em))) *
    (1 + -2 * I * (S.ν : ℂ) / zp * (Em / (Ep + Em)))) =
    (S.P.ρ : ℂ) ^ 2 - 4 * (S.ν : ℂ) ^ 2 * (Ep * Em) / (Ep + Em) ^ 2
  have hzp : zp ≠ 0 := S.zeta_add_I_nu_ne_zero; have hzm : zm ≠ 0 := S.zeta_sub_I_nu_ne_zero
  field_simp; simp only [zp, zm]; rw [rho_sq_eq]; ring_nf; simp only [Complex.I_sq]; ring

private theorem hasDerivAt_solitonDenom_x (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) :
    HasDerivAt (fun y ↦ solitonDenom S g y t)
      (S.ν * (Real.exp (S.ν * x) - S.c * Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t))) x :=
  (((hasDerivAt_id x).const_mul S.ν).exp.fun_add (((((hasDerivAt_id x).const_mul
    (-S.ν)).add_const (4 * S.zeta * S.ν * t)).sub_const (g t)).exp.const_mul S.c)).congr_deriv
    (by dsimp only [id_eq]; ring)

private theorem hasDerivAt_solitonQ_x (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) :
    HasDerivAt
      (fun y ↦ S.c * Real.exp (-S.ν * y + 4 * S.zeta * S.ν * t - g t) / solitonDenom S g y t)
      (-2 * S.ν * S.c * Real.exp (4 * S.zeta * S.ν * t - g t) / solitonDenom S g x t ^ 2) x := by
  have hnum := ((((hasDerivAt_id x).const_mul (-S.ν)).add_const
    (4 * S.zeta * S.ν * t)).sub_const (g t)).exp.const_mul S.c
  have hDpos := ne_of_gt (solitonDenom_pos S g x t)
  refine (hnum.div (hasDerivAt_solitonDenom_x S g x t) hDpos).congr_deriv ?_
  have hab : Real.exp (S.ν * x) * Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t) =
      Real.exp (4 * S.zeta * S.ν * t - g t) := by rw [← Real.exp_add]; congr 1; ring
  dsimp only [id_eq]; rw [solitonDenom_def] at hDpos ⊢; rw [← hab]; field_simp [hDpos]; ring

private theorem hasDerivAt_solitonQ_t (S : SolitonParams) {g : ℝ → ℝ} {g' : ℝ} (x t : ℝ)
    (hg : HasDerivAt g g' t) :
    HasDerivAt
      (fun s ↦ S.c * Real.exp (-S.ν * x + 4 * S.zeta * S.ν * s - g s) / solitonDenom S g x s)
      ((4 * S.zeta * S.ν - g') * S.c * Real.exp (4 * S.zeta * S.ν * t - g t) /
        solitonDenom S g x t ^ 2) t := by
  have hnum := ((((hasDerivAt_id t).const_mul (4 * S.zeta * S.ν)).const_add
    (-S.ν * x)).fun_sub hg).exp.const_mul S.c
  have hDpos := ne_of_gt (solitonDenom_pos S g x t)
  refine (hnum.div (hnum.const_add (Real.exp (S.ν * x))) hDpos).congr_deriv ?_
  have hab : Real.exp (S.ν * x) * Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t) =
      Real.exp (4 * S.zeta * S.ν * t - g t) := by rw [← Real.exp_add]; congr 1; ring
  dsimp only [id_eq]; rw [solitonDenom_def] at hDpos ⊢; rw [← hab]; field_simp [hDpos]; ring

/-- Exact defocusing NLS left-hand side for `solitonU S g` (`main.tex`, lines 592 and 599). -/
theorem nlsLHS_solitonU (S : SolitonParams) {g : ℝ → ℝ} {g' : ℝ} (x t : ℝ)
    (hg : HasDerivAt g g' t) :
    nlsLHS (solitonU S g) x t =
      (2 * (S.ν : ℂ) * ((S.zeta : ℂ) + I * (S.ν : ℂ)) / (S.P.ρ : ℂ)) *
        Complex.exp (I * (S.P.αPlus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ)) * (g' : ℂ) *
        ((S.c : ℂ) * (Real.exp (4 * S.zeta * S.ν * t - g t) : ℂ) /
          (solitonDenom S g x t : ℂ) ^ 2) := by
  set wp : ℂ := Complex.exp (I * (S.P.αPlus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))
  set zm : ℂ := (S.zeta : ℂ) - I * (S.ν : ℂ); set γ : ℂ := 2 * I * (S.ν : ℂ) / zm
  set E0 : ℂ := (S.c : ℂ) * (Real.exp (4 * S.zeta * S.ν * t - g t) : ℂ)
  set Ep : ℂ := (Real.exp (S.ν * x) : ℂ); set D : ℂ := (solitonDenom S g x t : ℂ)
  set Em : ℂ := (S.c : ℂ) * (Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t) : ℂ)
  have hD_eq : D = Ep + Em := solitonDenom_ofReal S g x t
  have hD0 : D ≠ 0 := solitonDenom_ne_zero S g x t
  have hu_t : deriv (fun s : ℝ ↦ solitonU S g x s) t = -2 * I * (S.P.ρ : ℂ) ^ 2 * solitonU S g x t +
      (S.P.ρ : ℂ) * wp * γ * ((4 * (S.zeta : ℂ) * (S.ν : ℂ) - (g' : ℂ)) * E0 / D ^ 2) := by
    rw [show (fun s : ℝ ↦ solitonU S g x s) = fun s : ℝ ↦
        (S.P.ρ : ℂ) * Complex.exp (I * (S.P.αPlus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (s : ℂ)) *
          (1 + γ * ((S.c * Real.exp (-S.ν * x + 4 * S.zeta * S.ν * s - g s) /
            solitonDenom S g x s : ℝ) : ℂ)) from funext fun s ↦ solitonU_eq_phase_split S g x s]
    have hd_wp : HasDerivAt
        (fun s : ℝ ↦ Complex.exp (I * (S.P.αPlus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (s : ℂ)))
        (wp * (-(2 * I * (S.P.ρ : ℂ) ^ 2))) t := by
      simpa [wp] using (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
        (2 * I * (S.P.ρ : ℂ) ^ 2)).const_sub (I * (S.P.αPlus : ℂ))).cexp
    rw [((hd_wp.const_mul (S.P.ρ : ℂ)).fun_mul
      (((hasDerivAt_solitonQ_t S x t hg).ofReal_comp.const_mul γ).const_add 1)).deriv,
      solitonU_eq_phase_split]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow,
      Complex.ofReal_ofNat, E0, D]; ring
  have hu_x_fun : deriv (fun y : ℝ ↦ solitonU S g y t) = fun y : ℝ ↦ (S.P.ρ : ℂ) * wp * γ *
      ((-2 * S.ν * S.c * Real.exp (4 * S.zeta * S.ν * t - g t) /
        solitonDenom S g y t ^ 2 : ℝ) : ℂ) := by
    funext y
    rw [show (fun z : ℝ ↦ solitonU S g z t) = fun z : ℝ ↦ (S.P.ρ : ℂ) * wp *
        (1 + γ * ((S.c * Real.exp (-S.ν * z + 4 * S.zeta * S.ν * t - g t) /
          solitonDenom S g z t : ℝ) : ℂ)) from funext fun z ↦ solitonU_eq_phase_split S g z t]
    simpa [mul_assoc] using ((((hasDerivAt_solitonQ_x S g y t).ofReal_comp.const_mul γ).const_add
      1).const_mul ((S.P.ρ : ℂ) * wp)).deriv
  have hu_xx : deriv (deriv (fun y : ℝ ↦ solitonU S g y t)) x =
      (S.P.ρ : ℂ) * wp * γ * (4 * (S.ν : ℂ) ^ 2 * E0 * (Ep - Em) / D ^ 3) := by
    rw [hu_x_fun]
    have hDpos := ne_of_gt (solitonDenom_pos S g x t)
    have hreal : HasDerivAt (fun y : ℝ ↦ -2 * S.ν * S.c * Real.exp (4 * S.zeta * S.ν * t - g t) /
        solitonDenom S g y t ^ 2) (4 * S.ν ^ 2 * S.c * Real.exp (4 * S.zeta * S.ν * t - g t) *
          (Real.exp (S.ν * x) - S.c * Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t)) /
          solitonDenom S g x t ^ 3) x :=
      ((hasDerivAt_const x (-2 * S.ν * S.c * Real.exp (4 * S.zeta * S.ν * t - g t))).div
        ((hasDerivAt_solitonDenom_x S g x t).pow 2) (pow_ne_zero 2 hDpos)).congr_deriv (by
          simp only [Pi.pow_apply]; field_simp [hDpos]; ring)
    rw [(hreal.ofReal_comp.const_mul ((S.P.ρ : ℂ) * wp * γ)).deriv]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow,
      Complex.ofReal_ofNat, E0, Ep, Em, D]; ring
  rw [nlsLHS_def, hu_t, norm_sq_solitonU, hu_xx, solitonU_eq_phase_split]
  simp only [Complex.ofReal_div, Complex.ofReal_mul]
  change I * (-2 * I * (S.P.ρ : ℂ) ^ 2 * ((S.P.ρ : ℂ) * wp * (1 + γ * (Em / D))) +
        (S.P.ρ : ℂ) * wp * γ * ((4 * (S.zeta : ℂ) * (S.ν : ℂ) - (g' : ℂ)) * E0 / D ^ 2)) -
      2 * ((S.P.ρ : ℂ) * wp * (1 + γ * (Em / D))) *
        ((S.P.ρ : ℂ) ^ 2 - 4 * (S.ν : ℂ) ^ 2 * E0 / D ^ 2) +
      (S.P.ρ : ℂ) * wp * γ * (4 * (S.ν : ℂ) ^ 2 * E0 * (Ep - Em) / D ^ 3) =
    2 * (S.ν : ℂ) * ((S.zeta : ℂ) + I * (S.ν : ℂ)) / (S.P.ρ : ℂ) * wp * (g' : ℂ) * (E0 / D ^ 2)
  simp only [γ]; rw [hD_eq] at hD0 ⊢
  have hρ0 := S.rho_ne_zero; have hzm : zm ≠ 0 := S.zeta_sub_I_nu_ne_zero
  field_simp; simp only [zm]; ring_nf
  simp only [Complex.I_sq, I_pow_three, show (S.P.ρ : ℂ) ^ 4 = ((S.P.ρ : ℂ) ^ 2) ^ 2 by ring,
    rho_sq_eq]; ring

/-! ### Shared spectral, $L^2$, and integral lemmas for the one-soliton eigenfunctions -/

private theorem star_solitonU_eq_div (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) :
    star (solitonU S g x t) =
      (S.P.ρ : ℂ) * Complex.exp (-I * (S.P.αPlus : ℂ) + 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ)) *
        ((Real.exp (S.ν * x) : ℂ) +
          (((S.zeta : ℂ) - I * (S.ν : ℂ)) / ((S.zeta : ℂ) + I * (S.ν : ℂ))) *
            ((S.c : ℂ) * (Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t) : ℂ))) /
        (solitonDenom S g x t : ℂ) := by
  rw [solitonU_eq_div]
  have h5 : star (((S.zeta : ℂ) + I * (S.ν : ℂ)) / ((S.zeta : ℂ) - I * (S.ν : ℂ))) =
      ((S.zeta : ℂ) - I * (S.ν : ℂ)) / ((S.zeta : ℂ) + I * (S.ν : ℂ)) := by
    simp only [Complex.star_def, map_div₀, map_add, map_sub, map_mul, conj_I, conj_ofReal]; ring
  simp only [star_div₀, star_mul, star_add, Complex.star_def, conj_ofReal, h5]
  rw [← Complex.star_def, star_exp_phase_soliton]; ring

private theorem hasDerivAt_inv_solitonDenom_x (S : SolitonParams) (g : ℝ → ℝ) (x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (solitonDenom S g y t : ℂ)⁻¹)
      (-(S.ν : ℂ) * ((Real.exp (S.ν * x) : ℂ) -
        (S.c : ℂ) * (Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t) : ℂ)) /
        (solitonDenom S g x t : ℂ) ^ 2) x :=
  (((hasDerivAt_solitonDenom_x S g x t).ofReal_comp).inv (solitonDenom_ne_zero S g x t)).congr_deriv
    (by simp only [Complex.ofReal_mul, Complex.ofReal_sub]; ring)

private theorem baseVecF_satisfiesSpectralVecAt (S : SolitonParams) (g : ℝ → ℝ) (c₀ : ℂ)
    (x t : ℝ) :
    SatisfiesSpectralVecAt (solitonU S g) (S.zeta : ℂ)
      (fun y ↦ (c₀ * (solitonDenom S g y t : ℂ)⁻¹) •
        vecTwo (-I * ((S.zeta : ℂ) - I * (S.ν : ℂ)) / (S.P.ρ : ℂ) *
          Complex.exp (-I * (S.P.αPlus : ℂ) + 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))) 1) x t := by
  set wp : ℂ := Complex.exp (I * (S.P.αPlus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))
  set wps : ℂ := Complex.exp (-I * (S.P.αPlus : ℂ) + 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))
  set Ep : ℂ := (Real.exp (S.ν * x) : ℂ); set D : ℂ := (solitonDenom S g x t : ℂ)
  set Em : ℂ := (S.c : ℂ) * (Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t) : ℂ)
  set zp : ℂ := (S.zeta : ℂ) + I * (S.ν : ℂ); set zm : ℂ := (S.zeta : ℂ) - I * (S.ν : ℂ)
  set a₀ : ℂ := -I * zm / (S.P.ρ : ℂ) * wps
  have hD_eq : D = Ep + Em := solitonDenom_ofReal S g x t
  have hD0 : Ep + Em ≠ 0 := hD_eq ▸ solitonDenom_ne_zero S g x t
  have hρ0 := S.rho_ne_zero; have hzp : zp ≠ 0 := S.zeta_add_I_nu_ne_zero
  have hzm : zm ≠ 0 := S.zeta_sub_I_nu_ne_zero
  have hd0 := ((hasDerivAt_inv_solitonDenom_x S g x t).const_mul c₀).mul_const a₀
  have hd1 := (hasDerivAt_inv_solitonDenom_x S g x t).const_mul c₀
  rw [satisfiesSpectralVecAt_iff]
  refine ⟨fun i ↦ by fin_cases i <;> [simpa [vecTwo_smul, a₀, zm] using hd0.differentiableAt;
    simpa [vecTwo_smul] using hd1.differentiableAt], ?_, ?_⟩
  · simp only [vecTwo_smul, vecTwo_zero, vecTwo_one, mul_one]; rw [hd0.deriv, star_solitonU_eq_div]
    change c₀ * (-(S.ν : ℂ) * (Ep - Em) / D ^ 2) * a₀ -
      (S.P.ρ : ℂ) * wps * (Ep + zm / zp * Em) / D * (c₀ * D⁻¹) +
      I * (S.zeta : ℂ) * (c₀ * D⁻¹ * a₀) = 0
    simp only [a₀, hD_eq]; field_simp; simp only [zp, zm]; rw [rho_sq_eq]; ring_nf
    simp only [Complex.I_sq, I_pow_three, I_pow_four]; ring
  · simp only [vecTwo_smul, vecTwo_zero, vecTwo_one, mul_one]; rw [hd1.deriv, solitonU_eq_div]
    change c₀ * (-(S.ν : ℂ) * (Ep - Em) / D ^ 2) -
      (S.P.ρ : ℂ) * wp * (Ep + zp / zm * Em) / D * (c₀ * D⁻¹ * a₀) -
      I * (S.zeta : ℂ) * (c₀ * D⁻¹) = 0
    have hfact : (S.P.ρ : ℂ) * wp * (Ep + zp / zm * Em) / D * (c₀ * D⁻¹ * a₀) = (wp * wps) *
        ((S.P.ρ : ℂ) * (Ep + zp / zm * Em) / D * (c₀ * D⁻¹ * (-I * zm / (S.P.ρ : ℂ)))) := by
      simp only [a₀]; ring
    rw [hfact, exp_neg_I_phase_mul_exp_I_phase, one_mul, hD_eq]
    field_simp; simp only [zp, zm]; ring_nf; simp only [Complex.I_sq]; ring

private theorem baseVecG_satisfiesAdjointSpectralVecAt (S : SolitonParams) (g : ℝ → ℝ) (c₀ : ℂ)
    (x t : ℝ) :
    SatisfiesAdjointSpectralVecAt (solitonU S g) (S.zeta : ℂ)
      (fun y ↦ (c₀ * (solitonDenom S g y t : ℂ)⁻¹) •
        vecTwo (I * ((S.zeta : ℂ) - I * (S.ν : ℂ)) / (S.P.ρ : ℂ) *
          Complex.exp (I * (S.P.αMinus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))) 1) x t := by
  set wp : ℂ := Complex.exp (I * (S.P.αPlus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))
  set wps : ℂ := Complex.exp (-I * (S.P.αPlus : ℂ) + 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))
  set Ep : ℂ := (Real.exp (S.ν * x) : ℂ); set D : ℂ := (solitonDenom S g x t : ℂ)
  set Em : ℂ := (S.c : ℂ) * (Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t) : ℂ)
  set zp : ℂ := (S.zeta : ℂ) + I * (S.ν : ℂ); set zm : ℂ := (S.zeta : ℂ) - I * (S.ν : ℂ)
  have hD_eq : D = Ep + Em := solitonDenom_ofReal S g x t
  have hD0 : Ep + Em ≠ 0 := hD_eq ▸ solitonDenom_ne_zero S g x t
  have hρ0 := S.rho_ne_zero; have hzp : zp ≠ 0 := S.zeta_add_I_nu_ne_zero
  have hzm : zm ≠ 0 := S.zeta_sub_I_nu_ne_zero
  set b₀ : ℂ := I * zp / (S.P.ρ : ℂ) * wp
  have hb0_eq : I * ((S.zeta : ℂ) - I * (S.ν : ℂ)) / (S.P.ρ : ℂ) *
      Complex.exp (I * (S.P.αMinus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ)) = b₀ := by
    rw [S.exp_alphaMinus_eq t]; change I * zm / (S.P.ρ : ℂ) * (wp * (zp / zm)) = I * zp /
      (S.P.ρ : ℂ) * wp; field_simp
  rw [hb0_eq]
  have hd0 := ((hasDerivAt_inv_solitonDenom_x S g x t).const_mul c₀).mul_const b₀
  have hd1 := (hasDerivAt_inv_solitonDenom_x S g x t).const_mul c₀
  rw [satisfiesAdjointSpectralVecAt_iff]
  refine ⟨fun i ↦ by fin_cases i <;> [simpa [vecTwo_smul, b₀] using hd0.differentiableAt;
    simpa [vecTwo_smul] using hd1.differentiableAt], ?_, ?_⟩
  · simp only [vecTwo_smul, vecTwo_zero, vecTwo_one, mul_one]; rw [hd0.deriv, solitonU_eq_div]
    change c₀ * (-(S.ν : ℂ) * (Ep - Em) / D ^ 2) * b₀ -
      (S.P.ρ : ℂ) * wp * (Ep + zp / zm * Em) / D * (c₀ * D⁻¹) -
      I * (S.zeta : ℂ) * (c₀ * D⁻¹ * b₀) = 0
    simp only [b₀, hD_eq]; field_simp; simp only [zp, zm]; rw [rho_sq_eq]; ring_nf
    simp only [Complex.I_sq, I_pow_three, I_pow_four]; ring
  · simp only [vecTwo_smul, vecTwo_zero, vecTwo_one, mul_one]; rw [hd1.deriv, star_solitonU_eq_div]
    change c₀ * (-(S.ν : ℂ) * (Ep - Em) / D ^ 2) -
      (S.P.ρ : ℂ) * wps * (Ep + zm / zp * Em) / D * (c₀ * D⁻¹ * b₀) +
      I * (S.zeta : ℂ) * (c₀ * D⁻¹) = 0
    have hfact : (S.P.ρ : ℂ) * wps * (Ep + zm / zp * Em) / D * (c₀ * D⁻¹ * b₀) = (wp * wps) *
        ((S.P.ρ : ℂ) * (Ep + zm / zp * Em) / D * (c₀ * D⁻¹ * (I * zp / (S.P.ρ : ℂ)))) := by
      simp only [b₀]; ring
    rw [hfact, exp_neg_I_phase_mul_exp_I_phase, one_mul, hD_eq]
    field_simp; simp only [zp, zm]; ring_nf; simp only [Complex.I_sq]; ring

private theorem continuous_solitonDenom (S : SolitonParams) (g : ℝ → ℝ) (t : ℝ) :
    Continuous (fun s : ℝ ↦ solitonDenom S g s t) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).add
    (continuous_const.mul (Real.continuous_exp.comp
      (((continuous_const.mul continuous_id).add continuous_const).sub continuous_const)))

private theorem soliton_kernel_integrable (S : SolitonParams) (g : ℝ → ℝ) (t : ℝ) :
    Integrable
      (fun s : ℝ ↦ S.c * Real.exp (4 * S.zeta * S.ν * t - g t) / solitonDenom S g s t ^ 2)
      volume := by
  set a : ℝ := S.c * Real.exp (4 * S.zeta * S.ν * t - g t)
  have ha_pos : 0 < a := mul_pos S.hc (Real.exp_pos _)
  have hD_rw : ∀ s : ℝ, solitonDenom S g s t = Real.exp (S.ν * s) + a * Real.exp (-S.ν * s) :=
    fun s ↦ by rw [solitonDenom_def, mul_assoc S.c, ← Real.exp_add]; congr 3; ring
  have hcont : Continuous (fun s : ℝ ↦ a / solitonDenom S g s t ^ 2) :=
    continuous_const.div ((continuous_solitonDenom S g t).pow 2)
      (fun s ↦ pow_ne_zero 2 (ne_of_gt (solitonDenom_pos S g s t)))
  have hIic : IntegrableOn (fun s : ℝ ↦ a / solitonDenom S g s t ^ 2) (Set.Iic 0) volume := by
    refine ((integrableOn_exp_mul_Iic (by positivity [S.hν] : 0 < 2 * S.ν) 0).const_mul a⁻¹).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (div_nonneg (le_of_lt ha_pos) (sq_nonneg _)), hD_rw s]
    calc a / (Real.exp (S.ν * s) + a * Real.exp (-S.ν * s)) ^ 2
        ≤ a / (a * Real.exp (-S.ν * s)) ^ 2 := div_le_div_of_nonneg_left (le_of_lt ha_pos)
          (by positivity) (pow_le_pow_left₀ (by positivity)
            (le_add_of_nonneg_left (le_of_lt (Real.exp_pos _))) 2)
      _ = a⁻¹ * Real.exp ((2 * S.ν) * s) := by
          rw [show Real.exp ((2 * S.ν) * s) = (Real.exp (-S.ν * s) ^ 2)⁻¹ by
            rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring, mul_pow]
          field_simp [ne_of_gt ha_pos, ne_of_gt (Real.exp_pos (-S.ν * s))]
  have hIoi : IntegrableOn (fun s : ℝ ↦ a / solitonDenom S g s t ^ 2) (Set.Ioi 0) volume := by
    refine ((integrableOn_exp_mul_Ioi (by linarith [S.hν] : -(2 * S.ν) < 0) 0).const_mul a).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (div_nonneg (le_of_lt ha_pos) (sq_nonneg _)), hD_rw s]
    calc a / (Real.exp (S.ν * s) + a * Real.exp (-S.ν * s)) ^ 2
        ≤ a / Real.exp (S.ν * s) ^ 2 := div_le_div_of_nonneg_left (le_of_lt ha_pos)
          (by positivity) (pow_le_pow_left₀ (le_of_lt (Real.exp_pos _))
            (le_add_of_nonneg_right (by positivity)) 2)
      _ = a * Real.exp (-(2 * S.ν) * s) := by
          rw [show Real.exp (-(2 * S.ν) * s) = (Real.exp (S.ν * s) ^ 2)⁻¹ by
            rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring, div_eq_mul_inv]
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]; exact hIic.union hIoi

private theorem integral_soliton_kernel (S : SolitonParams) (g : ℝ → ℝ) (t : ℝ) :
    (∫ s : ℝ, S.c * Real.exp (4 * S.zeta * S.ν * t - g t) / solitonDenom S g s t ^ 2) =
      1 / (2 * S.ν) := by
  set a : ℝ := S.c * Real.exp (4 * S.zeta * S.ν * t - g t)
  have ha_pos : 0 < a := mul_pos S.hc (Real.exp_pos _); have hν_pos : 0 < S.ν := S.hν
  let F : ℝ → ℝ := fun s ↦ -a / (2 * S.ν * (Real.exp (2 * S.ν * s) + a))
  have hF_deriv : ∀ s : ℝ, HasDerivAt F (a / solitonDenom S g s t ^ 2) s := fun s ↦ by
    refine ((hasDerivAt_const s (-a)).div
      ((((hasDerivAt_id s).const_mul (2 * S.ν)).exp.add_const a).const_mul (2 * S.ν))
      (by positivity)).congr_deriv ?_
    have hD_rel : Real.exp (S.ν * s) * solitonDenom S g s t = Real.exp (2 * S.ν * s) + a := by
      rw [solitonDenom_def, mul_add, ← Real.exp_add, mul_left_comm, ← Real.exp_add]; dsimp only [a]
      rw [show S.ν * s + S.ν * s = 2 * S.ν * s by ring,
        show S.ν * s + (-S.ν * s + 4 * S.zeta * S.ν * t - g t) = 4 * S.zeta * S.ν * t - g t by ring]
    dsimp only [id_eq]; rw [← hD_rel, show Real.exp (2 * S.ν * s) = Real.exp (S.ν * s) ^ 2 by
      rw [← Real.exp_nat_mul]; congr 1; ring]
    field_simp [ne_of_gt hν_pos, ne_of_gt (solitonDenom_pos S g s t),
      ne_of_gt (Real.exp_pos (S.ν * s))]; ring
  have htop : Tendsto F atTop (𝓝 0) := by
    simpa [F] using tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by positivity)
      ((Real.tendsto_exp_atTop.comp
        (Tendsto.const_mul_atTop (by positivity) tendsto_id)).atTop_add tendsto_const_nhds))
  have hbot : Tendsto F atBot (𝓝 (-(1 / (2 * S.ν)))) := by
    have h3 : Tendsto F atBot (𝓝 (-a / (2 * S.ν * (0 + a)))) := tendsto_const_nhds.div
      (tendsto_const_nhds.mul ((Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atBot (by positivity) tendsto_id)).add tendsto_const_nhds))
      (by positivity)
    rwa [show -a / (2 * S.ν * (0 + a)) = -(1 / (2 * S.ν)) by
      field_simp [ne_of_gt ha_pos, ne_of_gt hν_pos]; ring] at h3
  linarith [MeasureTheory.integral_of_hasDerivAt_of_tendsto hF_deriv
    (soliton_kernel_integrable S g t) hbot htop]

private theorem memLp_soliton_vec (S : SolitonParams) (g : ℝ → ℝ) (c₀ : ℂ) (v : Fin 2 → ℂ)
    (t : ℝ) : MemLp (fun x : ℝ ↦ (c₀ * (solitonDenom S g x t : ℂ)⁻¹) • v) 2 volume := by
  have hcont : Continuous (fun x : ℝ ↦ (c₀ * (solitonDenom S g x t : ℂ)⁻¹) • v) :=
    (continuous_const.mul ((Complex.continuous_ofReal.comp (continuous_solitonDenom S g t)).inv₀
      (fun x ↦ solitonDenom_ne_zero S g x t))).smul continuous_const
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  set a : ℝ := S.c * Real.exp (4 * S.zeta * S.ν * t - g t)
  have ha_ne : a ≠ 0 := ne_of_gt (mul_pos S.hc (Real.exp_pos _))
  rw [show (fun x : ℝ ↦ ‖(c₀ * (solitonDenom S g x t : ℂ)⁻¹) • v‖ ^ 2) =
      fun x : ℝ ↦ (‖c₀‖ ^ 2 * ‖v‖ ^ 2 / a) * (a / solitonDenom S g x t ^ 2) by
    funext x; rw [norm_smul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt (solitonDenom_pos _ _ _ _)), mul_pow, mul_pow, inv_pow]
    field_simp [ha_ne, ne_of_gt (solitonDenom_pos S g x t)]]
  exact (soliton_kernel_integrable S g t).const_mul (‖c₀‖ ^ 2 * ‖v‖ ^ 2 / a)

/-! ### Example 1, Case (A) (`main.tex`, lines 592–597) -/

/-- Phase shift $g_A(t) = \int_0^t (A_1(\tau) + A_1^*(\tau))\,d\tau =
\int_0^t 2 \mathrm{Re} A_1(\tau)\,d\tau$ for Case (A) (`main.tex`, line 593). -/
def solitonGA (A₁ : ℝ → ℂ) (t : ℝ) : ℝ := ∫ τ in (0 : ℝ)..t, 2 * (A₁ τ).re
theorem solitonGA_def (A₁ : ℝ → ℂ) (t : ℝ) :
    solitonGA A₁ t = ∫ τ in (0 : ℝ)..t, 2 * (A₁ τ).re := by rfl
theorem hasDerivAt_solitonGA {A₁ : ℝ → ℂ} (hA : Continuous A₁) (t : ℝ) :
    HasDerivAt (solitonGA A₁) (2 * (A₁ t).re) t :=
  have hc : Continuous (fun τ : ℝ ↦ 2 * (A₁ τ).re) :=
    continuous_const.mul (Complex.continuous_re.comp hA)
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt

/-- Source eigenfunction $F_1(x, t)$ for Case (A) (`main.tex`, line 596). -/
def solitonFA (S : SolitonParams) (A₁ α₁ : ℝ → ℂ) (x t : ℝ) : Fin 2 → ℂ :=
  (α₁ t * (solitonDenom S (solitonGA A₁) x t : ℂ)⁻¹) •
    vecTwo (-I * ((S.zeta : ℂ) - I * (S.ν : ℂ)) / (S.P.ρ : ℂ) *
      Complex.exp (-I * (S.P.αPlus : ℂ) + 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))) 1
theorem solitonFA_def (S : SolitonParams) (A₁ α₁ : ℝ → ℂ) (x t : ℝ) :
    solitonFA S A₁ α₁ x t = (α₁ t * (solitonDenom S (solitonGA A₁) x t : ℂ)⁻¹) •
      vecTwo (-I * ((S.zeta : ℂ) - I * (S.ν : ℂ)) / (S.P.ρ : ℂ) *
        Complex.exp (-I * (S.P.αPlus : ℂ) + 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))) 1 := by rfl

/-- Adjoint source eigenfunction $G_1(x, t)$ for Case (A) (`main.tex`, line 597). -/
def solitonGVecA (S : SolitonParams) (A₁ α₁ : ℝ → ℂ) (x t : ℝ) : Fin 2 → ℂ :=
  (((S.ν : ℂ) * A₁ t / α₁ t *
      ((S.c : ℂ) * (Real.exp (4 * S.zeta * S.ν * t - solitonGA A₁ t) : ℂ))) *
      (solitonDenom S (solitonGA A₁) x t : ℂ)⁻¹) •
    vecTwo (I * ((S.zeta : ℂ) - I * (S.ν : ℂ)) / (S.P.ρ : ℂ) *
      Complex.exp (I * (S.P.αMinus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))) 1
theorem solitonGVecA_def (S : SolitonParams) (A₁ α₁ : ℝ → ℂ) (x t : ℝ) :
    solitonGVecA S A₁ α₁ x t =
      (((S.ν : ℂ) * A₁ t / α₁ t *
          ((S.c : ℂ) * (Real.exp (4 * S.zeta * S.ν * t - solitonGA A₁ t) : ℂ))) *
          (solitonDenom S (solitonGA A₁) x t : ℂ)⁻¹) •
        vecTwo (I * ((S.zeta : ℂ) - I * (S.ν : ℂ)) / (S.P.ρ : ℂ) *
          Complex.exp (I * (S.P.αMinus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))) 1 := by rfl

/-- `solitonFA` solves Eq. (3) with eigenvalue $\zeta$ (`main.tex`, line 596). -/
theorem solitonFA_satisfiesSpectralVecAt (S : SolitonParams) (A₁ α₁ : ℝ → ℂ) (x t : ℝ) :
    SatisfiesSpectralVecAt (solitonU S (solitonGA A₁)) (S.zeta : ℂ)
      (fun y ↦ solitonFA S A₁ α₁ y t) x t :=
  baseVecF_satisfiesSpectralVecAt S (solitonGA A₁) (α₁ t) x t

/-- `solitonGVecA` solves Eq. (4) with eigenvalue $\zeta$
(`main.tex`, line 597). -/
theorem solitonGVecA_satisfiesAdjointSpectralVecAt (S : SolitonParams) (A₁ α₁ : ℝ → ℂ) (x t : ℝ) :
    SatisfiesAdjointSpectralVecAt (solitonU S (solitonGA A₁)) (S.zeta : ℂ)
      (fun y ↦ solitonGVecA S A₁ α₁ y t) x t :=
  baseVecG_satisfiesAdjointSpectralVecAt S (solitonGA A₁) ((S.ν : ℂ) * A₁ t / α₁ t *
    ((S.c : ℂ) * (Real.exp (4 * S.zeta * S.ν * t - solitonGA A₁ t) : ℂ))) x t

/-- Example 1, Case (A) solves Eq. (2) for $N = 1$ (`main.tex`, lines 592–597). -/
theorem solitonCaseA_satisfiesNLSWithSourceAt (S : SolitonParams) {A₁ α₁ : ℝ → ℂ}
    (hA : Continuous A₁) (x t : ℝ) (hα : α₁ t ≠ 0) :
    SatisfiesNLSWithSourceAt 1 (solitonU S (solitonGA A₁))
      (fun _ ↦ solitonFA S A₁ α₁) (fun _ ↦ solitonGVecA S A₁ α₁) x t := by
  rw [satisfiesNLSWithSourceAt_iff, nlsLHS_solitonU S x t (hasDerivAt_solitonGA hA t),
    nlsSourceTerm_def, Fin.sum_univ_one]
  have hαs : star (α₁ t) ≠ 0 := fun h ↦ hα (by simpa using congrArg star h)
  have h2re : ((2 * (A₁ t).re : ℝ) : ℂ) = A₁ t + star (A₁ t) := by
    rw [Complex.star_def, Complex.add_conj]
  rw [h2re, solitonFA_def, solitonGVecA_def]
  simp only [vecTwo_smul, vecTwo_zero, vecTwo_one, mul_one, star_mul, star_div₀, star_inv₀,
    star_neg, star_sub, star_I_eq, star_real_eq, star_exp_neg_phase_soliton, S.exp_alphaMinus_eq t]
  set zm : ℂ := (S.zeta : ℂ) - I * (S.ν : ℂ)
  have hD0 := solitonDenom_ne_zero S (solitonGA A₁) x t
  have hρ0 := S.rho_ne_zero; have hzm : zm ≠ 0 := S.zeta_sub_I_nu_ne_zero
  field_simp; ring_nf; simp only [Complex.I_sq, I_pow_three]; ring

/-- Normalization integral $\int_{-\infty}^\infty G_1^T(s, t) F_1(s, t)\,ds = A_1(t)$ for
Case (A) (`main.tex`, Eq. (8), and lines 596–597). -/
theorem solitonCaseA_integral_eq (S : SolitonParams) (A₁ α₁ : ℝ → ℂ) (t : ℝ) (hα : α₁ t ≠ 0) :
    (∫ s : ℝ, vecDot (solitonGVecA S A₁ α₁ s t) (solitonFA S A₁ α₁ s t)) = A₁ t := by
  have hpt : ∀ s : ℝ, vecDot (solitonGVecA S A₁ α₁ s t) (solitonFA S A₁ α₁ s t) =
      (2 * (S.ν : ℂ) * A₁ t) * ((S.c * Real.exp (4 * S.zeta * S.ν * t - solitonGA A₁ t) /
        solitonDenom S (solitonGA A₁) s t ^ 2 : ℝ) : ℂ) := fun s ↦ by
    rw [solitonGVecA_def, solitonFA_def, vecTwo_smul, vecTwo_smul, vecDot_vecTwo,
      S.exp_alphaMinus_eq t]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, mul_one]
    set wp : ℂ := Complex.exp (I * (S.P.αPlus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))
    set wps : ℂ := Complex.exp (-I * (S.P.αPlus : ℂ) + 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))
    set E0 : ℂ := (S.c : ℂ) * (Real.exp (4 * S.zeta * S.ν * t - solitonGA A₁ t) : ℂ)
    set D : ℂ := (solitonDenom S (solitonGA A₁) s t : ℂ)
    set zp : ℂ := (S.zeta : ℂ) + I * (S.ν : ℂ); set zm : ℂ := (S.zeta : ℂ) - I * (S.ν : ℂ)
    have hD0 : D ≠ 0 := solitonDenom_ne_zero S (solitonGA A₁) s t
    have hρ0 := S.rho_ne_zero; have hzm : zm ≠ 0 := S.zeta_sub_I_nu_ne_zero
    have hfact : (S.ν : ℂ) * A₁ t / α₁ t * E0 * D⁻¹ * (I * zm / (S.P.ρ : ℂ) * (wp * (zp / zm))) *
        (α₁ t * D⁻¹ * (-I * zm / (S.P.ρ : ℂ) * wps)) = (wp * wps) * ((S.ν : ℂ) * A₁ t / α₁ t *
        E0 * D⁻¹ * (I * zm / (S.P.ρ : ℂ) * (zp / zm)) * (α₁ t * D⁻¹ * (-I * zm / (S.P.ρ : ℂ)))) :=
      by ring
    rw [hfact, exp_neg_I_phase_mul_exp_I_phase, one_mul]; field_simp
    simp only [zp, zm]; rw [rho_sq_eq]; ring_nf; simp only [Complex.I_sq, I_pow_four]; ring
  simp_rw [hpt]; rw [integral_const_mul]
  have hint := Complex.ofRealCLM.integral_comp_comm (soliton_kernel_integrable S (solitonGA A₁) t)
  change (2 * (S.ν : ℂ) * A₁ t) * (∫ s : ℝ, Complex.ofRealCLM (S.c *
    Real.exp (4 * S.zeta * S.ν * t - solitonGA A₁ t) /
      solitonDenom S (solitonGA A₁) s t ^ 2)) = A₁ t
  rw [hint, integral_soliton_kernel]
  change (2 * (S.ν : ℂ) * A₁ t) * ((1 / (2 * S.ν) : ℝ) : ℂ) = A₁ t
  push_cast; field_simp [S.nu_ne_zero]

theorem solitonFA_memLp (S : SolitonParams) (A₁ α₁ : ℝ → ℂ) (t : ℝ) :
    MemLp (fun x : ℝ ↦ solitonFA S A₁ α₁ x t) 2 volume :=
  memLp_soliton_vec S (solitonGA A₁) (α₁ t) _ t

theorem solitonGVecA_memLp (S : SolitonParams) (A₁ α₁ : ℝ → ℂ) (t : ℝ) :
    MemLp (fun x : ℝ ↦ solitonGVecA S A₁ α₁ x t) 2 volume :=
  memLp_soliton_vec S (solitonGA A₁) _ _ t

/-- Complete verification of Source Condition (A) for Example 1, Case (A)
(`main.tex`, lines 592–597). -/
theorem solitonCaseA_satisfiesConditionA (S : SolitonParams) {A₁ α₁ : ℝ → ℂ}
    (hA : Continuous A₁) (hα : ∀ t : ℝ, 0 ≤ t → α₁ t ≠ 0) :
    SatisfiesConditionA 1 (solitonU S (solitonGA A₁)) (fun _ _ ↦ (S.zeta : ℂ))
      (fun _ ↦ solitonFA S A₁ α₁) (fun _ ↦ solitonGVecA S A₁ α₁) (fun _ ↦ A₁) :=
  (satisfiesConditionA_iff _ _ _ _ _ _).mpr ⟨fun _ ↦ hA, fun _ t ht ↦
    ⟨solitonFA_memLp S A₁ α₁ t, solitonGVecA_memLp S A₁ α₁ t,
      fun x ↦ solitonFA_satisfiesSpectralVecAt S A₁ α₁ x t,
      fun x ↦ solitonGVecA_satisfiesAdjointSpectralVecAt S A₁ α₁ x t,
      solitonCaseA_integral_eq S A₁ α₁ t (hα t ht)⟩⟩

/-! ### Example 1, Case (B) (`main.tex`, lines 598–608) -/

/-- Phase shift $g_B(t) = -i \int_0^t (\beta_1(\tau) - \beta_1^*(\tau)) B_1(\tau)\,d\tau =
\int_0^t 2 \mathrm{Im}(\beta_1(\tau)) B_1(\tau)\,d\tau$ (`main.tex`, line 608). -/
def solitonGB (β₁ : ℝ → ℂ) (B₁ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, 2 * (β₁ τ).im * B₁ τ
theorem solitonGB_def (β₁ : ℝ → ℂ) (B₁ : ℝ → ℝ) (t : ℝ) :
    solitonGB β₁ B₁ t = ∫ τ in (0 : ℝ)..t, 2 * (β₁ τ).im * B₁ τ := by rfl
theorem hasDerivAt_solitonGB {β₁ : ℝ → ℂ} {B₁ : ℝ → ℝ} (hβ : Continuous β₁) (hB : Continuous B₁)
    (t : ℝ) : HasDerivAt (solitonGB β₁ B₁) (2 * (β₁ t).im * B₁ t) t :=
  have hc : Continuous (fun τ : ℝ ↦ 2 * (β₁ τ).im * B₁ τ) :=
    (continuous_const.mul (Complex.continuous_im.comp hβ)).mul hB
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt

/-- Source eigenfunction $F_1(x, t)$ for Case (B) (`main.tex`, line 600). -/
def solitonFB (S : SolitonParams) (β₁ : ℝ → ℂ) (B₁ : ℝ → ℝ) (x t : ℝ) : Fin 2 → ℂ :=
  ((-(S.P.ρ : ℂ) ^ 2 * (B₁ t : ℂ) / (2 * I * (S.ν : ℂ) * ((S.zeta : ℂ) - I * (S.ν : ℂ)))) *
      (solitonDenom S (solitonGB β₁ B₁) x t : ℂ)⁻¹) •
    vecTwo (-I * ((S.zeta : ℂ) - I * (S.ν : ℂ)) / (S.P.ρ : ℂ) *
      Complex.exp (-I * (S.P.αPlus : ℂ) + 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))) 1
theorem solitonFB_def (S : SolitonParams) (β₁ : ℝ → ℂ) (B₁ : ℝ → ℝ) (x t : ℝ) :
    solitonFB S β₁ B₁ x t =
      ((-(S.P.ρ : ℂ) ^ 2 * (B₁ t : ℂ) / (2 * I * (S.ν : ℂ) * ((S.zeta : ℂ) - I * (S.ν : ℂ)))) *
          (solitonDenom S (solitonGB β₁ B₁) x t : ℂ)⁻¹) •
        vecTwo (-I * ((S.zeta : ℂ) - I * (S.ν : ℂ)) / (S.P.ρ : ℂ) *
          Complex.exp (-I * (S.P.αPlus : ℂ) + 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))) 1 := by rfl

/-- Adjoint eigenfunction $G_1(x, t)$ for Case (B) (`main.tex`, lines 601–607, with the repaired
second entry $-e^{i\theta}$ in the third term on line 606). -/
def solitonGVecB (S : SolitonParams) (β₁ : ℝ → ℂ) (B₁ : ℝ → ℝ) (x t : ℝ) : Fin 2 → ℂ :=
  let g := solitonGB β₁ B₁; let D : ℂ := (solitonDenom S g x t : ℂ)
  let E0 : ℂ := (S.c : ℂ) * (Real.exp (4 * S.zeta * S.ν * t - g t) : ℂ)
  let Ep : ℂ := (Real.exp (S.ν * x) : ℂ)
  let Em : ℂ := (S.c : ℂ) * (Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t) : ℂ)
  let wp : ℂ := Complex.exp (I * (S.P.αPlus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))
  let wm : ℂ := Complex.exp (I * (S.P.αMinus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))
  ((-2 * (S.ν : ℂ) / ((S.zeta : ℂ) + I * (S.ν : ℂ)) * (E0 / D)) •
      (((S.ν : ℂ) * β₁ t - 2 * (x : ℂ) * (S.zeta : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        I • pauli3) *ᵥ
      vecTwo (I * ((S.zeta : ℂ) - I * (S.ν : ℂ)) / (S.P.ρ : ℂ) * wm) 1) +
    ((Ep ^ 2 / D) • vecTwo (I * ((S.zeta : ℂ) - I * (S.ν : ℂ)) / (S.P.ρ : ℂ) * wp) 1) +
    ((Em ^ 2 / D) • vecTwo (-I * ((S.zeta : ℂ) - I * (S.ν : ℂ)) / (S.P.ρ : ℂ) * wm)
      (-Complex.exp (I * (S.P.theta : ℂ))))

private def gBNum1 (S : SolitonParams) (β₁ : ℝ → ℂ) (B₁ : ℝ → ℝ) (x t : ℝ) : ℂ :=
  (-2 * I * (S.ν : ℂ) / (S.P.ρ : ℂ)) * ((S.ν : ℂ) * β₁ t - 2 * (x : ℂ) * (S.zeta : ℂ) + I) *
      ((S.c : ℂ) * (Real.exp (4 * S.zeta * S.ν * t - solitonGB β₁ B₁ t) : ℂ)) +
    (I * ((S.zeta : ℂ) - I * (S.ν : ℂ)) / (S.P.ρ : ℂ)) * (Real.exp (S.ν * x) : ℂ) ^ 2 -
    (I * ((S.zeta : ℂ) + I * (S.ν : ℂ)) / (S.P.ρ : ℂ)) *
      ((S.c : ℂ) * (Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - solitonGB β₁ B₁ t) : ℂ)) ^ 2

private def gBNum2 (S : SolitonParams) (β₁ : ℝ → ℂ) (B₁ : ℝ → ℝ) (x t : ℝ) : ℂ :=
  (-2 * (S.ν : ℂ) / ((S.zeta : ℂ) + I * (S.ν : ℂ))) *
      ((S.ν : ℂ) * β₁ t - 2 * (x : ℂ) * (S.zeta : ℂ) - I) *
      ((S.c : ℂ) * (Real.exp (4 * S.zeta * S.ν * t - solitonGB β₁ B₁ t) : ℂ)) +
    (Real.exp (S.ν * x) : ℂ) ^ 2 -
    (((S.zeta : ℂ) - I * (S.ν : ℂ)) / ((S.zeta : ℂ) + I * (S.ν : ℂ))) *
      ((S.c : ℂ) * (Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - solitonGB β₁ B₁ t) : ℂ)) ^ 2

private theorem solitonGVecB_entries (S : SolitonParams) (β₁ : ℝ → ℂ) (B₁ : ℝ → ℝ) (x t : ℝ) :
    solitonGVecB S β₁ B₁ x t =
      vecTwo (Complex.exp (I * (S.P.αPlus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ)) /
          (solitonDenom S (solitonGB β₁ B₁) x t : ℂ) * gBNum1 S β₁ B₁ x t)
        ((solitonDenom S (solitonGB β₁ B₁) x t : ℂ)⁻¹ * gBNum2 S β₁ B₁ x t) := by
  have hD0 := solitonDenom_ne_zero S (solitonGB β₁ B₁) x t
  dsimp only [solitonGVecB, gBNum1, gBNum2]
  rw [S.exp_alphaMinus_eq t, S.exp_I_theta, pauli3_eq_matrixTwo, ← matrixTwo_one, matrixTwo_smul,
    matrixTwo_smul, matrixTwo_add, matrixTwo_mulVec_vecTwo, vecTwo_smul, vecTwo_smul, vecTwo_smul,
    vecTwo_add, vecTwo_add, vecTwo_inj]
  simp only [smul_eq_mul, mul_zero, mul_one, add_zero]
  set zp : ℂ := (S.zeta : ℂ) + I * (S.ν : ℂ); set zm : ℂ := (S.zeta : ℂ) - I * (S.ν : ℂ)
  have hρ0 := S.rho_ne_zero; have hzm : zm ≠ 0 := S.zeta_sub_I_nu_ne_zero
  have hzp : zp ≠ 0 := S.zeta_add_I_nu_ne_zero
  constructor <;> (field_simp; ring)

/-- `solitonFB` solves Eq. (3) with eigenvalue $\zeta$ (`main.tex`, line 600). -/
theorem solitonFB_satisfiesSpectralVecAt (S : SolitonParams) (β₁ : ℝ → ℂ) (B₁ : ℝ → ℝ) (x t : ℝ) :
    SatisfiesSpectralVecAt (solitonU S (solitonGB β₁ B₁)) (S.zeta : ℂ)
      (fun y ↦ solitonFB S β₁ B₁ y t) x t :=
  baseVecF_satisfiesSpectralVecAt S (solitonGB β₁ B₁)
    (-(S.P.ρ : ℂ) ^ 2 * (B₁ t : ℂ) / (2 * I * (S.ν : ℂ) * ((S.zeta : ℂ) - I * (S.ν : ℂ)))) x t

/-- `solitonGVecB` solves Eq. (4) with eigenvalue $\zeta$ (`main.tex`,
lines 601–607 with repaired $-e^{i\theta}$ on line 606). -/
theorem solitonGVecB_satisfiesAdjointSpectralVecAt (S : SolitonParams) (β₁ : ℝ → ℂ) (B₁ : ℝ → ℝ)
    (x t : ℝ) :
    SatisfiesAdjointSpectralVecAt (solitonU S (solitonGB β₁ B₁)) (S.zeta : ℂ)
      (fun y ↦ solitonGVecB S β₁ B₁ y t) x t := by
  set g := solitonGB β₁ B₁; set D : ℂ := (solitonDenom S g x t : ℂ)
  set wp : ℂ := Complex.exp (I * (S.P.αPlus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))
  set wps : ℂ := Complex.exp (-I * (S.P.αPlus : ℂ) + 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))
  set E0 : ℂ := (S.c : ℂ) * (Real.exp (4 * S.zeta * S.ν * t - g t) : ℂ)
  set Ep : ℂ := (Real.exp (S.ν * x) : ℂ)
  set Em : ℂ := (S.c : ℂ) * (Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t) : ℂ)
  set zp : ℂ := (S.zeta : ℂ) + I * (S.ν : ℂ); set zm : ℂ := (S.zeta : ℂ) - I * (S.ν : ℂ)
  have hD_eq : D = Ep + Em := solitonDenom_ofReal S g x t
  have hE0_eq : E0 = Ep * Em := (exp_pos_mul_exp_neg_soliton S g x t).symm
  have hD0 : Ep + Em ≠ 0 := hD_eq ▸ solitonDenom_ne_zero S g x t
  have hρ0 := S.rho_ne_zero; have hzm : zm ≠ 0 := S.zeta_sub_I_nu_ne_zero
  have hzp : zp ≠ 0 := S.zeta_add_I_nu_ne_zero
  have hd_Ep2 : HasDerivAt (fun y : ℝ ↦ (Real.exp (S.ν * y) : ℂ) ^ 2)
      (2 * (S.ν : ℂ) * Ep ^ 2) x :=
    ((((hasDerivAt_id x).const_mul S.ν).exp.ofReal_comp).pow 2).congr_deriv
      (by simp only [id_eq, Complex.ofReal_mul, Complex.ofReal_one, Ep]; ring)
  have hd_Em2 : HasDerivAt
      (fun y : ℝ ↦ ((S.c : ℂ) * (Real.exp (-S.ν * y + 4 * S.zeta * S.ν * t - g t) : ℂ)) ^ 2)
      (-2 * (S.ν : ℂ) * Em ^ 2) x :=
    (((((((hasDerivAt_id x).const_mul (-S.ν)).add_const (4 * S.zeta * S.ν * t)).sub_const
      (g t)).exp).ofReal_comp).const_mul (S.c : ℂ) |>.pow 2).congr_deriv
      (by simp only [id_eq, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one, Em]; ring)
  have hd_lin : ∀ c₀ : ℂ, HasDerivAt
      (fun y : ℝ ↦ (S.ν : ℂ) * β₁ t - 2 * (y : ℂ) * (S.zeta : ℂ) + c₀) (-2 * (S.zeta : ℂ)) x :=
    fun c₀ ↦ ((((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (2 : ℂ)).mul_const
      (S.zeta : ℂ)).const_sub ((S.ν : ℂ) * β₁ t) |>.add_const c₀).congr_deriv (by simp)
  set N1' : ℂ := (-2 * I * (S.ν : ℂ) / (S.P.ρ : ℂ)) * (-2 * (S.zeta : ℂ)) * E0 +
    (I * zm / (S.P.ρ : ℂ)) * (2 * (S.ν : ℂ) * Ep ^ 2) -
    (I * zp / (S.P.ρ : ℂ)) * (-2 * (S.ν : ℂ) * Em ^ 2)
  set N2' : ℂ := (-2 * (S.ν : ℂ) / zp) * (-2 * (S.zeta : ℂ)) * E0 +
    (2 * (S.ν : ℂ) * Ep ^ 2) - (zm / zp) * (-2 * (S.ν : ℂ) * Em ^ 2)
  have hd_N1 : HasDerivAt (fun y : ℝ ↦ gBNum1 S β₁ B₁ y t) N1' x :=
    ((((hd_lin I).const_mul (-2 * I * (S.ν : ℂ) / (S.P.ρ : ℂ))).mul_const E0).fun_add
      (hd_Ep2.const_mul (I * zm / (S.P.ρ : ℂ)))).fun_sub (hd_Em2.const_mul (I * zp / (S.P.ρ : ℂ)))
  have hd_N2 : HasDerivAt (fun y : ℝ ↦ gBNum2 S β₁ B₁ y t) N2' x :=
    (((((by simpa only [sub_eq_add_neg] using hd_lin (-I) : HasDerivAt
      (fun y : ℝ ↦ (S.ν : ℂ) * β₁ t - 2 * (y : ℂ) * (S.zeta : ℂ) - I) _ x)).const_mul
        (-2 * (S.ν : ℂ) / zp)).mul_const E0).fun_add hd_Ep2).fun_sub (hd_Em2.const_mul (zm / zp))
  have hd_inv := hasDerivAt_inv_solitonDenom_x S g x t
  have hfun := funext fun y ↦ solitonGVecB_entries S β₁ B₁ y t
  set N1 := gBNum1 S β₁ B₁ x t; set N2 := gBNum2 S β₁ B₁ x t
  have hN1 : N1 = (-2 * I * (S.ν : ℂ) / (S.P.ρ : ℂ)) *
      ((S.ν : ℂ) * β₁ t - 2 * (x : ℂ) * (S.zeta : ℂ) + I) * (Ep * Em) +
      (I * zm / (S.P.ρ : ℂ)) * Ep ^ 2 - (I * zp / (S.P.ρ : ℂ)) * Em ^ 2 := by rw [← hE0_eq]; rfl
  have hN2 : N2 = (-2 * (S.ν : ℂ) / zp) * ((S.ν : ℂ) * β₁ t - 2 * (x : ℂ) * (S.zeta : ℂ) - I) *
      (Ep * Em) + Ep ^ 2 - (zm / zp) * Em ^ 2 := by rw [← hE0_eq]; rfl
  have hd_g0 : HasDerivAt (fun y : ℝ ↦ solitonGVecB S β₁ B₁ y t 0)
      ((wp * (-(S.ν : ℂ) * (Ep - Em) / D ^ 2)) * N1 + (wp / D) * N1') x := by
    rw [show (fun y : ℝ ↦ solitonGVecB S β₁ B₁ y t 0) =
      fun y : ℝ ↦ (wp * (solitonDenom S g y t : ℂ)⁻¹) * gBNum1 S β₁ B₁ y t from
      funext fun y ↦ by rw [congrFun hfun y, vecTwo_zero, div_eq_mul_inv]]
    exact ((hd_inv.const_mul wp).fun_mul hd_N1).congr_deriv
      (by simp only [div_eq_mul_inv, D, Ep, Em, N1])
  have hd_g1 : HasDerivAt (fun y : ℝ ↦ solitonGVecB S β₁ B₁ y t 1)
      ((-(S.ν : ℂ) * (Ep - Em) / D ^ 2) * N2 + D⁻¹ * N2') x := by
    rw [show (fun y : ℝ ↦ solitonGVecB S β₁ B₁ y t 1) =
      fun y : ℝ ↦ (solitonDenom S g y t : ℂ)⁻¹ * gBNum2 S β₁ B₁ y t from
      funext fun y ↦ by rw [congrFun hfun y, vecTwo_one]]
    exact (hd_inv.fun_mul hd_N2).congr_deriv (by simp only [D, Ep, Em, N2])
  rw [satisfiesAdjointSpectralVecAt_iff]
  refine ⟨fun i ↦ by fin_cases i <;> [exact hd_g0.differentiableAt; exact hd_g1.differentiableAt],
    ?_, ?_⟩
  · rw [hd_g0.deriv, congrFun hfun x, vecTwo_zero, vecTwo_one, solitonU_eq_div]
    change (wp * (-(S.ν : ℂ) * (Ep - Em) / D ^ 2)) * N1 + (wp / D) * N1' -
        (S.P.ρ : ℂ) * wp * (Ep + zp / zm * Em) / D * (D⁻¹ * N2) -
        I * (S.zeta : ℂ) * (wp / D * N1) = 0
    rw [hN1, hN2, hD_eq]; simp only [N1', hE0_eq]; field_simp; simp only [zp, zm]
    rw [rho_sq_eq]; ring_nf; simp only [Complex.I_sq, I_pow_three, I_pow_four, I_pow_five]; ring
  · rw [hd_g1.deriv, congrFun hfun x, vecTwo_zero, vecTwo_one, star_solitonU_eq_div]
    have hfact : (S.P.ρ : ℂ) * wps * (Ep + zm / zp * Em) / D * (wp / D * N1) =
        (wp * wps) * ((S.P.ρ : ℂ) * (Ep + zm / zp * Em) / D * (N1 / D)) := by ring
    change (-(S.ν : ℂ) * (Ep - Em) / D ^ 2) * N2 + D⁻¹ * N2' -
        (S.P.ρ : ℂ) * wps * (Ep + zm / zp * Em) / D * (wp / D * N1) +
        I * (S.zeta : ℂ) * (D⁻¹ * N2) = 0
    rw [hfact, exp_neg_I_phase_mul_exp_I_phase, one_mul, hN1, hN2, hD_eq]
    simp only [N2', hE0_eq]; field_simp; simp only [zp, zm]; ring_nf
    simp only [Complex.I_sq, I_pow_three]; ring

/-- Symplectic pairing $G_1^T(x, t) \sigma_3 F_1(x, t) = B_1(t)$ for Case (B)
(`main.tex`, Eq. (9), and lines 600–607). -/
theorem solitonCaseB_sigma3Pairing_eq (S : SolitonParams) (β₁ : ℝ → ℂ) (B₁ : ℝ → ℝ) (x t : ℝ) :
    sigma3Pairing (solitonGVecB S β₁ B₁ x t) (solitonFB S β₁ B₁ x t) = (B₁ t : ℂ) := by
  set g := solitonGB β₁ B₁; set D : ℂ := (solitonDenom S g x t : ℂ)
  set wp : ℂ := Complex.exp (I * (S.P.αPlus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))
  set wps : ℂ := Complex.exp (-I * (S.P.αPlus : ℂ) + 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))
  set Ep : ℂ := (Real.exp (S.ν * x) : ℂ)
  set Em : ℂ := (S.c : ℂ) * (Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t) : ℂ)
  set zp : ℂ := (S.zeta : ℂ) + I * (S.ν : ℂ); set zm : ℂ := (S.zeta : ℂ) - I * (S.ν : ℂ)
  have hD_eq : D = Ep + Em := solitonDenom_ofReal S g x t
  have hE0_eq := (exp_pos_mul_exp_neg_soliton S g x t).symm
  have hD0 : Ep + Em ≠ 0 := hD_eq ▸ solitonDenom_ne_zero S g x t
  rw [solitonGVecB_entries, solitonFB_def, vecTwo_smul, sigma3Pairing_vecTwo]; simp only [mul_one]
  set N1 := gBNum1 S β₁ B₁ x t; set N2 := gBNum2 S β₁ B₁ x t
  have hfact : wp / D * N1 * (-(S.P.ρ : ℂ) ^ 2 * (B₁ t : ℂ) / (2 * I * (S.ν : ℂ) * zm) * D⁻¹ *
      (-I * zm / (S.P.ρ : ℂ) * wps)) = (wp * wps) * (N1 / D * (-(S.P.ρ : ℂ) ^ 2 * (B₁ t : ℂ) /
        (2 * I * (S.ν : ℂ) * zm) * D⁻¹ * (-I * zm / (S.P.ρ : ℂ)))) := by ring
  change wp / D * N1 * (-(S.P.ρ : ℂ) ^ 2 * (B₁ t : ℂ) / (2 * I * (S.ν : ℂ) * zm) * D⁻¹ *
      (-I * zm / (S.P.ρ : ℂ) * wps)) -
    D⁻¹ * N2 * (-(S.P.ρ : ℂ) ^ 2 * (B₁ t : ℂ) / (2 * I * (S.ν : ℂ) * zm) * D⁻¹) = (B₁ t : ℂ)
  rw [hfact, exp_neg_I_phase_mul_exp_I_phase, one_mul]
  have hN1 : N1 = (-2 * I * (S.ν : ℂ) / (S.P.ρ : ℂ)) *
      ((S.ν : ℂ) * β₁ t - 2 * (x : ℂ) * (S.zeta : ℂ) + I) * (Ep * Em) +
      (I * zm / (S.P.ρ : ℂ)) * Ep ^ 2 - (I * zp / (S.P.ρ : ℂ)) * Em ^ 2 := by rw [← hE0_eq]; rfl
  have hN2 : N2 = (-2 * (S.ν : ℂ) / zp) * ((S.ν : ℂ) * β₁ t - 2 * (x : ℂ) * (S.zeta : ℂ) - I) *
      (Ep * Em) + Ep ^ 2 - (zm / zp) * Em ^ 2 := by rw [← hE0_eq]; rfl
  rw [hN1, hN2, hD_eq]
  have hρ0 := S.rho_ne_zero; have hν0 := S.nu_ne_zero
  have hzm : zm ≠ 0 := S.zeta_sub_I_nu_ne_zero; have hzp : zp ≠ 0 := S.zeta_add_I_nu_ne_zero
  field_simp; simp only [zp, zm]; rw [rho_sq_eq]; ring_nf
  simp only [Complex.I_sq, I_pow_three, I_pow_four, I_pow_five]; ring

/-- Example 1, Case (B) solves Eq. (2) for $N = 1$ (`main.tex`, lines 598–608). -/
theorem solitonCaseB_satisfiesNLSWithSourceAt (S : SolitonParams) {β₁ : ℝ → ℂ} {B₁ : ℝ → ℝ}
    (hβ : Continuous β₁) (hB : Continuous B₁) (x t : ℝ) :
    SatisfiesNLSWithSourceAt 1 (solitonU S (solitonGB β₁ B₁))
      (fun _ ↦ solitonFB S β₁ B₁) (fun _ ↦ solitonGVecB S β₁ B₁) x t := by
  rw [satisfiesNLSWithSourceAt_iff, nlsLHS_solitonU S x t (hasDerivAt_solitonGB hβ hB t),
    nlsSourceTerm_def, Fin.sum_univ_one]
  have h2im : ((2 * (β₁ t).im * B₁ t : ℝ) : ℂ) = -I * (β₁ t - star (β₁ t)) * (B₁ t : ℂ) := by
    rw [Complex.star_def, Complex.sub_conj]; push_cast; ring_nf; simp only [Complex.I_sq]; ring
  have hszp : star ((S.zeta : ℂ) + I * (S.ν : ℂ)) = (S.zeta : ℂ) - I * (S.ν : ℂ) := by
    simp only [star_add, star_mul, star_I_eq, star_real_eq]; ring
  have hszm : star ((S.zeta : ℂ) - I * (S.ν : ℂ)) = (S.zeta : ℂ) + I * (S.ν : ℂ) := by
    simp only [star_sub, star_mul, star_I_eq, star_real_eq]; ring
  rw [h2im, solitonFB_def, solitonGVecB_entries]
  simp only [gBNum1, gBNum2, vecTwo_smul, vecTwo_zero, vecTwo_one, mul_one, star_mul, star_div₀,
    star_inv₀, star_neg, star_add, star_sub, star_pow, star_ofNat, hszp, hszm, star_I_eq,
    star_real_eq, star_exp_neg_phase_soliton]
  set zp : ℂ := (S.zeta : ℂ) + I * (S.ν : ℂ); set zm : ℂ := (S.zeta : ℂ) - I * (S.ν : ℂ)
  have hD0 := solitonDenom_ne_zero S (solitonGB β₁ B₁) x t
  have hρ0 := S.rho_ne_zero; have hν0 := S.nu_ne_zero
  have hzm : zm ≠ 0 := S.zeta_sub_I_nu_ne_zero; have hzp : zp ≠ 0 := S.zeta_add_I_nu_ne_zero
  field_simp; simp only [zp, zm]; rw [rho_sq_eq]; ring_nf; simp only [Complex.I_sq]; ring

/-- Complete verification of Source Condition (B) for Example 1, Case (B)
(`main.tex`, lines 598–608). -/
theorem solitonCaseB_satisfiesConditionB (S : SolitonParams) {β₁ : ℝ → ℂ} {B₁ : ℝ → ℝ}
    (hB : Continuous B₁) :
    SatisfiesConditionB 1 (solitonU S (solitonGB β₁ B₁)) (fun _ _ ↦ (S.zeta : ℂ))
      (fun _ ↦ solitonFB S β₁ B₁) (fun _ ↦ solitonGVecB S β₁ B₁) (fun _ ↦ B₁) :=
  (satisfiesConditionB_iff _ _ _ _ _ _).mpr ⟨fun _ ↦ hB, fun _ t _ ↦
    ⟨memLp_soliton_vec S (solitonGB β₁ B₁) _ _ t,
      fun x ↦ solitonFB_satisfiesSpectralVecAt S β₁ B₁ x t,
      fun x ↦ solitonGVecB_satisfiesAdjointSpectralVecAt S β₁ B₁ x t,
      fun x ↦ solitonCaseB_sigma3Pairing_eq S β₁ B₁ x t⟩⟩

/-! ### Direct scattering data and time evolution (`main.tex`, lines 582–590) -/

/-- Spectral uniformization variable $z(\xi) = \xi + p(\xi)$ taking $p = i\sqrt{\rho^2 - \xi^2}$
on $(-\rho, \rho)$ and $p = \mathrm{sgn}(\xi)\sqrt{\xi^2 - \rho^2}$ on $\Sigma$
(`main.tex`, lines 583 and 587). -/
def solitonSpectralZ (ρ : ℝ) (ξ : ℂ) : ℂ :=
  if ξ.im = 0 ∧ |ξ.re| < ρ then ξ + discreteP ρ ξ.re else ξ + (spectralP ρ ξ.re : ℂ)
theorem solitonSpectralZ_def (ρ : ℝ) (ξ : ℂ) :
    solitonSpectralZ ρ ξ =
      if ξ.im = 0 ∧ |ξ.re| < ρ then ξ + discreteP ρ ξ.re else ξ + (spectralP ρ ξ.re : ℂ) := by
  rfl

/-- Reflectionless one-soliton scattering coefficient
$a(\xi) = (\xi + p - \zeta - i\nu) / (\xi + p - \zeta + i\nu)$ (`main.tex`, lines 583 and 587). -/
def solitonA (S : SolitonParams) (ξ : ℂ) : ℂ :=
  (solitonSpectralZ S.P.ρ ξ - ((S.zeta : ℂ) + I * (S.ν : ℂ))) /
    (solitonSpectralZ S.P.ρ ξ - ((S.zeta : ℂ) - I * (S.ν : ℂ)))
theorem solitonA_def (S : SolitonParams) (ξ : ℂ) :
    solitonA S ξ = (solitonSpectralZ S.P.ρ ξ - ((S.zeta : ℂ) + I * (S.ν : ℂ))) /
      (solitonSpectralZ S.P.ρ ξ - ((S.zeta : ℂ) - I * (S.ν : ℂ))) := by rfl

/-- Exact scattering data $\{a(\xi, t), b(\xi, t), \xi_1(t), c_1(t)\}$ of Example 1
(`main.tex`, lines 582–590). -/
def solitonScatteringData (S : SolitonParams) (g : ℝ → ℝ) : ScatteringData 1 where
  a ξ _ := solitonA S ξ
  b _ _ := 0
  ξ _ _ := S.zeta
  c _ t := (I * ((S.zeta : ℂ) - I * (S.ν : ℂ)) / (S.P.ρ : ℂ)) * (S.c : ℂ) *
    Complex.exp (I * (S.P.αMinus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ) +
      4 * (S.zeta : ℂ) * (S.ν : ℂ) * (t : ℂ) - (g t : ℂ))

@[simp] theorem solitonScatteringData_a (S : SolitonParams) (g : ℝ → ℝ) (ξ : ℂ) (t : ℝ) :
    (solitonScatteringData S g).a ξ t = solitonA S ξ := by rfl

@[simp] theorem solitonScatteringData_b (S : SolitonParams) (g : ℝ → ℝ) (ξ : ℂ) (t : ℝ) :
    (solitonScatteringData S g).b ξ t = 0 := by rfl

@[simp] theorem solitonScatteringData_ξ (S : SolitonParams) (g : ℝ → ℝ) (n : Fin 1) (t : ℝ) :
    (solitonScatteringData S g).ξ n t = S.zeta := by rfl

@[simp] theorem solitonScatteringData_c (S : SolitonParams) (g : ℝ → ℝ) (n : Fin 1) (t : ℝ) :
    (solitonScatteringData S g).c n t =
      (I * ((S.zeta : ℂ) - I * (S.ν : ℂ)) / (S.P.ρ : ℂ)) * (S.c : ℂ) *
        Complex.exp (I * (S.P.αMinus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ) +
          4 * (S.zeta : ℂ) * (S.ν : ℂ) * (t : ℂ) - (g t : ℂ)) := by rfl

theorem solitonScatteringData_xi_mem (S : SolitonParams) (g : ℝ → ℝ) (t : ℝ) :
    (solitonScatteringData S g).ξ 0 t ∈ Set.Ioo (-S.P.ρ) S.P.ρ := by
  dsimp only [solitonScatteringData]; exact ⟨by linarith [S.zeta_pos, S.P.hρ], S.zeta_lt_rho⟩

theorem solitonScatteringData_a_zero (S : SolitonParams) (g : ℝ → ℝ) (t : ℝ) :
    (solitonScatteringData S g).a ((solitonScatteringData S g).ξ 0 t : ℂ) t = 0 := by
  change solitonA S (S.zeta : ℂ) = 0
  have hz : solitonSpectralZ S.P.ρ (S.zeta : ℂ) = (S.zeta : ℂ) + I * (S.ν : ℂ) := by
    rw [solitonSpectralZ_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨Complex.ofReal_im _, by
      simpa [abs_of_pos S.zeta_pos] using S.zeta_lt_rho⟩ h)]; simpa using S.discreteP_zeta
  rw [solitonA_def, hz, sub_self, zero_div]

theorem solitonScatteringData_a_norm (S : SolitonParams) (g : ℝ → ℝ) {ξ : ℝ}
    (hξ : ξ ∈ continuousSpectrum S.P.ρ) (t : ℝ) :
    ‖(solitonScatteringData S g).a (ξ : ℂ) t‖ = 1 := by
  change ‖solitonA S (ξ : ℂ)‖ = 1
  have habs : S.P.ρ ≤ |ξ| := by
    rcases mem_continuousSpectrum_iff.mp hξ with hle | hge
    · rw [abs_of_nonpos (by linarith [S.P.hρ])]; linarith
    · rw [abs_of_nonneg (by linarith [S.P.hρ])]; exact hge
  have hz : solitonSpectralZ S.P.ρ (ξ : ℂ) = ((ξ + spectralP S.P.ρ ξ : ℝ) : ℂ) := by
    rw [solitonSpectralZ_def, ite_eq_right_iff.mpr (fun h ↦ absurd h.2
      (not_lt.mpr (by simpa using habs)))]; simp
  set w : ℂ := ((ξ + spectralP S.P.ρ ξ : ℝ) : ℂ) - ((S.zeta : ℂ) + I * (S.ν : ℂ))
  have hw_star : star w = ((ξ + spectralP S.P.ρ ξ : ℝ) : ℂ) - ((S.zeta : ℂ) - I * (S.ν : ℂ)) := by
    simp only [w, star_sub, star_add, star_mul, star_real_eq, star_I_eq]; ring
  have hw_ne : w ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h; simp [w] at him; linarith [S.hν]
  rw [solitonA_def, hz, ← hw_star, norm_div, norm_star, div_self (norm_ne_zero_iff.mpr hw_ne)]

/-- Evolution formula for the discrete norming constant $c_1(t)$ matching Theorems 1 and 2
(`main.tex`, lines 584–590). -/
theorem solitonScatteringData_evolution (S : SolitonParams) (g : ℝ → ℝ) (t : ℝ) (hg0 : g 0 = 0) :
    (solitonScatteringData S g).c 0 t = (solitonScatteringData S g).c 0 0 *
      Complex.exp (-2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ) -
        4 * I * (S.zeta : ℂ) * discreteP S.P.ρ S.zeta * (t : ℂ) - (g t : ℂ)) := by
  dsimp only [solitonScatteringData]
  rw [S.discreteP_zeta, hg0, mul_assoc (_ * (S.c : ℂ)), ← Complex.exp_add]; congr 2
  push_cast; ring_nf; simp only [Complex.I_sq]; ring

/-- Case (A) norming-constant evolution (`main.tex`, line 589). -/
theorem solitonScatteringData_caseA_evolution (S : SolitonParams) (A₁ : ℝ → ℂ) (t : ℝ) :
    (solitonScatteringData S (solitonGA A₁)).c 0 t =
      (solitonScatteringData S (solitonGA A₁)).c 0 0 *
        Complex.exp (-2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ) -
          4 * I * (S.zeta : ℂ) * discreteP S.P.ρ S.zeta * (t : ℂ) -
          ∫ τ in (0 : ℝ)..t, (A₁ τ + star (A₁ τ))) := by
  rw [solitonScatteringData_evolution S (solitonGA A₁) t (by
    rw [solitonGA_def, intervalIntegral.integral_same])]
  congr 2; rw [solitonGA_def, ← intervalIntegral.integral_ofReal]; congr 1
  exact intervalIntegral.integral_congr fun τ _ ↦ by rw [Complex.star_def, Complex.add_conj]

/-- Case (B) norming-constant evolution (`main.tex`, line 608). -/
theorem solitonScatteringData_caseB_evolution (S : SolitonParams) (β₁ : ℝ → ℂ) (B₁ : ℝ → ℝ)
    (t : ℝ) :
    (solitonScatteringData S (solitonGB β₁ B₁)).c 0 t =
      (solitonScatteringData S (solitonGB β₁ B₁)).c 0 0 *
        Complex.exp (-2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ) -
          4 * I * (S.zeta : ℂ) * discreteP S.P.ρ S.zeta * (t : ℂ) +
          I * ∫ τ in (0 : ℝ)..t, (β₁ τ - star (β₁ τ)) * (B₁ τ : ℂ)) := by
  rw [solitonScatteringData_evolution S (solitonGB β₁ B₁) t (by
    rw [solitonGB_def, intervalIntegral.integral_same])]
  congr 2; rw [sub_eq_add_neg]; congr 1
  rw [solitonGB_def, ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_neg,
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun τ _ ↦ by
    rw [Complex.star_def, Complex.sub_conj]; push_cast; ring_nf; simp only [Complex.I_sq]; ring

/-! ### Counterexamples to the two literal typos in Example 1 (`main.tex`, lines 576 and 606) -/

/-- Literal initial-data formula from `main.tex`, line 576 (missing the factor $c$ in the second
numerator term). -/
def solitonU0Literal (S : SolitonParams) (x : ℝ) : ℂ :=
  (S.P.ρ : ℂ) *
    ((Complex.exp (I * (S.P.αPlus : ℂ)) * (Real.exp (S.ν * x) : ℂ) +
        Complex.exp (I * (S.P.αMinus : ℂ)) * (Real.exp (-S.ν * x) : ℂ)) /
      ((Real.exp (S.ν * x) : ℂ) + (S.c : ℂ) * (Real.exp (-S.ν * x) : ℂ)))

/-- As $x \to -\infty$, the literal `main.tex` line 576 formula converges to
$(\rho / c) e^{i\alpha_-}$ instead of $\rho e^{i\alpha_-}$. -/
theorem solitonU0Literal_tendsto_atBot (S : SolitonParams) :
    Tendsto (solitonU0Literal S) atBot
      (𝓝 (((S.P.ρ / S.c : ℝ) : ℂ) * Complex.exp (I * (S.P.αMinus : ℂ)))) := by
  have heq : solitonU0Literal S = fun x : ℝ ↦ (S.P.ρ : ℂ) *
      ((Complex.exp (I * (S.P.αPlus : ℂ)) * (Real.exp (2 * S.ν * x) : ℂ) +
        Complex.exp (I * (S.P.αMinus : ℂ))) / ((Real.exp (2 * S.ν * x) : ℂ) + (S.c : ℂ))) := by
    funext x; dsimp only [solitonU0Literal]
    have hsplit : (Real.exp (S.ν * x) : ℂ) =
        (Real.exp (2 * S.ν * x) : ℂ) * (Real.exp (-S.ν * x) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
    have hne : (Real.exp (-S.ν * x) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.exp_pos _))
    have hden1 : (Real.exp (2 * S.ν * x) : ℂ) + (S.c : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.mpr (by positivity [S.hc])
    rw [hsplit]; have hden2 : (Real.exp (2 * S.ν * x) : ℂ) * (Real.exp (-S.ν * x) : ℂ) +
        (S.c : ℂ) * (Real.exp (-S.ν * x) : ℂ) ≠ 0 := by rw [← add_mul]; exact mul_ne_zero hden1 hne
    congr 1; field_simp
  have hexp0 : Tendsto (fun x : ℝ ↦ (Real.exp (2 * S.ν * x) : ℂ)) atBot (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.continuousAt.tendsto).comp (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atBot (by positivity [S.hν] : 0 < 2 * S.ν) tendsto_id))
  have hc0 : (S.c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt S.hc)
  rw [heq]; convert (tendsto_const_nhds (x := (S.P.ρ : ℂ))).mul
    ((((tendsto_const_nhds (x := Complex.exp (I * (S.P.αPlus : ℂ)))).mul hexp0).add
      (tendsto_const_nhds (x := Complex.exp (I * (S.P.αMinus : ℂ))))).div
      (hexp0.add (tendsto_const_nhds (x := (S.c : ℂ)))) (by simpa using hc0)) using 2
  simp only [mul_zero, zero_add, Complex.ofReal_div]; ring

/-- Counterexample to the literal `main.tex` line 576 formula: for `c = 2` (with strictly positive
$\alpha_\pm \in (0, 2\pi)$ as in `main.tex:577`), the left limit $(\rho / c) e^{i\alpha_-}$
disagrees with `bgMinus 0`, `solitonU0Literal S 0` disagrees with `solitonU S 0 0 0`, and
`SatisfiesInitialDecay` fails. -/
theorem example1_literal_u0_limit_ne :
    ∃ S : SolitonParams,
      0 < S.P.αMinus ∧ 0 < S.P.αPlus ∧
      Tendsto (solitonU0Literal S) atBot
        (𝓝 (((S.P.ρ / S.c : ℝ) : ℂ) * Complex.exp (I * (S.P.αMinus : ℂ)))) ∧
      ((S.P.ρ / S.c : ℝ) : ℂ) * Complex.exp (I * (S.P.αMinus : ℂ)) ≠ S.P.bgMinus 0 ∧
      solitonU0Literal S 0 ≠ solitonU S (fun _ ↦ 0) 0 0 ∧
      ¬ SatisfiesInitialDecay S.P (solitonU0Literal S) := by
  let S : SolitonParams := { exampleSolitonParams with c := 2, hc := by norm_num }
  have hP_ρ : S.P.ρ = 1 := rfl; have hSc : S.c = 2 := rfl
  have hα_pos : 0 < S.P.αMinus ∧ 0 < S.P.αPlus := exampleSolitonParams_alpha_pos
  have hlim := solitonU0Literal_tendsto_atBot S
  have hexp_ne : Complex.exp (I * (S.P.αMinus : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hbg : S.P.bgMinus 0 = Complex.exp (I * (S.P.αMinus : ℂ)) := by
    rw [BoundaryParams.bgMinus_def, hP_ρ]; simp
  have hlv : ((S.P.ρ / S.c : ℝ) : ℂ) * Complex.exp (I * (S.P.αMinus : ℂ)) =
      (1 / 2 : ℂ) * Complex.exp (I * (S.P.αMinus : ℂ)) := by
    rw [hP_ρ, hSc]; norm_num
  refine ⟨S, hα_pos.1, hα_pos.2, hlim, ?_, ?_, ?_⟩
  · rw [hlv, hbg]; intro h
    have h12 : (1 / 2 : ℂ) = 1 := mul_right_cancel₀ hexp_ne (by rw [one_mul]; exact h)
    norm_num at h12
  · intro heq; rw [solitonU0Literal, solitonU_def, solitonDenom_def, hP_ρ, hSc] at heq
    simp only [mul_zero, zero_add, sub_zero, Real.exp_zero, Complex.ofReal_one, Complex.ofReal_zero,
      Complex.exp_zero, one_mul, mul_one, Complex.ofReal_add, Complex.ofReal_ofNat] at heq
    have h3 : (1 : ℂ) + 2 ≠ 0 := by norm_num
    have hmul := congrArg (· * ((1 : ℂ) + 2)) heq
    field_simp [h3] at hmul
    have h0 : Complex.exp (I * (S.P.αMinus : ℂ)) = 0 := by linear_combination -hmul
    exact hexp_ne h0
  · intro hdec
    have hint := (satisfiesInitialDecay_iff S.P (solitonU0Literal S)).mp hdec |>.1
    have hnorm : Tendsto (fun x : ℝ ↦ ‖solitonU0Literal S x - S.P.bgMinus 0‖)
        atBot (𝓝 (1 / 2 : ℝ)) := by
      convert (hlim.sub (tendsto_const_nhds (x := S.P.bgMinus 0))).norm using 2
      rw [hlv, hbg, show (1 / 2 : ℂ) * Complex.exp (I * (S.P.αMinus : ℂ)) -
        Complex.exp (I * (S.P.αMinus : ℂ)) =
        ((-1 / 2 : ℝ) : ℂ) * Complex.exp (I * (S.P.αMinus : ℂ)) by push_cast; ring,
        norm_mul, Complex.norm_real, Complex.norm_exp_I_mul_ofReal, mul_one]
      norm_num
    rcases eventually_atBot.mp (hnorm.eventually (Ioi_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2)))
      with ⟨M, hM⟩
    have hconst : IntegrableOn (fun _ : ℝ ↦ (1 / 4 : ℝ)) (Set.Iic (min M 0)) volume := by
      refine (hint.mono_set (Set.Iic_subset_Iic.mpr (min_le_right M 0))).mono'
        aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
      rw [Real.norm_of_nonneg (by norm_num)]
      nlinarith [le_of_lt (hM x (le_trans hx (min_le_left M 0))),
        le_trans hx (min_le_right M 0)]
    rw [integrableOn_const_iff] at hconst
    rcases hconst with h0 | hfin
    · simp at h0
    · rw [Real.volume_Iic] at hfin; exact lt_irrefl _ hfin

/-- Literal Case (B) adjoint vector $G_1$ from `main.tex`, lines 601–607, keeping the printed
$+e^{i\theta}$ in the third term's second entry on line 606. -/
def solitonGVecBLiteral (S : SolitonParams) (β₁ : ℝ → ℂ) (B₁ : ℝ → ℝ) (x t : ℝ) : Fin 2 → ℂ :=
  let g := solitonGB β₁ B₁; let D : ℂ := (solitonDenom S g x t : ℂ)
  let E0 : ℂ := (S.c : ℂ) * (Real.exp (4 * S.zeta * S.ν * t - g t) : ℂ)
  let Em : ℂ := (S.c : ℂ) * (Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t) : ℂ)
  let wm : ℂ := Complex.exp (I * (S.P.αMinus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))
  ((-2 * (S.ν : ℂ) / ((S.zeta : ℂ) + I * (S.ν : ℂ)) * (E0 / D)) •
      (((S.ν : ℂ) * β₁ t - 2 * (x : ℂ) * (S.zeta : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        I • pauli3) *ᵥ vecTwo (I * ((S.zeta : ℂ) - I * (S.ν : ℂ)) / (S.P.ρ : ℂ) * wm) 1) +
    (((Real.exp (S.ν * x) : ℂ) ^ 2 / D) • vecTwo (I * ((S.zeta : ℂ) - I * (S.ν : ℂ)) / (S.P.ρ : ℂ) *
      Complex.exp (I * (S.P.αPlus : ℂ) - 2 * I * (S.P.ρ : ℂ) ^ 2 * (t : ℂ))) 1) +
    ((Em ^ 2 / D) • vecTwo (-I * ((S.zeta : ℂ) - I * (S.ν : ℂ)) / (S.P.ρ : ℂ) * wm)
      (Complex.exp (I * (S.P.theta : ℂ))))

/-- Whenever $B_1(t) \ne 0$, the literal $+e^{i\theta}$ formula from `main.tex` line 606 violates
the Condition (B) symplectic pairing $G_1^T \sigma_3 F_1 = B_1(t)$ at every $(x, t)$. -/
theorem solitonGVecBLiteral_sigma3Pairing_ne (S : SolitonParams) (β₁ : ℝ → ℂ) (B₁ : ℝ → ℝ)
    (x t : ℝ) (hB : B₁ t ≠ 0) :
    sigma3Pairing (solitonGVecBLiteral S β₁ B₁ x t) (solitonFB S β₁ B₁ x t) ≠ (B₁ t : ℂ) := by
  set g := solitonGB β₁ B₁; set D : ℂ := (solitonDenom S g x t : ℂ)
  set Em : ℂ := (S.c : ℂ) * (Real.exp (-S.ν * x + 4 * S.zeta * S.ν * t - g t) : ℂ)
  have h0 : solitonGVecBLiteral S β₁ B₁ x t 0 = solitonGVecB S β₁ B₁ x t 0 := by
    simp only [solitonGVecBLiteral, solitonGVecB, Pi.add_apply, Pi.smul_apply, vecTwo_zero]
  have h1 : solitonGVecBLiteral S β₁ B₁ x t 1 =
      solitonGVecB S β₁ B₁ x t 1 + 2 * (Em ^ 2 / D) * Complex.exp (I * (S.P.theta : ℂ)) := by
    simp only [solitonGVecBLiteral, solitonGVecB, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      vecTwo_one, Em, D, g]; ring
  intro heq; have hpair := solitonCaseB_sigma3Pairing_eq S β₁ B₁ x t
  rw [sigma3Pairing_def] at heq hpair; rw [h0, h1] at heq
  have hzero : 2 * (Em ^ 2 / D) * Complex.exp (I * (S.P.theta : ℂ)) *
      solitonFB S β₁ B₁ x t 1 = 0 := by linear_combination hpair - heq
  rw [solitonFB_def, vecTwo_smul, vecTwo_one, mul_one, S.exp_I_theta] at hzero
  have hEm : Em ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt S.hc))
    (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.exp_pos _)))
  simp [hEm, D, (solitonDenom_pos S g x t).ne', (solitonDenom_pos S (solitonGB β₁ B₁) x t).ne', hB,
    S.rho_ne_zero, S.nu_ne_zero, S.zeta_sub_I_nu_ne_zero, S.zeta_add_I_nu_ne_zero,
    Complex.I_ne_zero] at hzero

/-- Concrete counterexample showing the literal `main.tex` line 606 formula fails Condition (B)
on `exampleSolitonParams` with $\beta_1 \equiv 0$, $B_1 \equiv 1$. -/
theorem example1_literal_G1B_not_solution :
    ¬ SatisfiesConditionB 1
      (solitonU exampleSolitonParams (solitonGB (fun _ ↦ 0) (fun _ ↦ 1)))
      (fun _ _ ↦ (exampleSolitonParams.zeta : ℂ))
      (fun _ ↦ solitonFB exampleSolitonParams (fun _ ↦ 0) (fun _ ↦ 1))
      (fun _ ↦ solitonGVecBLiteral exampleSolitonParams (fun _ ↦ 0) (fun _ ↦ 1))
      (fun _ ↦ fun _ ↦ 1) := fun h ↦
  solitonGVecBLiteral_sigma3Pairing_ne exampleSolitonParams (fun _ ↦ 0) (fun _ ↦ 1) 0 0 one_ne_zero
    (((satisfiesConditionB_iff _ _ _ _ _ _).mp h).2 0 0 le_rfl |>.2.2.2 0)

end
end

end Papers.arxiv_2301_04588
