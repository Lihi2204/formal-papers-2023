module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher J. Lustri, Samuel C. Crew, S.
   Jonathan Chapman, "Exponential Asymptotics using Numerical Rational Approximation in Linear
   Differential Equations", arXiv:2312.07773, https://arxiv.org/abs/2312.07773, DOI:
   https://doi.org/10.1017/S1446181124000038. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Papers.arxiv_2312_07773.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Exact Exponential Asymptotics and Stokes Switching

Formalization of Section 2 (`S.expasymp`) of Lustri, Crew, and Chapman (`arXiv:2312.07773`),
establishing the closed-form asymptotic series coefficients, divergence and optimal truncation at
$N_{\mathrm{opt}} = \lceil |z - \mathrm{i}| / (2\epsilon) \rceil$, the exact truncated remainder
ODE, variation-of-parameters and polar Stokes-multiplier equations, the Stirling factorial ratio
limit, the inner-layer Gaussian Stokes jump integral, and the left-boundary-condition argument
determining the exponentially small oscillatory contribution.

## Main results

* `Papers.arxiv_2312_07773.exactSeriesTerm_eq_formula`,
  `Papers.arxiv_2312_07773.exactSeriesTerm_real_eq_two_re`: closed-form factorial-power
  formula for $u_n(z)$ away from the branch cuts and real-axis conjugate-pair representation
  $u_n(x) = 2\mathrm{Re}(u_n^{\mathrm{sing}}(x))$.
* `Papers.arxiv_2312_07773.norm_exactSingTerm_succ_div`,
  `Papers.arxiv_2312_07773.tendsto_norm_exactSingTerm_mul_pow_atTop`,
  `Papers.arxiv_2312_07773.optimalTruncation_zero_one_tenth`,
  `Papers.arxiv_2312_07773.optimalTruncation_zero_one_tenth_isMin`: consecutive term ratio,
  factorial divergence of the formal series for every $\epsilon > 0$, and optimal truncation
  minimality at $N_{\mathrm{opt}} = 5$ for $x = 0$, $\epsilon = 1/10$.
* `Papers.arxiv_2312_07773.exact_remainder_ode`: exact linear ODE satisfied by the $N$-term
  truncation remainder $R_N(z) = u(z) - \sum_{n=0}^{N-1} \epsilon^{2n} u_n(z)$.
* `Papers.arxiv_2312_07773.variation_of_parameters_stokes`,
  `Papers.arxiv_2312_07773.polar_chain_rule`, `Papers.arxiv_2312_07773.polar_stokes_ode`,
  `Papers.arxiv_2312_07773.stokes_curve_iff`,
  `Papers.arxiv_2312_07773.tendsto_factorial_ratio_stirling`,
  `Papers.arxiv_2312_07773.tendsto_optimal_polar_stokes_ratio`: variation-of-parameters Stokes
  multiplier transformation, polar angular ODE along $\mathrm{i}(z - \mathrm{i}) =
  r\mathrm{e}^{\mathrm{i}\theta}$, Stokes curve characterization $\theta = 0$, and Stirling
  factorial ratio limit.
* `Papers.arxiv_2312_07773.tendsto_inner_singulant`,
  `Papers.arxiv_2312_07773.gaussian_stokes_jump_integral`,
  `Papers.arxiv_2312_07773.stokes_jump_two_re_eq_oscillation`,
  `Papers.arxiv_2312_07773.left_stokes_constant_eq_zero`,
  `Papers.arxiv_2312_07773.exactExpContribution_piecewise`: inner-layer rescaling limit,
  Gaussian Stokes-layer integral, conjugate-pair sum
  $-2\sqrt{\pi/\epsilon}\,\mathrm{e}^{-1/\epsilon}\cos(x/\epsilon + \pi/4)$,
  and vanishing of the left-of-Stokes constant under the decay boundary condition.

## Source correspondence

`main.tex` (`arXiv:2312.07773`, Section 2, lines 176–377):
* Equations `\eqref{eq.LO}`–`\eqref{eq.seriesterms}` (`main.tex:186-195`):
  `exactSeriesTerm_eq_formula`, `exactSeriesTerm_real_eq_formula`,
  `exactSeriesTerm_real_eq_two_re`.
* Figure `Fig_seriesterms` and `\eqref{e.Nopt}` (`main.tex:196-265`):
  `norm_exactSingTerm_mul_pow`, `norm_exactSingTerm_succ_div`,
  `tendsto_norm_exactSingTerm_mul_pow_atTop`, `optimalTruncation_zero_one_tenth`,
  `optimalTruncation_zero_one_tenth_isMin`.
* Equations `\eqref{eq.tseries}`, `\eqref{eq.RN1}` (`main.tex:254-274`): `exact_remainder_ode`.
* Equations `\eqref{eq.RNS}`, `\eqref{eq.RN1b}`, `\eqref{eq.dSdt}` (`main.tex:281-303`):
  `variation_of_parameters_stokes`, `polar_chain_rule`, `polar_stokes_ode`,
  `stokes_exponent_re_nonpos`, `stokes_curve_iff`, `tendsto_factorial_ratio_stirling`,
  `tendsto_optimal_polar_stokes_ratio`.
* Equations `\eqref{eq.jump}`–`\eqref{e.uexp}` (`main.tex:355-375`): `tendsto_inner_singulant`,
  `gaussian_stokes_jump_integral`, `stokes_jump_two_re_eq_oscillation`,
  `left_stokes_constant_eq_zero`, `left_stokes_constant_eq_zero_of_satisfiesLeftBC`,
  `exactExpContribution_piecewise`.
-/

public section

open Complex Filter Topology MeasureTheory

namespace Papers.arxiv_2312_07773

/-! ### 1. Closed-form asymptotic series terms -/

private lemma hasDerivAt_cpow_sub_const {c s w : ℂ} (hw : w - c ∈ Complex.slitPlane) :
    HasDerivAt (fun u : ℂ ↦ (u - c) ^ s) (s * (w - c) ^ (s - 1)) w := by
  simpa using (((hasDerivAt_id w).sub_const c).cpow_const hw)

private lemma deriv_deriv_cpow_sub_const {c s w : ℂ} (hw : w - c ∈ Complex.slitPlane) :
    deriv (deriv (fun u : ℂ ↦ (u - c) ^ s)) w = s * (s - 1) * (w - c) ^ (s - 2) := by
  have hopen : IsOpen {u : ℂ | u - c ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage (continuous_id.sub continuous_const)
  have hev : deriv (fun u : ℂ ↦ (u - c) ^ s) =ᶠ[𝓝 w] fun u : ℂ ↦ s * (u - c) ^ (s - 1) := by
    filter_upwards [hopen.mem_nhds hw] with u hu
    exact (hasDerivAt_cpow_sub_const hu).deriv
  rw [hev.deriv_eq, ((hasDerivAt_cpow_sub_const hw).const_mul s).deriv]
  ring_nf

private lemma factorial_step_nat (n : ℕ) :
    Nat.factorial (4 * n) * (4 * n + 1) * (4 * n + 3) * (4 * Nat.factorial (2 * (n + 1))) =
      Nat.factorial (4 * (n + 1)) * Nat.factorial (2 * n) := by
  have h4 : Nat.factorial (4 * (n + 1)) =
      (4 * n + 4) * (4 * n + 3) * (4 * n + 2) * (4 * n + 1) * Nat.factorial (4 * n) := by
    rw [show 4 * (n + 1) = (4 * n + 3) + 1 by omega, Nat.factorial_succ,
      show 4 * n + 3 = (4 * n + 2) + 1 by omega, Nat.factorial_succ,
      show 4 * n + 2 = (4 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    ring
  have h2 : Nat.factorial (2 * (n + 1)) = (2 * n + 2) * (2 * n + 1) * Nat.factorial (2 * n) := by
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    ring
  rw [h4, h2]; ring

private lemma factorial_coeff_step_real (n : ℕ) :
    ((Nat.factorial (4 * n) : ℝ) / ((2 : ℝ) ^ (4 * n) * (Nat.factorial (2 * n) : ℝ))) *
        ((4 * (n : ℝ) + 1) * (4 * (n : ℝ) + 3) / 4) =
      (Nat.factorial (4 * (n + 1)) : ℝ) /
        ((2 : ℝ) ^ (4 * (n + 1)) * (Nat.factorial (2 * (n + 1)) : ℝ)) := by
  have hnat : ((Nat.factorial (4 * n) * (4 * n + 1) * (4 * n + 3) *
      (4 * Nat.factorial (2 * (n + 1))) : ℕ) : ℝ) =
      ((Nat.factorial (4 * (n + 1)) * Nat.factorial (2 * n) : ℕ) : ℝ) := by
    exact_mod_cast factorial_step_nat n
  push_cast at hnat
  have hpow : (2 : ℝ) ^ (4 * (n + 1)) = (2 : ℝ) ^ (4 * n) * 16 := by
    rw [show 4 * (n + 1) = 4 * n + 4 by omega, pow_add]; norm_num
  have hne1 : (2 : ℝ) ^ (4 * n) ≠ 0 := by positivity
  have hne2 : (Nat.factorial (2 * n) : ℝ) ≠ 0 := by positivity
  have hne3 : (Nat.factorial (2 * (n + 1)) : ℝ) ≠ 0 := by positivity
  rw [hpow]; field_simp; linarith

private lemma factorial_coeff_step_complex (n : ℕ) :
    -(((Nat.factorial (4 * n) : ℂ) * (-1 : ℂ) ^ n /
          ((2 : ℂ) ^ (4 * n) * (Nat.factorial (2 * n) : ℂ))) *
        ((-(2 * (n : ℂ) + 1 / 2)) * (-(2 * (n : ℂ) + 1 / 2) - 1))) =
      (Nat.factorial (4 * (n + 1)) : ℂ) * (-1 : ℂ) ^ (n + 1) /
        ((2 : ℂ) ^ (4 * (n + 1)) * (Nat.factorial (2 * (n + 1)) : ℂ)) := by
  have hr := congrArg (fun x : ℝ ↦ (x : ℂ)) (factorial_coeff_step_real n)
  push_cast at hr
  have hsign : -((-1 : ℂ) ^ n) = (-1 : ℂ) ^ (n + 1) := by rw [pow_succ']; ring
  calc
    -(((Nat.factorial (4 * n) : ℂ) * (-1 : ℂ) ^ n /
          ((2 : ℂ) ^ (4 * n) * (Nat.factorial (2 * n) : ℂ))) *
        ((-(2 * (n : ℂ) + 1 / 2)) * (-(2 * (n : ℂ) + 1 / 2) - 1)))
      = -((-1 : ℂ) ^ n) * (((Nat.factorial (4 * n) : ℂ) /
          ((2 : ℂ) ^ (4 * n) * (Nat.factorial (2 * n) : ℂ))) *
          ((4 * (n : ℂ) + 1) * (4 * (n : ℂ) + 3) / 4)) := by ring
    _ = (Nat.factorial (4 * (n + 1)) : ℂ) * (-1 : ℂ) ^ (n + 1) /
          ((2 : ℂ) ^ (4 * (n + 1)) * (Nat.factorial (2 * (n + 1)) : ℂ)) := by
          rw [hsign, hr]; ring

private lemma hasDerivAt_exactSeriesFormula (n : ℕ) {w : ℂ}
    (hw₁ : w - I ∈ Complex.slitPlane) (hw₂ : w + I ∈ Complex.slitPlane) :
    HasDerivAt (exactSeriesFormula n)
      (((Nat.factorial (4 * n) : ℂ) * (-1 : ℂ) ^ n /
          ((2 : ℂ) ^ (4 * n) * (Nat.factorial (2 * n) : ℂ))) *
        ((-(2 * (n : ℂ) + 1 / 2)) * (w - I) ^ (-(2 * (n : ℂ) + 1 / 2) - 1) +
         (-(2 * (n : ℂ) + 1 / 2)) * (w + I) ^ (-(2 * (n : ℂ) + 1 / 2) - 1))) w := by
  have hw₂' : w - (-I) ∈ Complex.slitPlane := by simpa [sub_neg_eq_add] using hw₂
  have h1 := hasDerivAt_cpow_sub_const (s := -(2 * (n : ℂ) + 1 / 2)) hw₁
  have h2 : HasDerivAt (fun u : ℂ ↦ (u + I) ^ (-(2 * (n : ℂ) + 1 / 2)))
      ((-(2 * (n : ℂ) + 1 / 2)) * (w + I) ^ (-(2 * (n : ℂ) + 1 / 2) - 1)) w := by
    simpa [sub_neg_eq_add] using
      hasDerivAt_cpow_sub_const (c := -I) (s := -(2 * (n : ℂ) + 1 / 2)) hw₂'
  rw [show exactSeriesFormula n = fun u : ℂ ↦
      ((Nat.factorial (4 * n) : ℂ) * (-1 : ℂ) ^ n /
        ((2 : ℂ) ^ (4 * n) * (Nat.factorial (2 * n) : ℂ))) *
        ((u - I) ^ (-(2 * (n : ℂ) + 1 / 2)) + (u + I) ^ (-(2 * (n : ℂ) + 1 / 2))) from
      funext (exactSeriesFormula_def n)]
  exact (h1.add h2).const_mul _

private lemma deriv_deriv_exactSeriesFormula (n : ℕ) {z : ℂ}
    (hz₁ : z - I ∈ Complex.slitPlane) (hz₂ : z + I ∈ Complex.slitPlane) :
    -deriv (deriv (exactSeriesFormula n)) z = exactSeriesFormula (n + 1) z := by
  set c : ℂ := (Nat.factorial (4 * n) : ℂ) * (-1 : ℂ) ^ n /
    ((2 : ℂ) ^ (4 * n) * (Nat.factorial (2 * n) : ℂ))
  set s : ℂ := -(2 * (n : ℂ) + 1 / 2)
  have hopen : IsOpen {w : ℂ | w - I ∈ Complex.slitPlane ∧ w + I ∈ Complex.slitPlane} :=
    (Complex.isOpen_slitPlane.preimage (continuous_id.sub continuous_const)).inter
      (Complex.isOpen_slitPlane.preimage (continuous_id.add continuous_const))
  have hz₂' : z - (-I) ∈ Complex.slitPlane := by simpa [sub_neg_eq_add] using hz₂
  have hev1 : deriv (exactSeriesFormula n) =ᶠ[𝓝 z]
      fun w : ℂ ↦ c * (s * (w - I) ^ (s - 1) + s * (w - (-I)) ^ (s - 1)) := by
    filter_upwards [hopen.mem_nhds ⟨hz₁, hz₂⟩] with w hw
    simpa [c, s, sub_neg_eq_add] using (hasDerivAt_exactSeriesFormula n hw.1 hw.2).deriv
  have hd1 := (hasDerivAt_cpow_sub_const (s := s - 1) hz₁).const_mul s
  have hd2 : HasDerivAt (fun w : ℂ ↦ s * (w - (-I)) ^ (s - 1))
      (s * ((s - 1) * (z + I) ^ (s - 1 - 1))) z := by
    simpa [sub_neg_eq_add] using
      (hasDerivAt_cpow_sub_const (c := -I) (s := s - 1) hz₂').const_mul s
  have hderiv2 : deriv (fun w : ℂ ↦ c * (s * (w - I) ^ (s - 1) + s * (w - (-I)) ^ (s - 1))) z =
      c * (s * ((s - 1) * (z - I) ^ (s - 1 - 1)) + s * ((s - 1) * (z + I) ^ (s - 1 - 1))) :=
    ((hd1.add hd2).const_mul c).deriv
  rw [hev1.deriv_eq, hderiv2, exactSeriesFormula_def,
    show s - 1 - 1 = -(2 * ((n + 1 : ℕ) : ℂ) + 1 / 2) by
      simp only [s, Nat.cast_add, Nat.cast_one]; ring,
    ← factorial_coeff_step_complex n]
  dsimp only [c, s]; ring

/-- Closed-form representation `\eqref{eq.seriesterms}` (`main.tex:194`) for the recursive
asymptotic series coefficients $u_n(z)$ away from the branch cuts
$z \pm \mathrm{i} \in \mathrm{slitPlane}$. -/
theorem exactSeriesTerm_eq_formula (n : ℕ) {z : ℂ}
    (hz₁ : z - I ∈ Complex.slitPlane) (hz₂ : z + I ∈ Complex.slitPlane) :
    exactSeriesTerm n z = exactSeriesFormula n z := by
  induction n generalizing z with
  | zero =>
    rw [exactSeriesTerm_zero, linearForcing_def, exactSeriesFormula_def]
    simp only [Nat.mul_zero, Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one, Nat.cast_zero]
    ring_nf
  | succ n ih =>
    have hopen : IsOpen {w : ℂ | w - I ∈ Complex.slitPlane ∧ w + I ∈ Complex.slitPlane} :=
      (Complex.isOpen_slitPlane.preimage (continuous_id.sub continuous_const)).inter
        (Complex.isOpen_slitPlane.preimage (continuous_id.add continuous_const))
    have hev : exactSeriesTerm n =ᶠ[𝓝 z] exactSeriesFormula n := by
      filter_upwards [hopen.mem_nhds ⟨hz₁, hz₂⟩] with w hw
      exact ih hw.1 hw.2
    rw [exactSeriesTerm_succ, hev.deriv.deriv_eq, deriv_deriv_exactSeriesFormula n hz₁ hz₂]

/-- Specialization of `exactSeriesTerm_eq_formula` to real arguments $x \in \mathbb{R}$. -/
theorem exactSeriesTerm_real_eq_formula (n : ℕ) (x : ℝ) :
    exactSeriesTerm n x = exactSeriesFormula n x :=
  exactSeriesTerm_eq_formula n
    (Complex.mem_slitPlane_iff.mpr (Or.inr (by simp)))
    (Complex.mem_slitPlane_iff.mpr (Or.inr (by simp)))

/-- Conjugate-pair identity `\eqref{eq.seriesterms}` (`main.tex:194`) along the real axis:
$u_n(x) = 2\mathrm{Re}(u_n^{\mathrm{sing}}(x))$. -/
theorem exactSeriesTerm_real_eq_two_re (n : ℕ) (x : ℝ) :
    exactSeriesTerm n x = ↑(2 * (exactSingTerm n x).re) := by
  rw [exactSeriesTerm_real_eq_formula, exactSeriesFormula_def, exactSingTerm_def]
  set r : ℝ := (Nat.factorial (4 * n) : ℝ) * (-1 : ℝ) ^ n /
    ((2 : ℝ) ^ (4 * n) * (Nat.factorial (2 * n) : ℝ))
  set s : ℝ := -(2 * (n : ℝ) + 1 / 2)
  have hr : (r : ℂ) = (Nat.factorial (4 * n) : ℂ) * (-1 : ℂ) ^ n /
      ((2 : ℂ) ^ (4 * n) * (Nat.factorial (2 * n) : ℂ)) := by dsimp [r]; push_cast; rfl
  have hs : (s : ℂ) = -(2 * (n : ℂ) + 1 / 2) := by dsimp [s]; push_cast; rfl
  rw [← hr, ← hs]
  have harg : ((x : ℂ) - I).arg ≠ Real.pi := fun hpi ↦ by
    have him := (Complex.arg_eq_pi_iff.mp hpi).2; simp at him
  have hconj_pow : ((x : ℂ) + I) ^ (s : ℂ) = starRingEnd ℂ (((x : ℂ) - I) ^ (s : ℂ)) := by
    have hc := Complex.cpow_conj ((x : ℂ) - I) (s : ℂ) harg
    rw [Complex.conj_ofReal,
      show starRingEnd ℂ ((x : ℂ) - I) = (x : ℂ) + I by simp [sub_eq_add_neg]] at hc
    simpa using congrArg (starRingEnd ℂ) hc.symm
  rw [hconj_pow, Complex.add_conj, Complex.ofReal_mul, Complex.re_ofReal_mul]
  push_cast; ring

/-! ### 2. Consecutive term ratio, series divergence, and optimal truncation -/

private lemma norm_cpow_ofReal_of_ne_zero {w : ℂ} (hw : w ≠ 0) (s : ℝ) :
    ‖w ^ (s : ℂ)‖ = ‖w‖ ^ s := by
  rw [Complex.cpow_def_of_ne_zero hw, Complex.norm_exp, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hw), mul_comm]

/-- Exact norm of the weighted singular series term $\epsilon^{2n} u_n^{\mathrm{sing}}(z)$
away from the branch point $z = \mathrm{i}$. -/
theorem norm_exactSingTerm_mul_pow (n : ℕ) {z : ℂ} (hz : z ≠ I) (ε : ℝ) :
    ‖(ε : ℂ) ^ (2 * n) * exactSingTerm n z‖ =
      |ε| ^ (2 * n) *
        ((Nat.factorial (4 * n) : ℝ) / ((2 : ℝ) ^ (4 * n) * (Nat.factorial (2 * n) : ℝ))) *
          ‖z - I‖ ^ (-(2 * (n : ℝ) + 1 / 2)) := by
  have hexp : (-(2 * (n : ℂ) + 1 / 2)) = ((-(2 * (n : ℝ) + 1 / 2) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [exactSingTerm_def, hexp, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    norm_mul, norm_div, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast,
    Complex.norm_natCast, norm_neg, norm_one, one_pow, mul_one,
    Complex.norm_ofNat, norm_cpow_ofReal_of_ne_zero (sub_ne_zero.mpr hz)]
  simp [mul_assoc]

/-- Consecutive term magnitude ratio for the singular series `\eqref{eq.seriesterms}`
(`main.tex:194, 259`):
$\frac{|\epsilon^{2(n+1)} u_{n+1}^{\mathrm{sing}}(z)|}{|\epsilon^{2n} u_n^{\mathrm{sing}}(z)|} =
\frac{(4n+1)(4n+3)\epsilon^2}{4|z-\mathrm{i}|^2}$. -/
theorem norm_exactSingTerm_succ_div (n : ℕ) {z : ℂ} (hz : z ≠ I) {ε : ℝ} (hε : ε ≠ 0) :
    ‖(ε : ℂ) ^ (2 * (n + 1)) * exactSingTerm (n + 1) z‖ /
        ‖(ε : ℂ) ^ (2 * n) * exactSingTerm n z‖ =
      ((4 * (n : ℝ) + 1) * (4 * (n : ℝ) + 3) * ε ^ 2) / (4 * ‖z - I‖ ^ 2) := by
  rw [norm_exactSingTerm_mul_pow (n + 1) hz ε, norm_exactSingTerm_mul_pow n hz ε]
  have hz_pos : 0 < ‖z - I‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have hpow_eps : |ε| ^ (2 * (n + 1)) = |ε| ^ (2 * n) * ε ^ 2 := by
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add, sq_abs]
  have hpow_z : ‖z - I‖ ^ (-(2 * ((n + 1 : ℕ) : ℝ) + 1 / 2)) =
      ‖z - I‖ ^ (-(2 * (n : ℝ) + 1 / 2)) * (‖z - I‖ ^ 2)⁻¹ := by
    rw [show -(2 * ((n + 1 : ℕ) : ℝ) + 1 / 2) = -(2 * (n : ℝ) + 1 / 2) + (-(2 : ℝ)) by
        push_cast; ring,
      Real.rpow_add hz_pos, Real.rpow_neg hz_pos.le 2, Real.rpow_two]
  rw [hpow_eps, hpow_z, ← factorial_coeff_step_real n]
  have h1 : |ε| ^ (2 * n) ≠ 0 := pow_ne_zero _ (abs_pos.mpr hε).ne'
  have h2 : (Nat.factorial (4 * n) : ℝ) / ((2 : ℝ) ^ (4 * n) * (Nat.factorial (2 * n) : ℝ)) ≠ 0 :=
    by positivity
  have h3 : ‖z - I‖ ^ (-(2 * (n : ℝ) + 1 / 2)) ≠ 0 := (Real.rpow_pos_of_pos hz_pos _).ne'
  have h4 : ‖z - I‖ ^ 2 ≠ 0 := pow_ne_zero _ hz_pos.ne'
  field_simp

/-- Divergence of the formal asymptotic series `\eqref{eq.series}` (`main.tex:196`) for every
fixed $\epsilon > 0$ and $z \neq \mathrm{i}$:
$|\epsilon^{2n} u_n^{\mathrm{sing}}(z)| \to \infty$ as $n \to \infty$. -/
theorem tendsto_norm_exactSingTerm_mul_pow_atTop {z : ℂ} (hz : z ≠ I) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ ‖(ε : ℂ) ^ (2 * n) * exactSingTerm n z‖) atTop atTop := by
  set a : ℕ → ℝ := fun n ↦ ‖(ε : ℂ) ^ (2 * n) * exactSingTerm n z‖
  have hz_pos : 0 < ‖z - I‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ by
    dsimp [a]; rw [norm_exactSingTerm_mul_pow n hz ε]
    exact mul_pos (mul_pos (pow_pos (abs_pos.mpr hε.ne') _)
      (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
        (mul_pos (pow_pos (by norm_num) _) (Nat.cast_pos.mpr (Nat.factorial_pos _)))))
      (Real.rpow_pos_of_pos hz_pos _)
  have hratio_lim : Tendsto
      (fun n : ℕ ↦ ((4 * (n : ℝ) + 1) * (4 * (n : ℝ) + 3) * ε ^ 2) / (4 * ‖z - I‖ ^ 2))
      atTop atTop := by
    have h1 : Tendsto (fun n : ℕ ↦ 4 * (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
    have hlin : Tendsto
        (fun n : ℕ ↦ (ε ^ 2 / (4 * ‖z - I‖ ^ 2)) * (4 * (n : ℝ) + 1)) atTop atTop :=
      tendsto_const_nhds.pos_mul_atTop
        (div_pos (sq_pos_of_pos hε) (mul_pos (by norm_num) (pow_pos hz_pos 2))) h1
    refine tendsto_atTop_mono (fun n : ℕ ↦ ?_) hlin
    have hge1 : (1 : ℝ) ≤ 4 * (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hnonneg : 0 ≤ (4 * (n : ℝ) + 1) * ε ^ 2 / (4 * ‖z - I‖ ^ 2) := by positivity
    calc
      (ε ^ 2 / (4 * ‖z - I‖ ^ 2)) * (4 * (n : ℝ) + 1)
        = ((4 * (n : ℝ) + 1) * ε ^ 2 / (4 * ‖z - I‖ ^ 2)) * 1 := by ring
      _ ≤ ((4 * (n : ℝ) + 1) * ε ^ 2 / (4 * ‖z - I‖ ^ 2)) * (4 * (n : ℝ) + 3) :=
            mul_le_mul_of_nonneg_left hge1 hnonneg
      _ = ((4 * (n : ℝ) + 1) * (4 * (n : ℝ) + 3) * ε ^ 2) / (4 * ‖z - I‖ ^ 2) := by ring
  obtain ⟨N₀, hN₀⟩ := (tendsto_atTop.mp hratio_lim 2).exists_forall_of_atTop
  have hgeom : ∀ k : ℕ, (2 : ℝ) ^ k * a N₀ ≤ a (N₀ + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_ratio := hN₀ (N₀ + k) (Nat.le_add_right N₀ k)
      rw [← norm_exactSingTerm_succ_div (N₀ + k) hz hε.ne'] at hk_ratio
      have hk_step : 2 * a (N₀ + k) ≤ a (N₀ + (k + 1)) := by
        rw [show N₀ + (k + 1) = (N₀ + k) + 1 by omega]
        exact (le_div_iff₀ (ha_pos (N₀ + k))).mp hk_ratio
      calc
        (2 : ℝ) ^ (k + 1) * a N₀ = 2 * ((2 : ℝ) ^ k * a N₀) := by ring
        _ ≤ 2 * a (N₀ + k) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ ≤ a (N₀ + (k + 1)) := hk_step
  rw [tendsto_atTop]
  intro B
  have htwo : Tendsto (fun k : ℕ ↦ a N₀ * (2 : ℝ) ^ k) atTop atTop :=
    tendsto_const_nhds.pos_mul_atTop (ha_pos N₀)
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  obtain ⟨K, hK⟩ := (tendsto_atTop.mp htwo B).exists_forall_of_atTop
  refine Filter.eventually_atTop.mpr ⟨N₀ + K, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_assoc]
  have hK' : B ≤ (2 : ℝ) ^ (K + k) * a N₀ := by
    simpa [mul_comm] using hK (K + k) (Nat.le_add_right K k)
  exact hK'.trans (hgeom (K + k))

/-- At $x = 0$ and $\epsilon = 1/10$, the optimal truncation index `\eqref{e.Nopt}`
(`main.tex:263-265`) is $N_{\mathrm{opt}} = 5$ (`Fig_seriesterms`). -/
theorem optimalTruncation_zero_one_tenth :
    optimalTruncation 0 (1 / 10 : ℝ) = 5 := by
  rw [optimalTruncation_def, show ‖(0 : ℂ) - I‖ = 1 by simp]
  norm_num

/-- At $x = 0$ and $\epsilon = 1/10$, $n = 5$ globally minimizes the singular term magnitude
$|\epsilon^{2n} u_n^{\mathrm{sing}}(0)|$ over all $n \in \mathbb{N}$ (`Fig_seriesterms`,
`main.tex:196, 237, 265`). -/
theorem optimalTruncation_zero_one_tenth_isMin (n : ℕ) :
    ‖((1 / 10 : ℝ) : ℂ) ^ (2 * 5) * exactSingTerm 5 0‖ ≤
      ‖((1 / 10 : ℝ) : ℂ) ^ (2 * n) * exactSingTerm n 0‖ := by
  set a : ℕ → ℝ := fun k ↦ ‖((1 / 10 : ℝ) : ℂ) ^ (2 * k) * exactSingTerm k 0‖
  have hz : (0 : ℂ) ≠ I := fun h ↦ by have := congrArg Complex.im h; simp at this
  have hnorm : ‖(0 : ℂ) - I‖ = 1 := by simp
  have ha_pos : ∀ k : ℕ, 0 < a k := fun k ↦ by
    dsimp [a]; rw [norm_exactSingTerm_mul_pow k hz (1 / 10 : ℝ), hnorm, Real.one_rpow, mul_one]
    exact mul_pos (pow_pos (by norm_num) _)
      (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
        (mul_pos (pow_pos (by norm_num) _) (Nat.cast_pos.mpr (Nat.factorial_pos _))))
  have hratio : ∀ k : ℕ, a (k + 1) / a k = ((4 * (k : ℝ) + 1) * (4 * (k : ℝ) + 3)) / 400 :=
    fun k ↦ by dsimp [a]; rw [norm_exactSingTerm_succ_div k hz (by norm_num), hnorm]; ring
  have hdown : ∀ k : ℕ, k ≤ 4 → a (k + 1) ≤ a k := fun k hk ↦ by
    rw [← div_le_one (ha_pos k), hratio k]; have : (k : ℝ) ≤ 4 := Nat.cast_le.mpr hk; nlinarith
  have hup : ∀ k : ℕ, 5 ≤ k → a k ≤ a (k + 1) := fun k hk ↦ by
    rw [← one_le_div (ha_pos k), hratio k]
    have : (5 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    nlinarith
  rcases le_or_gt n 5 with hn | hn
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn
    induction d generalizing n with
    | zero =>
      obtain rfl : n = 5 := by omega
      exact le_rfl
    | succ d ih => exact (ih (n + 1) (by omega) (by omega)).trans (hdown n (by omega))
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hn)
    clear hn
    induction d with
    | zero => simp
    | succ d ih => exact ih.trans (hup (5 + d) (by omega))

/-! ### 3. Exact truncated remainder ODE -/

private lemma differentiableAt_exactSeriesTerm (n : ℕ) {z : ℂ}
    (hz₁ : z - I ∈ Complex.slitPlane) (hz₂ : z + I ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (exactSeriesTerm n) z ∧
      DifferentiableAt ℂ (deriv (exactSeriesTerm n)) z := by
  set c : ℂ := (Nat.factorial (4 * n) : ℂ) * (-1 : ℂ) ^ n /
    ((2 : ℂ) ^ (4 * n) * (Nat.factorial (2 * n) : ℂ))
  set s : ℂ := -(2 * (n : ℂ) + 1 / 2)
  have hopen : IsOpen {w : ℂ | w - I ∈ Complex.slitPlane ∧ w + I ∈ Complex.slitPlane} :=
    (Complex.isOpen_slitPlane.preimage (continuous_id.sub continuous_const)).inter
      (Complex.isOpen_slitPlane.preimage (continuous_id.add continuous_const))
  have hz₂' : z - (-I) ∈ Complex.slitPlane := by simpa [sub_neg_eq_add] using hz₂
  have hev_term : exactSeriesTerm n =ᶠ[𝓝 z] exactSeriesFormula n := by
    filter_upwards [hopen.mem_nhds ⟨hz₁, hz₂⟩] with w hw
    exact exactSeriesTerm_eq_formula n hw.1 hw.2
  have hev_deriv : deriv (exactSeriesTerm n) =ᶠ[𝓝 z]
      fun w : ℂ ↦ c * (s * (w - I) ^ (s - 1) + s * (w - (-I)) ^ (s - 1)) := by
    filter_upwards [hopen.mem_nhds ⟨hz₁, hz₂⟩] with w hw
    have hev_w : exactSeriesTerm n =ᶠ[𝓝 w] exactSeriesFormula n := by
      filter_upwards [hopen.mem_nhds hw] with u hu
      exact exactSeriesTerm_eq_formula n hu.1 hu.2
    rw [hev_w.deriv_eq]
    simpa [c, s, sub_neg_eq_add] using (hasDerivAt_exactSeriesFormula n hw.1 hw.2).deriv
  refine ⟨(hasDerivAt_exactSeriesFormula n hz₁ hz₂).differentiableAt.congr_of_eventuallyEq hev_term,
    ?_⟩
  exact ((((hasDerivAt_cpow_sub_const hz₁).const_mul s).differentiableAt.add
    ((hasDerivAt_cpow_sub_const hz₂').const_mul s).differentiableAt).const_mul c
    ).congr_of_eventuallyEq hev_deriv

private lemma exactPartialSum_differentiableAt (N : ℕ) (ε : ℝ) {z : ℂ}
    (hz₁ : z - I ∈ Complex.slitPlane) (hz₂ : z + I ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (exactPartialSum N ε) z := by
  induction N with
  | zero =>
    rw [show exactPartialSum 0 ε = fun _ ↦ (0 : ℂ) from funext (exactPartialSum_zero ε)]
    exact differentiableAt_const 0
  | succ N ih =>
    rw [show exactPartialSum (N + 1) ε =
      fun w ↦ exactPartialSum N ε w + (ε : ℂ) ^ (2 * N) * exactSeriesTerm N w from
      funext (exactPartialSum_succ N ε)]
    exact ih.add ((differentiableAt_exactSeriesTerm N hz₁ hz₂).1.const_mul _)

private lemma exactPartialSum_ode_identity (N : ℕ) (ε : ℝ) {z : ℂ}
    (hz₁ : z - I ∈ Complex.slitPlane) (hz₂ : z + I ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (deriv (exactPartialSum N ε)) z ∧
      (ε : ℂ) ^ 2 * deriv (deriv (exactPartialSum N ε)) z + exactPartialSum N ε z =
        linearForcing z - (ε : ℂ) ^ (2 * N) * exactSeriesTerm N z := by
  have hopen : IsOpen {w : ℂ | w - I ∈ Complex.slitPlane ∧ w + I ∈ Complex.slitPlane} :=
    (Complex.isOpen_slitPlane.preimage (continuous_id.sub continuous_const)).inter
      (Complex.isOpen_slitPlane.preimage (continuous_id.add continuous_const))
  induction N with
  | zero =>
    rw [show exactPartialSum 0 ε = fun _ ↦ (0 : ℂ) from funext (exactPartialSum_zero ε),
      deriv_const' (0 : ℂ)]
    exact ⟨differentiableAt_const 0, by simp [exactSeriesTerm_zero]⟩
  | succ N ih =>
    obtain ⟨ih_d2, ih_eq⟩ := ih
    obtain ⟨_, ht_d2⟩ := differentiableAt_exactSeriesTerm N hz₁ hz₂
    have hev_d : deriv (exactPartialSum (N + 1) ε) =ᶠ[𝓝 z]
        fun w ↦ deriv (exactPartialSum N ε) w +
          (ε : ℂ) ^ (2 * N) * deriv (exactSeriesTerm N) w := by
      filter_upwards [hopen.mem_nhds ⟨hz₁, hz₂⟩] with w hw
      rw [show exactPartialSum (N + 1) ε =
        fun u ↦ exactPartialSum N ε u + (ε : ℂ) ^ (2 * N) * exactSeriesTerm N u from
        funext (exactPartialSum_succ N ε)]
      have hdS := exactPartialSum_differentiableAt N ε hw.1 hw.2
      have hdN := (differentiableAt_exactSeriesTerm N hw.1 hw.2).1
      exact (hdS.hasDerivAt.add (hdN.hasDerivAt.const_mul ((ε : ℂ) ^ (2 * N)))).deriv
    refine ⟨(ih_d2.add (ht_d2.const_mul _)).congr_of_eventuallyEq hev_d, ?_⟩
    have hderiv2 : deriv (fun w ↦ deriv (exactPartialSum N ε) w +
        (ε : ℂ) ^ (2 * N) * deriv (exactSeriesTerm N) w) z =
        deriv (deriv (exactPartialSum N ε)) z +
          (ε : ℂ) ^ (2 * N) * deriv (deriv (exactSeriesTerm N)) z :=
      (ih_d2.hasDerivAt.add (ht_d2.hasDerivAt.const_mul ((ε : ℂ) ^ (2 * N)))).deriv
    rw [hev_d.deriv_eq, hderiv2, exactPartialSum_succ N ε z]
    have hrec : exactSeriesTerm (N + 1) z = -deriv (deriv (exactSeriesTerm N)) z :=
      exactSeriesTerm_succ N z
    have hpow : (ε : ℂ) ^ (2 * (N + 1)) = (ε : ℂ) ^ 2 * (ε : ℂ) ^ (2 * N) := by
      rw [show 2 * (N + 1) = 2 + 2 * N by omega, pow_add]
    calc
      (ε : ℂ) ^ 2 * (deriv (deriv (exactPartialSum N ε)) z +
          (ε : ℂ) ^ (2 * N) * deriv (deriv (exactSeriesTerm N)) z) +
          (exactPartialSum N ε z + (ε : ℂ) ^ (2 * N) * exactSeriesTerm N z)
        = ((ε : ℂ) ^ 2 * deriv (deriv (exactPartialSum N ε)) z + exactPartialSum N ε z) +
            (ε : ℂ) ^ (2 * N) * exactSeriesTerm N z -
            (ε : ℂ) ^ 2 * (ε : ℂ) ^ (2 * N) * (-deriv (deriv (exactSeriesTerm N)) z) := by ring
      _ = linearForcing z - (ε : ℂ) ^ (2 * (N + 1)) * exactSeriesTerm (N + 1) z := by
            rw [ih_eq, ← hpow, ← hrec]; ring

/-- Exact truncated remainder ODE `\eqref{eq.RN1}` (`main.tex:254-274`): if $u$ satisfies
`\eqref{eq.ode}` at $z$ with $z \pm \mathrm{i} \in \mathrm{slitPlane}$, then for every
$N \in \mathbb{N}$ the remainder $R_N(z) = u(z) - \sum_{n=0}^{N-1} \epsilon^{2n} u_n(z)$
satisfies $\epsilon^2 R_N''(z) + R_N(z) = \epsilon^{2N} u_N(z)$. -/
theorem exact_remainder_ode {ε : ℝ} {u : ℂ → ℂ} {z : ℂ}
    (hz₁ : z - I ∈ Complex.slitPlane) (hz₂ : z + I ∈ Complex.slitPlane)
    (hu : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ u w) (hu₂ : DifferentiableAt ℂ (deriv u) z)
    (hode : IsLinearODE ε u z) {N : ℕ} :
    let R : ℂ → ℂ := fun w ↦ u w - exactPartialSum N ε w
    (ε : ℂ) ^ 2 * deriv (deriv R) z + R z = (ε : ℂ) ^ (2 * N) * exactSeriesTerm N z := by
  intro R
  obtain ⟨hs_d2, hs_eq⟩ := exactPartialSum_ode_identity N ε hz₁ hz₂
  have hopen : IsOpen {w : ℂ | w - I ∈ Complex.slitPlane ∧ w + I ∈ Complex.slitPlane} :=
    (Complex.isOpen_slitPlane.preimage (continuous_id.sub continuous_const)).inter
      (Complex.isOpen_slitPlane.preimage (continuous_id.add continuous_const))
  have hev_dR : deriv R =ᶠ[𝓝 z] fun w ↦ deriv u w - deriv (exactPartialSum N ε) w := by
    filter_upwards [hu, hopen.mem_nhds ⟨hz₁, hz₂⟩] with w huw hw
    exact (huw.hasDerivAt.sub (exactPartialSum_differentiableAt N ε hw.1 hw.2).hasDerivAt).deriv
  have hderiv2 : deriv (fun w ↦ deriv u w - deriv (exactPartialSum N ε) w) z =
      deriv (deriv u) z - deriv (deriv (exactPartialSum N ε)) z :=
    (hu₂.hasDerivAt.sub hs_d2.hasDerivAt).deriv
  rw [hev_dR.deriv_eq, hderiv2]
  have hode_eq : (ε : ℂ) ^ 2 * deriv (deriv u) z + u z = linearForcing z :=
    (isLinearODE_iff ε u z).mp hode
  calc
    (ε : ℂ) ^ 2 * (deriv (deriv u) z - deriv (deriv (exactPartialSum N ε)) z) +
        (u z - exactPartialSum N ε z)
      = ((ε : ℂ) ^ 2 * deriv (deriv u) z + u z) -
          ((ε : ℂ) ^ 2 * deriv (deriv (exactPartialSum N ε)) z + exactPartialSum N ε z) := by ring
    _ = (ε : ℂ) ^ (2 * N) * exactSeriesTerm N z := by rw [hode_eq, hs_eq]; ring

/-! ### 4. Stokes multiplier transformation, polar ODE, and Stirling limit -/

private lemma hasDerivAt_stokes_exp (ε : ℝ) (w : ℂ) :
    HasDerivAt (fun u : ℂ ↦ Complex.exp (-I * (u - I) / (ε : ℂ)))
      ((-I / (ε : ℂ)) * Complex.exp (-I * (w - I) / (ε : ℂ))) w := by
  have h1 : HasDerivAt (fun u : ℂ ↦ -I * (u - I)) (-I) w := by
    simpa using ((hasDerivAt_id w).sub_const I).const_mul (-I)
  simpa [Function.comp_def, mul_comm] using (Complex.hasDerivAt_exp _).comp w (h1.div_const (ε : ℂ))

/-- Exact variation-of-parameters identity `\eqref{eq.RNS}`–`\eqref{eq.RN1b}` (`main.tex:281-287`):
setting $R_{\mathrm{sing}}(z) = \mathcal{S}(z)\,\mathrm{e}^{-\mathrm{i}(z-\mathrm{i})/\epsilon}$
gives
$\epsilon^2 R_{\mathrm{sing}}''(z) + R_{\mathrm{sing}}(z) =
(\epsilon^2 \mathcal{S}''(z) - 2\mathrm{i}\epsilon \mathcal{S}'(z))\,
\mathrm{e}^{-\mathrm{i}(z-\mathrm{i})/\epsilon}$. -/
theorem variation_of_parameters_stokes {ε : ℝ} (hε : ε ≠ 0) {S : ℂ → ℂ} {z : ℂ}
    (hS : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ S w) (hS₂ : DifferentiableAt ℂ (deriv S) z) :
    let R_sing : ℂ → ℂ := fun w ↦ S w * Complex.exp (-I * (w - I) / (ε : ℂ))
    (ε : ℂ) ^ 2 * deriv (deriv R_sing) z + R_sing z =
      ((ε : ℂ) ^ 2 * deriv (deriv S) z - 2 * I * (ε : ℂ) * deriv S z) *
        Complex.exp (-I * (z - I) / (ε : ℂ)) := by
  intro R_sing
  set E : ℂ → ℂ := fun w ↦ Complex.exp (-I * (w - I) / (ε : ℂ))
  have hev_dR : deriv R_sing =ᶠ[𝓝 z] fun w ↦ (deriv S w + S w * (-I / (ε : ℂ))) * E w := by
    filter_upwards [hS] with w hw
    have hdw : deriv R_sing w = deriv S w * E w + S w * ((-I / (ε : ℂ)) * E w) :=
      (hw.hasDerivAt.mul (hasDerivAt_stokes_exp ε w)).deriv
    rw [hdw]; ring
  rw [hev_dR.deriv_eq]
  have hlin_d : HasDerivAt (fun w ↦ deriv S w + S w * (-I / (ε : ℂ)))
      (deriv (deriv S) z + deriv S z * (-I / (ε : ℂ))) z :=
    hS₂.hasDerivAt.add (hS.self_of_nhds.hasDerivAt.mul_const (-I / (ε : ℂ)))
  have hdz : deriv (fun w ↦ (deriv S w + S w * (-I / (ε : ℂ))) * E w) z =
      (deriv (deriv S) z + deriv S z * (-I / (ε : ℂ))) * E z +
        (deriv S z + S z * (-I / (ε : ℂ))) * ((-I / (ε : ℂ)) * E z) :=
    (hlin_d.mul (hasDerivAt_stokes_exp ε z)).deriv
  rw [hdz]
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  dsimp [R_sing, E]
  field_simp
  linear_combination S z * Complex.I_sq

private lemma hasDerivAt_polar_path (r θ : ℝ) :
    HasDerivAt (fun φ : ℝ ↦ I - I * (r : ℂ) * Complex.exp (I * (φ : ℂ)))
      ((r : ℂ) * Complex.exp (I * (θ : ℂ))) θ := by
  have h1 : HasDerivAt (fun φ : ℝ ↦ I * (φ : ℂ)) I θ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul I
  have h2 : HasDerivAt (fun φ : ℝ ↦ Complex.exp (I * (φ : ℂ)))
      (Complex.exp (I * (θ : ℂ)) * I) θ := by
    simpa [Function.comp_def] using (Complex.hasDerivAt_exp _).comp θ h1
  have h3 : HasDerivAt (fun φ : ℝ ↦ I - I * (r : ℂ) * Complex.exp (I * (φ : ℂ)))
      (-(I * (r : ℂ) * (Complex.exp (I * (θ : ℂ)) * I))) θ := by
    simpa [mul_assoc] using (h2.const_mul (I * (r : ℂ))).const_sub I
  convert h3 using 1
  calc
    (r : ℂ) * Complex.exp (I * (θ : ℂ))
      = -(I ^ 2) * (r : ℂ) * Complex.exp (I * (θ : ℂ)) := by rw [Complex.I_sq]; ring
    _ = -(I * (r : ℂ) * (Complex.exp (I * (θ : ℂ)) * I)) := by ring

/-- Angular chain-rule identity `\eqref{eq.dSdt}` (`main.tex:291-295`) along the polar
parametrization $z(\theta) = \mathrm{i} - \mathrm{i} r \mathrm{e}^{\mathrm{i}\theta}$ satisfying
$\mathrm{i}(z(\theta) - \mathrm{i}) = r \mathrm{e}^{\mathrm{i}\theta}$. -/
theorem polar_chain_rule (r θ : ℝ) {S : ℂ → ℂ}
    (hS : DifferentiableAt ℂ S (I - I * (r : ℂ) * Complex.exp (I * (θ : ℂ)))) :
    deriv (fun φ : ℝ ↦ S (I - I * (r : ℂ) * Complex.exp (I * (φ : ℂ)))) θ =
      deriv S (I - I * (r : ℂ) * Complex.exp (I * (θ : ℂ))) *
        ((r : ℂ) * Complex.exp (I * (θ : ℂ))) :=
  (hS.hasDerivAt.comp θ (hasDerivAt_polar_path r θ)).deriv

/-- Polar angular ODE `\eqref{eq.dSdt}` (`main.tex:295`) for the Stokes multiplier $\mathcal{S}$
when $-2\mathrm{i}\epsilon \mathcal{S}'(z)\mathrm{e}^{-\mathrm{i}(z-\mathrm{i})/\epsilon} =
\epsilon^{2N} u_N^{\mathrm{sing}}(z)$. -/
theorem polar_stokes_ode {r θ ε : ℝ} (hε : ε ≠ 0) {N : ℕ} (hN : 1 ≤ N)
    {S : ℂ → ℂ}
    (hS : DifferentiableAt ℂ S (I - I * (r : ℂ) * Complex.exp (I * (θ : ℂ))))
    (hode :
      let z := I - I * (r : ℂ) * Complex.exp (I * (θ : ℂ));
      -2 * I * (ε : ℂ) * deriv S z * Complex.exp (-I * (z - I) / (ε : ℂ)) =
        (ε : ℂ) ^ (2 * N) * exactSingTerm N z) :
    let z := I - I * (r : ℂ) * Complex.exp (I * (θ : ℂ))
    deriv (fun φ : ℝ ↦ S (I - I * (r : ℂ) * Complex.exp (I * (φ : ℂ)))) θ =
      (I * (r : ℂ) * Complex.exp (I * (θ : ℂ)) * (ε : ℂ) ^ (2 * N - 1) / 2) *
        exactSingTerm N z * Complex.exp ((r : ℂ) * Complex.exp (I * (θ : ℂ)) / (ε : ℂ)) := by
  intro z
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  have hexp_arg : -I * (z - I) / (ε : ℂ) = -((r : ℂ) * Complex.exp (I * (θ : ℂ)) / (ε : ℂ)) := by
    dsimp [z]
    rw [show -I * (I - I * (r : ℂ) * Complex.exp (I * (θ : ℂ)) - I) =
        -((r : ℂ) * Complex.exp (I * (θ : ℂ))) by
        calc -I * (I - I * (r : ℂ) * Complex.exp (I * (θ : ℂ)) - I)
            = I ^ 2 * (r : ℂ) * Complex.exp (I * (θ : ℂ)) := by ring
          _ = -((r : ℂ) * Complex.exp (I * (θ : ℂ))) := by rw [Complex.I_sq]; ring,
      neg_div]
  have hode' : -2 * I * (ε : ℂ) * deriv S z *
      Complex.exp (-((r : ℂ) * Complex.exp (I * (θ : ℂ)) / (ε : ℂ))) =
      (ε : ℂ) ^ (2 * N) * exactSingTerm N z := by
    dsimp only [z] at hode ⊢
    rw [hexp_arg] at hode
    exact hode
  have hpow : (ε : ℂ) ^ (2 * N) = (ε : ℂ) * (ε : ℂ) ^ (2 * N - 1) := by
    conv_lhs => rw [show 2 * N = 1 + (2 * N - 1) by omega, pow_add, pow_one]
  have hinv : Complex.exp ((r : ℂ) * Complex.exp (I * (θ : ℂ)) / (ε : ℂ)) *
      Complex.exp (-((r : ℂ) * Complex.exp (I * (θ : ℂ)) / (ε : ℂ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [polar_chain_rule r θ hS]
  have hmul_ode := congrArg
    (fun w ↦ w * (I * (r : ℂ) * Complex.exp (I * (θ : ℂ)) / (2 * (ε : ℂ)) *
      Complex.exp ((r : ℂ) * Complex.exp (I * (θ : ℂ)) / (ε : ℂ)))) hode'
  have hlhs : (-2 * I * (ε : ℂ) * deriv S z *
      Complex.exp (-((r : ℂ) * Complex.exp (I * (θ : ℂ)) / (ε : ℂ)))) *
      (I * (r : ℂ) * Complex.exp (I * (θ : ℂ)) / (2 * (ε : ℂ)) *
        Complex.exp ((r : ℂ) * Complex.exp (I * (θ : ℂ)) / (ε : ℂ))) =
      deriv S z * ((r : ℂ) * Complex.exp (I * (θ : ℂ))) := by
    calc
      (-2 * I * (ε : ℂ) * deriv S z *
          Complex.exp (-((r : ℂ) * Complex.exp (I * (θ : ℂ)) / (ε : ℂ)))) *
          (I * (r : ℂ) * Complex.exp (I * (θ : ℂ)) / (2 * (ε : ℂ)) *
            Complex.exp ((r : ℂ) * Complex.exp (I * (θ : ℂ)) / (ε : ℂ)))
        = (-I ^ 2) * (deriv S z * ((r : ℂ) * Complex.exp (I * (θ : ℂ)))) *
            (Complex.exp ((r : ℂ) * Complex.exp (I * (θ : ℂ)) / (ε : ℂ)) *
              Complex.exp (-((r : ℂ) * Complex.exp (I * (θ : ℂ)) / (ε : ℂ)))) *
            ((2 * (ε : ℂ)) / (2 * (ε : ℂ))) := by ring
      _ = deriv S z * ((r : ℂ) * Complex.exp (I * (θ : ℂ))) := by
            rw [Complex.I_sq, hinv, div_self (mul_ne_zero (by norm_num) hεc)]; ring
  rw [hlhs] at hmul_ode; rw [hmul_ode, hpow]; field_simp

/-- Along the circle $z(\theta) = \mathrm{i} - \mathrm{i} r \mathrm{e}^{\mathrm{i}\theta}$
($r > 0$), the singulant exponent $r(\mathrm{e}^{\mathrm{i}\theta} - 1 - \mathrm{i}\theta)$ has
real part $r(\cos\theta - 1) \le 0$. -/
theorem stokes_exponent_re_nonpos {r θ : ℝ} (hr : 0 < r) :
    ((r : ℂ) * (Complex.exp (I * (θ : ℂ)) - 1 - I * (θ : ℂ))).re = r * (Real.cos θ - 1) ∧
      r * (Real.cos θ - 1) ≤ 0 := by
  have hre : ((r : ℂ) * (Complex.exp (I * (θ : ℂ)) - 1 - I * (θ : ℂ))).re =
      r * (Real.cos θ - 1) := by
    rw [Complex.re_ofReal_mul, Complex.sub_re, Complex.sub_re, Complex.one_re,
      mul_comm (I : ℂ), Complex.exp_ofReal_mul_I_re]
    simp
  exact ⟨hre, mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.mpr (Real.cos_le_one θ))⟩

/-- Stokes curve characterization (`main.tex:301-303`): for $r > 0$ and
$\theta \in (-\pi, \pi]$, the singulant real part vanishes if and only if $\theta = 0$, which
holds if and only if $z(\theta) = \mathrm{i} - \mathrm{i} r \mathrm{e}^{\mathrm{i}\theta}$
lies on the vertical ray $\mathrm{Re}(z) = 0$, $\mathrm{Im}(z) < 1$ extending
downwards from $z = \mathrm{i}$. -/
theorem stokes_curve_iff {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    (((r : ℂ) * (Complex.exp (I * (θ : ℂ)) - 1 - I * (θ : ℂ))).re = 0 ↔ θ = 0) ∧
      (θ = 0 ↔
        let z := I - I * (r : ℂ) * Complex.exp (I * (θ : ℂ))
        z.re = 0 ∧ z.im < 1) := by
  have hsin_iff : Real.sin θ = 0 ↔ θ = 0 ∨ θ = Real.pi := by
    rw [Real.sin_eq_zero_iff]
    constructor
    · rintro ⟨k, rfl⟩
      have hgt : ((-1 : ℤ) : ℝ) < (k : ℝ) := by push_cast; nlinarith [hθ.1, Real.pi_pos]
      have hle : (k : ℝ) ≤ ((1 : ℤ) : ℝ) := by push_cast; nlinarith [hθ.2, Real.pi_pos]
      have hk01 : k = 0 ∨ k = 1 := by
        have := Int.cast_lt.mp hgt; have := Int.cast_le.mp hle; omega
      rcases hk01 with rfl | rfl
      · left; simp
      · right; simp
    · rintro (rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
  have h1 : ((r : ℂ) * (Complex.exp (I * (θ : ℂ)) - 1 - I * (θ : ℂ))).re = 0 ↔ θ = 0 := by
    rw [(stokes_exponent_re_nonpos hr).1, mul_eq_zero, or_iff_right hr.ne', sub_eq_zero]
    constructor
    · intro hcos
      have hsin2 : Real.sin θ ^ 2 = 0 := by nlinarith [Real.sin_sq_add_cos_sq θ, hcos]
      rcases hsin_iff.mp (sq_eq_zero_iff.mp hsin2) with rfl | hpi
      · rfl
      · subst hpi; rw [Real.cos_pi] at hcos; norm_num at hcos
    · rintro rfl; exact Real.cos_zero
  have hexp : Complex.exp (I * (θ : ℂ)) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I := by
    rw [mul_comm, Complex.exp_ofReal_mul_I]
  have hz_re : (I - I * (r : ℂ) * Complex.exp (I * (θ : ℂ))).re = r * Real.sin θ := by
    rw [hexp]; simp only [sub_re, I_re, mul_re, ofReal_re, ofReal_im, add_re, I_im, mul_im, add_im]
    ring
  have hz_im : (I - I * (r : ℂ) * Complex.exp (I * (θ : ℂ))).im = 1 - r * Real.cos θ := by
    rw [hexp]; simp only [sub_im, I_im, mul_im, mul_re, ofReal_re, ofReal_im, add_im, add_re, I_re]
    ring
  have h2 : θ = 0 ↔
      let z := I - I * (r : ℂ) * Complex.exp (I * (θ : ℂ))
      z.re = 0 ∧ z.im < 1 := by
    dsimp only
    rw [hz_re, hz_im, mul_eq_zero, or_iff_right hr.ne']
    constructor
    · rintro rfl; simp [hr]
    · rintro ⟨hsin, him⟩
      rcases hsin_iff.mp hsin with rfl | hpi
      · rfl
      · subst hpi; rw [Real.cos_pi] at him; linarith
  exact ⟨h1, h2⟩

/-- Stirling factorial ratio limit (`main.tex:299`):
$\frac{(4N)! / (2^{4N}(2N)!)}{(2N/\mathrm{e})^{2N}} \to \sqrt{2}$ as $N \to \infty$. -/
theorem tendsto_factorial_ratio_stirling :
    Tendsto
      (fun N : ℕ ↦
        ((Nat.factorial (4 * N) : ℝ) / ((2 : ℝ) ^ (4 * N) * (Nat.factorial (2 * N) : ℝ))) /
          ((2 * (N : ℝ) / Real.exp 1) ^ (2 * N)))
      atTop (𝓝 (Real.sqrt 2)) := by
  have h4 : Tendsto (fun N : ℕ ↦ Stirling.stirlingSeq (4 * N)) atTop (𝓝 (Real.sqrt Real.pi)) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi.comp
      (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)
  have h2 : Tendsto (fun N : ℕ ↦ Stirling.stirlingSeq (2 * N)) atTop (𝓝 (Real.sqrt Real.pi)) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi.comp
      (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hlim : Tendsto
      (fun N : ℕ ↦ Real.sqrt 2 * (Stirling.stirlingSeq (4 * N) / Stirling.stirlingSeq (2 * N)))
      atTop (𝓝 (Real.sqrt 2)) := by
    have hdiv := h4.div h2 hpi
    rw [div_self hpi] at hdiv
    simpa using hdiv.const_mul (Real.sqrt 2)
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  dsimp [Stirling.stirlingSeq]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [show ((4 * N : ℕ) : ℝ) = 4 * (N : ℝ) by push_cast; ring,
    show ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) by push_cast; ring,
    show Real.sqrt (2 * (4 * (N : ℝ))) = Real.sqrt 2 * Real.sqrt (2 * (2 * (N : ℝ))) by
      rw [show 2 * (4 * (N : ℝ)) = 2 * (2 * (2 * (N : ℝ))) by ring, Real.sqrt_mul (by norm_num)],
    show (4 * (N : ℝ) / Real.exp 1) ^ (4 * N) =
        (2 : ℝ) ^ (4 * N) * ((2 * (N : ℝ) / Real.exp 1) ^ (2 * N)) ^ 2 by
      rw [show 4 * (N : ℝ) / Real.exp 1 = 2 * (2 * (N : ℝ) / Real.exp 1) by ring,
        mul_pow, show 4 * N = 2 * N * 2 by omega]
      congr 1; rw [pow_mul]]
  have hne1 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hne2 : Real.sqrt (2 * (2 * (N : ℝ))) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hne3 : (2 : ℝ) ^ (4 * N) ≠ 0 := by positivity
  have hne4 : (2 * (N : ℝ) / Real.exp 1) ^ (2 * N) ≠ 0 := by positivity
  have hne5 : (Nat.factorial (2 * N) : ℝ) ≠ 0 := by positivity
  field_simp

private lemma tendsto_optimalTruncation_nhdsGT {z : ℂ} (hz : z ≠ I) :
    Tendsto (fun ε : ℝ ↦ optimalTruncation z ε) (𝓝[>] 0) atTop := by
  have hz_pos : 0 < ‖z - I‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have h2_0 : Tendsto (fun ε : ℝ ↦ 2 * ε) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id.const_mul (2 : ℝ) : Tendsto (fun ε : ℝ ↦ 2 * ε) (𝓝 0) (𝓝 (2 * 0)))
  have h2 : Tendsto (fun ε : ℝ ↦ 2 * ε) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨h2_0.mono_left nhdsWithin_le_nhds,
       eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ mul_pos (by norm_num) hε⟩
  have hdiv : Tendsto (fun ε : ℝ ↦ ‖z - I‖ / (2 * ε)) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using
      tendsto_const_nhds.pos_mul_atTop hz_pos (tendsto_inv_nhdsGT_zero.comp h2)
  exact tendsto_nat_ceil_atTop.comp hdiv

private lemma tendsto_optimalRemainder_offset {r : ℝ} (hr : 0 < r) (z : ℂ) (hz : ‖z - I‖ = r) :
    Tendsto
      (fun ε : ℝ ↦
        (r / (2 * (optimalTruncation z ε : ℝ) * ε)) ^ (2 * optimalTruncation z ε) *
          Real.exp (2 * optimalRemainder z ε))
      (𝓝[>] 0) (𝓝 1) := by
  have hlog_lim : Tendsto
      (fun ε : ℝ ↦
        (2 * (optimalTruncation z ε : ℝ)) *
          Real.log (r / (2 * (optimalTruncation z ε : ℝ) * ε)) +
          2 * optimalRemainder z ε)
      (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hpos : 0 < min (r / 2) (δ * r / 8) := lt_min (by positivity) (by positivity)
    have hioo : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Set.Ioo 0 (min (r / 2) (δ * r / 8)) :=
      Ioo_mem_nhdsGT hpos
    filter_upwards [self_mem_nhdsWithin, hioo] with ε (hε : 0 < ε) hε_lt
    have hε_r : ε < r / 2 := lt_of_lt_of_le hε_lt.2 (min_le_left _ _)
    have hε_δ : ε < δ * r / 8 := lt_of_lt_of_le hε_lt.2 (min_le_right _ _)
    obtain ⟨hω0, hω1⟩ := optimalRemainder_mem_Ico z hε
    have hN_eq : (optimalTruncation z ε : ℝ) = r / (2 * ε) + optimalRemainder z ε := by
      rw [optimalTruncation_eq_add_remainder, hz]
    have hN_pos : 0 < (optimalTruncation z ε : ℝ) := by
      have : 0 < r / (2 * ε) := by positivity
      linarith
    set x : ℝ := 2 * optimalRemainder z ε * ε / r
    have hx_nonneg : 0 ≤ x := by dsimp [x]; positivity
    have hx_lt : x < 1 := by dsimp [x]; rw [div_lt_one hr]; nlinarith
    have hinv_eq : r / (2 * (optimalTruncation z ε : ℝ) * ε) = (1 + x)⁻¹ := by
      rw [← inv_div]; congr 1; rw [hN_eq]; dsimp [x]; field_simp
    rw [hinv_eq, Real.log_inv]
    have hlog_le : Real.log (1 + x) ≤ x := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)]
    have hlog_ge : x - x ^ 2 ≤ Real.log (1 + x) := by
      have h1x : 0 < 1 + x := by linarith
      have hsub := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x)
      rw [Real.log_inv] at hsub
      have hdiff : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
      have hquad : x - x ^ 2 ≤ x / (1 + x) := by rw [le_div_iff₀ h1x]; nlinarith [sq_nonneg x]
      linarith
    have h2N : 2 * (optimalTruncation z ε : ℝ) = r / ε + 2 * optimalRemainder z ε := by
      rw [hN_eq]; field_simp
    have hω_sq : (optimalRemainder z ε) ^ 2 ≤ 1 := by nlinarith
    have hω_cube : (optimalRemainder z ε) ^ 3 ≤ 1 := by nlinarith
    have hprod_upper : (2 * (optimalTruncation z ε : ℝ)) * Real.log (1 + x) ≤
        2 * optimalRemainder z ε + 8 * ε / r := by
      have h1 : (2 * (optimalTruncation z ε : ℝ)) * Real.log (1 + x) ≤
          (r / ε + 2 * optimalRemainder z ε) * x := by
        rw [← h2N]; exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
      have h2 : (r / ε + 2 * optimalRemainder z ε) * x =
          2 * optimalRemainder z ε + 4 * (optimalRemainder z ε) ^ 2 * ε / r := by
        dsimp [x]; field_simp; ring
      have h3 : 4 * (optimalRemainder z ε) ^ 2 * ε / r ≤ 8 * ε / r :=
        div_le_div_of_nonneg_right (by nlinarith) hr.le
      linarith
    have hprod_lower : 2 * optimalRemainder z ε - 8 * ε / r ≤
        (2 * (optimalTruncation z ε : ℝ)) * Real.log (1 + x) := by
      have h1 : (r / ε + 2 * optimalRemainder z ε) * (x - x ^ 2) ≤
          (2 * (optimalTruncation z ε : ℝ)) * Real.log (1 + x) := by
        rw [← h2N]; exact mul_le_mul_of_nonneg_left hlog_ge (by positivity)
      have h2 : (r / ε + 2 * optimalRemainder z ε) * (x - x ^ 2) =
          2 * optimalRemainder z ε -
            8 * (optimalRemainder z ε) ^ 3 * ε ^ 2 / r ^ 2 := by
        dsimp [x]; field_simp; ring
      have hterm2 : 8 * (optimalRemainder z ε) ^ 3 * ε ^ 2 / r ^ 2 ≤ 8 * ε / r := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hr) hr]
        nlinarith [mul_le_mul_of_nonneg_left hω_cube (by positivity : 0 ≤ 8 * ε ^ 2 * r),
          mul_le_mul_of_nonneg_left hε_r.le (by positivity : 0 ≤ 8 * ε * r)]
      linarith
    rw [Real.dist_eq, sub_zero, abs_lt]
    have h8er : 8 * ε / r < δ := by rw [div_lt_iff₀ hr]; linarith
    constructor <;> linarith
  have hexp_lim : Tendsto
      (fun ε : ℝ ↦
        Real.exp ((2 * (optimalTruncation z ε : ℝ)) *
          Real.log (r / (2 * (optimalTruncation z ε : ℝ) * ε)) +
          2 * optimalRemainder z ε))
      (𝓝[>] 0) (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hlog_lim
  refine hexp_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hN_ge1 : 0 < (optimalTruncation z ε : ℝ) := by
    have : 0 < ‖z - I‖ := by rw [hz]; exact hr
    exact Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity))
  rw [Real.exp_add, mul_comm (2 * (optimalTruncation z ε : ℝ)) _, Real.exp_mul,
    Real.exp_log (by positivity),
    show 2 * (optimalTruncation z ε : ℝ) = ((2 * optimalTruncation z ε : ℕ) : ℝ) by
      push_cast; ring,
    Real.rpow_natCast]

private lemma ofReal_mul_cpow_of_pos {a : ℝ} (ha : 0 < a) (w : ℂ) (s : ℂ) :
    ((a : ℂ) * w) ^ s = (a : ℂ) ^ s * w ^ s := by
  by_cases hw : w = 0
  · subst hw; by_cases hs : s = 0
    · subst hs; simp
    · simp [Complex.zero_cpow hs]
  · have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero ha_ne hw),
      Complex.cpow_def_of_ne_zero ha_ne, Complex.cpow_def_of_ne_zero hw,
      ← Complex.exp_add, ← add_mul]
    congr 1; rw [Complex.log_mul ha_ne hw]
    simp [Complex.arg_ofReal_of_nonneg ha.le, Complex.neg_pi_lt_arg w, Complex.arg_le_pi w]

private lemma ofReal_cpow_half_of_nonneg {a : ℝ} (ha : 0 ≤ a) :
    (a : ℂ) ^ (1 / 2 : ℂ) = ↑(Real.sqrt a) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow ha (1 / 2 : ℝ), Real.sqrt_eq_rpow]

private lemma I_cpow_half : I ^ (1 / 2 : ℂ) = Complex.exp (I * (Real.pi / 4 : ℂ)) := by
  have hI : I = Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * I) := by
    rw [Complex.exp_ofReal_mul_I]; simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  conv_lhs => rw [hI]
  rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
    Complex.log_exp (by simp; linarith [Real.pi_pos]) (by simp; linarith [Real.pi_pos])]
  congr 1; push_cast; ring

private lemma polar_cpow_decomp {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) (N : ℕ) :
    (-1 : ℂ) ^ N *
      ((I - I * (r : ℂ) * Complex.exp (I * (θ : ℂ)) - I) ^ (-(2 * (N : ℂ) + 1 / 2))) =
      I ^ (1 / 2 : ℂ) * (r : ℂ) ^ (-(2 * (N : ℂ) + 1 / 2)) *
        Complex.exp (I * (θ : ℂ) * (-(2 * (N : ℂ) + 1 / 2))) := by
  set s : ℂ := -(2 * (N : ℂ) + 1 / 2)
  set w : ℂ := (r : ℂ) * Complex.exp (I * (θ : ℂ))
  have hsub : I - I * (r : ℂ) * Complex.exp (I * (θ : ℂ)) - I = -I * w := by dsimp [w]; ring
  have hw_ne : w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
  have hw_arg : w.arg = θ := by
    dsimp [w]
    have hθ_ioc : θ ∈ Set.Ioc (-Real.pi) Real.pi :=
      ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
    rw [Complex.arg_real_mul _ hr, mul_comm (I : ℂ), Complex.arg_exp_mul_I θ, toIocMod_eq_self]
    exact ⟨hθ_ioc.1, by linarith [hθ_ioc.2, Real.two_pi_pos]⟩
  have hcpow_zw : (-I * w) ^ s = (-I) ^ s * w ^ s := by
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hw_ne),
      Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero),
      Complex.cpow_def_of_ne_zero hw_ne, Complex.log_mul (neg_ne_zero.mpr Complex.I_ne_zero) hw_ne,
      add_mul, Complex.exp_add]
    rw [Complex.arg_neg_I, hw_arg]
    constructor <;> linarith [hθ.1, hθ.2, Real.pi_pos]
  have hw_cpow : w ^ s = (r : ℂ) ^ s * Complex.exp (I * (θ : ℂ) * s) := by
    dsimp [w]; rw [ofReal_mul_cpow_of_pos hr]; congr 1
    rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
      Complex.log_exp (by simp; linarith [hθ.1, Real.pi_pos])
        (by simp; linarith [hθ.2, Real.pi_pos])]
  have hnegI_cpow : (-1 : ℂ) ^ N * (-I) ^ s = I ^ (1 / 2 : ℂ) := by
    have hlog_negI : Complex.log (-I) = -(I * (Real.pi / 2 : ℂ)) := by
      rw [← Complex.re_add_im (Complex.log (-I)), Complex.log_re, Complex.log_im,
        Complex.arg_neg_I]
      simp [Real.log_one]; ring
    rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero), hlog_negI, I_cpow_half,
      show -(I * (Real.pi / 2 : ℂ)) * s =
        (N : ℂ) * ((Real.pi : ℂ) * I) + I * (Real.pi / 4 : ℂ) by dsimp [s]; ring,
      Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    calc
      (-1 : ℂ) ^ N * ((-1 : ℂ) ^ N * Complex.exp (I * (Real.pi / 4 : ℂ)))
        = ((-1 : ℂ) ^ 2) ^ N * Complex.exp (I * (Real.pi / 4 : ℂ)) := by rw [← pow_mul]; ring
      _ = Complex.exp (I * (Real.pi / 4 : ℂ)) := by norm_num
  rw [hsub, hcpow_zw, hw_cpow]
  calc
    (-1 : ℂ) ^ N * ((-I) ^ s * ((r : ℂ) ^ s * Complex.exp (I * (θ : ℂ) * s)))
      = ((-1 : ℂ) ^ N * (-I) ^ s) * (r : ℂ) ^ s * Complex.exp (I * (θ : ℂ) * s) := by ring
    _ = I ^ (1 / 2 : ℂ) * (r : ℂ) ^ s * Complex.exp (I * (θ : ℂ) * s) := by rw [hnegI_cpow]

/-- Optimal-truncation polar Stokes ODE Stirling asymptotic (`main.tex:299`): along
$z = \mathrm{i} - \mathrm{i} r \mathrm{e}^{\mathrm{i}\theta}$ with $r > 0$ and
$\theta \in (-\pi/2, \pi/2)$, evaluating the polar Stokes derivative at
$N_{\mathrm{opt}} = \lceil r/(2\epsilon) \rceil = r/(2\epsilon) + \omega$ has ratio $1$ as
$\epsilon \to 0^+$ with the Stirling leading-order expression. -/
theorem tendsto_optimal_polar_stokes_ratio {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    let z := I - I * (r : ℂ) * Complex.exp (I * (θ : ℂ))
    Tendsto
      (fun ε : ℝ ↦
        let N := optimalTruncation z ε
        let ω := optimalRemainder z ε
        ((I * (r : ℂ) * Complex.exp (I * (θ : ℂ)) * (ε : ℂ) ^ (2 * N - 1) / 2) *
          exactSingTerm N z * Complex.exp ((r : ℂ) * Complex.exp (I * (θ : ℂ)) / (ε : ℂ))) /
        ((I * ((2 * I * (r : ℂ)) ^ (1 / 2 : ℂ)) / (2 * (ε : ℂ))) *
          Complex.exp (((r : ℂ) / (ε : ℂ)) * (Complex.exp (I * (θ : ℂ)) - 1 - I * (θ : ℂ)) +
            I * (θ : ℂ) * (1 / 2 - 2 * (ω : ℂ)))))
      (𝓝[>] 0) (𝓝 1) := by
  intro z
  have hz_norm : ‖z - I‖ = r := by
    rw [show z - I = (-I) * ((r : ℂ) * Complex.exp (I * (θ : ℂ))) by dsimp [z]; ring,
      norm_mul, norm_neg, Complex.norm_I, one_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.le, mul_comm (I : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
  have hz_ne : z ≠ I := fun h ↦ by rw [h, sub_self, norm_zero] at hz_norm; linarith
  set A : ℝ → ℝ := fun ε ↦
    let N := optimalTruncation z ε
    ((Nat.factorial (4 * N) : ℝ) / ((2 : ℝ) ^ (4 * N) * (Nat.factorial (2 * N) : ℝ))) /
      ((2 * (N : ℝ) / Real.exp 1) ^ (2 * N))
  set B : ℝ → ℝ := fun ε ↦
    let N := optimalTruncation z ε
    let ω := optimalRemainder z ε
    (r / (2 * (N : ℝ) * ε)) ^ (2 * N) * Real.exp (2 * ω)
  have hAB : Tendsto (fun ε : ℝ ↦ ((A ε / Real.sqrt 2 / B ε : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hA' := (tendsto_factorial_ratio_stirling.comp
      (tendsto_optimalTruncation_nhdsGT hz_ne)).div_const (Real.sqrt 2)
    rw [div_self hsq] at hA'
    have hAB_real := hA'.div (tendsto_optimalRemainder_offset hr z hz_norm) one_ne_zero
    rw [div_one] at hAB_real
    have hcont := (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp hAB_real
    rw [Complex.ofReal_one] at hcont
    exact hcont
  refine hAB.congr' ?_
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (by positivity : 0 < r / 2)] with
    ε (hε : 0 < ε) hε_lt
  set N : ℕ := optimalTruncation z ε
  set ω : ℝ := optimalRemainder z ε
  have hN_eq : (N : ℝ) = r / (2 * ε) + ω := by
    dsimp [N, ω]; rw [optimalTruncation_eq_add_remainder, hz_norm]
  have hω0 : 0 ≤ ω := (optimalRemainder_mem_Ico z hε).1
  have hN_ge1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    have : (1 : ℝ) < r / (2 * ε) := by rw [one_lt_div (by positivity)]; linarith [hε_lt.2]
    rw [h0, Nat.cast_zero] at hN_eq; linarith
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h2Ir : (2 * I * (r : ℂ)) ^ (1 / 2 : ℂ) = ↑(Real.sqrt (2 * r)) * I ^ (1 / 2 : ℂ) := by
    rw [show 2 * I * (r : ℂ) = ((2 * r : ℝ) : ℂ) * I by push_cast; ring,
      ofReal_mul_cpow_of_pos (by positivity), ofReal_cpow_half_of_nonneg (by positivity)]
  have hdenom_ne : (I * ((2 * I * (r : ℂ)) ^ (1 / 2 : ℂ)) / (2 * (ε : ℂ))) *
      Complex.exp (((r : ℂ) / (ε : ℂ)) * (Complex.exp (I * (θ : ℂ)) - 1 - I * (θ : ℂ)) +
        I * (θ : ℂ) * (1 / 2 - 2 * (ω : ℂ))) ≠ 0 := by
    rw [h2Ir]
    refine mul_ne_zero (div_ne_zero (mul_ne_zero Complex.I_ne_zero (mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
      (by rw [I_cpow_half]; exact Complex.exp_ne_zero _)))
      (mul_ne_zero (by norm_num) hεc)) (Complex.exp_ne_zero _)
  rw [eq_div_iff hdenom_ne]
  symm
  have hfac_id : ((Nat.factorial (4 * N) : ℝ) / ((2 : ℝ) ^ (4 * N) * (Nat.factorial (2 * N) : ℝ))) =
      (A ε / Real.sqrt 2 / B ε) * Real.sqrt 2 * (r / ε) ^ (2 * N) * Real.exp (-(r / ε)) := by
    have hpow_comb : (2 * (N : ℝ) / Real.exp 1) ^ (2 * N) * (r / (2 * (N : ℝ) * ε)) ^ (2 * N) =
        (r / ε) ^ (2 * N) * Real.exp (-(2 * (N : ℝ))) := by
      rw [← mul_pow, show (2 * (N : ℝ) / Real.exp 1) * (r / (2 * (N : ℝ) * ε)) =
          (r / ε) * Real.exp (-1) by rw [Real.exp_neg]; field_simp,
        mul_pow, ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    have hexp_comb : Real.exp (-(2 * (N : ℝ))) * Real.exp (2 * ω) = Real.exp (-(r / ε)) := by
      rw [← Real.exp_add]; congr 1; rw [hN_eq]; field_simp; ring
    have hne_st : (2 * (N : ℝ) / Real.exp 1) ^ (2 * N) ≠ 0 := by positivity
    have hB_ne : B ε ≠ 0 := by dsimp [B]; positivity
    have hA_mul : A ε * (2 * (N : ℝ) / Real.exp 1) ^ (2 * N) =
        (Nat.factorial (4 * N) : ℝ) / ((2 : ℝ) ^ (4 * N) * (Nat.factorial (2 * N) : ℝ)) :=
      div_mul_cancel₀ _ hne_st
    have hB_mul : (2 * (N : ℝ) / Real.exp 1) ^ (2 * N) * B ε =
        (r / ε) ^ (2 * N) * Real.exp (-(r / ε)) := by
      have hB_def : B ε = (r / (2 * (N : ℝ) * ε)) ^ (2 * N) * Real.exp (2 * ω) := rfl
      rw [hB_def, ← mul_assoc, hpow_comb, mul_assoc, hexp_comb]
    have h1 : (A ε / B ε) * ((2 * (N : ℝ) / Real.exp 1) ^ (2 * N) * B ε) =
        A ε * (2 * (N : ℝ) / Real.exp 1) ^ (2 * N) := by
      calc
        (A ε / B ε) * ((2 * (N : ℝ) / Real.exp 1) ^ (2 * N) * B ε)
          = ((A ε / B ε) * B ε) * (2 * (N : ℝ) / Real.exp 1) ^ (2 * N) := by ring
        _ = A ε * (2 * (N : ℝ) / Real.exp 1) ^ (2 * N) := by rw [div_mul_cancel₀ _ hB_ne]
    have h2 : (A ε / Real.sqrt 2 / B ε) * Real.sqrt 2 = A ε / B ε := by
      rw [div_right_comm, div_mul_cancel₀ _ hsq2]
    rw [← hA_mul, ← h1, ← h2, hB_mul]
    ring
  have hr_pow : (r : ℂ) * (ε : ℂ) ^ (2 * N - 1) * ((r : ℂ) / (ε : ℂ)) ^ (2 * N) *
      (r : ℂ) ^ (-(2 * (N : ℂ) + 1 / 2)) = ↑(Real.sqrt r) / (ε : ℂ) := by
    have hpow_eps : (ε : ℂ) ^ (2 * N - 1) * ((ε : ℂ) ^ (2 * N))⁻¹ = (ε : ℂ)⁻¹ := by
      conv_lhs => rhs; rw [show 2 * N = 1 + (2 * N - 1) by omega, pow_add, pow_one, mul_inv]
      have hne_p : (ε : ℂ) ^ (2 * N - 1) ≠ 0 := pow_ne_zero _ hεc
      field_simp
    have hpow_r : (r : ℂ) * (r : ℂ) ^ (2 * N) * (r : ℂ) ^ (-(2 * (N : ℂ) + 1 / 2)) =
        ↑(Real.sqrt r) := by
      rw [(Complex.cpow_natCast (r : ℂ) (2 * N)).symm]
      conv_lhs => lhs; lhs; rw [(Complex.cpow_one (r : ℂ)).symm]
      rw [← Complex.cpow_add _ _ hrc, ← Complex.cpow_add _ _ hrc,
        ← ofReal_cpow_half_of_nonneg hr.le]
      congr 1; push_cast; ring
    rw [div_pow, div_eq_mul_inv, div_eq_mul_inv]
    calc
      (r : ℂ) * (ε : ℂ) ^ (2 * N - 1) * ((r : ℂ) ^ (2 * N) * ((ε : ℂ) ^ (2 * N))⁻¹) *
          (r : ℂ) ^ (-(2 * (N : ℂ) + 1 / 2))
        = ((r : ℂ) * (r : ℂ) ^ (2 * N) * (r : ℂ) ^ (-(2 * (N : ℂ) + 1 / 2))) *
            ((ε : ℂ) ^ (2 * N - 1) * ((ε : ℂ) ^ (2 * N))⁻¹) := by ring
      _ = ↑(Real.sqrt r) * (ε : ℂ)⁻¹ := by rw [hpow_r, hpow_eps]
  have hexp_tot : ↑(Real.exp (-(r / ε))) *
      Complex.exp (I * (θ : ℂ) * (-(2 * (N : ℂ) + 1 / 2))) *
      Complex.exp (I * (θ : ℂ)) * Complex.exp ((r : ℂ) * Complex.exp (I * (θ : ℂ)) / (ε : ℂ)) =
      Complex.exp (((r : ℂ) / (ε : ℂ)) * (Complex.exp (I * (θ : ℂ)) - 1 - I * (θ : ℂ)) +
        I * (θ : ℂ) * (1 / 2 - 2 * (ω : ℂ))) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have h2N_c : 2 * (N : ℂ) = (r : ℂ) / (ε : ℂ) + 2 * (ω : ℂ) := by
      have h1 := congrArg (fun x : ℝ ↦ (x : ℂ)) hN_eq; push_cast at h1; rw [h1]; field_simp
    push_cast
    calc
      -((r : ℂ) / (ε : ℂ)) + I * (θ : ℂ) * -(2 * (N : ℂ) + 1 / 2) + I * (θ : ℂ) +
          (r : ℂ) * Complex.exp (I * (θ : ℂ)) / (ε : ℂ)
        = -((r : ℂ) / (ε : ℂ)) + I * (θ : ℂ) * -((r : ℂ) / (ε : ℂ) + 2 * (ω : ℂ) + 1 / 2) +
            I * (θ : ℂ) + (r : ℂ) * Complex.exp (I * (θ : ℂ)) / (ε : ℂ) := by rw [h2N_c]
      _ = ((r : ℂ) / (ε : ℂ)) * (Complex.exp (I * (θ : ℂ)) - 1 - I * (θ : ℂ)) +
            I * (θ : ℂ) * (1 / 2 - 2 * (ω : ℂ)) := by ring
  have hfac_c : (Nat.factorial (4 * N) : ℂ) /
        ((2 : ℂ) ^ (4 * N) * (Nat.factorial (2 * N) : ℂ)) =
      (↑(A ε / Real.sqrt 2 / B ε) : ℂ) * (↑(Real.sqrt 2) : ℂ) *
        ((r : ℂ) / (ε : ℂ)) ^ (2 * N) * (↑(Real.exp (-(r / ε))) : ℂ) := by
    have h1 := congrArg (fun x : ℝ ↦ (x : ℂ)) hfac_id
    simpa only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_pow, Complex.ofReal_ofNat] using h1
  have hsqrt_rel : (↑(Real.sqrt 2) : ℂ) * (↑(Real.sqrt r) : ℂ) = ↑(Real.sqrt (2 * r)) := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) r]
  rw [exactSingTerm_def, h2Ir]
  have hpol := polar_cpow_decomp hr hθ N
  calc
    (I * (r : ℂ) * Complex.exp (I * (θ : ℂ)) * (ε : ℂ) ^ (2 * N - 1) / 2) *
        (((Nat.factorial (4 * N) : ℂ) * (-1 : ℂ) ^ N /
            ((2 : ℂ) ^ (4 * N) * (Nat.factorial (2 * N) : ℂ))) *
          ((z - I) ^ (-(2 * (N : ℂ) + 1 / 2)))) *
        Complex.exp ((r : ℂ) * Complex.exp (I * (θ : ℂ)) / (ε : ℂ))
      = (I / 2) * ((Nat.factorial (4 * N) : ℂ) /
          ((2 : ℂ) ^ (4 * N) * (Nat.factorial (2 * N) : ℂ))) *
          ((-1 : ℂ) ^ N * ((z - I) ^ (-(2 * (N : ℂ) + 1 / 2)))) *
          ((r : ℂ) * (ε : ℂ) ^ (2 * N - 1)) *
          (Complex.exp (I * (θ : ℂ)) *
            Complex.exp ((r : ℂ) * Complex.exp (I * (θ : ℂ)) / (ε : ℂ))) := by ring
    _ = (↑(A ε / Real.sqrt 2 / B ε) : ℂ) *
          ((I / 2) * (↑(Real.sqrt 2) *
            ((r : ℂ) * (ε : ℂ) ^ (2 * N - 1) * ((r : ℂ) / (ε : ℂ)) ^ (2 * N) *
              (r : ℂ) ^ (-(2 * (N : ℂ) + 1 / 2)))) * I ^ (1 / 2 : ℂ) *
            (↑(Real.exp (-(r / ε))) *
              Complex.exp (I * (θ : ℂ) * (-(2 * (N : ℂ) + 1 / 2))) *
              Complex.exp (I * (θ : ℂ)) *
              Complex.exp ((r : ℂ) * Complex.exp (I * (θ : ℂ)) / (ε : ℂ)))) := by
          rw [hfac_c, hpol]; ring
    _ = (↑(A ε / Real.sqrt 2 / B ε) : ℂ) *
          ((I * (↑(Real.sqrt (2 * r)) * I ^ (1 / 2 : ℂ)) / (2 * (ε : ℂ))) *
            Complex.exp (((r : ℂ) / (ε : ℂ)) * (Complex.exp (I * (θ : ℂ)) - 1 - I * (θ : ℂ)) +
              I * (θ : ℂ) * (1 / 2 - 2 * (ω : ℂ)))) := by
          rw [hr_pow, hexp_tot, ← hsqrt_rel]; ring

/-! ### 5. Inner variable rescaling, Gaussian Stokes jump, and conjugate sum -/

/-- Inner-layer rescaling limit (`main.tex:355-357`): under $\theta = \epsilon^{1/2}\vartheta$,
$\frac{r}{\epsilon}(\mathrm{e}^{\mathrm{i}\sqrt{\epsilon}\vartheta} - 1 -
\mathrm{i}\sqrt{\epsilon}\vartheta) \to -\frac{r\vartheta^2}{2}$ as $\epsilon \to 0^+$. -/
theorem tendsto_inner_singulant (r ϑ : ℝ) :
    Tendsto
      (fun ε : ℝ ↦
        ((r : ℂ) / (ε : ℂ)) *
          (Complex.exp (I * (Real.sqrt ε : ℂ) * (ϑ : ℂ)) - 1 -
            I * (Real.sqrt ε : ℂ) * (ϑ : ℂ)))
      (𝓝[>] 0) (𝓝 (-((r : ℂ) * (ϑ : ℂ) ^ 2 / 2))) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hsqrt_lim : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hsmall1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, Real.sqrt ε * |ϑ| ≤ 1 := by
    have h1 : Tendsto (fun ε : ℝ ↦ Real.sqrt ε * |ϑ|) (𝓝[>] 0) (𝓝 0) := by
      simpa using hsqrt_lim.mul_const |ϑ|
    exact (Metric.tendsto_nhds.mp h1 1 zero_lt_one).mono fun ε hε ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hε; exact hε.le
  have hsmall2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, |r| * |ϑ| ^ 3 * Real.sqrt ε < δ := by
    have h2 : Tendsto (fun ε : ℝ ↦ |r| * |ϑ| ^ 3 * Real.sqrt ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using hsqrt_lim.const_mul (|r| * |ϑ| ^ 3)
    exact (Metric.tendsto_nhds.mp h2 δ hδ).mono fun ε hε ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hε; exact hε
  filter_upwards [self_mem_nhdsWithin, hsmall1, hsmall2] with ε (hε : 0 < ε) hbound1 hbound2
  set w : ℂ := I * (Real.sqrt ε : ℂ) * (ϑ : ℂ)
  have hw_norm : ‖w‖ = Real.sqrt ε * |ϑ| := by
    dsimp [w]
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg ε), Real.norm_eq_abs]
  have hexp_b := Complex.exp_bound (by rwa [hw_norm] : ‖w‖ ≤ 1) (by decide : 0 < 3)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hexp_b
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
    Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hexp_b
  have hw_sq : w ^ 2 / 2 = -((ε : ℂ) * (ϑ : ℂ) ^ 2 / 2) := by
    dsimp [w]
    have hsq : (Real.sqrt ε : ℂ) ^ 2 = (ε : ℂ) := by exact_mod_cast Real.sq_sqrt hε.le
    calc
      (I * (Real.sqrt ε : ℂ) * (ϑ : ℂ)) ^ 2 / 2
        = I ^ 2 * (Real.sqrt ε : ℂ) ^ 2 * (ϑ : ℂ) ^ 2 / 2 := by ring
      _ = -((ε : ℂ) * (ϑ : ℂ) ^ 2 / 2) := by rw [Complex.I_sq, hsq]; ring
  rw [show Complex.exp w - (1 + w + w ^ 2 / 2) =
      (ε : ℂ) * (ϑ : ℂ) ^ 2 / 2 + (Complex.exp w - 1 - w) by rw [hw_sq]; ring] at hexp_b
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  rw [dist_eq_norm,
    show ((r : ℂ) / (ε : ℂ)) * (Complex.exp w - 1 - w) - (-((r : ℂ) * (ϑ : ℂ) ^ 2 / 2)) =
      ((r : ℂ) / (ε : ℂ)) * ((ε : ℂ) * (ϑ : ℂ) ^ 2 / 2 + (Complex.exp w - 1 - w)) by
      field_simp; ring,
    norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg hε.le]
  have hw3 : ‖w‖ ^ 3 = ε * Real.sqrt ε * |ϑ| ^ 3 := by
    rw [hw_norm]
    calc
      (Real.sqrt ε * |ϑ|) ^ 3 = ((Real.sqrt ε) ^ 2 * Real.sqrt ε) * |ϑ| ^ 3 := by ring
      _ = ε * Real.sqrt ε * |ϑ| ^ 3 := by rw [Real.sq_sqrt hε.le]
  have hfac : ((Nat.succ 3 : ℝ) * ((Nat.factorial 3 : ℝ) * 3)⁻¹) ≤ 1 := by norm_num [Nat.factorial]
  have hbound_inner : ‖(ε : ℂ) * (ϑ : ℂ) ^ 2 / 2 + (Complex.exp w - 1 - w)‖ ≤
      ε * Real.sqrt ε * |ϑ| ^ 3 :=
    hexp_b.trans ((mul_le_mul_of_nonneg_left hfac (by positivity)).trans (by rw [mul_one, hw3]))
  calc
    |r| / ε * ‖(ε : ℂ) * (ϑ : ℂ) ^ 2 / 2 + (Complex.exp w - 1 - w)‖
      ≤ |r| / ε * (ε * Real.sqrt ε * |ϑ| ^ 3) :=
        mul_le_mul_of_nonneg_left hbound_inner (by positivity)
    _ = |r| * |ϑ| ^ 3 * Real.sqrt ε := by field_simp
    _ < δ := hbound2

/-- Exact Gaussian Stokes-layer jump integral (resolving the sign and factor-of-$2$ discrepancy
in `\eqref{eq.jump}`, `main.tex:361`):
$$\frac{\mathrm{i}}{2}\sqrt{\frac{2\mathrm{i}r}{\epsilon}} \int_{-\infty}^{\infty}
\mathrm{e}^{-r\vartheta^2/2}\,\mathrm{d}\vartheta =
\mathrm{i}\sqrt{\frac{\pi\mathrm{i}}{\epsilon}}.$$ -/
theorem gaussian_stokes_jump_integral {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    (I * ((2 * I * (r : ℂ) / (ε : ℂ)) ^ (1 / 2 : ℂ)) / 2) *
        (∫ ϑ : ℝ, Complex.exp (-(r : ℂ) * (ϑ : ℂ) ^ 2 / 2)) =
      I * ((Real.pi * I / (ε : ℂ)) ^ (1 / 2 : ℂ)) := by
  have hint_eq : (∫ ϑ : ℝ, Complex.exp (-(r : ℂ) * (ϑ : ℂ) ^ 2 / 2)) =
      (∫ ϑ : ℝ, Complex.exp (-((r / 2 : ℝ) : ℂ) * (ϑ : ℂ) ^ 2)) := by
    congr 1; ext ϑ; push_cast; ring_nf
  rw [hint_eq, integral_gaussian_complex (by simp [hr] : 0 < ((r / 2 : ℝ) : ℂ).re),
    show (Real.pi : ℂ) / ((r / 2 : ℝ) : ℂ) = ((2 * Real.pi / r : ℝ) : ℂ) by
      push_cast; field_simp,
    ofReal_cpow_half_of_nonneg (by positivity),
    show 2 * I * (r : ℂ) / (ε : ℂ) = ((2 * r / ε : ℝ) : ℂ) * I by push_cast; ring,
    show (Real.pi : ℂ) * I / (ε : ℂ) = ((Real.pi / ε : ℝ) : ℂ) * I by push_cast; ring,
    ofReal_mul_cpow_of_pos (by positivity), ofReal_mul_cpow_of_pos (by positivity),
    ofReal_cpow_half_of_nonneg (by positivity), ofReal_cpow_half_of_nonneg (by positivity)]
  have hsqrt_prod : Real.sqrt (2 * r / ε) * Real.sqrt (2 * Real.pi / r) =
      2 * Real.sqrt (Real.pi / ε) := by
    rw [← Real.sqrt_mul (by positivity),
      show (2 * r / ε) * (2 * Real.pi / r) = 4 * (Real.pi / ε) by field_simp; ring,
      Real.sqrt_mul (by norm_num), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by ring,
      Real.sqrt_sq (by norm_num)]
  calc
    (I * (↑(Real.sqrt (2 * r / ε)) * I ^ (1 / 2 : ℂ)) / 2) * ↑(Real.sqrt (2 * Real.pi / r))
      = I * ↑(Real.sqrt (2 * r / ε) * Real.sqrt (2 * Real.pi / r)) * I ^ (1 / 2 : ℂ) / 2 := by
          push_cast; ring
    _ = I * (↑(Real.sqrt (Real.pi / ε)) * I ^ (1 / 2 : ℂ)) := by
          rw [hsqrt_prod]; push_cast; ring

/-- Conjugate-pair sum (resolving the $-2$ sign/factor discrepancy in `\eqref{e.uexpjump}` and
`\eqref{e.uexp}`, `main.tex:369, 374`):
$2\mathrm{Re}\bigl(\mathrm{i}\sqrt{\frac{\pi\mathrm{i}}{\epsilon}}\,
\mathrm{e}^{-\mathrm{i}(x-\mathrm{i})/\epsilon}\bigr) =
-2\sqrt{\frac{\pi}{\epsilon}}\,\mathrm{e}^{-1/\epsilon}\cos\left(\frac{x}{\epsilon} +
\frac{\pi}{4}\right)$. -/
theorem stokes_jump_two_re_eq_oscillation {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    2 * (I * ((Real.pi * I / (ε : ℂ)) ^ (1 / 2 : ℂ)) *
      Complex.exp (-I * ((x : ℂ) - I) / (ε : ℂ))).re =
      exactExpOscillation ε x := by
  have hI_rot : I * Complex.exp (I * (Real.pi / 4 : ℂ)) =
      -Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * I) := by
    have hposI : I = Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * I) := by
      rw [Complex.exp_ofReal_mul_I]; simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
    conv_lhs => arg 1; rw [hposI]
    rw [← Complex.exp_add]
    have hexp_lhs :
        Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * I + I * (Real.pi / 4 : ℂ)) =
          Complex.exp (((Real.pi / 2 + Real.pi / 4 : ℝ) : ℂ) * I) := by
      congr 1; push_cast; ring
    rw [hexp_lhs, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
    have hcos : Real.cos (Real.pi / 2 + Real.pi / 4) = -Real.cos (-(Real.pi / 4)) := by
      rw [Real.cos_neg, show Real.pi / 2 + Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
        Real.cos_pi_sub]
    have hsin : Real.sin (Real.pi / 2 + Real.pi / 4) = -Real.sin (-(Real.pi / 4)) := by
      rw [Real.sin_neg, show Real.pi / 2 + Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
        Real.sin_pi_sub, neg_neg]
    rw [hcos, hsin]
    push_cast
    ring
  have hexp_split : Complex.exp (-I * ((x : ℂ) - I) / (ε : ℂ)) =
      ↑(Real.exp (-1 / ε)) * Complex.exp (((-(x / ε) : ℝ) : ℂ) * I) := by
    have harg : -I * ((x : ℂ) - I) / (ε : ℂ) =
        ((-1 / ε : ℝ) : ℂ) + ((-(x / ε) : ℝ) : ℂ) * I := by
      rw [show -I * ((x : ℂ) - I) = -1 - I * (x : ℂ) by
        calc -I * ((x : ℂ) - I) = I ^ 2 - I * (x : ℂ) := by ring
          _ = -1 - I * (x : ℂ) := by rw [Complex.I_sq]]
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hε.ne']; ring
    rw [harg, Complex.exp_add, Complex.ofReal_exp]
  rw [show (Real.pi : ℂ) * I / (ε : ℂ) = ((Real.pi / ε : ℝ) : ℂ) * I by push_cast; ring,
    ofReal_mul_cpow_of_pos (by positivity), ofReal_cpow_half_of_nonneg (by positivity),
    I_cpow_half, hexp_split]
  have hprod : I * (↑(Real.sqrt (Real.pi / ε)) * Complex.exp (I * (Real.pi / 4 : ℂ))) *
      (↑(Real.exp (-1 / ε)) * Complex.exp (((-(x / ε) : ℝ) : ℂ) * I)) =
      ↑(-Real.sqrt (Real.pi / ε) * Real.exp (-1 / ε)) *
        Complex.exp (((-(x / ε + Real.pi / 4) : ℝ) : ℂ) * I) := by
    calc
      I * (↑(Real.sqrt (Real.pi / ε)) * Complex.exp (I * (Real.pi / 4 : ℂ))) *
          (↑(Real.exp (-1 / ε)) * Complex.exp (((-(x / ε) : ℝ) : ℂ) * I))
        = ↑(Real.sqrt (Real.pi / ε)) * ↑(Real.exp (-1 / ε)) *
            ((I * Complex.exp (I * (Real.pi / 4 : ℂ))) *
              Complex.exp (((-(x / ε) : ℝ) : ℂ) * I)) := by ring
      _ = ↑(-Real.sqrt (Real.pi / ε) * Real.exp (-1 / ε)) *
            Complex.exp (((-(x / ε + Real.pi / 4) : ℝ) : ℂ) * I) := by
            rw [hI_rot, neg_mul, ← Complex.exp_add]
            have hexp_eq :
                Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * I + ((-(x / ε) : ℝ) : ℂ) * I) =
                  Complex.exp (((-(x / ε + Real.pi / 4) : ℝ) : ℂ) * I) := by
              congr 1; push_cast; ring
            rw [hexp_eq]; push_cast; ring
  rw [hprod, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
    exactExpOscillation_def]
  ring

/-- Restriction of a holomorphic solution `u : ℂ → ℂ` of `IsLinearODE ε u x` to the real axis
satisfies `IsLinearODEReal ε (fun t : ℝ ↦ u t) x`. -/
theorem isLinearODEReal_restriction {ε : ℝ} {u : ℂ → ℂ} {x : ℝ}
    (hu1 : ∀ᶠ w in 𝓝 (x : ℂ), DifferentiableAt ℂ u w)
    (hu2 : DifferentiableAt ℂ (deriv u) (x : ℂ))
    (hode : IsLinearODE ε u x) :
    IsLinearODEReal ε (fun t : ℝ ↦ u t) x := by
  rw [isLinearODEReal_iff]
  have hd1 : deriv (fun t : ℝ ↦ u t) =ᶠ[𝓝 x] fun t : ℝ ↦ deriv u t := by
    filter_upwards [(Complex.continuous_ofReal.tendsto x).eventually hu1] with t ht
    exact ht.hasDerivAt.comp_ofReal.deriv
  have hd2 : deriv (deriv (fun t : ℝ ↦ u t)) x = deriv (deriv u) x := by
    rw [hd1.deriv_eq]
    exact hu2.hasDerivAt.comp_ofReal.deriv
  rw [hd2]
  exact (isLinearODE_iff ε u x).mp hode

/-- Left-of-Stokes boundary condition argument (`main.tex:371`): if a constant multiple
$C \, u_{\mathrm{osc}}(x; \epsilon)$ of the Stokes oscillation satisfies the left decay
condition $\lim_{x \to -\infty} C \, u_{\mathrm{osc}}(x; \epsilon) = 0$ for $\epsilon > 0$,
then $C = 0$. -/
theorem left_stokes_constant_eq_zero {ε C : ℝ} (hε : 0 < ε)
    (hbc : Tendsto (fun x : ℝ ↦ C * exactExpOscillation ε x) atBot (𝓝 0)) :
    C = 0 := by
  let x : ℕ → ℝ := fun k ↦ ε * (-2 * Real.pi * (k : ℝ) - Real.pi / 4)
  have hx_lim : Tendsto x atTop atBot :=
    (tendsto_atBot_add_const_right atTop (-(Real.pi / 4))
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith [Real.pi_pos]))
    ).const_mul_atBot hε
  have hseq : Tendsto (fun k : ℕ ↦ C * exactExpOscillation ε (x k)) atTop (𝓝 0) :=
    hbc.comp hx_lim
  have hval : ∀ k : ℕ, C * exactExpOscillation ε (x k) =
      C * (-2 * Real.sqrt (Real.pi / ε) * Real.exp (-1 / ε)) := fun k ↦ by
    rw [exactExpOscillation_def, show x k / ε + Real.pi / 4 = -((k : ℝ) * (2 * Real.pi)) by
      dsimp [x]; field_simp [hε.ne']; ring, Real.cos_neg, Real.cos_nat_mul_two_pi, mul_one]
  simp_rw [hval] at hseq
  have hconst : 0 = C * (-2 * Real.sqrt (Real.pi / ε) * Real.exp (-1 / ε)) :=
    tendsto_nhds_unique hseq
      (tendsto_const_nhds :
        Tendsto (fun _ : ℕ ↦ C * (-2 * Real.sqrt (Real.pi / ε) * Real.exp (-1 / ε)))
          atTop (𝓝 _))
  have hamp : -2 * Real.sqrt (Real.pi / ε) * Real.exp (-1 / ε) ≠ 0 := by
    have h1 : 0 < Real.sqrt (Real.pi / ε) := Real.sqrt_pos.mpr (by positivity)
    have h2 : 0 < Real.exp (-1 / ε) := Real.exp_pos _
    linarith [mul_pos h1 h2]
  exact (mul_eq_zero.mp hconst.symm).resolve_right hamp

/-- Corollary of `left_stokes_constant_eq_zero` directly taking `SatisfiesLeftBC`
(`\eqref{eq.bc}`). -/
theorem left_stokes_constant_eq_zero_of_satisfiesLeftBC {ε C : ℝ} (hε : 0 < ε)
    (hbc : SatisfiesLeftBC (fun x : ℝ ↦ (C : ℂ) * (exactExpOscillation ε x : ℂ))) :
    C = 0 := by
  have hre := (Complex.continuous_re.tendsto 0).comp hbc.1
  exact left_stokes_constant_eq_zero hε
    (by simpa [Function.comp_def, Complex.ofReal_mul] using hre)

/-- Piecewise Stokes switching formula `\eqref{e.uexp}` (`main.tex:371-375`, resolving the
$-2$ prefactor): $u_{\mathrm{exp}}(x) = 0$ for $x < 0$ and
$u_{\mathrm{exp}}(x) = -2\sqrt{\frac{\pi}{\epsilon}}\,\mathrm{e}^{-1/\epsilon}
\cos\left(\frac{x}{\epsilon} + \frac{\pi}{4}\right)$ for $x > 0$. -/
theorem exactExpContribution_piecewise (ε : ℝ) :
    (∀ x : ℝ, x < 0 → exactExpContribution ε x = 0) ∧
      (∀ x : ℝ, 0 < x → exactExpContribution ε x = exactExpOscillation ε x) :=
  ⟨fun _ hx ↦ exactExpContribution_of_nonpos hx.le,
   fun _ hx ↦ exactExpContribution_of_pos hx⟩

end Papers.arxiv_2312_07773
