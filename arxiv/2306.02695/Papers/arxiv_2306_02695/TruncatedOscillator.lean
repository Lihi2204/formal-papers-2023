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

public import Papers.arxiv_2306_02695.SelfDuality
public import Papers.arxiv_2306_02695.TruncatedDensity

import PaperLib.Analysis.QuantitativeRectifiability.HeatKernel
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Ladder

/-!
# The Truncated Harmonic Oscillator: Position Moments, Zero-Point Length, and Joint Witness

This module formalizes the first and second thermal position moments, quantum Boltzmann statistical
trace identity for $Q^2$, thermally induced zero-point length, zero-temperature limit, Appendix 5.2
prose sign-slip counterexamples, path-sum non-vacuity witness, and joint Compton/self-duality
consistency witness from Sections 1, 2.3.2, 3, and Appendix 5.2 of `arXiv:2306.02695v1`.

## Source correspondence (`main.tex`, `arXiv:2306.02695v1`)

- Sec. 1 (`\ref{1}`, `\ref{sesentaz}`): `dualPropagatorSum_nonvacuous` (concrete summability and
  self-duality on $\mathbb{Z}$, concrete summability and UV suppression on $\mathbb{N}$).
- Sec. 2.3.2 (`\ref{474}`, `\ref{604}`, `\ref{482}`, `\ref{475}`, `\ref{610}`):
  `thermalMeanPositionTrunc`, `thermalMeanPositionTrunc_eq_zero`, `thermalSecondMomentTrunc`,
  `thermalMeanSqDevTrunc`, `truncThermalLengthSq`, `thermalMeanSqDevTrunc_eq`,
  `thermalMeanSqDevTrunc_eq_coth`, `thermalMeanSqDevTrunc_eq_secondMoment`,
  `truncThermalLengthSq_eq`, `truncThermalLengthSq_pos`, `tendsto_thermalMeanSqDevTrunc_atTop`,
  `hasSum_boltzmann_mul_inner_positionSqOp_trunc`,
  `thermalSecondMomentTrunc_eq_tsum_inner_positionSqOp`.
- App. 5.2 (`\ref{611}`, `\ref{605}`, `\ref{606}`, `\ref{630}`, `\ref{625}`):
  `integral_sq_mul_rhoTruncDiag_sub`, `integral_sq_mul_rhoHoEvenDiag`,
  `integral_sq_mul_rhoHoOddDiag`, `integral_sq_mul_fTruncEven`, `integral_sq_mul_fTruncOdd`,
  `sum_even_weighted_boltzmann_range`, `sum_odd_weighted_boltzmann_range`,
  `integral_sq_mul_rhoTruncDiag`, `integral_sq_mul_rhoHoEvenDiag_add_fTruncEven_ne`,
  `integral_sq_mul_rhoHoOddDiag_add_fTruncOdd_ne`, `thermalSecondMomentTrunc_eq_coth`,
  `thermalSecondMomentTrunc_eq`.
- End-to-end physical consistency (`thermality_selfDuality_joint_witness`): connects
  `comptonFrequency`, `betaHo`, `isDensityOperator_rhoTruncOp`, `thermalMeanSqDevHo_betaHo_eq`,
  `thermalMeanSqDevTrunc_eq`, `dualMass` hierarchy, `areaOp`, `entropyOp`, and
  `dualAreaBoltzmannWeight`.

## Formalization notes

- App. 5.2 prose before Eq. `\ref{630}` (`main.tex:471`) writes "adding together Eqs. (\ref{606})
  and (\ref{605})" whereas Eq. `\ref{611}` subtracts $\int q^2 f_d^{\mathrm{even/odd}}$ from
  $\int q^2 \varrho_{\mathrm{ho}}^{\mathrm{even/odd}}$. Whenever $d \ge 2$, literal addition
  strictly differs from Eq. `\ref{630}`, proved by `integral_sq_mul_rhoHoEvenDiag_add_fTruncEven_ne`
  and `integral_sq_mul_rhoHoOddDiag_add_fTruncOdd_ne`; following `\ref{611}` by subtraction
  recovers `\ref{630}` and `\ref{625}`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2306_02695

/-! ### 1. First Moment, Appendix 5.2 Second Moment, and Zero-Point Length -/

/-- Thermal mean position $(Q)_d = Z_d(\beta)^{-1}
\int_{-\infty}^{\infty} q\,\varrho_d(q; \beta)\,dq$ for the truncated oscillator. -/
def thermalMeanPositionTrunc (d : ℕ) (lam0 beta hbar omega : ℝ) : ℝ :=
  (zTrunc d beta hbar omega)⁻¹ * ∫ q : ℝ, q * rhoTruncDiag d lam0 beta hbar omega q

/-- Definitional unfolding of `thermalMeanPositionTrunc`. -/
theorem thermalMeanPositionTrunc_def (d : ℕ) (lam0 beta hbar omega : ℝ) :
    thermalMeanPositionTrunc d lam0 beta hbar omega = (zTrunc d beta hbar omega)⁻¹ *
      ∫ q : ℝ, q * rhoTruncDiag d lam0 beta hbar omega q := by rfl

/-- Vanishing of the truncated thermal mean position $(Q)_d = 0$. -/
theorem thermalMeanPositionTrunc_eq_zero (d : ℕ) (lam0 beta hbar omega : ℝ) :
    thermalMeanPositionTrunc d lam0 beta hbar omega = 0 := by
  have hodd := integral_neg_eq_self (fun q ↦ q * rhoTruncDiag d lam0 beta hbar omega q) volume
  rw [show (fun q : ℝ ↦ (-q) * rhoTruncDiag d lam0 beta hbar omega (-q)) =
      fun q ↦ -(q * rhoTruncDiag d lam0 beta hbar omega q) from
    funext fun q ↦ by rw [rhoTruncDiag_neg]; ring, integral_neg] at hodd
  rw [thermalMeanPositionTrunc_def, show ∫ q : ℝ, q * rhoTruncDiag d lam0 beta hbar omega q = 0
    by linarith, mul_zero]

private lemma integrable_sq_mul_rhoHoAltDiag {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    Integrable (fun q : ℝ ↦ q ^ 2 * rhoHoAltDiag lam0 beta hbar omega q) := by
  set b : ℝ := Real.coth (beta * hbar * omega / 2) / lam0 ^ 2
  have hb : 0 < b := div_pos (Real.coth_pos_of_pos (half_pos hpos)) (sq_pos_of_pos hlam)
  have hsq : Integrable (fun q : ℝ ↦ q ^ 2 * Real.exp (-b * q ^ 2)) := by
    refine ((integrable_exp_neg_mul_sq (half_pos hb)).const_mul (1 / (b / 2))).mono' (by fun_prop)
      (Eventually.of_forall fun q ↦ ?_)
    have hp := exp_poly_bound 1 (u := b / 2 * q ^ 2) (by positivity)
    simp only [pow_one, Nat.factorial_one, Nat.cast_one] at hp
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
      show Real.exp (-b * q ^ 2) = Real.exp (-(b / 2 * q ^ 2)) * Real.exp (-(b / 2) * q ^ 2) by
        rw [← Real.exp_add]; congr 1; ring, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (half_pos hb)).mpr (by linarith))
      (Real.exp_pos _).le
  rw [show (fun q : ℝ ↦ q ^ 2 * rhoHoAltDiag lam0 beta hbar omega q) = fun q : ℝ ↦
      (lam0 * Real.sqrt (2 * Real.pi * Real.sinh (beta * hbar * omega)))⁻¹ *
        (q ^ 2 * Real.exp (-b * q ^ 2)) from
    funext fun q ↦ by rw [rhoHoAltDiag_def, mul_left_comm]; congr 3; ring]
  exact hsq.const_mul _

/-- Integrability of `q ↦ q ^ 2 * rhoHoEvenDiag lam0 beta hbar omega q` on `ℝ`. -/
theorem integrable_sq_mul_rhoHoEvenDiag {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    Integrable (fun q : ℝ ↦ q ^ 2 * rhoHoEvenDiag lam0 beta hbar omega q) := by
  simp_rw [rhoHoEvenDiag_eq_add, mul_div_assoc', mul_add]
  exact ((integrable_sq_mul_rhoHoDiag hlam hpos).add
    (integrable_sq_mul_rhoHoAltDiag hlam hpos)).div_const 2

/-- Integrability of `q ↦ q ^ 2 * rhoHoOddDiag lam0 beta hbar omega q` on `ℝ`. -/
theorem integrable_sq_mul_rhoHoOddDiag {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    Integrable (fun q : ℝ ↦ q ^ 2 * rhoHoOddDiag lam0 beta hbar omega q) := by
  simp_rw [rhoHoOddDiag_eq_sub, mul_div_assoc', mul_sub]
  exact ((integrable_sq_mul_rhoHoDiag hlam hpos).sub
    (integrable_sq_mul_rhoHoAltDiag hlam hpos)).div_const 2

private lemma integral_sq_mul_rhoHo_aux {C a Z lam0 : ℝ} (ha : 0 < a) (hlam : 0 < lam0)
    {f : ℝ → ℝ} (hf : ∀ q : ℝ, f q = C * Real.exp (-(a / lam0 ^ 2) * q ^ 2))
    (hZ : ∫ q : ℝ, f q = Z) : ∫ q : ℝ, q ^ 2 * f q = lam0 ^ 2 / (2 * a) * Z := by
  have hb : 0 < a / lam0 ^ 2 := div_pos ha (sq_pos_of_pos hlam)
  simp_rw [hf] at hZ ⊢
  rw [integral_const_mul, integral_gaussian (a / lam0 ^ 2)] at hZ
  simp_rw [mul_left_comm _ C]
  rw [integral_const_mul, integral_sq_mul_exp_neg_mul_sq hb, ← hZ]
  field_simp [ha.ne', hlam.ne']

private lemma integral_sq_mul_rhoHoDiag_eq {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    ∫ q : ℝ, q ^ 2 * rhoHoDiag lam0 beta hbar omega q = (lam0 ^ 2 / 4 : ℝ) *
      (Real.coth (beta * hbar * omega / 2) * Real.csch (beta * hbar * omega / 2)) := by
  have hth : 0 < Real.tanh (beta * hbar * omega / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (half_pos hpos)) (Real.cosh_pos _)
  rw [integral_sq_mul_rhoHo_aux hth hlam (fun q ↦ by rw [rhoHoDiag_def]; congr 2; ring)
    (integral_rhoHoDiag_eq_csch hlam hpos), Real.coth_eq_inv_tanh]
  field_simp [hth.ne', hlam.ne']; ring

private lemma integral_sq_mul_rhoHoAltDiag_eq {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    ∫ q : ℝ, q ^ 2 * rhoHoAltDiag lam0 beta hbar omega q = (lam0 ^ 2 / 4 : ℝ) *
      (Real.tanh (beta * hbar * omega / 2) * Real.sech (beta * hbar * omega / 2)) := by
  have hcth : 0 < Real.coth (beta * hbar * omega / 2) := Real.coth_pos_of_pos (half_pos hpos)
  rw [integral_sq_mul_rhoHo_aux hcth hlam (fun q ↦ by rw [rhoHoAltDiag_def]; congr 2; ring)
    (integral_rhoHoAltDiag hlam hpos), Real.coth_eq_inv_tanh]
  field_simp [hcth.ne', hlam.ne']; ring

/-- Even-parity second-moment integral of $\varrho_{\mathrm{ho}}^{\mathrm{even}}$. -/
theorem integral_sq_mul_rhoHoEvenDiag {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    ∫ q : ℝ, q ^ 2 * rhoHoEvenDiag lam0 beta hbar omega q = (lam0 ^ 2 / 8 : ℝ) *
      (Real.coth (beta * hbar * omega / 2) * Real.csch (beta * hbar * omega / 2) +
        Real.tanh (beta * hbar * omega / 2) * Real.sech (beta * hbar * omega / 2)) := by
  simp_rw [rhoHoEvenDiag_eq_add, mul_div_assoc', mul_add]
  rw [integral_div, integral_add (integrable_sq_mul_rhoHoDiag hlam hpos)
      (integrable_sq_mul_rhoHoAltDiag hlam hpos),
    integral_sq_mul_rhoHoDiag_eq hlam hpos, integral_sq_mul_rhoHoAltDiag_eq hlam hpos]; ring

/-- Odd-parity second-moment integral of $\varrho_{\mathrm{ho}}^{\mathrm{odd}}$. -/
theorem integral_sq_mul_rhoHoOddDiag {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    ∫ q : ℝ, q ^ 2 * rhoHoOddDiag lam0 beta hbar omega q = (lam0 ^ 2 / 8 : ℝ) *
      (Real.coth (beta * hbar * omega / 2) * Real.csch (beta * hbar * omega / 2) -
        Real.tanh (beta * hbar * omega / 2) * Real.sech (beta * hbar * omega / 2)) := by
  simp_rw [rhoHoOddDiag_eq_sub, mul_div_assoc', mul_sub]
  rw [integral_div, integral_sub (integrable_sq_mul_rhoHoDiag hlam hpos)
      (integrable_sq_mul_rhoHoAltDiag hlam hpos),
    integral_sq_mul_rhoHoDiag_eq hlam hpos, integral_sq_mul_rhoHoAltDiag_eq hlam hpos]; ring

private lemma integrable_sq_mul_scaledHermiteFunction_sq (lam0 : ℝ) (n : ℕ) :
    Integrable (fun q : ℝ ↦ q ^ 2 * scaledHermiteFunction lam0 n q ^ 2) := by
  by_cases hlam : lam0 = 0
  · subst hlam; simp [scaledHermiteFunction_def]
  have hdom : Integrable (fun q : ℝ ↦
      2 * (lam0 ^ 2 * (((n : ℝ) + 1) / 2)) * (scaledHermiteFunction lam0 (n + 1) q *
        scaledHermiteFunction lam0 (n + 1) q) + 2 * (lam0 ^ 2 * ((n : ℝ) / 2)) *
        (scaledHermiteFunction lam0 (n - 1) q * scaledHermiteFunction lam0 (n - 1) q)) :=
    ((integrable_scaledHermiteFunction_mul lam0 (n + 1) (n + 1)).const_mul _).add
      ((integrable_scaledHermiteFunction_mul lam0 (n - 1) (n - 1)).const_mul _)
  refine hdom.mono' ((continuous_id.pow 2 |>.mul
    ((continuous_scaledHermiteFunction lam0 n).pow 2)).aestronglyMeasurable)
    (Eventually.of_forall fun q ↦ ?_)
  let A := lam0 * Real.sqrt (((n : ℝ) + 1) / 2) * scaledHermiteFunction lam0 (n + 1) q
  let B := lam0 * Real.sqrt ((n : ℝ) / 2) * scaledHermiteFunction lam0 (n - 1) q
  have hlin : q * scaledHermiteFunction lam0 n q = A + B := by
    simp only [A, B, scaledHermiteFunction_def]
    rw [show q * ((Real.sqrt lam0)⁻¹ * TauCeti.hermiteFunction n (q / lam0)) =
      lam0 * (Real.sqrt lam0)⁻¹ * ((q / lam0) * TauCeti.hermiteFunction n (q / lam0)) by
        field_simp [hlam], TauCeti.mul_hermiteFunction n (q / lam0)]; ring
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
    show q ^ 2 * scaledHermiteFunction lam0 n q ^ 2 = (q * scaledHermiteFunction lam0 n q) ^ 2
      by ring, hlin]
  refine (by nlinarith [sq_nonneg (A - B)] : (A + B) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2).trans_eq ?_
  simp only [A, B, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ ((n : ℝ) + 1) / 2),
    Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) / 2)]; ring

private lemma integrable_sq_mul_sum_hermite_sq (u : Finset ℕ) (lam0 beta hbar omega : ℝ) :
    Integrable (fun q : ℝ ↦ q ^ 2 * ∑ n ∈ u, Real.exp (-((n : ℝ) + 1 / 2) *
      (beta * hbar * omega)) * scaledHermiteFunction lam0 n q ^ 2) := by
  simp_rw [Finset.mul_sum]
  exact integrable_finsetSum _ fun n _ ↦ ((integrable_sq_mul_scaledHermiteFunction_sq lam0
    n).const_mul _).congr (Eventually.of_forall fun _ ↦ by ring)

/-- Integrability of `q ↦ q ^ 2 * fTruncEven d lam0 beta hbar omega q` on `ℝ`. -/
theorem integrable_sq_mul_fTruncEven (d : ℕ) (lam0 beta hbar omega : ℝ) :
    Integrable (fun q : ℝ ↦ q ^ 2 * fTruncEven d lam0 beta hbar omega q) := by
  simp_rw [fTruncEven_def]; exact integrable_sq_mul_sum_hermite_sq _ lam0 beta hbar omega

/-- Integrability of `q ↦ q ^ 2 * fTruncOdd d lam0 beta hbar omega q` on `ℝ`. -/
theorem integrable_sq_mul_fTruncOdd (d : ℕ) (lam0 beta hbar omega : ℝ) :
    Integrable (fun q : ℝ ↦ q ^ 2 * fTruncOdd d lam0 beta hbar omega q) := by
  simp_rw [fTruncOdd_def]; exact integrable_sq_mul_sum_hermite_sq _ lam0 beta hbar omega

/-- Integrability of `q ↦ q ^ 2 * rhoTruncDiag d lam0 beta hbar omega q` on `ℝ`. -/
theorem integrable_sq_mul_rhoTruncDiag (d : ℕ) {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    Integrable (fun q : ℝ ↦ q ^ 2 * rhoTruncDiag d lam0 beta hbar omega q) := by
  rcases Nat.even_or_odd d with hd | hd
  · simp_rw [rhoTruncDiag_even hd, mul_sub]
    exact (integrable_sq_mul_rhoHoEvenDiag hlam hpos).sub (integrable_sq_mul_fTruncEven d _ _ _ _)
  · simp_rw [rhoTruncDiag_odd hd, mul_sub]
    exact (integrable_sq_mul_rhoHoOddDiag hlam hpos).sub (integrable_sq_mul_fTruncOdd d _ _ _ _)

/-- Integrability of `q ↦ q * rhoTruncDiag d lam0 beta hbar omega q` on `ℝ`. -/
theorem integrable_mul_rhoTruncDiag (d : ℕ) {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    Integrable (fun q : ℝ ↦ q * rhoTruncDiag d lam0 beta hbar omega q) := by
  refine ((integrable_rhoTruncDiag d hlam hpos).add
    (integrable_sq_mul_rhoTruncDiag d hlam hpos)).mono'
    ((integrable_rhoTruncDiag d hlam hpos).aestronglyMeasurable.mul
      continuous_id.aestronglyMeasurable |>.congr (Eventually.of_forall fun _ ↦ mul_comm _ _))
    (Eventually.of_forall fun q ↦ ?_)
  have hr := rhoTruncDiag_nonneg d hlam hpos q
  have hq : |q| ≤ 1 + q ^ 2 := by nlinarith [sq_nonneg (|q| - 1), sq_abs q]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hr]
  exact (mul_le_mul_of_nonneg_right hq hr).trans_eq (by dsimp only [Pi.add_apply]; ring)

private lemma integral_sq_mul_sum_hermite_sq (u : Finset ℕ) {lam0 : ℝ} (hlam : 0 < lam0)
    (beta hbar omega : ℝ) :
    ∫ q : ℝ, q ^ 2 * (∑ n ∈ u, Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) *
        scaledHermiteFunction lam0 n q ^ 2) = lam0 ^ 2 * ∑ n ∈ u,
      ((n : ℝ) + 1 / 2) * Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) := by
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ fun n _ ↦ ((integrable_sq_mul_scaledHermiteFunction_sq lam0 n).const_mul
    _).congr (Eventually.of_forall fun _ ↦ by ring)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show (fun q : ℝ ↦ q ^ 2 * (Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) *
      scaledHermiteFunction lam0 n q ^ 2)) = fun q ↦ Real.exp (-((n : ℝ) + 1 / 2) *
        (beta * hbar * omega)) * (q ^ 2 * scaledHermiteFunction lam0 n q ^ 2) from
      funext fun _ ↦ by ring, integral_const_mul, integral_sq_mul_scaledHermiteFunction_sq hlam n]
  ring

/-- Second-moment integral of `fTruncEven`. -/
theorem integral_sq_mul_fTruncEven (d : ℕ) {lam0 : ℝ} (hlam : 0 < lam0) (beta hbar omega : ℝ) :
    ∫ q : ℝ, q ^ 2 * fTruncEven d lam0 beta hbar omega q = lam0 ^ 2 * ∑ n ∈
      (Finset.range d).filter Even,
        ((n : ℝ) + 1 / 2) * Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) := by
  simp_rw [fTruncEven_def]; exact integral_sq_mul_sum_hermite_sq _ hlam beta hbar omega

/-- Second-moment integral of `fTruncOdd`. -/
theorem integral_sq_mul_fTruncOdd (d : ℕ) {lam0 : ℝ} (hlam : 0 < lam0) (beta hbar omega : ℝ) :
    ∫ q : ℝ, q ^ 2 * fTruncOdd d lam0 beta hbar omega q = lam0 ^ 2 * ∑ n ∈
      (Finset.range d).filter Odd,
        ((n : ℝ) + 1 / 2) * Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) := by
  simp_rw [fTruncOdd_def]; exact integral_sq_mul_sum_hermite_sq _ hlam beta hbar omega

private lemma hasDerivAt_csch {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt Real.csch (-Real.coth x * Real.csch x) x := by
  change HasDerivAt (fun t : ℝ ↦ Real.csch t) _ x; simp_rw [Real.csch_def]
  convert (Real.hasDerivAt_sinh x).inv (Real.sinh_ne_zero.mpr hx) using 1
  rw [Real.coth_def]; ring

private lemma half_coth_csch_pm_tanh_sech {s x : ℝ} (hs : s = 1 ∨ s = -1) (hx : x ≠ 0) :
    (1 / 8 : ℝ) * (Real.coth (x / 2) * Real.csch (x / 2) +
        s * (Real.tanh (x / 2) * Real.sech (x / 2))) =
      (1 / 2 : ℝ) * Real.exp (s * (x / 2)) * (Real.coth x - s / 2) * Real.csch x := by
  have hsh : Real.sinh (x / 2) ≠ 0 := Real.sinh_ne_zero.mpr (div_ne_zero hx two_ne_zero)
  have hch : Real.cosh (x / 2) ≠ 0 := (Real.cosh_pos _).ne'
  have hexp : Real.exp (s * (x / 2)) = Real.cosh (x / 2) + s * Real.sinh (x / 2) := by
    rcases hs with rfl | rfl
    · rw [one_mul, one_mul, ← Real.cosh_add_sinh]
    · rw [neg_one_mul, ← Real.cosh_sub_sinh]; ring
  rw [hexp, Real.coth_def, Real.coth_def, Real.tanh_eq_sinh_div_cosh, Real.csch_def, Real.csch_def,
    Real.sech_def, show Real.sinh x = 2 * Real.sinh (x / 2) * Real.cosh (x / 2) by
      simpa [two_mul] using Real.sinh_two_mul (x / 2),
    show Real.cosh x = Real.cosh (x / 2) ^ 2 + Real.sinh (x / 2) ^ 2 by
      simpa [two_mul] using Real.cosh_two_mul (x / 2)]
  field_simp [hsh, hch]; rcases hs with rfl | rfl <;> ring

private lemma sum_weighted_boltzmann_range_aux (u : Finset ℕ) (s : ℝ) (d : ℕ) {x : ℝ} (hx : x ≠ 0)
    (hsum : ∀ {y : ℝ}, y ≠ 0 → ∑ n ∈ u, Real.exp (-((n : ℝ) + 1 / 2) * y) =
      (1 / 2 : ℝ) * (Real.exp (s * y) - Real.exp (-((d : ℝ) - 1 / 2) * y)) * Real.csch y) :
    ∑ n ∈ u, ((n : ℝ) + 1 / 2) * Real.exp (-((n : ℝ) + 1 / 2) * x) =
      (1 / 2 : ℝ) * (Real.exp (s * x) * (Real.coth x - s) -
        Real.exp (-((d : ℝ) - 1 / 2) * x) * (Real.coth x + (d : ℝ) - 1 / 2)) * Real.csch x := by
  have hd : HasDerivAt (fun y : ℝ ↦ ∑ n ∈ u, Real.exp (-((n : ℝ) + 1 / 2) * y))
      (∑ n ∈ u, -((n : ℝ) + 1 / 2) * Real.exp (-((n : ℝ) + 1 / 2) * x)) x :=
    HasDerivAt.fun_sum fun n _ ↦ by
      convert ((hasDerivAt_id' x).const_mul (-((n : ℝ) + 1 / 2))).exp using 1; ring
  have heq : (fun y : ℝ ↦ (1 / 2 : ℝ) * (Real.exp (s * y) - Real.exp (-((d : ℝ) - 1 / 2) * y)) *
      Real.csch y) =ᶠ[𝓝 x] (fun y : ℝ ↦ ∑ n ∈ u, Real.exp (-((n : ℝ) + 1 / 2) * y)) :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds hx) fun y hy ↦ (hsum hy).symm
  have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp (s * y)) (s * Real.exp (s * x)) x := by
    convert ((hasDerivAt_id' x).const_mul s).exp using 1; ring
  have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-((d : ℝ) - 1 / 2) * y))
      (-((d : ℝ) - 1 / 2) * Real.exp (-((d : ℝ) - 1 / 2) * x)) x := by
    convert ((hasDerivAt_id' x).const_mul (-((d : ℝ) - 1 / 2))).exp using 1; ring
  have huniq := (hd.congr_of_eventuallyEq heq).unique
    (((h1.fun_sub h2).const_mul (1 / 2 : ℝ)).mul (hasDerivAt_csch hx))
  rw [show ∑ n ∈ u, ((n : ℝ) + 1 / 2) * Real.exp (-((n : ℝ) + 1 / 2) * x) =
      -(∑ n ∈ u, -((n : ℝ) + 1 / 2) * Real.exp (-((n : ℝ) + 1 / 2) * x)) from by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, huniq]; ring

/-- Derivative evaluation of `sum_even_boltzmann_range`. -/
theorem sum_even_weighted_boltzmann_range {d : ℕ} (hd : Even d) {x : ℝ} (hx : x ≠ 0) :
    ∑ n ∈ (Finset.range d).filter Even, ((n : ℝ) + 1 / 2) * Real.exp (-((n : ℝ) + 1 / 2) * x) =
      (1 / 2 : ℝ) * (Real.exp (x / 2) * (Real.coth x - 1 / 2) -
        Real.exp (-((d : ℝ) - 1 / 2) * x) * (Real.coth x + (d : ℝ) - 1 / 2)) * Real.csch x := by
  have h := sum_weighted_boltzmann_range_aux ((Finset.range d).filter Even) (1 / 2) d hx
    fun {y} hy ↦ by rw [sum_even_boltzmann_range hd hy, show (1 / 2 : ℝ) * y = y / 2 by ring]
  rw [h, show (1 / 2 : ℝ) * x = x / 2 by ring]

/-- Derivative evaluation of `sum_odd_boltzmann_range`. -/
theorem sum_odd_weighted_boltzmann_range {d : ℕ} (hd : Odd d) {x : ℝ} (hx : x ≠ 0) :
    ∑ n ∈ (Finset.range d).filter Odd, ((n : ℝ) + 1 / 2) * Real.exp (-((n : ℝ) + 1 / 2) * x) =
      (1 / 2 : ℝ) * (Real.exp (-(x / 2)) * (Real.coth x + 1 / 2) -
        Real.exp (-((d : ℝ) - 1 / 2) * x) * (Real.coth x + (d : ℝ) - 1 / 2)) * Real.csch x := by
  have h := sum_weighted_boltzmann_range_aux ((Finset.range d).filter Odd) (-(1 / 2)) d hx
    fun {y} hy ↦ by rw [sum_odd_boltzmann_range hd hy, show -(1 / 2 : ℝ) * y = -(y / 2) by ring]
  rw [h, show -(1 / 2 : ℝ) * x = -(x / 2) by ring, sub_neg_eq_add]

/-- Second-moment integral subtraction formula. -/
theorem integral_sq_mul_rhoTruncDiag_sub (d : ℕ) {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    ∫ q : ℝ, q ^ 2 * rhoTruncDiag d lam0 beta hbar omega q =
      if Even d then (∫ q : ℝ, q ^ 2 * rhoHoEvenDiag lam0 beta hbar omega q) -
          ∫ q : ℝ, q ^ 2 * fTruncEven d lam0 beta hbar omega q
      else (∫ q : ℝ, q ^ 2 * rhoHoOddDiag lam0 beta hbar omega q) -
          ∫ q : ℝ, q ^ 2 * fTruncOdd d lam0 beta hbar omega q := by
  rcases Nat.even_or_odd d with hd | hd
  · simp only [hd, ↓reduceIte]; simp_rw [rhoTruncDiag_even hd, mul_sub]
    exact integral_sub (integrable_sq_mul_rhoHoEvenDiag hlam hpos)
      (integrable_sq_mul_fTruncEven d _ _ _ _)
  · simp only [Nat.not_even_iff_odd.mpr hd, ↓reduceIte]; simp_rw [rhoTruncDiag_odd hd, mul_sub]
    exact integral_sub (integrable_sq_mul_rhoHoOddDiag hlam hpos)
      (integrable_sq_mul_fTruncOdd d _ _ _ _)

/-- Closed-form second-moment integral for the truncated oscillator, uniformly for even and
odd `d`. -/
theorem integral_sq_mul_rhoTruncDiag (d : ℕ) {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    ∫ q : ℝ, q ^ 2 * rhoTruncDiag d lam0 beta hbar omega q =
      (lam0 ^ 2 / 4 : ℝ) * Real.exp (-((d : ℝ) - 1 / 2) * (beta * hbar * omega)) *
        Real.csch (beta * hbar * omega) *
          (2 * (d : ℝ) + 2 * Real.coth (beta * hbar * omega) - 1) := by
  rw [integral_sq_mul_rhoTruncDiag_sub d hlam hpos]
  rcases Nat.even_or_odd d with hd | hd
  · simp only [hd, ↓reduceIte]
    have htrig := half_coth_csch_pm_tanh_sech (Or.inl rfl) hpos.ne' (x := beta * hbar * omega)
    simp only [one_mul] at htrig
    rw [integral_sq_mul_rhoHoEvenDiag hlam hpos, integral_sq_mul_fTruncEven d hlam,
      sum_even_weighted_boltzmann_range hd hpos.ne',
      show ∀ a : ℝ, lam0 ^ 2 / 8 * a = lam0 ^ 2 * ((1 / 8 : ℝ) * a) from fun _ ↦ by ring,
      htrig]; ring
  · simp only [Nat.not_even_iff_odd.mpr hd, ↓reduceIte]
    have htrig := half_coth_csch_pm_tanh_sech (Or.inr rfl) hpos.ne' (x := beta * hbar * omega)
    rw [show Real.exp (-1 * (beta * hbar * omega / 2)) = Real.exp (-(beta * hbar * omega / 2))
      from by congr 1; ring] at htrig
    rw [integral_sq_mul_rhoHoOddDiag hlam hpos, integral_sq_mul_fTruncOdd d hlam,
      sum_odd_weighted_boltzmann_range hd hpos.ne',
      show ∀ a b : ℝ, lam0 ^ 2 / 8 * (a - b) = lam0 ^ 2 * ((1 / 8 : ℝ) * (a + -1 * b)) from
        fun _ _ ↦ by ring, htrig]; ring

/-- Counterexample to the Appendix 5.2 prose slip: for even `d ≥ 2`, adding rather than
subtracting the lower-level even integral strictly differs from the Appendix 5.2 closed form. -/
theorem integral_sq_mul_rhoHoEvenDiag_add_fTruncEven_ne {d : ℕ} (hd : Even d) (hd2 : 2 ≤ d)
    {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0) (hpos : 0 < beta * hbar * omega) :
    (∫ q : ℝ, q ^ 2 * rhoHoEvenDiag lam0 beta hbar omega q) +
        ∫ q : ℝ, q ^ 2 * fTruncEven d lam0 beta hbar omega q ≠
      (lam0 ^ 2 / 4 : ℝ) * Real.exp (-((d : ℝ) - 1 / 2) * (beta * hbar * omega)) *
        Real.csch (beta * hbar * omega) *
          (2 * (d : ℝ) + 2 * Real.coth (beta * hbar * omega) - 1) := by
  have hsub := integral_sq_mul_rhoTruncDiag_sub d hlam hpos
  simp only [hd, ↓reduceIte] at hsub
  rw [integral_sq_mul_rhoTruncDiag d hlam hpos] at hsub
  have hmem : 0 ∈ (Finset.range d).filter Even :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Even.zero⟩
  have hle : (((0 : ℕ) : ℝ) + 1 / 2) * Real.exp (-(((0 : ℕ) : ℝ) + 1 / 2) * (beta * hbar * omega)) ≤
      ∑ n ∈ (Finset.range d).filter Even,
        ((n : ℝ) + 1 / 2) * Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) :=
    Finset.single_le_sum (f := fun n : ℕ ↦
      ((n : ℝ) + 1 / 2) * Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)))
      (fun _ _ ↦ by positivity) hmem
  have hf_pos : 0 < ∫ q : ℝ, q ^ 2 * fTruncEven d lam0 beta hbar omega q := by
    rw [integral_sq_mul_fTruncEven d hlam]
    exact mul_pos (sq_pos_of_pos hlam) (lt_of_lt_of_le (by positivity) hle)
  intro hadd
  linarith

/-- Counterexample to the Appendix 5.2 prose slip: for odd `d ≥ 2`, adding rather than
subtracting the lower-level odd integral strictly differs from the Appendix 5.2 closed form. -/
theorem integral_sq_mul_rhoHoOddDiag_add_fTruncOdd_ne {d : ℕ} (hd : Odd d) (hd2 : 2 ≤ d)
    {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0) (hpos : 0 < beta * hbar * omega) :
    (∫ q : ℝ, q ^ 2 * rhoHoOddDiag lam0 beta hbar omega q) +
        ∫ q : ℝ, q ^ 2 * fTruncOdd d lam0 beta hbar omega q ≠
      (lam0 ^ 2 / 4 : ℝ) * Real.exp (-((d : ℝ) - 1 / 2) * (beta * hbar * omega)) *
        Real.csch (beta * hbar * omega) *
          (2 * (d : ℝ) + 2 * Real.coth (beta * hbar * omega) - 1) := by
  have hsub := integral_sq_mul_rhoTruncDiag_sub d hlam hpos
  simp only [Nat.not_even_iff_odd.mpr hd, ↓reduceIte] at hsub
  rw [integral_sq_mul_rhoTruncDiag d hlam hpos] at hsub
  have hmem : 1 ∈ (Finset.range d).filter Odd :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), odd_one⟩
  have hle : (((1 : ℕ) : ℝ) + 1 / 2) * Real.exp (-(((1 : ℕ) : ℝ) + 1 / 2) * (beta * hbar * omega)) ≤
      ∑ n ∈ (Finset.range d).filter Odd,
        ((n : ℝ) + 1 / 2) * Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)) :=
    Finset.single_le_sum (f := fun n : ℕ ↦
      ((n : ℝ) + 1 / 2) * Real.exp (-((n : ℝ) + 1 / 2) * (beta * hbar * omega)))
      (fun _ _ ↦ by positivity) hmem
  have hf_pos : 0 < ∫ q : ℝ, q ^ 2 * fTruncOdd d lam0 beta hbar omega q := by
    rw [integral_sq_mul_fTruncOdd d hlam]
    exact mul_pos (sq_pos_of_pos hlam) (lt_of_lt_of_le (by positivity) hle)
  intro hadd
  linarith

/-- Thermal second moment $(Q^2)_d = Z_d(\beta)^{-1}
\int_{-\infty}^{\infty} q^2 \varrho_d(q; \beta)\,dq$ for the truncated oscillator. -/
def thermalSecondMomentTrunc (d : ℕ) (lam0 beta hbar omega : ℝ) : ℝ :=
  (zTrunc d beta hbar omega)⁻¹ * ∫ q : ℝ, q ^ 2 * rhoTruncDiag d lam0 beta hbar omega q

/-- Definitional unfolding of `thermalSecondMomentTrunc`. -/
theorem thermalSecondMomentTrunc_def (d : ℕ) (lam0 beta hbar omega : ℝ) :
    thermalSecondMomentTrunc d lam0 beta hbar omega = (zTrunc d beta hbar omega)⁻¹ *
      ∫ q : ℝ, q ^ 2 * rhoTruncDiag d lam0 beta hbar omega q := by rfl

/-- Thermal mean square deviation $((\Delta Q)_d)^2 = (Q^2)_d - (Q)_d^2$. -/
def thermalMeanSqDevTrunc (d : ℕ) (lam0 beta hbar omega : ℝ) : ℝ :=
  thermalSecondMomentTrunc d lam0 beta hbar omega -
    thermalMeanPositionTrunc d lam0 beta hbar omega ^ 2

/-- Definitional unfolding of `thermalMeanSqDevTrunc`. -/
theorem thermalMeanSqDevTrunc_def (d : ℕ) (lam0 beta hbar omega : ℝ) :
    thermalMeanSqDevTrunc d lam0 beta hbar omega = thermalSecondMomentTrunc d lam0 beta hbar omega -
      thermalMeanPositionTrunc d lam0 beta hbar omega ^ 2 := by rfl

/-- Squared thermally induced quantum of length $L_d^2 = 2 ((\Delta Q)_d)^2$. -/
def truncThermalLengthSq (d : ℕ) (lam0 beta hbar omega : ℝ) : ℝ :=
  2 * thermalMeanSqDevTrunc d lam0 beta hbar omega

/-- Definitional unfolding of `truncThermalLengthSq`. -/
theorem truncThermalLengthSq_def (d : ℕ) (lam0 beta hbar omega : ℝ) :
    truncThermalLengthSq d lam0 beta hbar omega =
      2 * thermalMeanSqDevTrunc d lam0 beta hbar omega := by rfl

/-- Hyperbolic evaluation $(Q^2)_d = \frac{\lambda_0^2}{2}[2d - 1 + 2\coth(\beta\hbar\omega)]$. -/
theorem thermalSecondMomentTrunc_eq_coth (d : ℕ) {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    thermalSecondMomentTrunc d lam0 beta hbar omega =
      (lam0 ^ 2 / 2 : ℝ) * (2 * (d : ℝ) - 1 + 2 * Real.coth (beta * hbar * omega)) := by
  rw [thermalSecondMomentTrunc_def, integral_sq_mul_rhoTruncDiag d hlam hpos, zTrunc_eq d hpos]
  field_simp [(Real.exp_pos (-((d : ℝ) - 1 / 2) * (beta * hbar * omega))).ne',
    csch_ne_zero_of_pos hpos]; ring

/-- Thermal-width evaluation $(Q^2)_d = [\lambda(2\beta)]^2 + \lambda_0^2(d - 1/2)$. -/
theorem thermalSecondMomentTrunc_eq (d : ℕ) {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    thermalSecondMomentTrunc d lam0 beta hbar omega =
      thermalLengthScale lam0 (2 * beta) hbar omega ^ 2 + lam0 ^ 2 * ((d : ℝ) - 1 / 2) := by
  have hpos2 : 0 < (2 * beta) * hbar * omega := by
    rw [mul_assoc, mul_assoc]; exact mul_pos two_pos (by rwa [← mul_assoc])
  rw [thermalSecondMomentTrunc_eq_coth d hlam hpos, thermalLengthScale_sq hpos2,
    show (2 * beta) * hbar * omega / 2 = beta * hbar * omega by ring]; ring

/-- Equality $((\Delta Q)_d)^2 = (Q^2)_d$ from vanishing of the first moment. -/
theorem thermalMeanSqDevTrunc_eq_secondMoment (d : ℕ) (lam0 beta hbar omega : ℝ) :
    thermalMeanSqDevTrunc d lam0 beta hbar omega =
      thermalSecondMomentTrunc d lam0 beta hbar omega := by
  rw [thermalMeanSqDevTrunc_def, thermalMeanPositionTrunc_eq_zero]; ring

/-- Hyperbolic evaluation $((\Delta Q)_d)^2 =
\frac{\lambda_0^2}{2}[2d - 1 + 2\coth(\beta\hbar\omega)]$. -/
theorem thermalMeanSqDevTrunc_eq_coth (d : ℕ) {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    thermalMeanSqDevTrunc d lam0 beta hbar omega =
      (lam0 ^ 2 / 2 : ℝ) * (2 * (d : ℝ) - 1 + 2 * Real.coth (beta * hbar * omega)) :=
  (thermalMeanSqDevTrunc_eq_secondMoment d _ _ _ _).trans
    (thermalSecondMomentTrunc_eq_coth d hlam hpos)

/-- Thermal-width evaluation $((\Delta Q)_d)^2 =
[\lambda(2\beta)]^2 + \lambda_0^2(d - 1/2)$. -/
theorem thermalMeanSqDevTrunc_eq (d : ℕ) {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    thermalMeanSqDevTrunc d lam0 beta hbar omega =
      thermalLengthScale lam0 (2 * beta) hbar omega ^ 2 + lam0 ^ 2 * ((d : ℝ) - 1 / 2) :=
  (thermalMeanSqDevTrunc_eq_secondMoment d _ _ _ _).trans (thermalSecondMomentTrunc_eq d hlam hpos)

/-- Induced squared quantum of length $L_d^2 = 2[\lambda(2\beta)]^2 + \lambda_0^2(2d - 1)$. -/
theorem truncThermalLengthSq_eq (d : ℕ) {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) :
    truncThermalLengthSq d lam0 beta hbar omega =
      2 * thermalLengthScale lam0 (2 * beta) hbar omega ^ 2 + lam0 ^ 2 * (2 * (d : ℝ) - 1) := by
  rw [truncThermalLengthSq_def, thermalMeanSqDevTrunc_eq d hlam hpos]; ring

/-- Positivity of `truncThermalLengthSq`. -/
theorem truncThermalLengthSq_pos (d : ℕ) {lam0 beta hbar omega : ℝ} (hlam : 0 < lam0)
    (hpos : 0 < beta * hbar * omega) : 0 < truncThermalLengthSq d lam0 beta hbar omega := by
  rw [truncThermalLengthSq_def, thermalMeanSqDevTrunc_eq_coth d hlam hpos]
  have hc := Real.one_lt_coth_of_pos hpos; have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  exact mul_pos two_pos (mul_pos (div_pos (sq_pos_of_pos hlam) two_pos) (by linarith))

/-- Zero-temperature limit $\lim_{\beta \to \infty} ((\Delta Q)_d)^2 = \lambda_0^2(d + 1/2)$. -/
theorem tendsto_thermalMeanSqDevTrunc_atTop (d : ℕ) {lam0 hbar omega : ℝ} (hlam : 0 < lam0)
    (hho : 0 < hbar * omega) :
    Tendsto (fun beta : ℝ ↦ thermalMeanSqDevTrunc d lam0 beta hbar omega)
      atTop (𝓝 (lam0 ^ 2 * ((d : ℝ) + 1 / 2))) := by
  have hlim2 : Tendsto (fun beta : ℝ ↦
      thermalLengthScale lam0 (2 * beta) hbar omega ^ 2 + lam0 ^ 2 * ((d : ℝ) - 1 / 2))
      atTop (𝓝 (lam0 ^ 2 + lam0 ^ 2 * ((d : ℝ) - 1 / 2))) :=
    (((tendsto_thermalLengthScale_atTop hho).comp
      (Tendsto.const_mul_atTop two_pos tendsto_id)).pow 2).add tendsto_const_nhds
  rw [show lam0 ^ 2 + lam0 ^ 2 * ((d : ℝ) - 1 / 2) = lam0 ^ 2 * ((d : ℝ) + 1 / 2) by ring]
    at hlim2
  exact hlim2.congr' (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun beta hbeta ↦
    (thermalMeanSqDevTrunc_eq d hlam (by rw [mul_assoc]; exact mul_pos hbeta hho)).symm)

/-! ### 2. Quantum Statistical Trace and Joint Self-Duality Witnesses -/

/-- Quantum Boltzmann statistical trace identity for truncated $Q^2$:
$\sum_{n=0}^{\infty} e^{-(d+2n+1/2)\beta\hbar\omega} \langle d+2n | Q^2 | d+2n \rangle =
\int_{-\infty}^{\infty} q^2 \varrho_d(q; \beta)\,dq$. -/
theorem hasSum_boltzmann_mul_inner_positionSqOp_trunc (d : ℕ) {lam0 beta hbar omega : ℝ}
    (hlam : 0 < lam0) (hpos : 0 < beta * hbar * omega) :
    HasSum (fun n : ℕ ↦
        ((Real.exp (-(((d + 2 * n : ℕ) : ℝ) + 1 / 2) * (beta * hbar * omega)) : ℝ) : ℂ) *
          ⟪scaledHermiteEigenstate lam0 hlam (d + 2 * n),
            positionSqOp ⟨scaledHermiteEigenstate lam0 hlam (d + 2 * n),
              scaledHermiteEigenstate_mem_positionSqOp_domain hlam (d + 2 * n)⟩⟫_ℂ)
      ((∫ q : ℝ, q ^ 2 * rhoTruncDiag d lam0 beta hbar omega q : ℝ) : ℂ) := by
  set x : ℝ := beta * hbar * omega
  let F : ℕ → ℝ → ℝ := fun n q ↦
    Real.exp (-(((d + 2 * n : ℕ) : ℝ) + 1 / 2) * x) *
      (q ^ 2 * scaledHermiteFunction lam0 (d + 2 * n) q ^ 2)
  have hF_int : ∀ n : ℕ, Integrable (F n) := fun n ↦
    (integrable_sq_mul_scaledHermiteFunction_sq lam0 (d + 2 * n)).const_mul _
  have hF_norm_sum : Summable fun n : ℕ ↦ ∫ q : ℝ, ‖F n q‖ := by
    have hx2 : 0 < x / 2 := half_pos hpos
    refine (((summable_boltzmann_step2 (d := d) hx2).mul_left (2 / x)).mul_right
      (lam0 ^ 2)).of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hnorm : (fun q : ℝ ↦ ‖F n q‖) = F n := by
      ext q
      dsimp only [F]
      rw [Real.norm_of_nonneg (by positivity)]
    rw [hnorm]
    change (∫ q : ℝ, Real.exp (-(((d + 2 * n : ℕ) : ℝ) + 1 / 2) * x) *
        (q ^ 2 * scaledHermiteFunction lam0 (d + 2 * n) q ^ 2)) ≤
      (2 / x * Real.exp (-(((d + 2 * n : ℕ) : ℝ) + 1 / 2) * (x / 2))) * lam0 ^ 2
    rw [integral_const_mul, integral_sq_mul_scaledHermiteFunction_sq hlam (d + 2 * n)]
    have hpoly := exp_poly_bound 1 (u := (((d + 2 * n : ℕ) : ℝ) + 1 / 2) * (x / 2))
      (by positivity)
    simp only [pow_one, Nat.factorial_one, Nat.cast_one] at hpoly
    have hbd : (((d + 2 * n : ℕ) : ℝ) + 1 / 2) *
        Real.exp (-((((d + 2 * n : ℕ) : ℝ) + 1 / 2) * (x / 2))) ≤ 2 / x := by
      rw [le_div_iff₀ hpos, show (((d + 2 * n : ℕ) : ℝ) + 1 / 2) *
          Real.exp (-((((d + 2 * n : ℕ) : ℝ) + 1 / 2) * (x / 2))) * x =
        2 * ((((d + 2 * n : ℕ) : ℝ) + 1 / 2) * (x / 2) *
          Real.exp (-((((d + 2 * n : ℕ) : ℝ) + 1 / 2) * (x / 2)))) by ring]
      linarith
    have hexp : Real.exp (-(((d + 2 * n : ℕ) : ℝ) + 1 / 2) * x) =
        Real.exp (-((((d + 2 * n : ℕ) : ℝ) + 1 / 2) * (x / 2))) *
          Real.exp (-(((d + 2 * n : ℕ) : ℝ) + 1 / 2) * (x / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-(((d + 2 * n : ℕ) : ℝ) + 1 / 2) * x) *
          ((((d + 2 * n : ℕ) : ℝ) + 1 / 2) * lam0 ^ 2)
        = ((((d + 2 * n : ℕ) : ℝ) + 1 / 2) *
            Real.exp (-((((d + 2 * n : ℕ) : ℝ) + 1 / 2) * (x / 2)))) *
            Real.exp (-(((d + 2 * n : ℕ) : ℝ) + 1 / 2) * (x / 2)) * lam0 ^ 2 := by
          rw [hexp]; ring
      _ ≤ (2 / x) * Real.exp (-(((d + 2 * n : ℕ) : ℝ) + 1 / 2) * (x / 2)) * lam0 ^ 2 := by
          gcongr
  have hF_point : (fun q : ℝ ↦ ∑' n : ℕ, F n q) =
      fun q : ℝ ↦ q ^ 2 * rhoTruncDiag d lam0 beta hbar omega q := by
    ext q
    exact ((hasSum_rhoTruncDiag d hlam hpos q).mul_left (q ^ 2) |>.congr_fun
      fun n ↦ by dsimp only [F, x]; ring).tsum_eq
  have hR : HasSum (fun n : ℕ ↦ ∫ q : ℝ, F n q)
      (∫ q : ℝ, q ^ 2 * rhoTruncDiag d lam0 beta hbar omega q) := by
    simpa only [hF_point] using hasSum_integral_of_summable_integral_norm hF_int hF_norm_sum
  refine (Complex.ofRealCLM.hasSum hR).congr_fun fun n ↦ ?_
  dsimp only [F, x, Complex.ofRealCLM_apply]
  rw [integral_const_mul, integral_sq_mul_scaledHermiteFunction_sq hlam (d + 2 * n),
    Complex.ofReal_mul, inner_positionSqOp_eigenstate hlam (d + 2 * n)]
  push_cast; ring

/-- Quantum statistical trace representation of the truncated thermal second moment:
$(Q^2)_d = Z_d(\beta)^{-1} \sum_{n=0}^{\infty}
e^{-(d+2n+1/2)\beta\hbar\omega} \langle d+2n | Q^2 | d+2n \rangle$. -/
theorem thermalSecondMomentTrunc_eq_tsum_inner_positionSqOp (d : ℕ) {lam0 beta hbar omega : ℝ}
    (hlam : 0 < lam0) (hpos : 0 < beta * hbar * omega) :
    ((thermalSecondMomentTrunc d lam0 beta hbar omega : ℝ) : ℂ) =
      ((zTrunc d beta hbar omega : ℝ) : ℂ)⁻¹ *
        ∑' n : ℕ,
          ((Real.exp (-(((d + 2 * n : ℕ) : ℝ) + 1 / 2) * (beta * hbar * omega)) : ℝ) : ℂ) *
            ⟪scaledHermiteEigenstate lam0 hlam (d + 2 * n),
              positionSqOp ⟨scaledHermiteEigenstate lam0 hlam (d + 2 * n),
                scaledHermiteEigenstate_mem_positionSqOp_domain hlam (d + 2 * n)⟩⟫_ℂ := by
  rw [thermalSecondMomentTrunc_def, Complex.ofReal_mul, Complex.ofReal_inv,
    (hasSum_boltzmann_mul_inner_positionSqOp_trunc d hlam hpos).tsum_eq]

/-- Non-vacuity witness for path-sum propagator summability, self-duality on `ℤ`, and UV
suppression `G_{(L)} ≤ G_{(L=0)}` on `ℕ`. -/
theorem dualPropagatorSum_nonvacuous :
    let m : ℝ := 1
    let L : ℝ := 2
    let S : ℤ → ℝ := fun n ↦ L * Real.exp (n : ℝ)
    let σ : ℤ ≃ ℤ := Equiv.neg ℤ
    let S' : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
    (∀ n : ℤ, 0 < S n) ∧
      (∀ n : ℤ, S (σ n) = dualityDualAction L (S n)) ∧
      Summable (fun n : ℤ ↦ dualActionWeight m L (S n)) ∧
      dualPropagatorSum m L (fun n : ℤ ↦ dualityDualAction L (S n)) = dualPropagatorSum m L S ∧
      0 < dualPropagatorSum m L S ∧
      (∀ n : ℕ, 0 < S' n) ∧
      Summable (fun n : ℕ ↦ dualActionWeight m L (S' n)) ∧
      Summable (fun n : ℕ ↦ freeActionWeight m (S' n)) ∧
      0 < dualPropagatorSum m L S' ∧
      dualPropagatorSum m L S' ≤ freePropagatorSum m S' := by
  intro m L S σ S'
  have hS_pos : ∀ n : ℤ, 0 < S n := fun n ↦ mul_pos (by norm_num) (Real.exp_pos _)
  have hσ : ∀ n : ℤ, S (σ n) = dualityDualAction L (S n) := fun n ↦ by
    dsimp only [S, σ, L]
    rw [dualityDualAction_def, Equiv.neg_apply, Int.cast_neg, Real.exp_neg]
    field_simp [(Real.exp_pos (n : ℝ)).ne']
  have hgeom2 : Summable fun n : ℕ ↦ Real.exp (-2) * (Real.exp (-2)) ^ n :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left _
  have hnat : Summable fun n : ℕ ↦ dualActionWeight m L (S (n : ℤ)) := by
    refine hgeom2.of_nonneg_of_le (fun n ↦ (dualActionWeight_pos m L (S (n : ℤ))).le) fun n ↦ ?_
    rw [dualActionWeight_def]
    dsimp only [m, L, S]
    rw [Int.cast_natCast, ← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hexp_le : (n : ℝ) + 1 ≤ Real.exp (n : ℝ) := Real.add_one_le_exp (n : ℝ)
    have hpos_div : 0 ≤ (2 : ℝ) ^ 2 / (2 * Real.exp (n : ℝ)) := by positivity
    linarith
  have hneg : Summable fun n : ℕ ↦ dualActionWeight m L (S (-(n : ℤ))) := by
    refine hnat.congr fun n ↦ ?_
    change dualActionWeight m L (S (n : ℤ)) = dualActionWeight m L (S (σ (n : ℤ)))
    rw [hσ (n : ℤ), dualActionWeight_invariant m (by norm_num : L ≠ 0) (hS_pos (n : ℤ)).ne']
  have hd_int : Summable fun n : ℤ ↦ dualActionWeight m L (S n) :=
    summable_int_iff_summable_nat_and_neg.mpr ⟨hnat, hneg⟩
  have hS'_pos : ∀ n : ℕ, 0 < S' n := fun n ↦ by dsimp only [S']; positivity
  have hf_nat : Summable fun n : ℕ ↦ freeActionWeight m (S' n) := by
    have hgeom1 : Summable fun n : ℕ ↦ Real.exp (-1) * (Real.exp (-1)) ^ n :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left _
    refine hgeom1.congr fun n ↦ ?_
    rw [freeActionWeight_def]
    dsimp only [m, S']
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; ring
  have hd_nat : Summable fun n : ℕ ↦ dualActionWeight m L (S' n) :=
    hf_nat.of_nonneg_of_le (fun n ↦ (dualActionWeight_pos m L (S' n)).le)
      fun n ↦ dualActionWeight_le_freeActionWeight (by norm_num) (hS'_pos n)
  refine ⟨hS_pos, hσ, hd_int, dualPropagatorSum_comp_duality_of_equiv m L σ hσ, ?_,
    hS'_pos, hd_nat, hf_nat, ?_,
    dualPropagatorSum_le_freePropagatorSum L (by norm_num) hS'_pos hd_nat hf_nat⟩
  · rw [dualPropagatorSum_def]
    exact hd_int.tsum_pos (fun n ↦ (dualActionWeight_pos m L (S n)).le) 0
      (dualActionWeight_pos m L (S 0))
  · rw [dualPropagatorSum_def]
    exact hd_nat.tsum_pos (fun n ↦ (dualActionWeight_pos m L (S' n)).le) 0
      (dualActionWeight_pos m L (S' 0))

private lemma coth_two_mul {y : ℝ} (hy : y ≠ 0) :
    Real.coth (2 * y) = (Real.coth y + (Real.coth y)⁻¹) / 2 := by
  rw [Real.coth_def, Real.cosh_two_mul, Real.sinh_two_mul, Real.coth_def]
  field_simp [Real.sinh_ne_zero.mpr hy, (Real.cosh_pos y).ne']

/-- End-to-end joint physical witness connecting `comptonFrequency`, `betaHo`,
`isDensityOperator_rhoTruncOp`, `thermalMeanSqDevHo_betaHo_eq`, `thermalMeanSqDevTrunc_eq`,
`dualMass` hierarchy, `areaOp`, `entropyOp`, and `dualAreaBoltzmannWeight`. -/
theorem thermality_selfDuality_joint_witness :
    ∃ (hbar m omega M_P L kB c G A_BH : ℝ) (d : ℕ)
      (hlam : 0 < oscillatorLengthScale hbar m omega),
      0 < hbar ∧ 0 < m ∧ 0 < omega ∧ omega = comptonFrequency m c hbar ∧
        oscillatorLengthScale hbar m omega < L ∧
        0 < M_P ∧ m < M_P ∧ M_P < dualMass M_P m ∧
        0 < kB ∧ 0 < c ∧ 0 < G ∧ 0 < A_BH ∧ d = 2 ∧
        let lam0 := oscillatorLengthScale hbar m omega
        let beta := betaHo L lam0 hbar omega
        0 < beta ∧
        (((zTrunc d beta hbar omega : ℝ) : ℂ)⁻¹ •
          rhoTruncOp d lam0 hlam beta hbar omega).IsDensityOperator ∧
        thermalMeanSqDevHo lam0 beta hbar omega = (1 / 2 : ℝ) * L ^ 2 ∧
        thermalMeanSqDevTrunc d lam0 beta hbar omega =
          thermalLengthScale lam0 (2 * beta) hbar omega ^ 2 + lam0 ^ 2 * ((d : ℝ) - 1 / 2) ∧
        thermalMeanSqDevTrunc d lam0 beta hbar omega = 29 / 8 ∧
        dualMass M_P m = 4 ∧ dualAreaBoltzmannWeight L A_BH 0 < 1 ∧
        areaOp lam0 L hlam (scaledHermiteEigenstate lam0 hlam 0) =
          (8 : ℂ) • scaledHermiteEigenstate lam0 hlam 0 ∧
        entropyOp lam0 kB c hbar G L hlam (scaledHermiteEigenstate lam0 hlam 0) =
          (2 : ℂ) • scaledHermiteEigenstate lam0 hlam 0 := by
  have hlam := oscillatorLengthScale_pos one_pos one_pos one_pos
  have h1 : oscillatorLengthScale 1 1 1 = 1 := by rw [oscillatorLengthScale_def]; norm_num
  have hlt : oscillatorLengthScale 1 1 1 < 2 := by rw [h1]; norm_num
  have hho : (0 : ℝ) < 1 * 1 := by norm_num
  have hbeta := betaHo_pos hlam hlt hho
  have hpos : 0 < betaHo 2 (oscillatorLengthScale 1 1 1) 1 1 * 1 * 1 := by simpa using hbeta
  refine ⟨1, 1, 1, 2, 2, 1, 1, 1, 1, 2, hlam, one_pos, one_pos, one_pos,
    by rw [comptonFrequency_def]; norm_num, hlt, by norm_num, by norm_num,
    by rw [dualMass_def]; norm_num, one_pos, one_pos, one_pos, one_pos, rfl, hbeta,
    isDensityOperator_rhoTruncOp 2 hlam hpos, thermalMeanSqDevHo_betaHo_eq hlam hlt hho,
    thermalMeanSqDevTrunc_eq 2 hlam hpos, ?_, by rw [dualMass_def]; norm_num,
    dualAreaBoltzmannWeight_lt_one (by norm_num) one_pos 0,
    by rw [areaOp_apply_eigenstate, dualAreaLevel_def]; norm_num,
    by rw [entropyOp_apply_eigenstate, dualEntropyLevel_def, bekensteinConstant_def,
      dualAreaLevel_def]; norm_num⟩
  have harg : betaHo 2 (oscillatorLengthScale 1 1 1) 1 1 * 1 * 1 = 2 * Real.arcoth 4 := by
    rw [betaHo_def, h1]; norm_num
  rw [thermalMeanSqDevTrunc_eq_coth 2 hlam hpos, harg,
    coth_two_mul (Real.arcoth_pos (by norm_num)).ne', Real.coth_arcoth (by norm_num), h1]; norm_num

end Papers.arxiv_2306_02695

end
