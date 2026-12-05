module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Kelbert, Harold A. Moreno-Franco,
   Nikolai P. Pogorelov, "Optimal Risk Policies and Periodic Dividend Strategies for an Insurance
   Company" (arXiv: "An Optimal Periodic Dividend and Risk Control Problem for an Insurance
   Company"), arXiv:2312.17131v1, https://arxiv.org/abs/2312.17131. Copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_17131.NonCheapHighMargin
public import Papers.arxiv_2312_17131.PiecewiseSmoothFit
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Low-Margin Non-Cheap Reinsurance in the High-Intensity Regime

This module formalizes the high-intensity regime (`\gamma > \gamma_1`, where `x_\gamma = \bar{x} <
b_\gamma`) of Subsection 3.1.2 (`\eta < \mu < 2\eta`) of Kelbert, Moreno-Franco, and Pogorelov,
*Optimal Risk Policies and Periodic Dividend Strategies for an Insurance Company*
(`arXiv:2312.17131v1`), under standard Lean axioms.

## Main declarations

* `c21Coeff`, `c22Coeff`, `xBarThreshold`, `k21Coeff`, `a1Coeff`, `a2Coeff`, `h2Func`,
  `lowMarginM`, `c23Coeff`: closed-form parameters, maximum-retention threshold `\bar{x}`, and
  homogeneous basis function `h_2` (`\eqref{c3}`–`\eqref{c5}`).
* `eqxoParam`, `eqxoParamInv`, `lowMarginLeftBranch`, `eqxoFunc`, `eqxoInv`: shift-parametrized
  diffeomorphism `\eqxo`, its global inverse `\eqxo^{-1}`, and the nonlinear ODE branch solving
  `-(\mu^2 (v')^2)/(2\sigma^2 v'') + (\eta - \mu) v' - \delta v = 0` (`\eqref{eq11.0}`,
  `\eqref{c1}`).
* `lowMarginHighGammaSol`, `pr2`, `rem_c5_2`: piecewise `C^2` fixed-barrier NLPDS solution
  `v_{\gamma, b}` for `b > \bar{x}` (Proposition 3.5) and concavity/retention properties on
  `(0, \bar{x})` (Remark 3.6).
* `g2Func`, `g2Inv`, `l3`: monotonicity, boundary limits, and inverse of `g_2 = h_2 / h'_2`
  (Lemma 3.7).
* `gamma1Threshold`, `lowMarginBarrierHigh`, `T2`: critical Poisson intensity `\gamma_1`, optimal
  dividend barrier `b_\gamma = \bar{x} + g_2^{-1}(f_1(\gamma))`, and full HJB/NLPDS solution for
  `\gamma > \gamma_1` (Proposition 3.8).

## Source correspondence

* `OPR_one_barrier_claims_12_12_23.tex`: Sub-subsection
  `\ref{small1}` (lines 514–625) and Appendix `\ref{proof2}` (lines 1174–1337), covering
  Proposition `\ref{pr2}`, Remark `\eqref{c5.2}`, Lemma `\ref{l3}`, and Proposition `\ref{T2}`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Set Real
open scoped Topology

namespace Papers.arxiv_2312_17131

private lemma hasDerivAt_exp_mul (a x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (a * t)) (a * Real.exp (a * x)) x := by
  simpa [mul_comm] using ((hasDerivAt_id' x).const_mul a).exp
private lemma hasDerivAt_exp_sub (a b x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (a * (t - b))) (a * Real.exp (a * (x - b))) x := by
  simpa [mul_comm] using (((hasDerivAt_id' x).sub_const b).const_mul a).exp
private lemma hasDerivAt_exp_add (a b x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (a * (t + b))) (a * Real.exp (a * (x + b))) x := by
  simpa [mul_comm] using (((hasDerivAt_id' x).add_const b).const_mul a).exp

/-! ### Part 1: Parameters, Threshold `\bar{x}`, and Basis Function `h_2` -/

/-- Coefficient `c_{2,1} = \bar{\eta}(\mu - \eta) / (1 + \delta \bar{\eta})` (`\eqref{c4}`). -/
def c21Coeff (δ σ μ η : ℝ) : ℝ := etaBar σ μ * (μ - η) / (1 + δ * etaBar σ μ)
/-- Definitional unfolding lemma for `c21Coeff`. -/
theorem c21Coeff_def :
    c21Coeff = fun δ σ μ η ↦ etaBar σ μ * (μ - η) / (1 + δ * etaBar σ μ) := by rfl
@[simp, grind =] theorem c21Coeff_apply (δ σ μ η : ℝ) :
    c21Coeff δ σ μ η = etaBar σ μ * (μ - η) / (1 + δ * etaBar σ μ) := by rfl
/-- Positivity of `c21Coeff` for `\eta < \mu`. -/
theorem c21Coeff_pos {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η < μ) :
    0 < c21Coeff δ σ μ η := by
  have hηb := etaBar_pos hσ (hη.trans hημ); have hsub : 0 < μ - η := sub_pos.mpr hημ
  rw [c21Coeff_apply]; positivity

/-- Coefficient `c_{2,2} = (\delta \bar{\eta} \mu + 2\eta - \mu) / (2\delta \bar{\eta}(\mu - \eta))`
(`\eqref{c4}`). -/
def c22Coeff (δ σ μ η : ℝ) : ℝ :=
  (δ * etaBar σ μ * μ + 2 * η - μ) / (2 * δ * etaBar σ μ * (μ - η))
/-- Definitional unfolding lemma for `c22Coeff`. -/
theorem c22Coeff_def : c22Coeff = fun δ σ μ η ↦
    (δ * etaBar σ μ * μ + 2 * η - μ) / (2 * δ * etaBar σ μ * (μ - η)) := by rfl
@[simp, grind =] theorem c22Coeff_apply (δ σ μ η : ℝ) : c22Coeff δ σ μ η =
    (δ * etaBar σ μ * μ + 2 * η - μ) / (2 * δ * etaBar σ μ * (μ - η)) := by rfl
/-- Algebraic identity for `c_{2,2} - 1`. -/
theorem c22Coeff_sub_one {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η < μ) :
    c22Coeff δ σ μ η - 1 =
      (2 * η - μ) * (1 + δ * etaBar σ μ) / (2 * δ * etaBar σ μ * (μ - η)) := by
  have hηb := etaBar_pos hσ (hη.trans hημ)
  rw [c22Coeff_apply]; field_simp [hδ.ne', hηb.ne', (sub_pos.mpr hημ).ne']; ring
/-- Strict inequality `1 < c_{2,2}` in the low-margin regime `\eta < \mu < 2\eta`. -/
theorem one_lt_c22Coeff {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η < μ)
    (hμ2η : μ < 2 * η) : 1 < c22Coeff δ σ μ η := by
  have hηb := etaBar_pos hσ (hη.trans hημ)
  have h1 : 0 < 2 * η - μ := sub_pos.mpr hμ2η; have h2 : 0 < μ - η := sub_pos.mpr hημ
  linarith [c22Coeff_sub_one hδ hσ hη hημ,
    show 0 < (2 * η - μ) * (1 + δ * etaBar σ μ) / (2 * δ * etaBar σ μ * (μ - η)) by positivity]
/-- Positivity of `c22Coeff` in the low-margin regime `\eta < \mu < 2\eta`. -/
theorem c22Coeff_pos {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η < μ)
    (hμ2η : μ < 2 * η) : 0 < c22Coeff δ σ μ η :=
  zero_lt_one.trans (one_lt_c22Coeff hδ hσ hη hημ hμ2η)

/-- Maximum-retention threshold `\bar{x}` in the high-`\gamma` low-margin regime (`\eqref{c3}`). -/
def xBarThreshold (δ σ μ η : ℝ) : ℝ :=
  (c21Coeff δ σ μ η / (1 + δ * etaBar σ μ)) * Real.log (c22Coeff δ σ μ η) +
    etaBar σ μ * (2 * η - μ) / (2 * (1 + δ * etaBar σ μ))
/-- Definitional unfolding lemma for `xBarThreshold`. -/
theorem xBarThreshold_def : xBarThreshold = fun δ σ μ η ↦
    (c21Coeff δ σ μ η / (1 + δ * etaBar σ μ)) * Real.log (c22Coeff δ σ μ η) +
      etaBar σ μ * (2 * η - μ) / (2 * (1 + δ * etaBar σ μ)) := by rfl
@[simp, grind =] theorem xBarThreshold_apply (δ σ μ η : ℝ) : xBarThreshold δ σ μ η =
    (c21Coeff δ σ μ η / (1 + δ * etaBar σ μ)) * Real.log (c22Coeff δ σ μ η) +
      etaBar σ μ * (2 * η - μ) / (2 * (1 + δ * etaBar σ μ)) := by rfl
/-- Positivity of `\bar{x}` in the low-margin regime `\eta < \mu < 2\eta`. -/
theorem xBarThreshold_pos {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η < μ)
    (hμ2η : μ < 2 * η) : 0 < xBarThreshold δ σ μ η := by
  have hηb := etaBar_pos hσ (hη.trans hημ); have hc21 := c21Coeff_pos hδ hσ hη hημ
  have hlog := Real.log_pos (one_lt_c22Coeff hδ hσ hη hημ hμ2η)
  have h2η : 0 < 2 * η - μ := sub_pos.mpr hμ2η; rw [xBarThreshold_apply]; positivity

/-- Coefficient `k_{2,1} = \delta \bar{\eta} c_{2,1} / (1 + \delta \bar{\eta})` (`\eqref{c1}`). -/
def k21Coeff (δ σ μ η : ℝ) : ℝ := δ * etaBar σ μ * c21Coeff δ σ μ η / (1 + δ * etaBar σ μ)
/-- Definitional unfolding lemma for `k21Coeff`. -/
theorem k21Coeff_def :
    k21Coeff = fun δ σ μ η ↦ δ * etaBar σ μ * c21Coeff δ σ μ η / (1 + δ * etaBar σ μ) := by rfl
@[simp, grind =] theorem k21Coeff_apply (δ σ μ η : ℝ) :
    k21Coeff δ σ μ η = δ * etaBar σ μ * c21Coeff δ σ μ η / (1 + δ * etaBar σ μ) := by rfl
/-- Positivity of `k21Coeff` for `\eta < \mu`. -/
theorem k21Coeff_pos {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η < μ) :
    0 < k21Coeff δ σ μ η := by
  have hηb := etaBar_pos hσ (hη.trans hημ); have hc21 := c21Coeff_pos hδ hσ hη hημ
  rw [k21Coeff_apply]; positivity

/-- Smooth-fit coefficient `a_1 = 1 - \theta_- (2\eta - \mu) / (2\delta)` (`\eqref{c5}`). -/
def a1Coeff (δ σ μ η : ℝ) : ℝ := 1 - thetaNeg δ σ η * ((2 * η - μ) / (2 * δ))
/-- Definitional unfolding lemma for `a1Coeff`. -/
theorem a1Coeff_def :
    a1Coeff = fun δ σ μ η ↦ 1 - thetaNeg δ σ η * ((2 * η - μ) / (2 * δ)) := by rfl
@[simp, grind =] theorem a1Coeff_apply (δ σ μ η : ℝ) :
    a1Coeff δ σ μ η = 1 - thetaNeg δ σ η * ((2 * η - μ) / (2 * δ)) := by rfl
/-- Smooth-fit coefficient `a_2 = 1 - \theta_+ (2\eta - \mu) / (2\delta)` (`\eqref{c5}`). -/
def a2Coeff (δ σ μ η : ℝ) : ℝ := 1 - thetaPos δ σ η * ((2 * η - μ) / (2 * δ))
/-- Definitional unfolding lemma for `a2Coeff`. -/
theorem a2Coeff_def :
    a2Coeff = fun δ σ μ η ↦ 1 - thetaPos δ σ η * ((2 * η - μ) / (2 * δ)) := by rfl
@[simp, grind =] theorem a2Coeff_apply (δ σ μ η : ℝ) :
    a2Coeff δ σ μ η = 1 - thetaPos δ σ η * ((2 * η - μ) / (2 * δ)) := by rfl
/-- Positivity of `a1Coeff` for `\mu < 2\eta`. -/
theorem a1Coeff_pos {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hμ2η : μ < 2 * η) :
    0 < a1Coeff δ σ μ η := by
  have hmul := mul_neg_of_neg_of_pos (thetaNeg_neg hδ.le hσ hη)
    (div_pos (sub_pos.mpr hμ2η) (by positivity : (0 : ℝ) < 2 * δ))
  rw [a1Coeff_apply]; linarith
/-- Upper bound `\theta_+ < 2\delta / (2\eta - \mu)` when `0 < \mu < 2\eta`. -/
theorem thetaPos_lt_two_mul_div {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hμ : 0 < μ) (hμ2η : μ < 2 * η) : thetaPos δ σ η < 2 * δ / (2 * η - μ) := by
  set r : ℝ := 2 * δ / (2 * η - μ); have hsub : 0 < 2 * η - μ := sub_pos.mpr hμ2η
  have hr_pos : 0 < r := div_pos (by positivity) hsub
  have hqr_eq : (1 / 2) * σ ^ 2 * r ^ 2 + η * r - δ =
      δ * (2 * δ * σ ^ 2 + μ * (2 * η - μ)) / (2 * η - μ) ^ 2 := by
    dsimp only [r]; field_simp [hsub.ne']; ring
  have hqr_pos : 0 < (1 / 2) * σ ^ 2 * r ^ 2 + η * r - δ := by rw [hqr_eq]; positivity
  have hqt := thetaPos_quad_eq (η := η) hδ.le hσ.ne'
  by_contra hle; push Not at hle
  have hsq : r ^ 2 ≤ (thetaPos δ σ η) ^ 2 := by nlinarith [hr_pos]
  linarith [mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ (1 / 2) * σ ^ 2 by positivity),
    mul_le_mul_of_nonneg_left hle hη.le]
/-- Positivity of `a2Coeff` in the low-margin regime `\eta < \mu < 2\eta`. -/
theorem a2Coeff_pos {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η < μ)
    (hμ2η : μ < 2 * η) : 0 < a2Coeff δ σ μ η := by
  have hlt := thetaPos_lt_two_mul_div hδ hσ hη (hη.trans hημ) hμ2η
  have hmul : thetaPos δ σ η * ((2 * η - μ) / (2 * δ)) < 1 := by
    rw [← mul_div_assoc, div_lt_one (by positivity)]
    exact (lt_div_iff₀ (sub_pos.mpr hμ2η)).mp hlt
  rw [a2Coeff_apply]; linarith

/-- Homogeneous basis function `h_2(x) = (a_1 e^{\theta_+ x} - a_2 e^{\theta_- x}) /
(\theta_+ - \theta_-)` (`\eqref{c2}`). -/
def h2Func (δ σ μ η x : ℝ) : ℝ :=
  (a1Coeff δ σ μ η * Real.exp (thetaPos δ σ η * x) -
    a2Coeff δ σ μ η * Real.exp (thetaNeg δ σ η * x)) / (thetaPos δ σ η - thetaNeg δ σ η)
/-- Definitional unfolding lemma for `h2Func`. -/
theorem h2Func_def : h2Func = fun δ σ μ η x ↦
    (a1Coeff δ σ μ η * Real.exp (thetaPos δ σ η * x) -
      a2Coeff δ σ μ η * Real.exp (thetaNeg δ σ η * x)) /
      (thetaPos δ σ η - thetaNeg δ σ η) := by rfl
@[simp, grind =] theorem h2Func_apply (δ σ μ η x : ℝ) : h2Func δ σ μ η x =
    (a1Coeff δ σ μ η * Real.exp (thetaPos δ σ η * x) -
      a2Coeff δ σ μ η * Real.exp (thetaNeg δ σ η * x)) /
      (thetaPos δ σ η - thetaNeg δ σ η) := by rfl
private lemma thetaPos_sub_thetaNeg_pos {δ σ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) :
    0 < thetaPos δ σ η - thetaNeg δ σ η :=
  sub_pos.mpr ((thetaNeg_neg hδ.le hσ hη).trans (thetaPos_pos (η := η) hδ hσ))
/-- Initial value `h_2(0) = (2\eta - \mu) / (2\delta)`. -/
theorem h2Func_zero {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) :
    h2Func δ σ μ η 0 = (2 * η - μ) / (2 * δ) := by
  have hne := (thetaPos_sub_thetaNeg_pos hδ hσ hη).ne'
  rw [h2Func_apply, a1Coeff_apply, a2Coeff_apply]
  simp only [mul_zero, Real.exp_zero, mul_one]; field_simp [hne, hδ.ne']; ring
/-- First derivative of `h_2`. -/
theorem hasDerivAt_h2Func (δ σ μ η x : ℝ) :
    HasDerivAt (h2Func δ σ μ η)
      ((a1Coeff δ σ μ η * thetaPos δ σ η * Real.exp (thetaPos δ σ η * x) -
        a2Coeff δ σ μ η * thetaNeg δ σ η * Real.exp (thetaNeg δ σ η * x)) /
        (thetaPos δ σ η - thetaNeg δ σ η)) x := by
  have hp := (hasDerivAt_exp_mul (thetaPos δ σ η) x).const_mul (a1Coeff δ σ μ η)
  have hn := (hasDerivAt_exp_mul (thetaNeg δ σ η) x).const_mul (a2Coeff δ σ μ η)
  rw [h2Func_def]
  exact ((hp.sub hn).div_const (thetaPos δ σ η - thetaNeg δ σ η)).congr_deriv (by ring)
/-- Explicit formula for `deriv (h2Func δ σ μ η)`. -/
theorem deriv_h2Func (δ σ μ η x : ℝ) :
    deriv (h2Func δ σ μ η) x =
      (a1Coeff δ σ μ η * thetaPos δ σ η * Real.exp (thetaPos δ σ η * x) -
        a2Coeff δ σ μ η * thetaNeg δ σ η * Real.exp (thetaNeg δ σ η * x)) /
        (thetaPos δ σ η - thetaNeg δ σ η) := (hasDerivAt_h2Func δ σ μ η x).deriv
/-- Initial slope `h'_2(0) = 1`. -/
theorem deriv_h2Func_zero {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) :
    deriv (h2Func δ σ μ η) 0 = 1 := by
  have hne := (thetaPos_sub_thetaNeg_pos hδ hσ hη).ne'
  rw [deriv_h2Func, a1Coeff_apply, a2Coeff_apply]
  simp only [mul_zero, Real.exp_zero, mul_one]; field_simp [hne, hδ.ne']; ring
/-- Strict positivity `h'_2(x) > 0` for all `x \in \mathbb{R}`. -/
theorem deriv_h2Func_pos {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (x : ℝ) : 0 < deriv (h2Func δ σ μ η) x := by
  rw [deriv_h2Func]
  have ha1 := a1Coeff_pos hδ hσ hη hμ2η; have ha2 := a2Coeff_pos hδ hσ hη hημ hμ2η
  have htp : 0 < thetaPos δ σ η := thetaPos_pos hδ hσ; have htn := thetaNeg_neg hδ.le hσ hη
  have hterm1 : 0 < a1Coeff δ σ μ η * thetaPos δ σ η * Real.exp (thetaPos δ σ η * x) := by
    positivity
  have hterm2 := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha2 htn)
    (Real.exp_pos (thetaNeg δ σ η * x))
  exact div_pos (by linarith) (sub_pos.mpr (htn.trans htp))
/-- Strict positivity `h_2(x) > 0` for `x \ge 0`. -/
theorem h2Func_pos_of_nonneg {δ σ μ η x : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (hx : 0 ≤ x) : 0 < h2Func δ σ μ η x := by
  have h0 : 0 < h2Func δ σ μ η 0 := by
    rw [h2Func_zero hδ hσ hη]; exact div_pos (sub_pos.mpr hμ2η) (by positivity)
  rcases eq_or_lt_of_le hx with rfl | hpos
  · exact h0
  · exact h0.trans (strictMono_of_deriv_pos (deriv_h2Func_pos hδ hσ hη hημ hμ2η) hpos)
/-- Second derivative of `h_2`. -/
theorem hasDerivAt_deriv_h2Func (δ σ μ η x : ℝ) :
    HasDerivAt (deriv (h2Func δ σ μ η))
      ((a1Coeff δ σ μ η * (thetaPos δ σ η) ^ 2 * Real.exp (thetaPos δ σ η * x) -
        a2Coeff δ σ μ η * (thetaNeg δ σ η) ^ 2 * Real.exp (thetaNeg δ σ η * x)) /
        (thetaPos δ σ η - thetaNeg δ σ η)) x := by
  rw [show deriv (h2Func δ σ μ η) = _ from funext (deriv_h2Func δ σ μ η)]
  have hp := (hasDerivAt_exp_mul (thetaPos δ σ η) x).const_mul (a1Coeff δ σ μ η * thetaPos δ σ η)
  have hn := (hasDerivAt_exp_mul (thetaNeg δ σ η) x).const_mul (a2Coeff δ σ μ η * thetaNeg δ σ η)
  exact ((hp.sub hn).div_const (thetaPos δ σ η - thetaNeg δ σ η)).congr_deriv (by ring)
/-- Explicit formula for `deriv (deriv (h2Func δ σ μ η))`. -/
theorem deriv2_h2Func (δ σ μ η x : ℝ) :
    deriv (deriv (h2Func δ σ μ η)) x =
      (a1Coeff δ σ μ η * (thetaPos δ σ η) ^ 2 * Real.exp (thetaPos δ σ η * x) -
        a2Coeff δ σ μ η * (thetaNeg δ σ η) ^ 2 * Real.exp (thetaNeg δ σ η * x)) /
        (thetaPos δ σ η - thetaNeg δ σ η) := (hasDerivAt_deriv_h2Func δ σ μ η x).deriv
/-- Homogeneous linear ODE `(1/2) \sigma^2 h''_2 + \eta h'_2 - \delta h_2 = 0`. -/
theorem h2Func_ode {δ σ μ η : ℝ} (hδ : 0 ≤ δ) (hσ : σ ≠ 0) (x : ℝ) :
    (1 / 2) * σ ^ 2 * deriv (deriv (h2Func δ σ μ η)) x +
      η * deriv (h2Func δ σ μ η) x - δ * h2Func δ σ μ η x = 0 := by
  rw [deriv2_h2Func, deriv_h2Func, h2Func_apply]
  have hp := thetaPos_quad_eq (η := η) hδ hσ; have hn := thetaNeg_quad_eq (η := η) hδ hσ
  set tp := thetaPos δ σ η; set tn := thetaNeg δ σ η
  set a1 := a1Coeff δ σ μ η; set a2 := a2Coeff δ σ μ η
  have hlin : (1 / 2) * σ ^ 2 *
        ((a1 * tp ^ 2 * Real.exp (tp * x) - a2 * tn ^ 2 * Real.exp (tn * x)) / (tp - tn)) +
      η * ((a1 * tp * Real.exp (tp * x) - a2 * tn * Real.exp (tn * x)) / (tp - tn)) -
      δ * ((a1 * Real.exp (tp * x) - a2 * Real.exp (tn * x)) / (tp - tn)) =
      (a1 * Real.exp (tp * x) * ((1 / 2) * σ ^ 2 * tp ^ 2 + η * tp - δ) -
        a2 * Real.exp (tn * x) * ((1 / 2) * σ ^ 2 * tn ^ 2 + η * tn - δ)) / (tp - tn) := by ring
  rw [hlin, hp, hn]; ring
private lemma deriv2_h2Func_zero {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) :
    deriv (deriv (h2Func δ σ μ η)) 0 = -μ / σ ^ 2 := by
  have hode := h2Func_ode (μ := μ) (η := η) hδ.le hσ.ne' 0
  rw [deriv_h2Func_zero hδ hσ hη, h2Func_zero hδ hσ hη] at hode
  have h1 : (1 / 2) * σ ^ 2 * deriv (deriv (h2Func δ σ μ η)) 0 = -(μ / 2) := by
    field_simp [hδ.ne'] at hode ⊢; linarith
  field_simp [hσ.ne'] at h1 ⊢; linarith

/-- Shift parameter `M(b)` in `\eqref{c5}` matching derivatives across `b`. -/
def lowMarginM (δ σ μ η γ b : ℝ) : ℝ :=
  Real.log ((γ / (γ + δ) - lambdaGamma δ σ η γ * η * γ / (δ + γ) ^ 2) /
    ((c22Coeff δ σ μ η) ^ (-1 / (1 + δ * etaBar σ μ)) *
      (deriv (h2Func δ σ μ η) (b - xBarThreshold δ σ μ η) -
        (lambdaGamma δ σ η γ * δ / (δ + γ)) * h2Func δ σ μ η (b - xBarThreshold δ σ μ η))))
/-- Definitional unfolding lemma for `lowMarginM`. -/
theorem lowMarginM_def (δ σ μ η γ b : ℝ) : lowMarginM δ σ μ η γ b =
    Real.log ((γ / (γ + δ) - lambdaGamma δ σ η γ * η * γ / (δ + γ) ^ 2) /
      ((c22Coeff δ σ μ η) ^ (-1 / (1 + δ * etaBar σ μ)) *
        (deriv (h2Func δ σ μ η) (b - xBarThreshold δ σ μ η) -
          (lambdaGamma δ σ η γ * δ / (δ + γ)) *
            h2Func δ σ μ η (b - xBarThreshold δ σ μ η)))) := by rfl
@[simp, grind =] theorem lowMarginM_apply (δ σ μ η γ b : ℝ) : lowMarginM δ σ μ η γ b =
    Real.log ((γ / (γ + δ) - lambdaGamma δ σ η γ * η * γ / (δ + γ) ^ 2) /
      ((c22Coeff δ σ μ η) ^ (-1 / (1 + δ * etaBar σ μ)) *
        (deriv (h2Func δ σ μ η) (b - xBarThreshold δ σ μ η) -
          (lambdaGamma δ σ η γ * δ / (δ + γ)) *
            h2Func δ σ μ η (b - xBarThreshold δ σ μ η)))) := by rfl

/-- Right-branch coefficient `c_{2,3}(b)` in `\eqref{c5}`. -/
def c23Coeff (δ σ μ η γ b : ℝ) : ℝ :=
  (Real.exp (lowMarginM δ σ μ η γ b) * δ *
    (c22Coeff δ σ μ η) ^ (-1 / (1 + δ * etaBar σ μ)) / (δ + γ)) *
    h2Func δ σ μ η (b - xBarThreshold δ σ μ η) - η * γ / (δ + γ) ^ 2
/-- Definitional unfolding lemma for `c23Coeff`. -/
theorem c23Coeff_def (δ σ μ η γ b : ℝ) : c23Coeff δ σ μ η γ b =
    (Real.exp (lowMarginM δ σ μ η γ b) * δ *
      (c22Coeff δ σ μ η) ^ (-1 / (1 + δ * etaBar σ μ)) / (δ + γ)) *
      h2Func δ σ μ η (b - xBarThreshold δ σ μ η) - η * γ / (δ + γ) ^ 2 := by rfl
@[simp, grind =] theorem c23Coeff_apply (δ σ μ η γ b : ℝ) : c23Coeff δ σ μ η γ b =
    (Real.exp (lowMarginM δ σ μ η γ b) * δ *
      (c22Coeff δ σ μ η) ^ (-1 / (1 + δ * etaBar σ μ)) / (δ + γ)) *
      h2Func δ σ μ η (b - xBarThreshold δ σ μ η) - η * γ / (δ + γ) ^ 2 := by rfl
private lemma lowMarginM_num_pos {δ σ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hγ : 0 < γ) : 0 < γ / (γ + δ) - lambdaGamma δ σ η γ * η * γ / (δ + γ) ^ 2 := by
  have hlam := lambdaGamma_neg hδ.le hσ hη hγ
  have h2 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hlam hη) hγ)
    (sq_pos_of_pos (add_pos hδ hγ))
  linarith [div_pos hγ (add_pos hγ hδ)]
private lemma lowMarginM_den_pos {δ σ μ η γ b : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ) (hb : xBarThreshold δ σ μ η ≤ b) :
    0 < (c22Coeff δ σ μ η) ^ (-1 / (1 + δ * etaBar σ μ)) *
      (deriv (h2Func δ σ μ η) (b - xBarThreshold δ σ μ η) -
        (lambdaGamma δ σ η γ * δ / (δ + γ)) * h2Func δ σ μ η (b - xBarThreshold δ σ μ η)) := by
  have hlam := lambdaGamma_neg hδ.le hσ hη hγ
  have hc22 := Real.rpow_pos_of_pos (c22Coeff_pos hδ hσ hη hημ hμ2η) (-1 / (1 + δ * etaBar σ μ))
  have hdh2 := deriv_h2Func_pos hδ hσ hη hημ hμ2η (b - xBarThreshold δ σ μ η)
  have hh2 := h2Func_pos_of_nonneg hδ hσ hη hημ hμ2η (sub_nonneg.mpr hb)
  have hterm := mul_neg_of_neg_of_pos
    (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hlam hδ) (add_pos hδ hγ)) hh2
  exact mul_pos hc22 (by linarith)
/-- Exponential of `lowMarginM` for `b \ge \bar{x}`. -/
theorem exp_lowMarginM {δ σ μ η γ b : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ) (hb : xBarThreshold δ σ μ η ≤ b) :
    Real.exp (lowMarginM δ σ μ η γ b) =
      (γ / (γ + δ) - lambdaGamma δ σ η γ * η * γ / (δ + γ) ^ 2) /
        ((c22Coeff δ σ μ η) ^ (-1 / (1 + δ * etaBar σ μ)) *
          (deriv (h2Func δ σ μ η) (b - xBarThreshold δ σ μ η) -
            (lambdaGamma δ σ η γ * δ / (δ + γ)) *
              h2Func δ σ μ η (b - xBarThreshold δ σ μ η))) := by
  rw [lowMarginM_apply]
  exact Real.exp_log (div_pos (lowMarginM_num_pos hδ hσ hη hγ)
    (lowMarginM_den_pos hδ hσ hη hημ hμ2η hγ hb))

/-! ### Part 2: Shift-Parametrized `\eqxo` and Nonlinear ODE Branch -/

/-- Shift-parametrized coordinate map `\eqxo(z)` (`\eqref{eq11.0}`) for an arbitrary shift
`M \in \mathbb{R}`. -/
def eqxoParam (δ σ μ η M z : ℝ) : ℝ :=
  k21Coeff δ σ μ η * Real.exp ((1 + δ * etaBar σ μ) * (z + M)) +
    c21Coeff δ σ μ η * z + c21Coeff δ σ μ η * (M - δ * etaBar σ μ / (1 + δ * etaBar σ μ))
/-- Definitional unfolding lemma for `eqxoParam`. -/
theorem eqxoParam_def : eqxoParam = fun δ σ μ η M z ↦
    k21Coeff δ σ μ η * Real.exp ((1 + δ * etaBar σ μ) * (z + M)) + c21Coeff δ σ μ η * z +
      c21Coeff δ σ μ η * (M - δ * etaBar σ μ / (1 + δ * etaBar σ μ)) := by rfl
@[simp, grind =] theorem eqxoParam_apply (δ σ μ η M z : ℝ) : eqxoParam δ σ μ η M z =
    k21Coeff δ σ μ η * Real.exp ((1 + δ * etaBar σ μ) * (z + M)) + c21Coeff δ σ μ η * z +
      c21Coeff δ σ μ η * (M - δ * etaBar σ μ / (1 + δ * etaBar σ μ)) := by rfl
/-- Boundary evaluation `\eqxo(-M) = 0`. -/
theorem eqxoParam_neg_self (δ σ μ η M : ℝ) : eqxoParam δ σ μ η M (-M) = 0 := by
  rw [eqxoParam_apply, k21Coeff_apply]
  simp only [neg_add_cancel, mul_zero, Real.exp_zero, mul_one]; ring
/-- Boundary evaluation `\eqxo(\ln(c_{2,2}) / (1 + \delta \bar{\eta}) - M) = \bar{x}`. -/
theorem eqxoParam_zBar {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η < μ)
    (hμ2η : μ < 2 * η) (M : ℝ) :
    eqxoParam δ σ μ η M (Real.log (c22Coeff δ σ μ η) / (1 + δ * etaBar σ μ) - M) =
      xBarThreshold δ σ μ η := by
  have hηb := etaBar_pos hσ (hη.trans hημ); have h1δ : 0 < 1 + δ * etaBar σ μ := by positivity
  rw [eqxoParam_apply, sub_add_cancel, mul_div_cancel₀ _ h1δ.ne',
    Real.exp_log (c22Coeff_pos hδ hσ hη hημ hμ2η), xBarThreshold_apply, k21Coeff_apply]
  have hprod : δ * etaBar σ μ * c21Coeff δ σ μ η * (c22Coeff δ σ μ η - 1) =
      etaBar σ μ * (2 * η - μ) / 2 := by
    rw [c22Coeff_sub_one hδ hσ hη hημ, c21Coeff_apply]
    field_simp [h1δ.ne', hδ.ne', hηb.ne', (sub_pos.mpr hημ).ne']
  have hlin : δ * etaBar σ μ * c21Coeff δ σ μ η / (1 + δ * etaBar σ μ) * c22Coeff δ σ μ η +
      c21Coeff δ σ μ η * (Real.log (c22Coeff δ σ μ η) / (1 + δ * etaBar σ μ) - M) +
      c21Coeff δ σ μ η * (M - δ * etaBar σ μ / (1 + δ * etaBar σ μ)) =
      (c21Coeff δ σ μ η / (1 + δ * etaBar σ μ)) * Real.log (c22Coeff δ σ μ η) +
      (δ * etaBar σ μ * c21Coeff δ σ μ η * (c22Coeff δ σ μ η - 1)) /
        (1 + δ * etaBar σ μ) := by field_simp [h1δ.ne']; ring
  rw [hlin, hprod]; field_simp [h1δ.ne']
/-- First derivative of `eqxoParam`. -/
theorem hasDerivAt_eqxoParam (δ σ μ η M z : ℝ) :
    HasDerivAt (eqxoParam δ σ μ η M)
      (c21Coeff δ σ μ η *
        (δ * etaBar σ μ * Real.exp ((1 + δ * etaBar σ μ) * (z + M)) + 1)) z := by
  have h1 := (hasDerivAt_exp_add (1 + δ * etaBar σ μ) M z).const_mul (k21Coeff δ σ μ η)
  have h2 : HasDerivAt (fun t : ℝ ↦ c21Coeff δ σ μ η * t) (c21Coeff δ σ μ η) z := by
    simpa using (hasDerivAt_id' z).const_mul (c21Coeff δ σ μ η)
  have hall := (h1.add h2).add_const
    (c21Coeff δ σ μ η * (M - δ * etaBar σ μ / (1 + δ * etaBar σ μ)))
  rw [eqxoParam_def]; refine hall.congr_deriv ?_; rw [k21Coeff_apply]
  by_cases hden : 1 + δ * etaBar σ μ = 0
  · simp [hden, c21Coeff_apply]
  · field_simp [hden]
/-- Explicit formula for `deriv (eqxoParam δ σ μ η M)`. -/
theorem deriv_eqxoParam (δ σ μ η M z : ℝ) :
    deriv (eqxoParam δ σ μ η M) z =
      c21Coeff δ σ μ η * (δ * etaBar σ μ * Real.exp ((1 + δ * etaBar σ μ) * (z + M)) + 1) :=
  (hasDerivAt_eqxoParam δ σ μ η M z).deriv
/-- Strict positivity of `deriv (eqxoParam δ σ μ η M)`. -/
theorem deriv_eqxoParam_pos {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η < μ)
    (M z : ℝ) : 0 < deriv (eqxoParam δ σ μ η M) z := by
  have hηb := etaBar_pos hσ (hη.trans hημ); have hc21 := c21Coeff_pos hδ hσ hη hημ
  rw [deriv_eqxoParam]; positivity
/-- Global strict monotonicity of `eqxoParam`. -/
theorem strictMono_eqxoParam {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η < μ)
    (M : ℝ) : StrictMono (eqxoParam δ σ μ η M) :=
  strictMono_of_deriv_pos (deriv_eqxoParam_pos hδ hσ hη hημ M)
private lemma exists_eqxoParam_eq {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (M x : ℝ) : ∃ z : ℝ, eqxoParam δ σ μ η M z = x := by
  have hηb := etaBar_pos hσ (hη.trans hημ)
  have hc21 := c21Coeff_pos hδ hσ hη hημ; have hk21 := k21Coeff_pos hδ hσ hη hημ
  set k22 : ℝ := c21Coeff δ σ μ η * (M - δ * etaBar σ μ / (1 + δ * etaBar σ μ))
  set z₁ : ℝ := min (-M) ((x - k21Coeff δ σ μ η - k22 - 1) / c21Coeff δ σ μ η)
  set z₂ : ℝ := max (-M) ((x - k22 + 1) / c21Coeff δ σ μ η)
  have hlow : eqxoParam δ σ μ η M z₁ ≤ x := by
    have hexp_le : Real.exp ((1 + δ * etaBar σ μ) * (z₁ + M)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (by linarith [min_le_left (-M) ((x - k21Coeff δ σ μ η - k22 - 1) / c21Coeff δ σ μ η)]))
    have hz₁_bound := (le_div_iff₀' hc21).mp
      (min_le_right (-M) ((x - k21Coeff δ σ μ η - k22 - 1) / c21Coeff δ σ μ η))
    rw [eqxoParam_apply]; change k21Coeff δ σ μ η * Real.exp ((1 + δ * etaBar σ μ) * (z₁ + M)) +
      c21Coeff δ σ μ η * z₁ + k22 ≤ x; nlinarith
  have hhigh : x ≤ eqxoParam δ σ μ η M z₂ := by
    have hz₂_bound := (div_le_iff₀' hc21).mp (le_max_right (-M) ((x - k22 + 1) / c21Coeff δ σ μ η))
    rw [eqxoParam_apply]; change x ≤
      k21Coeff δ σ μ η * Real.exp ((1 + δ * etaBar σ μ) * (z₂ + M)) + c21Coeff δ σ μ η * z₂ + k22
    linarith [mul_pos hk21 (Real.exp_pos ((1 + δ * etaBar σ μ) * (z₂ + M)))]
  have hcont : Continuous (eqxoParam δ σ μ η M) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_eqxoParam δ σ μ η M t).continuousAt
  obtain ⟨z, _, hz⟩ := intermediate_value_Icc ((min_le_left _ _).trans (le_max_left _ _))
    hcont.continuousOn ⟨hlow, hhigh⟩; exact ⟨z, hz⟩

/-- Global inverse `\eqxo^{-1}(x)` of `eqxoParam δ σ μ η M` (`\eqref{eq11.0}`). -/
def eqxoParamInv (δ σ μ η M x : ℝ) : ℝ :=
  Classical.epsilon (fun z : ℝ ↦ eqxoParam δ σ μ η M z = x)
/-- Definitional unfolding lemma for `eqxoParamInv`. -/
theorem eqxoParamInv_def : eqxoParamInv = fun δ σ μ η M x ↦
    Classical.epsilon (fun z : ℝ ↦ eqxoParam δ σ μ η M z = x) := by rfl
/-- Right-inverse identity `\eqxo(\eqxo^{-1}(x)) = x`. -/
theorem eqxoParam_eqxoParamInv {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (M x : ℝ) : eqxoParam δ σ μ η M (eqxoParamInv δ σ μ η M x) = x :=
  Classical.epsilon_spec (exists_eqxoParam_eq hδ hσ hη hημ M x)
/-- Left-inverse identity `\eqxo^{-1}(\eqxo(z)) = z`. -/
theorem eqxoParamInv_eqxoParam {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (M z : ℝ) : eqxoParamInv δ σ μ η M (eqxoParam δ σ μ η M z) = z :=
  (strictMono_eqxoParam hδ hσ hη hημ M).injective
    (eqxoParam_eqxoParamInv hδ hσ hη hημ M (eqxoParam δ σ μ η M z))
/-- Boundary evaluation `\eqxo^{-1}(0) = -M`. -/
theorem eqxoParamInv_zero {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η < μ)
    (M : ℝ) : eqxoParamInv δ σ μ η M 0 = -M := by
  conv_lhs => rw [← eqxoParam_neg_self δ σ μ η M]; exact eqxoParamInv_eqxoParam hδ hσ hη hημ M (-M)
/-- Boundary evaluation `\eqxo^{-1}(\bar{x}) = \ln(c_{2,2}) / (1 + \delta \bar{\eta}) - M`. -/
theorem eqxoParamInv_xBarThreshold {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (M : ℝ) :
    eqxoParamInv δ σ μ η M (xBarThreshold δ σ μ η) =
      Real.log (c22Coeff δ σ μ η) / (1 + δ * etaBar σ μ) - M := by
  rw [← eqxoParam_zBar hδ hσ hη hημ hμ2η M]; exact eqxoParamInv_eqxoParam hδ hσ hη hημ M _
/-- Global strict monotonicity of `eqxoParamInv`. -/
theorem strictMono_eqxoParamInv {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (M : ℝ) : StrictMono (eqxoParamInv δ σ μ η M) := by
  intro x y hxy; by_contra hle; push Not at hle
  have hmono := (strictMono_eqxoParam hδ hσ hη hημ M).monotone hle
  rw [eqxoParam_eqxoParamInv hδ hσ hη hημ M, eqxoParam_eqxoParamInv hδ hσ hη hημ M] at hmono
  linarith
/-- Continuity of `eqxoParamInv` on `\mathbb{R}`. -/
theorem continuous_eqxoParamInv {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (M : ℝ) : Continuous (eqxoParamInv δ σ μ η M) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  set z₀ := eqxoParamInv δ σ μ η M x
  have hf_mono := strictMono_eqxoParam hδ hσ hη hημ M
  have hg_mono := strictMono_eqxoParamInv hδ hσ hη hημ M
  have hlt1 : eqxoParam δ σ μ η M (z₀ - ε / 2) < x := by
    conv_rhs => rw [← eqxoParam_eqxoParamInv hδ hσ hη hημ M x]
    exact hf_mono (by linarith)
  have hlt2 : x < eqxoParam δ σ μ η M (z₀ + ε / 2) := by
    conv_lhs => rw [← eqxoParam_eqxoParamInv hδ hσ hη hημ M x]
    exact hf_mono (by linarith)
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp (Ioo_mem_nhds hlt1 hlt2)
  refine ⟨r, hr_pos, fun {y} hy ↦ ?_⟩; obtain ⟨hy1, hy2⟩ := hr hy
  have h1 := eqxoParamInv_eqxoParam hδ hσ hη hημ M (z₀ - ε / 2) ▸ hg_mono hy1
  have h2 := eqxoParamInv_eqxoParam hδ hσ hη hημ M (z₀ + ε / 2) ▸ hg_mono hy2
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith
/-- Derivative of `eqxoParamInv`. -/
theorem hasDerivAt_eqxoParamInv {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (M x : ℝ) :
    HasDerivAt (eqxoParamInv δ σ μ η M)
      (1 / deriv (eqxoParam δ σ μ η M) (eqxoParamInv δ σ μ η M x)) x := by
  have hcont := (continuous_eqxoParamInv hδ hσ hη hημ M).continuousAt (x := x)
  have hf : HasDerivAt (eqxoParam δ σ μ η M)
      (deriv (eqxoParam δ σ μ η M) (eqxoParamInv δ σ μ η M x))
      (eqxoParamInv δ σ μ η M x) := by rw [deriv_eqxoParam]; exact hasDerivAt_eqxoParam δ σ μ η M _
  have hf_ne := (deriv_eqxoParam_pos hδ hσ hη hημ M (eqxoParamInv δ σ μ η M x)).ne'
  have hfg : ∀ᶠ y in 𝓝 x, eqxoParam δ σ μ η M (eqxoParamInv δ σ μ η M y) = y :=
    Filter.Eventually.of_forall (eqxoParam_eqxoParamInv hδ hσ hη hημ M)
  simpa only [one_div] using HasDerivAt.of_local_left_inverse hcont hf hf_ne hfg

/-- Shift-parametrized nonlinear left branch `c_{2,1} e^{-\eqxo^{-1}(x)}(e^{(1+\delta\bar{\eta})
(M + \eqxo^{-1}(x))} - 1)` shared across `\eqref{c6}`, `\eqref{c8}`, and `\gamma \to \infty`. -/
def lowMarginLeftBranch (δ σ μ η M x : ℝ) : ℝ :=
  c21Coeff δ σ μ η * Real.exp (-eqxoParamInv δ σ μ η M x) *
    (Real.exp ((1 + δ * etaBar σ μ) * (M + eqxoParamInv δ σ μ η M x)) - 1)
/-- Definitional unfolding lemma for `lowMarginLeftBranch`. -/
theorem lowMarginLeftBranch_def : lowMarginLeftBranch = fun δ σ μ η M x ↦
    c21Coeff δ σ μ η * Real.exp (-eqxoParamInv δ σ μ η M x) *
      (Real.exp ((1 + δ * etaBar σ μ) * (M + eqxoParamInv δ σ μ η M x)) - 1) := by rfl
@[simp, grind =] theorem lowMarginLeftBranch_apply (δ σ μ η M x : ℝ) :
    lowMarginLeftBranch δ σ μ η M x = c21Coeff δ σ μ η * Real.exp (-eqxoParamInv δ σ μ η M x) *
      (Real.exp ((1 + δ * etaBar σ μ) * (M + eqxoParamInv δ σ μ η M x)) - 1) := by rfl
/-- Initial value `lowMarginLeftBranch ... 0 = 0`. -/
theorem lowMarginLeftBranch_zero {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (M : ℝ) : lowMarginLeftBranch δ σ μ η M 0 = 0 := by
  rw [lowMarginLeftBranch_apply, eqxoParamInv_zero hδ hσ hη hημ M]; simp
/-- First derivative `v'(x) = e^{-\eqxo^{-1}(x)}` of `lowMarginLeftBranch`. -/
theorem hasDerivAt_lowMarginLeftBranch {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (M x : ℝ) :
    HasDerivAt (lowMarginLeftBranch δ σ μ η M) (Real.exp (-eqxoParamInv δ σ μ η M x)) x := by
  let g : ℝ → ℝ := fun z ↦
    c21Coeff δ σ μ η * Real.exp ((1 + δ * etaBar σ μ) * M + δ * etaBar σ μ * z) -
      c21Coeff δ σ μ η * Real.exp (-z)
  have h_eq : lowMarginLeftBranch δ σ μ η M = fun t ↦ g (eqxoParamInv δ σ μ η M t) := by
    ext t; rw [lowMarginLeftBranch_apply]; dsimp only [g]
    have hexp : Real.exp (-eqxoParamInv δ σ μ η M t) *
        Real.exp ((1 + δ * etaBar σ μ) * (M + eqxoParamInv δ σ μ η M t)) =
        Real.exp ((1 + δ * etaBar σ μ) * M + δ * etaBar σ μ * eqxoParamInv δ σ μ η M t) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination c21Coeff δ σ μ η * hexp
  set z₀ := eqxoParamInv δ σ μ η M x
  have hg : HasDerivAt g (Real.exp (-z₀) * deriv (eqxoParam δ σ μ η M) z₀) z₀ := by
    have hin : HasDerivAt (fun z : ℝ ↦ (1 + δ * etaBar σ μ) * M + δ * etaBar σ μ * z)
        (δ * etaBar σ μ) z₀ :=
      (((hasDerivAt_id' z₀).const_mul (δ * etaBar σ μ)).const_add
        ((1 + δ * etaBar σ μ) * M)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun z : ℝ ↦ c21Coeff δ σ μ η * Real.exp (-z))
        (c21Coeff δ σ μ η * (Real.exp (-z₀) * (-1))) z₀ := by
      convert (hasDerivAt_exp_mul (-1) z₀).const_mul (c21Coeff δ σ μ η) using 1 <;> ring_nf
    refine ((hin.exp.const_mul (c21Coeff δ σ μ η)).sub h2).congr_deriv ?_
    rw [deriv_eqxoParam]
    have hexp : Real.exp ((1 + δ * etaBar σ μ) * M + δ * etaBar σ μ * z₀) =
        Real.exp (-z₀) * Real.exp ((1 + δ * etaBar σ μ) * (z₀ + M)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  have hcomp := hg.comp x (hasDerivAt_eqxoParamInv hδ hσ hη hημ M x)
  rw [h_eq]; refine hcomp.congr_deriv ?_
  have hne := (deriv_eqxoParam_pos hδ hσ hη hημ M z₀).ne'
  change Real.exp (-z₀) * deriv (eqxoParam δ σ μ η M) z₀ *
    (1 / deriv (eqxoParam δ σ μ η M) z₀) = Real.exp (-z₀)
  field_simp [hne]
/-- Explicit formula for `deriv (lowMarginLeftBranch δ σ μ η M)`. -/
theorem deriv_lowMarginLeftBranch {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (M x : ℝ) :
    deriv (lowMarginLeftBranch δ σ μ η M) x = Real.exp (-eqxoParamInv δ σ μ η M x) :=
  (hasDerivAt_lowMarginLeftBranch hδ hσ hη hημ M x).deriv
/-- Second derivative `v''(x) = -e^{-\eqxo^{-1}(x)} / \eqxo'(\eqxo^{-1}(x))` of
`lowMarginLeftBranch`. -/
theorem hasDerivAt_deriv_lowMarginLeftBranch {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hημ : η < μ) (M x : ℝ) :
    HasDerivAt (deriv (lowMarginLeftBranch δ σ μ η M))
      (-Real.exp (-eqxoParamInv δ σ μ η M x) /
        deriv (eqxoParam δ σ μ η M) (eqxoParamInv δ σ μ η M x)) x := by
  rw [show deriv (lowMarginLeftBranch δ σ μ η M) = _ from
    funext (deriv_lowMarginLeftBranch hδ hσ hη hημ M)]
  refine ((hasDerivAt_eqxoParamInv hδ hσ hη hημ M x).neg).exp.congr_deriv ?_
  simp only [Pi.neg_apply]; ring
/-- Explicit formula for `deriv (deriv (lowMarginLeftBranch δ σ μ η M))`. -/
theorem deriv2_lowMarginLeftBranch {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (M x : ℝ) :
    deriv (deriv (lowMarginLeftBranch δ σ μ η M)) x =
      -Real.exp (-eqxoParamInv δ σ μ η M x) /
        deriv (eqxoParam δ σ μ η M) (eqxoParamInv δ σ μ η M x) :=
  (hasDerivAt_deriv_lowMarginLeftBranch hδ hσ hη hημ M x).deriv
/-- Nonlinear ODE `-(\mu^2 (v')^2)/(2\sigma^2 v'') + (\eta - \mu) v' - \delta v = 0` satisfied by
`lowMarginLeftBranch` for every shift `M \in \mathbb{R}`. -/
theorem lowMarginLeftBranch_ode {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (M x : ℝ) :
    -μ ^ 2 * (deriv (lowMarginLeftBranch δ σ μ η M) x) ^ 2 /
        (2 * σ ^ 2 * deriv (deriv (lowMarginLeftBranch δ σ μ η M)) x) +
      (η - μ) * deriv (lowMarginLeftBranch δ σ μ η M) x -
      δ * lowMarginLeftBranch δ σ μ η M x = 0 := by
  have hμ : 0 < μ := hη.trans hημ; have hηb := etaBar_pos hσ hμ
  have h1δ : 1 + δ * etaBar σ μ ≠ 0 := by positivity
  set z := eqxoParamInv δ σ μ η M x
  have hEd_pos := deriv_eqxoParam_pos hδ hσ hη hημ M z
  have hexp_ne : Real.exp (-z) ≠ 0 := Real.exp_ne_zero _
  rw [deriv_lowMarginLeftBranch hδ hσ hη hημ M x,
    deriv2_lowMarginLeftBranch hδ hσ hη hημ M x, lowMarginLeftBranch_apply]
  change -μ ^ 2 * (Real.exp (-z)) ^ 2 /
      (2 * σ ^ 2 * (-Real.exp (-z) / deriv (eqxoParam δ σ μ η M) z)) + (η - μ) * Real.exp (-z) -
      δ * (c21Coeff δ σ μ η * Real.exp (-z) * (Real.exp ((1 + δ * etaBar σ μ) * (M + z)) - 1)) = 0
  have hstep1 : -μ ^ 2 * (Real.exp (-z)) ^ 2 /
      (2 * σ ^ 2 * (-Real.exp (-z) / deriv (eqxoParam δ σ μ η M) z)) =
      Real.exp (-z) * deriv (eqxoParam δ σ μ η M) z / etaBar σ μ := by
    rw [etaBar_def]; field_simp [hσ.ne', hμ.ne', hexp_ne, hEd_pos.ne']
  rw [hstep1, deriv_eqxoParam, c21Coeff_apply, show z + M = M + z from add_comm z M]
  field_simp [hηb.ne', h1δ]; ring

/-- Fixed-barrier coordinate map `\eqxo(z)` in `\eqref{eq11.0}` specialized to `M = M(b)`. -/
def eqxoFunc (δ σ μ η γ b z : ℝ) : ℝ := eqxoParam δ σ μ η (lowMarginM δ σ μ η γ b) z
/-- Definitional unfolding lemma for `eqxoFunc`. -/
theorem eqxoFunc_def :
    eqxoFunc = fun δ σ μ η γ b z ↦ eqxoParam δ σ μ η (lowMarginM δ σ μ η γ b) z := by rfl
@[simp, grind =] theorem eqxoFunc_apply (δ σ μ η γ b z : ℝ) :
    eqxoFunc δ σ μ η γ b z = eqxoParam δ σ μ η (lowMarginM δ σ μ η γ b) z := by rfl
/-- Fixed-barrier inverse `\eqxo^{-1}(x)` in `\eqref{c6}` specialized to `M = M(b)`. -/
def eqxoInv (δ σ μ η γ b x : ℝ) : ℝ := eqxoParamInv δ σ μ η (lowMarginM δ σ μ η γ b) x
/-- Definitional unfolding lemma for `eqxoInv`. -/
theorem eqxoInv_def : eqxoInv =
    fun δ σ μ η γ b x ↦ eqxoParamInv δ σ μ η (lowMarginM δ σ μ η γ b) x := by rfl
@[simp, grind =] theorem eqxoInv_apply (δ σ μ η γ b x : ℝ) :
    eqxoInv δ σ μ η γ b x = eqxoParamInv δ σ μ η (lowMarginM δ σ μ η γ b) x := by rfl

/-! ### Part 3: Fixed-Barrier NLPDS Solution (`Proposition 3.5` and `Remark 3.6`) -/

/-- Three-branch fixed-barrier NLPDS solution `v_{\gamma, b}` in `\eqref{c6}` (`b > \bar{x}`). -/
def lowMarginHighGammaSol (δ σ μ η γ b x : ℝ) : ℝ :=
  if x < xBarThreshold δ σ μ η then lowMarginLeftBranch δ σ μ η (lowMarginM δ σ μ η γ b) x
  else if x < b then Real.exp (lowMarginM δ σ μ η γ b) *
    (c22Coeff δ σ μ η) ^ (-1 / (1 + δ * etaBar σ μ)) * h2Func δ σ μ η (x - xBarThreshold δ σ μ η)
  else c23Coeff δ σ μ η γ b * Real.exp (lambdaGamma δ σ η γ * (x - b)) + (γ / (γ + δ)) * (x - b +
    Real.exp (lowMarginM δ σ μ η γ b) * (c22Coeff δ σ μ η) ^ (-1 / (1 + δ * etaBar σ μ)) *
      h2Func δ σ μ η (b - xBarThreshold δ σ μ η) + η / (δ + γ))
/-- Definitional unfolding lemma for `lowMarginHighGammaSol`. -/
theorem lowMarginHighGammaSol_def (δ σ μ η γ b x : ℝ) : lowMarginHighGammaSol δ σ μ η γ b x =
    if x < xBarThreshold δ σ μ η then lowMarginLeftBranch δ σ μ η (lowMarginM δ σ μ η γ b) x
    else if x < b then Real.exp (lowMarginM δ σ μ η γ b) *
      (c22Coeff δ σ μ η) ^ (-1 / (1 + δ * etaBar σ μ)) *
      h2Func δ σ μ η (x - xBarThreshold δ σ μ η)
    else c23Coeff δ σ μ η γ b * Real.exp (lambdaGamma δ σ η γ * (x - b)) + (γ / (γ + δ)) * (x - b +
      Real.exp (lowMarginM δ σ μ η γ b) * (c22Coeff δ σ μ η) ^ (-1 / (1 + δ * etaBar σ μ)) *
        h2Func δ σ μ η (b - xBarThreshold δ σ μ η) + η / (δ + γ)) := by rfl
@[simp, grind =] theorem lowMarginHighGammaSol_apply (δ σ μ η γ b x : ℝ) :
    lowMarginHighGammaSol δ σ μ η γ b x =
      if x < xBarThreshold δ σ μ η then lowMarginLeftBranch δ σ μ η (lowMarginM δ σ μ η γ b) x
      else if x < b then Real.exp (lowMarginM δ σ μ η γ b) *
        (c22Coeff δ σ μ η) ^ (-1 / (1 + δ * etaBar σ μ)) *
        h2Func δ σ μ η (x - xBarThreshold δ σ μ η)
      else c23Coeff δ σ μ η γ b * Real.exp (lambdaGamma δ σ η γ * (x - b)) + (γ / (γ + δ)) *
        (x - b + Real.exp (lowMarginM δ σ μ η γ b) *
          (c22Coeff δ σ μ η) ^ (-1 / (1 + δ * etaBar σ μ)) *
          h2Func δ σ μ η (b - xBarThreshold δ σ μ η) + η / (δ + γ)) := by rfl

private lemma deriv_eqxoParam_zBar {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (M : ℝ) :
    deriv (eqxoParam δ σ μ η M)
      (Real.log (c22Coeff δ σ μ η) / (1 + δ * etaBar σ μ) - M) = σ ^ 2 / μ := by
  have hμ : 0 < μ := hη.trans hημ
  have h1δ : 0 < 1 + δ * etaBar σ μ := by have := etaBar_pos hσ hμ; positivity
  rw [deriv_eqxoParam, sub_add_cancel, mul_div_cancel₀ _ h1δ.ne',
    Real.exp_log (c22Coeff_pos hδ hσ hη hημ hμ2η), c21Coeff_apply, c22Coeff_apply, etaBar_def]
  have h1δ' : 1 + δ * (2 * σ ^ 2 / μ ^ 2) ≠ 0 := by positivity
  field_simp [hδ.ne', hσ.ne', hμ.ne', (sub_pos.mpr hημ).ne', h1δ']; ring
private lemma exp_neg_eqxoParamInv_xBar {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (M : ℝ) :
    Real.exp (-eqxoParamInv δ σ μ η M (xBarThreshold δ σ μ η)) =
      Real.exp M * (c22Coeff δ σ μ η) ^ (-1 / (1 + δ * etaBar σ μ)) := by
  rw [eqxoParamInv_xBarThreshold hδ hσ hη hημ hμ2η M,
    Real.rpow_def_of_pos (c22Coeff_pos hδ hσ hη hημ hμ2η), ← Real.exp_add]
  congr 1; ring
private lemma lowMarginLeftBranch_xBar {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (M : ℝ) :
    lowMarginLeftBranch δ σ μ η M (xBarThreshold δ σ μ η) =
      Real.exp M * (c22Coeff δ σ μ η) ^ (-1 / (1 + δ * etaBar σ μ)) * h2Func δ σ μ η 0 := by
  have hηb := etaBar_pos hσ (hη.trans hημ); have h1δ : 0 < 1 + δ * etaBar σ μ := by positivity
  rw [lowMarginLeftBranch_apply, exp_neg_eqxoParamInv_xBar hδ hσ hη hημ hμ2η M,
    eqxoParamInv_xBarThreshold hδ hσ hη hημ hμ2η M, h2Func_zero hδ hσ hη,
    show M + (Real.log (c22Coeff δ σ μ η) / (1 + δ * etaBar σ μ) - M) =
      Real.log (c22Coeff δ σ μ η) / (1 + δ * etaBar σ μ) by ring,
    mul_div_cancel₀ _ h1δ.ne', Real.exp_log (c22Coeff_pos hδ hσ hη hημ hμ2η),
    c22Coeff_sub_one hδ hσ hη hημ, c21Coeff_apply]
  field_simp [hδ.ne', hηb.ne', h1δ.ne', (sub_pos.mpr hημ).ne']
private lemma rightBranch_ode {δ σ η γ b A c3 : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hγ : 0 < γ)
    (x : ℝ) :
    let lam := lambdaGamma δ σ η γ
    let r := c3 * Real.exp (lam * (x - b)) + (γ / (γ + δ)) * (x - b + A + η / (δ + γ))
    (1 / 2) * σ ^ 2 * (c3 * lam ^ 2 * Real.exp (lam * (x - b))) +
      η * (c3 * lam * Real.exp (lam * (x - b)) + γ / (γ + δ)) - δ * r +
      γ * (x - b + A - r) = 0 := by
  dsimp only
  have hlam := lambdaGamma_quad_eq (η := η) (add_pos hδ hγ).le hσ.ne'
  have hδγ := (add_pos hδ hγ).ne'; have hγδ := (add_pos hγ hδ).ne'
  set lam := lambdaGamma δ σ η γ
  have hcalc : (1 / 2) * σ ^ 2 * (c3 * lam ^ 2 * Real.exp (lam * (x - b))) +
      η * (c3 * lam * Real.exp (lam * (x - b)) + γ / (γ + δ)) -
      δ * (c3 * Real.exp (lam * (x - b)) + (γ / (γ + δ)) * (x - b + A + η / (δ + γ))) +
      γ * (x - b + A -
        (c3 * Real.exp (lam * (x - b)) + (γ / (γ + δ)) * (x - b + A + η / (δ + γ)))) =
      c3 * ((1 / 2) * σ ^ 2 * lam ^ 2 + η * lam - (δ + γ)) * Real.exp (lam * (x - b)) := by
    field_simp [hδγ, hγδ]; ring
  rw [hcalc, hlam]; ring

private lemma lowMarginHighGammaSol_smooth_and_derivs {δ σ μ η γ b : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η < μ) (hμ2η : μ < 2 * η)
    (hγ : 0 < γ) (hb : xBarThreshold δ σ μ η < b) :
    Continuous (lowMarginHighGammaSol δ σ μ η γ b) ∧
      ContDiffOn ℝ 2 (lowMarginHighGammaSol δ σ μ η γ b) (Set.Ioi 0) ∧
      ContinuousOn (deriv (lowMarginHighGammaSol δ σ μ η γ b)) (Set.Ioi 0) ∧
      ContinuousOn (deriv (deriv (lowMarginHighGammaSol δ σ μ η γ b))) (Set.Ioi 0) ∧
      (∀ x > 0, deriv (lowMarginHighGammaSol δ σ μ η γ b) x =
        if x < xBarThreshold δ σ μ η then Real.exp (-eqxoInv δ σ μ η γ b x)
        else if x < b then
          Real.exp (lowMarginM δ σ μ η γ b) * (c22Coeff δ σ μ η) ^ (-1 / (1 + δ * etaBar σ μ)) *
            deriv (h2Func δ σ μ η) (x - xBarThreshold δ σ μ η)
        else c23Coeff δ σ μ η γ b * lambdaGamma δ σ η γ *
          Real.exp (lambdaGamma δ σ η γ * (x - b)) + γ / (γ + δ)) ∧
      (∀ x > 0, deriv (deriv (lowMarginHighGammaSol δ σ μ η γ b)) x =
        if x < xBarThreshold δ σ μ η then
          -Real.exp (-eqxoInv δ σ μ η γ b x) /
            deriv (eqxoFunc δ σ μ η γ b) (eqxoInv δ σ μ η γ b x)
        else if x < b then
          Real.exp (lowMarginM δ σ μ η γ b) * (c22Coeff δ σ μ η) ^ (-1 / (1 + δ * etaBar σ μ)) *
            deriv (deriv (h2Func δ σ μ η)) (x - xBarThreshold δ σ μ η)
        else c23Coeff δ σ μ η γ b * (lambdaGamma δ σ η γ) ^ 2 *
          Real.exp (lambdaGamma δ σ η γ * (x - b))) := by
  set xBar := xBarThreshold δ σ μ η; set M := lowMarginM δ σ μ η γ b
  set K := Real.exp M * (c22Coeff δ σ μ η) ^ (-1 / (1 + δ * etaBar σ μ))
  have hxBar_pos : 0 < xBar := xBarThreshold_pos hδ hσ hη hημ hμ2η
  have hμ : 0 < μ := hη.trans hημ
  have hδγ := (add_pos hδ hγ).ne'; have hγδ := (add_pos hγ hδ).ne'
  let f₁ : ℝ → ℝ := lowMarginLeftBranch δ σ μ η M
  let f₂ : ℝ → ℝ := fun x ↦ K * h2Func δ σ μ η (x - xBar)
  let f₃ : ℝ → ℝ := fun x ↦ c23Coeff δ σ μ η γ b * Real.exp (lambdaGamma δ σ η γ * (x - b)) +
    (γ / (γ + δ)) * (x - b + K * h2Func δ σ μ η (b - xBar) + η / (δ + γ))
  let f₁' : ℝ → ℝ := fun x ↦ Real.exp (-eqxoInv δ σ μ η γ b x)
  let f₂' : ℝ → ℝ := fun x ↦ K * deriv (h2Func δ σ μ η) (x - xBar)
  let f₃' : ℝ → ℝ := fun x ↦ c23Coeff δ σ μ η γ b * lambdaGamma δ σ η γ *
    Real.exp (lambdaGamma δ σ η γ * (x - b)) + γ / (γ + δ)
  let f₁'' : ℝ → ℝ := fun x ↦
    -Real.exp (-eqxoInv δ σ μ η γ b x) / deriv (eqxoFunc δ σ μ η γ b) (eqxoInv δ σ μ η γ b x)
  let f₂'' : ℝ → ℝ := fun x ↦ K * deriv (deriv (h2Func δ σ μ η)) (x - xBar)
  let f₃'' : ℝ → ℝ := fun x ↦
    c23Coeff δ σ μ η γ b * (lambdaGamma δ σ η γ) ^ 2 * Real.exp (lambdaGamma δ σ η γ * (x - b))
  have hdf₁ : ∀ x : ℝ, HasDerivAt f₁ (f₁' x) x := fun x ↦ by
    simpa [f₁, f₁', M, eqxoInv_apply] using hasDerivAt_lowMarginLeftBranch hδ hσ hη hημ M x
  have hdf₂ : ∀ x : ℝ, HasDerivAt f₂ (f₂' x) x := fun x ↦ by
    convert (((hasDerivAt_h2Func δ σ μ η (x - xBar)).comp x
      ((hasDerivAt_id' x).sub_const xBar)).const_mul K) using 1
    · rfl
    · dsimp only [f₂']; rw [deriv_h2Func]; ring
  have hdf₃ : ∀ x : ℝ, HasDerivAt f₃ (f₃' x) x := fun x ↦ by
    have h1 := (hasDerivAt_exp_sub (lambdaGamma δ σ η γ) b x).const_mul (c23Coeff δ σ μ η γ b)
    have h2 : HasDerivAt
        (fun t : ℝ ↦ (γ / (γ + δ)) * (t - b + K * h2Func δ σ μ η (b - xBar) + η / (δ + γ)))
        (γ / (γ + δ)) x := by
      simpa using ((((hasDerivAt_id' x).sub_const b).add_const
        (K * h2Func δ σ μ η (b - xBar))).add_const (η / (δ + γ))).const_mul (γ / (γ + δ))
    exact (h1.add h2).congr_deriv (by dsimp only [f₃']; ring)
  have hd2f₁ : ∀ x : ℝ, HasDerivAt f₁' (f₁'' x) x := fun x ↦ by
    have h := hasDerivAt_deriv_lowMarginLeftBranch hδ hσ hη hημ M x
    rw [show deriv (lowMarginLeftBranch δ σ μ η M) = f₁' from funext fun t ↦ by
      simpa [f₁', M, eqxoInv_apply] using deriv_lowMarginLeftBranch hδ hσ hη hημ M t] at h
    exact h.congr_deriv (by rfl)
  have hd2f₂ : ∀ x : ℝ, HasDerivAt f₂' (f₂'' x) x := fun x ↦ by
    convert (((hasDerivAt_deriv_h2Func δ σ μ η (x - xBar)).comp x
      ((hasDerivAt_id' x).sub_const xBar)).const_mul K) using 1
    · rfl
    · dsimp only [f₂'']; rw [deriv2_h2Func]; ring
  have hd2f₃ : ∀ x : ℝ, HasDerivAt f₃' (f₃'' x) x := fun x ↦
    (((hasDerivAt_exp_sub (lambdaGamma δ σ η γ) b x).const_mul
      (c23Coeff δ σ μ η γ b * lambdaGamma δ σ η γ)).add_const (γ / (γ + δ))).congr_deriv
      (by dsimp only [f₃'']; ring)
  have hva : f₁ xBar = f₂ xBar := by
    dsimp only [f₁, f₂, K]; rw [sub_self]; exact lowMarginLeftBranch_xBar hδ hσ hη hημ hμ2η M
  have hvb : f₂ b = f₃ b := by
    dsimp only [f₂, f₃, K, M]
    rw [sub_self, mul_zero, Real.exp_zero, mul_one, c23Coeff_apply]; field_simp [hδγ, hγδ]; ring
  have hda : f₁' xBar = f₂' xBar := by
    dsimp only [f₁', f₂', K, M]; rw [eqxoInv_apply,
      exp_neg_eqxoParamInv_xBar hδ hσ hη hημ hμ2η (lowMarginM δ σ μ η γ b),
      sub_self, deriv_h2Func_zero hδ hσ hη, mul_one]
  have hdb : f₂' b = f₃' b := by
    dsimp only [f₂', f₃', K, M]; rw [sub_self, mul_zero, Real.exp_zero, mul_one, c23Coeff_apply]
    have hmul : Real.exp (lowMarginM δ σ μ η γ b) *
        ((c22Coeff δ σ μ η) ^ (-1 / (1 + δ * etaBar σ μ)) * (deriv (h2Func δ σ μ η) (b - xBar) -
          (lambdaGamma δ σ η γ * δ / (δ + γ)) * h2Func δ σ μ η (b - xBar))) =
        γ / (γ + δ) - lambdaGamma δ σ η γ * η * γ / (δ + γ) ^ 2 := by
      rw [exp_lowMarginM hδ hσ hη hημ hμ2η hγ hb.le,
        div_mul_cancel₀ _ (lowMarginM_den_pos hδ hσ hη hημ hμ2η hγ hb.le).ne']
    linear_combination hmul
  have hd2a : f₁'' xBar = f₂'' xBar := by
    dsimp only [f₁'', f₂'', K, M]
    have hfn : eqxoFunc δ σ μ η γ b = eqxoParam δ σ μ η (lowMarginM δ σ μ η γ b) := rfl
    rw [eqxoInv_apply, hfn, sub_self,
      exp_neg_eqxoParamInv_xBar hδ hσ hη hημ hμ2η (lowMarginM δ σ μ η γ b),
      eqxoParamInv_xBarThreshold hδ hσ hη hημ hμ2η (lowMarginM δ σ μ η γ b),
      deriv_eqxoParam_zBar hδ hσ hη hημ hμ2η (lowMarginM δ σ μ η γ b),
      deriv2_h2Func_zero hδ hσ hη]; field_simp [hσ.ne', hμ.ne']
  have hd2b : f₂'' b = f₃'' b := by
    have hode2 : (1 / 2) * σ ^ 2 * f₂'' b + η * f₂' b - δ * f₂ b = 0 := by
      dsimp only [f₂'', f₂', f₂]
      linear_combination K * h2Func_ode (μ := μ) (η := η) hδ.le hσ.ne' (b - xBar)
    have hode3 :=
      rightBranch_ode (η := η) (b := b) (A := f₂ b) (c3 := c23Coeff δ σ μ η γ b) hδ hσ hγ b
    change (1 / 2) * σ ^ 2 * f₃'' b + η * f₃' b - δ * f₃ b + γ * (b - b + f₂ b - f₃ b) = 0 at hode3
    rw [← hvb, ← hdb] at hode3
    exact sub_eq_zero.mp ((mul_eq_zero.mp
      (show (1 / 2) * σ ^ 2 * (f₂'' b - f₃'' b) = 0 by linarith)).resolve_left (by positivity))
  have hv_eq := funext fun x ↦ lowMarginHighGammaSol_apply δ σ μ η γ b x
  have hv_cont : Continuous (lowMarginHighGammaSol δ σ μ η γ b) := by
    rw [hv_eq]; exact continuous_piecewise_two_knots hb
      (continuous_iff_continuousAt.mpr fun x ↦ (hdf₁ x).continuousAt).continuousOn
      (continuous_iff_continuousAt.mpr fun x ↦ (hdf₂ x).continuousAt).continuousOn
      (continuous_iff_continuousAt.mpr fun x ↦ (hdf₃ x).continuousAt).continuousOn hva hvb
  have hv'_has : ∀ x > 0, HasDerivAt (lowMarginHighGammaSol δ σ μ η γ b)
      (if x < xBar then f₁' x else if x < b then f₂' x else f₃' x) x := fun x hx ↦ by
    rw [hv_eq]; exact hasDerivAt_piecewise_two_knots_Ioi hxBar_pos hb
      (fun t _ ↦ hdf₁ t) (fun t _ ↦ hdf₂ t) (fun t _ ↦ hdf₃ t) hva hvb hda hdb hx
  have hv''_has : ∀ x > 0, HasDerivAt
      (fun t ↦ if t < xBar then f₁' t else if t < b then f₂' t else f₃' t)
      (if x < xBar then f₁'' x else if x < b then f₂'' x else f₃'' x) x := fun x hx ↦
    hasDerivAt_piecewise_two_knots_Ioi hxBar_pos hb
      (fun t _ ↦ hd2f₁ t) (fun t _ ↦ hd2f₂ t) (fun t _ ↦ hd2f₃ t) hda hdb hd2a hd2b hx
  have hv''_cont : Continuous
      (fun t ↦ if t < xBar then f₁'' t else if t < b then f₂'' t else f₃'' t) := by
    refine continuous_piecewise_two_knots hb ?_ ?_ ?_ hd2a hd2b
    · refine Continuous.continuousOn ?_
      have hfn : eqxoFunc δ σ μ η γ b = eqxoParam δ σ μ η M := rfl
      dsimp only [f₁'', eqxoInv_apply]; rw [hfn]; have hc := continuous_eqxoParamInv hδ hσ hη hημ M
      have hd_cont : Continuous (fun z ↦ deriv (eqxoParam δ σ μ η M) z) := by
        rw [show (fun z ↦ deriv (eqxoParam δ σ μ η M) z) = _ from
          funext (deriv_eqxoParam δ σ μ η M)]; fun_prop
      exact (Real.continuous_exp.comp hc.neg).neg.div (hd_cont.comp hc) fun _ ↦
        (deriv_eqxoParam_pos hδ hσ hη hημ M _).ne'
    · refine Continuous.continuousOn ?_; dsimp only [f₂'']
      rw [show deriv (deriv (h2Func δ σ μ η)) = _ from funext (deriv2_h2Func δ σ μ η)]; fun_prop
    · refine Continuous.continuousOn ?_; dsimp only [f₃'']; fun_prop
  have hdv_eq : ∀ x > 0, deriv (lowMarginHighGammaSol δ σ μ η γ b) x =
      if x < xBar then f₁' x else if x < b then f₂' x else f₃' x := fun x hx ↦ (hv'_has x hx).deriv
  have hd2v_eq : ∀ x > 0, deriv (deriv (lowMarginHighGammaSol δ σ μ η γ b)) x =
      if x < xBar then f₁'' x else if x < b then f₂'' x else f₃'' x :=
    fun x hx ↦ deriv2_eq_on_Ioi hv'_has hv''_has hx
  exact ⟨hv_cont, contDiffOn_Ioi_of_hasDerivAt hv'_has hv''_has hv''_cont.continuousOn,
    ContinuousOn.congr (fun x hx ↦ (hv''_has x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ hdv_eq x hx),
    hv''_cont.continuousOn.congr (fun x hx ↦ hd2v_eq x hx), hdv_eq, hd2v_eq⟩

/-- **Proposition 3.5 (`pr2`)**: For `\eta < \mu < 2\eta`, `\gamma > 0`, and `b > \bar{x}`,
`lowMarginHighGammaSol δ σ μ η γ b` is `C^2` on `(0, \infty)`, continuous on `[0, \infty)`,
satisfies `v(0) = 0`, and solves the fixed-barrier NLPDS `\eqref{nc1}`–`\eqref{nc3}`. -/
theorem pr2 {δ σ μ η γ b : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η < μ)
    (hμ2η : μ < 2 * η) (hγ : 0 < γ) (hb : xBarThreshold δ σ μ η < b) :
    let v := lowMarginHighGammaSol δ σ μ η γ b
    ContDiffOn ℝ 2 v (Set.Ioi 0) ∧ ContinuousOn v (Set.Ici 0) ∧ v 0 = 0 ∧
      isNlpdsSolution δ σ μ η γ v (xBarThreshold δ σ μ η) b := by
  dsimp only; obtain ⟨hv_cont, hv_c2, _, _, hdv, hd2v⟩ :=
    lowMarginHighGammaSol_smooth_and_derivs hδ hσ hη hημ hμ2η hγ hb
  have hxBar_pos := xBarThreshold_pos hδ hσ hη hημ hμ2η
  have hv0 : lowMarginHighGammaSol δ σ μ η γ b 0 = 0 := by
    rw [lowMarginHighGammaSol_apply, ite_eq_left hxBar_pos]
    exact lowMarginLeftBranch_zero hδ hσ hη hημ _
  refine ⟨hv_c2, hv_cont.continuousOn, hv0, hv0, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [ite_eq_right (not_lt.mpr (hx.2.trans hb).le), add_zero, hdv x hx.1, ite_eq_left hx.2,
      hd2v x hx.1, ite_eq_left hx.2, lowMarginHighGammaSol_apply, ite_eq_left hx.2]
    have hode := lowMarginLeftBranch_ode hδ hσ hη hημ (lowMarginM δ σ μ η γ b) x
    rw [deriv_lowMarginLeftBranch hδ hσ hη hημ, deriv2_lowMarginLeftBranch hδ hσ hη hημ] at hode
    have hfn : eqxoFunc δ σ μ η γ b = eqxoParam δ σ μ η (lowMarginM δ σ μ η γ b) := rfl
    rwa [eqxoInv_apply, hfn]
  · have hx0 := hxBar_pos.trans hx; have hnot_xBar := not_lt_of_gt hx
    by_cases hxb : x < b
    · rw [ite_eq_right (not_lt_of_gt hxb), add_zero, hdv x hx0, ite_eq_right hnot_xBar,
        ite_eq_left hxb, hd2v x hx0, ite_eq_right hnot_xBar, ite_eq_left hxb,
        lowMarginHighGammaSol_apply, ite_eq_right hnot_xBar, ite_eq_left hxb]
      set K := Real.exp (lowMarginM δ σ μ η γ b) * (c22Coeff δ σ μ η) ^ (-1 / (1 + δ * etaBar σ μ))
      linear_combination K * h2Func_ode (μ := μ) (η := η) hδ.le hσ.ne' (x - xBarThreshold δ σ μ η)
    · rw [hdv x hx0, ite_eq_right hnot_xBar, ite_eq_right hxb, hd2v x hx0, ite_eq_right hnot_xBar,
        ite_eq_right hxb, lowMarginHighGammaSol_apply, ite_eq_right hnot_xBar, ite_eq_right hxb]
      have hδγ := (add_pos hδ hγ).ne'; have hγδ := (add_pos hγ hδ).ne'
      set K := Real.exp (lowMarginM δ σ μ η γ b) * (c22Coeff δ σ μ η) ^ (-1 / (1 + δ * etaBar σ μ))
      have hvb : lowMarginHighGammaSol δ σ μ η γ b b =
          K * h2Func δ σ μ η (b - xBarThreshold δ σ μ η) := by
        dsimp only [K]; rw [lowMarginHighGammaSol_apply, ite_eq_right (not_lt_of_gt hb),
          ite_eq_right (lt_irrefl b), sub_self, mul_zero, Real.exp_zero, mul_one, c23Coeff_apply]
        field_simp [hδγ, hγδ]; ring
      rw [hvb]; set c3 := c23Coeff δ σ μ η γ b; set lam := lambdaGamma δ σ η γ
      set rbranch := c3 * Real.exp (lam * (x - b)) +
        (γ / (γ + δ)) * (x - b + K * h2Func δ σ μ η (b - xBarThreshold δ σ μ η) + η / (δ + γ))
      have h_if : (if b < x then
            γ * (x - b + K * h2Func δ σ μ η (b - xBarThreshold δ σ μ η) - rbranch)
          else 0) = γ * (x - b + K * h2Func δ σ μ η (b - xBarThreshold δ σ μ η) - rbranch) := by
        rcases eq_or_lt_of_le (not_lt.mp hxb) with rfl | hlt
        · dsimp only [rbranch, c3, K]; rw [ite_eq_right (lt_irrefl b), sub_self, mul_zero,
            Real.exp_zero, mul_one, c23Coeff_apply]; field_simp [hδγ, hγδ]; ring
        · exact ite_eq_left hlt
      rw [h_if]; exact rightBranch_ode hδ hσ hγ x

/-- **Remark 3.6 (`rem_c5_2`)**: On `(0, \bar{x})`, `\eqxo` is strictly increasing, `v_{\gamma, b}`
satisfies `\eqref{c5.2}`, is strictly increasing and strictly concave, and its unconstrained
retention ratio `-(\mu v') / (\sigma^2 v'')` is strictly less than `1` on `(0, \bar{x})` and equals
`1` at `\bar{x}`. -/
theorem rem_c5_2 {δ σ μ η γ b : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η < μ)
    (hμ2η : μ < 2 * η) (hγ : 0 < γ) (hb : xBarThreshold δ σ μ η < b) :
    let xBar := xBarThreshold δ σ μ η; let v := lowMarginHighGammaSol δ σ μ η γ b
    StrictMono (eqxoFunc δ σ μ η γ b) ∧
      (∀ x ∈ Set.Ioo 0 xBar, deriv v x = Real.exp (-eqxoInv δ σ μ η γ b x)) ∧
      (∀ x ∈ Set.Ioo 0 xBar, deriv (deriv v) x =
        -Real.exp (-eqxoInv δ σ μ η γ b x) / deriv (eqxoFunc δ σ μ η γ b) (eqxoInv δ σ μ η γ b x)) ∧
      StrictMonoOn v (Set.Ioo 0 xBar) ∧ (∀ x ∈ Set.Ioo 0 xBar, deriv (deriv v) x < 0) ∧
      (∀ x ∈ Set.Ioo 0 xBar, -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x) < 1) ∧
      -μ * deriv v xBar / (σ ^ 2 * deriv (deriv v) xBar) = 1 := by
  dsimp only; obtain ⟨hv_cont, _, _, _, hdv, hd2v⟩ :=
    lowMarginHighGammaSol_smooth_and_derivs hδ hσ hη hημ hμ2η hγ hb
  have hxBar_pos := xBarThreshold_pos hδ hσ hη hημ hμ2η; have hμ : 0 < μ := hη.trans hημ
  set M := lowMarginM δ σ μ η γ b; have hfn : eqxoFunc δ σ μ η γ b = eqxoParam δ σ μ η M := rfl
  have hdv_lt : ∀ x ∈ Set.Ioo 0 (xBarThreshold δ σ μ η),
      deriv (lowMarginHighGammaSol δ σ μ η γ b) x = Real.exp (-eqxoInv δ σ μ η γ b x) :=
    fun x hx ↦ by rw [hdv x hx.1, ite_eq_left hx.2]
  have hd2v_lt : ∀ x ∈ Set.Ioo 0 (xBarThreshold δ σ μ η),
      deriv (deriv (lowMarginHighGammaSol δ σ μ η γ b)) x =
        -Real.exp (-eqxoInv δ σ μ η γ b x) /
          deriv (eqxoFunc δ σ μ η γ b) (eqxoInv δ σ μ η γ b x) :=
    fun x hx ↦ by rw [hd2v x hx.1, ite_eq_left hx.2]
  have hd2_neg : ∀ x ∈ Set.Ioo 0 (xBarThreshold δ σ μ η),
      deriv (deriv (lowMarginHighGammaSol δ σ μ η γ b)) x < 0 := fun x hx ↦ by
    rw [hd2v_lt x hx, hfn]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (Real.exp_pos _))
      (deriv_eqxoParam_pos hδ hσ hη hημ M _)
  refine ⟨strictMono_eqxoParam hδ hσ hη hημ M, hdv_lt, hd2v_lt,
    strictMonoOn_of_deriv_pos (convex_Ioo 0 _) hv_cont.continuousOn fun x hx ↦ ?_,
    hd2_neg, fun x hx ↦ ?_, ?_⟩
  · rw [interior_Ioo] at hx; rw [hdv_lt x hx]; exact Real.exp_pos _
  · rw [hdv_lt x hx, hd2v_lt x hx, hfn]
    have hexp_ne : Real.exp (-eqxoInv δ σ μ η γ b x) ≠ 0 := Real.exp_ne_zero _
    have hEd_pos := deriv_eqxoParam_pos hδ hσ hη hημ M (eqxoInv δ σ μ η γ b x)
    have hrat : -μ * Real.exp (-eqxoInv δ σ μ η γ b x) /
        (σ ^ 2 * (-Real.exp (-eqxoInv δ σ μ η γ b x) /
          deriv (eqxoParam δ σ μ η M) (eqxoInv δ σ μ η γ b x))) =
        (μ / σ ^ 2) * deriv (eqxoParam δ σ μ η M) (eqxoInv δ σ μ η γ b x) := by
      field_simp [hσ.ne', hexp_ne, hEd_pos.ne']
    rw [hrat]
    have hz_lt : eqxoInv δ σ μ η γ b x <
        Real.log (c22Coeff δ σ μ η) / (1 + δ * etaBar σ μ) - M := by
      rw [eqxoInv_apply, ← eqxoParamInv_xBarThreshold hδ hσ hη hημ hμ2η M]
      exact strictMono_eqxoParamInv hδ hσ hη hημ M hx.2
    have hEd_lt : deriv (eqxoParam δ σ μ η M) (eqxoInv δ σ μ η γ b x) < σ ^ 2 / μ := by
      rw [← deriv_eqxoParam_zBar hδ hσ hη hημ hμ2η M, deriv_eqxoParam, deriv_eqxoParam]
      refine mul_lt_mul_of_pos_left ?_ (c21Coeff_pos hδ hσ hη hημ)
      refine add_lt_add_left (mul_lt_mul_of_pos_left ?_ (mul_pos hδ (etaBar_pos hσ hμ))) 1
      exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (by linarith)
        (by have := etaBar_pos hσ hμ; positivity))
    calc (μ / σ ^ 2) * deriv (eqxoParam δ σ μ η M) (eqxoInv δ σ μ η γ b x)
        < (μ / σ ^ 2) * (σ ^ 2 / μ) := mul_lt_mul_of_pos_left hEd_lt (by positivity)
      _ = 1 := by field_simp [hμ.ne', hσ.ne']
  · set K := Real.exp (lowMarginM δ σ μ η γ b) * (c22Coeff δ σ μ η) ^ (-1 / (1 + δ * etaBar σ μ))
    have hK_ne : K ≠ 0 :=
      (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (c22Coeff_pos hδ hσ hη hημ hμ2η) _)).ne'
    rw [hdv (xBarThreshold δ σ μ η) hxBar_pos, ite_eq_right (lt_irrefl _), ite_eq_left hb,
      hd2v (xBarThreshold δ σ μ η) hxBar_pos, ite_eq_right (lt_irrefl _), ite_eq_left hb,
      sub_self, deriv_h2Func_zero hδ hσ hη, mul_one, deriv2_h2Func_zero hδ hσ hη]
    change -μ * K / (σ ^ 2 * (K * (-μ / σ ^ 2))) = 1; field_simp [hK_ne, hσ.ne', hμ.ne']

/-! ### Part 4: Smooth-Fit Function `g_2` and Lemma 3.7 (`l3`) -/

/-- Smooth-fit ratio `g_2(b) = h_2(b) / h'_2(b)` (`\eqref{eq13.1}`). -/
def g2Func (δ σ μ η b : ℝ) : ℝ := h2Func δ σ μ η b / deriv (h2Func δ σ μ η) b
/-- Definitional unfolding lemma for `g2Func`. -/
theorem g2Func_def : g2Func = fun δ σ μ η b ↦ h2Func δ σ μ η b / deriv (h2Func δ σ μ η) b := by rfl
@[simp, grind =] theorem g2Func_apply (δ σ μ η b : ℝ) :
    g2Func δ σ μ η b = h2Func δ σ μ η b / deriv (h2Func δ σ μ η) b := by rfl
private lemma hasDerivAt_g2Func {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (b : ℝ) :
    HasDerivAt (g2Func δ σ μ η) (a1Coeff δ σ μ η * a2Coeff δ σ μ η *
      Real.exp ((thetaPos δ σ η + thetaNeg δ σ η) * b) / (deriv (h2Func δ σ μ η) b) ^ 2) b := by
  have hdiv := (hasDerivAt_h2Func δ σ μ η b).div (hasDerivAt_deriv_h2Func δ σ μ η b)
    (deriv_h2Func_pos hδ hσ hη hημ hμ2η b).ne'
  rw [g2Func_def]; refine hdiv.congr_deriv ?_
  have htp_tn := (thetaPos_sub_thetaNeg_pos hδ hσ hη).ne'
  have hexp : Real.exp ((thetaPos δ σ η + thetaNeg δ σ η) * b) =
      Real.exp (thetaPos δ σ η * b) * Real.exp (thetaNeg δ σ η * b) := by
    rw [← Real.exp_add]; ring_nf
  have hnum : ((a1Coeff δ σ μ η * thetaPos δ σ η * Real.exp (thetaPos δ σ η * b) -
        a2Coeff δ σ μ η * thetaNeg δ σ η * Real.exp (thetaNeg δ σ η * b)) /
        (thetaPos δ σ η - thetaNeg δ σ η)) * deriv (h2Func δ σ μ η) b -
      h2Func δ σ μ η b * ((a1Coeff δ σ μ η * (thetaPos δ σ η) ^ 2 * Real.exp (thetaPos δ σ η * b) -
        a2Coeff δ σ μ η * (thetaNeg δ σ η) ^ 2 * Real.exp (thetaNeg δ σ η * b)) /
        (thetaPos δ σ η - thetaNeg δ σ η)) =
      a1Coeff δ σ μ η * a2Coeff δ σ μ η * Real.exp ((thetaPos δ σ η + thetaNeg δ σ η) * b) := by
    rw [deriv_h2Func, h2Func_apply, hexp]; field_simp [htp_tn]; ring
  rw [hnum]
private lemma continuous_g2Func {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) : Continuous (g2Func δ σ μ η) :=
  continuous_iff_continuousAt.mpr fun b ↦ (hasDerivAt_g2Func hδ hσ hη hημ hμ2η b).continuousAt
private lemma strictMono_g2Func {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) : StrictMono (g2Func δ σ μ η) := by
  refine strictMono_of_deriv_pos fun b ↦ ?_; rw [(hasDerivAt_g2Func hδ hσ hη hημ hμ2η b).deriv]
  have ha1 := a1Coeff_pos hδ hσ hη hμ2η; have ha2 := a2Coeff_pos hδ hσ hη hημ hμ2η
  have hdh2 := deriv_h2Func_pos hδ hσ hη hημ hμ2η b; positivity

/-- **Lemma 3.7 (`l3`)**: `g_2` is strictly increasing on `(0, \infty)` with right limit
`(2\eta - \mu) / (2\delta)` at `0` and limit `1 / \theta_+` at `\infty`. -/
theorem l3 {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η < μ)
    (hμ2η : μ < 2 * η) :
    StrictMonoOn (g2Func δ σ μ η) (Set.Ioi 0) ∧
      Tendsto (g2Func δ σ μ η) (𝓝[>] 0) (𝓝 ((2 * η - μ) / (2 * δ))) ∧
      Tendsto (g2Func δ σ μ η) atTop (𝓝 (1 / thetaPos δ σ η)) := by
  refine ⟨(strictMono_g2Func hδ hσ hη hημ hμ2η).strictMonoOn _, ?_, ?_⟩
  · have hg0 : g2Func δ σ μ η 0 = (2 * η - μ) / (2 * δ) := by
      rw [g2Func_apply, h2Func_zero hδ hσ hη, deriv_h2Func_zero hδ hσ hη, div_one]
    rw [← hg0]
    exact (continuous_g2Func hδ hσ hη hημ hμ2η).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · have htp_tn := (thetaPos_sub_thetaNeg_pos hδ hσ hη).ne'
    have h_eq : g2Func δ σ μ η = fun b : ℝ ↦
        (a1Coeff δ σ μ η - a2Coeff δ σ μ η * Real.exp ((thetaNeg δ σ η - thetaPos δ σ η) * b)) /
          (a1Coeff δ σ μ η * thetaPos δ σ η - a2Coeff δ σ μ η * thetaNeg δ σ η *
            Real.exp ((thetaNeg δ σ η - thetaPos δ σ η) * b)) := by
      ext b; rw [g2Func_apply, h2Func_apply, deriv_h2Func]
      have hexp : Real.exp (thetaNeg δ σ η * b) = Real.exp (thetaPos δ σ η * b) *
          Real.exp ((thetaNeg δ σ η - thetaPos δ σ η) * b) := by rw [← Real.exp_add]; ring_nf
      rw [hexp]; field_simp [htp_tn, Real.exp_ne_zero (thetaPos δ σ η * b)]
    rw [h_eq]
    have hneg : thetaNeg δ σ η - thetaPos δ σ η < 0 := by
      linarith [thetaPos_sub_thetaNeg_pos hδ hσ hη]
    have hexp_tend : Tendsto (fun b : ℝ ↦ Real.exp ((thetaNeg δ σ η - thetaPos δ σ η) * b))
        atTop (𝓝 0) := Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hneg tendsto_id)
    have hnum : Tendsto (fun b : ℝ ↦ a1Coeff δ σ μ η -
        a2Coeff δ σ μ η * Real.exp ((thetaNeg δ σ η - thetaPos δ σ η) * b))
        atTop (𝓝 (a1Coeff δ σ μ η)) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hexp_tend)
    have hden : Tendsto (fun b : ℝ ↦ a1Coeff δ σ μ η * thetaPos δ σ η -
        a2Coeff δ σ μ η * thetaNeg δ σ η * Real.exp ((thetaNeg δ σ η - thetaPos δ σ η) * b))
        atTop (𝓝 (a1Coeff δ σ μ η * thetaPos δ σ η)) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hexp_tend)
    have ha1 := (a1Coeff_pos hδ hσ hη hμ2η).ne'
    have htp : thetaPos δ σ η ≠ 0 := (thetaPos_pos hδ hσ).ne'
    have hlim := hnum.div hden (mul_ne_zero ha1 htp)
    rwa [show a1Coeff δ σ μ η / (a1Coeff δ σ μ η * thetaPos δ σ η) = 1 / thetaPos δ σ η by
      field_simp [ha1, htp]] at hlim

/-- Unique solvability of `g_2(b) = y` on `(0, \infty)` for
`y \in ((2\eta - \mu) / (2\delta), 1 / \theta_+)`. -/
theorem exists_unique_g2Func_eq {δ σ μ η y : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η)
    (hy : y ∈ Set.Ioo ((2 * η - μ) / (2 * δ)) (1 / thetaPos δ σ η)) :
    ∃! b : ℝ, 0 < b ∧ g2Func δ σ μ η b = y := by
  obtain ⟨hg_mono, hg_zero, hg_top⟩ := l3 hδ hσ hη hημ hμ2η
  obtain ⟨r, hr_pos, hr_lt⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hg_zero (Iio_mem_nhds hy.1)))
  set a : ℝ := r / 2; have ha_pos : 0 < a := half_pos hr_pos
  have ha_lt : g2Func δ σ μ η a < y := hr_lt
    (by rw [Real.dist_eq, sub_zero, abs_of_pos ha_pos]; exact half_lt_self hr_pos) ha_pos
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hg_top (Ioi_mem_nhds hy.2)); set c : ℝ := max (a + 1) B
  obtain ⟨b, hb_mem, hb_eq⟩ := intermediate_value_Icc
    ((le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _))
    (continuous_g2Func hδ hσ hη hημ hμ2η).continuousOn ⟨ha_lt.le, (hB c (le_max_right _ _)).le⟩
  exact ⟨b, ⟨ha_pos.trans_le hb_mem.1, hb_eq⟩, fun b' ⟨hb'_pos, hb'_eq⟩ ↦
    hg_mono.injOn hb'_pos (ha_pos.trans_le hb_mem.1) (hb'_eq.trans hb_eq.symm)⟩
/-- Inverse `g_2^{-1}(y)` of `g_2` on `((2\eta - \mu) / (2\delta), 1 / \theta_+)`. -/
def g2Inv (δ σ μ η y : ℝ) : ℝ := Classical.epsilon (fun b : ℝ ↦ 0 < b ∧ g2Func δ σ μ η b = y)
/-- Definitional unfolding lemma for `g2Inv`. -/
theorem g2Inv_def :
    g2Inv = fun δ σ μ η y ↦ Classical.epsilon (fun b : ℝ ↦ 0 < b ∧ g2Func δ σ μ η b = y) := by rfl
/-- Right-inverse specification of `g2Inv`. -/
theorem g2Inv_spec {δ σ μ η y : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η < μ)
    (hμ2η : μ < 2 * η) (hy : y ∈ Set.Ioo ((2 * η - μ) / (2 * δ)) (1 / thetaPos δ σ η)) :
    0 < g2Inv δ σ μ η y ∧ g2Func δ σ μ η (g2Inv δ σ μ η y) = y := by
  obtain ⟨b, hb, _⟩ := exists_unique_g2Func_eq hδ hσ hη hημ hμ2η hy
  exact Classical.epsilon_spec (p := fun b : ℝ ↦ 0 < b ∧ g2Func δ σ μ η b = y) ⟨b, hb⟩
/-- Left-inverse identity `g_2^{-1}(g_2(b)) = b` for `b > 0`. -/
theorem g2Inv_g2Func {δ σ μ η b : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η < μ)
    (hμ2η : μ < 2 * η) (hb : 0 < b) : g2Inv δ σ μ η (g2Func δ σ μ η b) = b := by
  obtain ⟨hg_mono, _, hg_top⟩ := l3 hδ hσ hη hημ hμ2η
  have hlow : (2 * η - μ) / (2 * δ) < g2Func δ σ μ η b := by
    have hg0 : g2Func δ σ μ η 0 = (2 * η - μ) / (2 * δ) := by
      rw [g2Func_apply, h2Func_zero hδ hσ hη, deriv_h2Func_zero hδ hσ hη, div_one]
    rw [← hg0]; exact strictMono_g2Func hδ hσ hη hημ hμ2η hb
  have hhigh : g2Func δ σ μ η b < 1 / thetaPos δ σ η := by
    by_contra hge; push Not at hge; have hb1 : (0 : ℝ) < b + 1 := by linarith
    have hgt := hg_mono hb hb1 (lt_add_one b)
    have hle := ge_of_tendsto hg_top ((eventually_ge_atTop (b + 1)).mono fun t ht ↦
      hg_mono.monotoneOn hb1 (hb1.trans_le ht) ht)
    linarith
  obtain ⟨hpos, heq⟩ := g2Inv_spec hδ hσ hη hημ hμ2η ⟨hlow, hhigh⟩
  exact hg_mono.injOn hpos hb heq

/-! ### Part 5: Critical Intensity `\gamma_1` and Proposition 3.8 (`T2`) -/

/-- Critical Poisson arrival intensity `\gamma_1 = (\delta / \mu)(2\delta\sigma^2 / \mu + 2\eta
- \mu)` solving `f_1(\gamma_1) = (2\eta - \mu) / (2\delta)` (lines 616, 1506). -/
def gamma1Threshold (δ σ μ η : ℝ) : ℝ := (δ / μ) * (2 * δ * σ ^ 2 / μ + 2 * η - μ)
/-- Definitional unfolding lemma for `gamma1Threshold`. -/
theorem gamma1Threshold_def :
    gamma1Threshold = fun δ σ μ η ↦ (δ / μ) * (2 * δ * σ ^ 2 / μ + 2 * η - μ) := by rfl
@[simp, grind =] theorem gamma1Threshold_apply (δ σ μ η : ℝ) :
    gamma1Threshold δ σ μ η = (δ / μ) * (2 * δ * σ ^ 2 / μ + 2 * η - μ) := by rfl
/-- Positivity of `\gamma_1` for `\mu < 2\eta`. -/
theorem gamma1Threshold_pos {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hμ2η : μ < 2 * η) : 0 < gamma1Threshold δ σ μ η := by
  have hinner : 0 < 2 * δ * σ ^ 2 / μ + 2 * η - μ := by
    linarith [show 0 < 2 * δ * σ ^ 2 / μ by positivity]
  rw [gamma1Threshold_apply]; exact mul_pos (div_pos hδ hμ) hinner
/-- Closed form of `\sqrt{\eta^2 + 2\sigma^2(\delta + \gamma_1)} = \eta + 2\delta\sigma^2 / \mu`. -/
theorem sqrt_disc_gamma1Threshold {δ σ μ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hμ : 0 < μ) :
    Real.sqrt (η ^ 2 + 2 * σ ^ 2 * (δ + gamma1Threshold δ σ μ η)) = η + 2 * δ * σ ^ 2 / μ := by
  have hsq : η ^ 2 + 2 * σ ^ 2 * (δ + gamma1Threshold δ σ μ η) =
      (η + 2 * δ * σ ^ 2 / μ) ^ 2 := by rw [gamma1Threshold_apply]; field_simp [hμ.ne']; ring
  rw [hsq]; exact Real.sqrt_sq (by positivity)
/-- Closed form of `\lambda_{\gamma_1}`. -/
theorem lambdaGamma_gamma1Threshold {δ σ μ η : ℝ} (hδ : 0 ≤ δ) (hσ : 0 < σ) (hη : 0 ≤ η)
    (hμ : 0 < μ) :
    lambdaGamma δ σ η (gamma1Threshold δ σ μ η) = -2 * (η * μ + δ * σ ^ 2) / (μ * σ ^ 2) := by
  rw [lambdaGamma_def, sqrt_disc_gamma1Threshold hδ hη hμ]; field_simp [hσ.ne', hμ.ne']; ring
/-- Identity `f_1(\gamma_1) = (2\eta - \mu) / (2\delta)`. -/
theorem f1Func_gamma1Threshold {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hμ : 0 < μ) (hμ2η : μ < 2 * η) :
    f1Func δ σ η (gamma1Threshold δ σ μ η) = (2 * η - μ) / (2 * δ) := by
  have hγ1_pos := gamma1Threshold_pos hδ hσ hμ hμ2η
  rw [f1Func_eq hδ hσ hη hγ1_pos, sqrt_disc_gamma1Threshold hδ.le hη.le hμ]
  have hS_pos : 0 < η * μ + δ * σ ^ 2 := by positivity
  have hδγ1 : δ + gamma1Threshold δ σ μ η = 2 * δ * (η * μ + δ * σ ^ 2) / μ ^ 2 := by
    rw [gamma1Threshold_apply]; field_simp [hμ.ne']; ring
  have hden2 : η + (η + 2 * δ * σ ^ 2 / μ) = 2 * (η * μ + δ * σ ^ 2) / μ := by
    field_simp [hμ.ne']; ring
  rw [hδγ1, hden2, gamma1Threshold_apply]; field_simp [hδ.ne', hμ.ne', hS_pos.ne']; ring
/-- Uniqueness of `\gamma_1 > 0` solving `f_1(\gamma) = (2\eta - \mu) / (2\delta)`. -/
theorem gamma1Threshold_unique {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hμ : 0 < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ)
    (hf : f1Func δ σ η γ = (2 * η - μ) / (2 * δ)) : γ = gamma1Threshold δ σ μ η :=
  (l2 hδ hσ hη).1.injOn hγ (gamma1Threshold_pos hδ hσ hμ hμ2η)
    (hf.trans (f1Func_gamma1Threshold hδ hσ hη hμ hμ2η).symm)

/-- Optimal dividend barrier `b_\gamma = \bar{x} + g_2^{-1}(f_1(\gamma))` (`\eqref{b1}`). -/
def lowMarginBarrierHigh (δ σ μ η γ : ℝ) : ℝ :=
  xBarThreshold δ σ μ η + g2Inv δ σ μ η (f1Func δ σ η γ)
/-- Definitional unfolding lemma for `lowMarginBarrierHigh`. -/
theorem lowMarginBarrierHigh_def : lowMarginBarrierHigh = fun δ σ μ η γ ↦
    xBarThreshold δ σ μ η + g2Inv δ σ μ η (f1Func δ σ η γ) := by rfl
@[simp, grind =] theorem lowMarginBarrierHigh_apply (δ σ μ η γ : ℝ) :
    lowMarginBarrierHigh δ σ μ η γ =
      xBarThreshold δ σ μ η + g2Inv δ σ μ η (f1Func δ σ η γ) := by rfl
private lemma f1Func_mem_g2_range {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ1 : gamma1Threshold δ σ μ η < γ) :
    f1Func δ σ η γ ∈ Set.Ioo ((2 * η - μ) / (2 * δ)) (1 / thetaPos δ σ η) := by
  have hμ : 0 < μ := hη.trans hημ
  have hγ1_pos := gamma1Threshold_pos hδ hσ hμ hμ2η; have hγ_pos := hγ1_pos.trans hγ1
  obtain ⟨hf_mono, _, _, _, hηδ_tp, _, _⟩ := l2 hδ hσ hη
  refine ⟨by rw [← f1Func_gamma1Threshold hδ hσ hη hμ hμ2η]; exact hf_mono hγ1_pos hγ_pos hγ1, ?_⟩
  have hlt : f1Func δ σ η γ < η / δ := by
    rw [f1Func_eq hδ hσ hη hγ_pos]
    have h1 : η * γ / (δ * (δ + γ)) < η / δ := by
      rw [div_lt_div_iff₀ (mul_pos hδ (add_pos hδ hγ_pos)) hδ]
      linarith [mul_pos hη (sq_pos_of_pos hδ)]
    linarith [show 0 < σ ^ 2 / (η + Real.sqrt (η ^ 2 + 2 * σ ^ 2 * (δ + γ))) by positivity]
  exact hlt.trans hηδ_tp
/-- Strict ordering `\bar{x} < b_\gamma` for `\gamma > \gamma_1`. -/
theorem xBarThreshold_lt_lowMarginBarrierHigh {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ1 : gamma1Threshold δ σ μ η < γ) :
    xBarThreshold δ σ μ η < lowMarginBarrierHigh δ σ μ η γ := by
  rw [lowMarginBarrierHigh_apply]
  exact lt_add_of_pos_right _
    (g2Inv_spec hδ hσ hη hημ hμ2η (f1Func_mem_g2_range hδ hσ hη hημ hμ2η hγ1)).1
/-- Smooth-fit identity `g_2(b_\gamma - \bar{x}) = f_1(\gamma)` for `\gamma > \gamma_1`. -/
theorem g2Func_sub_lowMarginBarrierHigh {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ1 : gamma1Threshold δ σ μ η < γ) :
    g2Func δ σ μ η (lowMarginBarrierHigh δ σ μ η γ - xBarThreshold δ σ μ η) =
      f1Func δ σ η γ := by
  rw [lowMarginBarrierHigh_apply, add_sub_cancel_left]
  exact (g2Inv_spec hδ hσ hη hημ hμ2η (f1Func_mem_g2_range hδ hσ hη hημ hμ2η hγ1)).2

private lemma antitoneOn_Ioi_of_three_closed {q : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (h1 : AntitoneOn q (Set.Ioc 0 a)) (h2 : AntitoneOn q (Set.Icc a b))
    (h3 : AntitoneOn q (Set.Ici b)) : AntitoneOn q (Set.Ioi 0) := fun x hx y hy hxy ↦ by
  have ha2 : a ∈ Set.Icc a b := ⟨le_rfl, hab.le⟩; have hb2 : b ∈ Set.Icc a b := ⟨hab.le, le_rfl⟩
  rcases le_or_gt x a with hxa | hax
  · rcases le_or_gt y a with hya | hay
    · exact h1 ⟨hx, hxa⟩ ⟨hy, hya⟩ hxy
    · rcases le_or_gt y b with hyb | hby
      · exact (h2 ha2 ⟨hay.le, hyb⟩ hay.le).trans (h1 ⟨hx, hxa⟩ ⟨ha, le_rfl⟩ hxa)
      · exact ((h3 le_rfl hby.le hby.le).trans (h2 ha2 hb2 hab.le)).trans
          (h1 ⟨hx, hxa⟩ ⟨ha, le_rfl⟩ hxa)
  · rcases le_or_gt x b with hxb | hbx
    · rcases le_or_gt y b with hyb | hby
      · exact h2 ⟨hax.le, hxb⟩ ⟨(hax.trans_le hxy).le, hyb⟩ hxy
      · exact (h3 le_rfl hby.le hby.le).trans (h2 ⟨hax.le, hxb⟩ hb2 hxb)
    · exact h3 hbx.le (hbx.le.trans hxy) hxy
private lemma antitoneOn_Icc_of_Ico {q : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousWithinAt q (Set.Icc a b) b) (hico : AntitoneOn q (Set.Ico a b)) :
    AntitoneOn q (Set.Icc a b) := fun x hx y hy hxy ↦ by
  rcases eq_or_lt_of_le hy.2 with rfl | hyb
  · rcases eq_or_lt_of_le hxy with rfl | hxy_lt
    · exact le_rfl
    · have htend : Tendsto (fun n : ℕ ↦ y - (y - x) / ((n : ℝ) + 2)) atTop (𝓝[Set.Icc a y] y) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun n ↦ ?_⟩
        · have h1 := (tendsto_add_atTop_iff_nat 1).mpr
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          have h2 : Tendsto (fun n : ℕ ↦ (y - x) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
            simpa [div_eq_mul_inv] using
              (tendsto_const_nhds (x := y - x)).mul (h1.congr fun n ↦ by push_cast; ring)
          simpa using tendsto_const_nhds.sub h2
        · have hlt := div_lt_self (sub_pos.mpr hxy_lt) (by linarith : (1 : ℝ) < n + 2)
          have hpos := div_pos (sub_pos.mpr hxy_lt) (by positivity : (0 : ℝ) < n + 2)
          exact ⟨by linarith [hx.1], by linarith⟩
      refine le_of_tendsto (hcont.tendsto.comp htend) (.of_forall fun n ↦ ?_)
      have hlt := div_lt_self (sub_pos.mpr hxy_lt) (by linarith : (1 : ℝ) < n + 2)
      have hpos := div_pos (sub_pos.mpr hxy_lt) (by positivity : (0 : ℝ) < n + 2)
      exact hico ⟨hx.1, hxy_lt⟩ ⟨by linarith [hx.1], by linarith⟩ (by linarith)
  · exact hico ⟨hx.1, hxy.trans_lt hyb⟩ ⟨hy.1, hyb⟩ hxy

/-- **Proposition 3.8 (`T2`)**: For `\eta < \mu < 2\eta` and `\gamma > \gamma_1`,
`v := lowMarginHighGammaSol δ σ μ η γ (lowMarginBarrierHigh δ σ μ η γ)` satisfies `\bar{x} <
b_\gamma`, solves both the HJB equation and the NLPDS with `x_\gamma = \bar{x}` and `b_\gamma =
lowMarginBarrierHigh δ σ μ η γ`, is `C^2`, strictly increasing, and strictly concave on
`(0, \infty)` with `v' / v''` decreasing on `(0, \infty)` and `\lim_{x \downarrow 0}
(\mu v'(x)) / (\sigma^2 v''(x)) = -2(\mu - \eta) / \mu > -1` (`\eqref{c2.2}`). -/
theorem T2 {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η < μ)
    (hμ2η : μ < 2 * η) (hγ1 : gamma1Threshold δ σ μ η < γ) :
    let xBar := xBarThreshold δ σ μ η; let bγ := lowMarginBarrierHigh δ σ μ η γ
    let v := lowMarginHighGammaSol δ σ μ η γ bγ
    xBar < bγ ∧ isHjbSolution δ σ μ η γ v ∧ isNlpdsSolution δ σ μ η γ v xBar bγ ∧
      ContDiffOn ℝ 2 v (Set.Ioi 0) ∧ ContinuousOn v (Set.Ici 0) ∧ StrictMonoOn v (Set.Ioi 0) ∧
      (∀ x > 0, deriv (deriv v) x < 0) ∧
      AntitoneOn (fun x ↦ deriv v x / deriv (deriv v) x) (Set.Ioi 0) ∧
      Tendsto (fun x ↦ μ * deriv v x / (σ ^ 2 * deriv (deriv v) x))
        (𝓝[>] 0) (𝓝 (-2 * (μ - η) / μ)) ∧ -1 < -2 * (μ - η) / μ ∧
      maxRetentionThreshold σ μ v = xBar ∧ dividendBarrierThreshold v = bγ := by
  dsimp only; set bγ := lowMarginBarrierHigh δ σ μ η γ; have hμ : 0 < μ := hη.trans hημ
  have hxBar_pos := xBarThreshold_pos hδ hσ hη hημ hμ2η
  have hγ_pos := (gamma1Threshold_pos hδ hσ hμ hμ2η).trans hγ1
  have hxbγ : xBarThreshold δ σ μ η < bγ :=
    xBarThreshold_lt_lowMarginBarrierHigh hδ hσ hη hημ hμ2η hγ1
  have hbγ_pos := hxBar_pos.trans hxbγ
  have hg2_eq : g2Func δ σ μ η (bγ - xBarThreshold δ σ μ η) = f1Func δ σ η γ :=
    g2Func_sub_lowMarginBarrierHigh hδ hσ hη hημ hμ2η hγ1
  obtain ⟨hv_c2, hv_cont_Ici, _, hv_nlpds⟩ := pr2 hδ hσ hη hημ hμ2η hγ_pos hxbγ
  obtain ⟨hv_cont, _, hdv_cont, hd2v_cont, hdv, hd2v⟩ :=
    lowMarginHighGammaSol_smooth_and_derivs hδ hσ hη hημ hμ2η hγ_pos hxbγ
  obtain ⟨_, hdv_lt_xBar, hd2v_lt_xBar, _, hd2_lt_xBar, hrat_lt_xBar, hrat_at_xBar⟩ :=
    rem_c5_2 hδ hσ hη hημ hμ2η hγ_pos hxbγ
  have hlam_neg := lambdaGamma_neg hδ.le hσ hη hγ_pos
  have hγδ_pos := add_pos hγ_pos hδ; have hδγ_pos := add_pos hδ hγ_pos
  have hdh2_b := deriv_h2Func_pos hδ hσ hη hημ hμ2η (bγ - xBarThreshold δ σ μ η)
  set M := lowMarginM δ σ μ η γ bγ; set C := (c22Coeff δ σ μ η) ^ (-1 / (1 + δ * etaBar σ μ))
  set K := Real.exp M * C
  have hK_eq : K = 1 / deriv (h2Func δ σ μ η) (bγ - xBarThreshold δ σ μ η) := by
    have hh2_eq : h2Func δ σ μ η (bγ - xBarThreshold δ σ μ η) =
        f1Func δ σ η γ * deriv (h2Func δ σ μ η) (bγ - xBarThreshold δ σ μ η) := by
      rw [← hg2_eq, g2Func_apply, div_mul_cancel₀ _ hdh2_b.ne']
    have hC_ne : C ≠ 0 := (Real.rpow_pos_of_pos (c22Coeff_pos hδ hσ hη hημ hμ2η) _).ne'
    set N := γ / (γ + δ) - lambdaGamma δ σ η γ * η * γ / (δ + γ) ^ 2
    have hN_ne : N ≠ 0 := (lowMarginM_num_pos hδ hσ hη hγ_pos).ne'
    have hD_eq : deriv (h2Func δ σ μ η) (bγ - xBarThreshold δ σ μ η) -
        (lambdaGamma δ σ η γ * δ / (δ + γ)) * h2Func δ σ μ η (bγ - xBarThreshold δ σ μ η) =
        deriv (h2Func δ σ μ η) (bγ - xBarThreshold δ σ μ η) * N := by
      dsimp only [N]; rw [hh2_eq, f1Func_def]
      field_simp [hδγ_pos.ne', hγδ_pos.ne', hlam_neg.ne, hδ.ne']; ring
    have hexpM : Real.exp M = N / (C * (deriv (h2Func δ σ μ η) (bγ - xBarThreshold δ σ μ η) -
        (lambdaGamma δ σ η γ * δ / (δ + γ)) * h2Func δ σ μ η (bγ - xBarThreshold δ σ μ η))) :=
      exp_lowMarginM hδ hσ hη hημ hμ2η hγ_pos hxbγ.le
    dsimp only [K]; rw [hexpM, hD_eq]; field_simp [hC_ne, hdh2_b.ne', hN_ne]
  have hc23_eq : c23Coeff δ σ μ η γ bγ = δ / (lambdaGamma δ σ η γ * (γ + δ)) := by
    have hKh2 : K * h2Func δ σ μ η (bγ - xBarThreshold δ σ μ η) = f1Func δ σ η γ := by
      rw [hK_eq, ← hg2_eq, g2Func_apply, one_div_mul_eq_div]
    have hc23_K : c23Coeff δ σ μ η γ bγ =
        (δ / (δ + γ)) * (K * h2Func δ σ μ η (bγ - xBarThreshold δ σ μ η)) -
          η * γ / (δ + γ) ^ 2 := by dsimp only [K, C, M]; rw [c23Coeff_apply]; ring
    rw [hc23_K, hKh2, f1Func_def]; field_simp [hδγ_pos.ne', hγδ_pos.ne', hlam_neg.ne, hδ.ne']; ring
  have hd2h2_eq : ∀ u : ℝ, deriv (deriv (h2Func δ σ μ η)) u =
      (2 / σ ^ 2) * deriv (h2Func δ σ μ η) u * (δ * g2Func δ σ μ η u - η) := fun u ↦ by
    have hode := h2Func_ode (μ := μ) (η := η) hδ.le hσ.ne' u
    rw [g2Func_apply]; field_simp [hσ.ne', (deriv_h2Func_pos hδ hσ hη hημ hμ2η u).ne']; linarith
  have hδg2_neg : ∀ u ≤ bγ - xBarThreshold δ σ μ η, δ * g2Func δ σ μ η u - η < 0 := fun u hu ↦ by
    have hle : g2Func δ σ μ η u ≤ f1Func δ σ η γ :=
      hg2_eq ▸ (strictMono_g2Func hδ hσ hη hημ hμ2η).monotone hu
    have hη_lt : δ * f1Func δ σ η γ - η < 0 := by
      rw [f1Func_def]
      have hcalc : δ * ((1 / (lambdaGamma δ σ η γ * δ)) *
          (δ + lambdaGamma δ σ η γ * η * γ / (δ + γ))) - η =
          δ / lambdaGamma δ σ η γ - η * δ / (δ + γ) := by
        field_simp [hlam_neg.ne, hδ.ne', hδγ_pos.ne']; ring
      rw [hcalc]; linarith [div_neg_of_pos_of_neg hδ hlam_neg, div_pos (mul_pos hη hδ) hδγ_pos]
    nlinarith
  set v := lowMarginHighGammaSol δ σ μ η γ bγ
  have hdv_right : ∀ x ≥ bγ,
      deriv v x = (δ / (γ + δ)) * Real.exp (lambdaGamma δ σ η γ * (x - bγ)) + γ / (γ + δ) :=
    fun x hbx ↦ by
      rw [hdv x (hbγ_pos.trans_le hbx), ite_eq_right (not_lt_of_gt (hxbγ.trans_le hbx)),
        ite_eq_right (not_lt_of_ge hbx), hc23_eq,
        show δ / (lambdaGamma δ σ η γ * (γ + δ)) * lambdaGamma δ σ η γ = δ / (γ + δ) by
          field_simp [hlam_neg.ne, hγδ_pos.ne']]
  have hd2v_right : ∀ x ≥ bγ, deriv (deriv v) x =
      (δ * lambdaGamma δ σ η γ / (γ + δ)) * Real.exp (lambdaGamma δ σ η γ * (x - bγ)) :=
    fun x hbx ↦ by
      rw [hd2v x (hbγ_pos.trans_le hbx), ite_eq_right (not_lt_of_gt (hxbγ.trans_le hbx)),
        ite_eq_right (not_lt_of_ge hbx), hc23_eq,
        show δ / (lambdaGamma δ σ η γ * (γ + δ)) * (lambdaGamma δ σ η γ) ^ 2 =
          δ * lambdaGamma δ σ η γ / (γ + δ) by field_simp [hlam_neg.ne, hγδ_pos.ne']]
  have hv_conc2 : ∀ x > 0, deriv (deriv v) x < 0 := fun x hx ↦ by
    by_cases hlt1 : x < xBarThreshold δ σ μ η
    · exact hd2_lt_xBar x ⟨hx, hlt1⟩
    · by_cases hlt2 : x < bγ
      · rw [hd2v x hx, ite_eq_right hlt1, ite_eq_left hlt2, hK_eq,
          hd2h2_eq (x - xBarThreshold δ σ μ η), one_div_mul_eq_div]
        have h1 : 0 < (2 / σ ^ 2) * deriv (h2Func δ σ μ η) (x - xBarThreshold δ σ μ η) :=
          mul_pos (by positivity) (deriv_h2Func_pos hδ hσ hη hημ hμ2η _)
        exact div_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg h1 (hδg2_neg (x - xBarThreshold δ σ μ η) (by linarith))) hdh2_b
      · rw [hd2v_right x (not_lt.mp hlt2)]
        exact mul_neg_of_neg_of_pos
          (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hδ hlam_neg) hγδ_pos) (Real.exp_pos _)
  have hv_strictMono : StrictMonoOn v (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hv_cont.continuousOn fun x hx ↦ ?_
    rw [interior_Ioi] at hx
    by_cases hlt1 : x < xBarThreshold δ σ μ η
    · rw [hdv x hx, ite_eq_left hlt1]; exact Real.exp_pos _
    · by_cases hlt2 : x < bγ
      · rw [hdv x hx, ite_eq_right hlt1, ite_eq_left hlt2, hK_eq, one_div_mul_eq_div]
        exact div_pos (deriv_h2Func_pos hδ hσ hη hημ hμ2η _) hdh2_b
      · rw [hdv_right x (not_lt.mp hlt2)]; positivity
  let q : ℝ → ℝ := fun x ↦ deriv v x / deriv (deriv v) x
  have hq_cont : ContinuousOn q (Set.Ioi 0) := hdv_cont.div hd2v_cont fun x hx ↦ (hv_conc2 x hx).ne
  have hq_p1 : ∀ x ∈ Set.Ioc 0 (xBarThreshold δ σ μ η),
      q x = -deriv (eqxoParam δ σ μ η M) (eqxoParamInv δ σ μ η M x) := fun x hx ↦ by
    dsimp only [q]; rcases eq_or_lt_of_le hx.2 with hxeq | hlt
    · rw [hxeq]; have hd2_ne := (hv_conc2 _ hxBar_pos).ne
      have hden_ne : σ ^ 2 * deriv (deriv v) (xBarThreshold δ σ μ η) ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 hσ.ne') hd2_ne
      have hq_val : deriv v (xBarThreshold δ σ μ η) /
          deriv (deriv v) (xBarThreshold δ σ μ η) = -σ ^ 2 / μ := by
        have h := (div_eq_iff hden_ne).mp hrat_at_xBar; field_simp [hd2_ne, hμ.ne']; linarith
      rw [hq_val, eqxoParamInv_xBarThreshold hδ hσ hη hημ hμ2η M,
        deriv_eqxoParam_zBar hδ hσ hη hημ hμ2η M, neg_div]
    · have hfn : eqxoFunc δ σ μ η γ bγ = eqxoParam δ σ μ η M := rfl
      have hinv : eqxoInv δ σ μ η γ bγ x = eqxoParamInv δ σ μ η M x := rfl
      rw [hdv_lt_xBar x ⟨hx.1, hlt⟩, hd2v_lt_xBar x ⟨hx.1, hlt⟩, hfn, hinv]
      field_simp [Real.exp_ne_zero (-eqxoParamInv δ σ μ η M x),
        (deriv_eqxoParam_pos hδ hσ hη hημ M (eqxoParamInv δ σ μ η M x)).ne']
  have hq_anti1 : AntitoneOn q (Set.Ioc 0 (xBarThreshold δ σ μ η)) := fun x hx y hy hxy ↦ by
    rw [hq_p1 x hx, hq_p1 y hy, neg_le_neg_iff, deriv_eqxoParam, deriv_eqxoParam]
    have hz := (strictMono_eqxoParamInv hδ hσ hη hημ M).monotone hxy
    have hηb := (etaBar_pos hσ hμ).le
    refine mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) 1)
      (c21Coeff_pos hδ hσ hη hημ).le
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hq_ico : AntitoneOn q (Set.Ico (xBarThreshold δ σ μ η) bγ) := by
    have hq_mid : ∀ x ∈ Set.Ico (xBarThreshold δ σ μ η) bγ,
        q x = σ ^ 2 / (2 * (δ * g2Func δ σ μ η (x - xBarThreshold δ σ μ η) - η)) := fun x hx ↦ by
      dsimp only [q]; have hx0 := hxBar_pos.trans_le hx.1
      rw [hdv x hx0, ite_eq_right (not_lt_of_ge hx.1), ite_eq_left hx.2, hd2v x hx0,
        ite_eq_right (not_lt_of_ge hx.1), ite_eq_left hx.2, hd2h2_eq (x - xBarThreshold δ σ μ η)]
      have hK_ne : K ≠ 0 := by rw [hK_eq]; exact one_div_ne_zero hdh2_b.ne'
      have hneg_ne := (hδg2_neg (x - xBarThreshold δ σ μ η) (by linarith [hx.2])).ne
      field_simp [hK_ne, (deriv_h2Func_pos hδ hσ hη hημ hμ2η _).ne', hneg_ne, hσ.ne']
    intro x hx y hy hxy; rw [hq_mid x hx, hq_mid y hy]
    have hA : 2 * (δ * g2Func δ σ μ η (x - xBarThreshold δ σ μ η) - η) < 0 := by
      linarith [hδg2_neg (x - xBarThreshold δ σ μ η) (by linarith [hx.2])]
    have hB : 2 * (δ * g2Func δ σ μ η (y - xBarThreshold δ σ μ η) - η) < 0 := by
      linarith [hδg2_neg (y - xBarThreshold δ σ μ η) (by linarith [hy.2])]
    have hg_le := (strictMono_g2Func hδ hσ hη hημ hμ2η).monotone
      (show x - xBarThreshold δ σ μ η ≤ y - xBarThreshold δ σ μ η by linarith)
    have hAB := mul_le_mul_of_nonneg_left hg_le hδ.le
    have hsub : 0 ≤ σ ^ 2 / (2 * (δ * g2Func δ σ μ η (x - xBarThreshold δ σ μ η) - η)) -
        σ ^ 2 / (2 * (δ * g2Func δ σ μ η (y - xBarThreshold δ σ μ η) - η)) := by
      rw [div_sub_div _ _ hA.ne hB.ne]
      exact div_nonneg (by nlinarith) (mul_pos_of_neg_of_neg hA hB).le
    linarith
  have hq_anti2 : AntitoneOn q (Set.Icc (xBarThreshold δ σ μ η) bγ) :=
    antitoneOn_Icc_of_Ico ((hq_cont bγ hbγ_pos).mono fun t ht ↦ hxBar_pos.trans_le ht.1) hq_ico
  have hq_anti3 : AntitoneOn q (Set.Ici bγ) := by
    have hq_r : ∀ x ≥ bγ, q x = 1 / lambdaGamma δ σ η γ +
        (γ / (δ * lambdaGamma δ σ η γ)) * Real.exp (-lambdaGamma δ σ η γ * (x - bγ)) :=
      fun x hx ↦ by
        dsimp only [q]; rw [hdv_right x hx, hd2v_right x hx]
        have hexp : Real.exp (-lambdaGamma δ σ η γ * (x - bγ)) =
            (Real.exp (lambdaGamma δ σ η γ * (x - bγ)))⁻¹ := by rw [← Real.exp_neg]; ring_nf
        rw [hexp]; field_simp [hδ.ne', hlam_neg.ne, hγδ_pos.ne', Real.exp_ne_zero _]
    intro x hx y hy hxy; rw [hq_r x hx, hq_r y hy]
    have hexp_le := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (show x - bγ ≤ y - bγ by linarith) (show 0 ≤ -lambdaGamma δ σ η γ by linarith))
    have hcoeff_neg := div_neg_of_pos_of_neg hγ_pos (mul_neg_of_pos_of_neg hδ hlam_neg)
    linarith [mul_le_mul_of_nonpos_left hexp_le hcoeff_neg.le]
  have hv_ratio := antitoneOn_Ioi_of_three_closed hxBar_pos hxbγ hq_anti1 hq_anti2 hq_anti3
  have htend0 : Tendsto (fun x ↦ μ * deriv v x / (σ ^ 2 * deriv (deriv v) x))
      (𝓝[>] 0) (𝓝 (-2 * (μ - η) / μ)) := by
    let F : ℝ → ℝ := fun x ↦ -(μ / σ ^ 2) * deriv (eqxoParam δ σ μ η M) (eqxoParamInv δ σ μ η M x)
    have hF_cont : Continuous F := by
      dsimp only [F]; have hc := continuous_eqxoParamInv hδ hσ hη hημ M
      have hd_cont : Continuous (fun z ↦ deriv (eqxoParam δ σ μ η M) z) := by
        rw [show (fun z ↦ deriv (eqxoParam δ σ μ η M) z) = _ from
          funext (deriv_eqxoParam δ σ μ η M)]; fun_prop
      exact continuous_const.mul (hd_cont.comp hc)
    have hF0 : F 0 = -2 * (μ - η) / μ := by
      dsimp only [F]; rw [eqxoParamInv_zero hδ hσ hη hημ M, deriv_eqxoParam, neg_add_cancel,
        mul_zero, Real.exp_zero, mul_one, c21Coeff_apply, etaBar_def]
      have h1δ' : 1 + δ * (2 * σ ^ 2 / μ ^ 2) ≠ 0 := by positivity
      field_simp [hσ.ne', hμ.ne', h1δ']; ring
    have hev : (fun x ↦ μ * deriv v x / (σ ^ 2 * deriv (deriv v) x)) =ᶠ[𝓝[>] 0] F := by
      filter_upwards [Ioo_mem_nhdsGT hxBar_pos] with x hx
      have hqx := hq_p1 x ⟨hx.1, hx.2.le⟩; dsimp only [q] at hqx
      rw [show μ * deriv v x / (σ ^ 2 * deriv (deriv v) x) =
        (μ / σ ^ 2) * (deriv v x / deriv (deriv v) x) by ring, hqx]; dsimp only [F]; ring
    rw [← hF0]
    exact (hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm
  have hgt_neg1 : -1 < -2 * (μ - η) / μ := by rw [lt_div_iff₀ hμ]; linarith
  have hxγ_eq : maxRetentionThreshold σ μ v = xBarThreshold δ σ μ η := by
    refine maxRetentionThreshold_eq_of hxBar_pos hrat_lt_xBar fun x hx ↦ ?_
    have hq_le := hv_ratio hxBar_pos (hxBar_pos.trans_le hx) hx
    have hsplit : ∀ t : ℝ, -μ * deriv v t / (σ ^ 2 * deriv (deriv v) t) = (-μ / σ ^ 2) * q t :=
      fun t ↦ by dsimp only [q]; ring
    rw [← hrat_at_xBar, hsplit, hsplit]
    exact mul_le_mul_of_nonpos_left hq_le
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ.le) (sq_nonneg σ))
  have hdv_bγ : deriv v bγ = 1 := by
    rw [hdv_right bγ le_rfl, sub_self, mul_zero, Real.exp_zero, mul_one]; field_simp [hγδ_pos.ne']
    ring
  have hdv_anti : StrictAntiOn (deriv v) (Set.Ioi 0) :=
    strictAntiOn_of_deriv_neg (convex_Ioi 0) hdv_cont
      fun x hx ↦ hv_conc2 x (by rwa [interior_Ioi] at hx)
  have hbγ_eq : dividendBarrierThreshold v = bγ := dividendBarrierThreshold_eq_of hbγ_pos
    (fun x hx ↦ by linarith [hdv_anti hx.1 hbγ_pos hx.2, hdv_bγ]) hdv_bγ
    (fun x hx ↦ by linarith [hdv_anti hbγ_pos (hbγ_pos.trans hx) hx, hdv_bγ])
  have hv_hjb : isHjbSolution δ σ μ η γ v := by
    rw [p1 hσ hη hημ.le hγ_pos hv_c2 hv_cont_Ici hv_strictMono.monotoneOn hv_conc2 hv_ratio
      ⟨xBarThreshold δ σ μ η, hxBar_pos, hrat_at_xBar.ge⟩
      ⟨bγ + 1, hbγ_pos.trans (lt_add_one bγ),
        by linarith [hdv_anti hbγ_pos (hbγ_pos.trans (lt_add_one bγ)) (lt_add_one bγ), hdv_bγ]⟩,
      hxγ_eq, hbγ_eq]; exact hv_nlpds
  exact ⟨hxbγ, hv_hjb, hv_nlpds, hv_c2, hv_cont_Ici, hv_strictMono, hv_conc2, hv_ratio,
    htend0, hgt_neg1, hxγ_eq, hbγ_eq⟩

end Papers.arxiv_2312_17131
end
