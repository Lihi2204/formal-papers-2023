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

public import Papers.arxiv_2312_17131.PiecewiseSmoothFit
public import Papers.arxiv_2312_17131.ProblemSetup
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# High-$\gamma$ Cheap Reinsurance Value Function and Free-Boundary Analysis

This module formalizes the high-`\gamma` cheap-reinsurance regime (`\eta = \mu`,
`\gamma > \bar{\gamma}_1`) of Kelbert, Moreno-Franco, and Pogorelov, *Optimal Risk Policies and
Periodic Dividend Strategies for an Insurance Company* (`arXiv:2312.17131v1`), under standard Lean
axioms.

## Main declarations

* `xHatCheap`, `thetaPosCheap`, `thetaNegCheap`, `lambdaGammaCheap`, `f1Cheap`,
  `gamma1BarThreshold`: full risk-retention level `\hat{x}`, characteristic roots `\theta_+`,
  `\theta_-`, `\lambda_\gamma`, auxiliary threshold function `f_1(\gamma)`, and regime boundary
  `\bar{\gamma}_1`.
* `aBar1Cheap`, `aBar2Cheap`, `h3Func`, `c41Coeff`, `c42Coeff`, `cheapHighGammaSol`, `g4Func`,
  `g4Inv`: explicit candidate value function `v_{\gamma, b}` and free-boundary ratio `g_4`.
* `pr4`, `rem_cheapHighGammaSol_below_xHat`, `l3_1`, `T2_1`: `C^2` regularity and NLPDS solution
  property of `cheapHighGammaSol`, monotonicity/concavity and linear feedback control on
  `(0, \hat{x})`, strict monotonicity and asymptotic limits of `g_4`, and HJB/NLPDS verification
  in the high-`\gamma` regime.

## Source correspondence

* `OPR_one_barrier_claims_12_12_23.tex`: Subsection 3.2.1
  (lines 796–867), equations `(5.1)`–`(b1.1)`, Proposition `\ref{pr4}`, Remark (lines 829–831),
  Lemma `\ref{l3.1}`, and Proposition `\ref{T2.1}`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped Topology

namespace Papers.arxiv_2312_17131

/-! ### High-$\gamma$ Cheap Reinsurance Parameters and Explicit Solution -/

/-- Full risk-retention threshold `\hat{x} = \sigma^2 / (\mu(1 + \delta \bar{\eta}))` in the
high-`\gamma` cheap reinsurance regime. -/
def xHatCheap (δ σ μ : ℝ) : ℝ := σ ^ 2 / (μ * (1 + δ * etaBar σ μ))

/-- Definitional unfolding lemma for `xHatCheap`. -/
theorem xHatCheap_def (δ σ μ : ℝ) :
    xHatCheap δ σ μ = σ ^ 2 / (μ * (1 + δ * etaBar σ μ)) := rfl

/-- Positive characteristic root `\theta_+` of the unreflected diffusion ODE for `\eta = \mu`. -/
def thetaPosCheap (δ σ μ : ℝ) : ℝ :=
  (-μ + Real.sqrt (μ ^ 2 + 2 * σ ^ 2 * δ)) / σ ^ 2

/-- Definitional unfolding lemma for `thetaPosCheap`. -/
theorem thetaPosCheap_def (δ σ μ : ℝ) :
    thetaPosCheap δ σ μ = (-μ + Real.sqrt (μ ^ 2 + 2 * σ ^ 2 * δ)) / σ ^ 2 := rfl

/-- Negative characteristic root `\theta_-` of the unreflected diffusion ODE for `\eta = \mu`. -/
def thetaNegCheap (δ σ μ : ℝ) : ℝ :=
  (-μ - Real.sqrt (μ ^ 2 + 2 * σ ^ 2 * δ)) / σ ^ 2

/-- Definitional unfolding lemma for `thetaNegCheap`. -/
theorem thetaNegCheap_def (δ σ μ : ℝ) :
    thetaNegCheap δ σ μ = (-μ - Real.sqrt (μ ^ 2 + 2 * σ ^ 2 * δ)) / σ ^ 2 := rfl

/-- Negative characteristic root `\lambda_\gamma` of the dividend-branch ODE for `\eta = \mu`. -/
def lambdaGammaCheap (δ σ μ γ : ℝ) : ℝ :=
  (-μ - Real.sqrt (μ ^ 2 + 2 * σ ^ 2 * (δ + γ))) / σ ^ 2

/-- Definitional unfolding lemma for `lambdaGammaCheap`. -/
theorem lambdaGammaCheap_def (δ σ μ γ : ℝ) :
    lambdaGammaCheap δ σ μ γ = (-μ - Real.sqrt (μ ^ 2 + 2 * σ ^ 2 * (δ + γ))) / σ ^ 2 := rfl

/-- Auxiliary threshold function `f_1(\gamma)` determining the dividend barrier for `\eta = \mu`. -/
def f1Cheap (δ σ μ γ : ℝ) : ℝ :=
  μ * γ / (δ * (δ + γ)) - σ ^ 2 / (μ + Real.sqrt (μ ^ 2 + 2 * σ ^ 2 * (δ + γ)))

/-- Definitional unfolding lemma for `f1Cheap`. -/
theorem f1Cheap_def (δ σ μ γ : ℝ) :
    f1Cheap δ σ μ γ =
      μ * γ / (δ * (δ + γ)) - σ ^ 2 / (μ + Real.sqrt (μ ^ 2 + 2 * σ ^ 2 * (δ + γ))) := rfl

/-- Threshold `\bar{\gamma}_1 = (\delta / \mu)(2\delta\sigma^2 / \mu + \mu)` separating the two
cheap-reinsurance regimes. -/
def gamma1BarThreshold (δ σ μ : ℝ) : ℝ :=
  (δ / μ) * (2 * δ * σ ^ 2 / μ + μ)

/-- Definitional unfolding lemma for `gamma1BarThreshold`. -/
theorem gamma1BarThreshold_def (δ σ μ : ℝ) :
    gamma1BarThreshold δ σ μ = (δ / μ) * (2 * δ * σ ^ 2 / μ + μ) := rfl

/-- Positivity of `\hat{x}` for positive `\delta, \sigma, \mu`. -/
theorem xHatCheap_pos {δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) :
    0 < xHatCheap δ σ μ := by
  have hη : 0 < etaBar σ μ := etaBar_pos hσ hμ
  rw [xHatCheap_def]
  positivity

/-- Positivity of `\theta_+` for positive `\delta, \sigma, \mu`. -/
theorem thetaPosCheap_pos {δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) :
    0 < thetaPosCheap δ σ μ := by
  rw [thetaPosCheap]
  have h1 : μ ^ 2 < μ ^ 2 + 2 * σ ^ 2 * δ := lt_add_of_pos_right _ (by positivity)
  have h2 : μ < Real.sqrt (μ ^ 2 + 2 * σ ^ 2 * δ) := by
    simpa [Real.sqrt_sq hμ.le] using Real.sqrt_lt_sqrt (sq_nonneg μ) h1
  exact div_pos (by linarith) (sq_pos_of_pos hσ)

/-- Negativity of `\theta_-` for positive `\sigma, \mu`. -/
theorem thetaNegCheap_neg (δ : ℝ) {σ μ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ) :
    thetaNegCheap δ σ μ < 0 := by
  rw [thetaNegCheap]
  exact div_neg_of_neg_of_pos (by linarith [Real.sqrt_nonneg (μ ^ 2 + 2 * σ ^ 2 * δ)])
    (sq_pos_of_pos hσ)

private lemma thetaNegCheap_lt_thetaPosCheap {δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) :
    thetaNegCheap δ σ μ < thetaPosCheap δ σ μ :=
  (thetaNegCheap_neg δ hσ hμ).trans (thetaPosCheap_pos hδ hσ hμ)

private lemma thetaPosCheap_quad {δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) :
    (1 / 2) * σ ^ 2 * (thetaPosCheap δ σ μ) ^ 2 + μ * thetaPosCheap δ σ μ - δ = 0 := by
  rw [thetaPosCheap]
  have hsq : Real.sqrt (μ ^ 2 + 2 * σ ^ 2 * δ) ^ 2 = μ ^ 2 + 2 * σ ^ 2 * δ :=
    Real.sq_sqrt (by positivity)
  field_simp [hσ.ne']
  nlinarith

private lemma thetaNegCheap_quad {δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) :
    (1 / 2) * σ ^ 2 * (thetaNegCheap δ σ μ) ^ 2 + μ * thetaNegCheap δ σ μ - δ = 0 := by
  rw [thetaNegCheap]
  have hsq : Real.sqrt (μ ^ 2 + 2 * σ ^ 2 * δ) ^ 2 = μ ^ 2 + 2 * σ ^ 2 * δ :=
    Real.sq_sqrt (by positivity)
  field_simp [hσ.ne']
  nlinarith

private lemma thetaPosCheap_mul_lt {δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) :
    μ * thetaPosCheap δ σ μ < δ := by
  have hq := thetaPosCheap_quad hδ hσ (μ := μ)
  have htp := thetaPosCheap_pos hδ hσ hμ
  linarith [show 0 < (1 / 2) * σ ^ 2 * (thetaPosCheap δ σ μ) ^ 2 by positivity]

/-- Negativity of `\lambda_\gamma` for positive `\sigma, \mu`. -/
theorem lambdaGammaCheap_neg (δ : ℝ) {σ μ : ℝ} (γ : ℝ) (hσ : 0 < σ) (hμ : 0 < μ) :
    lambdaGammaCheap δ σ μ γ < 0 := by
  rw [lambdaGammaCheap]
  exact div_neg_of_neg_of_pos (by linarith [Real.sqrt_nonneg (μ ^ 2 + 2 * σ ^ 2 * (δ + γ))])
    (sq_pos_of_pos hσ)

/-- Quadratic characteristic equation satisfied by `\lambda_\gamma`. -/
theorem lambdaGammaCheap_quad {δ σ μ γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hγ : 0 < γ) :
    (1 / 2) * σ ^ 2 * (lambdaGammaCheap δ σ μ γ) ^ 2 +
      μ * lambdaGammaCheap δ σ μ γ - (δ + γ) = 0 := by
  rw [lambdaGammaCheap]
  have hsq : Real.sqrt (μ ^ 2 + 2 * σ ^ 2 * (δ + γ)) ^ 2 = μ ^ 2 + 2 * σ ^ 2 * (δ + γ) :=
    Real.sq_sqrt (by positivity)
  field_simp [hσ.ne']
  nlinarith

private lemma inv_lambdaGammaCheap_eq (δ σ μ γ : ℝ) (hδ : 0 < δ) (hσ : 0 < σ) (hγ : 0 < γ) :
    1 / lambdaGammaCheap δ σ μ γ =
      -σ ^ 2 / (μ + Real.sqrt (μ ^ 2 + 2 * σ ^ 2 * (δ + γ))) := by
  rw [lambdaGammaCheap]
  set S := Real.sqrt (μ ^ 2 + 2 * σ ^ 2 * (δ + γ))
  have hsq : S ^ 2 = μ ^ 2 + 2 * σ ^ 2 * (δ + γ) := Real.sq_sqrt (by positivity)
  have hgt : |μ| < S := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg μ) (lt_add_of_pos_right _ (by positivity))
  have h1 : -μ - S ≠ 0 := by linarith [le_abs_self μ, neg_le_abs μ]
  have h2 : μ + S ≠ 0 := by linarith [le_abs_self μ, neg_le_abs μ]
  field_simp [hσ.ne', h1, h2]
  nlinarith

/-- Equivalence between `f1Cheap` and its characteristic-root representation. -/
theorem f1Cheap_eq {δ σ μ γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) (hγ : 0 < γ) :
    f1Cheap δ σ μ γ =
      (1 / (lambdaGammaCheap δ σ μ γ * δ)) *
        (δ + lambdaGammaCheap δ σ μ γ * μ * γ / (δ + γ)) := by
  have hinv := inv_lambdaGammaCheap_eq δ σ μ γ hδ hσ hγ
  have hlam : lambdaGammaCheap δ σ μ γ ≠ 0 := (lambdaGammaCheap_neg δ γ hσ hμ).ne
  rw [f1Cheap, sub_eq_add_neg, ← neg_div, ← hinv]
  field_simp [hδ.ne', hlam, (add_pos hδ hγ).ne']
  ring

/-- Value of `f1Cheap` at the regime threshold `\bar{\gamma}_1` equals `\mu / (2\delta)`. -/
theorem f1Cheap_gamma1BarThreshold {δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) :
    f1Cheap δ σ μ (gamma1BarThreshold δ σ μ) = μ / (2 * δ) := by
  rw [f1Cheap, gamma1BarThreshold_def]
  have hrad : μ ^ 2 + 2 * σ ^ 2 * (δ + (δ / μ) * (2 * δ * σ ^ 2 / μ + μ)) =
      (μ + 2 * δ * σ ^ 2 / μ) ^ 2 := by field_simp [hμ.ne']; ring
  rw [hrad, Real.sqrt_sq (by positivity)]
  field_simp [hδ.ne', hμ.ne', (by positivity : δ + (δ / μ) * (2 * δ * σ ^ 2 / μ + μ) ≠ 0),
    (by positivity : μ + (μ + 2 * δ * σ ^ 2 / μ) ≠ 0)]
  ring

/-- Strict monotonicity of `f_1(\gamma)` on `(0, \infty)`. -/
theorem strictMonoOn_f1Cheap {δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) :
    StrictMonoOn (f1Cheap δ σ μ) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := hx
  have hy0 : 0 < y := hy
  rw [f1Cheap, f1Cheap]
  have h1 : μ * x / (δ * (δ + x)) < μ * y / (δ * (δ + y)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos (mul_pos hμ (sq_pos_of_pos hδ)) (sub_pos.mpr hxy)]
  have hsqrt : Real.sqrt (μ ^ 2 + 2 * σ ^ 2 * (δ + x)) <
      Real.sqrt (μ ^ 2 + 2 * σ ^ 2 * (δ + y)) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith [sq_pos_of_pos hσ])
  have h2 : σ ^ 2 / (μ + Real.sqrt (μ ^ 2 + 2 * σ ^ 2 * (δ + y))) <
      σ ^ 2 / (μ + Real.sqrt (μ ^ 2 + 2 * σ ^ 2 * (δ + x))) :=
    div_lt_div_of_pos_left (sq_pos_of_pos hσ)
      (by linarith [Real.sqrt_nonneg (μ ^ 2 + 2 * σ ^ 2 * (δ + x))]) (by linarith)
  linarith

private lemma f1Cheap_lt_div {δ σ μ γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ : 0 < γ) : f1Cheap δ σ μ γ < μ / δ := by
  rw [f1Cheap]
  have h1 : μ * γ / (δ * (δ + γ)) < μ / δ := by
    rw [div_lt_div_iff₀ (by positivity) hδ]; nlinarith [mul_pos hμ hδ]
  have h2 : 0 < σ ^ 2 / (μ + Real.sqrt (μ ^ 2 + 2 * σ ^ 2 * (δ + γ))) :=
    div_pos (sq_pos_of_pos hσ) (by linarith [Real.sqrt_nonneg (μ ^ 2 + 2 * σ ^ 2 * (δ + γ))])
  linarith

/-- First exponential coefficient `\bar{a}_1` in `h_3`. -/
def aBar1Cheap (δ σ μ : ℝ) : ℝ :=
  (δ * etaBar σ μ / (1 + δ * etaBar σ μ)) *
    (xHatCheap δ σ μ) ^ (-1 / (1 + δ * etaBar σ μ)) -
  thetaNegCheap δ σ μ * (xHatCheap δ σ μ) ^ (δ * etaBar σ μ / (1 + δ * etaBar σ μ))

/-- Definitional unfolding lemma for `aBar1Cheap`. -/
theorem aBar1Cheap_def (δ σ μ : ℝ) :
    aBar1Cheap δ σ μ =
      (δ * etaBar σ μ / (1 + δ * etaBar σ μ)) *
        (xHatCheap δ σ μ) ^ (-1 / (1 + δ * etaBar σ μ)) -
      thetaNegCheap δ σ μ * (xHatCheap δ σ μ) ^ (δ * etaBar σ μ / (1 + δ * etaBar σ μ)) := rfl

/-- Second exponential coefficient `\bar{a}_2` in `h_3`. -/
def aBar2Cheap (δ σ μ : ℝ) : ℝ :=
  (δ * etaBar σ μ / (1 + δ * etaBar σ μ)) *
    (xHatCheap δ σ μ) ^ (-1 / (1 + δ * etaBar σ μ)) -
  thetaPosCheap δ σ μ * (xHatCheap δ σ μ) ^ (δ * etaBar σ μ / (1 + δ * etaBar σ μ))

/-- Definitional unfolding lemma for `aBar2Cheap`. -/
theorem aBar2Cheap_def (δ σ μ : ℝ) :
    aBar2Cheap δ σ μ =
      (δ * etaBar σ μ / (1 + δ * etaBar σ μ)) *
        (xHatCheap δ σ μ) ^ (-1 / (1 + δ * etaBar σ μ)) -
      thetaPosCheap δ σ μ * (xHatCheap δ σ μ) ^ (δ * etaBar σ μ / (1 + δ * etaBar σ μ)) := rfl

/-- Homogeneous diffusion solution `h_3(x)` on `[\hat{x}, b]` for cheap reinsurance. -/
def h3Func (δ σ μ x : ℝ) : ℝ :=
  (aBar1Cheap δ σ μ * Real.exp (thetaPosCheap δ σ μ * x) -
    aBar2Cheap δ σ μ * Real.exp (thetaNegCheap δ σ μ * x)) /
  (thetaPosCheap δ σ μ - thetaNegCheap δ σ μ)

/-- Definitional unfolding lemma for `h3Func`. -/
theorem h3Func_def (δ σ μ x : ℝ) :
    h3Func δ σ μ x =
      (aBar1Cheap δ σ μ * Real.exp (thetaPosCheap δ σ μ * x) -
        aBar2Cheap δ σ μ * Real.exp (thetaNegCheap δ σ μ * x)) /
      (thetaPosCheap δ σ μ - thetaNegCheap δ σ μ) := rfl

private def h3Deriv (δ σ μ x : ℝ) : ℝ :=
  (aBar1Cheap δ σ μ * thetaPosCheap δ σ μ * Real.exp (thetaPosCheap δ σ μ * x) -
    aBar2Cheap δ σ μ * thetaNegCheap δ σ μ * Real.exp (thetaNegCheap δ σ μ * x)) /
  (thetaPosCheap δ σ μ - thetaNegCheap δ σ μ)

private def h3Deriv2 (δ σ μ x : ℝ) : ℝ :=
  (aBar1Cheap δ σ μ * (thetaPosCheap δ σ μ) ^ 2 * Real.exp (thetaPosCheap δ σ μ * x) -
    aBar2Cheap δ σ μ * (thetaNegCheap δ σ μ) ^ 2 * Real.exp (thetaNegCheap δ σ μ * x)) /
  (thetaPosCheap δ σ μ - thetaNegCheap δ σ μ)

private lemma hasDerivAt_h3Func (δ σ μ x : ℝ) :
    HasDerivAt (h3Func δ σ μ) (h3Deriv δ σ μ x) x := by
  unfold h3Func h3Deriv
  have h1 := (((hasDerivAt_id' x).const_mul (thetaPosCheap δ σ μ)).exp).const_mul
    (aBar1Cheap δ σ μ)
  have h2 := (((hasDerivAt_id' x).const_mul (thetaNegCheap δ σ μ)).exp).const_mul
    (aBar2Cheap δ σ μ)
  exact ((h1.sub h2).div_const (thetaPosCheap δ σ μ - thetaNegCheap δ σ μ)).congr_deriv (by ring)

private lemma hasDerivAt_h3Deriv (δ σ μ x : ℝ) :
    HasDerivAt (h3Deriv δ σ μ) (h3Deriv2 δ σ μ x) x := by
  unfold h3Deriv h3Deriv2
  have h1 := (((hasDerivAt_id' x).const_mul (thetaPosCheap δ σ μ)).exp).const_mul
    (aBar1Cheap δ σ μ * thetaPosCheap δ σ μ)
  have h2 := (((hasDerivAt_id' x).const_mul (thetaNegCheap δ σ μ)).exp).const_mul
    (aBar2Cheap δ σ μ * thetaNegCheap δ σ μ)
  exact ((h1.sub h2).div_const (thetaPosCheap δ σ μ - thetaNegCheap δ σ μ)).congr_deriv (by ring)

private lemma deriv_h3Func_eq (δ σ μ x : ℝ) :
    deriv (h3Func δ σ μ) x = h3Deriv δ σ μ x :=
  (hasDerivAt_h3Func δ σ μ x).deriv

private lemma h3Func_ode {δ σ : ℝ} (μ : ℝ) (hδ : 0 < δ) (hσ : 0 < σ) (x : ℝ) :
    (1 / 2) * σ ^ 2 * h3Deriv2 δ σ μ x + μ * h3Deriv δ σ μ x - δ * h3Func δ σ μ x = 0 := by
  unfold h3Func h3Deriv h3Deriv2
  linear_combination
    (aBar1Cheap δ σ μ * Real.exp (thetaPosCheap δ σ μ * x) /
      (thetaPosCheap δ σ μ - thetaNegCheap δ σ μ)) * thetaPosCheap_quad hδ hσ (μ := μ) -
    (aBar2Cheap δ σ μ * Real.exp (thetaNegCheap δ σ μ * x) /
      (thetaPosCheap δ σ μ - thetaNegCheap δ σ μ)) * thetaNegCheap_quad hδ hσ (μ := μ)

private lemma aBar1Cheap_pos {δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) :
    0 < aBar1Cheap δ σ μ := by
  have hη : 0 < etaBar σ μ := etaBar_pos hσ hμ
  have hx : 0 < xHatCheap δ σ μ := xHatCheap_pos hδ hσ hμ
  have hn : thetaNegCheap δ σ μ < 0 := thetaNegCheap_neg δ hσ hμ
  rw [aBar1Cheap]
  linarith [show 0 < (δ * etaBar σ μ / (1 + δ * etaBar σ μ)) *
      (xHatCheap δ σ μ) ^ (-1 / (1 + δ * etaBar σ μ)) by positivity,
    mul_pos (neg_pos.mpr hn)
      (Real.rpow_pos_of_pos hx (δ * etaBar σ μ / (1 + δ * etaBar σ μ)))]

private lemma aBar2Cheap_pos {δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) :
    0 < aBar2Cheap δ σ μ := by
  have hη : 0 < etaBar σ μ := etaBar_pos hσ hμ
  have hx : 0 < xHatCheap δ σ μ := xHatCheap_pos hδ hσ hμ
  have hmul : μ * thetaPosCheap δ σ μ < δ := thetaPosCheap_mul_lt hδ hσ hμ
  have hden : 0 < 1 + δ * etaBar σ μ := by positivity
  rw [aBar2Cheap]
  have hpow : (xHatCheap δ σ μ) ^ (δ * etaBar σ μ / (1 + δ * etaBar σ μ)) =
      (xHatCheap δ σ μ) ^ (-1 / (1 + δ * etaBar σ μ)) * xHatCheap δ σ μ := by
    rw [← Real.rpow_add_one hx.ne']; congr 1; field_simp [hden.ne']; ring
  rw [hpow]
  have hsub : thetaPosCheap δ σ μ * xHatCheap δ σ μ < δ * etaBar σ μ / (1 + δ * etaBar σ μ) := by
    rw [xHatCheap_def, mul_div_assoc', div_lt_div_iff₀ (mul_pos hμ hden) hden, etaBar_def]
    field_simp [hμ.ne']
    nlinarith [mul_pos hμ (mul_pos (sq_pos_of_pos hσ) hden),
      mul_pos hδ (mul_pos hμ (mul_pos (sq_pos_of_pos hσ) hden))]
  nlinarith [Real.rpow_pos_of_pos hx (-1 / (1 + δ * etaBar σ μ))]

private lemma h3Func_zero {δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) :
    h3Func δ σ μ 0 = (xHatCheap δ σ μ) ^ (δ * etaBar σ μ / (1 + δ * etaBar σ μ)) := by
  have hdiff : thetaPosCheap δ σ μ - thetaNegCheap δ σ μ ≠ 0 :=
    (sub_pos.mpr (thetaNegCheap_lt_thetaPosCheap hδ hσ hμ)).ne'
  rw [h3Func, mul_zero, mul_zero, Real.exp_zero, mul_one, mul_one, aBar1Cheap, aBar2Cheap]
  field_simp [hdiff]; ring

private lemma h3Deriv_zero {δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) :
    h3Deriv δ σ μ 0 = (δ * etaBar σ μ / (1 + δ * etaBar σ μ)) *
      (xHatCheap δ σ μ) ^ (-1 / (1 + δ * etaBar σ μ)) := by
  have hdiff : thetaPosCheap δ σ μ - thetaNegCheap δ σ μ ≠ 0 :=
    (sub_pos.mpr (thetaNegCheap_lt_thetaPosCheap hδ hσ hμ)).ne'
  rw [h3Deriv, mul_zero, mul_zero, Real.exp_zero, mul_one, mul_one, aBar1Cheap, aBar2Cheap]
  field_simp [hdiff]; ring

private lemma h3Deriv2_zero {δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) :
    h3Deriv2 δ σ μ 0 = (δ * etaBar σ μ / (1 + δ * etaBar σ μ)) *
      (δ * etaBar σ μ / (1 + δ * etaBar σ μ) - 1) *
      (xHatCheap δ σ μ) ^ (δ * etaBar σ μ / (1 + δ * etaBar σ μ) - 2) := by
  have hode := h3Func_ode μ hδ hσ 0
  rw [h3Func_zero hδ hσ hμ, h3Deriv_zero hδ hσ hμ] at hode
  have hx : 0 < xHatCheap δ σ μ := xHatCheap_pos hδ hσ hμ
  have hη_pos : 0 < etaBar σ μ := etaBar_pos hσ hμ
  have hden : 1 + δ * etaBar σ μ ≠ 0 := by positivity
  have hpow1 : (xHatCheap δ σ μ) ^ (-1 / (1 + δ * etaBar σ μ)) =
      (xHatCheap δ σ μ) ^ (δ * etaBar σ μ / (1 + δ * etaBar σ μ)) / xHatCheap δ σ μ := by
    rw [eq_div_iff hx.ne', ← Real.rpow_add_one hx.ne']; congr 1; field_simp [hden]; ring
  rw [hpow1] at hode
  rw [Real.rpow_sub hx, Real.rpow_two]
  generalize (xHatCheap δ σ μ) ^ (δ * etaBar σ μ / (1 + δ * etaBar σ μ)) = P at hode ⊢
  have hcoeff1 : μ * ((δ * etaBar σ μ / (1 + δ * etaBar σ μ)) * (P / xHatCheap δ σ μ)) =
      2 * δ * P := by rw [xHatCheap_def, etaBar_def]; field_simp [hσ.ne', hμ.ne', hden]
  have hLHS : h3Deriv2 δ σ μ 0 = -2 * δ * P / σ ^ 2 := by
    rw [hcoeff1] at hode; rw [eq_div_iff (sq_pos_of_pos hσ).ne']; linarith
  rw [hLHS, xHatCheap_def, etaBar_def]
  field_simp [hσ.ne', hμ.ne', hden]; ring

private lemma h3Deriv_pos {δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) (x : ℝ) :
    0 < h3Deriv δ σ μ x := by
  have ha1 := aBar1Cheap_pos hδ hσ hμ
  have ha2 := aBar2Cheap_pos hδ hσ hμ
  have htp := thetaPosCheap_pos hδ hσ hμ
  have htn := thetaNegCheap_neg δ hσ hμ
  rw [h3Deriv]
  have h1 : aBar2Cheap δ σ μ * thetaNegCheap δ σ μ * Real.exp (thetaNegCheap δ σ μ * x) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha2 htn) (Real.exp_pos _)
  have h2 : 0 < aBar1Cheap δ σ μ * thetaPosCheap δ σ μ * Real.exp (thetaPosCheap δ σ μ * x) := by
    positivity
  exact div_pos (by linarith) (sub_pos.mpr (thetaNegCheap_lt_thetaPosCheap hδ hσ hμ))

private lemma h3Func_pos_of_nonneg {δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    {x : ℝ} (hx : 0 ≤ x) : 0 < h3Func δ σ μ x := by
  have hmono : StrictMono (h3Func δ σ μ) :=
    strictMono_of_deriv_pos fun y ↦ by rw [deriv_h3Func_eq]; exact h3Deriv_pos hδ hσ hμ y
  have h0 : 0 < h3Func δ σ μ 0 := by
    rw [h3Func_zero hδ hσ hμ]; exact Real.rpow_pos_of_pos (xHatCheap_pos hδ hσ hμ) _
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · exact h0
  · exact h0.trans (hmono hx_pos)

/-- Coefficient `c_{4,1}(b)` in the high-`\gamma` cheap-reinsurance solution. -/
def c41Coeff (δ σ μ γ b : ℝ) : ℝ :=
  (γ / (γ + δ) - μ * γ * lambdaGammaCheap δ σ μ γ / (δ + γ) ^ 2) /
    (deriv (h3Func δ σ μ) (b - xHatCheap δ σ μ) -
      (lambdaGammaCheap δ σ μ γ * δ / (γ + δ)) * h3Func δ σ μ (b - xHatCheap δ σ μ))

/-- Definitional unfolding lemma for `c41Coeff`. -/
theorem c41Coeff_def (δ σ μ γ b : ℝ) :
    c41Coeff δ σ μ γ b =
      (γ / (γ + δ) - μ * γ * lambdaGammaCheap δ σ μ γ / (δ + γ) ^ 2) /
        (deriv (h3Func δ σ μ) (b - xHatCheap δ σ μ) -
          (lambdaGammaCheap δ σ μ γ * δ / (γ + δ)) * h3Func δ σ μ (b - xHatCheap δ σ μ)) := rfl

/-- Coefficient `c_{4,2}(b)` in the high-`\gamma` cheap-reinsurance solution. -/
def c42Coeff (δ σ μ γ b : ℝ) : ℝ :=
  (δ / (δ + γ)) * c41Coeff δ σ μ γ b * h3Func δ σ μ (b - xHatCheap δ σ μ) -
    μ * γ / (δ + γ) ^ 2

/-- Definitional unfolding lemma for `c42Coeff`. -/
theorem c42Coeff_def (δ σ μ γ b : ℝ) :
    c42Coeff δ σ μ γ b =
      (δ / (δ + γ)) * c41Coeff δ σ μ γ b * h3Func δ σ μ (b - xHatCheap δ σ μ) -
        μ * γ / (δ + γ) ^ 2 := rfl

/-- Explicit solution `v_{\gamma, b}` in the high-`\gamma` cheap-reinsurance regime. -/
def cheapHighGammaSol (δ σ μ γ b x : ℝ) : ℝ :=
  if x < xHatCheap δ σ μ then
    c41Coeff δ σ μ γ b * x ^ (δ * etaBar σ μ / (1 + δ * etaBar σ μ))
  else if x < b then
    c41Coeff δ σ μ γ b * h3Func δ σ μ (x - xHatCheap δ σ μ)
  else
    c42Coeff δ σ μ γ b * Real.exp (lambdaGammaCheap δ σ μ γ * (x - b)) +
      (γ / (γ + δ)) *
        (x - b + c41Coeff δ σ μ γ b * h3Func δ σ μ (b - xHatCheap δ σ μ) + μ / (δ + γ))

/-- Definitional unfolding lemma for `cheapHighGammaSol`. -/
theorem cheapHighGammaSol_def (δ σ μ γ b x : ℝ) :
    cheapHighGammaSol δ σ μ γ b x =
      if x < xHatCheap δ σ μ then
        c41Coeff δ σ μ γ b * x ^ (δ * etaBar σ μ / (1 + δ * etaBar σ μ))
      else if x < b then
        c41Coeff δ σ μ γ b * h3Func δ σ μ (x - xHatCheap δ σ μ)
      else
        c42Coeff δ σ μ γ b * Real.exp (lambdaGammaCheap δ σ μ γ * (x - b)) +
          (γ / (γ + δ)) *
            (x - b + c41Coeff δ σ μ γ b * h3Func δ σ μ (b - xHatCheap δ σ μ) +
              μ / (δ + γ)) := rfl

private lemma c41Coeff_den_pos {δ σ μ γ b : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ : 0 < γ) (hb : xHatCheap δ σ μ ≤ b) :
    0 < deriv (h3Func δ σ μ) (b - xHatCheap δ σ μ) -
      (lambdaGammaCheap δ σ μ γ * δ / (γ + δ)) * h3Func δ σ μ (b - xHatCheap δ σ μ) := by
  rw [deriv_h3Func_eq]
  have hd : 0 < h3Deriv δ σ μ (b - xHatCheap δ σ μ) := h3Deriv_pos hδ hσ hμ _
  have hf : 0 < h3Func δ σ μ (b - xHatCheap δ σ μ) :=
    h3Func_pos_of_nonneg hδ hσ hμ (sub_nonneg.mpr hb)
  have hneg : 0 < -(lambdaGammaCheap δ σ μ γ * δ / (γ + δ)) :=
    neg_pos.mpr (div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (lambdaGammaCheap_neg δ γ hσ hμ) hδ) (add_pos hγ hδ))
  linarith [mul_pos hneg hf]

private lemma c41Coeff_pos {δ σ μ γ b : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ : 0 < γ) (hb : xHatCheap δ σ μ ≤ b) : 0 < c41Coeff δ σ μ γ b := by
  rw [c41Coeff]
  have hlam := lambdaGammaCheap_neg δ γ hσ hμ
  have h2 : 0 < -(μ * γ * lambdaGammaCheap δ σ μ γ / (δ + γ) ^ 2) :=
    neg_pos.mpr (div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos hμ hγ) hlam) (sq_pos_of_pos (add_pos hδ hγ)))
  exact div_pos (by linarith [show 0 < γ / (γ + δ) by positivity])
    (c41Coeff_den_pos hδ hσ hμ hγ hb)

private lemma cheapHighGammaSol_at_b {δ σ μ γ b : ℝ} (hδ : 0 < δ) (hγ : 0 < γ)
    (hb : xHatCheap δ σ μ < b) :
    cheapHighGammaSol δ σ μ γ b b =
      c41Coeff δ σ μ γ b * h3Func δ σ μ (b - xHatCheap δ σ μ) := by
  rw [cheapHighGammaSol, ite_eq_right (not_lt_of_gt hb), ite_eq_right (lt_irrefl b),
    sub_self, mul_zero, Real.exp_zero, mul_one, c42Coeff]
  field_simp [(add_pos hδ hγ).ne']; ring

private def cheapHighDeriv1 (δ σ μ γ b x : ℝ) : ℝ :=
  if x < xHatCheap δ σ μ then
    c41Coeff δ σ μ γ b * (δ * etaBar σ μ / (1 + δ * etaBar σ μ)) *
      x ^ (δ * etaBar σ μ / (1 + δ * etaBar σ μ) - 1)
  else if x < b then
    c41Coeff δ σ μ γ b * h3Deriv δ σ μ (x - xHatCheap δ σ μ)
  else
    c42Coeff δ σ μ γ b * lambdaGammaCheap δ σ μ γ *
      Real.exp (lambdaGammaCheap δ σ μ γ * (x - b)) + γ / (γ + δ)

private def cheapHighDeriv2 (δ σ μ γ b x : ℝ) : ℝ :=
  if x < xHatCheap δ σ μ then
    c41Coeff δ σ μ γ b * (δ * etaBar σ μ / (1 + δ * etaBar σ μ)) *
      (δ * etaBar σ μ / (1 + δ * etaBar σ μ) - 1) *
      x ^ (δ * etaBar σ μ / (1 + δ * etaBar σ μ) - 2)
  else if x < b then
    c41Coeff δ σ μ γ b * h3Deriv2 δ σ μ (x - xHatCheap δ σ μ)
  else
    c42Coeff δ σ μ γ b * (lambdaGammaCheap δ σ μ γ) ^ 2 *
      Real.exp (lambdaGammaCheap δ σ μ γ * (x - b))

private lemma cheapHigh_match_xHat {δ σ μ γ b : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) :
    let xHat := xHatCheap δ σ μ
    let p := δ * etaBar σ μ / (1 + δ * etaBar σ μ)
    c41Coeff δ σ μ γ b * xHat ^ p = c41Coeff δ σ μ γ b * h3Func δ σ μ (xHat - xHat) ∧
    c41Coeff δ σ μ γ b * p * xHat ^ (p - 1) = c41Coeff δ σ μ γ b * h3Deriv δ σ μ (xHat - xHat) ∧
    c41Coeff δ σ μ γ b * p * (p - 1) * xHat ^ (p - 2) =
      c41Coeff δ σ μ γ b * h3Deriv2 δ σ μ (xHat - xHat) := by
  simp only [sub_self]
  refine ⟨by rw [h3Func_zero hδ hσ hμ], ?_, by rw [h3Deriv2_zero hδ hσ hμ]; ring⟩
  rw [h3Deriv_zero hδ hσ hμ]
  have hden : 1 + δ * etaBar σ μ ≠ 0 := by linarith [mul_pos hδ (etaBar_pos hσ hμ)]
  have heq : δ * etaBar σ μ / (1 + δ * etaBar σ μ) - 1 = -1 / (1 + δ * etaBar σ μ) := by
    field_simp [hden]; ring
  rw [heq]; ring

private lemma cheapHigh_match_b {δ σ μ γ b : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ : 0 < γ) (hb : xHatCheap δ σ μ < b) :
    c41Coeff δ σ μ γ b * h3Func δ σ μ (b - xHatCheap δ σ μ) =
      c42Coeff δ σ μ γ b * Real.exp (lambdaGammaCheap δ σ μ γ * (b - b)) +
        (γ / (γ + δ)) *
          (b - b + c41Coeff δ σ μ γ b * h3Func δ σ μ (b - xHatCheap δ σ μ) + μ / (δ + γ)) ∧
    c41Coeff δ σ μ γ b * h3Deriv δ σ μ (b - xHatCheap δ σ μ) =
      c42Coeff δ σ μ γ b * lambdaGammaCheap δ σ μ γ *
        Real.exp (lambdaGammaCheap δ σ μ γ * (b - b)) + γ / (γ + δ) ∧
    c41Coeff δ σ μ γ b * h3Deriv2 δ σ μ (b - xHatCheap δ σ μ) =
      c42Coeff δ σ μ γ b * (lambdaGammaCheap δ σ μ γ) ^ 2 *
        Real.exp (lambdaGammaCheap δ σ μ γ * (b - b)) := by
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
  have hden := (c41Coeff_den_pos hδ hσ hμ hγ hb.le).ne'
  rw [deriv_h3Func_eq] at hden
  have hc41 : c41Coeff δ σ μ γ b * (h3Deriv δ σ μ (b - xHatCheap δ σ μ) -
      (lambdaGammaCheap δ σ μ γ * δ / (γ + δ)) * h3Func δ σ μ (b - xHatCheap δ σ μ)) =
      γ / (γ + δ) - μ * γ * lambdaGammaCheap δ σ μ γ / (δ + γ) ^ 2 := by
    rw [c41Coeff, deriv_h3Func_eq, div_mul_cancel₀ _ hden]
  have h1 : c41Coeff δ σ μ γ b * h3Func δ σ μ (b - xHatCheap δ σ μ) =
      c42Coeff δ σ μ γ b + (γ / (γ + δ)) *
        (0 + c41Coeff δ σ μ γ b * h3Func δ σ μ (b - xHatCheap δ σ μ) + μ / (δ + γ)) := by
    rw [c42Coeff]; field_simp [(add_pos hδ hγ).ne']; ring
  have h2 : c41Coeff δ σ μ γ b * h3Deriv δ σ μ (b - xHatCheap δ σ μ) =
      c42Coeff δ σ μ γ b * lambdaGammaCheap δ σ μ γ + γ / (γ + δ) := by
    have hsub : c42Coeff δ σ μ γ b * lambdaGammaCheap δ σ μ γ + γ / (γ + δ) -
        c41Coeff δ σ μ γ b * h3Deriv δ σ μ (b - xHatCheap δ σ μ) =
        -(c41Coeff δ σ μ γ b * (h3Deriv δ σ μ (b - xHatCheap δ σ μ) -
          (lambdaGammaCheap δ σ μ γ * δ / (γ + δ)) * h3Func δ σ μ (b - xHatCheap δ σ μ)) -
          (γ / (γ + δ) - μ * γ * lambdaGammaCheap δ σ μ γ / (δ + γ) ^ 2)) := by
      rw [c42Coeff]; ring
    linarith
  refine ⟨h1, h2, ?_⟩
  have hode := h3Func_ode μ hδ hσ (b - xHatCheap δ σ μ)
  have hlam := lambdaGammaCheap_quad hδ hσ hγ (μ := μ)
  have hcomb : (1 / 2) * σ ^ 2 * (c41Coeff δ σ μ γ b * h3Deriv2 δ σ μ (b - xHatCheap δ σ μ)) =
      (1 / 2) * σ ^ 2 * (c42Coeff δ σ μ γ b * lambdaGammaCheap δ σ μ γ ^ 2) := by
    have hode' : (1 / 2) * σ ^ 2 * (c41Coeff δ σ μ γ b * h3Deriv2 δ σ μ (b - xHatCheap δ σ μ)) =
        δ * (c41Coeff δ σ μ γ b * h3Func δ σ μ (b - xHatCheap δ σ μ)) -
          μ * (c41Coeff δ σ μ γ b * h3Deriv δ σ μ (b - xHatCheap δ σ μ)) := by
      linear_combination c41Coeff δ σ μ γ b * hode
    have hlam' : (1 / 2) * σ ^ 2 * (c42Coeff δ σ μ γ b * lambdaGammaCheap δ σ μ γ ^ 2) =
        (δ + γ) * c42Coeff δ σ μ γ b -
          μ * (c42Coeff δ σ μ γ b * lambdaGammaCheap δ σ μ γ) := by
      linear_combination c42Coeff δ σ μ γ b * hlam
    rw [hode', hlam', h2, c42Coeff]
    field_simp [(add_pos hδ hγ).ne']; ring
  exact mul_left_cancel₀ (by positivity : (1 / 2) * σ ^ 2 ≠ 0) hcomb

private lemma hasDerivAt_cheapHighGammaSol {δ σ μ γ b : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) (hγ : 0 < γ)
    (hb : xHatCheap δ σ μ < b) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (cheapHighGammaSol δ σ μ γ b) (cheapHighDeriv1 δ σ μ γ b x) x := by
  obtain ⟨m1, m2, _⟩ := cheapHigh_match_xHat (γ := γ) (b := b) hδ hσ hμ
  obtain ⟨n1, n2, _⟩ := cheapHigh_match_b hδ hσ hμ hγ hb
  unfold cheapHighGammaSol cheapHighDeriv1
  refine hasDerivAt_piecewise_two_knots_Ioi
    (f₂ := fun t ↦ c41Coeff δ σ μ γ b * h3Func δ σ μ (t - xHatCheap δ σ μ))
    (f₃ := fun t ↦ c42Coeff δ σ μ γ b * Real.exp (lambdaGammaCheap δ σ μ γ * (t - b)) +
      (γ / (γ + δ)) *
        (t - b + c41Coeff δ σ μ γ b * h3Func δ σ μ (b - xHatCheap δ σ μ) + μ / (δ + γ)))
    (f₂' := fun t ↦ c41Coeff δ σ μ γ b * h3Deriv δ σ μ (t - xHatCheap δ σ μ))
    (f₃' := fun t ↦ c42Coeff δ σ μ γ b * lambdaGammaCheap δ σ μ γ *
      Real.exp (lambdaGammaCheap δ σ μ γ * (t - b)) + γ / (γ + δ))
    (xHatCheap_pos hδ hσ hμ) hb
    (fun y hy ↦ hasDerivAt_const_mul_rpow hy.1) (fun y _ ↦ ?_) (fun y _ ↦ ?_) m1 n1 m2 n2 hx
  · simpa [Function.comp_def] using
      ((hasDerivAt_h3Func δ σ μ (y - xHatCheap δ σ μ)).comp y
        ((hasDerivAt_id' y).sub_const (xHatCheap δ σ μ))).const_mul (c41Coeff δ σ μ γ b)
  · have hexp : HasDerivAt (fun t ↦ Real.exp (lambdaGammaCheap δ σ μ γ * (t - b)))
        (Real.exp (lambdaGammaCheap δ σ μ γ * (y - b)) * lambdaGammaCheap δ σ μ γ) y :=
      ((((hasDerivAt_id' y).sub_const b).const_mul (lambdaGammaCheap δ σ μ γ)).exp).congr_deriv
        (by ring)
    have hlin : HasDerivAt (fun t ↦ (γ / (γ + δ)) *
        (t - b + c41Coeff δ σ μ γ b * h3Func δ σ μ (b - xHatCheap δ σ μ) + μ / (δ + γ)))
        (γ / (γ + δ)) y :=
      (((((hasDerivAt_id' y).sub_const b).add_const _).add_const _).const_mul
        (γ / (γ + δ))).congr_deriv (by ring)
    exact ((hexp.const_mul (c42Coeff δ σ μ γ b)).add hlin).congr_deriv (by ring)

private lemma hasDerivAt_cheapHighDeriv1 {δ σ μ γ b : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) (hγ : 0 < γ)
    (hb : xHatCheap δ σ μ < b) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (cheapHighDeriv1 δ σ μ γ b) (cheapHighDeriv2 δ σ μ γ b x) x := by
  obtain ⟨_, m2, m3⟩ := cheapHigh_match_xHat (γ := γ) (b := b) hδ hσ hμ
  obtain ⟨_, n2, n3⟩ := cheapHigh_match_b hδ hσ hμ hγ hb
  unfold cheapHighDeriv1 cheapHighDeriv2
  refine hasDerivAt_piecewise_two_knots_Ioi
    (f₁' := fun t ↦ c41Coeff δ σ μ γ b * (δ * etaBar σ μ / (1 + δ * etaBar σ μ)) *
      (δ * etaBar σ μ / (1 + δ * etaBar σ μ) - 1) *
      t ^ (δ * etaBar σ μ / (1 + δ * etaBar σ μ) - 2))
    (f₂ := fun t ↦ c41Coeff δ σ μ γ b * h3Deriv δ σ μ (t - xHatCheap δ σ μ))
    (f₃ := fun t ↦ c42Coeff δ σ μ γ b * lambdaGammaCheap δ σ μ γ *
      Real.exp (lambdaGammaCheap δ σ μ γ * (t - b)) + γ / (γ + δ))
    (f₂' := fun t ↦ c41Coeff δ σ μ γ b * h3Deriv2 δ σ μ (t - xHatCheap δ σ μ))
    (f₃' := fun t ↦ c42Coeff δ σ μ γ b * (lambdaGammaCheap δ σ μ γ) ^ 2 *
      Real.exp (lambdaGammaCheap δ σ μ γ * (t - b)))
    (xHatCheap_pos hδ hσ hμ) hb
    (fun y hy ↦ (hasDerivAt_const_mul_rpow hy.1).congr_deriv
      (by rw [show δ * etaBar σ μ / (1 + δ * etaBar σ μ) - 1 - 1 =
        δ * etaBar σ μ / (1 + δ * etaBar σ μ) - 2 by ring]))
    (fun y _ ↦ ?_) (fun y _ ↦ ?_) m2 n2 m3 n3 hx
  · simpa [Function.comp_def] using
      ((hasDerivAt_h3Deriv δ σ μ (y - xHatCheap δ σ μ)).comp y
        ((hasDerivAt_id' y).sub_const (xHatCheap δ σ μ))).const_mul (c41Coeff δ σ μ γ b)
  · have hexp : HasDerivAt (fun t ↦ Real.exp (lambdaGammaCheap δ σ μ γ * (t - b)))
        (Real.exp (lambdaGammaCheap δ σ μ γ * (y - b)) * lambdaGammaCheap δ σ μ γ) y :=
      ((((hasDerivAt_id' y).sub_const b).const_mul (lambdaGammaCheap δ σ μ γ)).exp).congr_deriv
        (by ring)
    exact ((hexp.const_mul (c42Coeff δ σ μ γ b * lambdaGammaCheap δ σ μ γ)).add_const
      (γ / (γ + δ))).congr_deriv (by ring)

private lemma deriv_cheapHighGammaSol {δ σ μ γ b x : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hμ : 0 < μ) (hγ : 0 < γ) (hb : xHatCheap δ σ μ < b) (hx : 0 < x) :
    deriv (cheapHighGammaSol δ σ μ γ b) x = cheapHighDeriv1 δ σ μ γ b x :=
  (hasDerivAt_cheapHighGammaSol hδ hσ hμ hγ hb hx).deriv

private lemma deriv2_cheapHighGammaSol {δ σ μ γ b x : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hμ : 0 < μ) (hγ : 0 < γ) (hb : xHatCheap δ σ μ < b) (hx : 0 < x) :
    deriv (deriv (cheapHighGammaSol δ σ μ γ b)) x = cheapHighDeriv2 δ σ μ γ b x :=
  deriv2_eq_on_Ioi (fun _ ↦ hasDerivAt_cheapHighGammaSol hδ hσ hμ hγ hb)
    (fun _ ↦ hasDerivAt_cheapHighDeriv1 hδ hσ hμ hγ hb) hx

private lemma continuous_cheapHighGammaSol {δ σ μ γ b : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) (hγ : 0 < γ) (hb : xHatCheap δ σ μ < b) :
    Continuous (cheapHighGammaSol δ σ μ γ b) := by
  obtain ⟨m1, _, _⟩ := cheapHigh_match_xHat (γ := γ) (b := b) hδ hσ hμ
  obtain ⟨n1, _, _⟩ := cheapHigh_match_b hδ hσ hμ hγ hb
  have hη : 0 < etaBar σ μ := etaBar_pos hσ hμ
  refine continuous_piecewise_two_knots
    (f₃ := fun t ↦ c42Coeff δ σ μ γ b * Real.exp (lambdaGammaCheap δ σ μ γ * (t - b)) +
      (γ / (γ + δ)) *
        (t - b + c41Coeff δ σ μ γ b * h3Func δ σ μ (b - xHatCheap δ σ μ) + μ / (δ + γ)))
    hb ?_ (by unfold h3Func; fun_prop) (by fun_prop) m1 n1
  exact (continuous_const.mul (Real.continuous_rpow_const (by positivity))).continuousOn

private lemma continuousOn_cheapHighDeriv2 {δ σ μ γ b : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) (hγ : 0 < γ) (hb : xHatCheap δ σ μ < b) :
    ContinuousOn (cheapHighDeriv2 δ σ μ γ b) (Set.Ioi 0) := by
  obtain ⟨_, _, m3⟩ := cheapHigh_match_xHat (γ := γ) (b := b) hδ hσ hμ
  obtain ⟨_, _, n3⟩ := cheapHigh_match_b hδ hσ hμ hγ hb
  have hxHat : 0 < xHatCheap δ σ μ := xHatCheap_pos hδ hσ hμ
  refine continuousOn_Ioi_piecewise_two_knots
    (f₃ := fun t ↦ c42Coeff δ σ μ γ b * (lambdaGammaCheap δ σ μ γ) ^ 2 *
      Real.exp (lambdaGammaCheap δ σ μ γ * (t - b)))
    hxHat hb ?_ ?_ (by unfold h3Deriv2; fun_prop) (by fun_prop) m3 n3
  · exact continuousOn_const.mul (continuousOn_id.rpow_const fun t ht ↦ Or.inl ht.1.ne')
  · exact (continuousAt_const.mul
      (continuousAt_id.rpow_const (Or.inl hxHat.ne'))).continuousWithinAt

/-- Smoothness, boundary behavior, and NLPDS solution property of `cheapHighGammaSol` for
`b > \hat{x}` and `\eta = \mu`. -/
theorem pr4 {δ σ μ γ b : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) (hγ : 0 < γ)
    (hb : xHatCheap δ σ μ < b) :
    ContDiffOn ℝ 2 (cheapHighGammaSol δ σ μ γ b) (Set.Ioi 0) ∧
    ContinuousOn (cheapHighGammaSol δ σ μ γ b) (Set.Ici 0) ∧
    cheapHighGammaSol δ σ μ γ b 0 = 0 ∧
    isNlpdsSolution δ σ μ μ γ (cheapHighGammaSol δ σ μ γ b) (xHatCheap δ σ μ) b := by
  have hxHat : 0 < xHatCheap δ σ μ := xHatCheap_pos hδ hσ hμ
  have hη : 0 < etaBar σ μ := etaBar_pos hσ hμ
  have hc2 : ContDiffOn ℝ 2 (cheapHighGammaSol δ σ μ γ b) (Set.Ioi 0) :=
    contDiffOn_Ioi_of_hasDerivAt (fun _ ↦ hasDerivAt_cheapHighGammaSol hδ hσ hμ hγ hb)
      (fun _ ↦ hasDerivAt_cheapHighDeriv1 hδ hσ hμ hγ hb)
      (continuousOn_cheapHighDeriv2 hδ hσ hμ hγ hb)
  have hcont : ContinuousOn (cheapHighGammaSol δ σ μ γ b) (Set.Ici 0) :=
    (continuous_cheapHighGammaSol hδ hσ hμ hγ hb).continuousOn
  have hv0 : cheapHighGammaSol δ σ μ γ b 0 = 0 := by
    rw [cheapHighGammaSol, ite_eq_left hxHat,
      Real.zero_rpow (by positivity : δ * etaBar σ μ / (1 + δ * etaBar σ μ) ≠ 0), mul_zero]
  refine ⟨hc2, hcont, hv0, ?_⟩
  rw [isNlpdsSolution_def]
  refine ⟨hv0, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hx0 : 0 < x := hx.1
    rw [deriv_cheapHighGammaSol hδ hσ hμ hγ hb hx0, deriv2_cheapHighGammaSol hδ hσ hμ hγ hb hx0,
      cheapHighGammaSol, ite_eq_left hx.2, cheapHighDeriv1, ite_eq_left hx.2,
      cheapHighDeriv2, ite_eq_left hx.2, ite_eq_right (not_lt_of_gt (hx.2.trans hb))]
    set c := c41Coeff δ σ μ γ b
    set p := δ * etaBar σ μ / (1 + δ * etaBar σ μ)
    have hc_pos : 0 < c := c41Coeff_pos hδ hσ hμ hγ hb.le
    have hden : 1 + δ * etaBar σ μ ≠ 0 := by positivity
    have hp_lt : p < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have hp1_ne : p - 1 ≠ 0 := sub_ne_zero.mpr hp_lt.ne
    have hp_pos : 0 < p := by positivity
    have hpow_sq : (x ^ (p - 1)) ^ 2 = x ^ p * x ^ (p - 2) := by
      rw [← Real.rpow_natCast (x ^ (p - 1)) 2, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
      congr 1; ring
    have hx2_ne : x ^ (p - 2) ≠ 0 := (Real.rpow_pos_of_pos hx0 (p - 2)).ne'
    have h1 : -μ ^ 2 * (c * p * x ^ (p - 1)) ^ 2 /
        (2 * σ ^ 2 * (c * p * (p - 1) * x ^ (p - 2))) =
        -(μ ^ 2 / (2 * σ ^ 2)) * (p / (p - 1)) * (c * x ^ p) := by
      rw [show (c * p * x ^ (p - 1)) ^ 2 = c ^ 2 * p ^ 2 * (x ^ (p - 1)) ^ 2 by ring, hpow_sq]
      field_simp [hσ.ne', hc_pos.ne', hp_pos.ne', hp1_ne, hx2_ne]
    have h2 : -(μ ^ 2 / (2 * σ ^ 2)) * (p / (p - 1)) = δ := by
      dsimp only [p]; rw [etaBar_def]; field_simp [hσ.ne', hμ.ne', hden]; ring
    linarith [h1.trans (by rw [h2])]
  · have hx0 : 0 < x := hxHat.trans hx
    have hn_hat : ¬ (x < xHatCheap δ σ μ) := not_lt_of_gt hx
    rw [deriv_cheapHighGammaSol hδ hσ hμ hγ hb hx0, deriv2_cheapHighGammaSol hδ hσ hμ hγ hb hx0]
    rcases lt_trichotomy x b with hxb | rfl | hbx
    · rw [cheapHighGammaSol, ite_eq_right hn_hat, ite_eq_left hxb,
        cheapHighDeriv1, ite_eq_right hn_hat, ite_eq_left hxb,
        cheapHighDeriv2, ite_eq_right hn_hat, ite_eq_left hxb,
        ite_eq_right (not_lt_of_gt hxb)]
      linear_combination c41Coeff δ σ μ γ b * h3Func_ode μ hδ hσ (x - xHatCheap δ σ μ)
    · rw [cheapHighGammaSol, ite_eq_right hn_hat, ite_eq_right (lt_irrefl x),
        cheapHighDeriv1, ite_eq_right hn_hat, ite_eq_right (lt_irrefl x),
        cheapHighDeriv2, ite_eq_right hn_hat, ite_eq_right (lt_irrefl x),
        ite_eq_right (lt_irrefl x)]
      simp only [sub_self, mul_zero, Real.exp_zero, mul_one, zero_add, add_zero]
      have hlam := lambdaGammaCheap_quad hδ hσ hγ (μ := μ)
      suffices (1 / 2) * σ ^ 2 * (c42Coeff δ σ μ γ x * lambdaGammaCheap δ σ μ γ ^ 2) +
          μ * (c42Coeff δ σ μ γ x * lambdaGammaCheap δ σ μ γ + γ / (γ + δ)) -
          δ * (c42Coeff δ σ μ γ x +
            γ / (γ + δ) * (c41Coeff δ σ μ γ x * h3Func δ σ μ (x - xHatCheap δ σ μ) +
              μ / (δ + γ))) =
          c42Coeff δ σ μ γ x *
            ((1 / 2) * σ ^ 2 * lambdaGammaCheap δ σ μ γ ^ 2 +
              μ * lambdaGammaCheap δ σ μ γ - (δ + γ)) by
        rw [this, hlam, mul_zero]
      rw [c42Coeff]
      field_simp [(add_pos hδ hγ).ne', (add_pos hγ hδ).ne']
      ring
    · have hn_b : ¬ (x < b) := not_lt_of_gt hbx
      rw [cheapHighGammaSol, ite_eq_right hn_hat, ite_eq_right hn_b,
        cheapHighDeriv1, ite_eq_right hn_hat, ite_eq_right hn_b,
        cheapHighDeriv2, ite_eq_right hn_hat, ite_eq_right hn_b,
        ite_eq_left hbx, cheapHighGammaSol_at_b hδ hγ hb]
      have hlam := lambdaGammaCheap_quad hδ hσ hγ (μ := μ)
      suffices (1 / 2) * σ ^ 2 * (c42Coeff δ σ μ γ b * lambdaGammaCheap δ σ μ γ ^ 2 *
          Real.exp (lambdaGammaCheap δ σ μ γ * (x - b))) +
          μ * (c42Coeff δ σ μ γ b * lambdaGammaCheap δ σ μ γ *
            Real.exp (lambdaGammaCheap δ σ μ γ * (x - b)) + γ / (γ + δ)) -
          δ * (c42Coeff δ σ μ γ b * Real.exp (lambdaGammaCheap δ σ μ γ * (x - b)) +
            γ / (γ + δ) * (x - b + c41Coeff δ σ μ γ b * h3Func δ σ μ (b - xHatCheap δ σ μ) +
              μ / (δ + γ))) +
          γ * (x - b + c41Coeff δ σ μ γ b * h3Func δ σ μ (b - xHatCheap δ σ μ) -
            (c42Coeff δ σ μ γ b * Real.exp (lambdaGammaCheap δ σ μ γ * (x - b)) +
              γ / (γ + δ) * (x - b + c41Coeff δ σ μ γ b * h3Func δ σ μ (b - xHatCheap δ σ μ) +
                μ / (δ + γ)))) =
          c42Coeff δ σ μ γ b * Real.exp (lambdaGammaCheap δ σ μ γ * (x - b)) *
            ((1 / 2) * σ ^ 2 * lambdaGammaCheap δ σ μ γ ^ 2 +
              μ * lambdaGammaCheap δ σ μ γ - (δ + γ)) by
        rw [this, hlam, mul_zero]
      field_simp [(add_pos hδ hγ).ne', (add_pos hγ hδ).ne']
      ring

private lemma cheapHigh_ratio_below_xHat {δ σ μ γ b x : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hμ : 0 < μ) (hγ : 0 < γ) (hb : xHatCheap δ σ μ ≤ b)
    (hx : x ∈ Set.Ioo 0 (xHatCheap δ σ μ)) :
    cheapHighDeriv1 δ σ μ γ b x / cheapHighDeriv2 δ σ μ γ b x = -(1 + δ * etaBar σ μ) * x := by
  rw [cheapHighDeriv1, ite_eq_left hx.2, cheapHighDeriv2, ite_eq_left hx.2]
  have hc41 := (c41Coeff_pos hδ hσ hμ hγ hb).ne'
  have hη := etaBar_pos hσ hμ
  set p := δ * etaBar σ μ / (1 + δ * etaBar σ μ)
  have hden : 1 + δ * etaBar σ μ ≠ 0 := by positivity
  have hp_ne : p ≠ 0 := by positivity
  have hp1 : p - 1 = -1 / (1 + δ * etaBar σ μ) := by dsimp only [p]; field_simp [hden]; ring
  have hp1_ne : p - 1 ≠ 0 := by rw [hp1]; positivity
  have hpow : x ^ (p - 1) / x ^ (p - 2) = x := by
    rw [← Real.rpow_sub hx.1, show p - 1 - (p - 2) = 1 by ring, Real.rpow_one]
  have hsplit : c41Coeff δ σ μ γ b * p * x ^ (p - 1) /
      (c41Coeff δ σ μ γ b * p * (p - 1) * x ^ (p - 2)) =
      (1 / (p - 1)) * (x ^ (p - 1) / x ^ (p - 2)) := by field_simp [hc41, hp_ne, hp1_ne]
  rw [hsplit, hpow, hp1]
  field_simp [hden]

private lemma cheapHigh_ratio_at_xHat {δ σ μ γ b : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ : 0 < γ) (hb : xHatCheap δ σ μ < b) :
    -μ * cheapHighDeriv1 δ σ μ γ b (xHatCheap δ σ μ) /
      (σ ^ 2 * cheapHighDeriv2 δ σ μ γ b (xHatCheap δ σ μ)) = 1 := by
  have hxHat : 0 < xHatCheap δ σ μ := xHatCheap_pos hδ hσ hμ
  rw [cheapHighDeriv1, ite_eq_right (lt_irrefl _), ite_eq_left hb,
    cheapHighDeriv2, ite_eq_right (lt_irrefl _), ite_eq_left hb, sub_self,
    h3Deriv_zero hδ hσ hμ, h3Deriv2_zero hδ hσ hμ]
  set xHat := xHatCheap δ σ μ
  set p := δ * etaBar σ μ / (1 + δ * etaBar σ μ)
  have hc41 := (c41Coeff_pos hδ hσ hμ hγ hb.le).ne'
  have hη := etaBar_pos hσ hμ
  have hden : 1 + δ * etaBar σ μ ≠ 0 := by positivity
  have hp_ne : p ≠ 0 := by positivity
  have hp1 : p - 1 = -1 / (1 + δ * etaBar σ μ) := by dsimp only [p]; field_simp [hden]; ring
  have hp1_ne : p - 1 ≠ 0 := by rw [hp1]; positivity
  have hpow : xHat ^ (-1 / (1 + δ * etaBar σ μ)) / xHat ^ (p - 2) = xHat := by
    rw [← Real.rpow_sub hxHat,
      show -1 / (1 + δ * etaBar σ μ) - (p - 2) = 1 by dsimp only [p]; field_simp [hden]; ring,
      Real.rpow_one]
  have hsplit : -μ * (c41Coeff δ σ μ γ b * (p * xHat ^ (-1 / (1 + δ * etaBar σ μ)))) /
      (σ ^ 2 * (c41Coeff δ σ μ γ b * (p * (p - 1) * xHat ^ (p - 2)))) =
      -(μ / σ ^ 2) * (1 / (p - 1)) *
        (xHat ^ (-1 / (1 + δ * etaBar σ μ)) / xHat ^ (p - 2)) := by
    field_simp [hc41, hp_ne, hp1_ne]
  have hcoeff : -(μ / σ ^ 2) * (1 / (p - 1)) = 1 / xHat := by
    rw [hp1]; change -(μ / σ ^ 2) * (1 / (-1 / (1 + δ * etaBar σ μ))) = 1 / xHatCheap δ σ μ
    rw [xHatCheap_def, etaBar_def]; field_simp [hσ.ne', hμ.ne', hden]
  rw [hsplit, hpow, hcoeff, one_div_mul_cancel hxHat.ne']

/-- Monotonicity, strict concavity, and linear feedback control of `cheapHighGammaSol` on
`(0, \hat{x})` for any fixed barrier `b > \hat{x}`. -/
theorem rem_cheapHighGammaSol_below_xHat {δ σ μ γ b : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hμ : 0 < μ) (hγ : 0 < γ) (hb : xHatCheap δ σ μ < b) :
    let xHat := xHatCheap δ σ μ
    let v := cheapHighGammaSol δ σ μ γ b
    0 < c41Coeff δ σ μ γ b ∧
    StrictMonoOn v (Set.Ioo 0 xHat) ∧
    (∀ x ∈ Set.Ioo 0 xHat, deriv (deriv v) x < 0) ∧
    (∀ x ∈ Set.Ioo 0 xHat,
      optimalRetentionFeedback σ μ v xHat x = (μ / σ ^ 2) * (1 + δ * etaBar σ μ) * x) ∧
    StrictMonoOn (optimalRetentionFeedback σ μ v xHat) (Set.Ioo 0 xHat) ∧
    -μ * deriv v xHat / (σ ^ 2 * deriv (deriv v) xHat) = 1 ∧
    optimalRetentionFeedback σ μ v xHat xHat = 1 := by
  intro xHat v
  have hxHat : 0 < xHat := xHatCheap_pos hδ hσ hμ
  have hη : 0 < etaBar σ μ := etaBar_pos hσ hμ
  have hc41 := c41Coeff_pos hδ hσ hμ hγ hb.le
  have hv' : ∀ x > 0, HasDerivAt v (cheapHighDeriv1 δ σ μ γ b x) x :=
    fun x hx ↦ hasDerivAt_cheapHighGammaSol hδ hσ hμ hγ hb hx
  have hv'' : ∀ x > 0, HasDerivAt (cheapHighDeriv1 δ σ μ γ b) (cheapHighDeriv2 δ σ μ γ b x) x :=
    fun x hx ↦ hasDerivAt_cheapHighDeriv1 hδ hσ hμ hγ hb hx
  have hconc : ∀ x ∈ Set.Ioo 0 xHat, deriv (deriv v) x < 0 := by
    intro x hx
    rw [deriv2_eq_on_Ioi hv' hv'' hx.1, cheapHighDeriv2, ite_eq_left hx.2]
    set p := δ * etaBar σ μ / (1 + δ * etaBar σ μ)
    have hp_sub : p - 1 < 0 :=
      sub_lt_zero.mpr ((div_lt_one (by positivity)).mpr (by linarith [mul_pos hδ hη]))
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hc41 (by positivity)) hp_sub)
      (Real.rpow_pos_of_pos hx.1 _)
  have hmono : StrictMonoOn v (Set.Ioo 0 xHat) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo 0 xHat)
      (continuous_cheapHighGammaSol hδ hσ hμ hγ hb).continuousOn fun x hx ↦ ?_
    rw [interior_Ioo] at hx
    rw [(hv' x hx.1).deriv, cheapHighDeriv1, ite_eq_left hx.2]
    exact mul_pos (mul_pos hc41 (by positivity)) (Real.rpow_pos_of_pos hx.1 _)
  have hfb : ∀ x ∈ Set.Ioo 0 xHat,
      optimalRetentionFeedback σ μ v xHat x = (μ / σ ^ 2) * (1 + δ * etaBar σ μ) * x := by
    intro x hx
    rw [optimalRetentionFeedback_def, ite_eq_left hx.2, (hv' x hx.1).deriv,
      deriv2_eq_on_Ioi hv' hv'' hx.1]
    have hrat := cheapHigh_ratio_below_xHat (γ := γ) hδ hσ hμ hγ hb.le hx
    linear_combination (-μ / σ ^ 2) * hrat
  have hfb_mono : StrictMonoOn (optimalRetentionFeedback σ μ v xHat) (Set.Ioo 0 xHat) := by
    intro x hx y hy hxy
    rw [hfb x hx, hfb y hy]
    exact mul_lt_mul_of_pos_left hxy (by positivity)
  have hat : -μ * deriv v xHat / (σ ^ 2 * deriv (deriv v) xHat) = 1 := by
    rw [(hv' xHat hxHat).deriv, deriv2_eq_on_Ioi hv' hv'' hxHat]
    exact cheapHigh_ratio_at_xHat hδ hσ hμ hγ hb
  exact ⟨hc41, hmono, hconc, hfb, hfb_mono, hat,
    by rw [optimalRetentionFeedback_def, ite_eq_right (lt_irrefl xHat)]⟩

/-- Free-boundary ratio function `g_4(b) = h_3(b) / h'_3(b)` for cheap reinsurance. -/
def g4Func (δ σ μ b : ℝ) : ℝ := h3Func δ σ μ b / deriv (h3Func δ σ μ) b

/-- Definitional unfolding lemma for `g4Func`. -/
theorem g4Func_def (δ σ μ b : ℝ) :
    g4Func δ σ μ b = h3Func δ σ μ b / deriv (h3Func δ σ μ) b := rfl

private lemma g4Func_eq (δ σ μ b : ℝ) :
    g4Func δ σ μ b = h3Func δ σ μ b / h3Deriv δ σ μ b := by
  rw [g4Func_def, deriv_h3Func_eq]

private lemma g4Func_zero {δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) :
    g4Func δ σ μ 0 = μ / (2 * δ) := by
  rw [g4Func_eq, h3Func_zero hδ hσ hμ, h3Deriv_zero hδ hσ hμ]
  have hx : 0 < xHatCheap δ σ μ := xHatCheap_pos hδ hσ hμ
  have hη : 0 < etaBar σ μ := etaBar_pos hσ hμ
  have hden : 1 + δ * etaBar σ μ ≠ 0 := by positivity
  have hpow : (xHatCheap δ σ μ) ^ (δ * etaBar σ μ / (1 + δ * etaBar σ μ)) /
      (xHatCheap δ σ μ) ^ (-1 / (1 + δ * etaBar σ μ)) = xHatCheap δ σ μ := by
    rw [← Real.rpow_sub hx]
    have hexp : δ * etaBar σ μ / (1 + δ * etaBar σ μ) - -1 / (1 + δ * etaBar σ μ) = 1 := by
      field_simp [hden]
      ring
    rw [hexp, Real.rpow_one]
  calc
    (xHatCheap δ σ μ) ^ (δ * etaBar σ μ / (1 + δ * etaBar σ μ)) /
        (δ * etaBar σ μ / (1 + δ * etaBar σ μ) *
          (xHatCheap δ σ μ) ^ (-1 / (1 + δ * etaBar σ μ)))
      = ((xHatCheap δ σ μ) ^ (δ * etaBar σ μ / (1 + δ * etaBar σ μ)) /
          (xHatCheap δ σ μ) ^ (-1 / (1 + δ * etaBar σ μ))) /
          (δ * etaBar σ μ / (1 + δ * etaBar σ μ)) := by ring
    _ = xHatCheap δ σ μ / (δ * etaBar σ μ / (1 + δ * etaBar σ μ)) := by rw [hpow]
    _ = μ / (2 * δ) := by
        rw [xHatCheap_def, etaBar_def]
        field_simp [hδ.ne', hσ.ne', hμ.ne', hden]

private lemma strictMono_g4Func {δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) :
    StrictMono (g4Func δ σ μ) := by
  have hfn : g4Func δ σ μ = fun b ↦ h3Func δ σ μ b / h3Deriv δ σ μ b :=
    funext (g4Func_eq δ σ μ)
  rw [hfn]
  refine strictMono_of_deriv_pos fun b ↦ ?_
  have hd_ne : h3Deriv δ σ μ b ≠ 0 := (h3Deriv_pos hδ hσ hμ b).ne'
  have hder : HasDerivAt (fun t ↦ h3Func δ σ μ t / h3Deriv δ σ μ t)
      ((h3Deriv δ σ μ b * h3Deriv δ σ μ b - h3Func δ σ μ b * h3Deriv2 δ σ μ b) /
        (h3Deriv δ σ μ b) ^ 2) b :=
    (hasDerivAt_h3Func δ σ μ b).div (hasDerivAt_h3Deriv δ σ μ b) hd_ne
  rw [hder.deriv]
  have hdiff : thetaPosCheap δ σ μ - thetaNegCheap δ σ μ ≠ 0 :=
    (sub_pos.mpr (thetaNegCheap_lt_thetaPosCheap hδ hσ hμ)).ne'
  have hwr : h3Deriv δ σ μ b * h3Deriv δ σ μ b - h3Func δ σ μ b * h3Deriv2 δ σ μ b =
      aBar1Cheap δ σ μ * aBar2Cheap δ σ μ *
        Real.exp ((thetaPosCheap δ σ μ + thetaNegCheap δ σ μ) * b) := by
    unfold h3Func h3Deriv h3Deriv2
    have hexp : Real.exp (thetaPosCheap δ σ μ * b) * Real.exp (thetaNegCheap δ σ μ * b) =
        Real.exp ((thetaPosCheap δ σ μ + thetaNegCheap δ σ μ) * b) := by
      rw [← Real.exp_add]
      ring_nf
    rw [← hexp]
    field_simp [hdiff]
    ring
  rw [hwr]
  have ha1 := aBar1Cheap_pos hδ hσ hμ
  have ha2 := aBar2Cheap_pos hδ hσ hμ
  positivity

private lemma continuous_g4Func {δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) :
    Continuous (g4Func δ σ μ) := by
  rw [funext (g4Func_eq δ σ μ)]
  exact Continuous.div (by unfold h3Func; fun_prop) (by unfold h3Deriv; fun_prop)
    fun b ↦ (h3Deriv_pos hδ hσ hμ b).ne'

/-- Monotonicity and asymptotic limits of `g_4(b)` on `(0, \infty)`. -/
theorem l3_1 {δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) :
    StrictMonoOn (g4Func δ σ μ) (Set.Ioi 0) ∧
    Tendsto (g4Func δ σ μ) (𝓝[>] 0) (𝓝 (μ / (2 * δ))) ∧
    Tendsto (g4Func δ σ μ) atTop (𝓝 (1 / thetaPosCheap δ σ μ)) := by
  have hmono := strictMono_g4Func hδ hσ hμ
  have hcont := continuous_g4Func hδ hσ hμ
  refine ⟨hmono.strictMonoOn (Set.Ioi 0), ?_, ?_⟩
  · have h0 := hcont.continuousWithinAt (s := Set.Ioi 0) (x := 0)
    rwa [ContinuousWithinAt, g4Func_zero hδ hσ hμ] at h0
  · have hfn : g4Func δ σ μ =ᶠ[atTop] fun b ↦
        (aBar1Cheap δ σ μ -
          aBar2Cheap δ σ μ * Real.exp ((thetaNegCheap δ σ μ - thetaPosCheap δ σ μ) * b)) /
        (aBar1Cheap δ σ μ * thetaPosCheap δ σ μ -
          aBar2Cheap δ σ μ * thetaNegCheap δ σ μ *
            Real.exp ((thetaNegCheap δ σ μ - thetaPosCheap δ σ μ) * b)) := by
      refine .of_forall fun b ↦ ?_
      rw [g4Func_eq, h3Func, h3Deriv]
      have hdiff : thetaPosCheap δ σ μ - thetaNegCheap δ σ μ ≠ 0 :=
        (sub_pos.mpr (thetaNegCheap_lt_thetaPosCheap hδ hσ hμ)).ne'
      have hexp_sub : Real.exp (thetaNegCheap δ σ μ * b) =
          Real.exp ((thetaNegCheap δ σ μ - thetaPosCheap δ σ μ) * b) *
            Real.exp (thetaPosCheap δ σ μ * b) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_sub]
      field_simp [hdiff, Real.exp_ne_zero (thetaPosCheap δ σ μ * b)]
    rw [tendsto_congr' hfn]
    have hneg : thetaNegCheap δ σ μ - thetaPosCheap δ σ μ < 0 :=
      sub_neg.mpr (thetaNegCheap_lt_thetaPosCheap hδ hσ hμ)
    have hexp_lim : Tendsto
        (fun b ↦ Real.exp ((thetaNegCheap δ σ μ - thetaPosCheap δ σ μ) * b)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hneg tendsto_id)
    have hnum := (tendsto_const_nhds (x := aBar1Cheap δ σ μ)).sub
      ((tendsto_const_nhds (x := aBar2Cheap δ σ μ)).mul hexp_lim)
    have hden := (tendsto_const_nhds (x := aBar1Cheap δ σ μ * thetaPosCheap δ σ μ)).sub
      ((tendsto_const_nhds (x := aBar2Cheap δ σ μ * thetaNegCheap δ σ μ)).mul hexp_lim)
    have ha1 := (aBar1Cheap_pos hδ hσ hμ).ne'
    have htp := (thetaPosCheap_pos hδ hσ hμ).ne'
    have hlim_eq : (aBar1Cheap δ σ μ - aBar2Cheap δ σ μ * 0) /
        (aBar1Cheap δ σ μ * thetaPosCheap δ σ μ - aBar2Cheap δ σ μ * thetaNegCheap δ σ μ * 0) =
        1 / thetaPosCheap δ σ μ := by field_simp [ha1, htp]; ring
    rw [← hlim_eq]
    exact hnum.div hden (by simp [ha1, htp])

/-- Inverse function `g_4^{-1}(y)` on `(\mu/(2\delta), 1/\theta_+)` for cheap reinsurance. -/
def g4Inv (δ σ μ y : ℝ) : ℝ :=
  sSup {b : ℝ | 0 ≤ b ∧ g4Func δ σ μ b ≤ y}

/-- Definitional unfolding lemma for `g4Inv`. -/
theorem g4Inv_def (δ σ μ y : ℝ) :
    g4Inv δ σ μ y = sSup {b : ℝ | 0 ≤ b ∧ g4Func δ σ μ b ≤ y} := rfl

/-- Positivity and right-inverse specification of `g4Inv` on `(\mu/(2\delta), 1/\theta_+)`. -/
theorem g4Inv_spec {δ σ μ y : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hy : y ∈ Set.Ioo (μ / (2 * δ)) (1 / thetaPosCheap δ σ μ)) :
    0 < g4Inv δ σ μ y ∧ g4Func δ σ μ (g4Inv δ σ μ y) = y := by
  have hmono := strictMono_g4Func hδ hσ hμ
  have hcont := continuous_g4Func hδ hσ hμ
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((tendsto_order.1 (l3_1 hδ hσ hμ).2.2).1 y hy.2)
  set B := max M 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have h0_le_y : g4Func δ σ μ 0 ≤ y := (g4Func_zero hδ hσ hμ).symm ▸ hy.1.le
  obtain ⟨b, hb_mem, hgb⟩ := intermediate_value_Icc hB_pos.le hcont.continuousOn
    ⟨h0_le_y, (hM B (le_max_left M 1)).le⟩
  have hb_pos : 0 < b := by
    rcases eq_or_lt_of_le hb_mem.1 with rfl | hpos
    · rw [g4Func_zero hδ hσ hμ] at hgb; linarith [hy.1]
    · exact hpos
  have hmem : b ∈ {t : ℝ | 0 ≤ t ∧ g4Func δ σ μ t ≤ y} := ⟨hb_pos.le, hgb.le⟩
  have hbdd : ∀ t ∈ {t : ℝ | 0 ≤ t ∧ g4Func δ σ μ t ≤ y}, t ≤ b := fun t ht ↦ by
    by_contra hlt; push Not at hlt; exact (hmono hlt).not_ge (ht.2.trans hgb.symm.le)
  have hsup : g4Inv δ σ μ y = b := le_antisymm (csSup_le ⟨b, hmem⟩ hbdd) (le_csSup ⟨b, hbdd⟩ hmem)
  exact hsup ▸ ⟨hb_pos, hgb⟩

private lemma c41_mul_h3Deriv_eq_one_and_c42_neg {δ σ μ γ bγ : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) (hγ_pos : 0 < γ) (hb_gt : xHatCheap δ σ μ < bγ)
    (hg4_bγ : h3Func δ σ μ (bγ - xHatCheap δ σ μ) /
      h3Deriv δ σ μ (bγ - xHatCheap δ σ μ) = f1Cheap δ σ μ γ) :
    c41Coeff δ σ μ γ bγ * h3Deriv δ σ μ (bγ - xHatCheap δ σ μ) = 1 ∧
    c42Coeff δ σ μ γ bγ < 0 := by
  have hden_ne : h3Deriv δ σ μ (bγ - xHatCheap δ σ μ) ≠ 0 := (h3Deriv_pos hδ hσ hμ _).ne'
  have hlam := lambdaGammaCheap_neg δ γ hσ hμ
  have hdv_bγ_val : c41Coeff δ σ μ γ bγ * h3Deriv δ σ μ (bγ - xHatCheap δ σ μ) = 1 := by
    rw [c41Coeff, deriv_h3Func_eq, (div_eq_iff hden_ne).mp hg4_bγ, f1Cheap_eq hδ hσ hμ hγ_pos]
    set D := γ / (γ + δ) - μ * γ * lambdaGammaCheap δ σ μ γ / (δ + γ) ^ 2
    have hpos_num : 0 < D := by
      have hb' : 0 < -(μ * γ * lambdaGammaCheap δ σ μ γ / (δ + γ) ^ 2) :=
        neg_pos.mpr (div_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg (mul_pos hμ hγ_pos) hlam) (sq_pos_of_pos (add_pos hδ hγ_pos)))
      linarith [show 0 < γ / (γ + δ) by positivity]
    have hden_eq : h3Deriv δ σ μ (bγ - xHatCheap δ σ μ) -
        lambdaGammaCheap δ σ μ γ * δ / (γ + δ) *
          (1 / (lambdaGammaCheap δ σ μ γ * δ) *
            (δ + lambdaGammaCheap δ σ μ γ * μ * γ / (δ + γ)) *
            h3Deriv δ σ μ (bγ - xHatCheap δ σ μ)) =
        D * h3Deriv δ σ μ (bγ - xHatCheap δ σ μ) := by
      dsimp only [D]; field_simp [hδ.ne', hlam.ne, (add_pos hδ hγ_pos).ne']; ring
    change D / _ * h3Deriv δ σ μ (bγ - xHatCheap δ σ μ) = 1
    rw [hden_eq, div_mul_eq_mul_div, div_self (mul_ne_zero hpos_num.ne' hden_ne)]
  refine ⟨hdv_bγ_val, ?_⟩
  have hmatch := (cheapHigh_match_b hδ hσ hμ hγ_pos hb_gt).2.1
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at hmatch
  have h3 : c42Coeff δ σ μ γ bγ * lambdaGammaCheap δ σ μ γ = δ / (γ + δ) := by
    have : 1 - γ / (γ + δ) = δ / (γ + δ) := by field_simp [(add_pos hδ hγ_pos).ne']; ring
    linarith [hmatch.symm.trans hdv_bγ_val]
  exact neg_of_mul_pos_left (by rw [h3]; positivity) hlam.le

private lemma deriv2_cheapHighGammaSol_neg_and_mono {δ σ μ γ bγ : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) (hγ_pos : 0 < γ) (hb_gt : xHatCheap δ σ μ < bγ)
    (hg4_bγ : h3Func δ σ μ (bγ - xHatCheap δ σ μ) /
      h3Deriv δ σ μ (bγ - xHatCheap δ σ μ) = f1Cheap δ σ μ γ)
    (hc42_neg : c42Coeff δ σ μ γ bγ < 0) :
    let v := cheapHighGammaSol δ σ μ γ bγ
    (∀ x > 0, deriv (deriv v) x < 0) ∧ StrictMonoOn v (Set.Ioi 0) := by
  intro v
  have hf1_lt_div : f1Cheap δ σ μ γ < μ / δ := f1Cheap_lt_div hδ hσ hμ hγ_pos
  have hc41 := c41Coeff_pos hδ hσ hμ hγ_pos hb_gt.le
  have hη := etaBar_pos hσ hμ
  have hconc : ∀ x > 0, deriv (deriv v) x < 0 := by
    intro x hx
    rw [deriv2_cheapHighGammaSol hδ hσ hμ hγ_pos hb_gt hx]
    dsimp only [cheapHighDeriv2]
    split_ifs with h1 h2
    · set p := δ * etaBar σ μ / (1 + δ * etaBar σ μ)
      have hp_sub : p - 1 < 0 :=
        sub_lt_zero.mpr ((div_lt_one (by positivity)).mpr (by linarith [mul_pos hδ hη]))
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hc41 (by positivity)) hp_sub)
        (Real.rpow_pos_of_pos hx _)
    · have hode := h3Func_ode μ hδ hσ (x - xHatCheap δ σ μ)
      have hd_pos := h3Deriv_pos hδ hσ hμ (x - xHatCheap δ σ μ)
      have hg4_le : g4Func δ σ μ (x - xHatCheap δ σ μ) ≤ g4Func δ σ μ (bγ - xHatCheap δ σ μ) :=
        (strictMono_g4Func hδ hσ hμ).monotone (by linarith)
      rw [g4Func_eq, g4Func_eq, hg4_bγ, div_le_iff₀ hd_pos] at hg4_le
      have hlt2 : δ * (f1Cheap δ σ μ γ * h3Deriv δ σ μ (x - xHatCheap δ σ μ)) <
          μ * h3Deriv δ σ μ (x - xHatCheap δ σ μ) := by
        calc
          δ * (f1Cheap δ σ μ γ * h3Deriv δ σ μ (x - xHatCheap δ σ μ)) <
              δ * ((μ / δ) * h3Deriv δ σ μ (x - xHatCheap δ σ μ)) := by gcongr
          _ = μ * h3Deriv δ σ μ (x - xHatCheap δ σ μ) := by field_simp [hδ.ne']
      have h2_neg : h3Deriv2 δ σ μ (x - xHatCheap δ σ μ) < 0 := by
        nlinarith [sq_pos_of_pos hσ, mul_le_mul_of_nonneg_left hg4_le hδ.le]
      exact mul_neg_of_pos_of_neg hc41 h2_neg
    · exact mul_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos hc42_neg (sq_pos_of_neg (lambdaGammaCheap_neg δ γ hσ hμ)))
        (Real.exp_pos _)
  refine ⟨hconc, strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (continuous_cheapHighGammaSol hδ hσ hμ hγ_pos hb_gt).continuousOn fun x hx ↦ ?_⟩
  rw [interior_Ioi] at hx
  rw [deriv_cheapHighGammaSol hδ hσ hμ hγ_pos hb_gt hx]
  dsimp only [cheapHighDeriv1]
  split_ifs
  · exact mul_pos (mul_pos hc41 (by positivity)) (Real.rpow_pos_of_pos hx _)
  · exact mul_pos hc41 (h3Deriv_pos hδ hσ hμ _)
  · have h1 : 0 < c42Coeff δ σ μ γ bγ * lambdaGammaCheap δ σ μ γ *
        Real.exp (lambdaGammaCheap δ σ μ γ * (x - bγ)) :=
      mul_pos (mul_pos_of_neg_of_neg hc42_neg (lambdaGammaCheap_neg δ γ hσ hμ)) (Real.exp_pos _)
    linarith [show 0 < γ / (γ + δ) by positivity]

private lemma antitoneOn_ratio_cheapHighGammaSol {δ σ μ γ bγ : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) (hγ_pos : 0 < γ) (hb_gt : xHatCheap δ σ μ < bγ)
    (hg4_bγ : h3Func δ σ μ (bγ - xHatCheap δ σ μ) /
      h3Deriv δ σ μ (bγ - xHatCheap δ σ μ) = f1Cheap δ σ μ γ)
    (hc42_neg : c42Coeff δ σ μ γ bγ < 0)
    (hconc : ∀ x > 0, deriv (deriv (cheapHighGammaSol δ σ μ γ bγ)) x < 0) :
    AntitoneOn (fun x ↦ deriv (cheapHighGammaSol δ σ μ γ bγ) x /
      deriv (deriv (cheapHighGammaSol δ σ μ γ bγ)) x) (Set.Ioi 0) := by
  set v := cheapHighGammaSol δ σ μ γ bγ
  have hxHat_pos : 0 < xHatCheap δ σ μ := xHatCheap_pos hδ hσ hμ
  have hf1_lt_div : f1Cheap δ σ μ γ < μ / δ := f1Cheap_lt_div hδ hσ hμ hγ_pos
  let R : ℝ → ℝ := fun x ↦ cheapHighDeriv1 δ σ μ γ bγ x / cheapHighDeriv2 δ σ μ γ bγ x
  have hR_eq : Set.EqOn (fun x ↦ deriv v x / deriv (deriv v) x) R (Set.Ioi 0) := fun x hx ↦ by
    dsimp only [R]
    rw [deriv_cheapHighGammaSol hδ hσ hμ hγ_pos hb_gt hx,
      deriv2_cheapHighGammaSol hδ hσ hμ hγ_pos hb_gt hx]
  have hd2_ne : ∀ x > 0, cheapHighDeriv2 δ σ μ γ bγ x ≠ 0 := fun x hx ↦
    (deriv2_cheapHighGammaSol hδ hσ hμ hγ_pos hb_gt hx ▸ hconc x hx).ne
  have hR_cont : ContinuousOn R (Set.Ioi 0) :=
    ContinuousOn.div
      (DifferentiableOn.continuousOn fun x hx ↦
        (hasDerivAt_cheapHighDeriv1 hδ hσ hμ hγ_pos hb_gt
          hx).differentiableAt.differentiableWithinAt)
      (continuousOn_cheapHighDeriv2 hδ hσ hμ hγ_pos hb_gt) fun x hx ↦ hd2_ne x hx
  refine (antitoneOn_piecewise_deriv hxHat_pos hb_gt hR_cont ?_ ?_ ?_).congr
    fun {x} hx ↦ (hR_eq hx).symm
  · intro x hx
    have hev : R =ᶠ[𝓝 x] fun t ↦ -(1 + δ * etaBar σ μ) * t := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      exact cheapHigh_ratio_below_xHat hδ hσ hμ hγ_pos hb_gt.le ht
    have hd : HasDerivAt (fun t : ℝ ↦ -(1 + δ * etaBar σ μ) * t) (-(1 + δ * etaBar σ μ)) x :=
      ((hasDerivAt_id' x).const_mul (-(1 + δ * etaBar σ μ))).congr_deriv (by ring)
    have hdR := hd.congr_of_eventuallyEq hev
    exact ⟨hdR.deriv ▸ hdR, hdR.deriv ▸ by linarith [mul_pos hδ (etaBar_pos hσ hμ)]⟩
  · intro x hx
    have hg4_lt_of : ∀ t < bγ, δ * g4Func δ σ μ (t - xHatCheap δ σ μ) < μ := fun t ht ↦ by
      have hg4_lt : g4Func δ σ μ (t - xHatCheap δ σ μ) < f1Cheap δ σ μ γ := by
        rw [← hg4_bγ, ← g4Func_eq]; exact strictMono_g4Func hδ hσ hμ (by linarith)
      linarith [mul_lt_mul_of_pos_left (hg4_lt.trans hf1_lt_div) hδ, mul_div_cancel₀ μ hδ.ne']
    have hev : R =ᶠ[𝓝 x] fun t ↦
        (σ ^ 2 / 2) / (δ * g4Func δ σ μ (t - xHatCheap δ σ μ) - μ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      dsimp only [R, cheapHighDeriv1, cheapHighDeriv2]
      rw [ite_eq_right (not_lt_of_gt ht.1), ite_eq_left ht.2,
        ite_eq_right (not_lt_of_gt ht.1), ite_eq_left ht.2]
      have hode := h3Func_ode μ hδ hσ (t - xHatCheap δ σ μ)
      have h2_eq : h3Deriv2 δ σ μ (t - xHatCheap δ σ μ) =
          (2 / σ ^ 2) * (δ * h3Func δ σ μ (t - xHatCheap δ σ μ) -
            μ * h3Deriv δ σ μ (t - xHatCheap δ σ μ)) := by field_simp [hσ.ne']; linarith
      rw [h2_eq, g4Func_eq]
      field_simp [(c41Coeff_pos hδ hσ hμ hγ_pos hb_gt.le).ne',
        (h3Deriv_pos hδ hσ hμ (t - xHatCheap δ σ μ)).ne', hσ.ne',
        sub_ne_zero.mpr (hg4_lt_of t ht.2).ne]
    have hd_g4 : HasDerivAt (fun t ↦ δ * g4Func δ σ μ (t - xHatCheap δ σ μ) - μ)
        (δ * deriv (g4Func δ σ μ) (x - xHatCheap δ σ μ)) x := by
      have hd_inner : DifferentiableAt ℝ (g4Func δ σ μ) (x - xHatCheap δ σ μ) := by
        rw [funext (g4Func_eq δ σ μ)]
        exact ((hasDerivAt_h3Func δ σ μ _).div (hasDerivAt_h3Deriv δ σ μ _)
          (h3Deriv_pos hδ hσ hμ _).ne').differentiableAt
      simpa [Function.comp_def] using
        ((hd_inner.hasDerivAt.comp x ((hasDerivAt_id' x).sub_const (xHatCheap δ σ μ))).const_mul
          δ).sub_const μ
    have hden_neg : δ * g4Func δ σ μ (x - xHatCheap δ σ μ) - μ < 0 :=
      sub_neg.mpr (hg4_lt_of x hx.2)
    have hd_inv : HasDerivAt (fun t ↦
        (σ ^ 2 / 2) / (δ * g4Func δ σ μ (t - xHatCheap δ σ μ) - μ))
        (-(σ ^ 2 / 2) * (δ * deriv (g4Func δ σ μ) (x - xHatCheap δ σ μ)) /
          (δ * g4Func δ σ μ (x - xHatCheap δ σ μ) - μ) ^ 2) x :=
      ((hasDerivAt_const x (σ ^ 2 / 2)).div hd_g4 hden_neg.ne).congr_deriv (by ring)
    have hdR := hd_inv.congr_of_eventuallyEq hev
    refine ⟨hdR.deriv ▸ hdR, hdR.deriv ▸ div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)⟩
    have hg4_deriv_nonneg :=
      (strictMono_g4Func hδ hσ hμ).monotone.deriv_nonneg (x := x - xHatCheap δ σ μ)
    linarith [show 0 ≤ (σ ^ 2 / 2) * (δ * deriv (g4Func δ σ μ) (x - xHatCheap δ σ μ)) by
      positivity]
  · intro x hx
    have hlam := lambdaGammaCheap_neg δ γ hσ hμ
    have hev : R =ᶠ[𝓝 x] fun t ↦
        1 / lambdaGammaCheap δ σ μ γ +
          (γ / (c42Coeff δ σ μ γ bγ * (lambdaGammaCheap δ σ μ γ) ^ 2 * (γ + δ))) *
            Real.exp (-lambdaGammaCheap δ σ μ γ * (t - bγ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      dsimp only [R, cheapHighDeriv1, cheapHighDeriv2]
      rw [ite_eq_right (not_lt_of_gt (hb_gt.trans ht)), ite_eq_right (not_lt_of_gt ht),
        ite_eq_right (not_lt_of_gt (hb_gt.trans ht)), ite_eq_right (not_lt_of_gt ht),
        show Real.exp (-lambdaGammaCheap δ σ μ γ * (t - bγ)) =
          (Real.exp (lambdaGammaCheap δ σ μ γ * (t - bγ)))⁻¹ by
          rw [← Real.exp_neg]; congr 1; ring]
      field_simp [hc42_neg.ne, hlam.ne, (add_pos hδ hγ_pos).ne',
        Real.exp_ne_zero (lambdaGammaCheap δ σ μ γ * (t - bγ))]
    have hexp : HasDerivAt (fun t ↦ Real.exp (-lambdaGammaCheap δ σ μ γ * (t - bγ)))
        (Real.exp (-lambdaGammaCheap δ σ μ γ * (x - bγ)) * (-lambdaGammaCheap δ σ μ γ)) x :=
      ((((hasDerivAt_id' x).sub_const bγ).const_mul (-lambdaGammaCheap δ σ μ γ)).exp).congr_deriv
        (by ring)
    have hdR := ((hexp.const_mul _).const_add _).congr_of_eventuallyEq hev
    refine ⟨hdR.deriv ▸ hdR, ?_⟩
    rw [hdR.deriv]
    have hsimpl : (γ / (c42Coeff δ σ μ γ bγ * lambdaGammaCheap δ σ μ γ ^ 2 * (γ + δ))) *
        (Real.exp (-lambdaGammaCheap δ σ μ γ * (x - bγ)) * (-lambdaGammaCheap δ σ μ γ)) =
        -(γ * Real.exp (-lambdaGammaCheap δ σ μ γ * (x - bγ)) /
          (c42Coeff δ σ μ γ bγ * lambdaGammaCheap δ σ μ γ * (γ + δ))) := by
      field_simp [hc42_neg.ne, hlam.ne, (add_pos hδ hγ_pos).ne']
    rw [hsimpl, neg_nonpos]
    exact div_nonneg (mul_nonneg hγ_pos.le (Real.exp_pos _).le)
      (mul_pos (mul_pos_of_neg_of_neg hc42_neg hlam) (add_pos hγ_pos hδ)).le

/-- Verification that `cheapHighGammaSol` at `b_\gamma = \hat{x} + g_4^{-1}(f_1(\gamma))` solves
both the free-boundary NLPDS and the HJB equation with thresholds `x_\gamma = \hat{x}` and
`b_\gamma` when `\gamma > \bar{\gamma}_1`. -/
theorem T2_1 {δ σ μ γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ : gamma1BarThreshold δ σ μ < γ) :
    let bγ := xHatCheap δ σ μ + g4Inv δ σ μ (f1Cheap δ σ μ γ)
    let v := cheapHighGammaSol δ σ μ γ bγ
    xHatCheap δ σ μ < bγ ∧
    isHjbSolution δ σ μ μ γ v ∧
    isNlpdsSolution δ σ μ μ γ v (xHatCheap δ σ μ) bγ ∧
    ContDiffOn ℝ 2 v (Set.Ioi 0) ∧
    ContinuousOn v (Set.Ici 0) ∧
    StrictMonoOn v (Set.Ioi 0) ∧
    (∀ x > 0, deriv (deriv v) x < 0) ∧
    AntitoneOn (fun x ↦ deriv v x / deriv (deriv v) x) (Set.Ioi 0) ∧
    Tendsto (fun x ↦ μ * deriv v x / (σ ^ 2 * deriv (deriv v) x)) (𝓝[>] 0) (𝓝 0) ∧
    maxRetentionThreshold σ μ v = xHatCheap δ σ μ ∧
    dividendBarrierThreshold v = bγ := by
  intro bγ v
  have hγ1_pos : 0 < gamma1BarThreshold δ σ μ := by rw [gamma1BarThreshold_def]; positivity
  have hγ_pos : 0 < γ := hγ1_pos.trans hγ
  have hf1_gt : μ / (2 * δ) < f1Cheap δ σ μ γ :=
    f1Cheap_gamma1BarThreshold hδ hσ hμ ▸ strictMonoOn_f1Cheap hδ hσ hμ hγ1_pos hγ_pos hγ
  have hdiv_lt : μ / δ < 1 / thetaPosCheap δ σ μ := by
    rw [div_lt_div_iff₀ hδ (thetaPosCheap_pos hδ hσ hμ)]
    nlinarith [thetaPosCheap_mul_lt hδ hσ hμ]
  obtain ⟨hg4_pos, hg4_eq⟩ :=
    g4Inv_spec hδ hσ hμ ⟨hf1_gt, (f1Cheap_lt_div hδ hσ hμ hγ_pos).trans hdiv_lt⟩
  have hb_gt : xHatCheap δ σ μ < bγ := lt_add_of_pos_right _ hg4_pos
  have hxHat_pos : 0 < xHatCheap δ σ μ := xHatCheap_pos hδ hσ hμ
  have hbγ_pos : 0 < bγ := hxHat_pos.trans hb_gt
  obtain ⟨hc2, hcont, _, hnlpds⟩ := pr4 hδ hσ hμ hγ_pos hb_gt
  have hg4_bγ : h3Func δ σ μ (bγ - xHatCheap δ σ μ) /
      h3Deriv δ σ μ (bγ - xHatCheap δ σ μ) = f1Cheap δ σ μ γ := by
    rw [show bγ - xHatCheap δ σ μ = g4Inv δ σ μ (f1Cheap δ σ μ γ) by dsimp [bγ]; ring,
      ← g4Func_eq, hg4_eq]
  obtain ⟨hdv_bγ_val, hc42_neg⟩ :=
    c41_mul_h3Deriv_eq_one_and_c42_neg hδ hσ hμ hγ_pos hb_gt hg4_bγ
  obtain ⟨hconc, hmono⟩ :=
    deriv2_cheapHighGammaSol_neg_and_mono hδ hσ hμ hγ_pos hb_gt hg4_bγ hc42_neg
  have hratio : AntitoneOn (fun x ↦ deriv v x / deriv (deriv v) x) (Set.Ioi 0) :=
    antitoneOn_ratio_cheapHighGammaSol hδ hσ hμ hγ_pos hb_gt hg4_bγ hc42_neg hconc
  have hlim0 : Tendsto (fun x ↦ μ * deriv v x / (σ ^ 2 * deriv (deriv v) x)) (𝓝[>] 0) (𝓝 0) := by
    have hev : (fun x ↦ μ * deriv v x / (σ ^ 2 * deriv (deriv v) x)) =ᶠ[𝓝[>] 0]
        fun x ↦ -(μ / σ ^ 2) * (1 + δ * etaBar σ μ) * x := by
      filter_upwards [Ioo_mem_nhdsGT hxHat_pos] with x hx
      rw [deriv_cheapHighGammaSol hδ hσ hμ hγ_pos hb_gt hx.1,
        deriv2_cheapHighGammaSol hδ hσ hμ hγ_pos hb_gt hx.1]
      linear_combination
        (μ / σ ^ 2) * cheapHigh_ratio_below_xHat (γ := γ) hδ hσ hμ hγ_pos hb_gt.le hx
    rw [tendsto_congr' hev]
    have hc : Continuous (fun x : ℝ ↦ -(μ / σ ^ 2) * (1 + δ * etaBar σ μ) * x) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hat_xHat : -μ * deriv v (xHatCheap δ σ μ) /
      (σ ^ 2 * deriv (deriv v) (xHatCheap δ σ μ)) = 1 := by
    rw [deriv_cheapHighGammaSol hδ hσ hμ hγ_pos hb_gt hxHat_pos,
      deriv2_cheapHighGammaSol hδ hσ hμ hγ_pos hb_gt hxHat_pos]
    exact cheapHigh_ratio_at_xHat hδ hσ hμ hγ_pos hb_gt
  have hxγ_eq : maxRetentionThreshold σ μ v = xHatCheap δ σ μ := by
    refine maxRetentionThreshold_eq_of hxHat_pos (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [deriv_cheapHighGammaSol hδ hσ hμ hγ_pos hb_gt hx.1,
        deriv2_cheapHighGammaSol hδ hσ hμ hγ_pos hb_gt hx.1]
      have hrat := cheapHigh_ratio_below_xHat (γ := γ) hδ hσ hμ hγ_pos hb_gt.le hx
      have hden : 1 + δ * etaBar σ μ ≠ 0 := by linarith [mul_pos hδ (etaBar_pos hσ hμ)]
      have hval : -μ * cheapHighDeriv1 δ σ μ γ bγ x /
          (σ ^ 2 * cheapHighDeriv2 δ σ μ γ bγ x) = x / xHatCheap δ σ μ := by
        calc
          -μ * cheapHighDeriv1 δ σ μ γ bγ x / (σ ^ 2 * cheapHighDeriv2 δ σ μ γ bγ x)
            = (-μ / σ ^ 2) * (-(1 + δ * etaBar σ μ) * x) := by
                linear_combination (-μ / σ ^ 2) * hrat
          _ = x / xHatCheap δ σ μ := by rw [xHatCheap_def]; field_simp [hσ.ne', hμ.ne', hden]
      exact hval ▸ (div_lt_one hxHat_pos).mpr hx.2
    · have hneg : -μ / σ ^ 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ.le) (sq_nonneg σ)
      have hle := mul_le_mul_of_nonpos_left (hratio hxHat_pos (hxHat_pos.trans_le hx) hx) hneg
      linarith [show (-μ / σ ^ 2) * (deriv v (xHatCheap δ σ μ) /
          deriv (deriv v) (xHatCheap δ σ μ)) = 1 by rw [← hat_xHat]; ring,
        show (-μ / σ ^ 2) * (deriv v x / deriv (deriv v) x) =
          -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x) by ring]
  have hdv_bγ : deriv v bγ = 1 := by
    have hmatch := (cheapHigh_match_b hδ hσ hμ hγ_pos hb_gt).2.1
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at hmatch
    rw [deriv_cheapHighGammaSol hδ hσ hμ hγ_pos hb_gt hbγ_pos, cheapHighDeriv1,
      ite_eq_right (not_lt_of_gt hb_gt), ite_eq_right (lt_irrefl bγ)]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
    rw [← hmatch, hdv_bγ_val]
  have hanti : StrictAntiOn (deriv v) (Set.Ioi 0) :=
    strictAntiOn_of_deriv_neg (convex_Ioi 0)
      ((hc2.deriv_of_isOpen (m := 1) isOpen_Ioi (by norm_num)).continuousOn) fun x hx ↦ by
      rw [interior_Ioi] at hx; exact hconc x hx
  have hbγ_eq : dividendBarrierThreshold v = bγ :=
    dividendBarrierThreshold_eq_of hbγ_pos (fun x hx ↦ hdv_bγ ▸ (hanti hx.1 hbγ_pos hx.2).le)
      hdv_bγ (fun x hx ↦ hdv_bγ ▸ hanti hbγ_pos (hbγ_pos.trans hx) hx)
  have hxγ_ne : {x : ℝ | 0 < x ∧ 1 ≤ -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x)}.Nonempty :=
    ⟨xHatCheap δ σ μ, hxHat_pos, hat_xHat.ge⟩
  have hbγ_ne : {x : ℝ | 0 < x ∧ deriv v x < 1}.Nonempty :=
    ⟨bγ + 1, by linarith, by linarith [hanti hbγ_pos (show 0 < bγ + 1 by linarith) (lt_add_one bγ)]⟩
  have hhjb : isHjbSolution δ σ μ μ γ v := by
    rw [p1 hσ hμ le_rfl hγ_pos hc2 hcont hmono.monotoneOn hconc hratio hxγ_ne hbγ_ne,
      hxγ_eq, hbγ_eq]
    exact hnlpds
  exact ⟨hb_gt, hhjb, hnlpds, hc2, hcont, hmono, hconc, hratio, hlim0, hxγ_eq, hbγ_eq⟩

end Papers.arxiv_2312_17131
