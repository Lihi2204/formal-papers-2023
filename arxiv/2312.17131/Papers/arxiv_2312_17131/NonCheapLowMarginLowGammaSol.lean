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

public import Papers.arxiv_2312_17131.ProblemSetup
public import Papers.arxiv_2312_17131.NonCheapHighMargin
public import Papers.arxiv_2312_17131.NonCheapLowMarginHighGamma
public import Papers.arxiv_2312_17131.NonCheapLowMarginThresholds
public import Papers.arxiv_2312_17131.NonCheapLowMarginRoots
public import Papers.arxiv_2312_17131.PiecewiseSmoothFit
public import Papers.arxiv_2312_17131.ReinsuranceGamma

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Low-Margin Non-Cheap Reinsurance Solutions in the Low-`\gamma` Regime

This module defines the low-`\gamma` explicit piecewise candidate value functions `v_{\gamma, b}`
and `v_{\gamma, 0}` (`\eqref{c8}`, `\eqref{c8.1}`), the coordinate maps `\eqxt`, `\eqxt^{-1}`,
and `\eqxo`, and proves Proposition 3.9 (`pr3`) and its concavity/retention remark (`rem_equ11_2`)
for Subsection 3.1.2 (`\eta < \mu < 2\eta`, `\gamma \in (0, \gamma_1)`) of Kelbert, Moreno-Franco,
and Pogorelov, *Optimal Risk Policies and Periodic Dividend Strategies for an Insurance Company*
(`arXiv:2312.17131v1`), under standard Lean axioms.

## Main declarations

* `c32Coeff`, `lowMarginEqxtParam`, `lowMarginEqxt`, `lowMarginEqxtParamInv`,
  `lowMarginEqxtInv`, `lowMarginEqxo2`, `lowMarginEqxo2Inv`, `lowMarginXB`:
  right-branch coefficient `c_{3,2}(\alpha_\gamma)`, coordinate transformations `\eqxt`, `\eqxo`,
  their inverses, and retention threshold `x_b = \bar{f}_{M_2}(\alpha_\gamma) + b`.
* `lowMarginMidBranch`, `lowMarginLowGammaSol`, `lowMarginZeroBarrierXB`,
  `lowMarginZeroBarrierSol`, `lowMarginZeroBarrierSolPrinted`, `lowMarginBarrierLow`,
  `lowMarginRetentionLow`: shared middle ODE branch, positive-barrier and zero-barrier solutions
  (`\eqref{c8}`, `\eqref{c8.1}`), literal printed erratum variant, and optimal thresholds
  (`b_\gamma`, `x_\gamma`).
* `pr3`, `rem_equ11_2`: `C^2` regularity, strict monotonicity, strict concavity, NLPDS solution
  verification, `v'/v''` monotonicity, and feedback retention properties (Proposition 3.9 and
  Remark `\eqref{equ11.2}`).

## Source correspondence

* `OPR_one_barrier_claims_12_12_23.tex`: lines 640–789
  (`\eqref{c8}`, `\eqref{c10}`, `\eqref{equ11.2}`, `\eqref{b_3}`, `\eqref{c8.1}`, `\eqref{bar_x_1}`,
  Proposition `\ref{pr3}`) and Appendix `\ref{proof3}` (lines 1339–1490).

## Formalization notes

* Equation `\eqref{c8.1}` (line 760) literally prints `c_{3,3}(M_\gamma)` in place of
  `c_{3,3}(-M_\gamma)`. `lowMarginZeroBarrierSol` implements the repaired formula while
  `lowMarginZeroBarrierSolPrinted` preserves the literal printed expression for counterexample
  verification in `NonCheapLowMarginLowGammaProps`.
-/

public section

noncomputable section

open Filter Set Real
open scoped Topology ContDiff

namespace Papers.arxiv_2312_17131

/-! ### Part 1: Coefficients, Coordinate Maps, and Candidate Solutions -/

/-- Right-branch coefficient `c_{3,2}(\alpha_\gamma) = -\mu / (\sigma^2 \alpha_\gamma
\lambda_\gamma^2)` (`\eqref{c10}`). -/
def c32Coeff (δ σ μ η γ : ℝ) : ℝ :=
  -μ / (σ ^ 2 * alphaGamma δ σ μ η γ * (lambdaGamma δ σ η γ) ^ 2)
/-- Definitional unfolding lemma for `c32Coeff`. -/
theorem c32Coeff_def : c32Coeff = fun δ σ μ η γ ↦
    -μ / (σ ^ 2 * alphaGamma δ σ μ η γ * (lambdaGamma δ σ η γ) ^ 2) := by rfl
@[simp, grind =] theorem c32Coeff_apply (δ σ μ η γ : ℝ) : c32Coeff δ σ μ η γ =
    -μ / (σ ^ 2 * alphaGamma δ σ μ η γ * (lambdaGamma δ σ η γ) ^ 2) := by rfl

/-- Strict negativity of `c32Coeff` when `\sigma > 0`, `\mu > 0`, `\alpha_\gamma > 0`, and
`\lambda_\gamma \ne 0`. -/
theorem c32Coeff_neg {δ σ μ η γ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ)
    (hα : 0 < alphaGamma δ σ μ η γ) (hlam : lambdaGamma δ σ η γ ≠ 0) :
    c32Coeff δ σ μ η γ < 0 := by
  have hden : 0 < σ ^ 2 * alphaGamma δ σ μ η γ * (lambdaGamma δ σ η γ) ^ 2 :=
    mul_pos (mul_pos (sq_pos_of_pos hσ) hα) (sq_pos_of_ne_zero hlam)
  rw [c32Coeff_apply]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hμ) hden

/-- Parameterized coordinate map `\eqxt(z) = \bar{f}_\beta(e^z) + b` (`\eqref{e5.5}`). -/
def lowMarginEqxtParam (δ σ μ η γ β b z : ℝ) : ℝ :=
  fBarFunc δ σ μ η γ β (Real.exp z) + b
/-- Definitional unfolding lemma for `lowMarginEqxtParam`. -/
theorem lowMarginEqxtParam_def : lowMarginEqxtParam = fun δ σ μ η γ β b z ↦
    fBarFunc δ σ μ η γ β (Real.exp z) + b := by rfl
@[simp, grind =] theorem lowMarginEqxtParam_apply (δ σ μ η γ β b z : ℝ) :
    lowMarginEqxtParam δ σ μ η γ β b z = fBarFunc δ σ μ η γ β (Real.exp z) + b := by rfl

/-- Middle-branch coordinate map `\eqxt(z)` specialized to `\beta = M_2(b)` (`\eqref{e5.5}`). -/
def lowMarginEqxt (δ σ μ η γ b z : ℝ) : ℝ :=
  lowMarginEqxtParam δ σ μ η γ (lowMarginM2 δ σ μ η γ b) b z
/-- Definitional unfolding lemma for `lowMarginEqxt`. -/
theorem lowMarginEqxt_def : lowMarginEqxt = fun δ σ μ η γ b z ↦
    lowMarginEqxtParam δ σ μ η γ (lowMarginM2 δ σ μ η γ b) b z := by rfl
@[simp, grind =] theorem lowMarginEqxt_apply (δ σ μ η γ b z : ℝ) :
    lowMarginEqxt δ σ μ η γ b z =
      lowMarginEqxtParam δ σ μ η γ (lowMarginM2 δ σ μ η γ b) b z := by rfl

/-- Inverse parameterized coordinate map `\eqxt^{-1}(x) = \ln \bar{f}_\beta^{-1}(x - b)`
(`L1377`). -/
def lowMarginEqxtParamInv (δ σ μ η γ β b x : ℝ) : ℝ :=
  Real.log (fBarInv δ σ μ η γ β (x - b))
/-- Definitional unfolding lemma for `lowMarginEqxtParamInv`. -/
theorem lowMarginEqxtParamInv_def : lowMarginEqxtParamInv = fun δ σ μ η γ β b x ↦
    Real.log (fBarInv δ σ μ η γ β (x - b)) := by rfl
@[simp, grind =] theorem lowMarginEqxtParamInv_apply (δ σ μ η γ β b x : ℝ) :
    lowMarginEqxtParamInv δ σ μ η γ β b x = Real.log (fBarInv δ σ μ η γ β (x - b)) := by rfl

/-- Inverse middle-branch coordinate map `\eqxt^{-1}(x)` specialized to `\beta = M_2(b)`. -/
def lowMarginEqxtInv (δ σ μ η γ b x : ℝ) : ℝ :=
  lowMarginEqxtParamInv δ σ μ η γ (lowMarginM2 δ σ μ η γ b) b x
/-- Definitional unfolding lemma for `lowMarginEqxtInv`. -/
theorem lowMarginEqxtInv_def : lowMarginEqxtInv = fun δ σ μ η γ b x ↦
    lowMarginEqxtParamInv δ σ μ η γ (lowMarginM2 δ σ μ η γ b) b x := by rfl
@[simp, grind =] theorem lowMarginEqxtInv_apply (δ σ μ η γ b x : ℝ) :
    lowMarginEqxtInv δ σ μ η γ b x =
      lowMarginEqxtParamInv δ σ μ η γ (lowMarginM2 δ σ μ η γ b) b x := by rfl

/-- Left-branch coordinate map `\eqxo(z)` with shift `M_\gamma(M_2(b))` (`L677`). -/
def lowMarginEqxo2 (δ σ μ η γ b z : ℝ) : ℝ :=
  eqxoParam δ σ μ η (lowMarginMCoeff δ σ μ η γ (lowMarginM2 δ σ μ η γ b)) z
/-- Definitional unfolding lemma for `lowMarginEqxo2`. -/
theorem lowMarginEqxo2_def : lowMarginEqxo2 = fun δ σ μ η γ b z ↦
    eqxoParam δ σ μ η (lowMarginMCoeff δ σ μ η γ (lowMarginM2 δ σ μ η γ b)) z := by rfl
@[simp, grind =] theorem lowMarginEqxo2_apply (δ σ μ η γ b z : ℝ) :
    lowMarginEqxo2 δ σ μ η γ b z =
      eqxoParam δ σ μ η (lowMarginMCoeff δ σ μ η γ (lowMarginM2 δ σ μ η γ b)) z := by rfl

/-- Inverse left-branch coordinate map `\eqxo^{-1}(x)` with shift `M_\gamma(M_2(b))` (`L677`). -/
def lowMarginEqxo2Inv (δ σ μ η γ b x : ℝ) : ℝ :=
  eqxoParamInv δ σ μ η (lowMarginMCoeff δ σ μ η γ (lowMarginM2 δ σ μ η γ b)) x
/-- Definitional unfolding lemma for `lowMarginEqxo2Inv`. -/
theorem lowMarginEqxo2Inv_def : lowMarginEqxo2Inv = fun δ σ μ η γ b x ↦
    eqxoParamInv δ σ μ η (lowMarginMCoeff δ σ μ η γ (lowMarginM2 δ σ μ η γ b)) x := by rfl
@[simp, grind =] theorem lowMarginEqxo2Inv_apply (δ σ μ η γ b x : ℝ) :
    lowMarginEqxo2Inv δ σ μ η γ b x =
      eqxoParamInv δ σ μ η (lowMarginMCoeff δ σ μ η γ (lowMarginM2 δ σ μ η γ b)) x := by rfl

/-- Full-retention threshold `x_b = \bar{f}_{M_2}(\alpha_\gamma) + b` (`\eqref{c10}`). -/
def lowMarginXB (δ σ μ η γ b : ℝ) : ℝ :=
  fBarFunc δ σ μ η γ (lowMarginM2 δ σ μ η γ b) (alphaGamma δ σ μ η γ) + b
/-- Definitional unfolding lemma for `lowMarginXB`. -/
theorem lowMarginXB_def : lowMarginXB = fun δ σ μ η γ b ↦
    fBarFunc δ σ μ η γ (lowMarginM2 δ σ μ η γ b) (alphaGamma δ σ μ η γ) + b := by rfl
@[simp, grind =] theorem lowMarginXB_apply (δ σ μ η γ b : ℝ) : lowMarginXB δ σ μ η γ b =
    fBarFunc δ σ μ η γ (lowMarginM2 δ σ μ η γ b) (alphaGamma δ σ μ η γ) + b := by rfl

/-- Unified middle ODE branch (`\eqref{c8}` and `\eqref{c8.1}`), parameterized by `\beta`,
barrier value `v(b)`, and barrier `b`. -/
def lowMarginMidBranch (δ σ μ η γ β vAtB b x : ℝ) : ℝ :=
  let y := fBarInv δ σ μ η γ β (x - b)
  (1 / (y * (δ + γ))) * (reinsuranceGammaPdf δ σ μ γ y * y / etaBar σ μ *
      (c31Coeff δ σ μ η γ β - etaBar σ μ * (μ - η) * lowMarginHFunc δ σ μ γ β y) - (μ - η)) +
    (γ / (δ + γ)) * (vAtB + x - b)
/-- Definitional unfolding lemma for `lowMarginMidBranch`. -/
theorem lowMarginMidBranch_def : lowMarginMidBranch = fun δ σ μ η γ β vAtB b x ↦
    let y := fBarInv δ σ μ η γ β (x - b)
    (1 / (y * (δ + γ))) * (reinsuranceGammaPdf δ σ μ γ y * y / etaBar σ μ *
        (c31Coeff δ σ μ η γ β - etaBar σ μ * (μ - η) * lowMarginHFunc δ σ μ γ β y) - (μ - η)) +
      (γ / (δ + γ)) * (vAtB + x - b) := by rfl
@[simp, grind =] theorem lowMarginMidBranch_apply (δ σ μ η γ β vAtB b x : ℝ) :
    lowMarginMidBranch δ σ μ η γ β vAtB b x =
      (1 / (fBarInv δ σ μ η γ β (x - b) * (δ + γ))) *
          (reinsuranceGammaPdf δ σ μ γ (fBarInv δ σ μ η γ β (x - b)) *
              fBarInv δ σ μ η γ β (x - b) / etaBar σ μ *
            (c31Coeff δ σ μ η γ β - etaBar σ μ * (μ - η) *
              lowMarginHFunc δ σ μ γ β (fBarInv δ σ μ η γ β (x - b))) - (μ - η)) +
        (γ / (δ + γ)) * (vAtB + x - b) := by rfl

/-- Three-branch fixed-barrier NLPDS solution `v_{\gamma, b}` in `\eqref{c8}`
(`0 < b \le b_\gamma`). -/
def lowMarginLowGammaSol (δ σ μ η γ b x : ℝ) : ℝ :=
  let M₂ := lowMarginM2 δ σ μ η γ b
  let Mγ := lowMarginMCoeff δ σ μ η γ M₂
  let vAtB := lowMarginLeftBranch δ σ μ η Mγ b
  if x ≤ 0 then 0 else if x < b then lowMarginLeftBranch δ σ μ η Mγ x
  else if x < lowMarginXB δ σ μ η γ b then lowMarginMidBranch δ σ μ η γ M₂ vAtB b x
  else c32Coeff δ σ μ η γ * Real.exp (lambdaGamma δ σ η γ * (x - lowMarginXB δ σ μ η γ b)) +
    (γ / (γ + δ)) * (x - b + vAtB + η / (δ + γ))
/-- Definitional unfolding lemma for `lowMarginLowGammaSol`. -/
theorem lowMarginLowGammaSol_def : lowMarginLowGammaSol = fun δ σ μ η γ b x ↦
    let M₂ := lowMarginM2 δ σ μ η γ b; let Mγ := lowMarginMCoeff δ σ μ η γ M₂
    let vAtB := lowMarginLeftBranch δ σ μ η Mγ b
    if x ≤ 0 then 0 else if x < b then lowMarginLeftBranch δ σ μ η Mγ x
    else if x < lowMarginXB δ σ μ η γ b then lowMarginMidBranch δ σ μ η γ M₂ vAtB b x
    else c32Coeff δ σ μ η γ * Real.exp (lambdaGamma δ σ η γ * (x - lowMarginXB δ σ μ η γ b)) +
      (γ / (γ + δ)) * (x - b + vAtB + η / (δ + γ)) := by rfl
@[simp, grind =] theorem lowMarginLowGammaSol_apply (δ σ μ η γ b x : ℝ) :
    lowMarginLowGammaSol δ σ μ η γ b x =
      let M₂ := lowMarginM2 δ σ μ η γ b; let Mγ := lowMarginMCoeff δ σ μ η γ M₂
      let vAtB := lowMarginLeftBranch δ σ μ η Mγ b
      if x ≤ 0 then 0 else if x < b then lowMarginLeftBranch δ σ μ η Mγ x
      else if x < lowMarginXB δ σ μ η γ b then lowMarginMidBranch δ σ μ η γ M₂ vAtB b x
      else c32Coeff δ σ μ η γ * Real.exp (lambdaGamma δ σ η γ * (x - lowMarginXB δ σ μ η γ b)) +
        (γ / (γ + δ)) * (x - b + vAtB + η / (δ + γ)) := by rfl

/-- Zero-barrier full-retention threshold `x_0 = \bar{f}_{-M_\gamma}(\alpha_\gamma)`
(`L746`, `\eqref{bar_x_2}`). -/
def lowMarginZeroBarrierXB (δ σ μ η γ : ℝ) : ℝ :=
  fBarFunc δ σ μ η γ (-lowMarginZeroBarrierM δ σ μ η γ) (alphaGamma δ σ μ η γ)
/-- Definitional unfolding lemma for `lowMarginZeroBarrierXB`. -/
theorem lowMarginZeroBarrierXB_def : lowMarginZeroBarrierXB = fun δ σ μ η γ ↦
    fBarFunc δ σ μ η γ (-lowMarginZeroBarrierM δ σ μ η γ) (alphaGamma δ σ μ η γ) := by rfl
@[simp, grind =] theorem lowMarginZeroBarrierXB_apply (δ σ μ η γ : ℝ) :
    lowMarginZeroBarrierXB δ σ μ η γ =
      fBarFunc δ σ μ η γ (-lowMarginZeroBarrierM δ σ μ η γ) (alphaGamma δ σ μ η γ) := by rfl

/-- Repaired zero-barrier solution `v_{\gamma, 0}` (`\eqref{c8.1}` with `-M_\gamma` and
`c_{3,3}(-M_\gamma) = c_{3,1}(-M_\gamma)`). -/
def lowMarginZeroBarrierSol (δ σ μ η γ x : ℝ) : ℝ :=
  let Mγ := lowMarginZeroBarrierM δ σ μ η γ; let x₀ := lowMarginZeroBarrierXB δ σ μ η γ
  if x ≤ 0 then 0 else if x < x₀ then lowMarginMidBranch δ σ μ η γ (-Mγ) 0 0 x
  else c32Coeff δ σ μ η γ * Real.exp (lambdaGamma δ σ η γ * (x - x₀)) +
    (γ / (γ + δ)) * (x + η / (δ + γ))
/-- Definitional unfolding lemma for `lowMarginZeroBarrierSol`. -/
theorem lowMarginZeroBarrierSol_def : lowMarginZeroBarrierSol = fun δ σ μ η γ x ↦
    let Mγ := lowMarginZeroBarrierM δ σ μ η γ; let x₀ := lowMarginZeroBarrierXB δ σ μ η γ
    if x ≤ 0 then 0 else if x < x₀ then lowMarginMidBranch δ σ μ η γ (-Mγ) 0 0 x
    else c32Coeff δ σ μ η γ * Real.exp (lambdaGamma δ σ η γ * (x - x₀)) +
      (γ / (γ + δ)) * (x + η / (δ + γ)) := by rfl
@[simp, grind =] theorem lowMarginZeroBarrierSol_apply (δ σ μ η γ x : ℝ) :
    lowMarginZeroBarrierSol δ σ μ η γ x =
      let Mγ := lowMarginZeroBarrierM δ σ μ η γ; let x₀ := lowMarginZeroBarrierXB δ σ μ η γ
      if x ≤ 0 then 0 else if x < x₀ then lowMarginMidBranch δ σ μ η γ (-Mγ) 0 0 x
      else c32Coeff δ σ μ η γ * Real.exp (lambdaGamma δ σ η γ * (x - x₀)) +
        (γ / (γ + δ)) * (x + η / (δ + γ)) := by rfl

/-- Literally printed zero-barrier formula (`\eqref{c8.1}`, line 760) using `c_{3,3}(M_\gamma)`
instead of `c_{3,3}(-M_\gamma)`, used to formalize the source erratum. -/
def lowMarginZeroBarrierSolPrinted (δ σ μ η γ x : ℝ) : ℝ :=
  let Mγ := lowMarginZeroBarrierM δ σ μ η γ; let x₀ := lowMarginZeroBarrierXB δ σ μ η γ
  if x ≤ 0 then 0 else if x < x₀ then
    let y := fBarInv δ σ μ η γ (-Mγ) x
    (1 / (y * (δ + γ))) * (reinsuranceGammaPdf δ σ μ γ y * y / etaBar σ μ *
        (c33Coeff δ σ μ η γ Mγ - etaBar σ μ * (μ - η) * lowMarginHFunc δ σ μ γ (-Mγ) y) -
        (μ - η)) + (γ / (δ + γ)) * x
  else c32Coeff δ σ μ η γ * Real.exp (lambdaGamma δ σ η γ * (x - x₀)) +
    (γ / (γ + δ)) * (x + η / (δ + γ))
/-- Definitional unfolding lemma for `lowMarginZeroBarrierSolPrinted`. -/
theorem lowMarginZeroBarrierSolPrinted_def : lowMarginZeroBarrierSolPrinted = fun δ σ μ η γ x ↦
    let Mγ := lowMarginZeroBarrierM δ σ μ η γ; let x₀ := lowMarginZeroBarrierXB δ σ μ η γ
    if x ≤ 0 then 0 else if x < x₀ then
      let y := fBarInv δ σ μ η γ (-Mγ) x
      (1 / (y * (δ + γ))) * (reinsuranceGammaPdf δ σ μ γ y * y / etaBar σ μ *
          (c33Coeff δ σ μ η γ Mγ - etaBar σ μ * (μ - η) * lowMarginHFunc δ σ μ γ (-Mγ) y) -
          (μ - η)) + (γ / (δ + γ)) * x
    else c32Coeff δ σ μ η γ * Real.exp (lambdaGamma δ σ η γ * (x - x₀)) +
      (γ / (γ + δ)) * (x + η / (δ + γ)) := by rfl
@[simp, grind =] theorem lowMarginZeroBarrierSolPrinted_apply (δ σ μ η γ x : ℝ) :
    lowMarginZeroBarrierSolPrinted δ σ μ η γ x =
      let Mγ := lowMarginZeroBarrierM δ σ μ η γ; let x₀ := lowMarginZeroBarrierXB δ σ μ η γ
      if x ≤ 0 then 0 else if x < x₀ then
        let y := fBarInv δ σ μ η γ (-Mγ) x
        (1 / (y * (δ + γ))) * (reinsuranceGammaPdf δ σ μ γ y * y / etaBar σ μ *
            (c33Coeff δ σ μ η γ Mγ - etaBar σ μ * (μ - η) * lowMarginHFunc δ σ μ γ (-Mγ) y) -
            (μ - η)) + (γ / (δ + γ)) * x
      else c32Coeff δ σ μ η γ * Real.exp (lambdaGamma δ σ η γ * (x - x₀)) +
        (γ / (γ + δ)) * (x + η / (δ + γ)) := by rfl

/-- Optimal periodic dividend barrier `b_\gamma` (`\eqref{b_3}`) for
`\gamma \in (\gamma_2, \gamma_1)`. -/
def lowMarginBarrierLow (δ σ μ η γ : ℝ) : ℝ := lowMarginBMax δ σ μ η γ
/-- Definitional unfolding lemma for `lowMarginBarrierLow`. -/
theorem lowMarginBarrierLow_def :
    lowMarginBarrierLow = fun δ σ μ η γ ↦ lowMarginBMax δ σ μ η γ := by rfl
@[simp, grind =] theorem lowMarginBarrierLow_apply (δ σ μ η γ : ℝ) :
    lowMarginBarrierLow δ σ μ η γ = lowMarginBMax δ σ μ η γ := by rfl

/-- Optimal full risk-retention threshold `x_\gamma = \bar{f}_0(\alpha_\gamma) + b_\gamma`
(`\eqref{bar_x_1}`) for `\gamma \in (\gamma_2, \gamma_1)`. -/
def lowMarginRetentionLow (δ σ μ η γ : ℝ) : ℝ :=
  fBarFunc δ σ μ η γ 0 (alphaGamma δ σ μ η γ) + lowMarginBarrierLow δ σ μ η γ
/-- Definitional unfolding lemma for `lowMarginRetentionLow`. -/
theorem lowMarginRetentionLow_def : lowMarginRetentionLow = fun δ σ μ η γ ↦
    fBarFunc δ σ μ η γ 0 (alphaGamma δ σ μ η γ) + lowMarginBarrierLow δ σ μ η γ := by rfl
@[simp, grind =] theorem lowMarginRetentionLow_apply (δ σ μ η γ : ℝ) :
    lowMarginRetentionLow δ σ μ η γ =
      fBarFunc δ σ μ η γ 0 (alphaGamma δ σ μ η γ) + lowMarginBarrierLow δ σ μ η γ := by rfl

/-! ### Part 2: Coordinate Calculus and Shared Middle/Right Branch Machinery -/

/-- First derivative of `\eqxt` (`lowMarginEqxtParam`). -/
theorem hasDerivAt_lowMarginEqxtParam {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ : 0 < γ) (β b z : ℝ) :
    HasDerivAt (lowMarginEqxtParam δ σ μ η γ β b)
      (Real.exp z * deriv (fBarFunc δ σ μ η γ β) (Real.exp z)) z := by
  have hexp_pos : 0 < Real.exp z := Real.exp_pos z
  have hf := hasDerivAt_fBarFunc (η := η) hδ hσ hμ hγ β hexp_pos
  have hcomp := (hf.comp z (Real.hasDerivAt_exp z)).add_const b
  change HasDerivAt (lowMarginEqxtParam δ σ μ η γ β b) _ z at hcomp
  refine hcomp.congr_deriv ?_
  rw [deriv_fBarFunc (η := η) hδ hσ hμ hγ β hexp_pos]; ring

/-- Explicit derivative formula for `lowMarginEqxtParam`. -/
theorem deriv_lowMarginEqxtParam {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ : 0 < γ) (β b z : ℝ) :
    deriv (lowMarginEqxtParam δ σ μ η γ β b) z =
      Real.exp z * deriv (fBarFunc δ σ μ η γ β) (Real.exp z) :=
  (hasDerivAt_lowMarginEqxtParam hδ hσ hμ hγ β b z).deriv

/-- Strict positivity of `deriv (lowMarginEqxtParam ...)` on `[-\beta, \ln \alpha_\gamma]`. -/
theorem deriv_lowMarginEqxtParam_pos {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ) {β : ℝ} (b : ℝ) {z : ℝ}
    (hz : z ∈ Set.Icc (-β) (Real.log (alphaGamma δ σ μ η γ))) :
    0 < deriv (lowMarginEqxtParam δ σ μ η γ β b) z := by
  have hα := alphaGamma_pos hδ hσ hη hμ2η hγ
  rw [deriv_lowMarginEqxtParam hδ hσ (hη.trans hημ) hγ β b z]
  exact mul_pos (Real.exp_pos z) (deriv_fBarFunc_pos hδ hσ hη hημ hμ2η hγ β
    ⟨Real.exp_le_exp.mpr hz.1, (Real.exp_le_exp.mpr hz.2).trans_eq (Real.exp_log hα)⟩)

/-- Boundary evaluation `\eqxt(-\beta) = b`. -/
theorem lowMarginEqxtParam_neg_beta (δ σ μ η γ β b : ℝ) :
    lowMarginEqxtParam δ σ μ η γ β b (-β) = b := by
  rw [lowMarginEqxtParam_apply, fBarFunc_self, zero_add]

/-- Boundary evaluation `\eqxt(\ln \alpha_\gamma) = \bar{f}_\beta(\alpha_\gamma) + b`. -/
theorem lowMarginEqxtParam_log_alphaGamma {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hμ2η : μ < 2 * η) (hγ : 0 < γ) (β b : ℝ) :
    lowMarginEqxtParam δ σ μ η γ β b (Real.log (alphaGamma δ σ μ η γ)) =
      fBarFunc δ σ μ η γ β (alphaGamma δ σ μ η γ) + b := by
  rw [lowMarginEqxtParam_apply, Real.exp_log (alphaGamma_pos hδ hσ hη hμ2η hγ)]

/-- Exponential identity `e^{\eqxt^{-1}(x)} = \bar{f}_\beta^{-1}(x - b)` on
`[b, \bar{f}_\beta(\alpha_\gamma) + b]`. -/
theorem exp_lowMarginEqxtParamInv {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hγ : 0 < γ) {β b x : ℝ} (hβ : Real.exp (-β) < alphaGamma δ σ μ η γ)
    (hx : x ∈ Set.Icc b (fBarFunc δ σ μ η γ β (alphaGamma δ σ μ η γ) + b)) :
    Real.exp (lowMarginEqxtParamInv δ σ μ η γ β b x) = fBarInv δ σ μ η γ β (x - b) := by
  have hx' : x - b ∈ Set.Icc 0 (fBarFunc δ σ μ η γ β (alphaGamma δ σ μ η γ)) :=
    ⟨sub_nonneg.mpr hx.1, by linarith [hx.2]⟩
  rw [lowMarginEqxtParamInv_apply,
    Real.exp_log ((Real.exp_pos (-β)).trans_le (fBarInv_spec hδ hσ hη hημ hγ hβ hx').1.1)]

/-- Right-inverse identity `\eqxt(\eqxt^{-1}(x)) = x` on
`[b, \bar{f}_\beta(\alpha_\gamma) + b]`. -/
theorem lowMarginEqxtParam_lowMarginEqxtParamInv {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hημ : η < μ) (hγ : 0 < γ) {β b x : ℝ}
    (hβ : Real.exp (-β) < alphaGamma δ σ μ η γ)
    (hx : x ∈ Set.Icc b (fBarFunc δ σ μ η γ β (alphaGamma δ σ μ η γ) + b)) :
    lowMarginEqxtParam δ σ μ η γ β b (lowMarginEqxtParamInv δ σ μ η γ β b x) = x := by
  have hx' : x - b ∈ Set.Icc 0 (fBarFunc δ σ μ η γ β (alphaGamma δ σ μ η γ)) :=
    ⟨sub_nonneg.mpr hx.1, by linarith [hx.2]⟩
  rw [lowMarginEqxtParam_apply, exp_lowMarginEqxtParamInv hδ hσ hη hημ hγ hβ hx,
    (fBarInv_spec hδ hσ hη hημ hγ hβ hx').2, sub_add_cancel]

/-- Left-inverse identity `\eqxt^{-1}(\eqxt(z)) = z` on `[-\beta, \ln \alpha_\gamma]`. -/
theorem lowMarginEqxtParamInv_lowMarginEqxtParam {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ) {β b z : ℝ}
    (hβ : Real.exp (-β) < alphaGamma δ σ μ η γ)
    (hz : z ∈ Set.Icc (-β) (Real.log (alphaGamma δ σ μ η γ))) :
    lowMarginEqxtParamInv δ σ μ η γ β b (lowMarginEqxtParam δ σ μ η γ β b z) = z := by
  have hα := alphaGamma_pos hδ hσ hη hμ2η hγ
  have hez : Real.exp z ∈ Set.Icc (Real.exp (-β)) (alphaGamma δ σ μ η γ) :=
    ⟨Real.exp_le_exp.mpr hz.1, (Real.exp_le_exp.mpr hz.2).trans_eq (Real.exp_log hα)⟩
  rw [lowMarginEqxtParamInv_apply, lowMarginEqxtParam_apply, add_sub_cancel_right,
    fBarInv_fBarFunc hδ hσ hη hημ hμ2η hγ hβ hez, Real.log_exp]

private lemma hasDerivWithinAt_fBarInv_zero {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ) {β : ℝ}
    (hβ : Real.exp (-β) < alphaGamma δ σ μ η γ) :
    HasDerivWithinAt (fBarInv δ σ μ η γ β)
      (1 / deriv (fBarFunc δ σ μ η γ β) (Real.exp (-β))) (Set.Ici 0) 0 := by
  have hμ := hη.trans hημ
  set f := fBarFunc δ σ μ η γ β; set g := fBarInv δ σ μ η γ β
  set X := f (alphaGamma δ σ μ η γ)
  have hX_pos : 0 < X := (strictMonoOn_fBarFunc hδ hσ hη hημ hμ2η hγ β hβ).2
  have hg0 : g 0 = Real.exp (-β) := fBarInv_zero hδ hσ hη hημ hμ2η hγ hβ
  have hf_d := hasDerivAt_fBarFunc (η := η) hδ hσ hμ hγ β (Real.exp_pos (-β))
  have hf'_pos : 0 < deriv f (Real.exp (-β)) :=
    deriv_fBarFunc_pos hδ hσ hη hημ hμ2η hγ β ⟨le_rfl, hβ.le⟩
  have hg_cont : ContinuousWithinAt g (Set.Icc 0 X) 0 :=
    continuousOn_fBarInv hδ hσ hη hημ hμ2η hγ hβ 0 ⟨le_rfl, hX_pos.le⟩
  have hg_tend_gt : Tendsto g (𝓝[>] 0) (𝓝[≠] (Real.exp (-β))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc 0 X] 0 :=
        nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hX_pos)
          Set.Ioo_subset_Icc_self)
      simpa [hg0] using hg_cont.tendsto.mono_left hle
    · filter_upwards [Ioo_mem_nhdsGT hX_pos] with t ht
      have hlt : g 0 < g t :=
        strictMonoOn_fBarInv hδ hσ hη hημ hμ2η hγ hβ ⟨le_rfl, hX_pos.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
      rw [hg0] at hlt; exact hlt.ne'
  have hslope_f : Tendsto (fun t ↦ (slope f (Real.exp (-β)) (g t))⁻¹)
      (𝓝[>] 0) (𝓝 (1 / deriv f (Real.exp (-β)))) := by
    rw [one_div, hf_d.deriv]
    exact (hf_d.tendsto_slope.comp hg_tend_gt).inv₀ (hf_d.deriv ▸ hf'_pos.ne')
  rw [hasDerivWithinAt_iff_tendsto_slope,
    show Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 by ext t; simp [lt_iff_le_and_ne, ne_comm]]
  refine hslope_f.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hX_pos] with t ht
  have ht_spec := fBarInv_spec hδ hσ hη hημ hγ hβ ⟨ht.1.le, ht.2.le⟩
  dsimp only [g, f]; simp only [slope_def_field]
  rw [fBarInv_zero hδ hσ hη hημ hμ2η hγ hβ, ht_spec.2, fBarFunc_self, sub_zero, inv_div]

private lemma hasDerivWithinAt_fBarInv_top {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ) {β : ℝ}
    (hβ : Real.exp (-β) < alphaGamma δ σ μ η γ) :
    let X := fBarFunc δ σ μ η γ β (alphaGamma δ σ μ η γ)
    HasDerivWithinAt (fBarInv δ σ μ η γ β)
      (1 / deriv (fBarFunc δ σ μ η γ β) (alphaGamma δ σ μ η γ)) (Set.Iic X) X := by
  have hμ := hη.trans hημ
  set α := alphaGamma δ σ μ η γ; set f := fBarFunc δ σ μ η γ β
  set g := fBarInv δ σ μ η γ β; set X := f α
  have hα_pos : 0 < α := alphaGamma_pos hδ hσ hη hμ2η hγ
  have hX_pos : 0 < X := (strictMonoOn_fBarFunc hδ hσ hη hημ hμ2η hγ β hβ).2
  have hgX : g X = α := fBarInv_top hδ hσ hη hημ hμ2η hγ hβ
  have hf_d := hasDerivAt_fBarFunc (η := η) hδ hσ hμ hγ β hα_pos
  have hf'_pos : 0 < deriv f α := deriv_fBarFunc_pos hδ hσ hη hημ hμ2η hγ β ⟨hβ.le, le_rfl⟩
  have hg_cont : ContinuousWithinAt g (Set.Icc 0 X) X :=
    continuousOn_fBarInv hδ hσ hη hημ hμ2η hγ hβ X ⟨hX_pos.le, le_rfl⟩
  have hg_tend_lt : Tendsto g (𝓝[<] X) (𝓝[≠] α) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hle : 𝓝[<] X ≤ 𝓝[Set.Icc 0 X] X :=
        nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT hX_pos)
          Set.Ioo_subset_Icc_self)
      simpa [hgX] using hg_cont.tendsto.mono_left hle
    · filter_upwards [Ioo_mem_nhdsLT hX_pos] with t ht
      have hlt : g t < g X :=
        strictMonoOn_fBarInv hδ hσ hη hημ hμ2η hγ hβ ⟨ht.1.le, ht.2.le⟩ ⟨hX_pos.le, le_rfl⟩ ht.2
      rw [hgX] at hlt; exact hlt.ne
  have hslope_f : Tendsto (fun t ↦ (slope f α (g t))⁻¹) (𝓝[<] X) (𝓝 (1 / deriv f α)) := by
    rw [one_div, hf_d.deriv]
    exact (hf_d.tendsto_slope.comp hg_tend_lt).inv₀ (hf_d.deriv ▸ hf'_pos.ne')
  rw [hasDerivWithinAt_iff_tendsto_slope,
    show Set.Iic X \ {X} = Set.Iio X by ext t; simp [lt_iff_le_and_ne]]
  refine hslope_f.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hX_pos] with t ht
  have ht_spec := fBarInv_spec hδ hσ hη hημ hγ hβ ⟨ht.1.le, ht.2.le⟩
  dsimp only [g, f]; simp only [slope_def_field]
  rw [fBarInv_top hδ hσ hη hημ hμ2η hγ hβ, ht_spec.2, inv_div]

private lemma lowMarginMidBranch_eq_deriv_form {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hημ : η < μ) (hγ : 0 < γ) {β vAtB b x : ℝ}
    (hβ : Real.exp (-β) < alphaGamma δ σ μ η γ)
    (hx : x ∈ Set.Icc b (fBarFunc δ σ μ η γ β (alphaGamma δ σ μ η γ) + b)) :
    let y := fBarInv δ σ μ η γ β (x - b)
    lowMarginMidBranch δ σ μ η γ β vAtB b x =
      (1 / (δ + γ)) * ((1 / etaBar σ μ) * deriv (fBarFunc δ σ μ η γ β) y - (μ - η) / y) +
        (γ / (δ + γ)) * (vAtB + x - b) := by
  have hμ := hη.trans hημ
  have hx' : x - b ∈ Set.Icc 0 (fBarFunc δ σ μ η γ β (alphaGamma δ σ μ η γ)) :=
    ⟨sub_nonneg.mpr hx.1, by linarith [hx.2]⟩
  have hy_pos : 0 < fBarInv δ σ μ η γ β (x - b) :=
    (Real.exp_pos (-β)).trans_le (fBarInv_spec hδ hσ hη hημ hγ hβ hx').1.1
  dsimp only; rw [lowMarginMidBranch_apply, deriv_fBarFunc (η := η) hδ hσ hμ hγ β hy_pos]
  field_simp [hy_pos.ne', (add_pos hδ hγ).ne', (etaBar_pos hσ hμ).ne']

private lemma hasDerivWithinAt_fBarInv_sub_Ici {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ) {β b : ℝ}
    (hβ : Real.exp (-β) < alphaGamma δ σ μ η γ) :
    HasDerivWithinAt (fun t ↦ fBarInv δ σ μ η γ β (t - b))
      (1 / deriv (fBarFunc δ σ μ η γ β) (Real.exp (-β))) (Set.Ici b) b := by
  have hsub : HasDerivWithinAt (fun t : ℝ ↦ t - b) 1 (Set.Ici b) b :=
    (hasDerivWithinAt_id b (Set.Ici b)).sub_const b
  have hmap : MapsTo (fun t : ℝ ↦ t - b) (Set.Ici b) (Set.Ici 0) :=
    fun t ht ↦ sub_nonneg.mpr ht
  have hf : HasDerivWithinAt (fBarInv δ σ μ η γ β)
      (1 / deriv (fBarFunc δ σ μ η γ β) (Real.exp (-β))) (Set.Ici 0) (b - b) := by
    rw [sub_self]; exact hasDerivWithinAt_fBarInv_zero hδ hσ hη hημ hμ2η hγ hβ
  have hc := (HasDerivWithinAt.comp (h := fun t : ℝ ↦ t - b) b hf hsub hmap).congr_deriv
    (mul_one _)
  exact hc.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl) rfl

private lemma hasDerivWithinAt_fBarInv_sub_Iic {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ) {β b : ℝ}
    (hβ : Real.exp (-β) < alphaGamma δ σ μ η γ) :
    let xb := fBarFunc δ σ μ η γ β (alphaGamma δ σ μ η γ) + b
    HasDerivWithinAt (fun t ↦ fBarInv δ σ μ η γ β (t - b))
      (1 / deriv (fBarFunc δ σ μ η γ β) (alphaGamma δ σ μ η γ)) (Set.Iic xb) xb := by
  set X := fBarFunc δ σ μ η γ β (alphaGamma δ σ μ η γ); set xb := X + b
  have hsub : HasDerivWithinAt (fun t : ℝ ↦ t - b) 1 (Set.Iic xb) xb :=
    (hasDerivWithinAt_id xb (Set.Iic xb)).sub_const b
  have hmap : MapsTo (fun t : ℝ ↦ t - b) (Set.Iic xb) (Set.Iic X) :=
    fun t ht ↦ sub_le_iff_le_add.mpr ht
  have hf : HasDerivWithinAt (fBarInv δ σ μ η γ β)
      (1 / deriv (fBarFunc δ σ μ η γ β) (alphaGamma δ σ μ η γ)) (Set.Iic X) (xb - b) := by
    rw [show xb - b = X from by dsimp only [xb]; ring]
    exact hasDerivWithinAt_fBarInv_top hδ hσ hη hημ hμ2η hγ hβ
  have hc := (HasDerivWithinAt.comp (h := fun t : ℝ ↦ t - b) xb hf hsub hmap).congr_deriv
    (mul_one _)
  exact hc.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl) rfl

private lemma hasDerivAt_fBarInv_sub {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ) {β b x : ℝ}
    (hβ : Real.exp (-β) < alphaGamma δ σ μ η γ)
    (hx : x ∈ Set.Ioo b (fBarFunc δ σ μ η γ β (alphaGamma δ σ μ η γ) + b)) :
    HasDerivAt (fun t ↦ fBarInv δ σ μ η γ β (t - b))
      (1 / deriv (fBarFunc δ σ μ η γ β) (fBarInv δ σ μ η γ β (x - b))) x := by
  have hμ := hη.trans hημ
  have hx' : x - b ∈ Set.Ioo 0 (fBarFunc δ σ μ η γ β (alphaGamma δ σ μ η γ)) :=
    ⟨sub_pos.mpr hx.1, by linarith [hx.2]⟩
  have hy_pos : 0 < fBarInv δ σ μ η γ β (x - b) :=
    (Real.exp_pos (-β)).trans (fBarInv_mem_Ioo hδ hσ hη hημ hγ hβ hx').1
  refine ((hasDerivAt_fBarInv hδ hσ hη hημ hμ2η hγ hβ hx').comp x
    ((hasDerivAt_id x).sub_const b)).congr_deriv ?_
  rw [deriv_fBarFunc (η := η) hδ hσ hμ hγ β hy_pos]; ring

private lemma hasDerivWithinAt_mid_core {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hημ : η < μ) (hγ : 0 < γ) {β vAtB b x y' : ℝ} {s : Set ℝ}
    (hy_pos : 0 < fBarInv δ σ μ η γ β (x - b))
    (hf'_pos : 0 < deriv (fBarFunc δ σ μ η γ β) (fBarInv δ σ μ η γ β (x - b)))
    (hy_deriv : HasDerivWithinAt (fun t ↦ fBarInv δ σ μ η γ β (t - b)) y' s x)
    (hy'_eq : y' = 1 / deriv (fBarFunc δ σ μ η γ β) (fBarInv δ σ μ η γ β (x - b))) :
    HasDerivWithinAt (fun t ↦
      (1 / (δ + γ)) * ((1 / etaBar σ μ) * deriv (fBarFunc δ σ μ η γ β)
        (fBarInv δ σ μ η γ β (t - b)) - (μ - η) / fBarInv δ σ μ η γ β (t - b)) +
      (γ / (δ + γ)) * (vAtB + t - b)) (1 / fBarInv δ σ μ η γ β (x - b)) s x := by
  have hηb := etaBar_pos hσ (hη.trans hημ); have hδγ := (add_pos hδ hγ).ne'
  set y := fBarInv δ σ μ η γ β (x - b)
  have hdf := hasDerivAt_deriv_fBarFunc hδ hσ hη hημ hγ β hy_pos
  have hinv := (hasDerivAt_const y (μ - η)).div (hasDerivAt_id y) hy_pos.ne'
  have hW : HasDerivAt (fun z ↦
      (1 / (δ + γ)) * ((1 / etaBar σ μ) * deriv (fBarFunc δ σ μ η γ β) z - (μ - η) / z))
      (((δ + γ) / y - γ) / (δ + γ) * deriv (fBarFunc δ σ μ η γ β) y) y := by
    refine (((hdf.const_mul (1 / etaBar σ μ)).sub hinv).const_mul (1 / (δ + γ))).congr_deriv ?_
    simp only [id_eq, zero_mul, zero_sub]
    field_simp [hδγ, hηb.ne', hy_pos.ne']; ring
  have hcomp := hW.comp_hasDerivWithinAt x hy_deriv
  have hlin : HasDerivWithinAt (fun t ↦ (γ / (δ + γ)) * (vAtB + t - b)) (γ / (δ + γ)) s x := by
    simpa [add_sub_assoc] using
      (((hasDerivWithinAt_id x s).const_add vAtB).sub_const b).const_mul (γ / (δ + γ))
  refine (hcomp.add hlin).congr_deriv ?_
  rw [hy'_eq]; field_simp [hδγ, hy_pos.ne', hf'_pos.ne']; ring

/-- Open-interval first derivative of `lowMarginMidBranch` on
`(b, \bar{f}_\beta(\alpha_\gamma) + b)`: `v'(x) = 1 / \bar{f}_\beta^{-1}(x - b)`. -/
theorem hasDerivAt_lowMarginMidBranch {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ) {β vAtB b x : ℝ}
    (hβ : Real.exp (-β) < alphaGamma δ σ μ η γ)
    (hx : x ∈ Set.Ioo b (fBarFunc δ σ μ η γ β (alphaGamma δ σ μ η γ) + b)) :
    HasDerivAt (lowMarginMidBranch δ σ μ η γ β vAtB b)
      (1 / fBarInv δ σ μ η γ β (x - b)) x := by
  have hx' : x - b ∈ Set.Ioo 0 (fBarFunc δ σ μ η γ β (alphaGamma δ σ μ η γ)) :=
    ⟨sub_pos.mpr hx.1, by linarith [hx.2]⟩
  have hy_ioo := fBarInv_mem_Ioo hδ hσ hη hημ hγ hβ hx'
  have hy_pos : 0 < fBarInv δ σ μ η γ β (x - b) := (Real.exp_pos (-β)).trans hy_ioo.1
  have hf'_pos := deriv_fBarFunc_pos hδ hσ hη hημ hμ2η hγ β ⟨hy_ioo.1.le, hy_ioo.2.le⟩
  have hy_d := (hasDerivAt_fBarInv_sub hδ hσ hη hημ hμ2η hγ hβ hx).hasDerivWithinAt (s := Set.univ)
  have hcore := hasDerivWithinAt_mid_core hδ hσ hη hημ hγ (vAtB := vAtB) hy_pos hf'_pos hy_d rfl
  rw [hasDerivWithinAt_univ] at hcore
  refine hcore.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
  exact lowMarginMidBranch_eq_deriv_form hδ hσ hη hημ hγ hβ ⟨ht.1.le, ht.2.le⟩

/-- Right-hand derivative of `lowMarginMidBranch` at `x = b`: `v'(b+) = e^\beta`. -/
theorem hasDerivWithinAt_lowMarginMidBranch_Ici {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ) {β vAtB b : ℝ}
    (hβ : Real.exp (-β) < alphaGamma δ σ μ η γ) :
    HasDerivWithinAt (lowMarginMidBranch δ σ μ η γ β vAtB b) (Real.exp β) (Set.Ici b) b := by
  set X := fBarFunc δ σ μ η γ β (alphaGamma δ σ μ η γ)
  have hX_pos : 0 < X := (strictMonoOn_fBarFunc hδ hσ hη hημ hμ2η hγ β hβ).2
  have hb0 : fBarInv δ σ μ η γ β (b - b) = Real.exp (-β) := by
    rw [sub_self]; exact fBarInv_zero hδ hσ hη hημ hμ2η hγ hβ
  have hy_pos : 0 < fBarInv δ σ μ η γ β (b - b) := hb0 ▸ Real.exp_pos (-β)
  have hf'_pos : 0 < deriv (fBarFunc δ σ μ η γ β) (fBarInv δ σ μ η γ β (b - b)) := by
    rw [hb0]; exact deriv_fBarFunc_pos hδ hσ hη hημ hμ2η hγ β ⟨le_rfl, hβ.le⟩
  have hcore := hasDerivWithinAt_mid_core hδ hσ hη hημ hγ (vAtB := vAtB) hy_pos hf'_pos
    (hasDerivWithinAt_fBarInv_sub_Ici (b := b) hδ hσ hη hημ hμ2η hγ hβ) (by rw [hb0])
  rw [show 1 / fBarInv δ σ μ η γ β (b - b) = Real.exp β by
    rw [hb0, one_div, Real.exp_neg, inv_inv]] at hcore
  have hev : lowMarginMidBranch δ σ μ η γ β vAtB b =ᶠ[𝓝[Set.Ici b] b] fun t ↦
      (1 / (δ + γ)) * ((1 / etaBar σ μ) * deriv (fBarFunc δ σ μ η γ β)
        (fBarInv δ σ μ η γ β (t - b)) - (μ - η) / fBarInv δ σ μ η γ β (t - b)) +
      (γ / (δ + γ)) * (vAtB + t - b) := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (lt_add_of_pos_right b hX_pos)),
      self_mem_nhdsWithin] with t ht_lt ht_ge
    exact lowMarginMidBranch_eq_deriv_form hδ hσ hη hημ hγ hβ
      ⟨ht_ge, (add_comm b X ▸ ht_lt).le⟩
  exact hcore.congr_of_eventuallyEq hev
    (lowMarginMidBranch_eq_deriv_form hδ hσ hη hημ hγ hβ ⟨le_rfl, by linarith⟩)

/-- Left-hand derivative of `lowMarginMidBranch` at `x_b = \bar{f}_\beta(\alpha_\gamma) + b`:
`v'(x_b-) = 1 / \alpha_\gamma`. -/
theorem hasDerivWithinAt_lowMarginMidBranch_Iic {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ) {β vAtB b : ℝ}
    (hβ : Real.exp (-β) < alphaGamma δ σ μ η γ) :
    let xb := fBarFunc δ σ μ η γ β (alphaGamma δ σ μ η γ) + b
    HasDerivWithinAt (lowMarginMidBranch δ σ μ η γ β vAtB b)
      (1 / alphaGamma δ σ μ η γ) (Set.Iic xb) xb := by
  set X := fBarFunc δ σ μ η γ β (alphaGamma δ σ μ η γ); set xb := X + b
  have hX_pos : 0 < X := (strictMonoOn_fBarFunc hδ hσ hη hημ hμ2η hγ β hβ).2
  have hxb_eq : fBarInv δ σ μ η γ β (xb - b) = alphaGamma δ σ μ η γ := by
    rw [show xb - b = X from by dsimp only [xb]; ring]; exact fBarInv_top hδ hσ hη hημ hμ2η hγ hβ
  have hy_pos : 0 < fBarInv δ σ μ η γ β (xb - b) :=
    hxb_eq ▸ alphaGamma_pos hδ hσ hη hμ2η hγ
  have hf'_pos : 0 < deriv (fBarFunc δ σ μ η γ β) (fBarInv δ σ μ η γ β (xb - b)) := by
    rw [hxb_eq]; exact deriv_fBarFunc_pos hδ hσ hη hημ hμ2η hγ β ⟨hβ.le, le_rfl⟩
  have hcore := hasDerivWithinAt_mid_core hδ hσ hη hημ hγ (vAtB := vAtB) hy_pos hf'_pos
    (hasDerivWithinAt_fBarInv_sub_Iic (b := b) hδ hσ hη hημ hμ2η hγ hβ) (by rw [hxb_eq])
  rw [hxb_eq] at hcore
  have hev : lowMarginMidBranch δ σ μ η γ β vAtB b =ᶠ[𝓝[Set.Iic xb] xb] fun t ↦
      (1 / (δ + γ)) * ((1 / etaBar σ μ) * deriv (fBarFunc δ σ μ η γ β)
        (fBarInv δ σ μ η γ β (t - b)) - (μ - η) / fBarInv δ σ μ η γ β (t - b)) +
      (γ / (δ + γ)) * (vAtB + t - b) := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (lt_add_of_pos_left b hX_pos)),
      self_mem_nhdsWithin] with t ht_gt ht_le
    exact lowMarginMidBranch_eq_deriv_form hδ hσ hη hημ hγ hβ ⟨ht_gt.le, ht_le⟩
  exact hcore.congr_of_eventuallyEq hev
    (lowMarginMidBranch_eq_deriv_form hδ hσ hη hημ hγ hβ ⟨by linarith, le_rfl⟩)

/-- Continuity of `lowMarginMidBranch` on `[b, \bar{f}_\beta(\alpha_\gamma) + b]`. -/
theorem continuousOn_lowMarginMidBranch {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ) {β vAtB b : ℝ}
    (hβ : Real.exp (-β) < alphaGamma δ σ μ η γ) :
    ContinuousOn (lowMarginMidBranch δ σ μ η γ β vAtB b)
      (Set.Icc b (fBarFunc δ σ μ η γ β (alphaGamma δ σ μ η γ) + b)) := by
  have hμ := hη.trans hημ
  set X := fBarFunc δ σ μ η γ β (alphaGamma δ σ μ η γ)
  have hy_cont : ContinuousOn (fun x ↦ fBarInv δ σ μ η γ β (x - b)) (Set.Icc b (X + b)) :=
    (continuousOn_fBarInv hδ hσ hη hημ hμ2η hγ hβ).comp
      (continuous_id.sub continuous_const).continuousOn
      fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hy_mem : ∀ x ∈ Set.Icc b (X + b), fBarInv δ σ μ η γ β (x - b) ∈ Set.Ioi 0 := fun x hx ↦
    (Real.exp_pos (-β)).trans_le (fBarInv_spec hδ hσ hη hημ hγ hβ
      ⟨by linarith [hx.1], by linarith [hx.2]⟩).1.1
  have hg_cont : ContinuousOn (fun x ↦ reinsuranceGammaPdf δ σ μ γ (fBarInv δ σ μ η γ β (x - b)))
      (Set.Icc b (X + b)) := (continuousOn_reinsuranceGammaPdf δ σ μ γ).comp hy_cont hy_mem
  have hH0 : ContinuousOn (lowMarginHFunc δ σ μ γ β) (Set.Ioi 0) := fun y hy ↦
    (hasDerivAt_lowMarginHFunc hδ hσ hμ hγ β hy).continuousAt.continuousWithinAt
  have hH_cont : ContinuousOn (fun x ↦ lowMarginHFunc δ σ μ γ β (fBarInv δ σ μ η γ β (x - b)))
      (Set.Icc b (X + b)) := hH0.comp hy_cont hy_mem
  unfold lowMarginMidBranch
  refine ContinuousOn.add ?_ (by fun_prop)
  refine (continuousOn_const.div (hy_cont.mul continuousOn_const) fun x hx ↦
    mul_ne_zero (hy_mem x hx).ne' (add_pos hδ hγ).ne').mul ?_
  exact (((hg_cont.mul hy_cont).div_const _).mul (continuousOn_const.sub
    (continuousOn_const.mul hH_cont))).sub continuousOn_const

/-- Open-interval derivative of `x \mapsto 1 / \bar{f}_\beta^{-1}(x - b)` on
`(b, \bar{f}_\beta(\alpha_\gamma) + b)`. -/
theorem hasDerivAt_inv_fBarInv {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ) {β b x : ℝ}
    (hβ : Real.exp (-β) < alphaGamma δ σ μ η γ)
    (hx : x ∈ Set.Ioo b (fBarFunc δ σ μ η γ β (alphaGamma δ σ μ η γ) + b)) :
    HasDerivAt (fun t ↦ 1 / fBarInv δ σ μ η γ β (t - b))
      (-1 / ((fBarInv δ σ μ η γ β (x - b)) ^ 2 *
        deriv (fBarFunc δ σ μ η γ β) (fBarInv δ σ μ η γ β (x - b)))) x := by
  have hx' : x - b ∈ Set.Ioo 0 (fBarFunc δ σ μ η γ β (alphaGamma δ σ μ η γ)) :=
    ⟨sub_pos.mpr hx.1, by linarith [hx.2]⟩
  have hy_ioo := fBarInv_mem_Ioo hδ hσ hη hημ hγ hβ hx'
  have hy_pos : 0 < fBarInv δ σ μ η γ β (x - b) := (Real.exp_pos (-β)).trans hy_ioo.1
  have hy_d := hasDerivAt_fBarInv_sub hδ hσ hη hημ hμ2η hγ hβ hx
  refine ((hasDerivAt_const x (1 : ℝ)).div hy_d hy_pos.ne').congr_deriv ?_
  have hf'_ne := (deriv_fBarFunc_pos hδ hσ hη hημ hμ2η hγ β ⟨hy_ioo.1.le, hy_ioo.2.le⟩).ne'
  field_simp [hy_pos.ne', hf'_ne]; ring

/-- Right-hand derivative of `x \mapsto 1 / \bar{f}_\beta^{-1}(x - b)` at `x = b`. -/
theorem hasDerivWithinAt_inv_fBarInv_Ici {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ) {β b : ℝ}
    (hβ : Real.exp (-β) < alphaGamma δ σ μ η γ) :
    HasDerivWithinAt (fun t ↦ 1 / fBarInv δ σ μ η γ β (t - b))
      (-1 / ((Real.exp (-β)) ^ 2 * deriv (fBarFunc δ σ μ η γ β) (Real.exp (-β))))
      (Set.Ici b) b := by
  have hb0 : fBarInv δ σ μ η γ β (b - b) = Real.exp (-β) := by
    rw [sub_self]; exact fBarInv_zero hδ hσ hη hημ hμ2η hγ hβ
  have hy_d := hasDerivWithinAt_fBarInv_sub_Ici (b := b) hδ hσ hη hημ hμ2η hγ hβ
  have hf'_ne := (deriv_fBarFunc_pos hδ hσ hη hημ hμ2η hγ β ⟨le_rfl, hβ.le⟩).ne'
  refine ((hasDerivWithinAt_const b (Set.Ici b) (1 : ℝ)).div hy_d
    (hb0 ▸ (Real.exp_pos (-β)).ne')).congr_deriv ?_
  rw [hb0]; field_simp [(Real.exp_pos (-β)).ne', hf'_ne]; ring

/-- Left-hand derivative of `x \mapsto 1 / \bar{f}_\beta^{-1}(x - b)` at
`x_b = \bar{f}_\beta(\alpha_\gamma) + b`. -/
theorem hasDerivWithinAt_inv_fBarInv_Iic {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ) {β b : ℝ}
    (hβ : Real.exp (-β) < alphaGamma δ σ μ η γ) :
    let xb := fBarFunc δ σ μ η γ β (alphaGamma δ σ μ η γ) + b
    HasDerivWithinAt (fun t ↦ 1 / fBarInv δ σ μ η γ β (t - b))
      (-1 / ((alphaGamma δ σ μ η γ) ^ 2 *
        deriv (fBarFunc δ σ μ η γ β) (alphaGamma δ σ μ η γ))) (Set.Iic xb) xb := by
  set X := fBarFunc δ σ μ η γ β (alphaGamma δ σ μ η γ); set xb := X + b
  have hα_pos := alphaGamma_pos hδ hσ hη hμ2η hγ
  have hxb0 : fBarInv δ σ μ η γ β (xb - b) = alphaGamma δ σ μ η γ := by
    rw [show xb - b = X from by dsimp only [xb]; ring]; exact fBarInv_top hδ hσ hη hημ hμ2η hγ hβ
  have hy_d := hasDerivWithinAt_fBarInv_sub_Iic (b := b) hδ hσ hη hημ hμ2η hγ hβ
  have hf'_ne := (deriv_fBarFunc_pos hδ hσ hη hημ hμ2η hγ β ⟨hβ.le, le_rfl⟩).ne'
  refine ((hasDerivWithinAt_const xb (Set.Iic xb) (1 : ℝ)).div hy_d
    (hxb0 ▸ hα_pos.ne')).congr_deriv ?_
  rw [hxb0]; field_simp [hα_pos.ne', hf'_ne]; ring

/-- Continuity of the second-derivative formula of `lowMarginMidBranch` on
`[b, \bar{f}_\beta(\alpha_\gamma) + b]`. -/
theorem continuousOn_lowMarginMidBranch_deriv2 {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ) {β b : ℝ}
    (hβ : Real.exp (-β) < alphaGamma δ σ μ η γ) :
    ContinuousOn (fun x ↦ -1 / ((fBarInv δ σ μ η γ β (x - b)) ^ 2 *
      deriv (fBarFunc δ σ μ η γ β) (fBarInv δ σ μ η γ β (x - b))))
      (Set.Icc b (fBarFunc δ σ μ η γ β (alphaGamma δ σ μ η γ) + b)) := by
  set X := fBarFunc δ σ μ η γ β (alphaGamma δ σ μ η γ)
  have hy_cont : ContinuousOn (fun x ↦ fBarInv δ σ μ η γ β (x - b)) (Set.Icc b (X + b)) :=
    (continuousOn_fBarInv hδ hσ hη hημ hμ2η hγ hβ).comp
      (continuous_id.sub continuous_const).continuousOn
      fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hy_mem : ∀ x ∈ Set.Icc b (X + b),
      fBarInv δ σ μ η γ β (x - b) ∈ Set.Icc (Real.exp (-β)) (alphaGamma δ σ μ η γ) := fun x hx ↦
    (fBarInv_spec hδ hσ hη hημ hγ hβ ⟨by linarith [hx.1], by linarith [hx.2]⟩).1
  have hy_pos : ∀ x ∈ Set.Icc b (X + b), 0 < fBarInv δ σ μ η γ β (x - b) := fun x hx ↦
    (Real.exp_pos (-β)).trans_le (hy_mem x hx).1
  have hdf_cont : ContinuousOn (deriv (fBarFunc δ σ μ η γ β)) (Set.Ioi 0) := fun y hy ↦
    (hasDerivAt_deriv_fBarFunc hδ hσ hη hημ hγ β hy).continuousAt.continuousWithinAt
  exact continuousOn_const.div ((hy_cont.pow 2).mul (hdf_cont.comp hy_cont hy_pos)) fun x hx ↦
    mul_ne_zero (pow_ne_zero 2 (hy_pos x hx).ne')
      (deriv_fBarFunc_pos hδ hσ hη hημ hμ2η hγ β (hy_mem x hx)).ne'

/-- Smooth-fit matching of `v`, `v'`, and `v''` between `lowMarginMidBranch` and the exponential
right branch at `x_b = \bar{f}_\beta(\alpha_\gamma) + b` (`\eqref{e4.1}` and `\eqref{4.1}`). -/
theorem lowMarginMidBranch_match_xb {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ) {β vAtB b : ℝ}
    (hβ : Real.exp (-β) < alphaGamma δ σ μ η γ) :
    let xb := fBarFunc δ σ μ η γ β (alphaGamma δ σ μ η γ) + b
    lowMarginMidBranch δ σ μ η γ β vAtB b xb =
      c32Coeff δ σ μ η γ + (γ / (γ + δ)) * (xb - b + vAtB + η / (δ + γ)) ∧
    1 / alphaGamma δ σ μ η γ = c32Coeff δ σ μ η γ * lambdaGamma δ σ η γ + γ / (γ + δ) ∧
    -1 / ((alphaGamma δ σ μ η γ) ^ 2 *
        deriv (fBarFunc δ σ μ η γ β) (alphaGamma δ σ μ η γ)) =
      c32Coeff δ σ μ η γ * (lambdaGamma δ σ η γ) ^ 2 := by
  have hμ := hη.trans hημ; have hα := alphaGamma_pos hδ hσ hη hμ2η hγ
  have hlam := lambdaGamma_neg hδ.le hσ hη hγ
  have hgα := reinsuranceGammaPdf_pos hδ hσ hμ hγ hα
  have hδγ := (add_pos hδ hγ).ne'; have hγδ := (add_pos hγ hδ).ne'
  set α := alphaGamma δ σ μ η γ; set lam := lambdaGamma δ σ η γ
  set X := fBarFunc δ σ μ η γ β α; set xb := X + b
  have hxb_y : fBarInv δ σ μ η γ β (xb - b) = α := by
    rw [show xb - b = X from by dsimp only [xb]; ring]; exact fBarInv_top hδ hσ hη hημ hμ2η hγ hβ
  have hquad := lambdaGamma_quad_eq (η := η) (add_pos hδ hγ).le hσ.ne'
  change (1 / 2) * σ ^ 2 * lam ^ 2 + η * lam - (δ + γ) = 0 at hquad
  have hα_rel : γ * α / (δ + γ) = 1 + μ / (σ ^ 2 * lam) := by
    dsimp only [α, lam]; rw [alphaGamma_apply]; field_simp [hγ.ne', hδγ, hγδ]; ring
  have h1 : lowMarginMidBranch δ σ μ η γ β vAtB b xb =
      c32Coeff δ σ μ η γ + (γ / (γ + δ)) * (xb - b + vAtB + η / (δ + γ)) := by
    rw [lowMarginMidBranch_apply, hxb_y, c31Coeff_apply, c32Coeff_apply]
    have h1a : reinsuranceGammaPdf δ σ μ γ α * α / etaBar σ μ *
        (σ ^ 2 / (μ * α * reinsuranceGammaPdf δ σ μ γ α) +
          etaBar σ μ * (μ - η) * lowMarginHFunc δ σ μ γ β α -
          etaBar σ μ * (μ - η) * lowMarginHFunc δ σ μ γ β α) - (μ - η) =
        η - μ / 2 := by
      rw [etaBar_def]; field_simp [hσ.ne', hμ.ne', hα.ne', hgα.ne']; ring
    rw [h1a]
    have hrem : (1 / (α * (δ + γ))) * (η - μ / 2) =
        -μ / (σ ^ 2 * α * lam ^ 2) + (γ / (γ + δ)) * (η / (δ + γ)) := by
      have hsub_eq : (1 / (α * (δ + γ))) * (η - μ / 2) -
          (-μ / (σ ^ 2 * α * lam ^ 2) + (γ / (γ + δ)) * (η / (δ + γ))) =
          (η * (1 - γ * α / (δ + γ)) + μ * (δ + γ) / (σ ^ 2 * lam ^ 2) - μ / 2) /
            (α * (δ + γ)) := by field_simp [hα.ne', hδγ, hγδ, hσ.ne', hlam.ne]; ring
      rw [← sub_eq_zero, hsub_eq, hα_rel]
      have hnum : η * (1 - (1 + μ / (σ ^ 2 * lam))) + μ * (δ + γ) / (σ ^ 2 * lam ^ 2) - μ / 2 =
          (-μ / (σ ^ 2 * lam ^ 2)) * ((1 / 2) * σ ^ 2 * lam ^ 2 + η * lam - (δ + γ)) := by
        field_simp [hσ.ne', hlam.ne]; ring
      rw [hnum, hquad, mul_zero, zero_div]
    rw [← sub_eq_zero]
    have hdiff : (1 / (α * (δ + γ))) * (η - μ / 2) + (γ / (δ + γ)) * (vAtB + xb - b) -
        (-μ / (σ ^ 2 * α * lam ^ 2) + (γ / (γ + δ)) * (xb - b + vAtB + η / (δ + γ))) =
        ((1 / (α * (δ + γ))) * (η - μ / 2) -
          (-μ / (σ ^ 2 * α * lam ^ 2) + (γ / (γ + δ)) * (η / (δ + γ)))) := by
      field_simp [hδγ, hγδ]; ring
    rw [hdiff, hrem, sub_self]
  have h2 : 1 / α = c32Coeff δ σ μ η γ * lam + γ / (γ + δ) := by
    rw [c32Coeff_apply, ← sub_eq_zero,
      show 1 / α - (-μ / (σ ^ 2 * α * lam ^ 2) * lam + γ / (γ + δ)) =
        (1 + μ / (σ ^ 2 * lam) - γ * α / (δ + γ)) / α by
      field_simp [hα.ne', hσ.ne', hlam.ne, hδγ, hγδ]; ring,
      hα_rel, sub_self, zero_div]
  have h3 : -1 / (α ^ 2 * deriv (fBarFunc δ σ μ η γ β) α) = c32Coeff δ σ μ η γ * lam ^ 2 := by
    have hf5 := lowMarginF5_alphaGamma hδ hσ hη hημ hμ2η hγ β
    rw [lowMarginF5_apply] at hf5
    have hfd : deriv (fBarFunc δ σ μ η γ β) α = σ ^ 2 / (μ * α) := by
      field_simp [hσ.ne', hμ.ne', hα.ne'] at hf5 ⊢; linarith
    rw [hfd, c32Coeff_apply]
    change -1 / (α ^ 2 * (σ ^ 2 / (μ * α))) = -μ / (σ ^ 2 * α * lam ^ 2) * lam ^ 2
    field_simp [hσ.ne', hμ.ne', hα.ne', hlam.ne]
  exact ⟨h1, h2, h3⟩

/-- Middle-branch NLPDS differential identity `\eqref{nc4}` for `lowMarginMidBranch`. -/
theorem lowMarginMidBranch_ode {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ) {β vAtB b x : ℝ}
    (hβ : Real.exp (-β) < alphaGamma δ σ μ η γ)
    (hx : x ∈ Set.Ioo b (fBarFunc δ σ μ η γ β (alphaGamma δ σ μ η γ) + b)) :
    let y := fBarInv δ σ μ η γ β (x - b)
    let v' := 1 / y
    let v'' := -1 / (y ^ 2 * deriv (fBarFunc δ σ μ η γ β) y)
    let v := lowMarginMidBranch δ σ μ η γ β vAtB b x;
    -μ ^ 2 * v' ^ 2 / (2 * σ ^ 2 * v'') + (η - μ) * v' - δ * v + γ * (x - b + vAtB - v) = 0 := by
  have hμ := hη.trans hημ
  have hx' : x - b ∈ Set.Ioo 0 (fBarFunc δ σ μ η γ β (alphaGamma δ σ μ η γ)) :=
    ⟨sub_pos.mpr hx.1, by linarith [hx.2]⟩
  have hy_ioo := fBarInv_mem_Ioo hδ hσ hη hημ hγ hβ hx'
  have hy_pos : 0 < fBarInv δ σ μ η γ β (x - b) := (Real.exp_pos (-β)).trans hy_ioo.1
  have hfd_pos := deriv_fBarFunc_pos hδ hσ hη hημ hμ2η hγ β ⟨hy_ioo.1.le, hy_ioo.2.le⟩
  rw [lowMarginMidBranch_eq_deriv_form hδ hσ hη hημ hγ hβ ⟨hx.1.le, hx.2.le⟩, etaBar_def]
  field_simp [hσ.ne', hμ.ne', hy_pos.ne', hfd_pos.ne', (add_pos hδ hγ).ne']; ring

/-- Right-branch NLPDS differential identity `\eqref{nc5}`. -/
theorem lowMarginRightBranch_ode {δ σ η γ b xb vAtB c3 : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hγ : 0 < γ) (x : ℝ) :
    let lam := lambdaGamma δ σ η γ
    let r := c3 * Real.exp (lam * (x - xb)) + (γ / (γ + δ)) * (x - b + vAtB + η / (δ + γ))
    (1 / 2) * σ ^ 2 * (c3 * lam ^ 2 * Real.exp (lam * (x - xb))) +
      η * (c3 * lam * Real.exp (lam * (x - xb)) + γ / (γ + δ)) - δ * r +
      γ * (x - b + vAtB - r) = 0 := by
  dsimp only
  have hlam := lambdaGamma_quad_eq (η := η) (add_pos hδ hγ).le hσ.ne'
  have hδγ := (add_pos hδ hγ).ne'; have hγδ := (add_pos hγ hδ).ne'
  set lam := lambdaGamma δ σ η γ
  have hcalc : (1 / 2) * σ ^ 2 * (c3 * lam ^ 2 * Real.exp (lam * (x - xb))) +
      η * (c3 * lam * Real.exp (lam * (x - xb)) + γ / (γ + δ)) -
      δ * (c3 * Real.exp (lam * (x - xb)) + (γ / (γ + δ)) * (x - b + vAtB + η / (δ + γ))) +
      γ * (x - b + vAtB -
        (c3 * Real.exp (lam * (x - xb)) + (γ / (γ + δ)) * (x - b + vAtB + η / (δ + γ)))) =
      c3 * ((1 / 2) * σ ^ 2 * lam ^ 2 + η * lam - (δ + γ)) * Real.exp (lam * (x - xb)) := by
    field_simp [hδγ, hγδ]; ring
  rw [hcalc, hlam]; ring

/-- Retention-ratio identity on the middle branch in terms of `lowMarginF5`. -/
theorem lowMarginMidBranch_ratio_eq {δ σ μ η γ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ)
    (β y : ℝ) (hy : y ≠ 0) (hfd : deriv (fBarFunc δ σ μ η γ β) y ≠ 0) :
    -μ * (1 / y) / (σ ^ 2 * (-1 / (y ^ 2 * deriv (fBarFunc δ σ μ η γ β) y))) =
      lowMarginF5 δ σ μ η γ β y := by
  rw [lowMarginF5_apply]; field_simp [hσ.ne', hμ.ne', hy, hfd]

/-- Strict anti-monotonicity of `v'/v''` on `[b, \bar{f}_\beta(\alpha_\gamma) + b]` for the
middle branch. -/
theorem strictAntiOn_lowMarginMidBranch_ratio {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ) {β b : ℝ}
    (hβ : Real.exp (-β) < alphaGamma δ σ μ η γ) :
    StrictAntiOn (fun x ↦
      (1 / fBarInv δ σ μ η γ β (x - b)) /
        (-1 / ((fBarInv δ σ μ η γ β (x - b)) ^ 2 *
          deriv (fBarFunc δ σ μ η γ β) (fBarInv δ σ μ η γ β (x - b)))))
      (Set.Icc b (fBarFunc δ σ μ η γ β (alphaGamma δ σ μ η γ) + b)) := by
  have hμ := hη.trans hημ
  set X := fBarFunc δ σ μ η γ β (alphaGamma δ σ μ η γ)
  have hf5_mono := (lowMarginF5_strictMonoOn hδ hσ hη hημ hμ2η hγ β hβ).2.1
  have hinv_mono := strictMonoOn_fBarInv hδ hσ hη hημ hμ2η hγ hβ
  have hsimpl : ∀ x ∈ Set.Icc b (X + b),
      (1 / fBarInv δ σ μ η γ β (x - b)) /
        (-1 / ((fBarInv δ σ μ η γ β (x - b)) ^ 2 *
          deriv (fBarFunc δ σ μ η γ β) (fBarInv δ σ μ η γ β (x - b)))) =
        -(σ ^ 2 / μ) * lowMarginF5 δ σ μ η γ β (fBarInv δ σ μ η γ β (x - b)) := fun x hx ↦ by
    have hx' : x - b ∈ Set.Icc 0 X := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hy_mem := (fBarInv_spec hδ hσ hη hημ hγ hβ hx').1
    have hy_pos : 0 < fBarInv δ σ μ η γ β (x - b) := (Real.exp_pos (-β)).trans_le hy_mem.1
    have hfd_pos := deriv_fBarFunc_pos hδ hσ hη hημ hμ2η hγ β hy_mem
    rw [lowMarginF5_apply]; field_simp [hσ.ne', hμ.ne', hy_pos.ne', hfd_pos.ne']
  intro x₁ hx₁ x₂ hx₂ hlt
  dsimp only; rw [hsimpl x₂ hx₂, hsimpl x₁ hx₁]
  have hx₁' : x₁ - b ∈ Set.Icc 0 X := ⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩
  have hx₂' : x₂ - b ∈ Set.Icc 0 X := ⟨by linarith [hx₂.1], by linarith [hx₂.2]⟩
  have hf5_lt := hf5_mono (fBarInv_spec hδ hσ hη hημ hγ hβ hx₁').1
    (fBarInv_spec hδ hσ hη hημ hγ hβ hx₂').1 (hinv_mono hx₁' hx₂' (sub_lt_sub_right hlt b))
  exact mul_lt_mul_of_neg_left hf5_lt (neg_neg_of_pos (div_pos (sq_pos_of_pos hσ) hμ))

/-- Strict anti-monotonicity of `v'/v''` on `[x_b, \infty)` for the exponential right branch. -/
theorem strictAntiOn_lowMarginRight_ratio {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hμ : 0 < μ) (hγ : 0 < γ) (hα : 0 < alphaGamma δ σ μ η γ) (xb : ℝ) :
    StrictAntiOn (fun x ↦
      (c32Coeff δ σ μ η γ * lambdaGamma δ σ η γ * Real.exp (lambdaGamma δ σ η γ * (x - xb)) +
          γ / (γ + δ)) /
        (c32Coeff δ σ μ η γ * (lambdaGamma δ σ η γ) ^ 2 *
          Real.exp (lambdaGamma δ σ η γ * (x - xb)))) (Set.Ici xb) := by
  have hlam := lambdaGamma_neg hδ.le hσ hη hγ
  have hc32 := c32Coeff_neg hσ hμ hα hlam.ne; have hγδ := add_pos hγ hδ
  have hsimpl : ∀ x : ℝ,
      (c32Coeff δ σ μ η γ * lambdaGamma δ σ η γ * Real.exp (lambdaGamma δ σ η γ * (x - xb)) +
          γ / (γ + δ)) /
        (c32Coeff δ σ μ η γ * (lambdaGamma δ σ η γ) ^ 2 *
          Real.exp (lambdaGamma δ σ η γ * (x - xb))) =
        1 / lambdaGamma δ σ η γ +
          (γ / (c32Coeff δ σ μ η γ * (lambdaGamma δ σ η γ) ^ 2 * (γ + δ))) *
            Real.exp (-lambdaGamma δ σ η γ * (x - xb)) := fun x ↦ by
    have hexp : Real.exp (-lambdaGamma δ σ η γ * (x - xb)) =
        (Real.exp (lambdaGamma δ σ η γ * (x - xb)))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
    have h1 : c32Coeff δ σ μ η γ * lambdaGamma δ σ η γ *
        Real.exp (lambdaGamma δ σ η γ * (x - xb)) /
        (c32Coeff δ σ μ η γ * (lambdaGamma δ σ η γ) ^ 2 *
          Real.exp (lambdaGamma δ σ η γ * (x - xb))) = 1 / lambdaGamma δ σ η γ := by
      field_simp [hc32.ne, hlam.ne, Real.exp_ne_zero _]; rw [div_self hc32.ne]
    have h2 : (γ / (γ + δ)) / (c32Coeff δ σ μ η γ * (lambdaGamma δ σ η γ) ^ 2 *
          Real.exp (lambdaGamma δ σ η γ * (x - xb))) =
        (γ / (c32Coeff δ σ μ η γ * (lambdaGamma δ σ η γ) ^ 2 * (γ + δ))) *
          Real.exp (-lambdaGamma δ σ η γ * (x - xb)) := by
      rw [hexp, ← div_eq_mul_inv, div_div, div_div]; congr 1; ring
    rw [add_div, h1, h2]
  intro x₁ _ x₂ _ hlt
  dsimp only; rw [hsimpl x₂, hsimpl x₁]
  have hcoeff_neg : γ / (c32Coeff δ σ μ η γ * (lambdaGamma δ σ η γ) ^ 2 * (γ + δ)) < 0 :=
    div_neg_of_pos_of_neg hγ
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hc32 (sq_pos_of_neg hlam)) hγδ)
  have hexp_lt : Real.exp (-lambdaGamma δ σ η γ * (x₁ - xb)) <
      Real.exp (-lambdaGamma δ σ η γ * (x₂ - xb)) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (sub_lt_sub_right hlt xb) (neg_pos.mpr hlam))
  linarith [mul_lt_mul_of_neg_left hexp_lt hcoeff_neg]

private lemma hasDerivAt_knot_of_within {f g : ℝ → ℝ} {c d : ℝ}
    (hf : HasDerivWithinAt f d (Set.Iic c) c) (hg : HasDerivWithinAt g d (Set.Ici c) c)
    (hfc : f c = g c) :
    HasDerivAt (fun t ↦ if t < c then f t else g t) d c := by
  have hL : HasDerivWithinAt (fun t ↦ if t < c then f t else g t) d (Set.Iic c) c := by
    refine hf.congr (fun t ht ↦ ?_) (by rw [ite_eq_right (lt_irrefl c), hfc])
    rcases eq_or_lt_of_le ht with rfl | hlt
    · exact (ite_eq_right (lt_irrefl t)).trans hfc.symm
    · exact ite_eq_left hlt
  have hR : HasDerivWithinAt (fun t ↦ if t < c then f t else g t) d (Set.Ici c) c :=
    hg.congr (fun t ht ↦ ite_eq_right (not_lt_of_ge ht)) (ite_eq_right (lt_irrefl c))
  have hU := hL.union hR; rw [Set.Iic_union_Ici] at hU; exact hU.hasDerivAt Filter.univ_mem

private lemma hasDerivAt_piecewise_two_knots_within {f₁ f₂ f₃ f₁' f₂' f₃' : ℝ → ℝ} {a b : ℝ}
    (_ha : 0 < a) (hab : a < b)
    (hf₁ : ∀ x ∈ Set.Ioo 0 a, HasDerivAt f₁ (f₁' x) x)
    (hf₁_a : HasDerivWithinAt f₁ (f₁' a) (Set.Iic a) a)
    (hf₂_a : HasDerivWithinAt f₂ (f₂' a) (Set.Ici a) a)
    (hf₂ : ∀ x ∈ Set.Ioo a b, HasDerivAt f₂ (f₂' x) x)
    (hf₂_b : HasDerivWithinAt f₂ (f₂' b) (Set.Iic b) b)
    (hf₃_b : HasDerivWithinAt f₃ (f₃' b) (Set.Ici b) b)
    (hf₃ : ∀ x > b, HasDerivAt f₃ (f₃' x) x)
    (hva : f₁ a = f₂ a) (hvb : f₂ b = f₃ b)
    (hda : f₁' a = f₂' a) (hdb : f₂' b = f₃' b) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ if t < a then f₁ t else if t < b then f₂ t else f₃ t)
      (if x < a then f₁' x else if x < b then f₂' x else f₃' x) x := by
  let g : ℝ → ℝ := fun t ↦ if t < b then f₂ t else f₃ t
  let g' : ℝ → ℝ := fun t ↦ if t < b then f₂' t else f₃' t
  have hg_at_a : HasDerivWithinAt g (f₂' a) (Set.Ici a) a := by
    refine hf₂_a.congr_of_eventuallyEq ?_ (ite_eq_left hab)
    filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hab)] with t ht; exact ite_eq_left ht
  rcases lt_trichotomy x a with hxa | rfl | hax
  · rw [ite_eq_left hxa]
    refine (hf₁ x ⟨hx, hxa⟩).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hx, hxa⟩] with t ht; exact ite_eq_left ht.2
  · rw [ite_eq_right (lt_irrefl x), ite_eq_left hab]
    have h1 := hasDerivAt_knot_of_within hf₁_a (hda.symm ▸ hg_at_a)
      (by dsimp only [g]; rw [ite_eq_left hab, hva])
    exact (hda ▸ h1).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  · rw [ite_eq_right (not_lt_of_gt hax)]
    have hg_d : HasDerivAt g (g' x) x := by
      rcases lt_trichotomy x b with hxb | rfl | hbx
      · rw [show g' x = f₂' x from ite_eq_left hxb]
        refine (hf₂ x ⟨hax, hxb⟩).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hax, hxb⟩] with t ht; exact ite_eq_left ht.2
      · rw [show g' x = f₃' x from ite_eq_right (lt_irrefl x)]
        exact hasDerivAt_knot_of_within (hdb ▸ hf₂_b) hf₃_b hvb
      · rw [show g' x = f₃' x from ite_eq_right (not_lt_of_gt hbx)]
        refine (hf₃ x hbx).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioi.mem_nhds hbx] with t ht; exact ite_eq_right (not_lt_of_gt ht)
    refine hg_d.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hax] with t ht; exact ite_eq_right (not_lt_of_gt ht)

/-! ### Part 3: Smooth-Fit Verification for `lowMarginLowGammaSol` (`pr3` & `rem_equ11_2`) -/

private lemma hasDerivAt_exp_sub (a b x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (a * (t - b))) (a * Real.exp (a * (x - b))) x := by
  simpa [mul_comm] using (((hasDerivAt_id' x).sub_const b).const_mul a).exp

private lemma strictAntiOn_Ioi_of_three_closed {q : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (h1 : StrictAntiOn q (Set.Ioc 0 a)) (h2 : StrictAntiOn q (Set.Icc a b))
    (h3 : StrictAntiOn q (Set.Ici b)) : StrictAntiOn q (Set.Ioi 0) := fun x hx y hy hxy ↦ by
  have ha2 : a ∈ Set.Icc a b := ⟨le_rfl, hab.le⟩
  have hb2 : b ∈ Set.Icc a b := ⟨hab.le, le_rfl⟩
  rcases lt_or_ge x a with hxa | hax
  · rcases le_or_gt y a with hya | hay
    · exact h1 ⟨hx, hxa.le⟩ ⟨hy, hya⟩ hxy
    · have hxa' := h1 ⟨hx, hxa.le⟩ ⟨ha, le_rfl⟩ hxa
      rcases le_or_gt y b with hyb | hby
      · exact (h2 ha2 ⟨hay.le, hyb⟩ hay).trans hxa'
      · exact ((h3 le_rfl hby.le hby).trans (h2 ha2 hb2 hab)).trans hxa'
  · rcases lt_or_ge x b with hxb | hbx
    · rcases le_or_gt y b with hyb | hby
      · exact h2 ⟨hax, hxb.le⟩ ⟨hax.trans hxy.le, hyb⟩ hxy
      · exact (h3 le_rfl hby.le hby).trans (h2 ⟨hax, hxb.le⟩ hb2 hxb)
    · exact h3 hbx (hbx.trans hxy.le) hxy

private lemma lowMarginLowGammaSol_match_b {δ σ μ η γ b : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ)
    (hγ1 : γ < gamma1Threshold δ σ μ η) (hE12 : holdsE12 δ σ μ η γ)
    (hb : b ∈ Set.Ioc 0 (lowMarginBMax δ σ μ η γ)) :
    let M₂ := lowMarginM2 δ σ μ η γ b
    let Mγ := lowMarginMCoeff δ σ μ η γ M₂
    let vAtB := lowMarginLeftBranch δ σ μ η Mγ b
    lowMarginLeftBranch δ σ μ η Mγ b = lowMarginMidBranch δ σ μ η γ M₂ vAtB b b ∧
    Real.exp (-eqxoParamInv δ σ μ η Mγ b) = Real.exp M₂ ∧
    -Real.exp (-eqxoParamInv δ σ μ η Mγ b) /
        deriv (eqxoParam δ σ μ η Mγ) (eqxoParamInv δ σ μ η Mγ b) =
      -1 / ((Real.exp (-M₂)) ^ 2 * deriv (fBarFunc δ σ μ η γ M₂) (Real.exp (-M₂))) := by
  have hμ := hη.trans hημ; have hηb := etaBar_pos hσ hμ; have hc21 := c21Coeff_pos hδ hσ hη hημ
  have h1δ : 0 < 1 + δ * etaBar σ μ := by positivity
  have hα_gt1 := one_lt_alphaGamma_of_lt_gamma1Threshold hδ hσ hη hημ hμ2η hγ hγ1
  obtain ⟨hM₂_mem, _, _, _, _, hf6_gt1, _, heqxo, _⟩ :=
    lowMarginM2_spec hδ hσ hη hημ hμ2η hγ hα_gt1.le hE12 hb
  set M₂ := lowMarginM2 δ σ μ η γ b; set Mγ := lowMarginMCoeff δ σ μ η γ M₂
  set vAtB := lowMarginLeftBranch δ σ μ η Mγ b
  have hβ : Real.exp (-M₂) < alphaGamma δ σ μ η γ :=
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hM₂_mem.1)).trans_lt hα_gt1
  have hinv_b : eqxoParamInv δ σ μ η Mγ b = -M₂ := by
    rw [← heqxo]; exact eqxoParamInv_eqxoParam hδ hσ hη hημ Mγ (-M₂)
  have harg_pos : 0 < (1 / (δ * etaBar σ μ)) * (lowMarginF6 δ σ μ η γ M₂ - 1) := by
    have := mul_pos hδ hηb; exact mul_pos (one_div_pos.mpr this) (by linarith)
  have hexp_shift : Real.exp ((1 + δ * etaBar σ μ) * (-M₂ + Mγ)) =
      (1 / (δ * etaBar σ μ)) * (lowMarginF6 δ σ μ η γ M₂ - 1) := by
    have h1 : (1 + δ * etaBar σ μ) * (-M₂ + Mγ) =
        Real.log ((1 / (δ * etaBar σ μ)) * (lowMarginF6 δ σ μ η γ M₂ - 1)) := by
      dsimp only [Mγ]; rw [lowMarginMCoeff_apply]; field_simp [h1δ.ne']; ring
    rw [h1, Real.exp_log harg_pos]
  have hpdf_eq : reinsuranceGammaPdf δ σ μ γ (Real.exp (-M₂)) * Real.exp (-M₂) *
      c31Coeff δ σ μ η γ M₂ = c21Coeff δ σ μ η * lowMarginF6 δ σ μ η γ M₂ := by
    rw [lowMarginF6_apply]; field_simp [hc21.ne']
  have hderiv_eq : deriv (eqxoParam δ σ μ η Mγ) (-M₂) =
      Real.exp (-M₂) * deriv (fBarFunc δ σ μ η γ M₂) (Real.exp (-M₂)) := by
    rw [deriv_eqxoParam, hexp_shift, deriv_fBarFunc (η := η) hδ hσ hμ hγ M₂ (Real.exp_pos (-M₂)),
      lowMarginHFunc_self, mul_zero, sub_zero]
    have hmul : c21Coeff δ σ μ η *
        (δ * etaBar σ μ * ((1 / (δ * etaBar σ μ)) * (lowMarginF6 δ σ μ η γ M₂ - 1)) + 1) =
        c21Coeff δ σ μ η * lowMarginF6 δ σ μ η γ M₂ := by
      field_simp [hδ.ne', hηb.ne']; ring
    rw [hmul, ← hpdf_eq]; ring
  have h1 : lowMarginLeftBranch δ σ μ η Mγ b = lowMarginMidBranch δ σ μ η γ M₂ vAtB b b := by
    rw [lowMarginMidBranch_apply, sub_self, fBarInv_zero hδ hσ hη hημ hμ2η hγ hβ,
      lowMarginHFunc_self, mul_zero, sub_zero, add_sub_cancel_right]
    have hlhs : lowMarginLeftBranch δ σ μ η Mγ b = c21Coeff δ σ μ η * Real.exp M₂ *
        ((1 / (δ * etaBar σ μ)) * (lowMarginF6 δ σ μ η γ M₂ - 1) - 1) := by
      rw [lowMarginLeftBranch_apply, hinv_b, neg_neg, add_comm Mγ (-M₂), hexp_shift]
    have hrhs_num : reinsuranceGammaPdf δ σ μ γ (Real.exp (-M₂)) * Real.exp (-M₂) / etaBar σ μ *
        c31Coeff δ σ μ η γ M₂ - (μ - η) = δ * c21Coeff δ σ μ η *
        ((1 / (δ * etaBar σ μ)) * (lowMarginF6 δ σ μ η γ M₂ - 1) - 1) := by
      rw [div_mul_eq_mul_div, hpdf_eq, c21Coeff_apply]
      field_simp [hδ.ne', hηb.ne', h1δ.ne']; ring
    have hv_eq : vAtB = c21Coeff δ σ μ η * Real.exp M₂ *
        ((1 / (δ * etaBar σ μ)) * (lowMarginF6 δ σ μ η γ M₂ - 1) - 1) := hlhs
    rw [hrhs_num, hlhs, hv_eq, Real.exp_neg M₂]
    field_simp [Real.exp_ne_zero M₂, (add_pos hδ hγ).ne']
  have h2 : Real.exp (-eqxoParamInv δ σ μ η Mγ b) = Real.exp M₂ := by rw [hinv_b, neg_neg]
  have h3 : -Real.exp (-eqxoParamInv δ σ μ η Mγ b) /
      deriv (eqxoParam δ σ μ η Mγ) (eqxoParamInv δ σ μ η Mγ b) =
      -1 / ((Real.exp (-M₂)) ^ 2 * deriv (fBarFunc δ σ μ η γ M₂) (Real.exp (-M₂))) := by
    rw [hinv_b, neg_neg, hderiv_eq]
    have hfd_ne := (deriv_fBarFunc_pos hδ hσ hη hημ hμ2η hγ M₂ ⟨le_rfl, hβ.le⟩).ne'
    rw [Real.exp_neg M₂]; field_simp [Real.exp_ne_zero M₂, hfd_ne]
  exact ⟨h1, h2, h3⟩

private lemma lowMarginLowGammaSol_setup {δ σ μ η γ b : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ)
    (hγ1 : γ < gamma1Threshold δ σ μ η) (hE12 : holdsE12 δ σ μ η γ)
    (hb : b ∈ Set.Ioc 0 (lowMarginBMax δ σ μ η γ)) :
    1 < alphaGamma δ σ μ η γ ∧
      Real.exp (-lowMarginM2 δ σ μ η γ b) < alphaGamma δ σ μ η γ ∧
      b < lowMarginXB δ σ μ η γ b := by
  have hα_gt1 := one_lt_alphaGamma_of_lt_gamma1Threshold hδ hσ hη hημ hμ2η hγ hγ1
  obtain ⟨hM₂_mem, _, _, _, _, _, _, _, _⟩ :=
    lowMarginM2_spec hδ hσ hη hημ hμ2η hγ hα_gt1.le hE12 hb
  have hβ : Real.exp (-lowMarginM2 δ σ μ η γ b) < alphaGamma δ σ μ η γ :=
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hM₂_mem.1)).trans_lt hα_gt1
  have hb_lt_xb : b < lowMarginXB δ σ μ η γ b := by
    rw [lowMarginXB_apply]
    exact lt_add_of_pos_left b (strictMonoOn_fBarFunc hδ hσ hη hημ hμ2η hγ _ hβ).2
  exact ⟨hα_gt1, hβ, hb_lt_xb⟩

/-- Smooth-fit regularity, exact first/second derivatives, and monotonicity helpers for
`lowMarginLowGammaSol` on `(0, \infty)`. -/
theorem lowMarginLowGammaSol_smooth_and_derivs {δ σ μ η γ b : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hημ : η < μ) (hμ2η : μ < 2 * η) (hγ : 0 < γ)
    (hγ1 : γ < gamma1Threshold δ σ μ η) (hE12 : holdsE12 δ σ μ η γ)
    (hb : b ∈ Set.Ioc 0 (lowMarginBMax δ σ μ η γ)) :
    let v := lowMarginLowGammaSol δ σ μ η γ b
    let xb := lowMarginXB δ σ μ η γ b
    let M₂ := lowMarginM2 δ σ μ η γ b
    let Mγ := lowMarginMCoeff δ σ μ η γ M₂
    Continuous v ∧ ContDiffOn ℝ 2 v (Set.Ioi 0) ∧
      (∀ x > 0, deriv v x =
        if x < b then Real.exp (-eqxoParamInv δ σ μ η Mγ x)
        else if x < xb then 1 / fBarInv δ σ μ η γ M₂ (x - b)
        else c32Coeff δ σ μ η γ * lambdaGamma δ σ η γ *
          Real.exp (lambdaGamma δ σ η γ * (x - xb)) + γ / (γ + δ)) ∧
      (∀ x > 0, deriv (deriv v) x =
        if x < b then
          -Real.exp (-eqxoParamInv δ σ μ η Mγ x) /
            deriv (eqxoParam δ σ μ η Mγ) (eqxoParamInv δ σ μ η Mγ x)
        else if x < xb then
          -1 / ((fBarInv δ σ μ η γ M₂ (x - b)) ^ 2 *
            deriv (fBarFunc δ σ μ η γ M₂) (fBarInv δ σ μ η γ M₂ (x - b)))
        else c32Coeff δ σ μ η γ * (lambdaGamma δ σ η γ) ^ 2 *
          Real.exp (lambdaGamma δ σ η γ * (x - xb))) := by
  dsimp only; have hμ := hη.trans hημ
  obtain ⟨_, hβ, hb_lt_xb⟩ := lowMarginLowGammaSol_setup hδ hσ hη hημ hμ2η hγ hγ1 hE12 hb
  set M₂ := lowMarginM2 δ σ μ η γ b; set Mγ := lowMarginMCoeff δ σ μ η γ M₂
  set vAtB := lowMarginLeftBranch δ σ μ η Mγ b; set xb := lowMarginXB δ σ μ η γ b
  have hxb_eq : xb = fBarFunc δ σ μ η γ M₂ (alphaGamma δ σ μ η γ) + b :=
    lowMarginXB_apply δ σ μ η γ b
  obtain ⟨m1, m2, m3⟩ := lowMarginLowGammaSol_match_b hδ hσ hη hημ hμ2η hγ hγ1 hE12 hb
  obtain ⟨n1, n2, n3⟩ :=
    lowMarginMidBranch_match_xb (vAtB := vAtB) (b := b) hδ hσ hη hημ hμ2η hγ hβ
  let f₁ : ℝ → ℝ := lowMarginLeftBranch δ σ μ η Mγ
  let f₂ : ℝ → ℝ := lowMarginMidBranch δ σ μ η γ M₂ vAtB b
  let f₃ : ℝ → ℝ := fun x ↦ c32Coeff δ σ μ η γ * Real.exp (lambdaGamma δ σ η γ * (x - xb)) +
    (γ / (γ + δ)) * (x - b + vAtB + η / (δ + γ))
  let f₁' : ℝ → ℝ := fun x ↦ Real.exp (-eqxoParamInv δ σ μ η Mγ x)
  let f₂' : ℝ → ℝ := fun x ↦ 1 / fBarInv δ σ μ η γ M₂ (x - b)
  let f₃' : ℝ → ℝ := fun x ↦ c32Coeff δ σ μ η γ * lambdaGamma δ σ η γ *
    Real.exp (lambdaGamma δ σ η γ * (x - xb)) + γ / (γ + δ)
  let f₁'' : ℝ → ℝ := fun x ↦ -Real.exp (-eqxoParamInv δ σ μ η Mγ x) /
    deriv (eqxoParam δ σ μ η Mγ) (eqxoParamInv δ σ μ η Mγ x)
  let f₂'' : ℝ → ℝ := fun x ↦ -1 / ((fBarInv δ σ μ η γ M₂ (x - b)) ^ 2 *
    deriv (fBarFunc δ σ μ η γ M₂) (fBarInv δ σ μ η γ M₂ (x - b)))
  let f₃'' : ℝ → ℝ := fun x ↦ c32Coeff δ σ μ η γ * (lambdaGamma δ σ η γ) ^ 2 *
    Real.exp (lambdaGamma δ σ η γ * (x - xb))
  have hdf₁ : ∀ x : ℝ, HasDerivAt f₁ (f₁' x) x :=
    fun x ↦ hasDerivAt_lowMarginLeftBranch hδ hσ hη hημ Mγ x
  have hd2f₁ : ∀ x : ℝ, HasDerivAt f₁' (f₁'' x) x := fun x ↦ by
    have h := hasDerivAt_deriv_lowMarginLeftBranch hδ hσ hη hημ Mγ x
    rw [show deriv (lowMarginLeftBranch δ σ μ η Mγ) = f₁' from
      funext (deriv_lowMarginLeftBranch hδ hσ hη hημ Mγ)] at h; exact h
  have hdf₃ : ∀ x : ℝ, HasDerivAt f₃ (f₃' x) x := fun x ↦ by
    have h1 := (hasDerivAt_exp_sub (lambdaGamma δ σ η γ) xb x).const_mul (c32Coeff δ σ μ η γ)
    have h2 : HasDerivAt (fun t ↦ (γ / (γ + δ)) * (t - b + vAtB + η / (δ + γ)))
        (γ / (γ + δ)) x := by
      simpa using ((((hasDerivAt_id' x).sub_const b).add_const vAtB).add_const
        (η / (δ + γ))).const_mul (γ / (γ + δ))
    exact (h1.add h2).congr_deriv (by dsimp only [f₃']; ring)
  have hd2f₃ : ∀ x : ℝ, HasDerivAt f₃' (f₃'' x) x := fun x ↦ by
    have h1 := (hasDerivAt_exp_sub (lambdaGamma δ σ η γ) xb x).const_mul
      (c32Coeff δ σ μ η γ * lambdaGamma δ σ η γ)
    exact (h1.add_const (γ / (γ + δ))).congr_deriv (by dsimp only [f₃'']; ring)
  have hn1' : f₂ xb = f₃ xb := by
    dsimp only [f₂, f₃]; rw [hxb_eq, n1]; simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
  have hn2' : f₂' xb = f₃' xb := by
    dsimp only [f₂', f₃']; rw [hxb_eq, add_sub_cancel_right,
      fBarInv_top hδ hσ hη hημ hμ2η hγ hβ, n2]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
  have hn3' : f₂'' xb = f₃'' xb := by
    dsimp only [f₂'', f₃'']; rw [hxb_eq, add_sub_cancel_right,
      fBarInv_top hδ hσ hη hημ hμ2η hγ hβ, n3]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
  have hm2' : f₁' b = f₂' b := by
    dsimp only [f₁', f₂']
    rw [sub_self, fBarInv_zero hδ hσ hη hημ hμ2η hγ hβ, m2, one_div, Real.exp_neg, inv_inv]
  have hm3' : f₁'' b = f₂'' b := by
    dsimp only [f₁'', f₂'']; rw [sub_self, fBarInv_zero hδ hσ hη hημ hμ2η hγ hβ]; exact m3
  let g_piece : ℝ → ℝ := fun t ↦ if t < b then f₁ t else if t < xb then f₂ t else f₃ t
  have hv_pos_eq : ∀ x > 0, lowMarginLowGammaSol δ σ μ η γ b x = g_piece x := fun x hx ↦ by
    rw [lowMarginLowGammaSol_apply]; exact ite_eq_right (not_le_of_gt hx)
  have hv_cont : Continuous (lowMarginLowGammaSol δ σ μ η γ b) := by
    have hg_cont : Continuous g_piece := continuous_piecewise_two_knots hb_lt_xb
      (continuous_iff_continuousAt.mpr fun x ↦ (hdf₁ x).continuousAt).continuousOn
      (by rw [hxb_eq]; exact continuousOn_lowMarginMidBranch hδ hσ hη hημ hμ2η hγ hβ)
      (continuous_iff_continuousAt.mpr fun x ↦ (hdf₃ x).continuousAt).continuousOn m1 hn1'
    have hg_0 : g_piece 0 = 0 := by
      dsimp only [g_piece]; rw [ite_eq_left hb.1]; exact lowMarginLeftBranch_zero hδ hσ hη hημ Mγ
    have heq_all : lowMarginLowGammaSol δ σ μ η γ b = fun t ↦ if t ≤ 0 then 0 else g_piece t :=
      funext fun t ↦ rfl
    rw [heq_all, continuous_iff_continuousAt]; intro x
    rcases lt_trichotomy x 0 with hx0 | rfl | hx0
    · exact continuousAt_const.congr (Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hx0)
        fun t ht ↦ (ite_eq_left ht.le).symm)
    · have hL : ContinuousWithinAt (fun t ↦ if t ≤ 0 then 0 else g_piece t) (Set.Iic 0) 0 :=
        continuousWithinAt_const.congr (fun t ht ↦ ite_eq_left ht) (ite_eq_left le_rfl)
      have hR : ContinuousWithinAt (fun t ↦ if t ≤ 0 then 0 else g_piece t) (Set.Ici 0) 0 := by
        refine hg_cont.continuousAt.continuousWithinAt.congr (fun t ht ↦ ?_)
          (by rw [ite_eq_left le_rfl, hg_0])
        rcases eq_or_lt_of_le ht with rfl | hgt
        · rw [ite_eq_left le_rfl, hg_0]
        · rw [ite_eq_right (not_le_of_gt hgt)]
      have hU := hL.union hR; rwa [Set.Iic_union_Ici, continuousWithinAt_univ] at hU
    · exact hg_cont.continuousAt.congr (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx0)
        fun t ht ↦ (ite_eq_right (not_le_of_gt ht)).symm)
  have hf₂_Ici : HasDerivWithinAt f₂ (f₂' b) (Set.Ici b) b := by
    refine (hasDerivWithinAt_lowMarginMidBranch_Ici (β := M₂) (vAtB := vAtB) (b := b)
      hδ hσ hη hημ hμ2η hγ hβ).congr_deriv ?_
    dsimp only [f₂']
    rw [sub_self, fBarInv_zero hδ hσ hη hημ hμ2η hγ hβ, one_div, Real.exp_neg, inv_inv]
  have hf₂_Iic : HasDerivWithinAt f₂ (f₂' xb) (Set.Iic xb) xb := by
    have h := hasDerivWithinAt_lowMarginMidBranch_Iic (β := M₂) (vAtB := vAtB) (b := b)
      hδ hσ hη hημ hμ2η hγ hβ
    dsimp only at h; rw [← hxb_eq] at h
    refine h.congr_deriv ?_
    dsimp only [f₂']
    rw [hxb_eq, add_sub_cancel_right, fBarInv_top hδ hσ hη hημ hμ2η hγ hβ]
  have hv'_has : ∀ x > 0, HasDerivAt (lowMarginLowGammaSol δ σ μ η γ b)
      (if x < b then f₁' x else if x < xb then f₂' x else f₃' x) x := fun x hx ↦ by
    have hg_d := hasDerivAt_piecewise_two_knots_within
      (f₁ := f₁) (f₂ := f₂) (f₃ := f₃) (f₁' := f₁') (f₂' := f₂') (f₃' := f₃')
      hb.1 hb_lt_xb (fun t _ ↦ hdf₁ t) (hdf₁ b).hasDerivWithinAt hf₂_Ici
      (fun t ht ↦ hasDerivAt_lowMarginMidBranch (β := M₂) (vAtB := vAtB) (b := b)
        hδ hσ hη hημ hμ2η hγ hβ (by rwa [← hxb_eq]))
      hf₂_Iic (hdf₃ xb).hasDerivWithinAt (fun t _ ↦ hdf₃ t) m1 hn1' hm2' hn2' hx
    refine hg_d.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht; exact hv_pos_eq t ht
  have hf₂'_Ici : HasDerivWithinAt f₂' (f₂'' b) (Set.Ici b) b := by
    refine (hasDerivWithinAt_inv_fBarInv_Ici (β := M₂) (b := b)
      hδ hσ hη hημ hμ2η hγ hβ).congr_deriv ?_
    dsimp only [f₂'']; rw [sub_self, fBarInv_zero hδ hσ hη hημ hμ2η hγ hβ]
  have hf₂'_Iic : HasDerivWithinAt f₂' (f₂'' xb) (Set.Iic xb) xb := by
    have h := hasDerivWithinAt_inv_fBarInv_Iic (β := M₂) (b := b) hδ hσ hη hημ hμ2η hγ hβ
    dsimp only at h; rw [← hxb_eq] at h
    refine h.congr_deriv ?_
    dsimp only [f₂'']
    rw [hxb_eq, add_sub_cancel_right, fBarInv_top hδ hσ hη hημ hμ2η hγ hβ]
  have hv''_has : ∀ x > 0, HasDerivAt
      (fun t ↦ if t < b then f₁' t else if t < xb then f₂' t else f₃' t)
      (if x < b then f₁'' x else if x < xb then f₂'' x else f₃'' x) x := fun x hx ↦
    hasDerivAt_piecewise_two_knots_within
      (f₁ := f₁') (f₂ := f₂') (f₃ := f₃') (f₁' := f₁'') (f₂' := f₂'') (f₃' := f₃'')
      hb.1 hb_lt_xb (fun t _ ↦ hd2f₁ t) (hd2f₁ b).hasDerivWithinAt hf₂'_Ici
      (fun t ht ↦ hasDerivAt_inv_fBarInv (β := M₂) (b := b)
        hδ hσ hη hημ hμ2η hγ hβ (by rwa [← hxb_eq]))
      hf₂'_Iic (hd2f₃ xb).hasDerivWithinAt (fun t _ ↦ hd2f₃ t) hm2' hn2' hm3' hn3' hx
  have hf₁''_cont : ContinuousOn f₁'' (Set.Ioi 0) := by
    refine Continuous.continuousOn ?_
    have hc := continuous_eqxoParamInv hδ hσ hη hημ Mγ
    have hd_cont : Continuous (fun z ↦ deriv (eqxoParam δ σ μ η Mγ) z) := by
      rw [show (fun z ↦ deriv (eqxoParam δ σ μ η Mγ) z) = _ from
        funext (deriv_eqxoParam δ σ μ η Mγ)]; fun_prop
    exact (Real.continuous_exp.comp hc.neg).neg.div (hd_cont.comp hc)
      fun _ ↦ (deriv_eqxoParam_pos hδ hσ hη hημ Mγ _).ne'
  have hv''_cont : ContinuousOn
      (fun t ↦ if t < b then f₁'' t else if t < xb then f₂'' t else f₃'' t) (Set.Ioi 0) :=
    continuousOn_Ioi_piecewise_two_knots (f₁ := f₁'') (f₂ := f₂'') (f₃ := f₃'') hb.1 hb_lt_xb
      (hf₁''_cont.mono Set.Ioo_subset_Ioi_self)
      ((hf₁''_cont b hb.1).continuousAt (isOpen_Ioi.mem_nhds hb.1)).continuousWithinAt
      (by
        rw [hxb_eq]
        exact continuousOn_lowMarginMidBranch_deriv2 hδ hσ hη hημ hμ2η hγ (β := M₂) (b := b) hβ)
      (by fun_prop) hm3' hn3'
  exact ⟨hv_cont, contDiffOn_Ioi_of_hasDerivAt hv'_has hv''_has hv''_cont,
    fun x hx ↦ (hv'_has x hx).deriv, fun x hx ↦ deriv2_eq_on_Ioi hv'_has hv''_has hx⟩

/-- **Proposition 3.9 (`pr3`)**: For `\eta < \mu < 2\eta`, `\gamma \in (0, \gamma_1)` satisfying
`\eqref{e12}`, and `b \in (0, \bar{b}_{\max}]`, `lowMarginLowGammaSol δ σ μ η γ b` is `C^2` on
`(0, \infty)`, continuous on `[0, \infty)`, strictly increasing on `(0, \infty)`, and solves the
fixed-barrier NLPDS `\eqref{nc4}`–`\eqref{nc6}` with `x_b = lowMarginXB δ σ μ η γ b`. -/
theorem pr3 {δ σ μ η γ b : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η < μ)
    (hμ2η : μ < 2 * η) (hγ : 0 < γ) (hγ1 : γ < gamma1Threshold δ σ μ η)
    (hE12 : holdsE12 δ σ μ η γ) (hb : b ∈ Set.Ioc 0 (lowMarginBMax δ σ μ η γ)) :
    let v := lowMarginLowGammaSol δ σ μ η γ b
    ContDiffOn ℝ 2 v (Set.Ioi 0) ∧ ContinuousOn v (Set.Ici 0) ∧ StrictMonoOn v (Set.Ioi 0) ∧
      isNlpdsSolution δ σ μ η γ v (lowMarginXB δ σ μ η γ b) b := by
  dsimp only; have hμ := hη.trans hημ
  obtain ⟨hα_gt1, hβ, hb_lt_xb⟩ := lowMarginLowGammaSol_setup hδ hσ hη hημ hμ2η hγ hγ1 hE12 hb
  set M₂ := lowMarginM2 δ σ μ η γ b; set Mγ := lowMarginMCoeff δ σ μ η γ M₂
  set xb := lowMarginXB δ σ μ η γ b
  have hxb_eq : xb = fBarFunc δ σ μ η γ M₂ (alphaGamma δ σ μ η γ) + b :=
    lowMarginXB_apply δ σ μ η γ b
  obtain ⟨hv_cont, hv_c2, hdv, hd2v⟩ :=
    lowMarginLowGammaSol_smooth_and_derivs hδ hσ hη hημ hμ2η hγ hγ1 hE12 hb
  obtain ⟨m1, _, _⟩ := lowMarginLowGammaSol_match_b hδ hσ hη hημ hμ2η hγ hγ1 hE12 hb
  have hv_mono : StrictMonoOn (lowMarginLowGammaSol δ σ μ η γ b) (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hv_cont.continuousOn fun x hx ↦ ?_
    rw [interior_Ioi] at hx; rw [hdv x hx]
    split_ifs with h1 h2
    · exact Real.exp_pos _
    · have hx' : x - b ∈ Set.Icc 0 (fBarFunc δ σ μ η γ M₂ (alphaGamma δ σ μ η γ)) :=
        ⟨sub_nonneg.mpr (not_lt.mp h1), by rw [lowMarginXB_apply] at h2; linarith⟩
      exact one_div_pos.mpr
        ((Real.exp_pos (-M₂)).trans_le (fBarInv_spec hδ hσ hη hημ hγ hβ hx').1.1)
    · have hc32 := c32Coeff_neg hσ hμ (zero_lt_one.trans hα_gt1)
        (lambdaGamma_neg hδ.le hσ hη hγ).ne
      have ht1 : 0 < c32Coeff δ σ μ η γ * lambdaGamma δ σ η γ *
          Real.exp (lambdaGamma δ σ η γ * (x - xb)) :=
        mul_pos (mul_pos_of_neg_of_neg hc32 (lambdaGamma_neg hδ.le hσ hη hγ)) (Real.exp_pos _)
      linarith [show 0 < γ / (γ + δ) by positivity]
  have hv0 : lowMarginLowGammaSol δ σ μ η γ b 0 = 0 := by
    rw [lowMarginLowGammaSol_apply, ite_eq_left le_rfl]
  have hvb : lowMarginLowGammaSol δ σ μ η γ b b = lowMarginLeftBranch δ σ μ η Mγ b := by
    rw [lowMarginLowGammaSol_apply, ite_eq_right (not_le_of_gt hb.1), ite_eq_right (lt_irrefl b),
      ite_eq_left hb_lt_xb, ← m1]
  refine ⟨hv_c2, hv_cont.continuousOn, hv_mono, hv0, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hx0 : 0 < x := hx.1; rw [hdv x hx0, hd2v x hx0]
    rcases lt_trichotomy x b with hxb | hxeq | hbx
    · rw [ite_eq_left hxb, ite_eq_left hxb, ite_eq_right (not_lt_of_gt hxb), add_zero]
      have hode := lowMarginLeftBranch_ode hδ hσ hη hημ Mγ x
      rw [deriv_lowMarginLeftBranch hδ hσ hη hημ, deriv2_lowMarginLeftBranch hδ hσ hη hημ] at hode
      have hsol_eq : lowMarginLowGammaSol δ σ μ η γ b x = lowMarginLeftBranch δ σ μ η Mγ x := by
        rw [lowMarginLowGammaSol_apply, ite_eq_right (not_le_of_gt hx0), ite_eq_left hxb]
      rwa [hsol_eq]
    · rw [hxeq, ite_eq_right (lt_irrefl b), ite_eq_left hb_lt_xb, ite_eq_right (lt_irrefl b),
        ite_eq_left hb_lt_xb, ite_eq_right (lt_irrefl b), add_zero]
      obtain ⟨_, hm2, hm3⟩ := lowMarginLowGammaSol_match_b hδ hσ hη hημ hμ2η hγ hγ1 hE12 hb
      have hbm : fBarInv δ σ μ η γ M₂ (b - b) = Real.exp (-M₂) := by
        rw [sub_self]; exact fBarInv_zero hδ hσ hη hημ hμ2η hγ hβ
      rw [hbm, show 1 / Real.exp (-M₂) = Real.exp M₂ by rw [one_div, Real.exp_neg, inv_inv],
        hvb, ← hm2, ← hm3]
      have hode := lowMarginLeftBranch_ode hδ hσ hη hημ Mγ b
      rwa [deriv_lowMarginLeftBranch hδ hσ hη hημ, deriv2_lowMarginLeftBranch hδ hσ hη hημ] at hode
    · have hx_ioo : x ∈ Set.Ioo b (fBarFunc δ σ μ η γ M₂ (alphaGamma δ σ μ η γ) + b) :=
        ⟨hbx, by rw [← hxb_eq]; exact hx.2⟩
      rw [ite_eq_right (not_lt_of_gt hbx), ite_eq_left hx.2,
        ite_eq_right (not_lt_of_gt hbx), ite_eq_left hx.2, ite_eq_left hbx, hvb]
      have hsol_eq : lowMarginLowGammaSol δ σ μ η γ b x =
          lowMarginMidBranch δ σ μ η γ M₂ (lowMarginLeftBranch δ σ μ η Mγ b) b x := by
        rw [lowMarginLowGammaSol_apply, ite_eq_right (not_le_of_gt hx0),
          ite_eq_right (not_lt_of_gt hbx), ite_eq_left hx.2]
      rw [hsol_eq]; exact lowMarginMidBranch_ode hδ hσ hη hημ hμ2η hγ hβ hx_ioo
  · have hx_xb : xb < x := hx; have hx_b : b < x := hb_lt_xb.trans hx_xb
    have hx0 : 0 < x := hb.1.trans hx_b
    rw [hdv x hx0, hd2v x hx0, ite_eq_right (not_lt_of_gt hx_b),
      ite_eq_right (not_lt_of_gt hx_xb), ite_eq_right (not_lt_of_gt hx_b),
      ite_eq_right (not_lt_of_gt hx_xb), ite_eq_left hx_b, hvb]
    have hsol_eq : lowMarginLowGammaSol δ σ μ η γ b x =
        c32Coeff δ σ μ η γ * Real.exp (lambdaGamma δ σ η γ * (x - xb)) +
          (γ / (γ + δ)) * (x - b + lowMarginLeftBranch δ σ μ η Mγ b + η / (δ + γ)) := by
      rw [lowMarginLowGammaSol_apply, ite_eq_right (not_le_of_gt hx0),
        ite_eq_right (not_lt_of_gt hx_b), ite_eq_right (not_lt_of_gt hx_xb)]
    rw [hsol_eq]; exact lowMarginRightBranch_ode hδ hσ hγ x

/-- **Remark (`\eqref{equ11.2}`, lines 696–702)**: `lowMarginLowGammaSol` is strictly concave on
`(0, \infty)`, satisfies `\eqref{c5.2}` on `(0, b)` and `\eqref{equ11.2}` on `(b, x_b)` in both
`\eqxt` and `\bar{f}_{M_2}^{-1}` coordinates, has decreasing `v' / v''` on `(0, \infty)`, and
satisfies `optimalRetentionFeedback < 1` on `(0, x_b)` and `= 1` on `[x_b, \infty)`. -/
theorem rem_equ11_2 {δ σ μ η γ b : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η < μ)
    (hμ2η : μ < 2 * η) (hγ : 0 < γ) (hγ1 : γ < gamma1Threshold δ σ μ η)
    (hE12 : holdsE12 δ σ μ η γ) (hb : b ∈ Set.Ioc 0 (lowMarginBMax δ σ μ η γ)) :
    let v := lowMarginLowGammaSol δ σ μ η γ b
    let xb := lowMarginXB δ σ μ η γ b
    let M₂ := lowMarginM2 δ σ μ η γ b
    (∀ x > 0, deriv (deriv v) x < 0) ∧
      (∀ x ∈ Set.Ioo 0 b,
        deriv v x = Real.exp (-lowMarginEqxo2Inv δ σ μ η γ b x) ∧
        deriv (deriv v) x = -Real.exp (-lowMarginEqxo2Inv δ σ μ η γ b x) /
          deriv (lowMarginEqxo2 δ σ μ η γ b) (lowMarginEqxo2Inv δ σ μ η γ b x)) ∧
      (∀ x ∈ Set.Ioo b xb,
        deriv v x = Real.exp (-lowMarginEqxtInv δ σ μ η γ b x) ∧
        deriv (deriv v) x = -Real.exp (-lowMarginEqxtInv δ σ μ η γ b x) /
          deriv (lowMarginEqxt δ σ μ η γ b) (lowMarginEqxtInv δ σ μ η γ b x) ∧
        deriv v x = (fBarInv δ σ μ η γ M₂ (x - b))⁻¹ ∧
        deriv (deriv v) x = -1 / ((fBarInv δ σ μ η γ M₂ (x - b)) ^ 2 *
          deriv (fBarFunc δ σ μ η γ M₂) (fBarInv δ σ μ η γ M₂ (x - b)))) ∧
      AntitoneOn (fun x ↦ deriv v x / deriv (deriv v) x) (Set.Ioi 0) ∧
      (∀ x ∈ Set.Ioo 0 xb, -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x) < 1) ∧
      -μ * deriv v xb / (σ ^ 2 * deriv (deriv v) xb) = 1 ∧
      (∀ x ∈ Set.Ioo 0 xb, optimalRetentionFeedback σ μ v xb x < 1) ∧
      (∀ x ≥ xb, optimalRetentionFeedback σ μ v xb x = 1) := by
  dsimp only; have hμ := hη.trans hημ
  obtain ⟨hα_gt1, hβ, hb_lt_xb⟩ := lowMarginLowGammaSol_setup hδ hσ hη hημ hμ2η hγ hγ1 hE12 hb
  set M₂ := lowMarginM2 δ σ μ η γ b; set Mγ := lowMarginMCoeff δ σ μ η γ M₂
  set xb := lowMarginXB δ σ μ η γ b; set v := lowMarginLowGammaSol δ σ μ η γ b
  have hxb_eq : xb = fBarFunc δ σ μ η γ M₂ (alphaGamma δ σ μ η γ) + b :=
    lowMarginXB_apply δ σ μ η γ b
  obtain ⟨_, _, hdv, hd2v⟩ :=
    lowMarginLowGammaSol_smooth_and_derivs hδ hσ hη hημ hμ2η hγ hγ1 hE12 hb
  have hv_conc2 : ∀ x > 0, deriv (deriv v) x < 0 := fun x hx ↦ by
    rw [hd2v x hx]
    split_ifs with h1 h2
    · exact div_neg_of_neg_of_pos (neg_neg_of_pos (Real.exp_pos _))
        (deriv_eqxoParam_pos hδ hσ hη hημ Mγ _)
    · have hx' : x - b ∈ Set.Icc 0 (fBarFunc δ σ μ η γ M₂ (alphaGamma δ σ μ η γ)) :=
        ⟨sub_nonneg.mpr (not_lt.mp h1), by rw [lowMarginXB_apply] at h2; linarith⟩
      have hy_mem := (fBarInv_spec hδ hσ hη hημ hγ hβ hx').1
      exact div_neg_of_neg_of_pos (by linarith) (mul_pos
        (sq_pos_of_pos ((Real.exp_pos (-M₂)).trans_le hy_mem.1))
        (deriv_fBarFunc_pos hδ hσ hη hημ hμ2η hγ M₂ hy_mem))
    · have hc32 := c32Coeff_neg hσ hμ (zero_lt_one.trans hα_gt1)
        (lambdaGamma_neg hδ.le hσ hη hγ).ne
      exact mul_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos hc32 (sq_pos_of_neg (lambdaGamma_neg hδ.le hσ hη hγ)))
        (Real.exp_pos _)
  have hleft : ∀ x ∈ Set.Ioo 0 b,
      deriv v x = Real.exp (-lowMarginEqxo2Inv δ σ μ η γ b x) ∧
      deriv (deriv v) x = -Real.exp (-lowMarginEqxo2Inv δ σ μ η γ b x) /
        deriv (lowMarginEqxo2 δ σ μ η γ b) (lowMarginEqxo2Inv δ σ μ η γ b x) := fun x hx ↦ by
    dsimp only [lowMarginEqxo2, lowMarginEqxo2Inv]
    rw [hdv x hx.1, hd2v x hx.1, ite_eq_left hx.2, ite_eq_left hx.2]; exact ⟨rfl, rfl⟩
  have hmid : ∀ x ∈ Set.Ioo b xb,
      deriv v x = Real.exp (-lowMarginEqxtInv δ σ μ η γ b x) ∧
      deriv (deriv v) x = -Real.exp (-lowMarginEqxtInv δ σ μ η γ b x) /
        deriv (lowMarginEqxt δ σ μ η γ b) (lowMarginEqxtInv δ σ μ η γ b x) ∧
      deriv v x = (fBarInv δ σ μ η γ M₂ (x - b))⁻¹ ∧
      deriv (deriv v) x = -1 / ((fBarInv δ σ μ η γ M₂ (x - b)) ^ 2 *
        deriv (fBarFunc δ σ μ η γ M₂) (fBarInv δ σ μ η γ M₂ (x - b))) := fun x hx ↦ by
    have hx0 : 0 < x := hb.1.trans hx.1
    have hx_icc : x ∈ Set.Icc b (fBarFunc δ σ μ η γ M₂ (alphaGamma δ σ μ η γ) + b) :=
      ⟨hx.1.le, by rw [← hxb_eq]; exact hx.2.le⟩
    have hy_pos : 0 < fBarInv δ σ μ η γ M₂ (x - b) :=
      (Real.exp_pos (-M₂)).trans_le (fBarInv_spec hδ hσ hη hημ hγ hβ
        ⟨sub_nonneg.mpr hx.1.le, by linarith [hx_icc.2]⟩).1.1
    have hexp_eq : Real.exp (lowMarginEqxtInv δ σ μ η γ b x) = fBarInv δ σ μ η γ M₂ (x - b) := by
      rw [lowMarginEqxtInv_apply]; exact exp_lowMarginEqxtParamInv hδ hσ hη hημ hγ hβ hx_icc
    have hdv_eq : deriv v x = (fBarInv δ σ μ η γ M₂ (x - b))⁻¹ := by
      rw [hdv x hx0, ite_eq_right (not_lt_of_gt hx.1), ite_eq_left hx.2, one_div]
    have hd2v_eq : deriv (deriv v) x = -1 / ((fBarInv δ σ μ η γ M₂ (x - b)) ^ 2 *
        deriv (fBarFunc δ σ μ η γ M₂) (fBarInv δ σ μ η γ M₂ (x - b))) := by
      rw [hd2v x hx0, ite_eq_right (not_lt_of_gt hx.1), ite_eq_left hx.2]
    refine ⟨by rw [hdv_eq, Real.exp_neg, hexp_eq], ?_, hdv_eq, hd2v_eq⟩
    rw [hd2v_eq, Real.exp_neg, hexp_eq, lowMarginEqxt_def,
      deriv_lowMarginEqxtParam hδ hσ hμ hγ M₂ b, hexp_eq]
    have hfd_ne := (deriv_fBarFunc_pos hδ hσ hη hημ hμ2η hγ M₂
      (fBarInv_spec hδ hσ hη hημ hγ hβ ⟨sub_nonneg.mpr hx.1.le, by linarith [hx_icc.2]⟩).1).ne'
    field_simp [hy_pos.ne', hfd_ne]
  have hq_1 : StrictAntiOn (fun x ↦ deriv v x / deriv (deriv v) x) (Set.Ioc 0 b) := by
    obtain ⟨_, hm2, hm3⟩ := lowMarginLowGammaSol_match_b hδ hσ hη hημ hμ2η hγ hγ1 hE12 hb
    have hval : ∀ x ∈ Set.Ioc 0 b, deriv v x / deriv (deriv v) x =
        -deriv (eqxoParam δ σ μ η Mγ) (eqxoParamInv δ σ μ η Mγ x) := fun x hx ↦ by
      rcases eq_or_lt_of_le hx.2 with hxeq | hlt
      · rw [hxeq, hdv b hb.1, hd2v b hb.1, ite_eq_right (lt_irrefl b), ite_eq_left hb_lt_xb,
          ite_eq_right (lt_irrefl b), ite_eq_left hb_lt_xb,
          sub_self, fBarInv_zero hδ hσ hη hημ hμ2η hγ hβ,
          show 1 / Real.exp (-M₂) = Real.exp M₂ by rw [one_div, Real.exp_neg, inv_inv],
          ← hm2, ← hm3]
        dsimp only [Mγ, M₂]
        field_simp [Real.exp_ne_zero _, (deriv_eqxoParam_pos hδ hσ hη hημ
          (lowMarginMCoeff δ σ μ η γ (lowMarginM2 δ σ μ η γ b)) _).ne']
      · rw [(hleft x ⟨hx.1, hlt⟩).1, (hleft x ⟨hx.1, hlt⟩).2,
          lowMarginEqxo2_def, lowMarginEqxo2Inv_def]
        dsimp only [Mγ, M₂]
        field_simp [Real.exp_ne_zero _, (deriv_eqxoParam_pos hδ hσ hη hημ _ _).ne']
    intro x₁ hx₁ x₂ hx₂ hlt
    dsimp only; rw [hval x₁ hx₁, hval x₂ hx₂, neg_lt_neg_iff, deriv_eqxoParam, deriv_eqxoParam]
    have hηb := etaBar_pos hσ hμ; have hz := strictMono_eqxoParamInv hδ hσ hη hημ Mγ hlt
    refine mul_lt_mul_of_pos_left (add_lt_add_left (mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (by linarith) (by positivity)))
      (mul_pos hδ hηb)) 1) (c21Coeff_pos hδ hσ hη hημ)
  have hq_2 : StrictAntiOn (fun x ↦ deriv v x / deriv (deriv v) x) (Set.Icc b xb) := by
    obtain ⟨_, n2, n3⟩ := lowMarginMidBranch_match_xb (vAtB := lowMarginLeftBranch δ σ μ η Mγ b)
      (b := b) hδ hσ hη hημ hμ2η hγ hβ
    have hval : ∀ x ∈ Set.Icc b xb, deriv v x / deriv (deriv v) x =
        (1 / fBarInv δ σ μ η γ M₂ (x - b)) / (-1 / ((fBarInv δ σ μ η γ M₂ (x - b)) ^ 2 *
          deriv (fBarFunc δ σ μ η γ M₂) (fBarInv δ σ μ η γ M₂ (x - b)))) := fun x hx ↦ by
      have hx0 : 0 < x := hb.1.trans_le hx.1
      rcases eq_or_lt_of_le hx.2 with hxeq | hlt
      · have hxb0 : 0 < xb := hxeq ▸ hx0
        rw [hxeq, hdv xb hxb0, hd2v xb hxb0, ite_eq_right (not_lt_of_gt hb_lt_xb),
          ite_eq_right (lt_irrefl xb), ite_eq_right (not_lt_of_gt hb_lt_xb),
          ite_eq_right (lt_irrefl xb),
          show xb - b = fBarFunc δ σ μ η γ M₂ (alphaGamma δ σ μ η γ) by rw [hxb_eq]; ring,
          fBarInv_top hδ hσ hη hημ hμ2η hγ hβ, n2, n3,
          show xb - lowMarginXB δ σ μ η γ b = 0 from sub_self _]
        simp only [mul_zero, Real.exp_zero, mul_one]
      · rw [hdv x hx0, hd2v x hx0, ite_eq_right (not_lt_of_ge hx.1), ite_eq_left hlt,
          ite_eq_right (not_lt_of_ge hx.1), ite_eq_left hlt]
    intro x₁ hx₁ x₂ hx₂ hlt; dsimp only; rw [hval x₁ hx₁, hval x₂ hx₂]
    exact strictAntiOn_lowMarginMidBranch_ratio hδ hσ hη hημ hμ2η hγ hβ
      ⟨hx₁.1, hxb_eq ▸ hx₁.2⟩ ⟨hx₂.1, hxb_eq ▸ hx₂.2⟩ hlt
  have hq_3 : StrictAntiOn (fun x ↦ deriv v x / deriv (deriv v) x) (Set.Ici xb) := by
    have hval : ∀ x ≥ xb, deriv v x / deriv (deriv v) x =
        (c32Coeff δ σ μ η γ * lambdaGamma δ σ η γ * Real.exp (lambdaGamma δ σ η γ * (x - xb)) +
            γ / (γ + δ)) / (c32Coeff δ σ μ η γ * (lambdaGamma δ σ η γ) ^ 2 *
          Real.exp (lambdaGamma δ σ η γ * (x - xb))) := fun x hx ↦ by
      have hx0 : 0 < x := hb.1.trans (hb_lt_xb.trans_le hx)
      rw [hdv x hx0, hd2v x hx0, ite_eq_right (not_lt_of_gt (hb_lt_xb.trans_le hx)),
        ite_eq_right (not_lt_of_ge hx), ite_eq_right (not_lt_of_gt (hb_lt_xb.trans_le hx)),
        ite_eq_right (not_lt_of_ge hx)]
    intro x₁ hx₁ x₂ hx₂ hlt; dsimp only; rw [hval x₁ hx₁, hval x₂ hx₂]
    exact strictAntiOn_lowMarginRight_ratio hδ hσ hη hμ hγ (zero_lt_one.trans hα_gt1) xb
      hx₁ hx₂ hlt
  have hq_strictAnti := strictAntiOn_Ioi_of_three_closed hb.1 hb_lt_xb hq_1 hq_2 hq_3
  have hxb_pos : 0 < xb := hb.1.trans hb_lt_xb
  have hrat_at_xb : -μ * deriv v xb / (σ ^ 2 * deriv (deriv v) xb) = 1 := by
    obtain ⟨_, n2, n3⟩ := lowMarginMidBranch_match_xb (vAtB := lowMarginLeftBranch δ σ μ η Mγ b)
      (b := b) hδ hσ hη hημ hμ2η hγ hβ
    rw [hdv xb hxb_pos, hd2v xb hxb_pos, ite_eq_right (not_lt_of_gt hb_lt_xb),
      ite_eq_right (lt_irrefl xb), ite_eq_right (not_lt_of_gt hb_lt_xb),
      ite_eq_right (lt_irrefl xb), show xb - lowMarginXB δ σ μ η γ b = 0 from sub_self _]
    simp only [mul_zero, Real.exp_zero, mul_one]
    rw [← n2, ← n3, lowMarginMidBranch_ratio_eq hσ hμ M₂ (alphaGamma δ σ μ η γ)
      (zero_lt_one.trans hα_gt1).ne'
      (deriv_fBarFunc_pos hδ hσ hη hημ hμ2η hγ M₂ ⟨hβ.le, le_rfl⟩).ne',
      lowMarginF5_alphaGamma hδ hσ hη hημ hμ2η hγ M₂]
  have hrat_lt : ∀ x ∈ Set.Ioo 0 xb, -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x) < 1 := by
    intro x hx; have hq_lt := hq_strictAnti hx.1 hxb_pos hx.2
    have hneg : -μ / σ ^ 2 < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hμ) (sq_pos_of_pos hσ)
    have hmul := mul_lt_mul_of_neg_left hq_lt hneg
    linarith [show (-μ / σ ^ 2) * (deriv v xb / deriv (deriv v) xb) = 1 by rw [← hrat_at_xb]; ring,
      show (-μ / σ ^ 2) * (deriv v x / deriv (deriv v) x) =
        -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x) by ring]
  exact ⟨hv_conc2, hleft, hmid, hq_strictAnti.antitoneOn, hrat_lt, hrat_at_xb,
    fun x hx ↦ by rw [optimalRetentionFeedback_def, ite_eq_left hx.2]; exact hrat_lt x hx,
    fun x hx ↦ by rw [optimalRetentionFeedback_def, ite_eq_right (not_lt_of_ge hx)]⟩

end Papers.arxiv_2312_17131

end
