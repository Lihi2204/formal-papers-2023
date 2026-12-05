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
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Non-Cheap Reinsurance Solution in the High-Margin Regime

This module formalizes Subsection 3.1.1 (the non-cheap reinsurance case with high safety loading
`\mu \ge 2\eta`) of Kelbert, Moreno-Franco, and Pogorelov, *Optimal Risk Policies and Periodic
Dividend Strategies for an Insurance Company* (`arXiv:2312.17131v1`), under standard Lean axioms.

## Main declarations

* `thetaPos`, `thetaNeg`, `lambdaGamma`, `thetaPos_quad_eq`, `thetaNeg_quad_eq`,
  `lambdaGamma_quad_eq`, `thetaPos_pos`, `thetaNeg_neg`, `lambdaGamma_lt_thetaNeg`,
  `lambdaGamma_neg`, `thetaPos_add_thetaNeg`, `thetaPos_mul_thetaNeg`: characteristic roots of the
  homogenous and dividend-regime second-order linear differential equations and their Vieta and sign
  properties.
* `h1Func`, `c11Coeff`, `c12Coeff`, `c11Coeff_denom_pos`, `c11Coeff_pos`, `highMarginSol`, `pr1`:
  explicit `C^2` piecewise solution `v_{\gamma, b}` to the fixed-barrier nonlinear partial
  differential system for any `b > 0`.
* `g1Func`, `l1`, `exists_unique_g1Func_eq`, `f1Func`, `f1Func_eq`, `gamma0Threshold`, `l2`,
  `highMarginBarrier`, `highMarginBarrier_pos`, `g1Func_highMarginBarrier`,
  `highMarginBarrier_unique`: monotonicity and boundary asymptotics of the smooth-fit auxiliary
  functions `g_1` and `f_1`, threshold `\gamma_0`, and unique optimal barrier `b_\gamma > 0`.
* `highMarginZeroBarrierSol`, `T1_high`, `T1_low`, `T1`: explicit `C^2`, strictly increasing,
  strictly concave solutions to the Hamilton--Jacobi--Bellman equation for `\gamma > \gamma_0`
  and `0 < \gamma \le \gamma_0`, with zero retention threshold `x_\gamma = 0` and optimal dividend
  barrier `b_\gamma`.

## Source correspondence

* `OPR_one_barrier_claims_12_12_23.tex`: Sub-subsection
  `\subsubsection{The case $\boldsymbol{\mu\geq2\eta}$}` (lines 388–507) and Appendix
  `\ref{proof1}` (lines 1095–1173), covering Propositions `\ref{pr1}`, `\ref{T1}` and Lemmas
  `\ref{l1}`, `\ref{l2}`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2312_17131

/-! ### Part 1: Characteristic Roots and Algebraic Identities -/

section CharacteristicRoots

/-- Positive characteristic root `\theta_+ > 0` of `(1/2) \sigma^2 r^2 + \eta r - \delta = 0`. -/
def thetaPos (δ σ η : ℝ) : ℝ :=
  (-η + Real.sqrt (η ^ 2 + 2 * σ ^ 2 * δ)) / σ ^ 2

/-- Definitional unfolding lemma for `thetaPos`. -/
theorem thetaPos_def (δ σ η : ℝ) :
    thetaPos δ σ η = (-η + Real.sqrt (η ^ 2 + 2 * σ ^ 2 * δ)) / σ ^ 2 := rfl

/-- Negative characteristic root `\theta_- < 0` of `(1/2) \sigma^2 r^2 + \eta r - \delta = 0`. -/
def thetaNeg (δ σ η : ℝ) : ℝ :=
  (-η - Real.sqrt (η ^ 2 + 2 * σ ^ 2 * δ)) / σ ^ 2

/-- Definitional unfolding lemma for `thetaNeg`. -/
theorem thetaNeg_def (δ σ η : ℝ) :
    thetaNeg δ σ η = (-η - Real.sqrt (η ^ 2 + 2 * σ ^ 2 * δ)) / σ ^ 2 := rfl

/-- Negative characteristic root `\lambda_\gamma < 0` of
`(1/2) \sigma^2 r^2 + \eta r - (\delta + \gamma) = 0`. -/
def lambdaGamma (δ σ η γ : ℝ) : ℝ :=
  (-η - Real.sqrt (η ^ 2 + 2 * σ ^ 2 * (δ + γ))) / σ ^ 2

/-- Definitional unfolding lemma for `lambdaGamma`. -/
theorem lambdaGamma_def (δ σ η γ : ℝ) :
    lambdaGamma δ σ η γ = (-η - Real.sqrt (η ^ 2 + 2 * σ ^ 2 * (δ + γ))) / σ ^ 2 := rfl

private lemma quad_root_eq (σ η c s : ℝ) (hσ : σ ≠ 0)
    (hs : s ^ 2 = η ^ 2 + 2 * σ ^ 2 * c) :
    (1 / 2) * σ ^ 2 * ((-η + s) / σ ^ 2) ^ 2 + η * ((-η + s) / σ ^ 2) - c = 0 := by
  have h1 : (1 / 2) * σ ^ 2 * ((-η + s) / σ ^ 2) ^ 2 + η * ((-η + s) / σ ^ 2) - c =
      (s ^ 2 - (η ^ 2 + 2 * σ ^ 2 * c)) / (2 * σ ^ 2) := by
    field_simp [hσ]
    ring
  rw [h1, hs, sub_self, zero_div]

/-- `thetaPos` satisfies `(1/2) \sigma^2 r^2 + \eta r - \delta = 0`. -/
theorem thetaPos_quad_eq {δ σ η : ℝ} (hδ : 0 ≤ δ) (hσ : σ ≠ 0) :
    (1 / 2) * σ ^ 2 * (thetaPos δ σ η) ^ 2 + η * thetaPos δ σ η - δ = 0 := by
  rw [thetaPos_def]
  refine quad_root_eq σ η δ (Real.sqrt (η ^ 2 + 2 * σ ^ 2 * δ)) hσ ?_
  exact Real.sq_sqrt (by positivity)

/-- `thetaNeg` satisfies `(1/2) \sigma^2 r^2 + \eta r - \delta = 0`. -/
theorem thetaNeg_quad_eq {δ σ η : ℝ} (hδ : 0 ≤ δ) (hσ : σ ≠ 0) :
    (1 / 2) * σ ^ 2 * (thetaNeg δ σ η) ^ 2 + η * thetaNeg δ σ η - δ = 0 := by
  have h_eq : thetaNeg δ σ η = (-η + -Real.sqrt (η ^ 2 + 2 * σ ^ 2 * δ)) / σ ^ 2 := by
    rw [thetaNeg_def]
    ring
  rw [h_eq]
  refine quad_root_eq σ η δ (-Real.sqrt (η ^ 2 + 2 * σ ^ 2 * δ)) hσ ?_
  rw [neg_sq]
  exact Real.sq_sqrt (by positivity)

/-- `lambdaGamma` satisfies `(1/2) \sigma^2 r^2 + \eta r - (\delta + \gamma) = 0`. -/
theorem lambdaGamma_quad_eq {δ σ η γ : ℝ} (hδγ : 0 ≤ δ + γ) (hσ : σ ≠ 0) :
    (1 / 2) * σ ^ 2 * (lambdaGamma δ σ η γ) ^ 2 + η * lambdaGamma δ σ η γ - (δ + γ) = 0 := by
  have h_eq : lambdaGamma δ σ η γ =
      (-η + -Real.sqrt (η ^ 2 + 2 * σ ^ 2 * (δ + γ))) / σ ^ 2 := by
    rw [lambdaGamma_def]
    ring
  rw [h_eq]
  refine quad_root_eq σ η (δ + γ) (-Real.sqrt (η ^ 2 + 2 * σ ^ 2 * (δ + γ))) hσ ?_
  rw [neg_sq]
  exact Real.sq_sqrt (add_nonneg (sq_nonneg η) (mul_nonneg (by positivity) hδγ))

/-- The positive characteristic root `\theta_+` is strictly positive whenever `\delta > 0` and
`\sigma > 0`. -/
theorem thetaPos_pos {δ σ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) :
    0 < thetaPos δ σ η := by
  rw [thetaPos_def]
  refine div_pos ?_ (sq_pos_of_pos hσ)
  rcases le_or_gt η 0 with hη | hη
  · have hs : 0 < Real.sqrt (η ^ 2 + 2 * σ ^ 2 * δ) := Real.sqrt_pos.mpr (by positivity)
    linarith
  · have hlt : η ^ 2 < η ^ 2 + 2 * σ ^ 2 * δ := lt_add_of_pos_right _ (by positivity)
    have hsqrt : η < Real.sqrt (η ^ 2 + 2 * σ ^ 2 * δ) := by
      simpa [Real.sqrt_sq hη.le] using Real.sqrt_lt_sqrt (sq_nonneg η) hlt
    linarith

/-- The negative characteristic root `\theta_-` is strictly negative whenever `\delta \ge 0`,
`\sigma > 0`, and `\eta > 0`. -/
theorem thetaNeg_neg {δ σ η : ℝ} (_hδ : 0 ≤ δ) (hσ : 0 < σ) (hη : 0 < η) :
    thetaNeg δ σ η < 0 := by
  rw [thetaNeg_def]
  have hs : 0 ≤ Real.sqrt (η ^ 2 + 2 * σ ^ 2 * δ) := Real.sqrt_nonneg _
  have hnum : -η - Real.sqrt (η ^ 2 + 2 * σ ^ 2 * δ) < 0 := by linarith
  exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos hσ)

/-- For `\gamma > 0`, `\lambda_\gamma < \theta_-`. -/
theorem lambdaGamma_lt_thetaNeg {δ σ η γ : ℝ} (hδ : 0 ≤ δ) (hσ : 0 < σ) (hγ : 0 < γ) :
    lambdaGamma δ σ η γ < thetaNeg δ σ η := by
  rw [lambdaGamma_def, thetaNeg_def]
  refine div_lt_div_of_pos_right ?_ (sq_pos_of_pos hσ)
  have hlt : η ^ 2 + 2 * σ ^ 2 * δ < η ^ 2 + 2 * σ ^ 2 * (δ + γ) := by
    have hpos : 0 < 2 * σ ^ 2 * γ := by positivity
    linarith
  have hsqrt := Real.sqrt_lt_sqrt (by positivity) hlt
  linarith

/-- The dividend-regime root `\lambda_\gamma` is strictly negative whenever `\delta \ge 0`,
`\sigma > 0`, `\eta > 0`, and `\gamma > 0`. -/
theorem lambdaGamma_neg {δ σ η γ : ℝ} (hδ : 0 ≤ δ) (hσ : 0 < σ) (hη : 0 < η) (hγ : 0 < γ) :
    lambdaGamma δ σ η γ < 0 :=
  (lambdaGamma_lt_thetaNeg hδ hσ hγ).trans (thetaNeg_neg hδ hσ hη)

/-- Vieta sum identity `\theta_+ + \theta_- = -2\eta / \sigma^2`. -/
theorem thetaPos_add_thetaNeg (δ σ η : ℝ) :
    thetaPos δ σ η + thetaNeg δ σ η = -2 * η / σ ^ 2 := by
  rw [thetaPos_def, thetaNeg_def]
  ring

/-- Vieta product identity `\theta_+ \theta_- = -2\delta / \sigma^2`. -/
theorem thetaPos_mul_thetaNeg {δ σ η : ℝ} (hδ : 0 ≤ δ) (hσ : σ ≠ 0) :
    thetaPos δ σ η * thetaNeg δ σ η = -2 * δ / σ ^ 2 := by
  rw [thetaPos_def, thetaNeg_def]
  have hsq : Real.sqrt (η ^ 2 + 2 * σ ^ 2 * δ) ^ 2 = η ^ 2 + 2 * σ ^ 2 * δ :=
    Real.sq_sqrt (by positivity)
  have hcalc : ((-η + Real.sqrt (η ^ 2 + 2 * σ ^ 2 * δ)) / σ ^ 2) *
      ((-η - Real.sqrt (η ^ 2 + 2 * σ ^ 2 * δ)) / σ ^ 2) =
      (η ^ 2 - Real.sqrt (η ^ 2 + 2 * σ ^ 2 * δ) ^ 2) / σ ^ 4 := by
    ring
  rw [hcalc, hsq]
  field_simp [hσ]
  ring

end CharacteristicRoots

/-! ### Part 2: Basis Functions and Fixed-Barrier NLPDS Solution -/

section FixedBarrierSolution

private lemma contDiff_two_of_deriv {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hdf : Differentiable ℝ (deriv f))
    (hd2f : Continuous (deriv (deriv f))) :
    ContDiff ℝ 2 f := by
  have h2 := (contDiff_succ_iff_deriv (𝕜 := ℝ) (n := (1 : ℕ∞)) (f := f)).mpr
  have h1 := (contDiff_succ_iff_deriv (𝕜 := ℝ) (n := (0 : ℕ∞)) (f := deriv f)).mpr
  exact h2 ⟨hf, by simp, h1 ⟨hdf, by simp, (contDiff_zero (𝕜 := ℝ)).mpr hd2f⟩⟩

private lemma deriv_of_contDiff_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧ Continuous (deriv (deriv f)) := by
  have h2 := (contDiff_succ_iff_deriv (𝕜 := ℝ) (n := (1 : ℕ∞)) (f := f)).mp hf
  have h1 := (contDiff_succ_iff_deriv (𝕜 := ℝ) (n := (0 : ℕ∞)) (f := deriv f)).mp h2.2.2
  exact ⟨h2.1, h1.1, (contDiff_zero (𝕜 := ℝ)).mp h1.2.2⟩

private lemma hasDerivAt_exp_mul (a x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (a * t)) (a * Real.exp (a * x)) x := by
  simpa [mul_comm] using ((hasDerivAt_id x).const_mul a).exp

private lemma hasDerivAt_exp_sub (a b x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (a * (t - b))) (a * Real.exp (a * (x - b))) x := by
  have h : HasDerivAt (fun t : ℝ ↦ a * (t - b)) a x := by
    simpa using ((hasDerivAt_id x).sub_const b).const_mul a
  simpa [mul_comm] using h.exp

/-- Homogeneous basis function `h_1(x) = e^{\theta_+ x} - e^{\theta_- x}`. -/
def h1Func (δ σ η x : ℝ) : ℝ :=
  Real.exp (thetaPos δ σ η * x) - Real.exp (thetaNeg δ σ η * x)

/-- Definitional unfolding lemma for `h1Func`. -/
theorem h1Func_def (δ σ η x : ℝ) :
    h1Func δ σ η x = Real.exp (thetaPos δ σ η * x) - Real.exp (thetaNeg δ σ η * x) := rfl

private lemma hasDerivAt_h1Func (δ σ η x : ℝ) :
    HasDerivAt (h1Func δ σ η)
      (thetaPos δ σ η * Real.exp (thetaPos δ σ η * x) -
        thetaNeg δ σ η * Real.exp (thetaNeg δ σ η * x)) x :=
  (hasDerivAt_exp_mul (thetaPos δ σ η) x).sub (hasDerivAt_exp_mul (thetaNeg δ σ η) x)

private lemma deriv_h1Func (δ σ η x : ℝ) :
    deriv (h1Func δ σ η) x =
      thetaPos δ σ η * Real.exp (thetaPos δ σ η * x) -
        thetaNeg δ σ η * Real.exp (thetaNeg δ σ η * x) :=
  (hasDerivAt_h1Func δ σ η x).deriv

private lemma hasDerivAt_deriv_h1Func (δ σ η x : ℝ) :
    HasDerivAt (deriv (h1Func δ σ η))
      ((thetaPos δ σ η) ^ 2 * Real.exp (thetaPos δ σ η * x) -
        (thetaNeg δ σ η) ^ 2 * Real.exp (thetaNeg δ σ η * x)) x := by
  have h_eq : deriv (h1Func δ σ η) = fun t : ℝ ↦
      thetaPos δ σ η * Real.exp (thetaPos δ σ η * t) -
        thetaNeg δ σ η * Real.exp (thetaNeg δ σ η * t) :=
    funext (deriv_h1Func δ σ η)
  rw [h_eq]
  have h1 := (hasDerivAt_exp_mul (thetaPos δ σ η) x).const_mul (thetaPos δ σ η)
  have h2 := (hasDerivAt_exp_mul (thetaNeg δ σ η) x).const_mul (thetaNeg δ σ η)
  convert h1.sub h2 using 1
  ring

private lemma deriv2_h1Func (δ σ η x : ℝ) :
    deriv (deriv (h1Func δ σ η)) x =
      (thetaPos δ σ η) ^ 2 * Real.exp (thetaPos δ σ η * x) -
        (thetaNeg δ σ η) ^ 2 * Real.exp (thetaNeg δ σ η * x) :=
  (hasDerivAt_deriv_h1Func δ σ η x).deriv

private lemma contDiff_h1Func (δ σ η : ℝ) : ContDiff ℝ 2 (h1Func δ σ η) := by
  refine contDiff_two_of_deriv
    (fun x ↦ (hasDerivAt_h1Func δ σ η x).differentiableAt)
    (fun x ↦ (hasDerivAt_deriv_h1Func δ σ η x).differentiableAt) ?_
  have h_eq : deriv (deriv (h1Func δ σ η)) = fun x : ℝ ↦
      (thetaPos δ σ η) ^ 2 * Real.exp (thetaPos δ σ η * x) -
        (thetaNeg δ σ η) ^ 2 * Real.exp (thetaNeg δ σ η * x) :=
    funext (deriv2_h1Func δ σ η)
  rw [h_eq]
  fun_prop

private lemma h1Func_pos {δ σ η x : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hx : 0 < x) :
    0 < h1Func δ σ η x := by
  rw [h1Func_def, sub_pos]
  have hlt : thetaNeg δ σ η < thetaPos δ σ η :=
    (thetaNeg_neg hδ.le hσ hη).trans (thetaPos_pos hδ hσ)
  exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hlt hx)

private lemma deriv_h1Func_pos {δ σ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (x : ℝ) :
    0 < deriv (h1Func δ σ η) x := by
  rw [deriv_h1Func]
  have hpos : 0 < thetaPos δ σ η * Real.exp (thetaPos δ σ η * x) :=
    mul_pos (thetaPos_pos hδ hσ) (Real.exp_pos _)
  have hneg : thetaNeg δ σ η * Real.exp (thetaNeg δ σ η * x) < 0 :=
    mul_neg_of_neg_of_pos (thetaNeg_neg hδ.le hσ hη) (Real.exp_pos _)
  linarith

private lemma h1Func_ode {δ σ η : ℝ} (hδ : 0 ≤ δ) (hσ : σ ≠ 0) (x : ℝ) :
    (1 / 2) * σ ^ 2 * deriv (deriv (h1Func δ σ η)) x +
      η * deriv (h1Func δ σ η) x - δ * h1Func δ σ η x = 0 := by
  rw [h1Func_def, deriv_h1Func, deriv2_h1Func]
  have hp := thetaPos_quad_eq (η := η) hδ hσ
  have hn := thetaNeg_quad_eq (η := η) hδ hσ
  calc
    (1 / 2) * σ ^ 2 *
        ((thetaPos δ σ η) ^ 2 * Real.exp (thetaPos δ σ η * x) -
          (thetaNeg δ σ η) ^ 2 * Real.exp (thetaNeg δ σ η * x)) +
      η * (thetaPos δ σ η * Real.exp (thetaPos δ σ η * x) -
        thetaNeg δ σ η * Real.exp (thetaNeg δ σ η * x)) -
      δ * (Real.exp (thetaPos δ σ η * x) - Real.exp (thetaNeg δ σ η * x))
      = ((1 / 2) * σ ^ 2 * (thetaPos δ σ η) ^ 2 + η * thetaPos δ σ η - δ) *
          Real.exp (thetaPos δ σ η * x) -
        ((1 / 2) * σ ^ 2 * (thetaNeg δ σ η) ^ 2 + η * thetaNeg δ σ η - δ) *
          Real.exp (thetaNeg δ σ η * x) := by ring
    _ = 0 := by rw [hp, hn]; ring

/-- Lower-region coefficient `c_{1,1}(b)` in the fixed-barrier solution `(3.1)`. -/
def c11Coeff (δ σ η γ b : ℝ) : ℝ :=
  ((γ / (γ + δ)) * (1 - η * lambdaGamma δ σ η γ / (γ + δ))) /
    (deriv (h1Func δ σ η) b - (δ * lambdaGamma δ σ η γ / (γ + δ)) * h1Func δ σ η b)

/-- Definitional unfolding lemma for `c11Coeff`. -/
theorem c11Coeff_def (δ σ η γ b : ℝ) :
    c11Coeff δ σ η γ b =
      ((γ / (γ + δ)) * (1 - η * lambdaGamma δ σ η γ / (γ + δ))) /
        (deriv (h1Func δ σ η) b - (δ * lambdaGamma δ σ η γ / (γ + δ)) * h1Func δ σ η b) := rfl

/-- Upper-region coefficient `c_{1,2}(b)` in the fixed-barrier solution `(3.1)`. -/
def c12Coeff (δ σ η γ b : ℝ) : ℝ :=
  (1 / (γ + δ)) * (δ * c11Coeff δ σ η γ b * h1Func δ σ η b - γ * η / (γ + δ))

/-- Definitional unfolding lemma for `c12Coeff`. -/
theorem c12Coeff_def (δ σ η γ b : ℝ) :
    c12Coeff δ σ η γ b =
      (1 / (γ + δ)) * (δ * c11Coeff δ σ η γ b * h1Func δ σ η b - γ * η / (γ + δ)) := rfl

/-- Strict positivity of the denominator in `c_{1,1}(b)` for `b > 0`. -/
theorem c11Coeff_denom_pos {δ σ η γ b : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hγ : 0 < γ) (hb : 0 < b) :
    0 < deriv (h1Func δ σ η) b - (δ * lambdaGamma δ σ η γ / (γ + δ)) * h1Func δ σ η b := by
  have h1 : 0 < deriv (h1Func δ σ η) b := deriv_h1Func_pos hδ hσ hη b
  have h2 : 0 < h1Func δ σ η b := h1Func_pos hδ hσ hη hb
  have hlam : lambdaGamma δ σ η γ < 0 := lambdaGamma_neg hδ.le hσ hη hγ
  have h3 : (δ * lambdaGamma δ σ η γ / (γ + δ)) * h1Func δ σ η b < 0 :=
    mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hδ hlam)
      (add_pos hγ hδ)) h2
  linarith

/-- Strict positivity of `c_{1,1}(b)` for `b > 0`. -/
theorem c11Coeff_pos {δ σ η γ b : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hγ : 0 < γ) (hb : 0 < b) :
    0 < c11Coeff δ σ η γ b := by
  rw [c11Coeff_def]
  refine div_pos ?_ (c11Coeff_denom_pos hδ hσ hη hγ hb)
  have hlam : lambdaGamma δ σ η γ < 0 := lambdaGamma_neg hδ.le hσ hη hγ
  have h1 : 0 < γ / (γ + δ) := div_pos hγ (add_pos hγ hδ)
  have h2 : η * lambdaGamma δ σ η γ / (γ + δ) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hη hlam) (add_pos hγ hδ)
  exact mul_pos h1 (by linarith)

/-- Fixed-barrier `C^2` solution `v_{\gamma, b}(x)` to the NLPDS for `b > 0`. -/
def highMarginSol (δ σ η γ b x : ℝ) : ℝ :=
  if x < b then c11Coeff δ σ η γ b * h1Func δ σ η x
  else c12Coeff δ σ η γ b * Real.exp (lambdaGamma δ σ η γ * (x - b)) +
    (γ / (γ + δ)) * (x - b + c11Coeff δ σ η γ b * h1Func δ σ η b + η / (γ + δ))

/-- Definitional unfolding lemma for `highMarginSol`. -/
theorem highMarginSol_def (δ σ η γ b x : ℝ) :
    highMarginSol δ σ η γ b x =
      if x < b then c11Coeff δ σ η γ b * h1Func δ σ η x
      else c12Coeff δ σ η γ b * Real.exp (lambdaGamma δ σ η γ * (x - b)) +
        (γ / (γ + δ)) * (x - b + c11Coeff δ σ η γ b * h1Func δ σ η b + η / (γ + δ)) := rfl

private lemma hasDerivAt_if_lt {g₁ g₂ : ℝ → ℝ} {b : ℝ}
    (hg₁ : Differentiable ℝ g₁) (hg₂ : Differentiable ℝ g₂)
    (h0 : g₁ b = g₂ b) (h1 : deriv g₁ b = deriv g₂ b) (x : ℝ) :
    HasDerivAt (fun t ↦ if t < b then g₁ t else g₂ t)
      (if x < b then deriv g₁ x else deriv g₂ x) x := by
  let g : ℝ → ℝ := fun t ↦ if t < b then g₁ t else g₂ t
  rcases lt_trichotomy x b with hlt | rfl | hgt
  · rw [ite_eq_left hlt]
    refine (hg₁ x).hasDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hlt] with y hy
    exact ite_eq_left hy
  · rw [ite_eq_right (lt_irrefl x), hasDerivAt_iff_tendsto_slope]
    have hlt_tend : Tendsto (slope g x) (𝓝[<] x) (𝓝 (deriv g₂ x)) := by
      have ht : Tendsto (slope g₁ x) (𝓝[≠] x) (𝓝 (deriv g₂ x)) := by
        rw [← h1]
        exact (hg₁ x).hasDerivAt.tendsto_slope
      refine (ht.mono_left (nhdsWithin_mono x
        (show Set.Iio x ⊆ ({x} : Set ℝ)ᶜ from fun y hy ↦ ne_of_lt hy))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y (hy : y < x)
      simp only [slope_def_field, g, ite_eq_left hy, ite_eq_right (lt_irrefl x), h0]
    have hgt_tend : Tendsto (slope g x) (𝓝[>] x) (𝓝 (deriv g₂ x)) := by
      have ht := (hg₂ x).hasDerivAt.tendsto_slope
      refine (ht.mono_left (nhdsWithin_mono x
        (show Set.Ioi x ⊆ ({x} : Set ℝ)ᶜ from fun y hy ↦ ne_of_gt hy))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
      simp only [slope_def_field, g, ite_eq_right (not_lt_of_gt hy), ite_eq_right (lt_irrefl x)]
    have hne_eq : (𝓝[≠] x) = (𝓝[<] x) ⊔ (𝓝[>] x) := by
      rw [← nhdsWithin_union, Set.Iio_union_Ioi]
    rw [hne_eq]
    exact tendsto_sup.mpr ⟨hlt_tend, hgt_tend⟩
  · rw [ite_eq_right (not_lt_of_gt hgt)]
    refine (hg₂ x).hasDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hgt] with y hy
    exact ite_eq_right (not_lt_of_gt hy)

private lemma contDiff_two_if_lt {f₁ f₂ : ℝ → ℝ} {b : ℝ}
    (hf₁ : ContDiff ℝ 2 f₁) (hf₂ : ContDiff ℝ 2 f₂)
    (h0 : f₁ b = f₂ b) (h1 : deriv f₁ b = deriv f₂ b)
    (h2 : deriv (deriv f₁) b = deriv (deriv f₂) b) :
    ContDiff ℝ 2 (fun x ↦ if x < b then f₁ x else f₂ x) ∧
      (∀ x : ℝ, deriv (fun t ↦ if t < b then f₁ t else f₂ t) x =
        if x < b then deriv f₁ x else deriv f₂ x) ∧
      (∀ x : ℝ, deriv (deriv (fun t ↦ if t < b then f₁ t else f₂ t)) x =
        if x < b then deriv (deriv f₁) x else deriv (deriv f₂) x) := by
  obtain ⟨hf₁_d, hdf₁_d, hd2f₁_cont⟩ := deriv_of_contDiff_two hf₁
  obtain ⟨hf₂_d, hdf₂_d, hd2f₂_cont⟩ := deriv_of_contDiff_two hf₂
  let v : ℝ → ℝ := fun x ↦ if x < b then f₁ x else f₂ x
  let v₁ : ℝ → ℝ := fun x ↦ if x < b then deriv f₁ x else deriv f₂ x
  let v₂ : ℝ → ℝ := fun x ↦ if x < b then deriv (deriv f₁) x else deriv (deriv f₂) x
  have hv_hd : ∀ x : ℝ, HasDerivAt v (v₁ x) x := hasDerivAt_if_lt hf₁_d hf₂_d h0 h1
  have hv_deriv : deriv v = v₁ := funext fun x ↦ (hv_hd x).deriv
  have hv₁_hd : ∀ x : ℝ, HasDerivAt v₁ (v₂ x) x := hasDerivAt_if_lt hdf₁_d hdf₂_d h1 h2
  have hv₁_deriv : deriv v₁ = v₂ := funext fun x ↦ (hv₁_hd x).deriv
  have hv₂_cont : Continuous v₂ := by
    refine Continuous.if ?_ hd2f₁_cont hd2f₂_cont
    intro a ha
    rw [show {x : ℝ | x < b} = Set.Iio b from rfl, frontier_Iio] at ha
    have hab : a = b := by simpa using ha
    rw [hab, h2]
  have hv_c2 : ContDiff ℝ 2 v :=
    contDiff_two_of_deriv (fun x ↦ (hv_hd x).differentiableAt)
      (by rw [hv_deriv]; exact fun x ↦ (hv₁_hd x).differentiableAt)
      (by rw [hv_deriv, hv₁_deriv]; exact hv₂_cont)
  refine ⟨hv_c2, fun x ↦ by rw [hv_deriv], fun x ↦ by rw [hv_deriv, hv₁_deriv]⟩

private noncomputable def highMarginRightBranch (δ σ η γ b x : ℝ) : ℝ :=
  c12Coeff δ σ η γ b * Real.exp (lambdaGamma δ σ η γ * (x - b)) +
    (γ / (γ + δ)) * (x - b + c11Coeff δ σ η γ b * h1Func δ σ η b + η / (γ + δ))

private lemma highMarginRightBranch_self {δ σ η γ b : ℝ} (hγδ : γ + δ ≠ 0) :
    highMarginRightBranch δ σ η γ b b = c11Coeff δ σ η γ b * h1Func δ σ η b := by
  simp only [highMarginRightBranch, sub_self, mul_zero, Real.exp_zero, mul_one]
  rw [c12Coeff_def]
  field_simp [hγδ]
  ring

private lemma hasDerivAt_highMarginRightBranch (δ σ η γ b x : ℝ) :
    HasDerivAt (highMarginRightBranch δ σ η γ b)
      (c12Coeff δ σ η γ b * lambdaGamma δ σ η γ * Real.exp (lambdaGamma δ σ η γ * (x - b)) +
        γ / (γ + δ)) x := by
  have h1 := (hasDerivAt_exp_sub (lambdaGamma δ σ η γ) b x).const_mul (c12Coeff δ σ η γ b)
  have h2 : HasDerivAt
      (fun t : ℝ ↦ (γ / (γ + δ)) *
        (t - b + c11Coeff δ σ η γ b * h1Func δ σ η b + η / (γ + δ)))
      (γ / (γ + δ)) x := by
    simpa using ((((hasDerivAt_id x).sub_const b).add_const
      (c11Coeff δ σ η γ b * h1Func δ σ η b)).add_const (η / (γ + δ))).const_mul (γ / (γ + δ))
  exact (h1.add h2).congr_deriv (by ring)

private lemma deriv_highMarginRightBranch (δ σ η γ b x : ℝ) :
    deriv (highMarginRightBranch δ σ η γ b) x =
      c12Coeff δ σ η γ b * lambdaGamma δ σ η γ * Real.exp (lambdaGamma δ σ η γ * (x - b)) +
        γ / (γ + δ) :=
  (hasDerivAt_highMarginRightBranch δ σ η γ b x).deriv

private lemma hasDerivAt_deriv_highMarginRightBranch (δ σ η γ b x : ℝ) :
    HasDerivAt (deriv (highMarginRightBranch δ σ η γ b))
      (c12Coeff δ σ η γ b * (lambdaGamma δ σ η γ) ^ 2 *
        Real.exp (lambdaGamma δ σ η γ * (x - b))) x := by
  have h_eq : deriv (highMarginRightBranch δ σ η γ b) = fun t : ℝ ↦
      c12Coeff δ σ η γ b * lambdaGamma δ σ η γ * Real.exp (lambdaGamma δ σ η γ * (t - b)) +
        γ / (γ + δ) :=
    funext (deriv_highMarginRightBranch δ σ η γ b)
  rw [h_eq]
  have h1 := (hasDerivAt_exp_sub (lambdaGamma δ σ η γ) b x).const_mul
    (c12Coeff δ σ η γ b * lambdaGamma δ σ η γ)
  exact (h1.add_const (γ / (γ + δ))).congr_deriv (by ring)

private lemma deriv2_highMarginRightBranch (δ σ η γ b x : ℝ) :
    deriv (deriv (highMarginRightBranch δ σ η γ b)) x =
      c12Coeff δ σ η γ b * (lambdaGamma δ σ η γ) ^ 2 *
        Real.exp (lambdaGamma δ σ η γ * (x - b)) :=
  (hasDerivAt_deriv_highMarginRightBranch δ σ η γ b x).deriv

private lemma contDiff_highMarginRightBranch (δ σ η γ b : ℝ) :
    ContDiff ℝ 2 (highMarginRightBranch δ σ η γ b) := by
  refine contDiff_two_of_deriv
    (fun x ↦ (hasDerivAt_highMarginRightBranch δ σ η γ b x).differentiableAt)
    (fun x ↦ (hasDerivAt_deriv_highMarginRightBranch δ σ η γ b x).differentiableAt) ?_
  have h_eq : deriv (deriv (highMarginRightBranch δ σ η γ b)) = fun x : ℝ ↦
      c12Coeff δ σ η γ b * (lambdaGamma δ σ η γ) ^ 2 *
        Real.exp (lambdaGamma δ σ η γ * (x - b)) :=
    funext (deriv2_highMarginRightBranch δ σ η γ b)
  rw [h_eq]
  fun_prop

private lemma highMarginRightBranch_ode {δ σ η γ b : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) (hγ : 0 < γ) (x : ℝ) :
    (1 / 2) * σ ^ 2 * deriv (deriv (highMarginRightBranch δ σ η γ b)) x +
      η * deriv (highMarginRightBranch δ σ η γ b) x -
      δ * highMarginRightBranch δ σ η γ b x +
      γ * (x - b + c11Coeff δ σ η γ b * h1Func δ σ η b -
        highMarginRightBranch δ σ η γ b x) = 0 := by
  rw [highMarginRightBranch, deriv_highMarginRightBranch, deriv2_highMarginRightBranch]
  have hlam : (1 / 2) * σ ^ 2 * (lambdaGamma δ σ η γ) ^ 2 +
      η * lambdaGamma δ σ η γ - (δ + γ) = 0 :=
    lambdaGamma_quad_eq (add_pos hδ hγ).le hσ.ne'
  have hγδ : γ + δ ≠ 0 := (add_pos hγ hδ).ne'
  set c₁ := c11Coeff δ σ η γ b
  set c₂ := c12Coeff δ σ η γ b
  set lam := lambdaGamma δ σ η γ
  have hcalc : (1 / 2) * σ ^ 2 * (c₂ * lam ^ 2 * Real.exp (lam * (x - b))) +
      η * (c₂ * lam * Real.exp (lam * (x - b)) + γ / (γ + δ)) -
      δ * (c₂ * Real.exp (lam * (x - b)) +
        (γ / (γ + δ)) * (x - b + c₁ * h1Func δ σ η b + η / (γ + δ))) +
      γ * (x - b + c₁ * h1Func δ σ η b -
        (c₂ * Real.exp (lam * (x - b)) +
          (γ / (γ + δ)) * (x - b + c₁ * h1Func δ σ η b + η / (γ + δ)))) =
      c₂ * ((1 / 2) * σ ^ 2 * lam ^ 2 + η * lam - (δ + γ)) * Real.exp (lam * (x - b)) := by
    field_simp [hγδ]
    ring
  rw [hcalc, hlam]
  ring

private lemma highMarginSol_smooth_and_derivs {δ σ η γ b : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hγ : 0 < γ) (hb : 0 < b) :
    ContDiff ℝ 2 (highMarginSol δ σ η γ b) ∧
      (∀ x : ℝ, deriv (highMarginSol δ σ η γ b) x =
        if x < b then c11Coeff δ σ η γ b * deriv (h1Func δ σ η) x
        else deriv (highMarginRightBranch δ σ η γ b) x) ∧
      (∀ x : ℝ, deriv (deriv (highMarginSol δ σ η γ b)) x =
        if x < b then c11Coeff δ σ η γ b * deriv (deriv (h1Func δ σ η)) x
        else deriv (deriv (highMarginRightBranch δ σ η γ b)) x) := by
  let f₁ : ℝ → ℝ := fun x ↦ c11Coeff δ σ η γ b * h1Func δ σ η x
  let f₂ : ℝ → ℝ := highMarginRightBranch δ σ η γ b
  have hf₁_c2 : ContDiff ℝ 2 f₁ := (contDiff_const).mul (contDiff_h1Func δ σ η)
  have hf₂_c2 : ContDiff ℝ 2 f₂ := contDiff_highMarginRightBranch δ σ η γ b
  have hγδ : γ + δ ≠ 0 := (add_pos hγ hδ).ne'
  have hden : deriv (h1Func δ σ η) b -
      (δ * lambdaGamma δ σ η γ / (γ + δ)) * h1Func δ σ η b ≠ 0 :=
    (c11Coeff_denom_pos hδ hσ hη hγ hb).ne'
  have h0 : f₁ b = f₂ b := (highMarginRightBranch_self hγδ).symm
  have hdf₁ : ∀ x : ℝ, deriv f₁ x = c11Coeff δ σ η γ b * deriv (h1Func δ σ η) x := fun x ↦
    deriv_const_mul (c11Coeff δ σ η γ b) (hasDerivAt_h1Func δ σ η x).differentiableAt
  have hd2f₁ : ∀ x : ℝ, deriv (deriv f₁) x =
      c11Coeff δ σ η γ b * deriv (deriv (h1Func δ σ η)) x := by
    intro x
    have h_eq : deriv f₁ = fun t ↦ c11Coeff δ σ η γ b * deriv (h1Func δ σ η) t := funext hdf₁
    rw [h_eq]
    exact deriv_const_mul (c11Coeff δ σ η γ b) (hasDerivAt_deriv_h1Func δ σ η x).differentiableAt
  have h1 : deriv f₁ b = deriv f₂ b := by
    have hc11_mul : c11Coeff δ σ η γ b *
        (deriv (h1Func δ σ η) b - (δ * lambdaGamma δ σ η γ / (γ + δ)) * h1Func δ σ η b) =
        (γ / (γ + δ)) * (1 - η * lambdaGamma δ σ η γ / (γ + δ)) := by
      rw [c11Coeff_def]
      exact div_mul_cancel₀ _ hden
    rw [hdf₁ b]
    simp only [f₂, deriv_highMarginRightBranch, sub_self, mul_zero, Real.exp_zero, mul_one]
    rw [c12Coeff_def]
    linear_combination hc11_mul
  have h2 : deriv (deriv f₁) b = deriv (deriv f₂) b := by
    have hode₁ : (1 / 2) * σ ^ 2 * deriv (deriv f₁) b + η * deriv f₁ b - δ * f₁ b = 0 := by
      rw [hd2f₁ b, hdf₁ b]
      have hcalc : (1 / 2) * σ ^ 2 * (c11Coeff δ σ η γ b * deriv (deriv (h1Func δ σ η)) b) +
          η * (c11Coeff δ σ η γ b * deriv (h1Func δ σ η) b) -
          δ * (c11Coeff δ σ η γ b * h1Func δ σ η b) =
          c11Coeff δ σ η γ b * ((1 / 2) * σ ^ 2 * deriv (deriv (h1Func δ σ η)) b +
            η * deriv (h1Func δ σ η) b - δ * h1Func δ σ η b) := by ring
      rw [hcalc, h1Func_ode hδ.le hσ.ne' b, mul_zero]
    have hode₂ : (1 / 2) * σ ^ 2 * deriv (deriv f₂) b + η * deriv f₁ b - δ * f₁ b = 0 := by
      have hode_r := highMarginRightBranch_ode (η := η) (b := b) hδ hσ hγ b
      change (1 / 2) * σ ^ 2 * deriv (deriv f₂) b + η * deriv f₂ b - δ * f₂ b +
        γ * (b - b + f₁ b - f₂ b) = 0 at hode_r
      rw [← h0, ← h1] at hode_r
      linarith
    have hdiff : (1 / 2) * σ ^ 2 * (deriv (deriv f₁) b - deriv (deriv f₂) b) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (by positivity))
  obtain ⟨hc2, hd1, hd2⟩ := contDiff_two_if_lt hf₁_c2 hf₂_c2 h0 h1 h2
  have hv_eq : highMarginSol δ σ η γ b = fun x ↦ if x < b then f₁ x else f₂ x := by
    ext x
    rw [highMarginSol_def]
    rfl
  rw [hv_eq]
  refine ⟨hc2, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [hd1 x, hdf₁ x]
  · rw [hd2 x, hd2f₁ x]

/-- For any fixed `b > 0`, `highMarginSol \delta \sigma \eta \gamma b` is `C^2` on `(0, \infty)`,
continuous on `[0, \infty)`, vanishes at `0`, and solves the fixed-barrier NLPDS `(3.0)`. -/
theorem pr1 {δ σ η γ b : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hγ : 0 < γ) (hb : 0 < b) :
    ContDiffOn ℝ 2 (highMarginSol δ σ η γ b) (Set.Ioi 0) ∧
    ContinuousOn (highMarginSol δ σ η γ b) (Set.Ici 0) ∧
    highMarginSol δ σ η γ b 0 = 0 ∧
    ∀ x > 0,
      (1 / 2) * σ ^ 2 * deriv (deriv (highMarginSol δ σ η γ b)) x +
        η * deriv (highMarginSol δ σ η γ b) x -
        δ * highMarginSol δ σ η γ b x +
        (if b < x then
          γ * (x - b + highMarginSol δ σ η γ b b - highMarginSol δ σ η γ b x)
        else 0) = 0 := by
  obtain ⟨hc2, hd1, hd2⟩ := highMarginSol_smooth_and_derivs hδ hσ hη hγ hb
  refine ⟨hc2.contDiffOn, hc2.continuous.continuousOn, ?_, fun x _ ↦ ?_⟩
  · rw [highMarginSol_def, ite_eq_left hb, h1Func_def]
    simp
  · by_cases hxb : x < b
    · rw [highMarginSol_def, ite_eq_left hxb, hd1 x, ite_eq_left hxb, hd2 x, ite_eq_left hxb,
        ite_eq_right (not_lt_of_gt hxb), add_zero]
      have hcalc : (1 / 2) * σ ^ 2 * (c11Coeff δ σ η γ b * deriv (deriv (h1Func δ σ η)) x) +
          η * (c11Coeff δ σ η γ b * deriv (h1Func δ σ η) x) -
          δ * (c11Coeff δ σ η γ b * h1Func δ σ η x) =
          c11Coeff δ σ η γ b * ((1 / 2) * σ ^ 2 * deriv (deriv (h1Func δ σ η)) x +
            η * deriv (h1Func δ σ η) x - δ * h1Func δ σ η x) := by ring
      rw [hcalc, h1Func_ode hδ.le hσ.ne' x, mul_zero]
    · have hγδ : γ + δ ≠ 0 := (add_pos hγ hδ).ne'
      have hvb : highMarginSol δ σ η γ b b = c11Coeff δ σ η γ b * h1Func δ σ η b := by
        rw [highMarginSol_def, ite_eq_right (lt_irrefl b)]
        exact highMarginRightBranch_self hγδ
      have hvx : highMarginSol δ σ η γ b x = highMarginRightBranch δ σ η γ b x := by
        rw [highMarginSol_def, ite_eq_right hxb]
        rfl
      rw [hd1 x, ite_eq_right hxb, hd2 x, ite_eq_right hxb, hvx, hvb]
      have h_if : (if b < x then
          γ * (x - b + c11Coeff δ σ η γ b * h1Func δ σ η b -
            highMarginRightBranch δ σ η γ b x)
          else 0) =
          γ * (x - b + c11Coeff δ σ η γ b * h1Func δ σ η b -
            highMarginRightBranch δ σ η γ b x) := by
        rcases eq_or_lt_of_le (not_lt.mp hxb) with hbx_eq | hbx
        · rw [← hbx_eq, ite_eq_right (lt_irrefl b), highMarginRightBranch_self hγδ]
          ring
        · exact ite_eq_left hbx
      rw [h_if]
      exact highMarginRightBranch_ode hδ hσ hγ x

end FixedBarrierSolution

/-! ### Part 3: Smooth-Fit Auxiliary Functions `g_1` and `f_1` -/

section SmoothFitFunctions

/-- Auxiliary smooth-fit ratio `g_1(b) = h_1(b) / h'_1(b)` for `b > 0`. -/
def g1Func (δ σ η b : ℝ) : ℝ :=
  h1Func δ σ η b / deriv (h1Func δ σ η) b

/-- Definitional unfolding lemma for `g1Func`. -/
theorem g1Func_def (δ σ η b : ℝ) :
    g1Func δ σ η b = h1Func δ σ η b / deriv (h1Func δ σ η) b := rfl

private lemma hasDerivAt_g1Func {δ σ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (b : ℝ) :
    HasDerivAt (g1Func δ σ η)
      ((thetaPos δ σ η - thetaNeg δ σ η) ^ 2 *
        Real.exp ((thetaPos δ σ η + thetaNeg δ σ η) * b) /
        (deriv (h1Func δ σ η) b) ^ 2) b := by
  have hne : deriv (h1Func δ σ η) b ≠ 0 := (deriv_h1Func_pos hδ hσ hη b).ne'
  have hdiv := (hasDerivAt_h1Func δ σ η b).div (hasDerivAt_deriv_h1Func δ σ η b) hne
  have h_eq : g1Func δ σ η = fun t ↦ h1Func δ σ η t / deriv (h1Func δ σ η) t := rfl
  rw [h_eq]
  convert hdiv using 1
  rw [h1Func_def, deriv_h1Func]
  have hexp : Real.exp ((thetaPos δ σ η + thetaNeg δ σ η) * b) =
      Real.exp (thetaPos δ σ η * b) * Real.exp (thetaNeg δ σ η * b) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hexp]
  ring

private lemma continuous_g1Func {δ σ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) :
    Continuous (g1Func δ σ η) :=
  continuous_iff_continuousAt.mpr fun b ↦ (hasDerivAt_g1Func hδ hσ hη b).continuousAt

/-- Monotonicity and boundary limits of `g_1(b)` on `(0, \infty)`. -/
theorem l1 {δ σ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) :
    StrictMonoOn (g1Func δ σ η) (Set.Ioi 0) ∧
    Tendsto (g1Func δ σ η) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (g1Func δ σ η) atTop (𝓝 (1 / thetaPos δ σ η)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (continuous_g1Func hδ hσ hη).continuousOn fun b _ ↦ ?_
    rw [(hasDerivAt_g1Func hδ hσ hη b).deriv]
    have hlt : thetaNeg δ σ η < thetaPos δ σ η :=
      (thetaNeg_neg hδ.le hσ hη).trans (thetaPos_pos hδ hσ)
    have hnum : 0 < (thetaPos δ σ η - thetaNeg δ σ η) ^ 2 *
        Real.exp ((thetaPos δ σ η + thetaNeg δ σ η) * b) :=
      mul_pos (sq_pos_of_pos (sub_pos.mpr hlt)) (Real.exp_pos _)
    exact div_pos hnum (sq_pos_of_pos (deriv_h1Func_pos hδ hσ hη b))
  · have hg0 : g1Func δ σ η 0 = 0 := by
      rw [g1Func_def, h1Func_def]
      simp
    have hcont : ContinuousAt (g1Func δ σ η) 0 := (continuous_g1Func hδ hσ hη).continuousAt
    have htend : Tendsto (g1Func δ σ η) (𝓝 0) (𝓝 0) := by
      simpa [hg0] using hcont.tendsto
    exact htend.mono_left nhdsWithin_le_nhds
  · have h_eq : g1Func δ σ η = fun b : ℝ ↦
        (1 - Real.exp ((thetaNeg δ σ η - thetaPos δ σ η) * b)) /
          (thetaPos δ σ η - thetaNeg δ σ η *
            Real.exp ((thetaNeg δ σ η - thetaPos δ σ η) * b)) := by
      ext b
      rw [g1Func_def, h1Func_def, deriv_h1Func]
      have hpos : Real.exp (thetaPos δ σ η * b) ≠ 0 := Real.exp_ne_zero _
      have hexp : Real.exp (thetaNeg δ σ η * b) =
          Real.exp (thetaPos δ σ η * b) *
            Real.exp ((thetaNeg δ σ η - thetaPos δ σ η) * b) := by
        rw [← Real.exp_add]
        ring_nf
      rw [hexp]
      field_simp [hpos]
    rw [h_eq]
    have hneg : thetaNeg δ σ η - thetaPos δ σ η < 0 := by
      have hlt : thetaNeg δ σ η < thetaPos δ σ η :=
        (thetaNeg_neg hδ.le hσ hη).trans (thetaPos_pos hδ hσ)
      linarith
    have hexp_tend : Tendsto (fun b : ℝ ↦ Real.exp ((thetaNeg δ σ η - thetaPos δ σ η) * b))
        atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hneg tendsto_id)
    have hnum_tend : Tendsto
        (fun b : ℝ ↦ 1 - Real.exp ((thetaNeg δ σ η - thetaPos δ σ η) * b)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hexp_tend
    have hden_tend : Tendsto
        (fun b : ℝ ↦ thetaPos δ σ η -
          thetaNeg δ σ η * Real.exp ((thetaNeg δ σ η - thetaPos δ σ η) * b))
        atTop (𝓝 (thetaPos δ σ η)) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hexp_tend)
    exact hnum_tend.div hden_tend (thetaPos_pos hδ hσ).ne'

/-- For every `y \in (0, 1 / \theta_+)`, there exists a unique `b > 0` with `g_1(b) = y`. -/
theorem exists_unique_g1Func_eq {δ σ η y : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hy : y ∈ Set.Ioo 0 (1 / thetaPos δ σ η)) :
    ∃! b : ℝ, 0 < b ∧ g1Func δ σ η b = y := by
  obtain ⟨hg_mono, hg_zero, hg_top⟩ := l1 hδ hσ hη
  have h1 : ∀ᶠ b in 𝓝[>] 0, g1Func δ σ η b < y := hg_zero (Iio_mem_nhds hy.1)
  rw [eventually_nhdsWithin_iff] at h1
  obtain ⟨δ₁, hδ₁_pos, hδ₁_lt⟩ := Metric.eventually_nhds_iff.mp h1
  set a : ℝ := δ₁ / 2
  have ha_pos : 0 < a := half_pos hδ₁_pos
  have ha_lt : g1Func δ σ η a < y := by
    refine hδ₁_lt ?_ ha_pos
    rw [Real.dist_eq, sub_zero, abs_of_pos ha_pos]
    exact half_lt_self hδ₁_pos
  have h2 : ∀ᶠ b in atTop, y < g1Func δ σ η b := hg_top (Ioi_mem_nhds hy.2)
  rw [eventually_atTop] at h2
  obtain ⟨M, hM⟩ := h2
  set c : ℝ := max (a + 1) M
  have hac : a ≤ c := (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
  have hc_gt : y < g1Func δ σ η c := hM c (le_max_right _ _)
  obtain ⟨b, hb_mem, hb_eq⟩ := intermediate_value_Icc hac
    (continuous_g1Func hδ hσ hη).continuousOn ⟨ha_lt.le, hc_gt.le⟩
  have hb_pos : 0 < b := ha_pos.trans_le hb_mem.1
  refine ⟨b, ⟨hb_pos, hb_eq⟩, ?_⟩
  rintro b' ⟨hb'_pos, hb'_eq⟩
  exact hg_mono.injOn hb'_pos hb_pos (hb'_eq.trans hb_eq.symm)

/-- Auxiliary threshold function `f_1(\gamma)` in `(3.8)`. -/
def f1Func (δ σ η γ : ℝ) : ℝ :=
  (1 / (lambdaGamma δ σ η γ * δ)) * (δ + lambdaGamma δ σ η γ * η * γ / (δ + γ))

/-- Definitional unfolding lemma for `f1Func`. -/
theorem f1Func_def (δ σ η γ : ℝ) :
    f1Func δ σ η γ =
      (1 / (lambdaGamma δ σ η γ * δ)) * (δ + lambdaGamma δ σ η γ * η * γ / (δ + γ)) := rfl

/-- Equivalent rationalized representation of `f_1(\gamma)` in `(3.8)`. -/
theorem f1Func_eq {δ σ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hγ : 0 < γ) :
    f1Func δ σ η γ =
      η * γ / (δ * (δ + γ)) - σ ^ 2 / (η + Real.sqrt (η ^ 2 + 2 * σ ^ 2 * (δ + γ))) := by
  rw [f1Func_def]
  set S : ℝ := Real.sqrt (η ^ 2 + 2 * σ ^ 2 * (δ + γ))
  have hηS_pos : 0 < η + S := add_pos_of_pos_of_nonneg hη (Real.sqrt_nonneg _)
  have hlam : lambdaGamma δ σ η γ = -(η + S) / σ ^ 2 := by
    rw [lambdaGamma_def]
    ring
  have hδγ_ne : δ + γ ≠ 0 := (add_pos hδ hγ).ne'
  rw [hlam]
  field_simp [hδ.ne', hσ.ne', hδγ_ne, hηS_pos.ne']
  ring

/-- Critical Poisson intensity threshold `\gamma_0 = \sigma^2 \delta^2 / (2\eta^2)` at which
`f_1(\gamma_0) = 0`. -/
def gamma0Threshold (δ σ η : ℝ) : ℝ :=
  σ ^ 2 * δ ^ 2 / (2 * η ^ 2)

/-- Definitional unfolding lemma for `gamma0Threshold`. -/
theorem gamma0Threshold_def (δ σ η : ℝ) :
    gamma0Threshold δ σ η = σ ^ 2 * δ ^ 2 / (2 * η ^ 2) := rfl

/-- Unique barrier level `b_\gamma > 0` solving `g_1(b_\gamma) = f_1(\gamma)`. -/
def highMarginBarrier (δ σ η γ : ℝ) : ℝ :=
  Classical.epsilon (fun b : ℝ ↦ 0 < b ∧ g1Func δ σ η b = f1Func δ σ η γ)

/-- Monotonicity, asymptotic limits, ordering, and root `\gamma_0` of `f_1(\gamma)`. -/
theorem l2 {δ σ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) :
    StrictMonoOn (f1Func δ σ η) (Set.Ioi 0) ∧
    Tendsto (f1Func δ σ η) (𝓝[>] 0) (𝓝 (1 / thetaNeg δ σ η)) ∧
    Tendsto (f1Func δ σ η) atTop (𝓝 (η / δ)) ∧
    1 / thetaNeg δ σ η < η / δ ∧
    η / δ < 1 / thetaPos δ σ η ∧
    0 < gamma0Threshold δ σ η ∧
    f1Func δ σ η (gamma0Threshold δ σ η) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro γ₁ hγ₁ γ₂ hγ₂ hlt
    rw [f1Func_eq hδ hσ hη hγ₁, f1Func_eq hδ hσ hη hγ₂]
    have h1 : η * γ₁ / (δ * (δ + γ₁)) < η * γ₂ / (δ * (δ + γ₂)) := by
      have hpos₁ : 0 < δ * (δ + γ₁) := mul_pos hδ (add_pos hδ hγ₁)
      have hpos₂ : 0 < δ * (δ + γ₂) := mul_pos hδ (add_pos hδ hγ₂)
      rw [div_lt_div_iff₀ hpos₁ hpos₂]
      have hdiff : η * γ₂ * (δ * (δ + γ₁)) - η * γ₁ * (δ * (δ + γ₂)) =
          η * δ ^ 2 * (γ₂ - γ₁) := by ring
      have hpos : 0 < η * δ ^ 2 * (γ₂ - γ₁) :=
        mul_pos (mul_pos hη (sq_pos_of_pos hδ)) (sub_pos.mpr hlt)
      linarith
    have h2 : σ ^ 2 / (η + Real.sqrt (η ^ 2 + 2 * σ ^ 2 * (δ + γ₂))) <
        σ ^ 2 / (η + Real.sqrt (η ^ 2 + 2 * σ ^ 2 * (δ + γ₁))) := by
      have hrad_lt : η ^ 2 + 2 * σ ^ 2 * (δ + γ₁) < η ^ 2 + 2 * σ ^ 2 * (δ + γ₂) := by
        have hpos : 0 < 2 * σ ^ 2 := mul_pos two_pos (sq_pos_of_pos hσ)
        nlinarith
      have hsqrt_lt : Real.sqrt (η ^ 2 + 2 * σ ^ 2 * (δ + γ₁)) <
          Real.sqrt (η ^ 2 + 2 * σ ^ 2 * (δ + γ₂)) :=
        Real.sqrt_lt_sqrt
          (add_nonneg (sq_nonneg η) (mul_nonneg (by positivity) (add_pos hδ hγ₁).le)) hrad_lt
      have hden_pos : 0 < η + Real.sqrt (η ^ 2 + 2 * σ ^ 2 * (δ + γ₁)) :=
        add_pos_of_pos_of_nonneg hη (Real.sqrt_nonneg _)
      exact div_lt_div_of_pos_left (sq_pos_of_pos hσ) hden_pos (by linarith)
    linarith
  · let F : ℝ → ℝ := fun γ ↦
      η * γ / (δ * (δ + γ)) - σ ^ 2 / (η + Real.sqrt (η ^ 2 + 2 * σ ^ 2 * (δ + γ)))
    have hF_cont : ContinuousAt F 0 := by
      have hden₁ : δ * (δ + (0 : ℝ)) ≠ 0 := by positivity
      have hden₂ : η + Real.sqrt (η ^ 2 + 2 * σ ^ 2 * (δ + (0 : ℝ))) ≠ 0 :=
        (add_pos_of_pos_of_nonneg hη (Real.sqrt_nonneg _)).ne'
      fun_prop (disch := assumption)
    have hF0 : F 0 = 1 / thetaNeg δ σ η := by
      dsimp only [F]
      rw [mul_zero, zero_div, zero_sub, add_zero, thetaNeg_def, one_div_div]
      have hneg : -η - Real.sqrt (η ^ 2 + 2 * σ ^ 2 * δ) =
          -(η + Real.sqrt (η ^ 2 + 2 * σ ^ 2 * δ)) := by ring
      rw [hneg, div_neg]
    have hev : f1Func δ σ η =ᶠ[𝓝[>] 0] F := by
      filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
      exact f1Func_eq hδ hσ hη hγ
    rw [← hF0]
    exact (hF_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm
  · have hev : f1Func δ σ η =ᶠ[atTop] fun γ : ℝ ↦
        (η / δ) * (1 / (δ / γ + 1)) -
          σ ^ 2 / (η + Real.sqrt (η ^ 2 + 2 * σ ^ 2 * (δ + γ))) := by
      filter_upwards [eventually_gt_atTop 0] with γ hγ
      rw [f1Func_eq hδ hσ hη hγ]
      have hδγ : δ + γ ≠ 0 := (add_pos hδ hγ).ne'
      field_simp [hδ.ne', hγ.ne', hδγ]
    have htend1 : Tendsto (fun γ : ℝ ↦ (η / δ) * (1 / (δ / γ + 1))) atTop (𝓝 (η / δ)) := by
      have hdiv : Tendsto (fun γ : ℝ ↦ δ / γ) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hadd : Tendsto (fun γ : ℝ ↦ δ / γ + 1) atTop (𝓝 (0 + 1)) :=
        hdiv.add tendsto_const_nhds
      have hinv : Tendsto (fun γ : ℝ ↦ (1 : ℝ) / (δ / γ + 1)) atTop (𝓝 (1 / (0 + 1))) :=
        tendsto_const_nhds.div hadd (by norm_num)
      simpa using tendsto_const_nhds.mul hinv
    have htend2 : Tendsto
        (fun γ : ℝ ↦ σ ^ 2 / (η + Real.sqrt (η ^ 2 + 2 * σ ^ 2 * (δ + γ))))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun γ : ℝ ↦ η ^ 2 + 2 * σ ^ 2 * (δ + γ)) atTop atTop := by
        refine tendsto_const_nhds.add_atTop ?_
        exact Tendsto.const_mul_atTop (by positivity) (tendsto_const_nhds.add_atTop tendsto_id)
      have h2 : Tendsto (fun γ : ℝ ↦ η + Real.sqrt (η ^ 2 + 2 * σ ^ 2 * (δ + γ)))
          atTop atTop :=
        tendsto_const_nhds.add_atTop (Real.tendsto_sqrt_atTop.comp h1)
      exact tendsto_const_nhds.div_atTop h2
    have hsub := htend1.sub htend2
    rw [sub_zero] at hsub
    exact hsub.congr' hev.symm
  · have h1 : 1 / thetaNeg δ σ η < 0 := one_div_neg.mpr (thetaNeg_neg hδ.le hσ hη)
    have h2 : 0 < η / δ := div_pos hη hδ
    exact h1.trans h2
  · have htp : 0 < thetaPos δ σ η := thetaPos_pos hδ hσ
    rw [div_lt_div_iff₀ hδ htp, one_mul]
    have hq := thetaPos_quad_eq (η := η) hδ.le hσ.ne'
    have hsq : 0 < (1 / 2) * σ ^ 2 * (thetaPos δ σ η) ^ 2 := by positivity
    linarith
  · rw [gamma0Threshold_def]
    positivity
  · set γ₀ : ℝ := gamma0Threshold δ σ η
    have hrad : η ^ 2 + 2 * σ ^ 2 * (δ + γ₀) = (η + σ ^ 2 * δ / η) ^ 2 := by
      simp only [γ₀, gamma0Threshold_def]
      field_simp [hη.ne']
      ring
    have hη_pos : 0 < η + σ ^ 2 * δ / η := by positivity
    have hsqrt : Real.sqrt (η ^ 2 + 2 * σ ^ 2 * (δ + γ₀)) = η + σ ^ 2 * δ / η := by
      rw [hrad, Real.sqrt_sq hη_pos.le]
    have hlam : lambdaGamma δ σ η γ₀ = -(2 * η ^ 2 + σ ^ 2 * δ) / (σ ^ 2 * η) := by
      rw [lambdaGamma_def, hsqrt]
      field_simp [hσ.ne', hη.ne']
      ring
    have hδγ₀ : δ + γ₀ = δ * (2 * η ^ 2 + σ ^ 2 * δ) / (2 * η ^ 2) := by
      simp only [γ₀, gamma0Threshold_def]
      field_simp [hη.ne']
    rw [f1Func_def, hlam, hδγ₀]
    have hne1 : 2 * η ^ 2 + σ ^ 2 * δ ≠ 0 := by positivity
    simp only [γ₀, gamma0Threshold_def]
    field_simp [hσ.ne', hη.ne', hδ.ne', hne1]
    ring

end SmoothFitFunctions

/-! ### Part 4: HJB Solutions for `\mu \ge 2\eta` (`Proposition T1`) -/

section HighMarginHjbSolutions

private lemma highMarginBarrier_spec {δ σ η γ : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hγ0 : gamma0Threshold δ σ η < γ) :
    0 < highMarginBarrier δ σ η γ ∧
      g1Func δ σ η (highMarginBarrier δ σ η γ) = f1Func δ σ η γ := by
  obtain ⟨hf_mono, _, _, _, hηδ_tp, hγ0_pos, hf_zero⟩ := l2 hδ hσ hη
  have hγ_pos : 0 < γ := hγ0_pos.trans hγ0
  have hf_pos : 0 < f1Func δ σ η γ := by
    rw [← hf_zero]
    exact hf_mono hγ0_pos hγ_pos hγ0
  have hf_lt : f1Func δ σ η γ < 1 / thetaPos δ σ η := by
    have h1 : f1Func δ σ η γ < η / δ := by
      rw [f1Func_eq hδ hσ hη hγ_pos]
      have hlt1 : η * γ / (δ * (δ + γ)) < η / δ := by
        rw [div_lt_div_iff₀ (mul_pos hδ (add_pos hδ hγ_pos)) hδ]
        have hpos : 0 < η * δ ^ 2 := mul_pos hη (sq_pos_of_pos hδ)
        linarith
      have hpos2 : 0 < σ ^ 2 / (η + Real.sqrt (η ^ 2 + 2 * σ ^ 2 * (δ + γ))) := by positivity
      linarith
    exact h1.trans hηδ_tp
  obtain ⟨b, hb, _⟩ := exists_unique_g1Func_eq hδ hσ hη ⟨hf_pos, hf_lt⟩
  exact Classical.epsilon_spec
    (p := fun x : ℝ ↦ 0 < x ∧ g1Func δ σ η x = f1Func δ σ η γ) ⟨b, hb⟩

/-- Positivity of the optimal barrier `b_\gamma > 0` for `\gamma > \gamma_0`. -/
theorem highMarginBarrier_pos {δ σ η γ : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hγ0 : gamma0Threshold δ σ η < γ) :
    0 < highMarginBarrier δ σ η γ :=
  (highMarginBarrier_spec hδ hσ hη hγ0).1

/-- Smooth-fit defining equation `g_1(b_\gamma) = f_1(\gamma)` for `\gamma > \gamma_0`. -/
theorem g1Func_highMarginBarrier {δ σ η γ : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hγ0 : gamma0Threshold δ σ η < γ) :
    g1Func δ σ η (highMarginBarrier δ σ η γ) = f1Func δ σ η γ :=
  (highMarginBarrier_spec hδ hσ hη hγ0).2

/-- Uniqueness characterization of the optimal barrier `b_\gamma > 0` for `\gamma > \gamma_0`. -/
theorem highMarginBarrier_unique {δ σ η γ b : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hγ0 : gamma0Threshold δ σ η < γ)
    (hb_pos : 0 < b) (hb_eq : g1Func δ σ η b = f1Func δ σ η γ) :
    b = highMarginBarrier δ σ η γ :=
  (l1 hδ hσ hη).1.injOn hb_pos (highMarginBarrier_pos hδ hσ hη hγ0)
    (hb_eq.trans (g1Func_highMarginBarrier hδ hσ hη hγ0).symm)

private lemma tendsto_div_add_two (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c / ((n : ℝ) + 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have h := (tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    convert h using 2 with n
    push_cast
    ring
  simpa [div_eq_mul_inv] using tendsto_const_nhds.mul h1

private lemma antitoneOn_glued_Ioi {q : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hq_cont : ContinuousOn q (Set.Ioi 0))
    (hq_left : AntitoneOn q (Set.Ioo 0 b))
    (hq_right : AntitoneOn q (Set.Ioi b)) :
    AntitoneOn q (Set.Ioi 0) := by
  have hcont : ContinuousAt q b := hq_cont.continuousAt (isOpen_Ioi.mem_nhds hb)
  have hle_b : ∀ x ∈ Set.Ioo 0 b, q b ≤ q x := by
    intro x hx
    have htend : Tendsto (fun n : ℕ ↦ b - (b - x) / ((n : ℝ) + 2)) atTop (𝓝 b) := by
      simpa using tendsto_const_nhds.sub (tendsto_div_add_two (b - x))
    refine le_of_tendsto (hcont.tendsto.comp htend) (.of_forall fun n ↦ ?_)
    have hdiv_lt : (b - x) / ((n : ℝ) + 2) < b - x := div_lt_self (sub_pos.mpr hx.2) (by linarith)
    have hdiv_pos : 0 < (b - x) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hx.2) (by positivity)
    exact hq_left hx ⟨by linarith [hx.1], by linarith⟩ (by linarith)
  have hb_le : ∀ y ∈ Set.Ioi b, q y ≤ q b := by
    intro y hy
    have htend : Tendsto (fun n : ℕ ↦ b + (y - b) / ((n : ℝ) + 2)) atTop (𝓝 b) := by
      simpa using tendsto_const_nhds.add (tendsto_div_add_two (y - b))
    refine ge_of_tendsto (hcont.tendsto.comp htend) (.of_forall fun n ↦ ?_)
    have hdiv_lt : (y - b) / ((n : ℝ) + 2) < y - b := div_lt_self (sub_pos.mpr hy) (by linarith)
    have hdiv_pos : 0 < (y - b) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hy) (by positivity)
    exact hq_right (lt_add_of_pos_right b hdiv_pos) hy (by linarith)
  intro x hx y hy hxy
  rcases lt_trichotomy x b with hxb | rfl | hbx
  · rcases lt_trichotomy y b with hyb | rfl | hby
    · exact hq_left ⟨hx, hxb⟩ ⟨hy, hyb⟩ hxy
    · exact hle_b x ⟨hx, hxb⟩
    · exact (hb_le y hby).trans (hle_b x ⟨hx, hxb⟩)
  · rcases eq_or_lt_of_le hxy with rfl | hby
    · exact le_rfl
    · exact hb_le y hby
  · exact hq_right hbx (hbx.trans_le hxy) hxy

/-- Solution `v_{\gamma, b_\gamma}` to the HJB equation `(2.6)` in the high-margin regime
`\mu \ge 2\eta` when `\gamma > \gamma_0` (`Proposition T1` part (i)). -/
theorem T1_high {δ σ μ η γ : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hμη : 2 * η ≤ μ)
    (hγ : 0 < γ) (hγ0 : gamma0Threshold δ σ η < γ) :
    let bγ := highMarginBarrier δ σ η γ
    let v := highMarginSol δ σ η γ bγ
    isHjbSolution δ σ μ η γ v ∧
    ContDiffOn ℝ 2 v (Set.Ioi 0) ∧
    ContinuousOn v (Set.Ici 0) ∧
    StrictMonoOn v (Set.Ioi 0) ∧
    (∀ x > 0, deriv (deriv v) x < 0) ∧
    AntitoneOn (fun x ↦ deriv v x / deriv (deriv v) x) (Set.Ioi 0) ∧
    maxRetentionThreshold σ μ v = 0 ∧
    dividendBarrierThreshold v = bγ := by
  dsimp only
  set bγ := highMarginBarrier δ σ η γ
  set v := highMarginSol δ σ η γ bγ
  obtain ⟨hbγ_pos, hbγ_eq⟩ := highMarginBarrier_spec hδ hσ hη hγ0
  obtain ⟨hv_c2, hv_cont, hv0, hv_nlpds0⟩ := pr1 hδ hσ hη hγ hbγ_pos
  obtain ⟨hc2, hd1, hd2⟩ := highMarginSol_smooth_and_derivs hδ hσ hη hγ hbγ_pos
  obtain ⟨hg_mono, _, _⟩ := l1 hδ hσ hη
  have hlam_neg : lambdaGamma δ σ η γ < 0 := lambdaGamma_neg hδ.le hσ hη hγ
  have hdh1_pos : 0 < deriv (h1Func δ σ η) bγ := deriv_h1Func_pos hδ hσ hη bγ
  have hγδ_pos : 0 < γ + δ := add_pos hγ hδ
  have hδγ_pos : 0 < δ + γ := add_pos hδ hγ
  have hc11_eq : c11Coeff δ σ η γ bγ = 1 / deriv (h1Func δ σ η) bγ := by
    have hh1 : h1Func δ σ η bγ = f1Func δ σ η γ * deriv (h1Func δ σ η) bγ := by
      rw [← hbγ_eq, g1Func_def, div_mul_cancel₀ _ hdh1_pos.ne']
    have hnum_pos : 0 < (γ / (γ + δ)) * (1 - η * lambdaGamma δ σ η γ / (γ + δ)) := by
      have h2 : η * lambdaGamma δ σ η γ / (γ + δ) < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hη hlam_neg) hγδ_pos
      exact mul_pos (div_pos hγ hγδ_pos) (by linarith)
    have hD_eq : deriv (h1Func δ σ η) bγ -
        (δ * lambdaGamma δ σ η γ / (γ + δ)) * h1Func δ σ η bγ =
        deriv (h1Func δ σ η) bγ *
          ((γ / (γ + δ)) * (1 - η * lambdaGamma δ σ η γ / (γ + δ))) := by
      rw [hh1, f1Func_def]
      field_simp [hγδ_pos.ne', hlam_neg.ne, hδ.ne']
      ring
    rw [c11Coeff_def, hD_eq]
    have hne : γ + δ - η * lambdaGamma δ σ η γ ≠ 0 := by
      have hmul : η * lambdaGamma δ σ η γ < 0 := mul_neg_of_pos_of_neg hη hlam_neg
      linarith
    field_simp [hnum_pos.ne', hdh1_pos.ne', hne]
  have hc12_eq : c12Coeff δ σ η γ bγ = δ / (lambdaGamma δ σ η γ * (γ + δ)) := by
    have hh1 : c11Coeff δ σ η γ bγ * h1Func δ σ η bγ = f1Func δ σ η γ := by
      rw [hc11_eq, ← hbγ_eq, g1Func_def, one_div_mul_eq_div]
    rw [c12Coeff_def, mul_assoc δ, hh1, f1Func_def]
    field_simp [hγδ_pos.ne', hlam_neg.ne, hδ.ne']
    ring
  have hdv_right : ∀ x : ℝ, bγ ≤ x →
      deriv v x = (δ / (γ + δ)) * Real.exp (lambdaGamma δ σ η γ * (x - bγ)) + γ / (γ + δ) := by
    intro x hbx
    rw [hd1 x, ite_eq_right (not_lt_of_ge hbx), deriv_highMarginRightBranch, hc12_eq]
    have hcalc : (δ / (lambdaGamma δ σ η γ * (γ + δ))) * lambdaGamma δ σ η γ = δ / (γ + δ) := by
      field_simp [hlam_neg.ne, hγδ_pos.ne']
    rw [hcalc]
  have hd2v_right : ∀ x : ℝ, bγ ≤ x →
      deriv (deriv v) x =
        (δ * lambdaGamma δ σ η γ / (γ + δ)) * Real.exp (lambdaGamma δ σ η γ * (x - bγ)) := by
    intro x hbx
    rw [hd2 x, ite_eq_right (not_lt_of_ge hbx), deriv2_highMarginRightBranch, hc12_eq]
    have hcalc : (δ / (lambdaGamma δ σ η γ * (γ + δ))) * (lambdaGamma δ σ η γ) ^ 2 =
        δ * lambdaGamma δ σ η γ / (γ + δ) := by
      field_simp [hlam_neg.ne, hγδ_pos.ne']
    rw [hcalc]
  have hd2h1_eq : ∀ x : ℝ, deriv (deriv (h1Func δ σ η)) x =
      (2 / σ ^ 2) * deriv (h1Func δ σ η) x * (δ * g1Func δ σ η x - η) := by
    intro x
    have hode := h1Func_ode (η := η) hδ.le hσ.ne' x
    have hne : deriv (h1Func δ σ η) x ≠ 0 := (deriv_h1Func_pos hδ hσ hη x).ne'
    rw [g1Func_def]
    field_simp [hσ.ne', hne]
    linarith
  have hδg_neg : ∀ x ∈ Set.Ioo 0 bγ, δ * g1Func δ σ η x - η < 0 := by
    intro x hx
    have hlt : g1Func δ σ η x < f1Func δ σ η γ := by
      rw [← hbγ_eq]
      exact hg_mono hx.1 hbγ_pos hx.2
    have hη_lt : δ * f1Func δ σ η γ - η < 0 := by
      rw [f1Func_def]
      have hcalc : δ * ((1 / (lambdaGamma δ σ η γ * δ)) *
          (δ + lambdaGamma δ σ η γ * η * γ / (δ + γ))) - η =
          δ / lambdaGamma δ σ η γ - η * δ / (δ + γ) := by
        field_simp [hlam_neg.ne, hδ.ne', hδγ_pos.ne']
        ring
      rw [hcalc]
      have h1 : δ / lambdaGamma δ σ η γ < 0 := div_neg_of_pos_of_neg hδ hlam_neg
      have h2 : 0 < η * δ / (δ + γ) := div_pos (mul_pos hη hδ) hδγ_pos
      linarith
    nlinarith
  have hv_conc2 : ∀ x > 0, deriv (deriv v) x < 0 := by
    intro x hx
    by_cases hxb : x < bγ
    · rw [hd2 x, ite_eq_left hxb, hc11_eq, one_div_mul_eq_div, hd2h1_eq x]
      have h1 : 0 < (2 / σ ^ 2) * deriv (h1Func δ σ η) x :=
        mul_pos (by positivity) (deriv_h1Func_pos hδ hσ hη x)
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 (hδg_neg x ⟨hx, hxb⟩)) hdh1_pos
    · rw [hd2v_right x (not_lt.mp hxb)]
      have h1 : δ * lambdaGamma δ σ η γ / (γ + δ) < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hδ hlam_neg) hγδ_pos
      exact mul_neg_of_neg_of_pos h1 (Real.exp_pos _)
  have hv_strictMono : StrictMonoOn v (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (hv_cont.mono Set.Ioi_subset_Ici_self)
      fun x hx ↦ ?_
    rw [interior_Ioi] at hx
    by_cases hxb : x < bγ
    · rw [hd1 x, ite_eq_left hxb, hc11_eq, one_div_mul_eq_div]
      exact div_pos (deriv_h1Func_pos hδ hσ hη x) hdh1_pos
    · rw [hdv_right x (not_lt.mp hxb)]
      have h1 : 0 < (δ / (γ + δ)) * Real.exp (lambdaGamma δ σ η γ * (x - bγ)) :=
        mul_pos (div_pos hδ hγδ_pos) (Real.exp_pos _)
      have h2 : 0 < γ / (γ + δ) := div_pos hγ hγδ_pos
      linarith
  let q : ℝ → ℝ := fun x ↦ deriv v x / deriv (deriv v) x
  have hq_left_eq : ∀ x ∈ Set.Ioo 0 bγ, q x = σ ^ 2 / (2 * (δ * g1Func δ σ η x - η)) := by
    intro x hx
    dsimp only [q]
    rw [hd1 x, ite_eq_left hx.2, hd2 x, ite_eq_left hx.2, hc11_eq, one_div_mul_eq_div, hd2h1_eq x]
    have hdh1_x : deriv (h1Func δ σ η) x ≠ 0 := (deriv_h1Func_pos hδ hσ hη x).ne'
    have hneg_x : δ * g1Func δ σ η x - η ≠ 0 := (hδg_neg x hx).ne
    field_simp [hσ.ne', hdh1_pos.ne', hdh1_x, hneg_x]
  have hq_right_eq : ∀ x ∈ Set.Ioi bγ,
      q x = 1 / lambdaGamma δ σ η γ +
        (γ / (δ * lambdaGamma δ σ η γ)) * Real.exp (-lambdaGamma δ σ η γ * (x - bγ)) := by
    intro x hx
    dsimp only [q]
    rw [hdv_right x hx.le, hd2v_right x hx.le]
    have hexp : Real.exp (-lambdaGamma δ σ η γ * (x - bγ)) =
        (Real.exp (lambdaGamma δ σ η γ * (x - bγ)))⁻¹ := by
      rw [← Real.exp_neg]
      ring_nf
    rw [hexp]
    have hexp_ne : Real.exp (lambdaGamma δ σ η γ * (x - bγ)) ≠ 0 := Real.exp_ne_zero _
    field_simp [hδ.ne', hlam_neg.ne, hγδ_pos.ne', hexp_ne]
  have hv_ratio : AntitoneOn q (Set.Ioi 0) := by
    have hq_cont : ContinuousOn q (Set.Ioi 0) :=
      (deriv_of_contDiff_two hc2).2.1.continuous.continuousOn.div
        (deriv_of_contDiff_two hc2).2.2.continuousOn fun x hx ↦ (hv_conc2 x hx).ne
    refine antitoneOn_glued_Ioi hbγ_pos hq_cont ?_ ?_
    · intro x hx y hy hxy
      rw [hq_left_eq x hx, hq_left_eq y hy]
      have hA : 2 * (δ * g1Func δ σ η x - η) < 0 := by linarith [hδg_neg x hx]
      have hB : 2 * (δ * g1Func δ σ η y - η) < 0 := by linarith [hδg_neg y hy]
      have hAB : 2 * (δ * g1Func δ σ η x - η) ≤ 2 * (δ * g1Func δ σ η y - η) := by
        have hg_xy := hg_mono.monotoneOn hx.1 hy.1 hxy
        nlinarith
      have hsub : 0 ≤ σ ^ 2 / (2 * (δ * g1Func δ σ η x - η)) -
          σ ^ 2 / (2 * (δ * g1Func δ σ η y - η)) := by
        rw [div_sub_div _ _ hA.ne hB.ne]
        exact div_nonneg (by nlinarith) (mul_pos_of_neg_of_neg hA hB).le
      linarith
    · intro x hx y hy hxy
      rw [hq_right_eq x hx, hq_right_eq y hy]
      have hexp_le : Real.exp (-lambdaGamma δ σ η γ * (x - bγ)) ≤
          Real.exp (-lambdaGamma δ σ η γ * (y - bγ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hpos : 0 < -lambdaGamma δ σ η γ := neg_pos.mpr hlam_neg
        nlinarith
      have hcoeff_neg : γ / (δ * lambdaGamma δ σ η γ) ≤ 0 :=
        (div_neg_of_pos_of_neg hγ (mul_neg_of_pos_of_neg hδ hlam_neg)).le
      linarith [mul_le_mul_of_nonpos_left hexp_le hcoeff_neg]
  have hμ : 0 < μ := by linarith
  have hxγ_set_eq : {x : ℝ | 0 < x ∧ 1 ≤ -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x)} =
      Set.Ioi 0 := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi, and_iff_left_iff_imp]
    intro hx
    have hrat_eq : ∀ t : ℝ, -μ * deriv v t / (σ ^ 2 * deriv (deriv v) t) = (-μ / σ ^ 2) * q t := by
      intro t
      dsimp only [q]
      ring
    have hleft_ge : ∀ t ∈ Set.Ioo 0 bγ,
        1 ≤ -μ * deriv v t / (σ ^ 2 * deriv (deriv v) t) := by
      intro t ht
      rw [hrat_eq t, hq_left_eq t ht]
      have hg_pos : 0 < g1Func δ σ η t :=
        div_pos (h1Func_pos hδ hσ hη ht.1) (deriv_h1Func_pos hδ hσ hη t)
      have hden_pos : 0 < 2 * (η - δ * g1Func δ σ η t) := by linarith [hδg_neg t ht]
      have hden_lt : 2 * (η - δ * g1Func δ σ η t) < 2 * η := by nlinarith
      have hcalc : (-μ / σ ^ 2) * (σ ^ 2 / (2 * (δ * g1Func δ σ η t - η))) =
          μ / (2 * (η - δ * g1Func δ σ η t)) := by
        have hne1 : δ * g1Func δ σ η t - η ≠ 0 := (hδg_neg t ht).ne
        have hne2 : η - δ * g1Func δ σ η t ≠ 0 := by linarith
        field_simp [hσ.ne', hne1, hne2]
        ring
      rw [hcalc, le_div_iff₀ hden_pos, one_mul]
      linarith
    by_cases hxb : x < bγ
    · exact hleft_ge x ⟨hx, hxb⟩
    · have ht_mem : bγ / 2 ∈ Set.Ioo 0 bγ := ⟨half_pos hbγ_pos, half_lt_self hbγ_pos⟩
      have ht_le : bγ / 2 ≤ x := by linarith [not_lt.mp hxb]
      have h1 : 1 ≤ (-μ / σ ^ 2) * q (bγ / 2) := by
        rw [← hrat_eq (bγ / 2)]
        exact hleft_ge (bγ / 2) ht_mem
      have h2 : (-μ / σ ^ 2) * q (bγ / 2) ≤ (-μ / σ ^ 2) * q x :=
        mul_le_mul_of_nonpos_left (hv_ratio ht_mem.1 hx ht_le)
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ.le) (sq_nonneg σ))
      rw [hrat_eq x]
      exact h1.trans h2
  have hxγ_eq : maxRetentionThreshold σ μ v = 0 := by
    rw [maxRetentionThreshold_def, hxγ_set_eq, csInf_Ioi]
  have hbγ_set_eq : {x : ℝ | 0 < x ∧ deriv v x < 1} = Set.Ioi bγ := by
    have hdv_anti : StrictAntiOn (deriv v) (Set.Ioi 0) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
        (deriv_of_contDiff_two hc2).2.1.continuous.continuousOn fun x hx ↦ ?_
      rw [interior_Ioi] at hx
      exact hv_conc2 x hx
    have hdv_bγ : deriv v bγ = 1 := by
      rw [hdv_right bγ le_rfl, sub_self, mul_zero, Real.exp_zero, mul_one]
      field_simp [hγδ_pos.ne']
      ring
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
    constructor
    · rintro ⟨hx, hdv⟩
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · linarith
      · have h1 := hdv_anti hx hbγ_pos hlt
        linarith
    · intro hbx
      refine ⟨hbγ_pos.trans hbx, ?_⟩
      have h1 := hdv_anti hbγ_pos (hbγ_pos.trans hbx) hbx
      linarith
  have hbγ_thresh : dividendBarrierThreshold v = bγ := by
    rw [dividendBarrierThreshold_def, hbγ_set_eq, csInf_Ioi]
  have hhjb : isHjbSolution δ σ μ η γ v := by
    refine (p1 hσ hη (by linarith) hγ hv_c2 hv_cont hv_strictMono.monotoneOn
      hv_conc2 hv_ratio (hxγ_set_eq ▸ ⟨1, zero_lt_one⟩)
      (hbγ_set_eq ▸ ⟨bγ + 1, lt_add_one bγ⟩)).mpr ?_
    rw [hxγ_eq, hbγ_thresh, isNlpdsSolution_def]
    exact ⟨hv0, fun x hx ↦ by linarith [hx.1, hx.2], hv_nlpds0⟩
  exact ⟨hhjb, hv_c2, hv_cont, hv_strictMono, hv_conc2, hv_ratio, hxγ_eq, hbγ_thresh⟩

/-- Explicit zero-barrier candidate value function `v_{\gamma, 0}(x)` in `(3.11)` for
`0 < \gamma \le \gamma_0`. -/
def highMarginZeroBarrierSol (δ σ η γ x : ℝ) : ℝ :=
  -(γ * η / (γ + δ) ^ 2) * Real.exp (lambdaGamma δ σ η γ * x) +
    (γ / (γ + δ)) * (x + η / (γ + δ))

/-- Definitional unfolding lemma for `highMarginZeroBarrierSol`. -/
theorem highMarginZeroBarrierSol_def (δ σ η γ x : ℝ) :
    highMarginZeroBarrierSol δ σ η γ x =
      -(γ * η / (γ + δ) ^ 2) * Real.exp (lambdaGamma δ σ η γ * x) +
        (γ / (γ + δ)) * (x + η / (γ + δ)) := rfl

private lemma hasDerivAt_highMarginZeroBarrierSol (δ σ η γ x : ℝ) :
    HasDerivAt (highMarginZeroBarrierSol δ σ η γ)
      (-(γ * η * lambdaGamma δ σ η γ / (γ + δ) ^ 2) * Real.exp (lambdaGamma δ σ η γ * x) +
        γ / (γ + δ)) x := by
  have h1 := (hasDerivAt_exp_mul (lambdaGamma δ σ η γ) x).const_mul (-(γ * η / (γ + δ) ^ 2))
  have h2 : HasDerivAt (fun t : ℝ ↦ (γ / (γ + δ)) * (t + η / (γ + δ))) (γ / (γ + δ)) x := by
    simpa using ((hasDerivAt_id x).add_const (η / (γ + δ))).const_mul (γ / (γ + δ))
  exact (h1.add h2).congr_deriv (by ring)

private lemma deriv_highMarginZeroBarrierSol (δ σ η γ x : ℝ) :
    deriv (highMarginZeroBarrierSol δ σ η γ) x =
      -(γ * η * lambdaGamma δ σ η γ / (γ + δ) ^ 2) * Real.exp (lambdaGamma δ σ η γ * x) +
        γ / (γ + δ) :=
  (hasDerivAt_highMarginZeroBarrierSol δ σ η γ x).deriv

private lemma hasDerivAt_deriv_highMarginZeroBarrierSol (δ σ η γ x : ℝ) :
    HasDerivAt (deriv (highMarginZeroBarrierSol δ σ η γ))
      (-(γ * η * (lambdaGamma δ σ η γ) ^ 2 / (γ + δ) ^ 2) *
        Real.exp (lambdaGamma δ σ η γ * x)) x := by
  have h_eq : deriv (highMarginZeroBarrierSol δ σ η γ) = fun t : ℝ ↦
      -(γ * η * lambdaGamma δ σ η γ / (γ + δ) ^ 2) * Real.exp (lambdaGamma δ σ η γ * t) +
        γ / (γ + δ) :=
    funext (deriv_highMarginZeroBarrierSol δ σ η γ)
  rw [h_eq]
  have h1 := (hasDerivAt_exp_mul (lambdaGamma δ σ η γ) x).const_mul
    (-(γ * η * lambdaGamma δ σ η γ / (γ + δ) ^ 2))
  convert h1.add_const (γ / (γ + δ)) using 1
  ring

private lemma deriv2_highMarginZeroBarrierSol (δ σ η γ x : ℝ) :
    deriv (deriv (highMarginZeroBarrierSol δ σ η γ)) x =
      -(γ * η * (lambdaGamma δ σ η γ) ^ 2 / (γ + δ) ^ 2) *
        Real.exp (lambdaGamma δ σ η γ * x) :=
  (hasDerivAt_deriv_highMarginZeroBarrierSol δ σ η γ x).deriv

private lemma contDiff_highMarginZeroBarrierSol (δ σ η γ : ℝ) :
    ContDiff ℝ 2 (highMarginZeroBarrierSol δ σ η γ) := by
  refine contDiff_two_of_deriv
    (fun x ↦ (hasDerivAt_highMarginZeroBarrierSol δ σ η γ x).differentiableAt)
    (fun x ↦ (hasDerivAt_deriv_highMarginZeroBarrierSol δ σ η γ x).differentiableAt) ?_
  have h_eq : deriv (deriv (highMarginZeroBarrierSol δ σ η γ)) = fun x : ℝ ↦
      -(γ * η * (lambdaGamma δ σ η γ) ^ 2 / (γ + δ) ^ 2) *
        Real.exp (lambdaGamma δ σ η γ * x) :=
    funext (deriv2_highMarginZeroBarrierSol δ σ η γ)
  rw [h_eq]
  fun_prop

/-- Solution `v_{\gamma, 0}` to the HJB equation `(2.6)` in the high-margin regime
`\mu \ge 2\eta` when `0 < \gamma \le \gamma_0` (`Proposition T1` part (ii)). -/
theorem T1_low {δ σ μ η γ : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hμη : 2 * η ≤ μ)
    (hγ : 0 < γ) (hγ0 : γ ≤ gamma0Threshold δ σ η) :
    let v := highMarginZeroBarrierSol δ σ η γ
    isHjbSolution δ σ μ η γ v ∧
    ContDiffOn ℝ 2 v (Set.Ioi 0) ∧
    ContinuousOn v (Set.Ici 0) ∧
    StrictMonoOn v (Set.Ioi 0) ∧
    (∀ x > 0, deriv (deriv v) x < 0) ∧
    AntitoneOn (fun x ↦ deriv v x / deriv (deriv v) x) (Set.Ioi 0) ∧
    maxRetentionThreshold σ μ v = 0 ∧
    dividendBarrierThreshold v = 0 := by
  dsimp only
  set v := highMarginZeroBarrierSol δ σ η γ
  have hlam_neg : lambdaGamma δ σ η γ < 0 := lambdaGamma_neg hδ.le hσ hη hγ
  have hγδ_pos : 0 < γ + δ := add_pos hγ hδ
  have hc2 : ContDiff ℝ 2 v := contDiff_highMarginZeroBarrierSol δ σ η γ
  have hv_c2 : ContDiffOn ℝ 2 v (Set.Ioi 0) := hc2.contDiffOn
  have hv_cont : ContinuousOn v (Set.Ici 0) := hc2.continuous.continuousOn
  have hv0 : v 0 = 0 := by
    dsimp only [v]
    rw [highMarginZeroBarrierSol_def, mul_zero, Real.exp_zero, mul_one, zero_add]
    field_simp [hγδ_pos.ne']
    ring
  have hv_conc_all : ∀ x : ℝ, deriv (deriv v) x < 0 := by
    intro x
    dsimp only [v]
    rw [deriv2_highMarginZeroBarrierSol]
    have h1 : 0 < (γ * η * (lambdaGamma δ σ η γ) ^ 2 / (γ + δ) ^ 2) *
        Real.exp (lambdaGamma δ σ η γ * x) :=
      mul_pos (div_pos (mul_pos (mul_pos hγ hη) (sq_pos_of_neg hlam_neg))
        (sq_pos_of_pos hγδ_pos)) (Real.exp_pos _)
    linarith
  have hv_conc2 : ∀ x > 0, deriv (deriv v) x < 0 := fun x _ ↦ hv_conc_all x
  have hv_strictMono : StrictMonoOn v (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (hv_cont.mono Set.Ioi_subset_Ici_self)
      fun x _ ↦ ?_
    dsimp only [v]
    rw [deriv_highMarginZeroBarrierSol]
    have h1 : 0 < -(γ * η * lambdaGamma δ σ η γ / (γ + δ) ^ 2) *
        Real.exp (lambdaGamma δ σ η γ * x) := by
      have hneg : γ * η * lambdaGamma δ σ η γ / (γ + δ) ^ 2 < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hγ hη) hlam_neg)
          (sq_pos_of_pos hγδ_pos)
      exact mul_pos (neg_pos.mpr hneg) (Real.exp_pos _)
    have h2 : 0 < γ / (γ + δ) := div_pos hγ hγδ_pos
    linarith
  let q : ℝ → ℝ := fun x ↦ deriv v x / deriv (deriv v) x
  have hq_eq : ∀ x : ℝ, q x = 1 / lambdaGamma δ σ η γ -
      ((γ + δ) / (η * (lambdaGamma δ σ η γ) ^ 2)) * Real.exp (-lambdaGamma δ σ η γ * x) := by
    intro x
    dsimp only [q, v]
    rw [deriv_highMarginZeroBarrierSol, deriv2_highMarginZeroBarrierSol]
    have hexp : Real.exp (-lambdaGamma δ σ η γ * x) =
        (Real.exp (lambdaGamma δ σ η γ * x))⁻¹ := by
      rw [← Real.exp_neg, neg_mul]
    rw [hexp]
    have hexp_ne : Real.exp (lambdaGamma δ σ η γ * x) ≠ 0 := Real.exp_ne_zero _
    field_simp [hγ.ne', hη.ne', hlam_neg.ne, hγδ_pos.ne', hexp_ne]
    ring
  have hv_ratio_all : Antitone q := by
    intro x y hxy
    rw [hq_eq x, hq_eq y]
    have hexp_le : Real.exp (-lambdaGamma δ σ η γ * x) ≤
        Real.exp (-lambdaGamma δ σ η γ * y) := by
      refine Real.exp_le_exp.mpr ?_
      have hpos : 0 < -lambdaGamma δ σ η γ := neg_pos.mpr hlam_neg
      nlinarith
    have hcoeff_pos : 0 ≤ (γ + δ) / (η * (lambdaGamma δ σ η γ) ^ 2) :=
      (div_pos hγδ_pos (mul_pos hη (sq_pos_of_neg hlam_neg))).le
    linarith [mul_le_mul_of_nonneg_left hexp_le hcoeff_pos]
  have hv_ratio : AntitoneOn q (Set.Ioi 0) := hv_ratio_all.antitoneOn _
  have hq_zero : q 0 = -σ ^ 2 / (2 * η) := by
    rw [hq_eq 0, mul_zero, Real.exp_zero, mul_one]
    have hlam_quad := lambdaGamma_quad_eq (η := η) (add_pos hδ hγ).le hσ.ne'
    field_simp [hlam_neg.ne, hη.ne']
    linarith
  have hμ : 0 < μ := by linarith
  have hxγ_set_eq : {x : ℝ | 0 < x ∧ 1 ≤ -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x)} =
      Set.Ioi 0 := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi, and_iff_left_iff_imp]
    intro hx
    have hrat : -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x) = (-μ / σ ^ 2) * q x := by
      dsimp only [q]
      ring
    have hle_zero : q x ≤ -σ ^ 2 / (2 * η) := by
      rw [← hq_zero]
      exact hv_ratio_all hx.le
    have hge_one : 1 ≤ (-μ / σ ^ 2) * q x := by
      have h1 : (-μ / σ ^ 2) * (-σ ^ 2 / (2 * η)) ≤ (-μ / σ ^ 2) * q x :=
        mul_le_mul_of_nonpos_left hle_zero
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ.le) (sq_nonneg σ))
      have h2 : (-μ / σ ^ 2) * (-σ ^ 2 / (2 * η)) = μ / (2 * η) := by
        field_simp [hσ.ne', hη.ne']
      have h3 : 1 ≤ μ / (2 * η) := (one_le_div (by positivity)).mpr hμη
      linarith
    rwa [hrat]
  have hxγ_eq : maxRetentionThreshold σ μ v = 0 := by
    rw [maxRetentionThreshold_def, hxγ_set_eq, csInf_Ioi]
  have hdv_zero_le : deriv v 0 ≤ 1 := by
    dsimp only [v]
    rw [deriv_highMarginZeroBarrierSol, mul_zero, Real.exp_zero, mul_one]
    obtain ⟨hf_mono, _, _, _, _, hγ0_pos, hf_zero⟩ := l2 hδ hσ hη
    have hf_le : f1Func δ σ η γ ≤ 0 := by
      rw [← hf_zero]
      exact hf_mono.monotoneOn hγ hγ0_pos hγ0
    have hdiff : 1 - (-(γ * η * lambdaGamma δ σ η γ / (γ + δ) ^ 2) + γ / (γ + δ)) =
        (lambdaGamma δ σ η γ * δ / (γ + δ)) * f1Func δ σ η γ := by
      rw [f1Func_def]
      field_simp [hγδ_pos.ne', hlam_neg.ne, hδ.ne']
      ring
    have hcoeff : lambdaGamma δ σ η γ * δ / (γ + δ) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hlam_neg hδ) hγδ_pos
    have hnonneg : 0 ≤ (lambdaGamma δ σ η γ * δ / (γ + δ)) * f1Func δ σ η γ :=
      mul_nonneg_of_nonpos_of_nonpos hcoeff.le hf_le
    linarith
  have hbγ_set_eq : {x : ℝ | 0 < x ∧ deriv v x < 1} = Set.Ioi 0 := by
    have hdv_anti : StrictAnti (deriv v) := strictAnti_of_deriv_neg hv_conc_all
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi, and_iff_left_iff_imp]
    intro hx
    exact (hdv_anti hx).trans_le hdv_zero_le
  have hbγ_eq : dividendBarrierThreshold v = 0 := by
    rw [dividendBarrierThreshold_def, hbγ_set_eq, csInf_Ioi]
  have hhjb : isHjbSolution δ σ μ η γ v := by
    refine (p1 hσ hη (by linarith) hγ hv_c2 hv_cont hv_strictMono.monotoneOn
      hv_conc2 hv_ratio (hxγ_set_eq ▸ ⟨1, zero_lt_one⟩)
      (hbγ_set_eq ▸ ⟨1, zero_lt_one⟩)).mpr ?_
    rw [hxγ_eq, hbγ_eq, isNlpdsSolution_def]
    refine ⟨hv0, fun x hx ↦ by linarith [hx.1, hx.2], fun x hx ↦ ?_⟩
    rw [ite_eq_left (Set.mem_Ioi.mp hx), hv0, sub_zero, add_zero]
    dsimp only [v]
    rw [highMarginZeroBarrierSol_def, deriv_highMarginZeroBarrierSol,
      deriv2_highMarginZeroBarrierSol]
    have hlam_quad := lambdaGamma_quad_eq (η := η) (add_pos hδ hγ).le hσ.ne'
    set lam := lambdaGamma δ σ η γ
    have hcalc : (1 / 2) * σ ^ 2 * (-(γ * η * lam ^ 2 / (γ + δ) ^ 2) * Real.exp (lam * x)) +
        η * (-(γ * η * lam / (γ + δ) ^ 2) * Real.exp (lam * x) + γ / (γ + δ)) -
        δ * (-(γ * η / (γ + δ) ^ 2) * Real.exp (lam * x) +
          (γ / (γ + δ)) * (x + η / (γ + δ))) +
        γ * (x - (-(γ * η / (γ + δ) ^ 2) * Real.exp (lam * x) +
          (γ / (γ + δ)) * (x + η / (γ + δ)))) =
        -(γ * η / (γ + δ) ^ 2) *
          ((1 / 2) * σ ^ 2 * lam ^ 2 + η * lam - (δ + γ)) * Real.exp (lam * x) := by
      field_simp [hγδ_pos.ne']
      ring
    rw [hcalc, hlam_quad]
    ring
  exact ⟨hhjb, hv_c2, hv_cont, hv_strictMono, hv_conc2, hv_ratio, hxγ_eq, hbγ_eq⟩

/-- Complete characterization of optimal value candidates and free-boundary thresholds in the
high-margin non-cheap reinsurance case `\mu \ge 2\eta` (`Proposition T1`). -/
theorem T1 {δ σ μ η γ : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hμη : 2 * η ≤ μ) (hγ : 0 < γ) :
    (gamma0Threshold δ σ η < γ →
      let bγ := highMarginBarrier δ σ η γ
      let v := highMarginSol δ σ η γ bγ
      isHjbSolution δ σ μ η γ v ∧
      ContDiffOn ℝ 2 v (Set.Ioi 0) ∧
      ContinuousOn v (Set.Ici 0) ∧
      StrictMonoOn v (Set.Ioi 0) ∧
      (∀ x > 0, deriv (deriv v) x < 0) ∧
      AntitoneOn (fun x ↦ deriv v x / deriv (deriv v) x) (Set.Ioi 0) ∧
      maxRetentionThreshold σ μ v = 0 ∧
      dividendBarrierThreshold v = bγ) ∧
    (γ ≤ gamma0Threshold δ σ η →
      let v := highMarginZeroBarrierSol δ σ η γ
      isHjbSolution δ σ μ η γ v ∧
      ContDiffOn ℝ 2 v (Set.Ioi 0) ∧
      ContinuousOn v (Set.Ici 0) ∧
      StrictMonoOn v (Set.Ioi 0) ∧
      (∀ x > 0, deriv (deriv v) x < 0) ∧
      AntitoneOn (fun x ↦ deriv v x / deriv (deriv v) x) (Set.Ioi 0) ∧
      maxRetentionThreshold σ μ v = 0 ∧
      dividendBarrierThreshold v = 0) :=
  ⟨fun hgt ↦ T1_high hδ hσ hη hμη hγ hgt, fun hle ↦ T1_low hδ hσ hη hμη hγ hle⟩

end HighMarginHjbSolutions

end Papers.arxiv_2312_17131
