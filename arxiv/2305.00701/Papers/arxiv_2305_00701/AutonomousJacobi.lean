module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattia Scomparin, "First integrals of
   nonlinear differential equations from nonlocal constants", arXiv:2305.00701 (v1),
   https://arxiv.org/abs/2305.00701v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00701.NonlocalLagrangian
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Autonomous Jacobi Equation and Painlevé–Gambier Applications

This module formalizes Section 2 and Subsection 2.1 of
Mattia Scomparin's *"First integrals of nonlinear differential equations from nonlocal constants"*
(`arXiv:2305.00701v1`):

1. **Autonomous Jacobi-type ODE and autonomous Lagrangian**: Specializing the Jacobi-type equation
   and Nucci–Tamizhmani Lagrangian to time-independent coefficients `φ(x)` and `B(x)` yields the
   autonomous ODE `x'' + (1 / 2) φ'(x) x'² + B(x) = 0` and Lagrangian
   `L(x, v) = (1 / 2) exp(φ(x)) v² + δ₂(x)` subject to `δ₂'(x) = -exp(φ(x)) B(x)`.
2. **Gorni–Zampieri nonlocal reduction and first integral**: Using the autonomous exponential-shift
   family with `a(x) = exp(-φ(x) / 2)` and `b(x) = -(1 / 2) φ'(x) Bbar(x) - Bbar'(x)` (where
   `B = b Bbar`), the Gorni–Zampieri nonlocal constant reduces up to a boundary constant to the
   nonlocal factor `(x' + σ Bbar(x)) exp(φ(x) / 2) exp(σ ∫_{t₀}^t b(x(τ)) dτ)` (`σ² = 1`).
   Multiplying the `σ = ±1` factors gives the local first integral
   `I(x, v) = (1 / 2) v² exp(φ(x)) - δ₂(x)`, which is conserved unconditionally along all solutions
   of the autonomous Jacobi equation.
3. **Autonomous Painlevé–Gambier equations**: Specializing to `φ(x) = -α log x` and `B(x) = β x^n`
   on `x > 0` recovers the first integral, the repaired nonlocal constant (together with a concrete
   counterexample for the sign discrepancy in the published exponent when `γ > 0`), and the
   zero-energy power-law solutions, instantiated explicitly for Painlevé–Gambier XVIII, XXI, and
   XXII.

## Main declarations

* `autonomousJacobiResidual`, `IsAutonomousJacobiSolOn`, `autonomousLagrangian`,
  `isEulerLagrangeSolOn_autonomousLagrangian_iff`: autonomous Jacobi ODE, Lagrangian, and
  variational equivalence.
* `autonomousShiftFamily`, `autonomousFactor`, `gorniZampieriNonlocalConst_autonomous_eq`,
  `hasDerivAt_autonomousFactor`, `autonomousFactor_eq_const`, `autonomousBbar_ode_eq`,
  `autonomousBbar_integral_eq`: nonlocal-constant reduction, conservation, and `Bbar` relations.
* `autonomousFirstIntegral`, `autonomousFirstIntegral_eq_half_mul_factors`,
  `hasDerivAt_autonomousFirstIntegral`, `autonomousFirstIntegral_eq_const`,
  `autonomousFirstIntegral_witness`: factorization, unconditional conservation, and concrete
  non-vacuity witness for the autonomous first integral.
* `painleveGambierResidual`, `IsPainleveGambierSolOn`,
  `isPainleveGambierSolOn_iff_isAutonomousJacobiSolOn`, `painleveGamma`, `painleveFirstIntegral`,
  `painleveFirstIntegral_eq_const`: autonomous Painlevé–Gambier family and its first integral.
* `painleveNonlocalWrong`, `painleveNonlocalRepaired`, `painleveNonlocalWrong_not_const_xxii`,
  `painleveNonlocalRepaired_eq_const`, `painleveNonlocalRepaired_eq_wrong_of_gamma_neg`:
  repaired Painlevé–Gambier nonlocal constant, sign agreement for `γ < 0`, and counterexample for
  Painlevé–Gambier XXII (`γ = 4 > 0`).
* `painleveSigma`, `painleveSigma_eq`, `painlevePowerSolution`, `painlevePowerSolutionVerbatim`,
  `isPainleveGambierSolOn_painlevePowerSolution`, `painlevePowerSolutionVerbatim_nonpos_witness`,
  `painleveFirstIntegral_painlevePowerSolution_eq_zero`, and XVIII/XXI/XXII specializations.

## Source correspondence

* `scomparin_nonlocal_jacobi.tex` (`arXiv:2305.00701v1`, Section 2):
  * `\eqref{eq:reom}`, `\eqref{eq:rL}`, `\eqref{eq:constrL}` (lines 118–129):
    `autonomousJacobiResidual`, `IsAutonomousJacobiSolOn`, `autonomousLagrangian`,
    `isEulerLagrangeSolOn_autonomousLagrangian_iff`.
  * `\eqref{eq:pert}`–`\eqref{eq:I4}`, `\eqref{eq:a}`, `\eqref{eq:b}`, `\eqref{eq:rBbar}`
    (lines 140–181): `autonomousShiftFamily`, `autonomousFactor`,
    `gorniZampieriNonlocalConst_autonomous_eq`, `hasDerivAt_autonomousFactor`,
    `autonomousFactor_eq_const`, `autonomousBbar_ode_eq`, `autonomousBbar_integral_eq`.
  * Theorem `\ref{teo:xxx}`, `\eqref{eq:I}` (lines 183–192): `autonomousFirstIntegral`,
    `autonomousFirstIntegral_eq_half_mul_factors`, `autonomousFirstIntegral_eq_const`.
  * Subsection 2.1 `\label{sec:oiu}`, `\eqref{eq:Painleve}`–`\eqref{eq:xkre}` (lines 196–242):
    `painleveGambierResidual`, `IsPainleveGambierSolOn`, `painleveGamma`, `painleveFirstIntegral`,
    `painleveFirstIntegral_eq_const`, `painleveNonlocalRepaired_eq_const`, `painleveSigma`,
    `painlevePowerSolution`, `painlevePowerSolutionVerbatim`, and XVIII/XXI/XXII specializations.

## Formalization notes

* In `arXiv:2305.00701v1`, Subsection 2.1, `\eqref{eq:r1}` (line 226), the exponent of the
  nonlocal constant is written as `∓ √(β / γ) ∫ x^{(n-1)/2} dτ`. Because
  `b(x) = (√(β γ) / γ) x^{(n-1)/2}`, we have `√(β γ) / γ = -√(β / γ)` when `γ < 0`
  (covering equations XVIII and XXI), whereas for `γ > 0` (including equation XXII, where `γ = 4`)
  the sign is `√(β γ) / γ = +√(β / γ)`. The `γ > 0` sign discrepancy is recorded in
  `painleveNonlocalWrong_not_const_xxii` (using the XXII solution `x(t) = t²` on `(0, ∞)`), and
  the unified sign-consistent formula `painleveNonlocalRepaired` is proved conserved for all signs
  of `γ` with `β γ > 0` in `painleveNonlocalRepaired_eq_const`.
-/

@[expose] public section

namespace Papers.arxiv_2305_00701

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

/-! ### 1. Autonomous Jacobi Equation and Autonomous Lagrangian -/

section AutonomousJacobi

/-- Pointwise residual of the autonomous Jacobi-type ODE
`x''(t) + (1 / 2) φ'(x(t)) x'(t)² + B(x(t))`, realized as the time-independent specialization of
`jacobiResidual`. -/
noncomputable def autonomousJacobiResidual (φ B : ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  jacobiResidual (fun p ↦ φ p.2) (fun p ↦ B p.2) x t

/-- Definitional unfolding of `autonomousJacobiResidual`. -/
theorem autonomousJacobiResidual_def (φ B : ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    autonomousJacobiResidual φ B x t = jacobiResidual (fun p ↦ φ p.2) (fun p ↦ B p.2) x t := rfl

/-- Explicit expanded form of `autonomousJacobiResidual`. -/
theorem autonomousJacobiResidual_eq (φ B : ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    autonomousJacobiResidual φ B x t =
      deriv (deriv x) t + (1 / 2) * deriv φ (x t) * deriv x t ^ 2 + B (x t) := by
  rw [autonomousJacobiResidual_def, jacobiResidual_def, partialSnd_comp_snd, partialFst_comp_snd]
  ring

/-- Predicate stating that `x : ℝ → ℝ` is a `C²` solution of the autonomous Jacobi-type ODE with
parameters `φ, B : ℝ → ℝ` on `J : Set ℝ`. -/
def IsAutonomousJacobiSolOn (φ B : ℝ → ℝ) (x : ℝ → ℝ) (J : Set ℝ) : Prop :=
  IsJacobiSolOn (fun p ↦ φ p.2) (fun p ↦ B p.2) x J

/-- Characterizes `IsAutonomousJacobiSolOn` in terms of `C²` regularity and pointwise vanishing of
`autonomousJacobiResidual`. -/
@[simp, grind =]
theorem isAutonomousJacobiSolOn_iff (φ B : ℝ → ℝ) (x : ℝ → ℝ) (J : Set ℝ) :
    IsAutonomousJacobiSolOn φ B x J ↔
      ContDiffOn ℝ 2 x J ∧ ∀ t ∈ J, autonomousJacobiResidual φ B x t = 0 :=
  isJacobiSolOn_iff (fun p ↦ φ p.2) (fun p ↦ B p.2) x J

/-- Autonomous Nucci–Tamizhmani Lagrangian `L(x, v) = (1 / 2) exp(φ(x)) v² + δ₂(x)`. -/
noncomputable def autonomousLagrangian (φ δ₂ : ℝ → ℝ) (t : ℝ) (xv : ℝ × ℝ) : ℝ :=
  nucciLagrangian (fun p ↦ φ p.2) (fun _ ↦ 0) (fun p ↦ δ₂ p.2) t xv

/-- Definitional unfolding of `autonomousLagrangian`. -/
theorem autonomousLagrangian_def (φ δ₂ : ℝ → ℝ) (t : ℝ) (xv : ℝ × ℝ) :
    autonomousLagrangian φ δ₂ t xv =
      nucciLagrangian (fun p ↦ φ p.2) (fun _ ↦ 0) (fun p ↦ δ₂ p.2) t xv := rfl

/-- Pointwise evaluation of `autonomousLagrangian`. -/
@[simp, grind =]
theorem autonomousLagrangian_apply (φ δ₂ : ℝ → ℝ) (t x v : ℝ) :
    autonomousLagrangian φ δ₂ t (x, v) = (1 / 2) * Real.exp (φ x) * v ^ 2 + δ₂ x := by
  rw [autonomousLagrangian_def, nucciLagrangian_apply, zero_mul, add_zero]

/-- **Autonomous variational equivalence**: when `φ, δ₂` are `C¹` on an open set `U ⊆ ℝ` with
`δ₂'(q) = -exp(φ(q)) B(q)` on `U`, a `C²` curve `x` mapping an open set `J` into `U` solves the
Euler–Lagrange equation for `autonomousLagrangian φ δ₂` if and only if it solves the autonomous
Jacobi-type equation with parameters `φ` and `B`. -/
theorem isEulerLagrangeSolOn_autonomousLagrangian_iff {U J : Set ℝ} (hU : IsOpen U) (hJ : IsOpen J)
    {φ B δ₂ : ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ U) (hδ₂ : ContDiffOn ℝ 1 δ₂ U)
    (hcompat : ∀ q ∈ U, deriv δ₂ q = -Real.exp (φ q) * B q)
    {x : ℝ → ℝ} (hmap : ∀ s ∈ J, x s ∈ U) :
    IsEulerLagrangeSolOn (autonomousLagrangian φ δ₂) x J ↔ IsAutonomousJacobiSolOn φ B x J := by
  have hΩ : IsOpen ((univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hU
  have hφ₂ : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ φ p.2) (univ ×ˢ U) :=
    hφ.comp (contDiffOn_snd (E := ℝ) (F := ℝ)) fun _ hp ↦ hp.2
  have hδ₂₂ : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ δ₂ p.2) (univ ×ˢ U) :=
    hδ₂.comp (contDiffOn_snd (E := ℝ) (F := ℝ)) fun _ hp ↦ hp.2
  have hcompat₂ : ∀ p ∈ univ ×ˢ U,
      partialFst (fun _ : ℝ × ℝ ↦ (0 : ℝ)) p - partialSnd (fun q : ℝ × ℝ ↦ δ₂ q.2) p =
        Real.exp (φ p.2) * B p.2 := by
    intro p hp
    rw [partialFst_const, partialSnd_comp_snd, hcompat p.2 hp.2]
    ring
  have hL : autonomousLagrangian φ δ₂ =
      nucciLagrangian (fun p ↦ φ p.2) (fun _ ↦ 0) (fun p ↦ δ₂ p.2) := by
    ext t xv
    exact autonomousLagrangian_def φ δ₂ t xv
  rw [hL]
  exact isEulerLagrangeSolOn_nucciLagrangian_iff_isJacobiSolOn hΩ hφ₂ contDiffOn_const hδ₂₂
    hcompat₂ hJ fun s hs ↦ ⟨mem_univ s, hmap s hs⟩

end AutonomousJacobi

/-! ### 2. Gorni–Zampieri Nonlocal Reduction and Autonomous First Integral -/

section AutonomousReduction

/-- Autonomous exponential-shift one-parameter perturbed motion family
`x_ε(t) = x(t) + ε a(x(t)) exp(σ ∫_{t₀}^t b(x(τ)) dτ)`. -/
noncomputable def autonomousShiftFamily (a b : ℝ → ℝ) (x : ℝ → ℝ) (t₀ σ : ℝ) : ℝ → ℝ → ℝ :=
  expShiftFamily (fun p ↦ a p.2) (fun p ↦ b p.2) x t₀ σ

/-- Definitional unfolding of `autonomousShiftFamily`. -/
theorem autonomousShiftFamily_def (a b : ℝ → ℝ) (x : ℝ → ℝ) (t₀ σ : ℝ) :
    autonomousShiftFamily a b x t₀ σ =
      expShiftFamily (fun p ↦ a p.2) (fun p ↦ b p.2) x t₀ σ := rfl

/-- Pointwise evaluation of `autonomousShiftFamily`. -/
@[simp, grind =]
theorem autonomousShiftFamily_apply (a b : ℝ → ℝ) (x : ℝ → ℝ) (t₀ σ ε t : ℝ) :
    autonomousShiftFamily a b x t₀ σ ε t =
      x t + ε * a (x t) * Real.exp (σ * ∫ τ in t₀..t, b (x τ)) :=
  expShiftFamily_apply (fun p ↦ a p.2) (fun p ↦ b p.2) x t₀ σ ε t

/-- Nonlocal factor `(x'(t) + σ Bbar(x(t))) exp(φ(x(t)) / 2) exp(σ ∫_{t₀}^t b(x(τ)) dτ)`
produced by the autonomous Gorni–Zampieri reduction. -/
noncomputable def autonomousFactor (Bbar φ b : ℝ → ℝ) (x : ℝ → ℝ) (t₀ σ t : ℝ) : ℝ :=
  (deriv x t + σ * Bbar (x t)) * Real.exp (φ (x t) / 2) *
    Real.exp (σ * ∫ τ in t₀..t, b (x τ))

/-- Definitional unfolding of `autonomousFactor`. -/
theorem autonomousFactor_def (Bbar φ b : ℝ → ℝ) (x : ℝ → ℝ) (t₀ σ t : ℝ) :
    autonomousFactor Bbar φ b x t₀ σ t =
      (deriv x t + σ * Bbar (x t)) * Real.exp (φ (x t) / 2) *
        Real.exp (σ * ∫ τ in t₀..t, b (x τ)) := rfl

private lemma continuousOn_deriv_of_contDiffOn_one {U : Set ℝ} (hU : IsOpen U)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f U) : ContinuousOn (deriv f) U := by
  have hconst : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) U := continuousOn_const
  refine ((hf.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply hconst).congr fun q hq ↦ ?_
  have hfd := ((hf.contDiffAt (hU.mem_nhds hq)).differentiableAt one_ne_zero).hasFDerivAt
  exact (hfd.comp_hasDerivAt q (hasDerivAt_id q)).deriv.symm

private lemma hasDerivAt_of_contDiffOn_one {U : Set ℝ} (hU : IsOpen U)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f U) {q : ℝ} (hq : q ∈ U) :
    HasDerivAt f (deriv f q) q :=
  ((hf.contDiffAt (hU.mem_nhds hq)).differentiableAt one_ne_zero).hasDerivAt

private lemma hasDerivAt_exp_int {J : Set ℝ} (hJ : IsOpen J) (hJc : Convex ℝ J)
    {g : ℝ → ℝ} (hg : ContinuousOn g J) {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) (σ : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (σ * ∫ τ in t₀..s, g τ))
      (Real.exp (σ * ∫ τ in t₀..t, g τ) * (σ * g t)) t := by
  have hint : HasDerivAt (fun s ↦ ∫ τ in t₀..s, g τ) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right
      ((hg.mono (hJc.ordConnected.uIcc_subset ht₀ ht)).intervalIntegrable)
      (hg.stronglyMeasurableAtFilter hJ t ht)
      (hg.continuousAt (hJ.mem_nhds ht))
  exact (hint.const_mul σ).exp

/-- **Autonomous Gorni–Zampieri reduction**: with `a(q) = exp(-φ(q) / 2)`,
`b(q) = -(1 / 2) φ'(q) Bbar(q) - Bbar'(q)`, `B(q) = b(q) Bbar(q)`, `δ₂'(q) = -exp(φ(q)) B(q)`,
and `σ² = 1`, the Gorni–Zampieri nonlocal constant for `autonomousLagrangian φ δ₂` and
`autonomousShiftFamily a b x t₀ σ` evaluates to `autonomousFactor Bbar φ b x t₀ σ t` minus the
boundary constant `σ Bbar(x(t₀)) exp(φ(x(t₀)) / 2)`. -/
theorem gorniZampieriNonlocalConst_autonomous_eq {U J : Set ℝ} (hU : IsOpen U) (hJ : IsOpen J)
    (hJc : Convex ℝ J) {φ B Bbar δ₂ b : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ U) (hBbar : ContDiffOn ℝ 1 Bbar U) (hδ₂ : ContDiffOn ℝ 1 δ₂ U)
    (hb : ∀ q ∈ U, b q = -(1 / 2) * deriv φ q * Bbar q - deriv Bbar q)
    (hB : ∀ q ∈ U, B q = b q * Bbar q)
    (hcompat : ∀ q ∈ U, deriv δ₂ q = -Real.exp (φ q) * B q)
    {x : ℝ → ℝ} (hx : ContDiffOn ℝ 2 x J) (hmap : ∀ s ∈ J, x s ∈ U)
    {t₀ t σ : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) (hσ : σ ^ 2 = 1) :
    gorniZampieriNonlocalConst (autonomousLagrangian φ δ₂)
        (autonomousShiftFamily (fun q ↦ Real.exp (-φ q / 2)) b x t₀ σ) t₀ t =
      autonomousFactor Bbar φ b x t₀ σ t -
        σ * Bbar (x t₀) * Real.exp (φ (x t₀) / 2) := by
  let a : ℝ → ℝ := fun q ↦ Real.exp (-φ q / 2)
  let E : ℝ → ℝ := fun s ↦ Real.exp (σ * ∫ τ in t₀..s, b (x τ))
  let F : ℝ → ℝ := fun s ↦ -σ * Bbar (x s) * Real.exp (φ (x s) / 2) * E s
  have hbx_cont : ContinuousOn (fun s ↦ b (x s)) J := by
    have hb_cont : ContinuousOn b U :=
      (((continuousOn_const.mul (continuousOn_deriv_of_contDiffOn_one hU hφ)).mul
        hBbar.continuousOn).sub (continuousOn_deriv_of_contDiffOn_one hU hBbar)).congr
        fun q hq ↦ hb q hq
    exact hb_cont.comp (hx.continuousOn) hmap
  have hE_deriv : ∀ s ∈ J, HasDerivAt E (E s * (σ * b (x s))) s :=
    fun s hs ↦ hasDerivAt_exp_int hJ hJc hbx_cont ht₀ hs σ
  have hF_deriv : ∀ s ∈ J, HasDerivAt F (perturbedVariation (autonomousLagrangian φ δ₂)
      (autonomousShiftFamily a b x t₀ σ) s) s := by
    intro s hs
    have hx_at : ContDiffAt ℝ 2 x s := hx.contDiffAt (hJ.mem_nhds hs)
    have hx1 : HasDerivAt x (deriv x s) s := (hx_at.differentiableAt two_ne_zero).hasDerivAt
    have hφq : HasDerivAt φ (deriv φ (x s)) (x s) :=
      hasDerivAt_of_contDiffOn_one hU hφ (hmap s hs)
    have hBbarq : HasDerivAt Bbar (deriv Bbar (x s)) (x s) :=
      hasDerivAt_of_contDiffOn_one hU hBbar (hmap s hs)
    have hδ₂q : HasDerivAt δ₂ (deriv δ₂ (x s)) (x s) :=
      hasDerivAt_of_contDiffOn_one hU hδ₂ (hmap s hs)
    have hφx : HasDerivAt (fun τ ↦ φ (x τ)) (deriv φ (x s) * deriv x s) s := hφq.comp s hx1
    have hax : HasDerivAt (fun τ ↦ a (x τ))
        (a (x s) * (-(deriv φ (x s) * deriv x s) / 2)) s := by
      exact (hφx.neg.div_const 2).exp
    have hg : HasDerivAt (fun τ ↦ a (x τ) * E τ)
        (a (x s) * (-(deriv φ (x s) * deriv x s) / 2) * E s +
          a (x s) * (E s * (σ * b (x s)))) s :=
      hax.fun_mul (hE_deriv s hs)
    have hvel_fam : ∀ ε : ℝ, deriv (autonomousShiftFamily a b x t₀ σ ε) s =
        deriv x s + ε * (a (x s) * (-(deriv φ (x s) * deriv x s) / 2) * E s +
          a (x s) * (E s * (σ * b (x s)))) := by
      intro ε
      have hfam_eq : autonomousShiftFamily a b x t₀ σ ε =
          fun τ ↦ x τ + ε * (a (x τ) * E τ) := by
        ext τ
        rw [autonomousShiftFamily_apply]
        ring
      rw [hfam_eq]
      exact (hx1.add (hg.const_mul ε)).deriv
    have hpos_ε : HasDerivAt (fun ε ↦ autonomousShiftFamily a b x t₀ σ ε s)
        (a (x s) * E s) 0 := by
      have h := hasDerivAt_expShiftFamily_param (fun p ↦ a p.2) (fun p ↦ b p.2) x t₀ σ s
      exact h
    have hvel_ε : HasDerivAt (fun ε ↦ deriv (autonomousShiftFamily a b x t₀ σ ε) s)
        (a (x s) * (-(deriv φ (x s) * deriv x s) / 2) * E s +
          a (x s) * (E s * (σ * b (x s)))) 0 := by
      have hfun : (fun ε ↦ deriv (autonomousShiftFamily a b x t₀ σ ε) s) =
          fun ε ↦ deriv x s + ε * (a (x s) * (-(deriv φ (x s) * deriv x s) / 2) * E s +
            a (x s) * (E s * (σ * b (x s)))) := funext hvel_fam
      rw [hfun]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const _).const_add (deriv x s)
    have h0_pos : autonomousShiftFamily a b x t₀ σ 0 s = x s := by
      simp [autonomousShiftFamily_apply]
    have h0_vel : deriv (autonomousShiftFamily a b x t₀ σ 0) s = deriv x s := by
      rw [hvel_fam 0]
      ring
    have hφ_ε : HasDerivAt (fun ε ↦ φ (autonomousShiftFamily a b x t₀ σ ε s))
        (deriv φ (x s) * (a (x s) * E s)) 0 := by
      have hφq' : HasDerivAt φ (deriv φ (x s)) (autonomousShiftFamily a b x t₀ σ 0 s) := by
        rwa [h0_pos]
      exact hφq'.comp 0 hpos_ε
    have hδ₂_ε : HasDerivAt (fun ε ↦ δ₂ (autonomousShiftFamily a b x t₀ σ ε s))
        (deriv δ₂ (x s) * (a (x s) * E s)) 0 := by
      have hδ₂q' : HasDerivAt δ₂ (deriv δ₂ (x s)) (autonomousShiftFamily a b x t₀ σ 0 s) := by
        rwa [h0_pos]
      exact hδ₂q'.comp 0 hpos_ε
    have hexp_ε : HasDerivAt (fun ε ↦ Real.exp (φ (autonomousShiftFamily a b x t₀ σ ε s)))
        (Real.exp (φ (x s)) * (deriv φ (x s) * (a (x s) * E s))) 0 := by
      simpa [h0_pos] using hφ_ε.exp
    have hv2_ε : HasDerivAt (fun ε ↦ deriv (autonomousShiftFamily a b x t₀ σ ε) s ^ 2)
        (2 * deriv x s * (a (x s) * (-(deriv φ (x s) * deriv x s) / 2) * E s +
          a (x s) * (E s * (σ * b (x s))))) 0 := by
      have hsq := (hvel_ε.pow 2)
      rw [h0_vel] at hsq
      convert hsq using 1
      ring
    have hL_ε : HasDerivAt
        (fun ε ↦ autonomousLagrangian φ δ₂ s
          (autonomousShiftFamily a b x t₀ σ ε s, deriv (autonomousShiftFamily a b x t₀ σ ε) s))
        ((1 / 2) *
          ((Real.exp (φ (x s)) * (deriv φ (x s) * (a (x s) * E s))) * deriv x s ^ 2 +
            Real.exp (φ (x s)) *
              (2 * deriv x s * (a (x s) * (-(deriv φ (x s) * deriv x s) / 2) * E s +
                a (x s) * (E s * (σ * b (x s)))))) +
          deriv δ₂ (x s) * (a (x s) * E s)) 0 := by
      have hfun : (fun ε ↦ autonomousLagrangian φ δ₂ s
          (autonomousShiftFamily a b x t₀ σ ε s, deriv (autonomousShiftFamily a b x t₀ σ ε) s)) =
          fun ε ↦ (1 / 2) * (Real.exp (φ (autonomousShiftFamily a b x t₀ σ ε s)) *
            deriv (autonomousShiftFamily a b x t₀ σ ε) s ^ 2) +
            δ₂ (autonomousShiftFamily a b x t₀ σ ε s) := by
        ext ε
        rw [autonomousLagrangian_apply]
        ring
      rw [hfun]
      have hmul := hexp_ε.fun_mul hv2_ε
      rw [h0_pos, h0_vel] at hmul
      exact (hmul.const_mul (1 / 2)).add hδ₂_ε
    have hpert_val : perturbedVariation (autonomousLagrangian φ δ₂)
        (autonomousShiftFamily a b x t₀ σ) s =
        (σ * b (x s) * deriv x s - B (x s)) * Real.exp (φ (x s) / 2) * E s := by
      rw [perturbedVariation_def, hL_ε.deriv, hcompat (x s) (hmap s hs)]
      have hexp_mul : Real.exp (φ (x s)) * a (x s) = Real.exp (φ (x s) / 2) := by
        dsimp only [a]
        rw [← Real.exp_add]
        congr 1
        ring
      linear_combination
        (σ * b (x s) * deriv x s - B (x s)) * E s * hexp_mul
    have hF_s : HasDerivAt F
        (((-σ * (deriv Bbar (x s) * deriv x s)) * Real.exp (φ (x s) / 2) +
            (-σ * Bbar (x s)) * (Real.exp (φ (x s) / 2) * (deriv φ (x s) * deriv x s / 2))) *
            E s +
          (-σ * Bbar (x s) * Real.exp (φ (x s) / 2)) * (E s * (σ * b (x s)))) s := by
      have h1 : HasDerivAt (fun τ ↦ -σ * Bbar (x τ))
          (-σ * (deriv Bbar (x s) * deriv x s)) s :=
        (hBbarq.comp s hx1).const_mul (-σ)
      have h2 : HasDerivAt (fun τ ↦ Real.exp (φ (x τ) / 2))
          (Real.exp (φ (x s) / 2) * (deriv φ (x s) * deriv x s / 2)) s :=
        (hφx.div_const 2).exp
      exact (h1.fun_mul h2).fun_mul (hE_deriv s hs)
    refine hF_s.congr_deriv ?_
    rw [hpert_val, hB (x s) (hmap s hs)]
    have hbt := hb (x s) (hmap s hs)
    linear_combination
      -σ * deriv x s * Real.exp (φ (x s) / 2) * E s * hbt -
        b (x s) * Bbar (x s) * Real.exp (φ (x s) / 2) * E s * hσ
  have hpert_cont : ContinuousOn
      (perturbedVariation (autonomousLagrangian φ δ₂) (autonomousShiftFamily a b x t₀ σ)) J := by
    have hF'_cont : ContinuousOn (fun s ↦
        ((-σ * (deriv Bbar (x s) * deriv x s)) * Real.exp (φ (x s) / 2) +
            (-σ * Bbar (x s)) * (Real.exp (φ (x s) / 2) * (deriv φ (x s) * deriv x s / 2))) *
            E s +
          (-σ * Bbar (x s) * Real.exp (φ (x s) / 2)) * (E s * (σ * b (x s)))) J := by
      have hx_cont : ContinuousOn x J := hx.continuousOn
      have hdx_cont : ContinuousOn (deriv x) J :=
        continuousOn_deriv_of_contDiffOn_one hJ (hx.of_le one_le_two)
      have hE_cont : ContinuousOn E J :=
        fun s hs ↦ (hE_deriv s hs).continuousAt.continuousWithinAt
      have hφx_cont : ContinuousOn (fun s ↦ φ (x s)) J := hφ.continuousOn.comp hx_cont hmap
      have hdφx_cont : ContinuousOn (fun s ↦ deriv φ (x s)) J :=
        (continuousOn_deriv_of_contDiffOn_one hU hφ).comp hx_cont hmap
      have hBbarx_cont : ContinuousOn (fun s ↦ Bbar (x s)) J :=
        hBbar.continuousOn.comp hx_cont hmap
      have hdBbarx_cont : ContinuousOn (fun s ↦ deriv Bbar (x s)) J :=
        (continuousOn_deriv_of_contDiffOn_one hU hBbar).comp hx_cont hmap
      have hexph_cont : ContinuousOn (fun s ↦ Real.exp (φ (x s) / 2)) J :=
        Real.continuous_exp.comp_continuousOn (hφx_cont.div_const 2)
      refine ((((continuousOn_const.mul (hdBbarx_cont.mul hdx_cont)).mul hexph_cont).add
        ((continuousOn_const.mul hBbarx_cont).mul
          (hexph_cont.mul ((hdφx_cont.mul hdx_cont).div_const 2)))).mul hE_cont).add
        (((continuousOn_const.mul hBbarx_cont).mul hexph_cont).mul
          (hE_cont.mul (continuousOn_const.mul hbx_cont)))
    refine hF'_cont.congr fun s hs ↦ ?_
    have h1 := (hF_deriv s hs).deriv
    have h2 : HasDerivAt F
        (((-σ * (deriv Bbar (x s) * deriv x s)) * Real.exp (φ (x s) / 2) +
            (-σ * Bbar (x s)) * (Real.exp (φ (x s) / 2) * (deriv φ (x s) * deriv x s / 2))) *
            E s +
          (-σ * Bbar (x s) * Real.exp (φ (x s) / 2)) * (E s * (σ * b (x s)))) s := by
      have hx1 : HasDerivAt x (deriv x s) s :=
        ((hx.contDiffAt (hJ.mem_nhds hs)).differentiableAt two_ne_zero).hasDerivAt
      have hφx := (hasDerivAt_of_contDiffOn_one hU hφ (hmap s hs)).comp s hx1
      have hBbarx := (hasDerivAt_of_contDiffOn_one hU hBbar (hmap s hs)).comp s hx1
      exact ((hBbarx.const_mul (-σ)).fun_mul (hφx.div_const 2).exp).fun_mul (hE_deriv s hs)
    exact h1.symm.trans h2.deriv
  have hsub : Set.uIcc t₀ t ⊆ J := hJc.ordConnected.uIcc_subset ht₀ ht
  have hint_eq : (∫ s in t₀..t,
      perturbedVariation (autonomousLagrangian φ δ₂) (autonomousShiftFamily a b x t₀ σ) s) =
      F t - F t₀ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ hF_deriv s (hsub hs))
      (hpert_cont.mono hsub).intervalIntegrable
  have hfam0 : autonomousShiftFamily a b x t₀ σ 0 = x := by
    rw [autonomousShiftFamily_def]
    exact expShiftFamily_zero (fun p ↦ a p.2) (fun p ↦ b p.2) x t₀ σ
  have hvel0 : lagrangianVelPart (autonomousLagrangian φ δ₂) t (x t) (deriv x t) =
      Real.exp (φ (x t)) * deriv x t := by
    have hL : autonomousLagrangian φ δ₂ =
        nucciLagrangian (fun p ↦ φ p.2) (fun _ ↦ 0) (fun p ↦ δ₂ p.2) := by
      ext s xv
      exact autonomousLagrangian_def φ δ₂ s xv
    rw [hL, lagrangianVelPart_nucciLagrangian, add_zero]
  have hparam : deriv (fun ε ↦ autonomousShiftFamily a b x t₀ σ ε t) 0 = a (x t) * E t :=
    deriv_expShiftFamily_param (fun p ↦ a p.2) (fun p ↦ b p.2) x t₀ σ t
  have hEt₀ : E t₀ = 1 := by
    simp [E]
  have hexp_mul : Real.exp (φ (x t)) * a (x t) = Real.exp (φ (x t) / 2) := by
    dsimp only [a]
    rw [← Real.exp_add]
    congr 1
    ring
  rw [gorniZampieriNonlocalConst_def, hfam0, hvel0, hparam, hint_eq, autonomousFactor_def]
  dsimp only [F, E]
  rw [show Real.exp (σ * ∫ τ in t₀..t₀, b (x τ)) = 1 by simp]
  linear_combination deriv x t * Real.exp (σ * ∫ τ in t₀..t, b (x τ)) * hexp_mul

/-- **Derivative of `autonomousFactor`**: under `σ² = 1`, `b = -(1/2) φ' Bbar - Bbar'`, and
`B = b Bbar`, the time derivative of `autonomousFactor Bbar φ b x t₀ σ` equals
`autonomousJacobiResidual φ B x t * exp(φ(x(t)) / 2) * exp(σ ∫_{t₀}^t b(x(τ)) dτ)`. -/
theorem hasDerivAt_autonomousFactor {U J : Set ℝ} (hU : IsOpen U) (hJ : IsOpen J)
    (hJc : Convex ℝ J) {φ B Bbar b : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ U) (hBbar : ContDiffOn ℝ 1 Bbar U)
    (hb : ∀ q ∈ U, b q = -(1 / 2) * deriv φ q * Bbar q - deriv Bbar q)
    (hB : ∀ q ∈ U, B q = b q * Bbar q)
    {x : ℝ → ℝ} (hx : ContDiffOn ℝ 2 x J) (hmap : ∀ s ∈ J, x s ∈ U)
    {t₀ t σ : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) (hσ : σ ^ 2 = 1) :
    HasDerivAt (autonomousFactor Bbar φ b x t₀ σ)
      (autonomousJacobiResidual φ B x t * Real.exp (φ (x t) / 2) *
        Real.exp (σ * ∫ τ in t₀..t, b (x τ))) t := by
  have hx_at : ContDiffAt ℝ 2 x t := hx.contDiffAt (hJ.mem_nhds ht)
  have hx1 : HasDerivAt x (deriv x t) t := (hx_at.differentiableAt two_ne_zero).hasDerivAt
  have hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t :=
    ((hx_at.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  have hφx : HasDerivAt (fun s ↦ φ (x s)) (deriv φ (x t) * deriv x t) t :=
    (hasDerivAt_of_contDiffOn_one hU hφ (hmap t ht)).comp t hx1
  have hBbarx : HasDerivAt (fun s ↦ Bbar (x s)) (deriv Bbar (x t) * deriv x t) t :=
    (hasDerivAt_of_contDiffOn_one hU hBbar (hmap t ht)).comp t hx1
  have hbx_cont : ContinuousOn (fun s ↦ b (x s)) J := by
    have hb_cont : ContinuousOn b U :=
      (((continuousOn_const.mul (continuousOn_deriv_of_contDiffOn_one hU hφ)).mul
        hBbar.continuousOn).sub (continuousOn_deriv_of_contDiffOn_one hU hBbar)).congr
        fun q hq ↦ hb q hq
    exact hb_cont.comp hx.continuousOn hmap
  have hE : HasDerivAt (fun s ↦ Real.exp (σ * ∫ τ in t₀..s, b (x τ)))
      (Real.exp (σ * ∫ τ in t₀..t, b (x τ)) * (σ * b (x t))) t :=
    hasDerivAt_exp_int hJ hJc hbx_cont ht₀ ht σ
  have h1 : HasDerivAt (fun s ↦ deriv x s + σ * Bbar (x s))
      (deriv (deriv x) t + σ * (deriv Bbar (x t) * deriv x t)) t :=
    hx2.add (hBbarx.const_mul σ)
  have h2 : HasDerivAt (fun s ↦ Real.exp (φ (x s) / 2))
      (Real.exp (φ (x t) / 2) * (deriv φ (x t) * deriv x t / 2)) t :=
    (hφx.div_const 2).exp
  have hprod := (h1.fun_mul h2).fun_mul hE
  have hfun : (fun s ↦ (deriv x s + σ * Bbar (x s)) * Real.exp (φ (x s) / 2) *
      Real.exp (σ * ∫ τ in t₀..s, b (x τ))) = autonomousFactor Bbar φ b x t₀ σ := rfl
  rw [hfun] at hprod
  refine hprod.congr_deriv ?_
  rw [autonomousJacobiResidual_eq, hB (x t) (hmap t ht)]
  have hbt := hb (x t) (hmap t ht)
  linear_combination
    σ * deriv x t * Real.exp (φ (x t) / 2) * Real.exp (σ * ∫ τ in t₀..t, b (x τ)) * hbt +
      b (x t) * Bbar (x t) * Real.exp (φ (x t) / 2) *
        Real.exp (σ * ∫ τ in t₀..t, b (x τ)) * hσ

/-- **Conservation of `autonomousFactor`**: along any solution of the autonomous Jacobi-type
equation on an open convex interval `J` mapping into an open set `U`, `autonomousFactor` is
constant whenever `σ² = 1`, `b = -(1/2) φ' Bbar - Bbar'`, and `B = b Bbar` on `U`. -/
theorem autonomousFactor_eq_const {U J : Set ℝ} (hU : IsOpen U) (hJ : IsOpen J)
    (hJc : Convex ℝ J) {φ B Bbar b : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ U) (hBbar : ContDiffOn ℝ 1 Bbar U)
    (hb : ∀ q ∈ U, b q = -(1 / 2) * deriv φ q * Bbar q - deriv Bbar q)
    (hB : ∀ q ∈ U, B q = b q * Bbar q)
    {x : ℝ → ℝ} (hsol : IsAutonomousJacobiSolOn φ B x J) (hmap : ∀ s ∈ J, x s ∈ U)
    {t₀ t₁ t₂ σ : ℝ} (ht₀ : t₀ ∈ J) (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) (hσ : σ ^ 2 = 1) :
    autonomousFactor Bbar φ b x t₀ σ t₁ = autonomousFactor Bbar φ b x t₀ σ t₂ := by
  rw [isAutonomousJacobiSolOn_iff] at hsol
  have hd : ∀ t ∈ J, HasDerivAt (autonomousFactor Bbar φ b x t₀ σ) 0 t := by
    intro t ht
    have h := hasDerivAt_autonomousFactor hU hJ hJc hφ hBbar hb hB hsol.1 hmap ht₀ ht hσ
    rwa [hsol.2 t ht, zero_mul, zero_mul] at h
  exact hJ.is_const_of_deriv_eq_zero hJc.isPreconnected
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hd t ht).deriv) ht₁ ht₂

/-- **Auxiliary ODE for `Bbar`**: if `Bbar(q) = √(2 δ₂(q) exp(-φ(q)))` near `q` with `δ₂(q) > 0`,
`φ, δ₂` differentiable at `q`, and `δ₂'(q) = -exp(φ(q)) B(q)`, then
`(-(1 / 2) φ'(q) Bbar(q) - Bbar'(q)) Bbar(q) = B(q)`. -/
theorem autonomousBbar_ode_eq {φ B δ₂ Bbar : ℝ → ℝ} {q : ℝ}
    (hφ : DifferentiableAt ℝ φ q) (hδ₂ : DifferentiableAt ℝ δ₂ q) (hpos : 0 < δ₂ q)
    (hcompat : deriv δ₂ q = -Real.exp (φ q) * B q)
    (hBbar : Bbar =ᶠ[𝓝 q] fun y ↦ Real.sqrt (2 * δ₂ y * Real.exp (-φ y))) :
    (-(1 / 2) * deriv φ q * Bbar q - deriv Bbar q) * Bbar q = B q := by
  let g : ℝ → ℝ := fun y ↦ 2 * δ₂ y * Real.exp (-φ y)
  have hg_pos : 0 < g q := by positivity
  have hg_deriv : HasDerivAt g
      (2 * deriv δ₂ q * Real.exp (-φ q) +
        2 * δ₂ q * (Real.exp (-φ q) * (-deriv φ q))) q :=
    (hδ₂.hasDerivAt.const_mul 2).fun_mul hφ.hasDerivAt.neg.exp
  have hsqrt_deriv : HasDerivAt (fun y ↦ Real.sqrt (g y))
      ((2 * deriv δ₂ q * Real.exp (-φ q) +
          2 * δ₂ q * (Real.exp (-φ q) * (-deriv φ q))) / (2 * Real.sqrt (g q))) q :=
    hg_deriv.sqrt (ne_of_gt hg_pos)
  have hBbar_q : Bbar q = Real.sqrt (g q) := hBbar.eq_of_nhds
  have hBbar_deriv : deriv Bbar q =
      (2 * deriv δ₂ q * Real.exp (-φ q) +
        2 * δ₂ q * (Real.exp (-φ q) * (-deriv φ q))) / (2 * Real.sqrt (g q)) :=
    hBbar.deriv_eq.trans hsqrt_deriv.deriv
  have hsq : Real.sqrt (g q) ^ 2 = g q := Real.sq_sqrt (le_of_lt hg_pos)
  have hne : Real.sqrt (g q) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hg_pos)
  have hexp_inv : Real.exp (φ q) * Real.exp (-φ q) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hBbar_q, hBbar_deriv]
  field_simp [hne]
  rw [hsq]
  dsimp only [g]
  rw [hcompat]
  linear_combination 2 * B q * hexp_inv

/-- **Integral representation of `Bbar`**: if `δ₂(x₀) = 0` and `δ₂'(q) = -exp(φ(q)) B(q)`
on an open convex set `U`, then `√(-2 exp(-φ(x)) ∫_{x₀}^x exp(φ(y)) B(y) dy)` equals
`√(2 δ₂(x) exp(-φ(x)))` for every `x₀, x ∈ U`. -/
theorem autonomousBbar_integral_eq {U : Set ℝ} (hU : IsOpen U) (hUc : Convex ℝ U)
    {φ B δ₂ : ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ U) (hB : ContinuousOn B U) (hδ₂ : ContDiffOn ℝ 1 δ₂ U)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ U) (hx : x ∈ U) (hδ₂₀ : δ₂ x₀ = 0)
    (hcompat : ∀ q ∈ U, deriv δ₂ q = -Real.exp (φ q) * B q) :
    Real.sqrt (-2 * Real.exp (-φ x) * ∫ y in x₀..x, Real.exp (φ y) * B y) =
      Real.sqrt (2 * δ₂ x * Real.exp (-φ x)) := by
  have hsub := hUc.ordConnected.uIcc_subset hx₀ hx
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y ↦ -δ₂ y)
    (f' := fun y ↦ Real.exp (φ y) * B y)
    (fun y hy ↦ (hasDerivAt_of_contDiffOn_one hU hδ₂ (hsub hy)).neg.congr_deriv
      (by rw [hcompat y (hsub hy)]; ring))
    (((Real.continuous_exp.comp_continuousOn hφ.continuousOn).mul
      hB).mono hsub).intervalIntegrable, hδ₂₀]; ring_nf

/-- Autonomous first integral `I(x, v) = (1 / 2) v² exp(φ(x)) - δ₂(x)` of the autonomous
Jacobi-type equation. -/
noncomputable def autonomousFirstIntegral (φ δ₂ : ℝ → ℝ) (x v : ℝ) : ℝ :=
  (1 / 2) * v ^ 2 * Real.exp (φ x) - δ₂ x

/-- Definitional unfolding of `autonomousFirstIntegral`. -/
theorem autonomousFirstIntegral_def (φ δ₂ : ℝ → ℝ) (x v : ℝ) :
    autonomousFirstIntegral φ δ₂ x v = (1 / 2) * v ^ 2 * Real.exp (φ x) - δ₂ x := rfl

/-- **Factorization of `autonomousFirstIntegral`**: when `0 ≤ δ₂(x(t))` and
`Bbar(x(t)) = √(2 δ₂(x(t)) exp(-φ(x(t))))`, the product `(1 / 2) I₊ I₋` of the `σ = ±1` nonlocal
factors cancels the exponential integrals and recovers `autonomousFirstIntegral`. -/
theorem autonomousFirstIntegral_eq_half_mul_factors {Bbar φ δ₂ b : ℝ → ℝ} {x : ℝ → ℝ}
    {t₀ t : ℝ} (hδ₂ : 0 ≤ δ₂ (x t))
    (hBbar : Bbar (x t) = Real.sqrt (2 * δ₂ (x t) * Real.exp (-φ (x t)))) :
    (1 / 2) * autonomousFactor Bbar φ b x t₀ 1 t * autonomousFactor Bbar φ b x t₀ (-1) t =
      autonomousFirstIntegral φ δ₂ (x t) (deriv x t) := by
  rw [autonomousFactor_def, autonomousFactor_def, autonomousFirstIntegral_def]
  have h1 : Real.exp (1 * ∫ τ in t₀..t, b (x τ)) * Real.exp (-1 * ∫ τ in t₀..t, b (x τ)) = 1 := by
    rw [← Real.exp_add]
    have : (1 * ∫ τ in t₀..t, b (x τ)) + -1 * (∫ τ in t₀..t, b (x τ)) = 0 := by ring
    rw [this, Real.exp_zero]
  have h2 : Real.exp (φ (x t) / 2) * Real.exp (φ (x t) / 2) = Real.exp (φ (x t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 : Bbar (x t) ^ 2 = 2 * δ₂ (x t) * Real.exp (-φ (x t)) := by
    rw [hBbar, Real.sq_sqrt (by positivity)]
  have h4 : Real.exp (-φ (x t)) * Real.exp (φ (x t)) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc
    (1 / 2) * ((deriv x t + 1 * Bbar (x t)) * Real.exp (φ (x t) / 2) *
          Real.exp (1 * ∫ τ in t₀..t, b (x τ))) *
        ((deriv x t + -1 * Bbar (x t)) * Real.exp (φ (x t) / 2) *
          Real.exp (-1 * ∫ τ in t₀..t, b (x τ)))
      = (1 / 2) * (deriv x t ^ 2 - Bbar (x t) ^ 2) *
          (Real.exp (φ (x t) / 2) * Real.exp (φ (x t) / 2)) *
          (Real.exp (1 * ∫ τ in t₀..t, b (x τ)) *
            Real.exp (-1 * ∫ τ in t₀..t, b (x τ))) := by ring
    _ = (1 / 2) * (deriv x t ^ 2 - 2 * δ₂ (x t) * Real.exp (-φ (x t))) *
          Real.exp (φ (x t)) * 1 := by rw [h1, h2, h3]
    _ = (1 / 2) * deriv x t ^ 2 * Real.exp (φ (x t)) -
          δ₂ (x t) * (Real.exp (-φ (x t)) * Real.exp (φ (x t))) := by ring
    _ = (1 / 2) * deriv x t ^ 2 * Real.exp (φ (x t)) - δ₂ (x t) := by rw [h4, mul_one]

/-- **Derivative of `autonomousFirstIntegral`**: along any `C²` curve `x` mapping an open set `J`
into `U` where `δ₂' = -exp(φ) B`, the time derivative of `t ↦ autonomousFirstIntegral φ δ₂ (x t)
(deriv x t)` equals `x'(t) exp(φ(x(t))) autonomousJacobiResidual φ B x t`. -/
theorem hasDerivAt_autonomousFirstIntegral {U J : Set ℝ} (hU : IsOpen U) (hJ : IsOpen J)
    {φ B δ₂ : ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ U) (hδ₂ : ContDiffOn ℝ 1 δ₂ U)
    (hcompat : ∀ q ∈ U, deriv δ₂ q = -Real.exp (φ q) * B q)
    {x : ℝ → ℝ} (hx : ContDiffOn ℝ 2 x J) (hmap : ∀ s ∈ J, x s ∈ U) {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (fun s ↦ autonomousFirstIntegral φ δ₂ (x s) (deriv x s))
      (deriv x t * Real.exp (φ (x t)) * autonomousJacobiResidual φ B x t) t := by
  have hx_at : ContDiffAt ℝ 2 x t := hx.contDiffAt (hJ.mem_nhds ht)
  have hx1 : HasDerivAt x (deriv x t) t := (hx_at.differentiableAt two_ne_zero).hasDerivAt
  have hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t :=
    ((hx_at.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  have hφx : HasDerivAt (fun s ↦ φ (x s)) (deriv φ (x t) * deriv x t) t :=
    (hasDerivAt_of_contDiffOn_one hU hφ (hmap t ht)).comp t hx1
  have hδ₂x : HasDerivAt (fun s ↦ δ₂ (x s)) (deriv δ₂ (x t) * deriv x t) t :=
    (hasDerivAt_of_contDiffOn_one hU hδ₂ (hmap t ht)).comp t hx1
  have hv2 : HasDerivAt (fun s ↦ (1 / 2) * deriv x s ^ 2) (deriv x t * deriv (deriv x) t) t := by
    convert (hx2.pow 2).const_mul (1 / 2) using 1
    ring
  have hd : HasDerivAt (fun s ↦ (1 / 2) * deriv x s ^ 2 * Real.exp (φ (x s)) - δ₂ (x s))
      ((deriv x t * deriv (deriv x) t) * Real.exp (φ (x t)) +
        (1 / 2) * deriv x t ^ 2 * (Real.exp (φ (x t)) * (deriv φ (x t) * deriv x t)) -
        deriv δ₂ (x t) * deriv x t) t :=
    (hv2.fun_mul hφx.exp).sub hδ₂x
  have hfun : (fun s ↦ (1 / 2) * deriv x s ^ 2 * Real.exp (φ (x s)) - δ₂ (x s)) =
      fun s ↦ autonomousFirstIntegral φ δ₂ (x s) (deriv x s) := rfl
  rw [hfun] at hd
  refine hd.congr_deriv ?_
  rw [autonomousJacobiResidual_eq, hcompat (x t) (hmap t ht)]
  ring

/-- **Conservation of the autonomous first integral**: for `C¹` functions `φ, δ₂` on an open set
`U` satisfying `δ₂'(q) = -exp(φ(q)) B(q)`, the quantity `autonomousFirstIntegral φ δ₂ (x t) (x' t)`
is constant along every solution `x` of the autonomous Jacobi-type equation on an open convex
interval `J` with `x(J) ⊆ U`. -/
theorem autonomousFirstIntegral_eq_const {U J : Set ℝ} (hU : IsOpen U) (hJ : IsOpen J)
    (hJc : Convex ℝ J) {φ B δ₂ : ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ U) (hδ₂ : ContDiffOn ℝ 1 δ₂ U)
    (hcompat : ∀ q ∈ U, deriv δ₂ q = -Real.exp (φ q) * B q)
    {x : ℝ → ℝ} (hsol : IsAutonomousJacobiSolOn φ B x J) (hmap : ∀ s ∈ J, x s ∈ U)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    autonomousFirstIntegral φ δ₂ (x t₁) (deriv x t₁) =
      autonomousFirstIntegral φ δ₂ (x t₂) (deriv x t₂) := by
  rw [isAutonomousJacobiSolOn_iff] at hsol
  have hd : ∀ t ∈ J, HasDerivAt (fun s ↦ autonomousFirstIntegral φ δ₂ (x s) (deriv x s)) 0 t := by
    intro t ht
    have h := hasDerivAt_autonomousFirstIntegral hU hJ hφ hδ₂ hcompat hsol.1 hmap ht
    rwa [hsol.2 t ht, mul_zero] at h
  exact hJ.is_const_of_deriv_eq_zero hJc.isPreconnected
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hd t ht).deriv) ht₁ ht₂

/-- **Concrete global non-vacuity witness for autonomous reduction and conservation**: on
`φ(q) = q`, `B(q) = -2`, `δ₂(q) = 2 exp(q)`, `Bbar(q) = 2`, `b(q) = -1`, and `x(t) = 2 t` on
`U = J = univ`, `x` is a `C²` autonomous Jacobi solution, all compatibility equations hold
globally, and `autonomousBbar_ode_eq`, `autonomousFirstIntegral_eq_half_mul_factors`,
`autonomousFactor_eq_const`, and `autonomousFirstIntegral_eq_const` instantiate explicitly. -/
theorem autonomousFirstIntegral_witness :
    let φ : ℝ → ℝ := fun q ↦ q
    let B : ℝ → ℝ := fun _ ↦ -2
    let δ₂ : ℝ → ℝ := fun q ↦ 2 * Real.exp q
    let Bbar : ℝ → ℝ := fun _ ↦ 2
    let b : ℝ → ℝ := fun _ ↦ -1
    let x : ℝ → ℝ := fun t ↦ 2 * t
    IsAutonomousJacobiSolOn φ B x univ ∧
      (∀ q : ℝ, deriv δ₂ q = -Real.exp (φ q) * B q ∧
        b q = -(1 / 2) * deriv φ q * Bbar q - deriv Bbar q ∧ B q = b q * Bbar q) ∧
      (-(1 / 2) * deriv φ 0 * Bbar 0 - deriv Bbar 0) * Bbar 0 = B 0 ∧
      (1 / 2) * autonomousFactor Bbar φ b x 0 1 1 *
          autonomousFactor Bbar φ b x 0 (-1) 1 =
        autonomousFirstIntegral φ δ₂ (x 1) (deriv x 1) ∧
      autonomousFactor Bbar φ b x 0 1 0 = autonomousFactor Bbar φ b x 0 1 1 ∧
      autonomousFirstIntegral φ δ₂ (x 0) (deriv x 0) =
        autonomousFirstIntegral φ δ₂ (x 1) (deriv x 1) := by
  intro φ B δ₂ Bbar b x
  have hdx : ∀ t : ℝ, deriv x t = 2 := fun t ↦ deriv_const_mul_id (2 : ℝ)
  have hsol : IsAutonomousJacobiSolOn φ B x univ := by
    refine (isAutonomousJacobiSolOn_iff φ B x univ).mpr
      ⟨(contDiff_const.mul contDiff_id).contDiffOn, fun t _ ↦ ?_⟩
    rw [autonomousJacobiResidual_eq, show deriv x = fun _ ↦ 2 from funext hdx,
      deriv_const (x := t) (2 : ℝ), deriv_id'']
    dsimp only [φ, B]; norm_num
  have hcompat : ∀ q : ℝ, deriv δ₂ q = -Real.exp (φ q) * B q ∧
      b q = -(1 / 2) * deriv φ q * Bbar q - deriv Bbar q ∧ B q = b q * Bbar q := fun q ↦ by
    have hdδ₂ : deriv δ₂ q = 2 * Real.exp q :=
      ((Real.hasDerivAt_exp q).const_mul 2).deriv
    rw [hdδ₂, deriv_id'', deriv_const (x := q) (2 : ℝ)]
    dsimp only [φ, B, Bbar, b]; constructor <;> [ring; constructor <;> norm_num]
  have hBbar_eq : ∀ y : ℝ, Bbar y = Real.sqrt (2 * δ₂ y * Real.exp (-φ y)) := fun y ↦ by
    dsimp only [Bbar, δ₂, φ]
    rw [mul_assoc 2 (2 * Real.exp y), mul_assoc 2 (Real.exp y), ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, mul_one, show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hode := autonomousBbar_ode_eq (φ := φ) (B := B) (δ₂ := δ₂) (Bbar := Bbar) (q := 0)
    differentiableAt_id (Real.differentiableAt_exp.const_mul 2)
    (by dsimp only [δ₂]; positivity) (hcompat 0).1 (Filter.Eventually.of_forall hBbar_eq)
  have hhalf := autonomousFirstIntegral_eq_half_mul_factors (Bbar := Bbar) (φ := φ) (δ₂ := δ₂)
    (b := b) (x := x) (t₀ := 0) (t := 1) (by dsimp only [δ₂]; positivity) (hBbar_eq (x 1))
  have hfac := autonomousFactor_eq_const isOpen_univ isOpen_univ convex_univ
    contDiff_id.contDiffOn contDiff_const.contDiffOn (fun q _ ↦ (hcompat q).2.1)
    (fun q _ ↦ (hcompat q).2.2) hsol (fun _ _ ↦ mem_univ _) (mem_univ 0) (mem_univ 0)
    (mem_univ 1) (by norm_num : (1 : ℝ) ^ 2 = 1)
  have hint := autonomousFirstIntegral_eq_const isOpen_univ isOpen_univ convex_univ
    contDiff_id.contDiffOn (contDiff_const.mul contDiff_id.exp).contDiffOn
    (fun q _ ↦ (hcompat q).1) hsol (fun _ _ ↦ mem_univ _) (mem_univ 0) (mem_univ 1)
  exact ⟨hsol, hcompat, hode, hhalf, hfac, hint⟩

end AutonomousReduction

/-! ### 3. Application: Autonomous Painlevé–Gambier Equations -/

section PainleveGambier

/-- Pointwise residual of the autonomous Painlevé–Gambier ODE family
`x''(t) - (1 / 2) α x(t)⁻¹ x'(t)² + β x(t)^n`. -/
noncomputable def painleveGambierResidual (α β n : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (deriv x) t - (1 / 2) * α * (x t)⁻¹ * deriv x t ^ 2 + β * (x t) ^ n

/-- Definitional unfolding of `painleveGambierResidual`. -/
theorem painleveGambierResidual_def (α β n : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    painleveGambierResidual α β n x t =
      deriv (deriv x) t - (1 / 2) * α * (x t)⁻¹ * deriv x t ^ 2 + β * (x t) ^ n := rfl

/-- Predicate stating that `x : ℝ → ℝ` is a positive `C²` solution of the autonomous
Painlevé–Gambier equation with parameters `(α, β, n)` on `J : Set ℝ`. -/
def IsPainleveGambierSolOn (α β n : ℝ) (x : ℝ → ℝ) (J : Set ℝ) : Prop :=
  ContDiffOn ℝ 2 x J ∧ (∀ t ∈ J, 0 < x t) ∧ ∀ t ∈ J, painleveGambierResidual α β n x t = 0

/-- Characterizes `IsPainleveGambierSolOn` in terms of `C²` regularity, positivity, and pointwise
vanishing of `painleveGambierResidual`. -/
@[simp, grind =]
theorem isPainleveGambierSolOn_iff (α β n : ℝ) (x : ℝ → ℝ) (J : Set ℝ) :
    IsPainleveGambierSolOn α β n x J ↔
      ContDiffOn ℝ 2 x J ∧ (∀ t ∈ J, 0 < x t) ∧ ∀ t ∈ J, painleveGambierResidual α β n x t = 0 :=
  Iff.rfl

private lemma contDiffOn_rpow_const_Ioi (m : WithTop ℕ∞) (p : ℝ) :
    ContDiffOn ℝ m (fun q : ℝ ↦ q ^ p) (Ioi (0 : ℝ)) := by
  have hlog : ContDiffOn ℝ m Real.log (Ioi (0 : ℝ)) :=
    contDiffOn_id.log fun q hq ↦ ne_of_gt hq
  refine ((hlog.mul (contDiffOn_const (c := p))).exp).congr fun q hq ↦ ?_
  exact Real.rpow_def_of_pos hq p

private lemma sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Pointwise identification of the autonomous Painlevé–Gambier residual with the autonomous
Jacobi residual for `φ(q) = -α log q` and `B(q) = β q^n` whenever `x(t) > 0`. -/
theorem autonomousJacobiResidual_painleve_eq (α β n : ℝ) (x : ℝ → ℝ) {t : ℝ} (hx : 0 < x t) :
    autonomousJacobiResidual (fun q ↦ -α * Real.log q) (fun q ↦ β * q ^ n) x t =
      painleveGambierResidual α β n x t := by
  have hd : HasDerivAt (fun q ↦ -α * Real.log q) (-α * (x t)⁻¹) (x t) :=
    (Real.hasDerivAt_log (ne_of_gt hx)).const_mul (-α)
  rw [autonomousJacobiResidual_eq, painleveGambierResidual_def, hd.deriv]
  ring

/-- Bridge between `IsPainleveGambierSolOn` and `IsAutonomousJacobiSolOn` with
`φ(q) = -α log q` and `B(q) = β q^n` on the positive half-line. -/
theorem isPainleveGambierSolOn_iff_isAutonomousJacobiSolOn (α β n : ℝ) (x : ℝ → ℝ) (J : Set ℝ) :
    IsPainleveGambierSolOn α β n x J ↔
      (∀ t ∈ J, 0 < x t) ∧
        IsAutonomousJacobiSolOn (fun q ↦ -α * Real.log q) (fun q ↦ β * q ^ n) x J := by
  rw [isPainleveGambierSolOn_iff, isAutonomousJacobiSolOn_iff]
  constructor
  · rintro ⟨hx, hpos, hres⟩
    refine ⟨hpos, hx, fun t ht ↦ ?_⟩
    rw [autonomousJacobiResidual_painleve_eq α β n x (hpos t ht), hres t ht]
  · rintro ⟨hpos, hx, hres⟩
    refine ⟨hx, hpos, fun t ht ↦ ?_⟩
    rw [← autonomousJacobiResidual_painleve_eq α β n x (hpos t ht), hres t ht]

/-- Exponent parameter `γ = 2 / (α - n - 1)` for the autonomous Painlevé–Gambier family. -/
noncomputable def painleveGamma (α n : ℝ) : ℝ :=
  2 / (α - n - 1)

/-- Definitional unfolding of `painleveGamma`. -/
theorem painleveGamma_def (α n : ℝ) : painleveGamma α n = 2 / (α - n - 1) := rfl

/-- First integral `I(x, v) = v² x^(-α) - β γ x^(-2 / γ)` of the autonomous Painlevé–Gambier
family. -/
noncomputable def painleveFirstIntegral (α β n : ℝ) (x v : ℝ) : ℝ :=
  v ^ 2 * x ^ (-α) - β * painleveGamma α n * x ^ (-2 / painleveGamma α n)

/-- Definitional unfolding of `painleveFirstIntegral`. -/
theorem painleveFirstIntegral_def (α β n : ℝ) (x v : ℝ) :
    painleveFirstIntegral α β n x v =
      v ^ 2 * x ^ (-α) - β * painleveGamma α n * x ^ (-2 / painleveGamma α n) := rfl

/-- **Conservation of the Painlevé–Gambier first integral**: whenever `α - n - 1 ≠ 0`,
`painleveFirstIntegral α β n (x t) (x' t)` is constant along every positive solution `x` on an
open convex interval `J`. -/
theorem painleveFirstIntegral_eq_const {α β n : ℝ} (hαn : α - n - 1 ≠ 0)
    {x : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J) (hJc : Convex ℝ J)
    (hsol : IsPainleveGambierSolOn α β n x J) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    painleveFirstIntegral α β n (x t₁) (deriv x t₁) =
      painleveFirstIntegral α β n (x t₂) (deriv x t₂) := by
  let γ : ℝ := painleveGamma α n
  have hγ : γ ≠ 0 := by
    dsimp only [γ]
    rw [painleveGamma_def]
    exact div_ne_zero two_ne_zero hαn
  have hexp_γ : -2 / γ = n + 1 - α := by
    dsimp only [γ]
    rw [painleveGamma_def]
    field_simp [hαn]
    ring
  let φ : ℝ → ℝ := fun q ↦ -α * Real.log q
  let B : ℝ → ℝ := fun q ↦ β * q ^ n
  let δ₂ : ℝ → ℝ := fun q ↦ (1 / 2) * β * γ * q ^ (-2 / γ)
  have hφ : ContDiffOn ℝ 1 φ (Ioi (0 : ℝ)) :=
    contDiffOn_const.mul (contDiffOn_id.log fun q hq ↦ ne_of_gt hq)
  have hδ₂ : ContDiffOn ℝ 1 δ₂ (Ioi (0 : ℝ)) :=
    contDiffOn_const.mul (contDiffOn_rpow_const_Ioi 1 (-2 / γ))
  have hcompat : ∀ q ∈ Ioi (0 : ℝ), deriv δ₂ q = -Real.exp (φ q) * B q := by
    intro q hq
    have hd : HasDerivAt δ₂ (((1 / 2) * β * γ) * ((-2 / γ) * q ^ (-2 / γ - 1))) q :=
      (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hq))).const_mul ((1 / 2) * β * γ)
    have hcoeff : ((1 / 2) * β * γ) * (-2 / γ) = -β := by
      field_simp [hγ]
    have hpow : Real.exp (φ q) * (β * q ^ n) = β * q ^ (-2 / γ - 1) := by
      dsimp only [φ]
      have h1 : Real.exp (-α * Real.log q) = q ^ (-α) := by
        rw [Real.rpow_def_of_pos hq, mul_comm]
      rw [h1, show q ^ (-α) * (β * q ^ n) = β * (q ^ (-α) * q ^ n) by ring,
        ← Real.rpow_add hq, hexp_γ]
      congr 2
      ring
    rw [hd.deriv]
    dsimp only [B]
    rw [neg_mul, hpow]
    calc
      ((1 / 2) * β * γ) * ((-2 / γ) * q ^ (-2 / γ - 1))
        = (((1 / 2) * β * γ) * (-2 / γ)) * q ^ (-2 / γ - 1) := by ring
      _ = -β * q ^ (-2 / γ - 1) := by rw [hcoeff]
      _ = -(β * q ^ (-2 / γ - 1)) := by ring
  obtain ⟨hpos, hjac⟩ := (isPainleveGambierSolOn_iff_isAutonomousJacobiSolOn α β n x J).mp hsol
  have hconst := autonomousFirstIntegral_eq_const isOpen_Ioi hJ hJc hφ hδ₂ hcompat hjac
    (fun s hs ↦ hpos s hs) ht₁ ht₂
  have hlink : ∀ t ∈ J,
      painleveFirstIntegral α β n (x t) (deriv x t) =
        2 * autonomousFirstIntegral φ δ₂ (x t) (deriv x t) := by
    intro t ht
    rw [painleveFirstIntegral_def, autonomousFirstIntegral_def]
    dsimp only [φ, δ₂, γ]
    have h1 : Real.exp (-α * Real.log (x t)) = (x t) ^ (-α) := by
      rw [Real.rpow_def_of_pos (hpos t ht), mul_comm]
    rw [h1]
    ring
  rw [hlink t₁ ht₁, hlink t₂ ht₂, hconst]

/-- Published Painlevé–Gambier nonlocal expression carrying the exponent
`-σ √(β / γ) ∫_{t₀}^t x(τ)^((n - 1) / 2) dτ`. This agrees with the true conserved nonlocal factor
when `γ < 0`, but has the opposite exponent sign when `γ > 0`. -/
noncomputable def painleveNonlocalWrong (α β n : ℝ) (x : ℝ → ℝ) (t₀ σ t : ℝ) : ℝ :=
  (deriv x t * (x t) ^ (-α / 2) +
      σ * Real.sqrt (β * painleveGamma α n) * (x t) ^ (-1 / painleveGamma α n)) *
    Real.exp (-σ * Real.sqrt (β / painleveGamma α n) *
      ∫ τ in t₀..t, (x τ) ^ ((n - 1) / 2))

/-- Definitional unfolding of `painleveNonlocalWrong`. -/
theorem painleveNonlocalWrong_def (α β n : ℝ) (x : ℝ → ℝ) (t₀ σ t : ℝ) :
    painleveNonlocalWrong α β n x t₀ σ t =
      (deriv x t * (x t) ^ (-α / 2) +
          σ * Real.sqrt (β * painleveGamma α n) * (x t) ^ (-1 / painleveGamma α n)) *
        Real.exp (-σ * Real.sqrt (β / painleveGamma α n) *
          ∫ τ in t₀..t, (x τ) ^ ((n - 1) / 2)) := rfl

/-- Repaired Painlevé–Gambier nonlocal constant carrying the sign-consistent exponent
`σ (√(β γ) / γ) ∫_{t₀}^t x(τ)^((n - 1) / 2) dτ`, conserved for all signs of `γ` with `β γ > 0`. -/
noncomputable def painleveNonlocalRepaired (α β n : ℝ) (x : ℝ → ℝ) (t₀ σ t : ℝ) : ℝ :=
  (deriv x t * (x t) ^ (-α / 2) +
      σ * Real.sqrt (β * painleveGamma α n) * (x t) ^ (-1 / painleveGamma α n)) *
    Real.exp (σ * (Real.sqrt (β * painleveGamma α n) / painleveGamma α n) *
      ∫ τ in t₀..t, (x τ) ^ ((n - 1) / 2))

/-- Definitional unfolding of `painleveNonlocalRepaired`. -/
theorem painleveNonlocalRepaired_def (α β n : ℝ) (x : ℝ → ℝ) (t₀ σ t : ℝ) :
    painleveNonlocalRepaired α β n x t₀ σ t =
      (deriv x t * (x t) ^ (-α / 2) +
          σ * Real.sqrt (β * painleveGamma α n) * (x t) ^ (-1 / painleveGamma α n)) *
        Real.exp (σ * (Real.sqrt (β * painleveGamma α n) / painleveGamma α n) *
          ∫ τ in t₀..t, (x τ) ^ ((n - 1) / 2)) := rfl

/-- When `painleveGamma α n < 0` (including equations XVIII and XXI), `painleveNonlocalRepaired`
and `painleveNonlocalWrong` coincide identically. -/
theorem painleveNonlocalRepaired_eq_wrong_of_gamma_neg {α β n : ℝ}
    (hγ : painleveGamma α n < 0) (x : ℝ → ℝ) (t₀ σ t : ℝ) :
    painleveNonlocalRepaired α β n x t₀ σ t = painleveNonlocalWrong α β n x t₀ σ t := by
  rw [painleveNonlocalRepaired_def, painleveNonlocalWrong_def]
  have hcoeff : Real.sqrt (β * painleveGamma α n) / painleveGamma α n =
      -Real.sqrt (β / painleveGamma α n) := by
    set γ := painleveGamma α n
    by_cases hβ : β ≤ 0
    · have ha : 0 ≤ -β := neg_nonneg.mpr hβ
      have hb : 0 < -γ := neg_pos.mpr hγ
      have h1 : Real.sqrt (β * γ) = Real.sqrt (-β) * Real.sqrt (-γ) := by
        rw [show β * γ = (-β) * (-γ) by ring, Real.sqrt_mul ha]
      have h2 : Real.sqrt (β / γ) = Real.sqrt (-β) / Real.sqrt (-γ) := by
        rw [show β / γ = (-β) / (-γ) by rw [neg_div_neg_eq], Real.sqrt_div ha]
      have hne : Real.sqrt (-γ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hb)
      have hsq : Real.sqrt (-γ) ^ 2 = -γ := Real.sq_sqrt (le_of_lt hb)
      rw [h1, h2]
      field_simp [hne, ne_of_lt hγ]
      rw [hsq]
      ring
    · push Not at hβ
      have h1 : β * γ ≤ 0 := le_of_lt (mul_neg_of_pos_of_neg hβ hγ)
      have h2 : β / γ ≤ 0 := le_of_lt (div_neg_of_pos_of_neg hβ hγ)
      rw [Real.sqrt_eq_zero_of_nonpos h1, Real.sqrt_eq_zero_of_nonpos h2]
      ring
  rw [hcoeff]
  congr 2
  ring

/-- **Conservation of `painleveNonlocalRepaired`**: for all parameters `(α, β, n)` with
`α - n - 1 ≠ 0` and `0 < β * painleveGamma α n`, and `σ² = 1`, `painleveNonlocalRepaired` is
constant along every positive solution `x` on an open convex interval `J`. -/
theorem painleveNonlocalRepaired_eq_const {α β n : ℝ} (hαn : α - n - 1 ≠ 0)
    (hβγ : 0 < β * painleveGamma α n) {σ : ℝ} (hσ : σ ^ 2 = 1)
    {x : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J) (hJc : Convex ℝ J)
    (hsol : IsPainleveGambierSolOn α β n x J) {t₀ t₁ t₂ : ℝ}
    (ht₀ : t₀ ∈ J) (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    painleveNonlocalRepaired α β n x t₀ σ t₁ = painleveNonlocalRepaired α β n x t₀ σ t₂ := by
  let γ : ℝ := painleveGamma α n
  have hγ : γ ≠ 0 := by dsimp only [γ]; rw [painleveGamma_def]; exact div_ne_zero two_ne_zero hαn
  let K : ℝ := Real.sqrt (β * γ)
  let φ : ℝ → ℝ := fun q ↦ -α * Real.log q
  let B : ℝ → ℝ := fun q ↦ β * q ^ n
  let Bbar : ℝ → ℝ := fun q ↦ K * q ^ ((n + 1) / 2)
  let b : ℝ → ℝ := fun q ↦ (K / γ) * q ^ ((n - 1) / 2)
  have hφ : ContDiffOn ℝ 1 φ (Ioi (0 : ℝ)) :=
    contDiffOn_const.mul (contDiffOn_id.log fun q hq ↦ ne_of_gt hq)
  have hBbar : ContDiffOn ℝ 1 Bbar (Ioi (0 : ℝ)) :=
    contDiffOn_const.mul (contDiffOn_rpow_const_Ioi 1 ((n + 1) / 2))
  have hb : ∀ q ∈ Ioi (0 : ℝ), b q = -(1 / 2) * deriv φ q * Bbar q - deriv Bbar q := by
    intro q hq
    have hdφ : HasDerivAt φ (-α * q⁻¹) q :=
      (Real.hasDerivAt_log (ne_of_gt hq)).const_mul (-α)
    have hdBbar : HasDerivAt Bbar (K * (((n + 1) / 2) * q ^ ((n + 1) / 2 - 1))) q :=
      (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hq))).const_mul K
    have hq_inv : q⁻¹ * q ^ ((n + 1) / 2) = q ^ ((n - 1) / 2) := by
      rw [← Real.rpow_neg_one q, ← Real.rpow_add hq]; congr 1; ring
    have hexp_sub : (n + 1) / 2 - 1 = (n - 1) / 2 := by ring
    have h1γ : 1 / γ = (α - n - 1) / 2 := by
      dsimp only [γ]; rw [painleveGamma_def]; field_simp [hαn]
    rw [hdφ.deriv, hdBbar.deriv, hexp_sub]
    dsimp only [b, Bbar]
    calc
      K / γ * q ^ ((n - 1) / 2)
        = K * (1 / γ) * q ^ ((n - 1) / 2) := by ring
      _ = K * ((α - n - 1) / 2) * q ^ ((n - 1) / 2) := by rw [h1γ]
      _ = (1 / 2) * α * K * q ^ ((n - 1) / 2) -
            K * ((n + 1) / 2 * q ^ ((n - 1) / 2)) := by ring
      _ = (1 / 2) * α * K * (q⁻¹ * q ^ ((n + 1) / 2)) -
            K * ((n + 1) / 2 * q ^ ((n - 1) / 2)) := by rw [hq_inv]
      _ = -(1 / 2) * (-α * q⁻¹) * (K * q ^ ((n + 1) / 2)) -
            K * ((n + 1) / 2 * q ^ ((n - 1) / 2)) := by ring
  have hB : ∀ q ∈ Ioi (0 : ℝ), B q = b q * Bbar q := by
    intro q hq
    dsimp only [B, b, Bbar]
    have hK2 : K * K = β * γ := Real.mul_self_sqrt (le_of_lt hβγ)
    have hpow : q ^ ((n - 1) / 2) * q ^ ((n + 1) / 2) = q ^ n := by
      rw [← Real.rpow_add hq]; congr 1; ring
    calc β * q ^ n = (β * γ / γ) * q ^ n := by rw [mul_div_cancel_right₀ β hγ]
      _ = (K * K / γ) * (q ^ ((n - 1) / 2) * q ^ ((n + 1) / 2)) := by rw [hK2, hpow]
      _ = (K / γ * q ^ ((n - 1) / 2)) * (K * q ^ ((n + 1) / 2)) := by ring
  obtain ⟨hpos, hjac⟩ := (isPainleveGambierSolOn_iff_isAutonomousJacobiSolOn α β n x J).mp hsol
  have hconst := autonomousFactor_eq_const isOpen_Ioi hJ hJc hφ hBbar hb hB hjac
    (fun s hs ↦ hpos s hs) ht₀ ht₁ ht₂ hσ
  have hlink : ∀ t ∈ J,
      painleveNonlocalRepaired α β n x t₀ σ t = autonomousFactor Bbar φ b x t₀ σ t := by
    intro t ht
    rw [painleveNonlocalRepaired_def, autonomousFactor_def]
    dsimp only [Bbar, φ, b, K, γ]
    have hexp_half : Real.exp (-α * Real.log (x t) / 2) = (x t) ^ (-α / 2) := by
      rw [Real.rpow_def_of_pos (hpos t ht)]; congr 1; ring
    have hpow_γ : (x t) ^ ((n + 1) / 2) * (x t) ^ (-α / 2) =
        (x t) ^ (-1 / painleveGamma α n) := by
      rw [← Real.rpow_add (hpos t ht), painleveGamma_def]; congr 1; field_simp [hαn]; ring
    have hint : (∫ τ in t₀..t,
        Real.sqrt (β * painleveGamma α n) / painleveGamma α n * (x τ) ^ ((n - 1) / 2)) =
        Real.sqrt (β * painleveGamma α n) / painleveGamma α n *
          ∫ τ in t₀..t, (x τ) ^ ((n - 1) / 2) :=
      intervalIntegral.integral_const_mul _ _
    rw [hexp_half, hint]
    have hpre : (deriv x t + σ * (Real.sqrt (β * painleveGamma α n) * (x t) ^ ((n + 1) / 2))) *
          (x t) ^ (-α / 2) =
        deriv x t * (x t) ^ (-α / 2) +
          σ * Real.sqrt (β * painleveGamma α n) * (x t) ^ (-1 / painleveGamma α n) := by
      calc
        (deriv x t + σ * (Real.sqrt (β * painleveGamma α n) * (x t) ^ ((n + 1) / 2))) *
              (x t) ^ (-α / 2)
          = deriv x t * (x t) ^ (-α / 2) +
              σ * Real.sqrt (β * painleveGamma α n) *
                ((x t) ^ ((n + 1) / 2) * (x t) ^ (-α / 2)) := by ring
        _ = deriv x t * (x t) ^ (-α / 2) +
              σ * Real.sqrt (β * painleveGamma α n) * (x t) ^ (-1 / painleveGamma α n) := by
            rw [hpow_γ]
    rw [hpre]; congr 1; rw [mul_assoc]
  rw [hlink t₁ ht₁, hlink t₂ ht₂, hconst]

/-- **Counterexample for the published Painlevé–Gambier nonlocal exponent on equation XXII**:
the curve `x(t) = t²` on `(0, ∞)` is a genuine positive `C²` solution of Painlevé–Gambier XXII
`(α, β, n) = (3 / 2, 1, 0)`, yet `painleveNonlocalWrong` takes distinct values (`4` and `1`) at
`t = 1` and `t = 4` (with `t₀ = 1` and `σ = 1`). -/
theorem painleveNonlocalWrong_not_const_xxii :
    IsPainleveGambierSolOn (3 / 2) 1 0 (fun t : ℝ ↦ t ^ 2) (Ioi (0 : ℝ)) ∧
      painleveNonlocalWrong (3 / 2) 1 0 (fun t : ℝ ↦ t ^ 2) 1 1 1 ≠
        painleveNonlocalWrong (3 / 2) 1 0 (fun t : ℝ ↦ t ^ 2) 1 1 4 := by
  have hd1 : deriv (fun t : ℝ ↦ t ^ 2) = fun t : ℝ ↦ 2 * t := funext fun t ↦ by simp
  have hd2 : deriv (deriv (fun t : ℝ ↦ t ^ 2)) = fun _ : ℝ ↦ (2 : ℝ) := by
    rw [hd1]; exact funext fun t ↦ by simp
  have hsol : IsPainleveGambierSolOn (3 / 2) 1 0 (fun t : ℝ ↦ t ^ 2) (Ioi (0 : ℝ)) := by
    refine ⟨(contDiff_id.pow 2).contDiffOn, fun t ht ↦ sq_pos_of_pos ht, fun t ht ↦ ?_⟩
    rw [painleveGambierResidual_def, hd2, hd1, Real.rpow_zero]
    have htne : (t : ℝ) ≠ 0 := ne_of_gt ht; field_simp [htne]; ring
  refine ⟨hsol, ?_⟩
  have hγ : painleveGamma (3 / 2) 0 = 4 := by rw [painleveGamma_def]; norm_num
  have hsqrt4 : Real.sqrt (1 * (4 : ℝ)) = 2 := by rw [one_mul]; exact sqrt_four
  have hsqrtq : Real.sqrt (1 / (4 : ℝ)) = 1 / 2 := by
    rw [show (1 / (4 : ℝ)) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hval1 : painleveNonlocalWrong (3 / 2) 1 0 (fun t : ℝ ↦ t ^ 2) 1 1 1 = 4 := by
    rw [painleveNonlocalWrong_def, hγ, hsqrt4, hd1]; simp; norm_num
  have hint4 : (∫ τ in (1 : ℝ)..4, (τ ^ 2) ^ (((0 : ℝ) - 1) / 2)) = Real.log 4 := by
    have hcongr : ∀ τ ∈ Set.uIcc (1 : ℝ) 4, (τ ^ 2) ^ (((0 : ℝ) - 1) / 2) = τ⁻¹ := by
      intro τ hτ
      rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 4)] at hτ
      have hτpos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ.1
      rw [← Real.rpow_natCast τ 2, ← Real.rpow_mul (le_of_lt hτpos),
        show ((2 : ℕ) : ℝ) * (((0 : ℝ) - 1) / 2) = -1 by norm_num, Real.rpow_neg_one]
    rw [intervalIntegral.integral_congr hcongr]
    have hdlog : ∀ τ ∈ Set.uIcc (1 : ℝ) 4, HasDerivAt Real.log τ⁻¹ τ := by
      intro τ hτ
      rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 4)] at hτ
      exact Real.hasDerivAt_log (ne_of_gt (lt_of_lt_of_le zero_lt_one hτ.1))
    have hcont : ContinuousOn (fun τ : ℝ ↦ τ⁻¹) (Set.uIcc 1 4) := by
      refine continuousOn_id.inv₀ fun τ hτ ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 4)] at hτ
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one hτ.1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdlog hcont.intervalIntegrable,
      Real.log_one, sub_zero]
  have hpow1 : ((4 : ℝ) ^ 2) ^ (-(3 / 2 : ℝ) / 2) = 1 / 8 := by
    have h16 : (4 : ℝ) ^ 2 = (2 : ℝ) ^ (4 : ℝ) := by norm_num
    rw [h16, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (4 : ℝ) * (-(3 / 2 : ℝ) / 2) = -3 by norm_num,
      show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    norm_num
  have hpow2 : ((4 : ℝ) ^ 2) ^ (-1 / (4 : ℝ)) = 1 / 2 := by
    have h16 : (4 : ℝ) ^ 2 = (2 : ℝ) ^ (4 : ℝ) := by norm_num
    rw [h16, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (4 : ℝ) * (-1 / (4 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
    norm_num
  have hexp4 : Real.exp (-1 * (1 / 2) * Real.log 4) = 1 / 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow,
      show -1 * (1 / 2 : ℝ) * ((2 : ℕ) * Real.log 2) = -Real.log 2 by push_cast; ring,
      Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hval4 : painleveNonlocalWrong (3 / 2) 1 0 (fun t : ℝ ↦ t ^ 2) 1 1 4 = 1 := by
    rw [painleveNonlocalWrong_def, hγ, hsqrt4, hsqrtq, hd1, hint4, hpow1, hpow2, hexp4]; norm_num
  rw [hval1, hval4]; norm_num

/-- Power-law exponent `σ = 2 / (1 - n)` for zero-energy Painlevé–Gambier solutions. -/
noncomputable def painleveSigma (n : ℝ) : ℝ :=
  2 / (1 - n)

/-- Definitional unfolding of `painleveSigma`. -/
theorem painleveSigma_def (n : ℝ) : painleveSigma n = 2 / (1 - n) := rfl

/-- Identity `(1 / painleveGamma α n - α / 2 + 1)⁻¹ = painleveSigma n`. -/
theorem painleveSigma_eq (α n : ℝ) :
    (1 / painleveGamma α n - α / 2 + 1)⁻¹ = painleveSigma n := by
  rw [painleveGamma_def, painleveSigma_def, one_div_div,
    show (α - n - 1) / 2 - α / 2 + 1 = (1 - n) / 2 by ring, inv_div]

/-- Zero-energy power-law solution
`x(t) = |√(β γ) / σ|^σ (t + c / √(β γ))^σ` of the autonomous Painlevé–Gambier equation. -/
noncomputable def painlevePowerSolution (α β n c t : ℝ) : ℝ :=
  |Real.sqrt (β * painleveGamma α n) / painleveSigma n| ^ painleveSigma n *
    (t + c / Real.sqrt (β * painleveGamma α n)) ^ painleveSigma n

/-- Definitional unfolding of `painlevePowerSolution`. -/
theorem painlevePowerSolution_def (α β n c t : ℝ) :
    painlevePowerSolution α β n c t =
      |Real.sqrt (β * painleveGamma α n) / painleveSigma n| ^ painleveSigma n *
        (t + c / Real.sqrt (β * painleveGamma α n)) ^ painleveSigma n := rfl

/-- Zero-energy power-law expression `(√(β γ) / σ)^σ (t + c / √(β γ))^σ` without the absolute
value around `√(β γ) / σ` (where `γ = painleveGamma α n` and `σ = painleveSigma n`). -/
noncomputable def painlevePowerSolutionVerbatim (α β n c t : ℝ) : ℝ :=
  (Real.sqrt (β * painleveGamma α n) / painleveSigma n) ^ painleveSigma n *
    (t + c / Real.sqrt (β * painleveGamma α n)) ^ painleveSigma n

/-- Definitional unfolding of `painlevePowerSolutionVerbatim`. -/
theorem painlevePowerSolutionVerbatim_def (α β n c t : ℝ) :
    painlevePowerSolutionVerbatim α β n c t = (Real.sqrt (β * painleveGamma α n) /
      painleveSigma n) ^ painleveSigma n *
      (t + c / Real.sqrt (β * painleveGamma α n)) ^ painleveSigma n := rfl

/-- `painlevePowerSolutionVerbatim` equals `painlevePowerSolution` when `n < 1` and `β γ > 0`. -/
theorem painlevePowerSolutionVerbatim_eq_of_n_lt_one {α β n : ℝ} (hn : n < 1)
    (hβγ : 0 < β * painleveGamma α n) (c t : ℝ) : painlevePowerSolutionVerbatim α β n c t =
    painlevePowerSolution α β n c t := by rw [painlevePowerSolutionVerbatim_def,
  painlevePowerSolution_def, painleveSigma_def, abs_of_nonneg (div_nonneg
    (Real.sqrt_pos.mpr hβγ).le (div_pos zero_lt_two (sub_pos.mpr hn)).le)]

/-- `painlevePowerSolutionVerbatim` equals `painlevePowerSolution` when `σ = 2 k` (`k : ℤ`). -/
theorem painlevePowerSolutionVerbatim_eq_of_sigma_even_int {α β n : ℝ} {k : ℤ}
    (hk : painleveSigma n = (2 * k : ℤ)) (c t : ℝ) : painlevePowerSolutionVerbatim α β n c t =
    painlevePowerSolution α β n c t := by simp only [painlevePowerSolutionVerbatim_def,
  painlevePowerSolution_def, hk, Real.rpow_intCast, zpow_mul, zpow_two, ← sq, sq_abs]

/-- For `σ < 0`, omitting `|·|` fails in general (`0` at `(5, -1, 5)`, `< 0` at `(3, -1, 3)`). -/
theorem painlevePowerSolutionVerbatim_nonpos_witness (c t : ℝ) (ht : t ∈ Ioi (-c / Real.sqrt 2)) :
    painlevePowerSolutionVerbatim 5 (-1) 5 c t = 0 ∧
      painlevePowerSolutionVerbatim 3 (-1) 3 c t < 0 := by
  have hsqrt : 0 < Real.sqrt 2 := by positivity
  have hu : 0 < t + c / Real.sqrt 2 := by have h := mem_Ioi.mp ht; rw [neg_div] at h; linarith
  refine ⟨?_, ?_⟩
  · rw [painlevePowerSolutionVerbatim_def, show (-1 : ℝ) * painleveGamma 5 5 = 2 by
      rw [painleveGamma_def]; norm_num, show painleveSigma 5 = -1 / 2 by
      rw [painleveSigma_def]; norm_num, show Real.sqrt 2 / (-1 / 2 : ℝ) = -2 * Real.sqrt 2 by ring,
      Real.rpow_def_of_neg (by linarith), show (-1 / 2 : ℝ) * Real.pi = -(Real.pi / 2) by ring,
      Real.cos_neg, Real.cos_pi_div_two, mul_zero, zero_mul]
  · rw [painlevePowerSolutionVerbatim_def, show (-1 : ℝ) * painleveGamma 3 3 = 2 by
      rw [painleveGamma_def]; norm_num, show painleveSigma 3 = -1 by
      rw [painleveSigma_def]; norm_num, div_neg, div_one, Real.rpow_neg_one, Real.rpow_neg_one,
      inv_neg]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (inv_pos.mpr hsqrt)) (inv_pos.mpr hu)

private lemma painlevePowerSolution_derivs {α β n c t : ℝ}
    (ht : t ∈ Ioi (-c / Real.sqrt (β * painleveGamma α n))) :
    let K := Real.sqrt (β * painleveGamma α n)
    let σ := painleveSigma n
    let A := |K / σ| ^ σ
    let u := t + c / K
    HasDerivAt (painlevePowerSolution α β n c) (A * (σ * u ^ (σ - 1))) t ∧
      HasDerivAt (deriv (painlevePowerSolution α β n c))
        (A * (σ * ((σ - 1) * u ^ (σ - 2)))) t := by
  intro K σ A u
  have hu : 0 < u := by
    dsimp only [u, K]
    have h := mem_Ioi.mp ht
    rw [neg_div] at h
    linarith
  have hd1_on : ∀ s ∈ Ioi (-c / K),
      HasDerivAt (painlevePowerSolution α β n c) (A * (σ * (s + c / K) ^ (σ - 1))) s := by
    intro s hs
    have hsu : 0 < s + c / K := by
      have h := mem_Ioi.mp hs
      rw [neg_div] at h
      linarith
    have hlin : HasDerivAt (fun τ : ℝ ↦ τ + c / K) 1 s := (hasDerivAt_id s).add_const (c / K)
    have hpow : HasDerivAt (fun τ : ℝ ↦ (τ + c / K) ^ σ) (σ * (s + c / K) ^ (σ - 1)) s := by
      simpa using hlin.rpow_const (p := σ) (Or.inl (ne_of_gt hsu))
    exact hpow.const_mul A
  refine ⟨hd1_on t ht, ?_⟩
  have hev : deriv (painlevePowerSolution α β n c) =ᶠ[𝓝 t]
      fun s ↦ A * (σ * (s + c / K) ^ (σ - 1)) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact (hd1_on s hs).deriv
  have hlin : HasDerivAt (fun τ : ℝ ↦ τ + c / K) 1 t := (hasDerivAt_id t).add_const (c / K)
  have hpow2 : HasDerivAt (fun τ : ℝ ↦ (τ + c / K) ^ (σ - 1))
      ((σ - 1) * u ^ (σ - 1 - 1)) t := by
    simpa [u] using hlin.rpow_const (p := σ - 1) (Or.inl (ne_of_gt hu))
  have hd2 : HasDerivAt (fun s ↦ A * (σ * (s + c / K) ^ (σ - 1)))
      (A * (σ * ((σ - 1) * u ^ (σ - 2)))) t := by
    convert (hpow2.const_mul σ).const_mul A using 1
    ring_nf
  exact hd2.congr_of_eventuallyEq hev

/-- **Power-law solutions of Painlevé–Gambier equations**: whenever `α - n - 1 ≠ 0`, `1 - n ≠ 0`,
and `0 < β * painleveGamma α n`, `painlevePowerSolution α β n c` is a positive `C²` solution of
the autonomous Painlevé–Gambier equation on `(-c / √(β γ), ∞)`. -/
theorem isPainleveGambierSolOn_painlevePowerSolution {α β n : ℝ} (hαn : α - n - 1 ≠ 0)
    (hn : 1 - n ≠ 0) (hβγ : 0 < β * painleveGamma α n) (c : ℝ) :
    IsPainleveGambierSolOn α β n (painlevePowerSolution α β n c)
      (Ioi (-c / Real.sqrt (β * painleveGamma α n))) := by
  let γ := painleveGamma α n
  let K := Real.sqrt (β * γ)
  let σ := painleveSigma n
  let A := |K / σ| ^ σ
  have hγ : γ ≠ 0 := by
    dsimp only [γ]; rw [painleveGamma_def]; exact div_ne_zero two_ne_zero hαn
  have hβ : β ≠ 0 := fun h ↦ by simp [h] at hβγ
  have hK : 0 < K := Real.sqrt_pos.mpr hβγ
  have hσ : σ ≠ 0 := by
    dsimp only [σ]; rw [painleveSigma_def]; exact div_ne_zero two_ne_zero hn
  have hA_base : 0 < |K / σ| := abs_pos.mpr (div_ne_zero (ne_of_gt hK) hσ)
  have hA : 0 < A := Real.rpow_pos_of_pos hA_base σ
  have hcd : ContDiffOn ℝ 2 (painlevePowerSolution α β n c) (Ioi (-c / K)) := by
    have hshift : ContDiffOn ℝ 2 (fun t : ℝ ↦ t + c / K) (Ioi (-c / K)) :=
      (contDiff_id.add contDiff_const).contDiffOn
    have hmaps : MapsTo (fun t : ℝ ↦ t + c / K) (Ioi (-c / K)) (Ioi (0 : ℝ)) := fun t ht ↦ by
      have h := mem_Ioi.mp ht; rw [neg_div] at h; change 0 < t + c / K; linarith
    exact contDiffOn_const.mul ((contDiffOn_rpow_const_Ioi 2 σ).comp hshift hmaps)
  refine ⟨hcd, ?_, ?_⟩
  · intro t ht
    have hu : 0 < t + c / K := by have h := mem_Ioi.mp ht; rw [neg_div] at h; linarith
    exact mul_pos hA (Real.rpow_pos_of_pos hu σ)
  · intro t ht
    have hu : 0 < t + c / K := by have h := mem_Ioi.mp ht; rw [neg_div] at h; linarith
    obtain ⟨hd1, hd2⟩ := painlevePowerSolution_derivs (α := α) (β := β) (n := n) (c := c) ht
    rw [painleveGambierResidual_def, hd2.deriv, hd1.deriv, painlevePowerSolution_def]
    set u := t + c / K
    have hσ_mul : σ * (1 - n) = 2 := by dsimp only [σ]; rw [painleveSigma_def]; field_simp [hn]
    have hA_pow : A ^ (n - 1) = σ ^ 2 / (β * γ) := by
      dsimp only [A, K]
      rw [← Real.rpow_mul (le_of_lt hA_base)]
      have hexp : σ * (n - 1) = -((2 : ℕ) : ℝ) := by push_cast; linarith
      rw [hexp, Real.rpow_neg (le_of_lt hA_base), Real.rpow_natCast, sq_abs, div_pow, inv_div,
        Real.sq_sqrt (le_of_lt (show 0 < β * γ from hβγ))]
    have hu_n : u ^ (σ * n) = u ^ (σ - 2) := by congr 1; linarith
    have hu_inv : (A * u ^ σ)⁻¹ * (A * (σ * u ^ (σ - 1))) ^ 2 = A * σ ^ 2 * u ^ (σ - 2) := by
      have hu_ne : u ^ σ ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hu σ)
      have hA_ne : A ≠ 0 := ne_of_gt hA
      have hsq : (u ^ (σ - 1)) ^ 2 = u ^ σ * u ^ (σ - 2) := by
        rw [← Real.rpow_natCast (u ^ (σ - 1)) 2, ← Real.rpow_mul (le_of_lt hu),
          ← Real.rpow_add hu]
        congr 1
        push_cast
        ring
      calc
        (A * u ^ σ)⁻¹ * (A * (σ * u ^ (σ - 1))) ^ 2
          = A⁻¹ * (u ^ σ)⁻¹ * (A ^ 2 * σ ^ 2 * (u ^ (σ - 1)) ^ 2) := by
            rw [mul_inv]
            ring
        _ = A⁻¹ * (u ^ σ)⁻¹ * (A ^ 2 * σ ^ 2 * (u ^ σ * u ^ (σ - 2))) := by rw [hsq]
        _ = (A⁻¹ * A ^ 2) * ((u ^ σ)⁻¹ * u ^ σ) * σ ^ 2 * u ^ (σ - 2) := by ring
        _ = A * 1 * σ ^ 2 * u ^ (σ - 2) := by
            rw [inv_mul_cancel₀ hu_ne]
            have : A⁻¹ * A ^ 2 = A := by field_simp [hA_ne]
            rw [this]
        _ = A * σ ^ 2 * u ^ (σ - 2) := by ring
    have hxn : (A * u ^ σ) ^ n = A * (σ ^ 2 / (β * γ)) * u ^ (σ - 2) := by
      rw [Real.mul_rpow (le_of_lt hA) (le_of_lt (Real.rpow_pos_of_pos hu σ)),
        ← Real.rpow_mul (le_of_lt hu), hu_n]
      have hAn' : A ^ n = A * (σ ^ 2 / (β * γ)) := by
        calc
          A ^ n = A ^ (n - 1 + 1) := by ring_nf
          _ = A ^ (n - 1) * A := Real.rpow_add_one (ne_of_gt hA) (n - 1)
          _ = A * (σ ^ 2 / (β * γ)) := by rw [hA_pow, mul_comm]
      rw [hAn']
    rw [show (1 / 2) * α * (A * u ^ σ)⁻¹ * (A * (σ * u ^ (σ - 1))) ^ 2 =
        (1 / 2) * α * ((A * u ^ σ)⁻¹ * (A * (σ * u ^ (σ - 1))) ^ 2) by ring,
      hu_inv, hxn]
    have hcoeff : σ * (σ - 1) - (1 / 2) * α * σ ^ 2 + β * (σ ^ 2 / (β * γ)) = 0 := by
      have h1γ : 1 / γ = (α - n - 1) / 2 := by
        dsimp only [γ]
        rw [painleveGamma_def]
        field_simp [hαn]
      have hterm : β * (σ ^ 2 / (β * γ)) = σ ^ 2 * ((α - n - 1) / 2) := by
        rw [← h1γ]
        field_simp [hβ, hγ]
      rw [hterm]
      linear_combination (σ / 2) * hσ_mul
    calc
      A * (σ * ((σ - 1) * u ^ (σ - 2))) - (1 / 2) * α * (A * σ ^ 2 * u ^ (σ - 2)) +
          β * (A * (σ ^ 2 / (β * γ)) * u ^ (σ - 2))
        = A * u ^ (σ - 2) * (σ * (σ - 1) - (1 / 2) * α * σ ^ 2 + β * (σ ^ 2 / (β * γ))) := by
          ring
      _ = 0 := by rw [hcoeff, mul_zero]

/-- **Zero-energy hypersurface property**: `painleveFirstIntegral` vanishes identically along
`painlevePowerSolution α β n c` on `(-c / √(β γ), ∞)`. -/
theorem painleveFirstIntegral_painlevePowerSolution_eq_zero {α β n : ℝ}
    (hn : 1 - n ≠ 0) (hβγ : 0 < β * painleveGamma α n) (c : ℝ)
    {t : ℝ} (ht : t ∈ Ioi (-c / Real.sqrt (β * painleveGamma α n))) :
    painleveFirstIntegral α β n (painlevePowerSolution α β n c t)
      (deriv (painlevePowerSolution α β n c) t) = 0 := by
  let γ := painleveGamma α n
  let K := Real.sqrt (β * γ)
  let σ := painleveSigma n
  let A := |K / σ| ^ σ
  let u := t + c / K
  have hK : 0 < K := Real.sqrt_pos.mpr hβγ
  have hσ : σ ≠ 0 := by
    dsimp only [σ]
    rw [painleveSigma_def]
    exact div_ne_zero two_ne_zero hn
  have hA_base : 0 < |K / σ| := abs_pos.mpr (div_ne_zero (ne_of_gt hK) hσ)
  have hA : 0 < A := Real.rpow_pos_of_pos hA_base σ
  have hu : 0 < u := by
    dsimp only [u, K]
    have h := mem_Ioi.mp ht
    rw [neg_div] at h
    linarith
  obtain ⟨hd1, _⟩ := painlevePowerSolution_derivs (α := α) (β := β) (n := n) (c := c) ht
  rw [painleveFirstIntegral_def, hd1.deriv, painlevePowerSolution_def]
  have hσ_mul : σ * (1 - n) = 2 := by
    dsimp only [σ]
    rw [painleveSigma_def]
    field_simp [hn]
  have hexp_γ : -2 / γ = n + 1 - α := by
    dsimp only [γ]
    rw [painleveGamma_def]
    field_simp
    ring
  have hA_1n : A ^ (1 - n) * σ ^ 2 = β * γ := by
    dsimp only [A, K]
    rw [← Real.rpow_mul (le_of_lt hA_base), hσ_mul,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs, div_pow,
      Real.sq_sqrt (le_of_lt (show 0 < β * γ from hβγ))]
    field_simp [hσ]
  have h1 : (A * (σ * u ^ (σ - 1))) ^ 2 * (A * u ^ σ) ^ (-α) =
      (A ^ (1 - n) * σ ^ 2) * A ^ (n + 1 - α) * u ^ (σ * (n + 1 - α)) := by
    rw [Real.mul_rpow (le_of_lt hA) (le_of_lt (Real.rpow_pos_of_pos hu σ)),
      ← Real.rpow_mul (le_of_lt hu)]
    have hsq_u : (u ^ (σ - 1)) ^ 2 * u ^ (σ * -α) = u ^ (σ * (n + 1 - α)) := by
      rw [← Real.rpow_natCast (u ^ (σ - 1)) 2, ← Real.rpow_mul (le_of_lt hu),
        ← Real.rpow_add hu]
      congr 1
      push_cast
      linarith
    have hsq_A : A ^ 2 * A ^ (-α) = A ^ (1 - n) * A ^ (n + 1 - α) := by
      rw [← Real.rpow_natCast A 2, ← Real.rpow_add hA, ← Real.rpow_add hA]
      congr 1
      push_cast
      ring
    calc
      (A * (σ * u ^ (σ - 1))) ^ 2 * (A ^ (-α) * u ^ (σ * -α))
        = σ ^ 2 * (A ^ 2 * A ^ (-α)) * ((u ^ (σ - 1)) ^ 2 * u ^ (σ * -α)) := by ring
      _ = σ ^ 2 * (A ^ (1 - n) * A ^ (n + 1 - α)) * u ^ (σ * (n + 1 - α)) := by
          rw [hsq_A, hsq_u]
      _ = A ^ (1 - n) * σ ^ 2 * A ^ (n + 1 - α) * u ^ (σ * (n + 1 - α)) := by ring
  have h2 : (A * u ^ σ) ^ (-2 / γ) = A ^ (n + 1 - α) * u ^ (σ * (n + 1 - α)) := by
    rw [Real.mul_rpow (le_of_lt hA) (le_of_lt (Real.rpow_pos_of_pos hu σ)),
      ← Real.rpow_mul (le_of_lt hu), hexp_γ]
  dsimp only [A, K, σ, u, γ] at h1 h2 hA_1n ⊢
  rw [h1, h2, hA_1n]
  ring

/-! #### Explicit Specializations: Painlevé–Gambier XVIII, XXI, and XXII -/

/-- Parameter value `painleveGamma 1 2 = -1` for Painlevé–Gambier XVIII. -/
theorem painleveGamma_xviii : painleveGamma 1 2 = -1 := by rw [painleveGamma_def]; norm_num

/-- Parameter value `painleveGamma (3 / 2) 2 = -4 / 3` for Painlevé–Gambier XXI. -/
theorem painleveGamma_xxi : painleveGamma (3 / 2) 2 = -4 / 3 := by rw [painleveGamma_def]; norm_num

/-- Parameter value `painleveGamma (3 / 2) 0 = 4` for Painlevé–Gambier XXII. -/
theorem painleveGamma_xxii : painleveGamma (3 / 2) 0 = 4 := by rw [painleveGamma_def]; norm_num

/-- Closed-form power-law solution `(t + c / 2) ^ (-2 : ℤ)` for Painlevé–Gambier XVIII
`(α, β, n) = (1, -4, 2)`. -/
theorem painlevePowerSolution_xviii_eq (c t : ℝ) :
    painlevePowerSolution 1 (-4) 2 c t = (t + c / 2) ^ (-2 : ℤ) := by
  rw [painlevePowerSolution_def, painleveGamma_xviii, painleveSigma_def]
  have hsqrt : Real.sqrt (-4 * (-1 : ℝ)) = 2 := by
    rw [show (-4 * (-1 : ℝ)) = 4 by norm_num]; exact sqrt_four
  have hsig : (2 : ℝ) / (1 - 2) = -2 := by norm_num
  rw [hsqrt, hsig, show |2 / (-2 : ℝ)| = 1 by norm_num, Real.one_rpow, one_mul,
    show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]

/-- Painlevé–Gambier XVIII `(1, -4, 2)`: `(t + c / 2) ^ (-2 : ℤ)` solves the equation on
`(-c / 2, ∞)`, lies on the zero hypersurface of `painleveFirstIntegral`, and has
`painleveNonlocalRepaired = painleveNonlocalWrong`. -/
theorem painleveGambier_xviii_solution (c : ℝ) :
    IsPainleveGambierSolOn 1 (-4) 2 (fun t ↦ (t + c / 2) ^ (-2 : ℤ)) (Ioi (-c / 2)) ∧
      (∀ t ∈ Ioi (-c / 2),
        painleveFirstIntegral 1 (-4) 2 ((t + c / 2) ^ (-2 : ℤ))
          (deriv (fun s ↦ (s + c / 2) ^ (-2 : ℤ)) t) = 0) ∧
      (∀ (x : ℝ → ℝ) (t₀ σ t : ℝ),
        painleveNonlocalRepaired 1 (-4) 2 x t₀ σ t = painleveNonlocalWrong 1 (-4) 2 x t₀ σ t) := by
  have hfun : painlevePowerSolution 1 (-4) 2 c = fun t ↦ (t + c / 2) ^ (-2 : ℤ) :=
    funext (painlevePowerSolution_xviii_eq c)
  have hdom : Ioi (-c / Real.sqrt (-4 * painleveGamma 1 2)) = Ioi (-c / 2) := by
    rw [painleveGamma_xviii, show (-4 * (-1 : ℝ)) = 4 by norm_num, sqrt_four]
  have hβγ : 0 < (-4 : ℝ) * painleveGamma 1 2 := by rw [painleveGamma_xviii]; norm_num
  have hsol := isPainleveGambierSolOn_painlevePowerSolution (α := 1) (β := -4) (n := 2)
    (by norm_num) (by norm_num) hβγ c
  rw [hfun, hdom] at hsol
  refine ⟨hsol, fun t ht ↦ ?_, fun x t₀ σ t ↦ ?_⟩
  · have hzero := painleveFirstIntegral_painlevePowerSolution_eq_zero (α := 1) (β := -4) (n := 2)
      (by norm_num) hβγ c (t := t) (by rwa [hdom])
    rwa [hfun] at hzero
  · exact painleveNonlocalRepaired_eq_wrong_of_gamma_neg (by rw [painleveGamma_xviii]; norm_num)
      x t₀ σ t

/-- Closed-form power-law solution `(t + c / 2) ^ (-2 : ℤ)` for Painlevé–Gambier XXI
`(α, β, n) = (3 / 2, -3, 2)`. -/
theorem painlevePowerSolution_xxi_eq (c t : ℝ) :
    painlevePowerSolution (3 / 2) (-3) 2 c t = (t + c / 2) ^ (-2 : ℤ) := by
  rw [painlevePowerSolution_def, painleveGamma_xxi, painleveSigma_def]
  have hsqrt : Real.sqrt (-3 * (-4 / 3 : ℝ)) = 2 := by
    rw [show (-3 * (-4 / 3 : ℝ)) = 4 by norm_num]; exact sqrt_four
  have hsig : (2 : ℝ) / (1 - 2) = -2 := by norm_num
  rw [hsqrt, hsig, show |2 / (-2 : ℝ)| = 1 by norm_num, Real.one_rpow, one_mul,
    show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]

/-- Painlevé–Gambier XXI `(3 / 2, -3, 2)`: `(t + c / 2) ^ (-2 : ℤ)` solves the equation on
`(-c / 2, ∞)`, lies on the zero hypersurface of `painleveFirstIntegral`, and has
`painleveNonlocalRepaired = painleveNonlocalWrong`. -/
theorem painleveGambier_xxi_solution (c : ℝ) :
    IsPainleveGambierSolOn (3 / 2) (-3) 2 (fun t ↦ (t + c / 2) ^ (-2 : ℤ)) (Ioi (-c / 2)) ∧
      (∀ t ∈ Ioi (-c / 2),
        painleveFirstIntegral (3 / 2) (-3) 2 ((t + c / 2) ^ (-2 : ℤ))
          (deriv (fun s ↦ (s + c / 2) ^ (-2 : ℤ)) t) = 0) ∧
      (∀ (x : ℝ → ℝ) (t₀ σ t : ℝ),
        painleveNonlocalRepaired (3 / 2) (-3) 2 x t₀ σ t =
          painleveNonlocalWrong (3 / 2) (-3) 2 x t₀ σ t) := by
  have hfun : painlevePowerSolution (3 / 2) (-3) 2 c = fun t ↦ (t + c / 2) ^ (-2 : ℤ) :=
    funext (painlevePowerSolution_xxi_eq c)
  have hdom : Ioi (-c / Real.sqrt (-3 * painleveGamma (3 / 2) 2)) = Ioi (-c / 2) := by
    rw [painleveGamma_xxi, show (-3 * (-4 / 3 : ℝ)) = 4 by norm_num, sqrt_four]
  have hβγ : 0 < (-3 : ℝ) * painleveGamma (3 / 2) 2 := by rw [painleveGamma_xxi]; norm_num
  have hsol := isPainleveGambierSolOn_painlevePowerSolution (α := 3 / 2) (β := -3) (n := 2)
    (by norm_num) (by norm_num) hβγ c
  rw [hfun, hdom] at hsol
  refine ⟨hsol, fun t ht ↦ ?_, fun x t₀ σ t ↦ ?_⟩
  · have hzero := painleveFirstIntegral_painlevePowerSolution_eq_zero (α := 3 / 2) (β := -3)
      (n := 2) (by norm_num) hβγ c (t := t) (by rwa [hdom])
    rwa [hfun] at hzero
  · exact painleveNonlocalRepaired_eq_wrong_of_gamma_neg (by rw [painleveGamma_xxi]; norm_num)
      x t₀ σ t

/-- Closed-form power-law solution `(t + c / 2) ^ (2 : ℕ)` for Painlevé–Gambier XXII
`(α, β, n) = (3 / 2, 1, 0)`. -/
theorem painlevePowerSolution_xxii_eq (c t : ℝ) :
    painlevePowerSolution (3 / 2) 1 0 c t = (t + c / 2) ^ (2 : ℕ) := by
  rw [painlevePowerSolution_def, painleveGamma_xxii, painleveSigma_def]
  have hsqrt : Real.sqrt (1 * (4 : ℝ)) = 2 := by rw [one_mul]; exact sqrt_four
  have hsig : (2 : ℝ) / (1 - 0) = 2 := by norm_num
  rw [hsqrt, hsig, show |2 / (2 : ℝ)| = 1 by norm_num, Real.one_rpow, one_mul,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- Painlevé–Gambier XXII `(3 / 2, 1, 0)`: `(t + c / 2) ^ (2 : ℕ)` solves the equation on
`(-c / 2, ∞)` and lies on the zero hypersurface of `painleveFirstIntegral`. -/
theorem painleveGambier_xxii_solution (c : ℝ) :
    IsPainleveGambierSolOn (3 / 2) 1 0 (fun t ↦ (t + c / 2) ^ (2 : ℕ)) (Ioi (-c / 2)) ∧
      (∀ t ∈ Ioi (-c / 2),
        painleveFirstIntegral (3 / 2) 1 0 ((t + c / 2) ^ (2 : ℕ))
          (deriv (fun s ↦ (s + c / 2) ^ (2 : ℕ)) t) = 0) := by
  have hfun : painlevePowerSolution (3 / 2) 1 0 c = fun t ↦ (t + c / 2) ^ (2 : ℕ) :=
    funext (painlevePowerSolution_xxii_eq c)
  have hdom : Ioi (-c / Real.sqrt (1 * painleveGamma (3 / 2) 0)) = Ioi (-c / 2) := by
    rw [painleveGamma_xxii, one_mul, sqrt_four]
  have hβγ : 0 < (1 : ℝ) * painleveGamma (3 / 2) 0 := by rw [painleveGamma_xxii]; norm_num
  have hsol := isPainleveGambierSolOn_painlevePowerSolution (α := 3 / 2) (β := 1) (n := 0)
    (by norm_num) (by norm_num) hβγ c
  rw [hfun, hdom] at hsol
  refine ⟨hsol, fun t ht ↦ ?_⟩
  have hzero := painleveFirstIntegral_painlevePowerSolution_eq_zero (α := 3 / 2) (β := 1) (n := 0)
    (by norm_num) hβγ c (t := t) (by rwa [hdom])
  rwa [hfun] at hzero

/-- `painlevePowerSolutionVerbatim` agrees with the closed-form power-law solutions
`(t + c / 2) ^ (-2 : ℤ)` for Painlevé–Gambier XVIII `(1, -4, 2)` and XXI `(3 / 2, -3, 2)`,
and `(t + c / 2) ^ (2 : ℕ)` for Painlevé–Gambier XXII `(3 / 2, 1, 0)`. -/
theorem painlevePowerSolutionVerbatim_xviii_xxi_xxii (c t : ℝ) :
    painlevePowerSolutionVerbatim 1 (-4) 2 c t = (t + c / 2) ^ (-2 : ℤ) ∧
      painlevePowerSolutionVerbatim (3 / 2) (-3) 2 c t = (t + c / 2) ^ (-2 : ℤ) ∧
      painlevePowerSolutionVerbatim (3 / 2) 1 0 c t = (t + c / 2) ^ (2 : ℕ) := by
  have hsig : painleveSigma 2 = ((2 * (-1 : ℤ) : ℤ) : ℝ) := by rw [painleveSigma_def]; norm_num
  have h : 0 < (1 : ℝ) * painleveGamma (3 / 2) 0 := by rw [painleveGamma_xxii]; norm_num
  exact ⟨(painlevePowerSolutionVerbatim_eq_of_sigma_even_int hsig c t).trans
      (painlevePowerSolution_xviii_eq c t),
    (painlevePowerSolutionVerbatim_eq_of_sigma_even_int hsig c t).trans
      (painlevePowerSolution_xxi_eq c t),
    (painlevePowerSolutionVerbatim_eq_of_n_lt_one (by norm_num) h c t).trans
      (painlevePowerSolution_xxii_eq c t)⟩

end PainleveGambier

end Papers.arxiv_2305_00701
